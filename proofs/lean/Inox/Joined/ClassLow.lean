/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassLower
public import Inox.Joined.LowAll
public import Inox.Joined.LowKinds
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
# Values of one class are lowered to one value

The values of the class of a value at a type are lowered along the type (`lowA`) to values of one
normal form (`lowA_csame`): also sets and maps that hold function values, which list the function
values of one class each in their own order and with their own repetitions. So the query has one value
for each class of results of applications, whatever collections they are.

A step of a class relates sets element by element, up to the order and to repetitions, and maps
lookup by lookup. Elements that it matches are related both ways with one leaf relation, so they are
of one class themselves (`LeafOks.symm`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

variable {br : ByResults} {O : Oracle} {P : Program} {cd : Ty → Value → Int} {Kc : Id → List Ty → Option Id}
  {τ τs : List (Id × Id)} {M : List (Ty × Id)}

/-- Values that are lowered to values of one normal form at the type `T`. -/
def LowEq (P : Program) (cd : Ty → Value → Int) (Kc : Id → List Ty → Option Id)
    (τ τs : List (Id × Id)) (M : List (Ty × Id)) (T : Ty) (a b : Value) : Prop :=
  canonD (lowA (pCs P) (pSs P) cd Kc τ τs M T a) = canonD (lowA (pCs P) (pSs P) cd Kc τ τs M T b)

/-- Types whose values are lowered along their parts: the parts of a type of `G` are of `G`, and the
lowering keeps the equality of the keys of maps. -/
structure LowParts (O : Oracle) (P : Program) (cd : Ty → Value → Int)
    (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))
    (G : Ty → Prop) : Prop where
  refine : ∀ {x T p}, G (.RefinementType x T p) → G T
  tuple : ∀ {Ts}, G (.TupleType Ts) → ∀ T ∈ Ts, G T
  set : ∀ {A}, G (.SetType A) → G A
  map : ∀ {A B}, G (.MapType A B) → G A ∧ G B ∧
    ∀ a b, TCV O P (erase A) a → TCV O P (erase A) b →
        (LowEq P cd Kc τ τs M A a b ↔ canonD a = canonD b)
  adt : ∀ {s tps}, G (.ADTType s tps) → ∀ c Fs,
    ctorTys (pCs P) (pSs P) s (erase_all tps) c = some Fs →
      (∀ T ∈ fieldsAt (pCs P) (pSs P) s tps c, G T) ∧
        erase_all (fieldsAt (pCs P) (pSs P) s tps c) = erase_all Fs
  prop : ¬ G .PropType
  bag : ∀ {A}, ¬ G (.BagType A)
  sigma : ∀ {ps B}, G (.SigmaType ps B) → G (.TupleType (param_types ps ++ [B]))
  /-- No map of the types has keys of Booleans or bit-vectors: the lowering keeps the defaults of
  maps, which the semantics does not observe over such keys. -/
  fin : ∀ {A B}, G (.MapType A B) → finTag (erase A) = false

/-! ## Collections of values that are lowered alike -/

section Parts
variable {T : Ty}

theorem canonD_dedupTr {A A' : Ty} (xs : List Value) :
    canonD (.SetV A (dedupTr canonD xs)) = canonD (.SetV A' xs) :=
  canonD_set_eq.mpr ⟨fun x hx => ⟨x, dedupTr_sub _ hx, rfl⟩, fun _ hy => dedupTr_cover _ hy⟩

/-- Sets whose elements are lowered alike, each to the normal form of one of the other, are lowered
alike. -/
theorem lowEq_set {A t t' : Ty} {xs ys : List Value}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, LowEq P cd Kc τ τs M A x y)
    (h2 : ∀ y ∈ ys, ∃ x ∈ xs, LowEq P cd Kc τ τs M A x y) :
    LowEq P cd Kc τ τs M (.SetType A) (.SetV t xs) (.SetV t' ys) := by
  simp only [LowEq, lowA, lowAl_eq]
  rw [canonD_dedupTr (A' := .UnitType), canonD_dedupTr (A' := .UnitType)]
  refine canonD_set_eq.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, h⟩ := h1 x hm
    exact ⟨_, List.mem_map_of_mem hy, h.symm⟩
  · obtain ⟨y, hm, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, h⟩ := h2 y hm
    exact ⟨_, List.mem_map_of_mem hx, h⟩

/-- The lookups of the entries whose keys `φ` and values `ψ` give, where `φ` keeps the classes of the
keys. -/
theorem mget_mapped {φ ψ : Value → Value} {d a : Value} : ∀ {es : List MapEntry},
    (∀ k ∈ entryKeys es, canonD (φ k) = canonD (φ a) ↔ canonD k = canonD a) →
    mget (es.map fun e => .MapEntry (φ (entryKey e)) (ψ (entryVal e))) (ψ d) (φ a) =
      ψ (mget es d a)
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    have ih := mget_mapped (φ := φ) (ψ := ψ) (d := d) (a := a) (es := es)
      fun k hk => h k (by rw [entryKeys_eq_map] at hk ⊢; exact List.mem_cons_of_mem _ hk)
    have hk := h k (by rw [entryKeys_eq_map]; exact List.mem_cons_self)
    by_cases hc : canonD k = canonD a
    · simp only [mget, Lowered.keyCls, List.map_cons, List.filter_cons, entryKey, entryVal, hk.mpr hc, hc,
        decide_true, ite_true, clsVal, List.head?_cons, Option.elim_some]
    · have hc' := mt hk.mp hc
      simp only [mget, Lowered.keyCls, List.map_cons, List.filter_cons, entryKey, hc, hc', decide_false,
        Bool.false_eq_true, ite_false] at ih ⊢
      exact ih

/-- Maps whose defaults and lookups are lowered alike are lowered alike, where the lowering keeps
the classes of their keys. -/
theorem lowEq_map {A B k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value} {Q : Value → Prop}
    (hx : ∀ a ∈ entryKeys xs, Q a) (hy : ∀ a ∈ entryKeys ys, Q a)
    (hQ : ∀ a b, Q a → Q b → (LowEq P cd Kc τ τs M A a b ↔ canonD a = canonD b))
    (hd : LowEq P cd Kc τ τs M B d d')
    (h : ∀ a, LowEq P cd Kc τ τs M B (mget xs d a) (mget ys d' a)) :
    LowEq P cd Kc τ τs M (.MapType A B) (.MapV k t xs d) (.MapV k' t' ys d') := by
  simp only [LowEq, lowA, lowAe_eq]
  have key : ∀ (es : List MapEntry), entryKeys (es.map fun e => MapEntry.MapEntry
      (lowA (pCs P) (pSs P) cd Kc τ τs M A (entryKey e))
      (lowA (pCs P) (pSs P) cd Kc τ τs M B (entryVal e))) =
        (entryKeys es).map (lowA (pCs P) (pSs P) cd Kc τ τs M A) := fun es => by
    simp only [entryKeys_eq_map, List.map_map]
    exact List.map_congr_left fun e _ => by cases e; rfl
  have sub : ∀ {es : List MapEntry} {a}, a ∈ entryKeys (dedupE es) → a ∈ entryKeys es :=
    fun {es a} h => by
      rw [entryKeys_eq_map] at h ⊢
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (dedupTr_sub _ he)
  have look : ∀ a, Q a → canonD (mget (dedupE (xs.map fun e => MapEntry.MapEntry
      (lowA (pCs P) (pSs P) cd Kc τ τs M A (entryKey e))
      (lowA (pCs P) (pSs P) cd Kc τ τs M B (entryVal e))))
      (lowA (pCs P) (pSs P) cd Kc τ τs M B d) (lowA (pCs P) (pSs P) cd Kc τ τs M A a)) =
      canonD (mget (dedupE (ys.map fun e => MapEntry.MapEntry
        (lowA (pCs P) (pSs P) cd Kc τ τs M A (entryKey e))
        (lowA (pCs P) (pSs P) cd Kc τ τs M B (entryVal e))))
        (lowA (pCs P) (pSs P) cd Kc τ τs M B d') (lowA (pCs P) (pSs P) cd Kc τ τs M A a)) :=
    fun a ha => by
      rw [mget_dedupE, mget_dedupE, mget_mapped fun k hk => hQ k a (hx k hk) ha,
        mget_mapped fun k hk => hQ k a (hy k hk) ha]
      exact h a
  refine canonD_map_get.mpr ⟨hd, fun a ha => ?_⟩
  rcases ha with ha | ha
  · have ha := sub ha
    rw [key] at ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact look k (hx k hk)
  · have ha := sub ha
    rw [key] at ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact look k (hy k hk)

theorem mget_lookupK (es : List MapEntry) (d a : Value) : mget es d a = lookupK (eqKey a) es d := by
  have h : Lowered.keyCls (canonD a) es = clsE (eqKey a) es :=
    List.filter_congr fun e _ => decide_eq_decide.mpr eqKey_eq_iff.symm
  rw [mget, h, lookupK, clsVal]
  cases (clsE (eqKey a) es).head? <;> rfl

theorem lowEq_tuple {Ts : List Ty} {xs ys : List Value}
    (h : canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts xs) =
      canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts ys)) :
    LowEq P cd Kc τ τs M (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  simp only [LowEq, lowA, canonD, h]

theorem lowEq_adt {s c : Id} {tps t t' : List Ty} {xs ys : List Value}
    (h : canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M (fieldsAt (pCs P) (pSs P) s tps c) xs) =
      canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M (fieldsAt (pCs P) (pSs P) s tps c) ys)) :
    LowEq P cd Kc τ τs M (.ADTType s tps) (.ADTV c t xs) (.ADTV c t' ys) := by
  simp only [LowEq, lowA, canonD, h]

/-- The refinements around a type don't change how its values are lowered, and those of a dependent
tuple are lowered as those of the tuple of its components. -/
theorem lowEq_bare {G : Ty → Prop} (hG : LowParts O P cd Kc τ τs M G) : ∀ {T : Ty}, G T →
    ∃ U, G U ∧ erase U = erase T ∧
      ((∀ x V p, U ≠ .RefinementType x V p) ∧ ∀ ps V, U ≠ .SigmaType ps V) ∧
      ∀ a b, LowEq P cd Kc τ τs M U a b → LowEq P cd Kc τ τs M T a b
  | .RefinementType _ T _, h => by
    obtain ⟨U, h1, h2, h3, h4⟩ := lowEq_bare hG (hG.refine h)
    exact ⟨U, h1, by simpa only [erase] using h2, h3,
      fun a b h => by simpa only [LowEq, lowA] using h4 a b h⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h =>
    ⟨_, h, rfl, ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩, fun _ _ h => h⟩
  | .SigmaType ps U, h =>
    ⟨_, hG.sigma h, erase_bareTy (.SigmaType ps U), ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩,
      fun a b h => by simpa only [LowEq, lowA_sigma] using h⟩

end Parts

theorem tcv_keys {K V : Ty} {xs : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w) :
    ∀ a ∈ entryKeys xs, TCV O P K a := fun _ ha =>
  let ⟨_, hw⟩ := entryKeys_mem ha
  (h _ _ hw).1

theorem tcv_mget {K V : Ty} {xs : List MapEntry} {d : Value}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w) (hd : TCV O P V d)
    (a : Value) : TCV O P V (mget xs d a) := by
  rcases mget_mem xs d a with h' | ⟨b, h', -⟩
  · rwa [h']
  · exact (h _ _ h').2

/-- What holds of the values and the default of a map holds of what it gives keys. -/
theorem mget_holds {Q : Value → Prop} {xs : List MapEntry} {d : Value}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → Q w) (hd : Q d) (a : Value) : Q (mget xs d a) := by
  rcases mget_mem xs d a with h' | ⟨b, h', -⟩
  · rwa [h']
  · exact h _ _ h'

private theorem mem_erase_all_lp {u : Ty} : ∀ {ts : List Ty}, u ∈ erase_all ts → ∃ t ∈ ts, erase t = u
  | [], h => by cases h
  | t :: ts, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨t, .head _, rfl⟩
    · obtain ⟨t', h1, h2⟩ := mem_erase_all_lp h; exact ⟨t', .tail _ h1, h2⟩

/-- The erased types of types of `G` whose maps have keys of infinite types or of Booleans or
bit-vectors (`KeyTyK`) have keys of infinite types only (`KeyTy`): `G` has no map over Booleans or
bit-vectors (`LowParts.fin`). -/
theorem keyTy_of_lowParts {G : Ty → Prop} (hG : LowParts O P cd Kc τ τs M G) {T : Ty} (hT : G T)
    (hK : KeyTyK (pCs P) (pSs P) (erase T)) : KeyTy (pCs P) (pSs P) (erase T) := by
  refine ⟨fun U => KeyTy (pCs P) (pSs P) U ∨ (KeyTyK (pCs P) (pSs P) U ∧ ∃ V, G V ∧ erase V = U),
    .inr ⟨hK, T, hT, rfl⟩, ?_⟩
  rintro U (hU | ⟨hU, V, hV, rfl⟩)
  · exact keyStep_mono (fun _ h => .inl h) hU.step
  obtain ⟨W, hW, he, hne, -⟩ := lowEq_bare hG hV
  rw [← he] at hU ⊢
  have hs := hU.step
  cases W with
  | TupleType Ws =>
    simp only [erase, KeyStepK, KeyStep] at hs ⊢
    intro F hF
    obtain ⟨W1, hW1, rfl⟩ := mem_erase_all_lp hF
    exact .inr ⟨hs _ hF, W1, hG.tuple hW _ hW1, rfl⟩
  | SetType A =>
    simp only [erase, KeyStepK, KeyStep] at hs ⊢
    exact .inl hs
  | MapType A B =>
    simp only [erase, KeyStepK, KeyStep] at hs ⊢
    have hf := hG.fin hW
    rw [erase_erase, hf] at hs
    obtain ⟨-, hB⟩ := hG.map hW
    exact ⟨hs.1.resolve_right Bool.false_ne_true, .inl hs.2.1, .inr ⟨hs.2.2, B, hB.1, rfl⟩⟩
  | ADTType s tps =>
    simp only [erase, KeyStepK, KeyStep] at hs ⊢
    intro c Fs hF F hFm
    obtain ⟨h1, h2⟩ := hG.adt hW c Fs hF
    rw [← h2] at hFm
    obtain ⟨W1, hW1, rfl⟩ := mem_erase_all_lp hFm
    exact .inr ⟨hs c Fs hF _ (h2 ▸ hFm), W1, h1 _ hW1, rfl⟩
  | RefinementType => exact absurd rfl (hne.1 _ _ _)
  | SigmaType => exact absurd rfl (hne.2 _ _)
  | _ => simp only [erase, KeyStep]

/-! ## Values of one normal form -/

section Main
variable {G : Ty → Prop} (hG : LowParts O P cd Kc τ τs M G)
include hG

/-- Values of one normal form are lowered to values of one normal form. -/
theorem lowEq_of_canonD : ∀ (n : Nat) {T : Ty} {a b : Value}, sizeOf a < n → G T →
    TCV O P (erase T) a → TCV O P (erase T) b → canonD a = canonD b → LowEq P cd Kc τ τs M T a b
  | 0, _, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, a, b, hsz, hT, ha, hb, h => by
    have hl : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ x ∈ xs, sizeOf x < n) → (∀ T ∈ Ts, G T) →
        TCVL O P (erase_all Ts) xs → TCVL O P (erase_all Ts) ys → canonDs xs = canonDs ys →
        canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts xs) =
          canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts ys) := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ _ _; simp only [lowAs]
      | cons T Ts ih =>
        intro xs ys hs hT hx hy h
        simp only [erase_all] at hx hy
        cases hx with | cons hx tx =>
        cases hy with | cons hy ty =>
        simp only [canonDs, List.cons.injEq] at h
        simp only [lowAs, canonDs]
        rw [show canonD _ = canonD _ from lowEq_of_canonD n (hs _ (.head _)) (hT _ (.head _)) hx hy h.1,
          ih (fun x hx => hs x (.tail _ hx)) (fun x hx => hT x (.tail _ hx)) tx ty h.2]
    obtain ⟨U, hU, he, hne, hs⟩ := lowEq_bare hG hT
    refine hs a b ?_
    rw [← he] at ha hb
    clear hs hT he
    have prim : NoColl a → a = b := fun hN =>
      eq_of_canonD_noColl a b (erase U) hN (tcv_valTy ha) (tcv_valTy hb) h
    cases U with
    | RefinementType x V p => exact absurd rfl (hne.1 x V p)
    | TupleType Ts =>
      simp only [erase] at ha hb
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
      obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
      simp only [canonD, Value.TupleV.injEq] at h
      simp only [Value.TupleV.sizeOf_spec] at hsz
      exact lowEq_tuple (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (hG.tuple hU) hx hy h)
    | ADTType s tps =>
      simp only [erase] at ha hb
      obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
      obtain ⟨c', ys, Fs', rfl, hF', hy⟩ := tcv_adt hb
      simp only [canonD, Value.ADTV.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      cases hF.symm.trans hF'
      obtain ⟨h1, h2⟩ := hG.adt hU c Fs hF
      rw [← h2] at hx hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact lowEq_adt (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h1 hx hy h)
    | SetType A =>
      simp only [erase] at ha hb
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set ha
      obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set hb
      obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
      simp only [Value.SetV.sizeOf_spec] at hsz
      have ih : ∀ x ∈ xs, ∀ y ∈ ys, canonD x = canonD y → LowEq P cd Kc τ τs M A x y :=
        fun x hm y hm' h => lowEq_of_canonD n (by have := List.sizeOf_lt_of_mem hm; omega)
          (hG.set hU) (hx x hm) (hy y hm') h
      exact lowEq_set (fun x hm => let ⟨y, hm', h⟩ := h1 x hm; ⟨y, hm', ih x hm y hm' h.symm⟩)
        fun y hm => let ⟨x, hm', h⟩ := h2 y hm; ⟨x, hm', ih x hm' y hm h⟩
    | MapType A B =>
      simp only [erase] at ha hb
      obtain ⟨k, t, xs, d, rfl, hx, hd, -⟩ := tcv_map ha
      obtain ⟨k', t', ys, d', rfl, hy, hd', -⟩ := tcv_map hb
      obtain ⟨hA, hB, hk⟩ := hG.map hU
      obtain ⟨h1, h2⟩ := canonD_map_cls.mp h
      simp only [Value.MapV.sizeOf_spec] at hsz
      refine lowEq_map (Q := TCV O P (erase A)) (tcv_keys hx) (tcv_keys hy) hk
        (lowEq_of_canonD n (by omega) hB hd hd' h1) fun a => ?_
      refine lowEq_of_canonD n ?_ hB (tcv_mget hx hd a) (tcv_mget hy hd' a) (h2 (canonD a))
      rcases mget_mem xs d a with h | ⟨b, h, -⟩
      · rw [h]; omega
      · have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
    | PropType => exact absurd hU hG.prop
    | BagType => exact absurd hU hG.bag
    | «SigmaType» => exact absurd rfl (hne.2 _ _)
    | FunctionType | «PiType» =>
      simp only [erase] at ha
      obtain ⟨_, _, _, rfl⟩ := tcv_closure ha
      rw [prim trivial]; rfl
    | _ =>
      have : NoColl a := by
        have := tcv_valTy ha
        cases a <;> simp_all [erase, valTy, baseV, NoColl]
      rw [prim this]; rfl

/-- Function values of one step of a class have one code. -/
theorem lowEq_fn (hF : ∀ T a b, isArrow T = true → G T → CStep O P (erase T) a b → cd T a = cd T b)
    {T U' : Ty} {Ts' : List Ty} {a b : Value} (hT : G T) (he : erase T = .FunctionType Ts' U')
    (hf : ∃ ps bd e, a = .ClosureV ps bd e) (hg : ∃ ps bd e, b = .ClosureV ps bd e)
    (h : CStep O P (.FunctionType Ts' U') a b) : LowEq P cd Kc τ τs M T a b := by
  obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
  refine hs _ _ ?_
  rw [he] at he'
  obtain ⟨_, _, _, rfl⟩ := hf
  obtain ⟨_, _, _, rfl⟩ := hg
  cases U with
  | FunctionType | «PiType» =>
    simp only [LowEq, lowA]
    rw [hF _ _ _ rfl hU (he' ▸ h)]
  | RefinementType => exact absurd rfl (hne.1 _ _ _)
  | _ => simp only [erase, reduceCtorEq] at he'

omit hG in
theorem selfT_map_parts {K V k t : Ty} {xs : List MapEntry} {d : Value}
    (h : SelfT O P (.MapType K V) (.MapV k t xs d)) :
    (∀ a w, MapEntry.MapEntry a w ∈ xs → SelfT O P K a ∧ SelfT O P V w) ∧ SelfT O P V d := by
  obtain ⟨_, _, _, _, e, h1, h2, -⟩ := val_map h.val
  cases e
  exact ⟨fun a w hm => ⟨(h1 a w hm).1.selfT, (h1 a w hm).2.selfT⟩, h2.selfT⟩

/-- Maps are lowered alike where their defaults are, and what each class of keys finds in them. -/
theorem lowEq_lookups {A B K' V' k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (hU : G (.MapType A B)) (e1 : erase A = K') (e2 : erase B = V')
    (ha : SelfT O P (.MapType K' V') (.MapV k t xs d))
    (hb : SelfT O P (.MapType K' V') (.MapV k' t' ys d'))
    (hd : SelfT O P V' d → SelfT O P V' d' → LowEq P cd Kc τ τs M B d d')
    (h : ∀ κ, LowEq P cd Kc τ τs M B d d' → SelfT O P V' (lookupK κ xs d) →
      SelfT O P V' (lookupK κ ys d') →
      LowEq P cd Kc τ τs M B (lookupK κ xs d) (lookupK κ ys d')) :
    LowEq P cd Kc τ τs M (.MapType A B) (.MapV k t xs d) (.MapV k' t' ys d') := by
  subst e1 e2
  obtain ⟨-, -, hk⟩ := hG.map hU
  obtain ⟨hx, hdx⟩ := selfT_map_parts ha
  obtain ⟨hy, hdy⟩ := selfT_map_parts hb
  have hd := hd hdx hdy
  refine lowEq_map (Q := TCV O P (erase A)) (tcv_keys fun a w h => ⟨(hx a w h).1.tcv, (hx a w h).2.tcv⟩)
    (tcv_keys fun a w h => ⟨(hy a w h).1.tcv, (hy a w h).2.tcv⟩) hk hd fun a => ?_
  have h1 : SelfT O P (erase B) (mget xs d a) := mget_holds (fun a w h => (hx a w h).2) hdx a
  have h2 : SelfT O P (erase B) (mget ys d' a) := mget_holds (fun a w h => (hy a w h).2) hdy a
  rw [mget_lookupK] at h1 h2
  rw [mget_lookupK, mget_lookupK]
  exact h _ hd h1 h2

omit hG in
/-- The elements of related sets are each at the position of one of the other. -/
theorem tre_zip_mem {Ws : Oracle → Prop} {l : Leaf} {T : Ty} : ∀ {xs ys : List Value},
    TREq Ws P l T xs ys →
      (∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys) ∧ ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | _, _, .nil => by simp
  | _, _, .cons (a := a) (b := b) _ t => by
    obtain ⟨h1, h2⟩ := tre_zip_mem t
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, .head _⟩
      · exact (h1 x hx).imp fun _ h => .tail _ h
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, .head _⟩
      · exact (h2 y hy).imp fun _ h => .tail _ h

omit hG in
theorem selfT_mem {T t : Ty} {xs : List Value} (h : SelfT O P (.SetType T) (.SetV t xs)) :
    ∀ x ∈ xs, SelfT O P T x := by
  obtain ⟨_, _, e, h, -⟩ := val_set h.val; cases e; exact fun x hx => (h x hx).selfT

omit hG in
/-- The elements of equivalent lists are each at the position of one of the other. -/
theorem evs_zip_mem : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys →
    (∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys) ∧ ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _ => by simp
  | [], _ :: _, h | _ :: _, [], h => by simp [Inox.Equivalent.EVs] at h
  | a :: as, b :: bs, h => by
    have h' : equiv_values _ _ = true := h
    unfold equiv_values at h'
    obtain ⟨h1, h2⟩ := evs_zip_mem (Bool.and_eq_true_iff.mp h').2
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, .head _⟩
      · exact (h1 x hx).imp fun _ h => .tail _ h
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, .head _⟩
      · exact (h2 y hy).imp fun _ h => .tail _ h

omit hG in
theorem evs_mem : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys → ∀ {x y : Value},
    (x, y) ∈ xs.zip ys → Inox.Equivalent.EV x y
  | [], _, _, _, _, hm | _ :: _, [], _, _, _, hm => by simp at hm
  | a :: as, b :: bs, h, x, y, hm => by
    have h' : equiv_values _ _ = true := h
    unfold equiv_values at h'
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact h1
    · exact evs_mem h2 hm

omit hG in
/-- Equivalent entries, position by position, are related by what equivalent keys and values are. -/
theorem em_forall₂ {R : Value → Value → Value → Value → Prop} : ∀ {xs ys : List MapEntry},
    Inox.Equivalent.EM xs ys →
    (∀ a v b w, MapEntry.MapEntry a v ∈ xs → MapEntry.MapEntry b w ∈ ys →
      Inox.Equivalent.EV a b → Inox.Equivalent.EV v w → R a v b w) →
    List.Forall₂ (fun e e' => R (entryKey e) (entryVal e) (entryKey e') (entryVal e')) xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [Inox.Equivalent.EM] at h
  | .MapEntry a v :: xs, .MapEntry b w :: ys, h, hR => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at h
    exact .cons (hR a v b w (.head _) (.head _) h.1.1 h.1.2)
      (em_forall₂ h.2 fun a v b w h1 h2 => hR a v b w (.tail _ h1) (.tail _ h2))

omit hG in
/-- Entries of keys of the same classes and values that are lowered alike, position by position,
have lookups that are lowered alike. -/
theorem lowEq_lookupK {B : Ty} (κ : Int) {xs ys : List MapEntry} {d d' : Value}
    (hd : LowEq P cd Kc τ τs M B d d')
    (h : List.Forall₂ (fun e e' => canonD (entryKey e) = canonD (entryKey e') ∧
      LowEq P cd Kc τ τs M B (entryVal e) (entryVal e')) xs ys) :
    LowEq P cd Kc τ τs M B (lookupK κ xs d) (lookupK κ ys d') := by
  induction h with
  | nil => exact hd
  | cons h _ ih =>
    simp only [lookupK, clsE_cons, eqKey_eq_iff.mpr h.1] at ih ⊢
    split
    · exact h.2
    · exact ih

/-- Equivalent values of a type are lowered to values of one normal form, where function values of
one step of a class have one code. -/
theorem lowEq_of_ev
    (hF : ∀ T a b, isArrow T = true → G T → CStep O P (erase T) a b → cd T a = cd T b) :
    ∀ (n : Nat) {T : Ty} {a b : Value}, sizeOf a < n → G T →
      SelfT O P (erase T) a → SelfT O P (erase T) b → Inox.Equivalent.EV a b →
      LowEq P cd Kc τ τs M T a b
  | 0, _, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, a, b, hsz, hT, ha, hb, h => by
    have hl : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ x ∈ xs, sizeOf x < n) → (∀ T ∈ Ts, G T) →
        SelfTs O P (erase_all Ts) xs → SelfTs O P (erase_all Ts) ys → Inox.Equivalent.EVs xs ys →
        canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts xs) =
          canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts ys) := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ _ _; simp only [lowAs]
      | cons T Ts ih =>
        intro xs ys hs hT hx hy h
        simp only [erase_all] at hx hy
        cases hx.1 with | cons _ _ =>
        cases hy.1 with | cons _ _ =>
        obtain ⟨hx, tx⟩ := selfTs_cons hx
        obtain ⟨hy, ty⟩ := selfTs_cons hy
        have h' : equiv_values _ _ = true := h
        unfold equiv_values at h'
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
        simp only [lowAs, canonDs]
        rw [show canonD _ = canonD _ from lowEq_of_ev hF n (hs _ (.head _)) (hT _ (.head _)) hx hy h1,
          ih (fun x hx => hs x (.tail _ hx)) (fun x hx => hT x (.tail _ hx)) tx ty h2]
    obtain ⟨U, hU, he, hne, hs⟩ := lowEq_bare hG hT
    refine hs a b ?_
    rw [← he] at ha hb
    clear hs hT he
    cases U with
    | RefinementType x V p => exact absurd rfl (hne.1 x V p)
    | TupleType Ts =>
      simp only [erase] at ha hb
      obtain ⟨xs, rfl, -⟩ := tcv_tuple ha.tcv
      obtain ⟨ys, rfl, -⟩ := tcv_tuple hb.tcv
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      simp only [Value.TupleV.sizeOf_spec] at hsz
      exact lowEq_tuple (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (hG.tuple hU)
        (selfT_tuple ha) (selfT_tuple hb) he)
    | ADTType s tps =>
      simp only [erase] at ha hb
      obtain ⟨c, xs, Fs, rfl, hF1, -⟩ := tcv_adt ha.tcv
      obtain ⟨c', ys, Fs', rfl, hF', -⟩ := tcv_adt hb.tcv
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      obtain ⟨h1, h2⟩ := hG.adt hU c Fs hF1
      have hx := selfT_adt hF1 ha
      have hy := selfT_adt hF1 hb
      rw [← h2] at hx hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact lowEq_adt (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h1 hx hy he)
    | SetType A =>
      simp only [erase] at ha hb
      obtain ⟨t, xs, rfl, -⟩ := tcv_set ha.tcv
      obtain ⟨t', ys, rfl, -⟩ := tcv_set hb.tcv
      obtain ⟨_, zs, e, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      simp only [Value.SetV.sizeOf_spec] at hsz
      obtain ⟨z1, z2⟩ := evs_zip_mem he
      have ih : ∀ x y, (x, y) ∈ xs.zip ys → LowEq P cd Kc τ τs M A x y := fun x y hm => by
        have hx := (List.of_mem_zip hm).1
        have hy := (List.of_mem_zip hm).2
        exact lowEq_of_ev hF n (by have := List.sizeOf_lt_of_mem hx; omega) (hG.set hU)
          (selfT_mem ha x hx) (selfT_mem hb y hy) (evs_mem he hm)
      exact lowEq_set (fun x hx => let ⟨y, hm⟩ := z1 x hx; ⟨y, (List.of_mem_zip hm).2, ih x y hm⟩)
        fun y hy => let ⟨x, hm⟩ := z2 y hy; ⟨x, (List.of_mem_zip hm).1, ih x y hm⟩
    | MapType A B =>
      simp only [erase] at ha hb
      obtain ⟨k, t, xs, d, rfl, -⟩ := tcv_map ha.tcv
      obtain ⟨k', t', ys, d', rfl, -⟩ := tcv_map hb.tcv
      obtain ⟨_, _, _, _, e, -, -, he, hd⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      obtain ⟨hA, hB, hk⟩ := hG.map hU
      simp only [Value.MapV.sizeOf_spec] at hsz
      obtain ⟨hx, hdx⟩ := selfT_map_parts ha
      obtain ⟨hy, hdy⟩ := selfT_map_parts hb
      refine lowEq_lookups hG hU rfl rfl ha hb
        (fun h1 h2 => lowEq_of_ev hF n (by omega) hB h1 h2 hd) fun κ hdd _ _ => ?_
      refine lowEq_lookupK κ hdd (em_forall₂ (R := fun a v b w => canonD a = canonD b ∧
        LowEq P cd Kc τ τs M B v w) he ?_)
      intro a v b w h1 h2 e1 e2
      have := List.sizeOf_lt_of_mem h1
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨(hk a b (hx _ _ h1).1.tcv (hy _ _ h2).1.tcv).mp
          (lowEq_of_ev hF n (by omega) hA (hx _ _ h1).1 (hy _ _ h2).1 e1),
        lowEq_of_ev hF n (by omega) hB (hx _ _ h1).2 (hy _ _ h2).2 e2⟩
    | PropType => exact absurd hU hG.prop
    | BagType => exact absurd hU hG.bag
    | «SigmaType» => exact absurd rfl (hne.2 _ _)
    | FunctionType | «PiType» =>
      have ha' := ha
      have hb' := hb
      simp only [erase] at ha' hb'
      exact lowEq_fn hG hF hU rfl (tcv_closure ha'.tcv) (tcv_closure hb'.tcv)
        (by simpa only [erase] using ⟨ha, hb, .inr h⟩)
    | _ =>
      have hv := tcv_valTy ha.tcv
      have : a = b := by
        have hi := (Inox.Equivalent.eqv_iff _ _).1 h
        cases a <;> simp_all [erase, valTy, baseV, Inox.Equivalent.Inv]
      rw [this]; rfl

/-! ## Values related with the oracles of a class -/

variable (hF : ∀ T a b, isArrow T = true → G T → CStep O P (erase T) a b → cd T a = cd T b)
  (hFit : Fits (World O P) (.admitted O P) P)
include hF hFit

/-- `lowEq_fn` of related function values. -/
theorem lowEq_fnq {Ws : Oracle → Prop} {l : Leaf} {T U' : Ty} {Ts' : List Ty} {a b : Value}
    (hT : G T) (he : erase T = .FunctionType Ts' U') (hf : ∃ ps bd e, a = .ClosureV ps bd e)
    (hg : ∃ ps bd e, b = .ClosureV ps bd e) (hW : Ws = World O P)
    (hl : LeafOks Ws (.admitted O P) P l)
    (h : TRq Ws P l (.FunctionType Ts' U') a b) (ha : SelfT O P (.FunctionType Ts' U') a)
    (hb : SelfT O P (.FunctionType Ts' U') b) : LowEq P cd Kc τ τs M T a b := by
  subst hW
  exact lowEq_fn hG hF hT he hf hg ⟨ha, hb, .inl (.tr l hl h (hl.symm world_self hFit _ _ _ h))⟩

mutual
/-- Values of one step of a class are lowered to values of one normal form, where they are related
with a leaf relation. -/
theorem lowEq_of_trq : ∀ {Ws : Oracle → Prop} {l : Leaf} {T' : Ty} {a b : Value}, TRq Ws P l T' a b →
    LeafOks Ws (.admitted O P) P l → Ws = World O P → ∀ {T : Ty}, G T → erase T = T' → SelfT O P T' a → SelfT O P T' b →
    LowEq P cd Kc τ τs M T a b
  | _, _, _, _, _, .base _, _, _, _, _, _, _, _ => rfl
  | _, _, _, _, _, .perm _ _ _ _ h, _, _, _, hT, he, ha, hb =>
    lowEq_of_canonD hG _ (Nat.lt_succ_self _) hT (he ▸ ha.tcv) (he ▸ hb.tcv) h
  | _, _, _, _, _, .permK _ hKc hva hvb h, _, _, _, hT, he, ha, hb => by
    subst he
    have hK := keyTy_of_lowParts hG hT hKc
    rw [canonK_eq_canonD (noFin_of_keyTy hK hva), canonK_eq_canonD (noFin_of_keyTy hK hvb)] at h
    exact lowEq_of_canonD hG _ (Nat.lt_succ_self _) hT ha.tcv hb.tcv h
  | _, _, _, _, _, .refine _, _, _, _, _, he, _, _ => absurd he (erase_ne_refine _ _ _ _)
  | _, _, _, _, _, .tuple h, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | TupleType =>
      simp only [erase, Ty.TupleType.injEq] at he'
      exact lowEq_tuple (lowEq_of_trlq h hl hW (hG.tuple hU) he' (selfT_tuple ha) (selfT_tuple hb))
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | «SigmaType» => exact absurd rfl (hne.2 _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .adt hF1 h _ _, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | ADTType =>
      simp only [erase, Ty.ADTType.injEq] at he'
      obtain ⟨rfl, he'⟩ := he'
      obtain ⟨h1, h2⟩ := hG.adt hU _ _ (he' ▸ hF1)
      exact lowEq_adt (lowEq_of_trlq h hl hW h1 h2 (selfT_adt hF1 ha) (selfT_adt hF1 hb))
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .fo hlev res bnd hrel hev res' bnd' hrel' hev' hf hg, hl, hW, _, hT, he, ha, hb =>
    lowEq_fnq hG hF hFit hT he hf hg hW hl (.fo hlev res bnd hrel hev res' bnd' hrel' hev' hf hg) ha hb
  | _, _, _, _, _, .comp (hs := hy) h hL hf hg, hl, hW, _, hT, he, ha, hb =>
    lowEq_fnq hG hF hFit hT he hf hg hW hl (.comp (hs := hy) h hL hf hg) ha hb
  | _, _, _, _, _, .sem (hs := hy) h hf hg, hl, hW, _, hT, he, ha, hb =>
    lowEq_fnq hG hF hFit hT he hf hg hW hl (.sem (hs := hy) h hf hg) ha hb
  | _, _, _, _, _, h@(.clo (hsd := _) ..), hl, hW, _, hT, he, ha, hb =>
    lowEq_fnq hG hF hFit hT he ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ hW hl h ha hb
  | _, _, _, _, _, .prop (hsd := _) .., _, _, _, hT, he, _, _ | _, _, _, _, _, .any, _, _, _, hT, he, _, _ => by
    obtain ⟨U, hU, he', hne, -⟩ := lowEq_bare hG hT
    rw [he] at he'
    cases U with
    | PropType => exact absurd hU hG.prop
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .bag (hsd := _) _, _, _, _, hT, he, _, _ => by
    obtain ⟨U, hU, he', hne, -⟩ := lowEq_bare hG hT
    rw [he] at he'
    cases U with
    | BagType => exact absurd hU hG.bag
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .set (xs := xs) (ys := ys) h _, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | SetType =>
      simp only [erase, Ty.SetType.injEq] at he'
      have ih := lowEq_of_treq h hl hW (hG.set hU) he'
      obtain ⟨z1, z2⟩ := tre_zip_mem h
      exact lowEq_set
        (fun x hx => let ⟨y, hm⟩ := z1 x hx
          have hy := (List.of_mem_zip hm).2
          ⟨y, hy, ih x y hm (selfT_mem ha x hx) (selfT_mem hb y hy)⟩)
        fun y hy => let ⟨x, hm⟩ := z2 y hy
          have hx := (List.of_mem_zip hm).1
          ⟨x, hx, ih x y hm (selfT_mem ha x hx) (selfT_mem hb y hy)⟩
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .setS (xs := xs) (ys := ys) _ _ _ h hm _, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | SetType =>
      simp only [erase, Ty.SetType.injEq] at he'
      have ih := lowEq_of_treq h hl hW (hG.set hU) he'
      have key : ∀ x ∈ xs, ∀ y ∈ ys, ((x, y) ∈ _ ∨ CE x y) → LowEq P cd Kc τ τs M _ x y :=
        fun x hx y hy h => h.elim (fun h => ih x y h (selfT_mem ha x hx) (selfT_mem hb y hy))
          fun h => lowEq_of_canonD hG _ (Nat.lt_succ_self _) (hG.set hU)
            (he' ▸ (selfT_mem ha x hx).tcv) (he' ▸ (selfT_mem hb y hy).tcv) h.1
      exact lowEq_set (fun x hx => let ⟨y, hy, h⟩ := hm.1 x hx; ⟨y, hy, key x hx y hy h⟩)
        fun y hy => let ⟨x, hx, h⟩ := hm.2 y hy; ⟨x, hx, key x hx y hy h⟩
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .map (d := d) (d' := d') h hd _, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | MapType =>
      simp only [erase, Ty.MapType.injEq] at he'
      obtain ⟨hA, hB, hk⟩ := hG.map hU
      obtain ⟨e1, e2⟩ := he'
      have h := lowEq_of_trmq h hl hW hA e1 hB e2 (e1 ▸ hk) (selfT_map_parts ha).1 (selfT_map_parts hb).1
      exact lowEq_lookups hG hU e1 e2 ha hb (fun h1 h2 => lowEq_of_trq hd hl hW hB e2 h1 h2)
        fun κ h0 _ _ => lowEq_lookupK κ h0 h
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
  | _, _, _, _, _, .mapS _ _ _ h hd _, hl, hW, _, hT, he, ha, hb => by
    obtain ⟨U, hU, he', hne, hs⟩ := lowEq_bare hG hT
    refine hs _ _ ?_
    rw [he] at he'
    cases U with
    | MapType =>
      simp only [erase, Ty.MapType.injEq] at he'
      obtain ⟨-, hB, -⟩ := hG.map hU
      obtain ⟨e1, e2⟩ := he'
      exact lowEq_lookups hG hU e1 e2 ha hb (fun h1 h2 => lowEq_of_trq hd hl hW hB e2 h1 h2)
        fun κ h0 h1 h2 => lowEq_of_trcq (h κ) hl hW hB e2 h0 h1 h2
    | RefinementType => exact absurd rfl (hne.1 _ _ _)
    | _ => simp only [erase, reduceCtorEq] at he'
/-- `lowEq_of_trq` position by position. -/
theorem lowEq_of_trlq : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts' : List Ty} {xs ys : List Value},
    TRLq Ws P l Ts' xs ys → LeafOks Ws (.admitted O P) P l → Ws = World O P →
    ∀ {Ts : List Ty}, (∀ T ∈ Ts, G T) →
    erase_all Ts = Ts' → SelfTs O P Ts' xs → SelfTs O P Ts' ys →
    canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts xs) =
      canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts ys)
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, _, _, _, .cons h t, hl, hW, [], _, he, _, _ => by simp only [erase_all, reduceCtorEq] at he
  | _, _, _, _, _, .cons h t, hl, hW, _ :: _, hT, he, ha, hb => by
    simp only [erase_all, List.cons.injEq] at he
    obtain ⟨h1, t1⟩ := selfTs_cons ha
    obtain ⟨h2, t2⟩ := selfTs_cons hb
    simp only [lowAs, canonDs]
    rw [show canonD _ = canonD _ from lowEq_of_trq h hl hW (hT _ (.head _)) he.1 h1 h2,
      lowEq_of_trlq t hl hW (fun T h => hT T (.tail _ h)) he.2 t1 t2]
/-- `lowEq_of_trq` of the elements at one position. -/
theorem lowEq_of_treq : ∀ {Ws : Oracle → Prop} {l : Leaf} {T' : Ty} {xs ys : List Value},
    TREq Ws P l T' xs ys → LeafOks Ws (.admitted O P) P l → Ws = World O P → ∀ {T : Ty}, G T → erase T = T' →
    ∀ x y, (x, y) ∈ xs.zip ys → SelfT O P T' x → SelfT O P T' y → LowEq P cd Kc τ τs M T x y
  | _, _, _, _, _, .nil, _, _, _, _, _, _, _, hm, _, _ => by simp at hm
  | _, _, _, _, _, .cons h t, hl, hW, _, hT, he, x, y, hm, h1, h2 => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with hm | hm
    · have := lowEq_of_trq h hl hW hT he (hm.1 ▸ h1) (hm.2 ▸ h2)
      rwa [hm.1, hm.2]
    · exact lowEq_of_treq t hl hW hT he x y hm h1 h2
/-- `lowEq_of_trq` of the entries at one position, whose keys have one normal form. -/
theorem lowEq_of_trmq : ∀ {Ws : Oracle → Prop} {l : Leaf} {A' B' : Ty} {xs ys : List MapEntry},
    TRMq Ws P l A' B' xs ys → LeafOks Ws (.admitted O P) P l → Ws = World O P → ∀ {A B : Ty}, G A → erase A = A' →
    G B → erase B = B' →
    (∀ a b, TCV O P A' a → TCV O P A' b → (LowEq P cd Kc τ τs M A a b ↔ canonD a = canonD b)) →
    (∀ a w, MapEntry.MapEntry a w ∈ xs → SelfT O P A' a ∧ SelfT O P B' w) →
    (∀ a w, MapEntry.MapEntry a w ∈ ys → SelfT O P A' a ∧ SelfT O P B' w) →
    List.Forall₂ (fun e e' => canonD (entryKey e) = canonD (entryKey e') ∧
      LowEq P cd Kc τ τs M B (entryVal e) (entryVal e')) xs ys
  | _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, hl, hW, _, _, hA, e1, hB, e2, hk, hx, hy =>
    .cons ⟨(hk _ _ (hx _ _ (.head _)).1.tcv (hy _ _ (.head _)).1.tcv).mp
        (lowEq_of_trq h hl hW hA e1 (hx _ _ (.head _)).1 (hy _ _ (.head _)).1),
      lowEq_of_trq hv hl hW hB e2 (hx _ _ (.head _)).2 (hy _ _ (.head _)).2⟩
      (lowEq_of_trmq t hl hW hA e1 hB e2 hk (fun a w h => hx a w (.tail _ h))
        fun a w h => hy a w (.tail _ h))
/-- `lowEq_of_trq` of what the entries of one class of keys give. -/
theorem lowEq_of_trcq : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V' : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V' d d' xs ys → LeafOks Ws (.admitted O P) P l → Ws = World O P → ∀ {V : Ty}, G V → erase V = V' →
    LowEq P cd Kc τ τs M V d d' → SelfT O P V' ((xs.head?.map entryVal).getD d) →
      SelfT O P V' ((ys.head?.map entryVal).getD d') →
      LowEq P cd Kc τ τs M V ((xs.head?.map entryVal).getD d) ((ys.head?.map entryVal).getD d')
  | _, _, _, _, _, _, _, _, .same .nil, _, _, _, _, _, hd, _, _ => hd
  | _, _, _, _, _, _, _, _, .same (.cons _ h _), hl, hW, _, hV, he, _, h1, h2 =>
    lowEq_of_trq h hl hW hV he h1 h2
  | _, _, _, _, _, _, _, _, .left _ _ h, hl, hW, _, hV, he, _, h1, h2 => lowEq_of_trq h hl hW hV he h1 h2
  | _, _, _, _, _, _, _, _, .right _ _ h, hl, hW, _, hV, he, _, h1, h2 => lowEq_of_trq h hl hW hV he h1 h2
end

omit hG hF hFit in
/-- Where the classes go by results, values that are the same as functions are one step of a class. -/
theorem cstep_of_per (on : ByResults.on) {T : Ty} {a b : Value} (h : ∀ W, World O P W → PerS W P T a b) :
    CStep O P T a b :=
  have h0 := h O world_self
  ⟨selfT_of_tcv (perT_tcv _ _ _ h0) fun _ => perT_left h0,
    selfT_of_tcv (perT_tcv _ _ _ (perT_symm _ _ _ h0)) fun _ => perT_right h0, .inl (.per on h)⟩

/-- Where the classes go by results, values that are the same as functions are lowered to values of
one normal form: function values are of one class, and the other ones have one normal form. -/
theorem lowEq_of_per (on : ByResults.on) : ∀ (n : Nat) {T : Ty} {a b : Value}, sizeOf a < n → G T →
    (∀ W, World O P W → PerS W P (erase T) a b) → LowEq P cd Kc τ τs M T a b
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, a, b, hsz, hT, h => by
    have h0 := h O world_self
    obtain ⟨U, hU, he, hne, hs⟩ := lowEq_bare hG hT
    refine hs a b ?_
    rw [← he] at h h0
    have fo : foI P (erase U) → LowEq P cd Kc τ τs M U a b := fun hf =>
      lowEq_of_canonD hG _ (Nat.lt_succ_self _) hU (perT_tcv _ _ _ h0) (perT_tcv _ _ _ (perT_symm _ _ _ h0))
        (perT_foI_fo _ _ _ hf.1 hf.2 h0)
    have key : ∀ (Ts : List Ty) (xs ys : List Value), (∀ T ∈ Ts, G T) → (∀ x ∈ xs, sizeOf x < n) →
        (∀ W, World O P W → PerL (fnSpec W P) (erase_all Ts) xs ys) →
        canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts xs) =
          canonDs (lowAs (pCs P) (pSs P) cd Kc τ τs M Ts ys) := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _; simp only [lowAs]
      | cons T Ts ih =>
        intro xs ys hG' hsz' h
        have h0 := h O world_self
        simp only [erase_all] at h h0
        match xs, ys, h0 with
        | x :: xs, y :: ys, _ =>
          simp only [PerL] at h
          simp only [lowAs, canonDs]
          rw [show canonD _ = canonD _ from lowEq_of_per on n (hsz' _ (.head _)) (hG' _ (.head _))
              fun W hW => (h W hW).1,
            ih xs ys (fun T hT => hG' T (.tail _ hT)) (fun x hx => hsz' x (.tail _ hx))
              fun W hW => (h W hW).2]
    cases U with
    | RefinementType x V p => exact absurd rfl (hne.1 x V p)
    | TupleType Ts =>
      simp only [erase] at h h0
      obtain ⟨xs, ys, rfl, rfl, -⟩ := perT_tuple.1 h0
      have h : ∀ W, World O P W → PerL (fnSpec W P) (erase_all Ts) xs ys := fun W hW => by
        obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h W hW)
        cases e1; cases e2; exact h
      simp only [Value.TupleV.sizeOf_spec] at hsz
      exact lowEq_tuple (key Ts xs ys (hG.tuple hU)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h)
    | ADTType s tps =>
      by_cases hf : foI P (erase (.ADTType s tps))
      · exact fo hf
      · simp only [erase] at h h0 hf
        obtain ⟨-, c, xs, ys, Fs, rfl, rfl, hF, -⟩ := (perT_adt hf).1 h0
        have h : ∀ W, World O P W → PerL (fnSpec W P) (erase_all Fs) xs ys := fun W hW => by
          obtain ⟨-, _, _, _, _, e1, e2, hF', h⟩ := (perT_adt hf).1 (h W hW)
          simp only [Value.ADTV.injEq, true_and] at e1 e2
          obtain ⟨rfl, rfl⟩ := e1
          obtain ⟨-, rfl⟩ := e2
          rw [hF] at hF'
          cases hF'
          exact h
        obtain ⟨h1, h2⟩ := hG.adt hU c Fs hF
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact lowEq_adt (key _ xs ys h1 (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          fun W hW => by rw [h2]; exact h W hW)
    | MapType A B =>
      by_cases hf : foI P (erase (.MapType A B))
      · exact fo hf
      · simp only [erase] at h h0 hf
        obtain ⟨-, -, -, k, t, xs, d, k', t', ys, d', rfl, rfl, -, -, -⟩ := (perT_map hf).1 h0
        have hWs : ∀ W, World O P W → PerS W P (erase B) d d' ∧
            ∀ κ, PerS W P (erase B) (lookupK κ xs d) (lookupK κ ys d') := fun W hW => by
          obtain ⟨-, -, -, _, _, _, _, _, _, _, _, e1, e2, hd, -, hc⟩ := (perT_map hf).1 (h W hW)
          simp only [Value.MapV.injEq] at e1 e2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e1
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
          exact ⟨hd, fun κ => relC_head (hc κ) hd⟩
        obtain ⟨gA, gB, hQ⟩ := hG.map hU
        simp only [Value.MapV.sizeOf_spec] at hsz
        obtain ⟨_, _, _, _, e1, tx, -⟩ := tcv_map (perT_tcv _ _ _ h0)
        obtain ⟨_, _, _, _, e2, ty, -⟩ := tcv_map (perT_tcv _ _ _ (perT_symm _ _ _ h0))
        cases e1; cases e2
        refine lowEq_map (Q := TCV O P (erase A)) (fun a ha => ?_) (fun a ha => ?_) hQ
          (lowEq_of_per on n (by omega) gB fun W hW => (hWs W hW).1) fun a => ?_
        · obtain ⟨w, hm⟩ := entryKeys_mem ha
          exact (tx a w hm).1
        · obtain ⟨w, hm⟩ := entryKeys_mem ha
          exact (ty a w hm).1
        · have hs : sizeOf (mget xs d a) < n := by
            rcases mget_mem xs d a with h1 | ⟨b, hm, -⟩
            · rw [h1]; omega
            · have := List.sizeOf_lt_of_mem hm
              simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
          exact lowEq_of_per on n hs gB fun W hW => by
            rw [mget_lookupK, mget_lookupK]; exact (hWs W hW).2 _
    | SetType A =>
      by_cases hf : foI P (erase (.SetType A))
      · exact fo hf
      · simp only [erase] at h0 hf
        obtain ⟨-, -, t, xs, t', ys, rfl, rfl, hl⟩ := (perT_set hf).1 h0
        simp only [Value.SetV.sizeOf_spec] at hsz
        have ih : ∀ x ∈ xs, ∀ y, PerS O P (erase A) x y → LowEq P cd Kc τ τs M A x y := fun x hx y h =>
          lowEq_of_per on n (by have := List.sizeOf_lt_of_mem hx; omega) (hG.set hU)
            fun W hW => by obtain rfl := world_on on hW; exact h
        exact lowEq_set (fun x hx => let ⟨y, hy, h⟩ := hl.1 x hx; ⟨y, hy, ih x hx y h⟩)
          fun y hy => let ⟨x, hx, h⟩ := hl.2 y hy; ⟨x, hx, ih x hx y h⟩
    | FunctionType Ts V =>
      simp only [LowEq]
      have hc := hF _ _ _ rfl hU (cstep_of_per on h)
      obtain ⟨_, _, _, rfl⟩ := tcv_closure (by simpa only [erase] using perT_tcv _ _ _ h0)
      obtain ⟨_, _, _, rfl⟩ := tcv_closure (by simpa only [erase] using perT_tcv _ _ _ (perT_symm _ _ _ h0))
      simp only [lowA, hc]
    | «PiType» ps V =>
      simp only [LowEq]
      have hc := hF _ _ _ rfl hU (cstep_of_per on h)
      obtain ⟨_, _, _, rfl⟩ := tcv_closure (by simpa only [erase] using perT_tcv _ _ _ h0)
      obtain ⟨_, _, _, rfl⟩ := tcv_closure (by simpa only [erase] using perT_tcv _ _ _ (perT_symm _ _ _ h0))
      simp only [lowA, hc]
    | SigmaType ps V => exact absurd rfl (hne.2 ps V)
    | _ =>
      refine fo ?_
      exact ((perT_base (fun _ _ h => by simp [erase] at h) (fun _ h => by simp [erase] at h)
        (fun _ _ h => by simp [erase] at h) (fun _ _ h => by simp [erase] at h)
        (fun _ h => by simp [erase] at h)).1 h0).2.1 |> perFo_foI

/-- **Values of one class are lowered to values of one normal form**, along any type of `G`: also sets
and maps with function values in them. -/
theorem lowEq_of_csame {T : Ty} (hT : G T) {a b : Value} (h : CSame O P (erase T) a b) :
    LowEq P cd Kc τ τs M T a b := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h | h⟩ := h
    · cases h with
      | tr l hl h _ => exact lowEq_of_trq hG hF hFit h hl rfl hT rfl h1 h2
      | per on h => exact lowEq_of_per hG hF hFit on _ (Nat.lt_succ_self _) hT h
    · exact lowEq_of_ev hG hF _ (Nat.lt_succ_self _) hT h1 h2 h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Main
end Inox.Joined
