/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassParts
public import Inox.Joined.ExtCanon
public import Inox.Joined.SameTcv
public import Inox.Lowered.TypingOf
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
# Extensional equality and classes, at types of functions of any order

Where the program compares functions by their values, two values of type-checked closures of a type
of `ExtT` are extensionally equal exactly when they are of one class at the type (`ext_iff_csame`).
These are the first-order types, tuples of types of `ExtT`, and the types of functions to such
types, curried ones included, whose parameters, which may be functions themselves, are of types
that the semantics gives exactly the values that the classes speak of (`ArgsVal`).

Extensional equality is taken as the leaf relation of the typed relation (`extLeaf`): applications
keep it (`extLeaf_ok`), as extensionally equal functions give extensionally equal results at the
arguments that a closure passes them, which are of type-checked closures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} {br : ByResults}

/-! ## Classes at first-order types -/

/-- Equivalent values of a first-order type have the same normal form. -/
theorem ev_fo : ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → FoTy P T →
    valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    Inox.Equivalent.EV a b → canonD a = canonD b := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ h1 h2 _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hs hF h1 h2 he
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        replace he : equiv_values _ _ = true := he
        unfold equiv_values at he
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
        simp only [foTys, Bool.and_eq_true] at hF
        simp only [canonDs]
        rw [ih U x y (hs x List.mem_cons_self) hF.1 h1.1 h2.1 e1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h1.2 h2.2 e2]
    have ha : ∀ (U : Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) → FoTy P U →
        valAll (pCs P) (pSs P) U xs = true → valAll (pCs P) (pSs P) U ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro U xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_values _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hF h1 h2 he
        cases ys with
        | nil => replace he : equiv_values _ _ = true := he; simp at he
        | cons y ys =>
          simp only [valAll, Bool.and_eq_true] at h1 h2
          replace he : equiv_values _ _ = true := he
          unfold equiv_values at he
          obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
          simp only [canonDs]
          rw [ih U x y (hs x List.mem_cons_self) hF h1.1 h2.1 e1,
            ihs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF h1.2 h2.2 e2]
    have hm : ∀ (K V : Ty) (xs ys : List MapEntry), sizeOf xs < s → FoTy P K → FoTy P V →
        valMap (pCs P) (pSs P) K V xs = true → valMap (pCs P) (pSs P) K V ys = true →
        Inox.Equivalent.EM xs ys → canonDE xs = canonDE ys := by
      intro K V xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_map _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hK hV h1 h2 he
        obtain ⟨k, v⟩ := x
        cases ys with
        | nil => replace he : equiv_map _ _ = true := he; simp at he
        | cons y ys =>
          obtain ⟨k', v'⟩ := y
          simp only [valMap, Bool.and_eq_true] at h1 h2
          replace he : equiv_map _ _ = true := he
          unfold equiv_map at he
          simp only [Bool.and_eq_true] at he
          simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
          simp only [canonDE]
          rw [ih K k k' (by omega) hK h1.1.1 h2.1.1 he.1.1,
            ih V v v' (by omega) hV h1.1.2 h2.1.2 he.1.2, ihs ys (by omega) hK hV h1.2 h2.2 he.2]
    intro T0 a b hs hT0 h10 h20 he
    obtain ⟨hf, -, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 a
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h1 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 a).2.1.trans h10
    have h2 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 b).2.1.trans h20
    generalize unrefTy T0 = T at hT h1 h2 hnr
    clear hf h10 h20 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hl Ts _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2 hq]
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      split at h1
      · rename_i Fs hFs
        simp only [hFs, Bool.and_eq_true] at h1 h2
        simp only [Value.ADTV.sizeOf_spec] at hs
        simp only [canonD]
        rw [hl _ _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h1.2 h2.2 hq]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨t', ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [canonD]
      rw [ha U _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1.1 h2.1 hq.2]
    case MapType K V =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨k', t', ys, d', rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hm K V _ ys (by omega) hT.1 hT.2 h1.1.1.1 h2.1.1.1 hq.2.2.1,
        ih V _ d' (by omega) hT.2 h1.1.1.2 h2.1.1.2 hq.2.2.2]
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         rw [(Inox.Equivalent.eqv_iff _ _).1 he])

/-- Values of one class at a first-order type have the same normal form. -/
theorem sameW_fo {Ws : Oracle → Prop} (hm : Ws O) {T : Ty} (hT : FoTy P T) {a b : Value}
    (h : SameW Ws P T a b) : canonD a = canonD b := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h | h⟩ := h
    · obtain ⟨l, h, -⟩ := h.trq hm
      exact tr_fo h hT
    · exact ev_fo _ T _ _ (Nat.lt_succ_self _) hT (tcv_valTy (h1 O hm).1) (tcv_valTy (h2 O hm).1) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem csame_fo {T : Ty} (hT : FoTy P T) {a b : Value} (h : CSame O P T a b) :
    canonD a = canonD b := sameW_fo world_self hT h

/-! ## The types -/

theorem ext_fo (hO : O.Sound) (hEC : O.ExtCoherent) {T : Ty} (hT : FoTy P T) {a b : Value}
    (ha : TCV O P T a) (hb : TCV O P T b) : O.ext_equal P a b = true ↔ canonD a = canonD b :=
  ext_canonD hO hEC (max (sizeOf a) (sizeOf b) + 1) T a b (by omega) (by omega) hT (tcv_valTy ha)
    (tcv_valTy hb)

theorem ext_tuple (hEC : O.ExtCoherent) {xs ys : List Value} :
    O.ext_equal P (.TupleV xs) (.TupleV ys) = all_ext_equal O P xs ys := by
  rw [ext_rhs hEC]
  simp only [Oracle.rhsWith, all_ext_equal_with_answer]

theorem ext_adt (hEC : O.ExtCoherent) {c d : Id} {t t' : List Ty} {xs ys : List Value}
    (hse : sort_equality P c = none) :
    O.ext_equal P (.ADTV c t xs) (.ADTV d t' ys) = true ↔ d = c ∧ all_ext_equal O P xs ys = true := by
  rw [ext_rhs hEC]
  simp only [Oracle.rhsWith, hse, all_ext_equal_with_answer, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

theorem all_ext_cons {x y : Value} {xs ys : List Value} :
    all_ext_equal O P (x :: xs) (y :: ys) = true ↔
      O.ext_equal P x y = true ∧ all_ext_equal O P xs ys = true := by
  simp only [all_ext_equal, Bool.and_eq_true]

variable [br]

/-- A value that the classes speak of: one of type-checked closures, the same as itself as a function
where the classes go by results. -/
def CVal (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop :=
  TCV O P T v ∧ (ByResults.on → PerS O P T v v)

/-- `CVal` position by position. -/
def CVals (O : Oracle) (P : Program) (Ts : List Ty) (vs : List Value) : Prop :=
  TCVL O P Ts vs ∧ (ByResults.on → PerL (fnSpec O P) Ts vs vs)

/-- Types that the semantics gives exactly the values that the classes speak of. -/
def ArgsVal (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ CVals O P Ts xs

theorem argsVal_off (off : ¬ByResults.on) {Ts : List Ty} (h : ArgsTold O P Ts) : ArgsVal O P Ts :=
  fun xs => (h xs).trans ⟨fun h => ⟨h, fun on => (off on).elim⟩, And.left⟩

theorem vals_cons {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value}
    (h : CVals O P (T :: Ts) (v :: vs)) : CVal O P T v ∧ CVals O P Ts vs := by
  obtain ⟨h1, h2⟩ := h
  cases h1 with | cons h t =>
  simp only [PerL] at h2
  exact ⟨⟨h, fun on => (h2 on).1⟩, t, fun on => (h2 on).2⟩

theorem val_tuple {Ts : List Ty} {v : Value} (h : CVal O P (.TupleType Ts) v) :
    ∃ xs, v = .TupleV xs ∧ CVals O P Ts xs := by
  obtain ⟨xs, rfl, hx⟩ := tcv_tuple h.1
  refine ⟨xs, rfl, hx, fun on => ?_⟩
  obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h.2 on)
  cases e1; cases e2; exact h

/-- The classes don't go by results: what the typing symbols of types with contracts say is known
for these classes only. -/
class NotByResults [br : ByResults] : Prop where
  off : ¬br.on

/-- Then the classes speak of all values of type-checked closures. -/
theorem CVal.off [NotByResults] {T : Ty} {v : Value} (h : TCV O P T v) : CVal O P T v :=
  ⟨h, fun on => (NotByResults.off on).elim⟩

theorem CVals.off [NotByResults] {Ts : List Ty} {vs : List Value} (h : TCVL O P Ts vs) :
    CVals O P Ts vs := ⟨h, fun on => (NotByResults.off on).elim⟩

theorem val_fo {T : Ty} (hT : FoTy P T) {v : Value} (h : TCV O P T v) : CVal O P T v :=
  ⟨h, fun _ => perT_self_fo hT h⟩

theorem SelfT.val {T : Ty} {v : Value} (h : SelfT O P T v) : CVal O P T v := h O world_self

/-- They are the values of a class. -/
theorem CVal.selfT {T : Ty} {v : Value} (h : CVal O P T v) : SelfT O P T v := selfT_of_tcv h.1 h.2

theorem CVals.selfTs {Ts : List Ty} {vs : List Value} (h : CVals O P Ts vs) : SelfTs O P Ts vs :=
  fun _ hW => ⟨tcvl_oracle h.1, fun on => world_on on hW ▸ h.2 on⟩

theorem csame_val {T : Ty} {a b : Value} (h : CSame O P T a b) : CVal O P T a ∧ CVal O P T b :=
  ⟨(csame_self h).1.val, (csame_self h).2.val⟩

theorem vals_iff_forall₂ : ∀ {Ts : List Ty} {xs : List Value},
    CVals O P Ts xs ↔ List.Forall₂ (fun x T => CVal O P T x) xs Ts
  | [], [] => ⟨fun _ => .nil, fun _ => ⟨.nil, fun _ => by simp only [PerL]⟩⟩
  | T :: Ts, x :: xs => by
    rw [List.forall₂_cons, ← vals_iff_forall₂ (Ts := Ts)]
    refine ⟨vals_cons, fun ⟨h, t⟩ => ⟨.cons h.1 t.1, fun on => ?_⟩⟩
    simp only [PerL]
    exact ⟨h.2 on, t.2 on⟩
  | [], _ :: _ => ⟨fun h => (by cases h.1), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h.1), fun h => (by cases h)⟩

/-- The fields of data. -/
theorem val_adt {s : Id} {tps : List Ty} {v : Value} (h : CVal O P (.ADTType s tps) v) :
    ∃ c xs Fs, v = .ADTV c tps xs ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      CVals O P (erase_all Fs) xs ∧ (ByResults.on → perTy P (.ADTType s tps) = true) := by
  obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt h.1
  refine ⟨c, xs, Fs, rfl, hF, ⟨hx, fun on => ?_⟩, fun on => perT_perTy (h.2 on)⟩
  cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
  · obtain ⟨-, _, _, _, _, e, -, hF', h⟩ := (perT_adt hf).1 (h.2 on)
    simp only [Value.ADTV.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hF] at hF'
    cases hF'
    exact perL_left h
  · exact perL_self_fo (foTys_all.1 (ctorTys_foTys hF hf)) hx

/-- The elements of sets, whose types are first-order where the classes go by results. -/
theorem val_set {T : Ty} {v : Value} (h : CVal O P (.SetType T) v) :
    ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, CVal O P T x) ∧ storedOk T t xs = true ∧
      (ByResults.on → FoTy P T) := by
  obtain ⟨t, xs, rfl, hx, ho⟩ := tcv_set h.1
  have hfo : ByResults.on → FoTy P T := fun on => by
    have h := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 (h.2 on)).1
    simpa only [foTy] using h
  exact ⟨t, xs, rfl, fun x hm => ⟨hx x hm, fun on => perT_self_fo (hfo on) (hx x hm)⟩, ho, hfo⟩

/-- The entries of maps, at a type of `perTy` where the classes go by results. -/
theorem val_map {K V : Ty} {v : Value} (h : CVal O P (.MapType K V) v) :
    ∃ k t xs d, v = .MapV k t xs d ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs → CVal O P K k ∧ CVal O P V w) ∧ CVal O P V d ∧
      (storedOk K k (map_keys xs) = true ∧ erase t = erase V) ∧
      (ByResults.on → perTy P (.MapType K V) = true) := by
  obtain ⟨k, t, xs, d, rfl, hx, hd, ho⟩ := tcv_map h.1
  have hp : ByResults.on → perTy P (.MapType K V) = true := fun on => (h.2 on).1
  have hK : ByResults.on → FoTy P K := fun on => by
    have h := hp on
    simp only [perTy, foTy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    exacts [h.1, h.1]
  have hs : ByResults.on → PerS O P V d d ∧ ∀ e ∈ xs, PerS O P V (entryVal e) (entryVal e) :=
    fun on => by
      cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
      · exact perT_map_self hf (h.2 on)
      · have hV : FoTy P V := by simp only [foTy, Bool.and_eq_true] at hf; exact hf.2
        exact ⟨perT_self_fo hV hd, fun ⟨k, w⟩ hm => perT_self_fo hV (hx k w hm).2⟩
  exact ⟨k, t, xs, d, rfl, fun k w hm => ⟨⟨(hx k w hm).1, fun on => perT_self_fo (hK on) (hx k w hm).1⟩,
    (hx k w hm).2, fun on => (hs on).2 _ hm⟩, ⟨hd, fun on => (hs on).1⟩, ho, hp⟩

/-- The first-order types, tuples of types of `ExtT`, types of functions to such types whose
parameters are of types that the semantics gives exactly the values that the classes speak of, and
datatypes without an equality of their own whose fields are of such types. The datatypes come as a
family `G` closed under fields: a field is of a datatype of `G`, which the values of the fields
reach by getting smaller, or of a type of `ExtT`. A datatype that comes back to itself through the
result of a function is not of `ExtT`: its extensional equality needn't be determined. -/
inductive ExtT (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : ExtT O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ExtT O P T) : ExtT O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hTs : ArgsVal O P Ts) (hU : ExtT O P U) :
      ExtT O P (.FunctionType Ts U)
  | adt (G : Ty → Prop) {T : Ty} (hT : G T)
      (hG : ∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false)
      (hF : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
        ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F → ExtT O P F) :
      ExtT O P T

/-- Function values of type-checked closures that are extensionally equal, as a leaf relation. -/
def extLeaf (O : Oracle) (P : Program) : LeafRel where
  rel Ts U b c := O.ext_equal P b c = true ∧ TCV O P (.FunctionType Ts U) b ∧
    TCV O P (.FunctionType Ts U) c ∧ ExtT O P (.FunctionType Ts U)
  syn := True

instance : Syn (some (extLeaf O P)) := ⟨fun _ h => by cases h; trivial⟩

theorem trq_extLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (extLeaf O P)) T a b) :
    TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1, h.2.2.1⟩⟩

theorem trlq_extLeaf {Ts : List Ty} {xs ys : List Value}
    (h : TRLq (· = O) P (some (extLeaf O P)) Ts xs ys) : TCVL O P Ts xs ∧ TCVL O P Ts ys :=
  trlq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1, h.2.2.1⟩⟩

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hE hEC

/-- Extensional equality of function values of type-checked closures, whose parameters are of types
that the semantics gives exactly the values that the classes speak of. -/
theorem ext_fn {Ts : List Ty} {U : Ty} (hTs : ArgsVal O P Ts) {f g : Value}
    (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g) :
    O.ext_equal P f g = true ↔ ∀ xs, CVals O P Ts xs →
      ((∀ a, ¬Has O P f xs a) ∧ ∀ a, ¬Has O P g xs a) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  obtain ⟨qs, c, e', rfl⟩ := tcv_closure hg
  rw [ext_equal_closure hO hE (hEC P _ _), tcv_params hO.toSoundRest hf]
  exact forall_congr' fun xs => imp_congr_left (hTs xs)

omit hEC hE in
include hTW in
theorem has_val {Ts : List Ty} {U : Ty} {f : Value} (hf : CVal O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : CVals O P Ts xs) {a : Value} (ha : Has O P f xs a) : CVal O P U a := by
  obtain ⟨n, ha⟩ := ha
  exact results_self (worlds_one (runs_of_sound hO hTW)) (fun _ h => h ▸ hf) (fun _ h => h ▸ hx) ha O rfl

omit hE in
/-- A value related to one that is extensionally equal to another is related to that one. -/
theorem trq_ext {T : Ty} (hT : ExtT O P T) : ∀ {a b c : Value},
    TRq (· = O) P (some (extLeaf O P)) T a b → O.ext_equal P b c = true → TCV O P T c →
      TRq (· = O) P (some (extLeaf O P)) T a c := by
  induction hT with
  | fo hT =>
    intro a b c h he hc
    exact .perm hT (tr_valTy h) (tcv_valTy hc)
      ((tr_fo h hT).trans ((ext_fo hO hEC hT (trq_extLeaf h).2 hc).1 he))
  | @tuple Ts hTs ih =>
    intro a b c h he hc
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨zs, rfl, hz⟩ := tcv_tuple hc
    rw [ext_tuple hEC] at he
    refine .tuple ?_
    clear h hc hTs
    induction Ts generalizing xs ys zs with
    | nil => cases hl; cases hz; exact .nil
    | cons T Ts ihl =>
      cases hl with | cons h t =>
      cases hz with | cons hc tc =>
      rw [all_ext_cons] at he
      exact .cons (ih _ (.head _) h he.1 hc) (ihl (fun T hT => ih T (.tail _ hT)) _ _ t _ tc he.2)
  | @fn Ts U hTs hU _ =>
    intro f g k h he hc
    have hb := trq_extLeaf h
    exact .comp (hs := trivial) h ⟨he, hb.2, hc, .fn hTs hU⟩ (tcv_closure hb.1) (tcv_closure hc)
  | @adt G T0 hT0 hG hF ih =>
    suffices key : ∀ n U a b c, sizeOf b < n → G U → TRq (· = O) P (some (extLeaf O P)) U a b →
        O.ext_equal P b c = true → TCV O P U c → TRq (· = O) P (some (extLeaf O P)) U a c from
      fun {_ _ _} h he hc => key _ _ _ _ _ (Nat.lt_succ_self _) hT0 h he hc
    intro n
    induction n with
    | zero => intro _ _ _ _ hs; omega
    | succ n ihn =>
    intro U a b c hs hU h he hc
    obtain ⟨s, tps, rfl, heq⟩ := hG hU
    obtain ⟨d, t, xs, ys, Fs, rfl, rfl, hFs, hl, -⟩ := tr_adt_cases h
    obtain ⟨_, _, _, e, -⟩ := tcv_adt (trq_extLeaf h).2
    cases e
    obtain ⟨d', zs, Fs', rfl, hFs', hz⟩ := tcv_adt hc
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)] at he
    obtain ⟨rfl, he⟩ := he
    rw [hFs] at hFs'
    cases hFs'
    simp only [Value.ADTV.sizeOf_spec] at hs
    refine .adt hFs ?_ (fun h => by simp [heq] at h) rfl
    have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys zs : List Value},
        (∀ y ∈ ys, sizeOf y < n) → TRLq (· = O) P (some (extLeaf O P)) Us xs ys →
        all_ext_equal O P ys zs = true → TCVL O P Us zs → TRLq (· = O) P (some (extLeaf O P)) Us xs zs := by
      intro Us
      induction Us with
      | nil => intro _ xs ys zs _ hl _ hz; cases hl; cases hz; exact .nil
      | cons F Us ihl =>
        intro hm xs ys zs hs hl he hz
        cases hl with | cons h t =>
        cases hz with | cons hc tc =>
        rw [all_ext_cons] at he
        refine .cons ?_ (ihl (fun F h => hm F (.tail _ h)) (fun y h => hs y (.tail _ h)) t he.2 tc)
        by_cases hg : G F
        · exact ihn _ _ _ _ (hs _ (.head _)) hg h he.1 hc
        · exact ih hU hFs (hm F (.head _)) hg h he.1 hc
    exact key _ (fun _ h => h) (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega) hl he hz

include hTW in
/-- Extensionally equal function values give related results at related arguments. -/
theorem extLeaf_ok (off : ¬ByResults.on) : LeafOk (· = O) P (some (extLeaf O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, ?_⟩
  rintro Ts U b c hbc xs ys hxy W hW n r hr
  cases hW
  obtain ⟨he, hb, hc, hT⟩ := hbc
  cases hT with
  | fo h => simp [FoTy, foTy] at h
  | adt G hT hG => obtain ⟨_, _, e, -⟩ := hG hT; cases e
  | fn hTs hU =>
  have hy := (trlq_extLeaf hxy).2
  have val : ∀ {T : Ty} {v : Value}, TCV O P T v → CVal O P T v := fun h => ⟨h, fun on => (off on).elim⟩
  rcases (ext_fn hO hEC hE hTs hb hc).1 he ys ⟨hy, fun on => (off on).elim⟩ with h | ⟨a, r', ⟨m, ha⟩, hr', hrr⟩
  · exact absurd ⟨n, hr⟩ (h.1 r)
  · cases apply_ok_unique hO hr ha
    have ht := (has_val hO hTW (val hc) ⟨hy, fun on => (off on).elim⟩ hr').1
    obtain ⟨N, hN⟩ := hr'
    exact ⟨N, r', fun m hm => (apply_mono_all hO hm c ys).ok hN,
      fun a ha => trq_ext hO hEC hU ha hrr ht⟩

include hTW in
/-- Extensional equality is symmetric. -/
theorem ext_symm {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value}, CVal O P T a → CVal O P T b →
    O.ext_equal P a b = true → O.ext_equal P b a = true := by
  induction hT with
  | fo hT =>
    intro a b ha hb he
    exact (ext_fo hO hEC hT hb.1 ha.1).2 ((ext_fo hO hEC hT ha.1 hb.1).1 he).symm
  | @tuple Ts hTs ih =>
    intro a b ha hb he
    obtain ⟨xs, rfl, hx⟩ := val_tuple ha
    obtain ⟨ys, rfl, hy⟩ := val_tuple hb
    rw [ext_tuple hEC] at he ⊢
    clear ha hb hTs
    induction Ts generalizing xs ys with
    | nil => cases hx.1; cases hy.1; exact he
    | cons T Ts ihl =>
      cases xs with | nil => cases hx.1 | cons x xs =>
      cases ys with | nil => cases hy.1 | cons y ys =>
      obtain ⟨hx, tx⟩ := vals_cons hx
      obtain ⟨hy, ty⟩ := vals_cons hy
      rw [all_ext_cons] at he ⊢
      exact ⟨ih _ (.head _) hx hy he.1, ihl (fun T hT => ih T (.tail _ hT)) _ tx _ ty he.2⟩
  | @fn Ts U hTs _ ih =>
    intro f g hf hg he
    rw [ext_fn hO hEC hE hTs hf.1 hg.1] at he
    rw [ext_fn hO hEC hE hTs hg.1 hf.1]
    intro xs hx
    rcases he xs hx with h | ⟨a, c, ha, hc, h⟩
    · exact .inl h.symm
    · exact .inr ⟨c, a, hc, ha, ih (has_val hO hTW hf hx ha) (has_val hO hTW hg hx hc) h⟩
  | @adt G T0 hT0 hG hF ih =>
    suffices key : ∀ n U a b, sizeOf a < n → G U → CVal O P U a → CVal O P U b →
        O.ext_equal P a b = true → O.ext_equal P b a = true from
      fun {_ _} ha hb he => key _ _ _ _ (Nat.lt_succ_self _) hT0 ha hb he
    intro n
    induction n with
    | zero => intro _ _ _ hs; omega
    | succ n ihn =>
    intro U a b hs hU ha hb he
    obtain ⟨s, tps, rfl, heq⟩ := hG hU
    obtain ⟨d, xs, Fs, rfl, hFs, hx, -⟩ := val_adt ha
    obtain ⟨d', ys, Fs', rfl, hFs', hy, -⟩ := val_adt hb
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)] at he
    obtain ⟨rfl, he⟩ := he
    rw [hFs] at hFs'
    cases hFs'
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)]
    refine ⟨rfl, ?_⟩
    simp only [Value.ADTV.sizeOf_spec] at hs
    have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys : List Value},
        (∀ x ∈ xs, sizeOf x < n) → CVals O P Us xs → CVals O P Us ys →
        all_ext_equal O P xs ys = true → all_ext_equal O P ys xs = true := by
      intro Us
      induction Us with
      | nil => intro _ xs ys _ hx hy he; cases hx.1; cases hy.1; exact he
      | cons F Us ihl =>
        intro hm xs ys hs hx hy he
        cases xs with | nil => cases hx.1 | cons x xs =>
        cases ys with | nil => cases hy.1 | cons y ys =>
        obtain ⟨hx, tx⟩ := vals_cons hx
        obtain ⟨hy, ty⟩ := vals_cons hy
        rw [all_ext_cons] at he ⊢
        refine ⟨?_, ihl (fun F h => hm F (.tail _ h)) (fun x h => hs x (.tail _ h)) tx ty he.2⟩
        by_cases hg : G F
        · exact ihn _ _ _ (hs _ (.head _)) hg hx hy he.1
        · exact ih hU hFs (hm F (.head _)) hg hx hy he.1
    exact key _ (fun _ h => h) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx hy he

include hTW in
/-- Values related both ways with the leaf relation of extensional equality are extensionally
equal. -/
theorem ext_of_trq (off : ¬ByResults.on) {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value},
    TRq (· = O) P (some (extLeaf O P)) T a b → TRq (· = O) P (some (extLeaf O P)) T b a →
      O.ext_equal P a b = true := by
  have hR := runs_of_sound (P := P) hO hTW
  have hl := extLeaf_ok hO hTW hEC hE off
  induction hT with
  | fo hT =>
    intro a b h _
    exact (ext_fo hO hEC hT (trq_extLeaf h).1 (trq_extLeaf h).2).2 (tr_fo h hT)
  | @tuple Ts hTs ih =>
    intro a b h0 h0'
    obtain ⟨xs, ys, rfl, rfl, h⟩ := tr_tuple_cases h0
    obtain ⟨_, _, e1, e2, h'⟩ := tr_tuple_cases h0'
    cases e1; cases e2
    rw [ext_tuple hEC]
    clear hTs h0 h0'
    induction Ts generalizing xs ys with
    | nil => cases h; simp only [all_ext_equal]
    | cons T Ts ihl =>
      cases h with | cons h t =>
      cases h' with | cons h' t' =>
      rw [all_ext_cons]
      exact ⟨ih _ (.head _) h h', ihl (fun T hT => @ih T (.tail _ hT)) _ _ t t'⟩
  | @fn Ts U hTs _ ih =>
    intro f g h h'
    rw [ext_fn hO hEC hE hTs (trq_extLeaf h).1 (trq_extLeaf h).2]
    intro xs hx
    by_cases hx' : ∃ a, Has O P f xs a
    · obtain ⟨a, n, ha⟩ := hx'
      obtain ⟨m, r, hr, hab⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h (tcvl_tr hx.1) ha
      obtain ⟨m', a', ha', hba⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx.1) hr
      cases hR.uniq ha ha'
      exact .inr ⟨a, r, ⟨n, ha⟩, ⟨m, hr⟩, ih hab hba⟩
    · exact .inl ⟨fun a ha => hx' ⟨a, ha⟩, fun r ⟨n, hr⟩ =>
        let ⟨m, a, ha, _⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx.1) hr; hx' ⟨a, m, ha⟩⟩
  | @adt G T0 hT0 hG hF ih =>
    suffices key : ∀ n U a b, sizeOf a < n → G U → TRq (· = O) P (some (extLeaf O P)) U a b →
        TRq (· = O) P (some (extLeaf O P)) U b a → O.ext_equal P a b = true from
      fun {_ _} h h' => key _ _ _ _ (Nat.lt_succ_self _) hT0 h h'
    intro n
    induction n with
    | zero => intro _ _ _ hs; omega
    | succ n ihn =>
    intro U a b hs hU h h'
    obtain ⟨s, tps, rfl, heq⟩ := hG hU
    obtain ⟨d, t, xs, ys, Fs, rfl, rfl, hFs, hl, -⟩ := tr_adt_cases h
    obtain ⟨_, _, _, _, Fs', e1, e2, hFs', hl', -⟩ := tr_adt_cases h'
    cases e1
    cases e2
    rw [hFs] at hFs'
    cases hFs'
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)]
    refine ⟨rfl, ?_⟩
    simp only [Value.ADTV.sizeOf_spec] at hs
    have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys : List Value},
        (∀ x ∈ xs, sizeOf x < n) → TRLq (· = O) P (some (extLeaf O P)) Us xs ys →
        TRLq (· = O) P (some (extLeaf O P)) Us ys xs → all_ext_equal O P xs ys = true := by
      intro Us
      induction Us with
      | nil => intro _ xs ys _ h _; cases h; simp only [all_ext_equal]
      | cons F Us ihl =>
        intro hm xs ys hs h h'
        cases h with | cons h t =>
        cases h' with | cons h' t' =>
        rw [all_ext_cons]
        refine ⟨?_, ihl (fun F h => hm F (.tail _ h)) (fun x h => hs x (.tail _ h)) t t'⟩
        by_cases hg : G F
        · exact ihn _ _ _ (hs _ (.head _)) hg h h'
        · exact ih hU hFs (hm F (.head _)) hg h h'
    exact key _ (fun _ h => h) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl hl'

include hTW in
/-- The leaf relation of extensional equality relates values both ways. -/
theorem extLeaf_symm (off : ¬ByResults.on) : LeafSymm (· = O) P (some (extLeaf O P)) := fun _ _ _ h =>
  trq_symm_of h (fun L hL => by
    cases hL
    refine ⟨fun Ts U a b c hab hba hbc => ?_, fun hs => absurd trivial hs⟩
    obtain ⟨he, hb, hc, hT⟩ := hbc
    have ha := (trq_extLeaf hab).1
    exact trq_ext hO hEC hT (trq_ext hO hEC hT (tcv_tr hc) (ext_symm hO hTW hEC hE hT
        ⟨hb, fun on => (off on).elim⟩ ⟨hc, fun on => (off on).elim⟩ he) hb)
      (ext_of_trq hO hTW hEC hE off hT hba hab) ha)

include hTW in
/-- Values of one class are extensionally equal. -/
theorem ext_of_csame {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value}, CSame O P T a b →
    O.ext_equal P a b = true := by
  induction hT with
  | fo hT =>
    intro a b hc
    exact (ext_fo hO hEC hT (csame_self hc).1.tcv (csame_self hc).2.tcv).2 (csame_fo hT hc)
  | @tuple Ts hTs ih =>
    intro a b hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := csame_tuple_inv hc
    rw [ext_tuple hEC]
    clear hc hTs
    induction Ts generalizing xs ys with
    | nil => cases xs <;> cases ys <;> first | (simp only [all_ext_equal]; done) | exact h.elim
    | cons T Ts ihl =>
      cases xs <;> cases ys <;> try exact h.elim
      rw [all_ext_cons]
      exact ⟨ih _ (.head _) h.1, ihl (fun T hT => ih T (.tail _ hT)) _ _ h.2⟩
  | @fn Ts U hTs _ ih =>
    intro f g hc
    rw [ext_fn hO hEC hE hTs (csame_self hc).1.tcv (csame_self hc).2.tcv]
    intro xs hx
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW (hx.selfTs) hc
    by_cases hx : ∃ a, Has O P f xs a
    · obtain ⟨a, n, ha⟩ := hx
      obtain ⟨m, r, hr, hab⟩ := h1 n a ha
      exact .inr ⟨a, r, ⟨n, ha⟩, ⟨m, hr⟩, ih hab⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun r ⟨n, hr⟩ =>
        let ⟨m, a, ha, _⟩ := h2 n r hr; hx ⟨a, m, ha⟩⟩
  | @adt G T0 hT0 hG hF ih =>
    suffices key : ∀ n U a b, sizeOf a < n → G U → CSame O P U a b → O.ext_equal P a b = true from
      fun {_ _} hc => key _ _ _ _ (Nat.lt_succ_self _) hT0 hc
    intro n
    induction n with
    | zero => intro _ _ _ hs; omega
    | succ n ihn =>
    intro U a b hs hU hc
    obtain ⟨s, tps, rfl, heq⟩ := hG hU
    obtain ⟨d, xs, ys, Fs, rfl, rfl, hFs, h⟩ := csame_adt_inv hc
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)]
    refine ⟨rfl, ?_⟩
    simp only [Value.ADTV.sizeOf_spec] at hs
    have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys : List Value},
        (∀ x ∈ xs, sizeOf x < n) → RelTs (CSame O P) Us xs ys → all_ext_equal O P xs ys = true := by
      intro Us
      induction Us with
      | nil => intro _ xs ys _ h; cases xs <;> cases ys <;> first | (simp only [all_ext_equal]; done) | exact h.elim
      | cons F Us ihl =>
        intro hm xs ys hs h
        cases xs <;> cases ys <;> try exact h.elim
        rw [all_ext_cons]
        refine ⟨?_, ihl (fun F h => hm F (.tail _ h)) (fun x h => hs x (.tail _ h)) h.2⟩
        by_cases hg : G F
        · exact ihn _ _ _ (hs _ (.head _)) hg h.1
        · exact ih hU hFs (hm F (.head _)) hg h.1
    exact key _ (fun _ h => h) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) h

include hTW in
/-- Where the classes go by results, extensionally equal values are the same as functions. -/
theorem per_of_ext (on : ByResults.on) {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value}, CVal O P T a →
    CVal O P T b → O.ext_equal P a b = true → PerS O P T a b := by
  induction hT with
  | fo hT =>
    intro a b ha hb he
    exact perT_of_fo _ _ _ hT (tcv_valTy ha.1) (tcv_valTy hb.1) ((ext_fo hO hEC hT ha.1 hb.1).1 he)
  | @tuple Ts hTs ih =>
    intro a b ha hb he
    obtain ⟨xs, rfl, hx⟩ := val_tuple ha
    obtain ⟨ys, rfl, hy⟩ := val_tuple hb
    rw [ext_tuple hEC] at he
    refine perT_tuple.2 ⟨xs, ys, rfl, rfl, ?_⟩
    clear ha hb hTs
    induction Ts generalizing xs ys with
    | nil => cases hx.1; cases hy.1; simp only [PerL]
    | cons T Ts ihl =>
      cases xs with | nil => cases hx.1 | cons x xs =>
      cases ys with | nil => cases hy.1 | cons y ys =>
      obtain ⟨hx, tx⟩ := vals_cons hx
      obtain ⟨hy, ty⟩ := vals_cons hy
      rw [all_ext_cons] at he
      simp only [PerL]
      exact ⟨ih _ (.head _) hx hy he.1, ihl (fun T hT => ih T (.tail _ hT)) _ tx _ ty he.2⟩
  | @fn Ts U hTs _ ih =>
    intro f g hf hg he
    rw [ext_fn hO hEC hE hTs hf.1 hg.1] at he
    have hf' := perT_fn (hf.2 on)
    have hg' := perT_fn (hg.2 on)
    refine perT_fn_intro (perT_perTy (hf.2 on)) hf'.1 hg'.1
      fun xs ys hxy => (hf'.2.2 xs ys hxy).trans (perT_trans U) ?_
    have hy : CVals O P Ts ys := ⟨perL_tcvl (perL_symm hxy), fun _ => perL_right hxy⟩
    refine ⟨(hf'.2.2 ys ys (perL_right hxy)).1, fun n r hr => ?_, fun m r hr => ?_⟩ <;>
      rcases he ys hy with h | ⟨a, c, ha, hc, h⟩
    · exact absurd ⟨n, hr⟩ (h.1 r)
    · have hp := ih (has_val hO hTW hf hy ha) (has_val hO hTW hg hy hc) h
      obtain ⟨_, ha⟩ := ha
      obtain ⟨m, hc⟩ := hc
      cases apply_ok_unique hO hr ha
      exact ⟨m, c, hc, hp⟩
    · exact absurd ⟨m, hr⟩ (h.2 r)
    · have hp := ih (has_val hO hTW hf hy ha) (has_val hO hTW hg hy hc) h
      obtain ⟨n, ha⟩ := ha
      obtain ⟨_, hc⟩ := hc
      cases apply_ok_unique hO hr hc
      exact ⟨n, a, ha, hp⟩
  | @adt G T0 hT0 hG hF ih =>
    suffices key : ∀ n U a b, sizeOf a < n → G U → CVal O P U a → CVal O P U b →
        O.ext_equal P a b = true → PerS O P U a b from
      fun {_ _} ha hb he => key _ _ _ _ (Nat.lt_succ_self _) hT0 ha hb he
    intro n
    induction n with
    | zero => intro _ _ _ hs; omega
    | succ n ihn =>
    intro U a b hs hU ha hb he
    obtain ⟨s, tps, rfl, heq⟩ := hG hU
    obtain ⟨d, xs, Fs, rfl, hFs, hx, -⟩ := val_adt ha
    obtain ⟨d', ys, Fs', rfl, hFs', hy, -⟩ := val_adt hb
    rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)] at he
    obtain ⟨rfl, he⟩ := he
    rw [hFs] at hFs'
    cases hFs'
    refine perT_adt_intro (perT_perTy (ha.2 on)) hFs ha.1 hb.1 ?_
    simp only [Value.ADTV.sizeOf_spec] at hs
    have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys : List Value},
        (∀ x ∈ xs, sizeOf x < n) → CVals O P Us xs → CVals O P Us ys →
        all_ext_equal O P xs ys = true → PerL (fnSpec O P) Us xs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys _ hx hy _; cases hx.1; cases hy.1; simp only [PerL]
      | cons F Us ihl =>
        intro hm xs ys hs hx hy he
        cases xs with | nil => cases hx.1 | cons x xs =>
        cases ys with | nil => cases hy.1 | cons y ys =>
        obtain ⟨hx, tx⟩ := vals_cons hx
        obtain ⟨hy, ty⟩ := vals_cons hy
        rw [all_ext_cons] at he
        simp only [PerL]
        refine ⟨?_, ihl (fun F h => hm F (.tail _ h)) (fun x h => hs x (.tail _ h)) tx ty he.2⟩
        by_cases hg : G F
        · exact ihn _ _ _ (hs _ (.head _)) hg hx hy he.1
        · exact ih hU hFs (hm F (.head _)) hg hx hy he.1
    exact key _ (fun _ h => h) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx hy he

include hTW in
/-- Where the program compares functions by their values, values that the classes speak of are
extensionally equal exactly when they are of one class. -/
theorem ext_iff_csame {T : Ty} (hT : ExtT O P T) {a b : Value} (ha : CVal O P T a)
    (hb : CVal O P T b) : O.ext_equal P a b = true ↔ CSame O P T a b := by
  refine ⟨fun h => ?_, ext_of_csame hO hTW hEC hE hT⟩
  by_cases on : ByResults.on
  · exact (csame_iff_per on hO hTW).2 (per_of_ext hO hTW hEC hE on hT ha hb h)
  · exact .step (cstep_ext hE (ha.selfT) (hb.selfT) (.tr _ (leafOks_one (extLeaf_ok hO hTW hEC hE on)
        (extLeaf_symm hO hTW hEC hE on))
      (trq_ext hO hEC hT (tcv_tr ha.1) h hb.1)
      (trq_ext hO hEC hT (tcv_tr hb.1) (ext_symm hO hTW hEC hE hT ha hb h) ha.1)))

include hTW in
/-- A type-checked function value with the results of another at every argument is of its class. -/
theorem csame_of_results {T : Ty} (hT : ExtT O P T) {f g : Value} (hf : CVal O P T f)
    (hg : CVal O P T g) (hfc : ∃ ps b e, f = .ClosureV ps b e)
    (h : ∀ xs a, Has O P g xs a ↔ Has O P f xs a) : CSame O P T g f := by
  rw [← ext_iff_csame hO hTW hEC hE hT hg hf]
  cases hT with
  | fo hT =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    exact absurd (fo_no_closure hT (tcv_valTy hf.1)) (by simp [contains_function])
  | tuple _ =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    obtain ⟨_, h, -⟩ := tcv_tuple hf.1
    cases h
  | adt G hT hG =>
    obtain ⟨_, _, rfl, -⟩ := hG hT
    obtain ⟨ps, b, e, rfl⟩ := hfc
    obtain ⟨_, _, _, h, -⟩ := tcv_adt hf.1
    cases h
  | fn hTs hU =>
    rw [ext_fn hO hEC hE hTs hg.1 hf.1]
    intro xs hx
    by_cases hx' : ∃ a, Has O P f xs a
    · obtain ⟨a, ha⟩ := hx'
      exact .inr ⟨a, a, (h xs a).2 ha, ha, ext_of_csame hO hTW hEC hE hU
        (.step (cstep_self ((has_val hO hTW hf hx ha).selfT)))⟩
    · exact .inl ⟨fun a ha => hx' ⟨a, (h xs a).1 ha⟩, fun a ha => hx' ⟨a, ha⟩⟩

end

end Inox.Joined
