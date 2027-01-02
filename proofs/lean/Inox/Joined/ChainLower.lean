/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChainCodes
public import Inox.Joined.FullCodes
public import Inox.Joined.LeafTcv
public import Inox.Joined.OneType
public import Inox.Joined.Read
public import Inox.Joined.Stored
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
# Lowering along types respects classes

With codes that give function values of one step of a class one code (`CStep`), `lowerT` lowers
the values of one class at a type to one value: through tuples and data values position by
position, at function types by the codes. The other types are left to a hypothesis, which holds
where their lowering codes what they hold by classes too.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults}

theorem tr_tuple_inv {Ts : List Ty} {xs ys : List Value}
    (h : TR Ws P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : TRL Ws P Ts xs ys := by
  obtain ⟨_, _, h1, h2, h⟩ := tr_tuple_cases h
  cases h1; cases h2; exact h

theorem selfT_tuple {Ts : List Ty} {xs : List Value} (h : SelfT O P (.TupleType Ts) (.TupleV xs)) :
    SelfTs O P Ts xs := by
  refine ⟨?_, fun on W hW => ?_⟩
  · obtain ⟨_, h1, h⟩ := tcv_tuple h.1
    cases h1; exact h
  · obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h.2 on W hW)
    cases e1; cases e2; exact h

theorem perL_self_fo {S : FnSpec O P} : ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, FoTy P T) →
    (∀ T ∈ Ts, FoKeysB P T) → TCVL O P Ts xs → PerL S Ts xs xs
  | _, _, _, _, .nil => by simp only [PerL]
  | _, _, hT, hk, .cons h t => by
    simp only [PerL]
    exact ⟨perT_self_fo (hT _ (.head _)) (hk _ (.head _)) h,
      perL_self_fo (fun T h => hT T (.tail _ h)) (fun T h => hk T (.tail _ h)) t⟩

theorem selfT_adt {s : Id} {tps Fs : List Ty} {c : Id} {t : List Ty} {xs : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : SelfT O P (.ADTType s tps) (.ADTV c t xs)) :
    SelfTs O P (erase_all Fs) xs := by
  obtain ⟨_, _, Fs', h1, hF', ht⟩ := tcv_adt h.1
  cases h1; rw [hF] at hF'; cases hF'
  refine ⟨ht, fun on W hW => ?_⟩
  have h := h.2 on W hW
  rcases (em (foI P (.ADTType s tps))).symm with hf | hf
  · obtain ⟨-, _, _, _, _, e, -, hF'', hl⟩ := (perT_adt hf).1 h
    simp only [Value.ADTV.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hF] at hF''
    cases hF''
    exact perL_left hl
  · have hp := perTy_fields (perT_perTy h) hf.1 hF
    obtain rfl := world_on on hW
    exact perL_self_foI (foTys_all.1 (ctorTys_foTys hF hf.1)) (FoKeys.ctorTys hF hf.2) hp ht

theorem selfTs_cons {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfTs O P (T :: Ts) (x :: xs)) : SelfT O P T x ∧ SelfTs O P Ts xs :=
  selfsW_consE h

/-- `TCV` at a type is `TCV` at the type that its refinements refine. -/
theorem tcv_to_unref {A : Ask} : ∀ {T : Ty} {v : Value}, TCVA A P T v → TCVA A P (unrefTy T) v
  | .RefinementType _ T _, v, h => by
    simp only [unrefTy]
    cases h with
    | base h => simp [baseV] at h
    | refine h => exact tcv_to_unref h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .PropType, _, h | .PiType .., _, h
  | .SigmaType .., _, h | .ADTType .., _, h => by simpa only [unrefTy] using h

theorem foTy_unrefTy {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, foTy ss E T = true →
    foTy ss E (unrefTy T) = true
  | .RefinementType _ T _, h => by simp only [unrefTy]; exact foTy_unrefTy (by simpa only [foTy] using h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType .., h | .FPType .., h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType .., h | .FunctionType .., h | .PropType, h | .PiType .., h
  | .SigmaType .., h | .ADTType .., h => by simpa only [unrefTy] using h

/-- The key check of a type is that of the type that its refinements refine. -/
theorem unref_foKeysB {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty),
    foKeys cs ss (unrefTy T) = foKeys cs ss T
  | .RefinementType _ T _ => by simp only [unrefTy]; rw [unref_foKeysB T]; simp [foKeys, keyCTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType .. | .FPType .. | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .SetType _ | .BagType _ | .MapType .. | .FunctionType ..
  | .PropType | .PiType .. | .SigmaType .. | .ADTType .. => rfl

/-- A value of a class at a type is one at the type that its refinements refine. -/
theorem selfT_unref {T : Ty} {v : Value} (h : SelfT O P T v) : SelfT O P (unrefTy T) v :=
  ⟨tcv_to_unref h.1, fun on W hW => by
    by_cases hr : ∃ x U p, T = .RefinementType x U p
    · obtain ⟨x, U, p, rfl⟩ := hr
      have hp := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 (h.2 on W hW)).2.1
      obtain rfl := world_on on hW
      exact perT_self_fo (foTy_unrefTy (perFo_fo hp))
        (by rw [FoKeysB, unref_foKeysB]; exact perFo_keysB hp) (tcv_to_unref h.1)
    · have : unrefTy T = T := by
        cases T <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hr
      rw [this]; exact h.2 on W hW⟩

theorem lowerT_unref {cd : Ty → Value → Int} {K : Id → List Ty → Option Id} : ∀ (T : Ty) (v : Value),
    lowerT (pCs P) (pSs P) cd K (unrefTy T) v = lowerT (pCs P) (pSs P) cd K T v
  | .RefinementType _ T _, v => by simp only [unrefTy, lowerT]; exact lowerT_unref T v
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType .., _ | .FPType .., _ | .RoundingModeType, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType .., _ | .FunctionType .., _
  | .PropType, _ | .PiType .., _ | .SigmaType .., _ | .ADTType .., _ => rfl

/-- A value related at a type of function values is a closure. -/
theorem clo_of_tr_fn {As : List Ty} {U : Ty} {a b : Value} (h : TR Ws P (.FunctionType As U) a b) :
    ∃ ps bd e, a = .ClosureV ps bd e := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | fo _ _ _ _ _ _ _ _ _ hf _ => exact hf
  | clo => exact ⟨_, _, _, rfl⟩
  | perm hT | permK hT => simp [foTy] at hT

/-! ## Lowering along erased types -/

/-- The type and value shapes along which `lowerT` does not lower as `lowerV` with the codes of
the type. -/
def lowSpec : Ty → Value → Bool
  | .TupleType _, .TupleV _ | .ADTType _ _, .ADTV _ _ _ | .FunctionType _ _, .ClosureV _ _ _
  | .RefinementType _ _ _, _ | .SigmaType _ _, .TupleV _ | .PiType _ _, .ClosureV _ _ _ => true
  | _, _ => false

theorem lowerT_dflt {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} {v : Value} (h : lowSpec T v = false) :
    lowerT cs ss cd K T v = lowerV (cd T) K v := by
  cases T <;> cases v <;> simp_all [lowSpec, lowerT]

theorem lowSpec_erase {T : Ty} {v : Value} (h : lowSpec T v = false) : lowSpec (erase T) v = false := by
  cases T <;> cases v <;> simp_all [lowSpec, erase]

section
variable {cs : List Constructor} {ss : List ADTSort} {c : Ty → Value → Int} {K : Id → List Ty → Option Id}

theorem ctorTys_erase_none {s d : Id} {tps : List Ty} (h : ctorTys cs ss s tps d = none) :
    ctorTys cs ss s (erase_all tps) d = none := by
  unfold ctorTys at h ⊢
  split at h
  · split at h
    · cases h
    · simp_all [erase_all_len]
  · first | rfl

mutual
/-- With codes that read only the erased type, lowering along a type is lowering along its
erasure. -/
theorem lowerT_erase (T : Ty) (v : Value) :
    lowerT cs ss (fun T => c (erase T)) K T v = lowerT cs ss (fun T => c (erase T)) K (erase T) v := by
  by_cases hs : lowSpec T v = true
  · cases T
    case RefinementType x T p =>
      rw [show erase (Ty.RefinementType x T p) = erase T from rfl]
      simp only [lowerT]
      exact lowerT_erase T v
    all_goals cases v <;> simp [lowSpec] at hs
    case TupleType.TupleV Ts vs =>
      simp only [lowerT, erase]; rw [lowerTs_erase Ts vs]
    case SigmaType.TupleV ps U vs => simp only [lowerT, erase]
    case FunctionType.ClosureV Ts U ps b e => simp only [lowerT, erase, erase_erase, erase_all_erase_all]
    case PiType.ClosureV qs U ps b e => simp only [lowerT, erase, lowerV, erase_erase, erase_all_erase_params]
    case ADTType.ADTV s tps d t vs =>
      simp only [erase]
      cases h : ctorTys cs ss s tps d with
      | some Fs =>
        obtain ⟨Fs', h', he⟩ := ctorTys_erase h
        simp only [lowerT, h, h']
        rw [lowerTs_erase Fs vs, lowerTs_erase Fs' vs, he]
      | none =>
        simp only [lowerT, h, ctorTys_erase_none h, erase, erase_all_erase_all]
  · simp only [Bool.not_eq_true] at hs
    rw [lowerT_dflt hs, lowerT_dflt (lowSpec_erase hs)]
    simp only [erase_erase]
termination_by (sizeOf v, sizeOf T)
decreasing_by all_goals simp_wf; omega

theorem lowerTs_erase (Ts : List Ty) (vs : List Value) :
    lowerTs cs ss (fun T => c (erase T)) K Ts vs =
      lowerTs cs ss (fun T => c (erase T)) K (erase_all Ts) vs := by
  match Ts, vs with
  | T :: Ts, v :: vs =>
    simp only [erase_all_cons, lowerTs]; rw [lowerT_erase T v, lowerTs_erase Ts vs]
  | [], vs => rfl
  | _ :: _, [] => simp [lowerTs]
termination_by (sizeOf vs, 0)
decreasing_by all_goals simp_wf; omega
end

end

/-- Equivalent values of type-checked closures of a type are lowered alike at the type,
where function values of one step of a class have one code, and values of the types that are
neither of tuples, nor of data, nor of function values are lowered alike. `A` and `Q` are what is
known of the types and of the values, which their parts keep. -/
theorem lowerT_ev {c : Ty → Value → Int} {K : Id → List Ty → Option Id} {A : Ty → Prop} {Q : Value → Prop}
    (hAt : ∀ Ts, A (.TupleType Ts) → ∀ T ∈ Ts, A T)
    (hAd : ∀ s tps c Fs, A (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
      ∀ T ∈ erase_all Fs, A T)
    (hAr : ∀ T, A T → A (unrefTy T))
    (hQt : ∀ xs, Q (.TupleV xs) → ∀ x ∈ xs, Q x) (hQd : ∀ c t xs, Q (.ADTV c t xs) → ∀ x ∈ xs, Q x)
    (hF : ∀ Ts U a b, A (.FunctionType Ts U) → CStep O P (.FunctionType Ts U) a b →
      c (erase (.FunctionType Ts U)) a = c (erase (.FunctionType Ts U)) b)
    (hX : ∀ T a b, Q a → TR (World O P) P T a a → TR (World O P) P T b b → Inox.Equivalent.EV a b → (∀ Ts, T ≠ .TupleType Ts) →
      (∀ s tps, T ≠ .ADTType s tps) → (∀ Ts U, T ≠ .FunctionType Ts U) →
      (∀ x U p, T ≠ .RefinementType x U p) →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
        lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b) :
    ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → A T → Q a → SelfT O P T a → SelfT O P T b →
      Inox.Equivalent.EV a b →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
        lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | 0, _, _, _, hs, _, _, _, _, _ => by omega
  | s + 1, T0, a, b, hs, hA, hQ, ha, hb, h => by
    have hLs : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        (∀ T ∈ Ts, A T) → (∀ x ∈ xs, Q x) → SelfTs O P Ts xs → SelfTs O P Ts ys →
        Inox.Equivalent.EVs xs ys →
        lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs =
          lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ hx hy _; cases hx.1; cases hy.1; rfl
      | cons U Us ihs =>
        intro xs ys hsz hU hq hx hy he
        cases hx.1 with | cons _ _ =>
        cases hy.1 with | cons _ _ =>
        obtain ⟨h1, t1⟩ := selfTs_cons hx
        obtain ⟨h2, t2⟩ := selfTs_cons hy
        have he' : equiv_values _ _ = true := he
        unfold equiv_values at he'
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he'
        simp only [lowerTs]
        rw [lowerT_ev hAt hAd hAr hQt hQd hF hX s U _ _ (hsz _ List.mem_cons_self)
            (hU _ List.mem_cons_self) (hq _ List.mem_cons_self) h1 h2 e1,
          ihs _ _ (fun z hz => hsz z (List.mem_cons_of_mem _ hz))
            (fun z hz => hU z (List.mem_cons_of_mem _ hz))
            (fun z hz => hq z (List.mem_cons_of_mem _ hz)) t1 t2 e2]
    have hsz : ∀ {xs : List Value}, sizeOf xs < s → ∀ x ∈ xs, sizeOf x < s := fun h x hx => by
      have := List.sizeOf_lt_of_mem hx; omega
    obtain ⟨-, -, hnr⟩ :=
      unref_fo_valTy (cs := pCs P) (ss := pSs P) (E := foSorts (pCs P) (pSs P)) T0 a
    rw [← lowerT_unref T0 a, ← lowerT_unref T0 b]
    replace ha : SelfT O P (unrefTy T0) a := selfT_unref ha
    replace hb : SelfT O P (unrefTy T0) b := selfT_unref hb
    replace hA := hAr _ hA
    generalize unrefTy T0 = T at ha hb hA hnr
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, xs', e1, e2, -⟩ := tr_tuple_cases ha.tr
      obtain ⟨ys, ys', e3, e4, -⟩ := tr_tuple_cases hb.tr
      subst e1 e3
      cases e2; cases e4
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [lowerT]
      rw [hLs Ts _ _ (hsz (by omega)) (hAt _ hA) (hQt _ hQ)
        (selfT_tuple ha) (selfT_tuple hb) he]
    | ADTType st tps =>
      obtain ⟨k, t, xs, xs', Fs, e1, e2, hF1, -, -⟩ := tr_adt_cases ha.tr
      obtain ⟨k', t', ys, ys', Fs', e3, e4, hF2, -, -⟩ := tr_adt_cases hb.tr
      subst e1 e3
      cases e2; cases e4
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      rw [hF1] at hF2; cases hF2
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [lowerT, hF1]
      rw [lowerTs_erase Fs, lowerTs_erase Fs,
        hLs _ _ _ (hsz (by omega)) (hAd _ _ _ _ hA hF1) (hQd _ _ _ hQ)
          (selfT_adt hF1 ha) (selfT_adt hF1 hb) he]
    | FunctionType Ts U =>
      obtain ⟨ps, bd, e, rfl⟩ := clo_of_tr_fn ha.tr
      obtain ⟨ps', bd', e', rfl⟩ := clo_of_tr_fn hb.tr
      simp only [lowerT]
      rw [hF _ _ _ _ hA ⟨ha, hb, .inr h⟩]
    | RefinementType x U p => exact absurd rfl (hnr x U p)
    | _ => exact hX _ _ _ hQ ha.tr hb.tr h (by simp) (by simp) (by simp) hnr

/-! ## Codes by classes -/

variable [br]

/-- Values of one class at a type without refinements. -/
def CCls (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop :=
  erase T = T ∧ CSame O P T a b

theorem ccls_per : Full.Per (CCls O P) := ⟨fun h => ⟨h.1, .symm h.2⟩, fun h h' => ⟨h.1, .trans h.2 h'.2⟩⟩

theorem csame_per : Full.Per (CSame O P) := ⟨.symm, .trans⟩

theorem ccls_self [EvalAdmits (.admitted O P) P] {T : Ty} {v : Value} : CCls O P T v v ↔ erase T = T ∧ SelfT O P T v :=
  ⟨fun h => ⟨h.1, (csame_self h.2).1⟩, fun h => ⟨h.1, .step (cstep_self h.2)⟩⟩

/-- A value has one type without refinements. -/
theorem ccls_uniq [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) {T T' : Ty} {v : Value} (h : CCls O P T v v) (h' : CCls O P T' v v) :
    T = T' :=
  have h := ccls_self.1 h
  have h' := ccls_self.1 h'
  tcv_uniq hO h.2.tcv h'.2.tcv h.1 h'.1

open Classical in
/-- The code of a value used at the type `T`: that of its class at `T`, where it is a value of
type-checked closures of `T`, and at the type that it has otherwise (`Full.fullCode`). -/
noncomputable def chainCodeT (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if erase T = T then Full.fullCode (CCls O P) (ByResults.full · = true) Inox.Countable.valueCode T v
  else Full.classCode (CSame O P) (fun _ => False) Inox.Countable.valueCode T v

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeT_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCodeT O P T v = chainCodeT O P T w := by
  unfold chainCodeT
  split
  · next hT => exact Full.fullCode_eq ccls_per ⟨hT, h⟩
  · exact Full.classCode_eq csame_per h

theorem chainCodeT_full {T : Ty} (hT : erase T = T) (v : Value) : chainCodeT O P T v =
    Full.fullCode (CCls O P) (ByResults.full · = true) Inox.Countable.valueCode T v := by
  unfold chainCodeT
  exact ite_eq_left hT

/-- Values of a type that have one code, taken at any types, are of one class of their type. -/
theorem chainCodeT_inv [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) {T T' A : Ty} {v w : Value} (hT : erase T = T) (hT' : erase T' = T')
    (hA : erase A = A) (h : chainCodeT O P T v = chainCodeT O P T' w) (hv : SelfT O P A v)
    (hw : SelfT O P A w) : CSame O P A v w := by
  rw [chainCodeT_full hT, chainCodeT_full hT'] at h
  exact (Full.fullCode_inv ccls_per (ccls_uniq hO) Inox.Countable.valueCode_inj h (ccls_self.2 ⟨hA, hv⟩)
    (ccls_self.2 ⟨hA, hw⟩)).2

/-- There are values of infinitely many classes at `T`. -/
def InfT (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∃ g : Nat → Value, (∀ n, SelfT O P T (g n)) ∧ ∀ m n, CSame O P T (g m) (g n) → m = n

/-- Codes of classes of values. -/
structure ClassCodes (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop where
  /-- two values of a type that have one code, taken at any types, are of one class of their type -/
  same : ∀ {T T' A : Ty} {u w : Value}, cd T u = cd T' w → SelfT O P (erase A) u → SelfT O P (erase A) w →
    CSame O P (erase A) u w
  /-- a value that has the code of one of a type is of a type too, unless all integers are codes of
  the type -/
  typed : ∀ {T T' A : Ty} {u w : Value}, cd T u = cd T' w → SelfT O P (erase A) w →
    ByResults.full (erase A) = false → ∃ B, erase B = B ∧ SelfT O P B u
  /-- each integer is the code of a value of a type of `ByResults.full` -/
  full : ∀ {A : Ty}, ByResults.full (erase A) = true → InfT O P (erase A) → ∀ j,
    ∃ w, SelfT O P (erase A) w ∧ cd A w = j

/-- The codes by classes at the erased type. -/
theorem classCodes_chain [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) : ClassCodes O P (fun T => chainCodeT O P (erase T)) where
  same h := chainCodeT_inv hO (erase_erase _) (erase_erase _) (erase_erase _) h
  typed {T T' A u w} h hw hA := by
    simp only [chainCodeT_full (erase_erase _)] at h
    obtain ⟨B, hB⟩ := Full.fullCode_typed (ccls_uniq hO) h (ccls_self.2 ⟨erase_erase A, hw⟩)
      fun hf => by simp [hf.1] at hA
    exact ⟨B, ccls_self.1 hB⟩
  full {A} hf hi j := by
    obtain ⟨g, hg, hi⟩ := hi
    obtain ⟨w, hw, hj⟩ := Full.fullCode_onto (F := (ByResults.full · = true)) (n := Inox.Countable.valueCode)
      (ccls_per (O := O) (P := P)) hf ⟨g, fun n => ccls_self.2 ⟨erase_erase A, hg n⟩, fun m n h => hi m n h.2⟩ j
    exact ⟨w, (ccls_self.1 hw).2, by rw [chainCodeT_full (erase_erase A), hj]⟩

end Inox.Joined
