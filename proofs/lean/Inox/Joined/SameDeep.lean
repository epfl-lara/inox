/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtSame
public import Inox.Joined.PerSteps
public import Inox.Joined.SameResults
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
# Function values with the same results, which hold function values

Function values of a type of functions are of one class where they have equivalent results at every argument of their
types, with every oracle of `World` (`csame_of_ev_results`), also where these results are functions, or tuples and data
that hold functions, and whichever way the program compares functions. `SameD n` says that values are the same up to
the results of the functions in them, `n` deep, and the leaf relation of the proof is `SameD n` for all `n`
(`deepLeaf`). The types of the results have no collections of functions (`DeepTy`): a set of functions that is related
to another both ways needn't match each of its elements both ways.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program} {Ws : Oracle → Prop}

/-! ## The types -/

/-- What `T` says for `T` to be a type of `DeepTy`, whose parts are of `S`. -/
def DeepStep (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .FunctionType _ U => S U
  | .ADTType s tps => ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | _ => False

/-- Types built of first-order types, whose maps have keys of infinite types, by tuples, functions to them and datatypes: those without collections of
functions. The greatest such set of types, so that datatypes may be recursive, also through functions. -/
def DeepTy (P : Program) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → foI P U ∨ DeepStep (pCs P) (pSs P) S U

theorem DeepTy.fo {T : Ty} (h : foI P T) : DeepTy P T :=
  ⟨(· = T), rfl, fun _ e => .inl (e ▸ h)⟩

theorem DeepTy.step {T : Ty} (h : DeepTy P T) : foI P T ∨ DeepStep (pCs P) (pSs P) (DeepTy P) T := by
  obtain ⟨S, hT, hS⟩ := h
  refine (hS T hT).imp id fun h => ?_
  have up : ∀ {U}, S U → DeepTy P U := fun h => ⟨S, h, hS⟩
  cases T with
  | TupleType Ts => exact fun T hT => up (h T hT)
  | FunctionType Ts U => exact up h
  | ADTType s tps => exact fun c Fs hF F hm => up (h c Fs hF F hm)
  | _ => exact h.elim

/-- `DeepTy`, as the check of the input decides it. -/
def deepTyB (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T && foKeys cs ss T ||
    let S := reachTys cs ss 20 [T]
    S.any (ebeq T) && S.all fun U => foTy ss (foSorts cs ss) U && foKeys cs ss U ||
      match U with
      | .TupleType _ | .FunctionType _ _ | .ADTType _ _ => (partsOfTy cs ss U).all fun V => S.any (ebeq V)
      | _ => false

theorem deepTyB_spec {T : Ty} (h : deepTyB (pCs P) (pSs P) T = true) : DeepTy P T := by
  simp only [deepTyB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, hS⟩
  · exact .fo ⟨h.1, .of_foKeys h.2⟩
  have mem : ∀ {U}, (reachTys (pCs P) (pSs P) 20 [T]).any (ebeq U) = true → U ∈ reachTys (pCs P) (pSs P) 20 [T] := fun h => by
    obtain ⟨V, hV, he⟩ := List.any_eq_true.1 h
    rwa [ebeq_sound he]
  refine ⟨(· ∈ reachTys (pCs P) (pSs P) 20 [T]), mem h, fun U hU => ?_⟩
  have h := List.all_eq_true.1 hS U hU
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  refine h.imp (fun h => ⟨h.1, .of_foKeys h.2⟩) fun h => ?_
  split at h
  · exact fun V hV => mem (List.all_eq_true.1 h V hV)
  · exact mem (List.all_eq_true.1 h _ (.head _))
  · next s tps =>
    intro c Fs hF F hm
    refine mem (List.all_eq_true.1 h F ?_)
    have hc : ∃ s' fs, Constructor.Constructor c s' fs ∈ pCs P := by
      have hF := hF
      unfold ctorTys at hF
      split at hF
      · next h _ => obtain ⟨h, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem h; exact ⟨_, _, he ▸ h⟩
      · cases hF
    obtain ⟨s', fs, hc⟩ := hc
    exact List.mem_flatMap.2 ⟨_, hc, by simp only [hF, Option.map_some, Option.getD_some]; exact hm⟩
  · cases h

/-! ## The values -/

/-- Values of `T` whose parts are related with `R`, or functions with such results. -/
def DeepRel (Ws : Oracle → Prop) (O : Oracle) (P : Program) (R : Ty → Value → Value → Prop) : Ty → Value → Value → Prop
  | .TupleType Ts, a, b => ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs R Ts xs ys
  | .ADTType s tps, a, b => ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs R (erase_all Fs) xs ys
  | .FunctionType Ts U, f, g => ∀ W, Ws W → ∀ xs, TCVL O P Ts xs →
      (∀ r, Has W P f xs r → ∃ r', Has W P g xs r' ∧ R U r r') ∧
      ∀ r', Has W P g xs r' → ∃ r, Has W P f xs r ∧ R U r r'
  | _, _, _ => False

/-- Values of `T` that are the same up to the results of the functions in them, `n` deep, with every oracle of
`Ws`. -/
def SameD (Ws : Oracle → Prop) (O : Oracle) (P : Program) : Nat → Ty → Value → Value → Prop
  | 0, _, _, _ => True
  | n + 1, T, a, b => foI P T ∧ canonD a = canonD b ∨ ¬foI P T ∧ DeepRel Ws O P (SameD Ws O P n) T a b

theorem relTs_swap {R M : Ty → Value → Value → Prop} (h : ∀ T a b, R T a b → M T b a) : ∀ {Ts : List Ty} {xs ys : List Value},
    RelTs R Ts xs ys → RelTs M Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨a, t⟩ => ⟨h _ _ _ a, relTs_swap h t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_comp {R M N : Ty → Value → Value → Prop} (h : ∀ T a b c, R T a b → M T b c → N T a c) :
    ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs R Ts xs ys → RelTs M Ts ys zs → RelTs N Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨a, t⟩, ⟨a', t'⟩ => ⟨h _ _ _ _ a a', relTs_comp h t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ | [], _, [], _ :: _, _, h | _ :: _, _, _ :: _, [], _, h => h.elim

theorem sameD_symm : ∀ {n : Nat} {T : Ty} {a b : Value}, SameD Ws O P n T a b → SameD Ws O P n T b a
  | 0, _, _, _, _ => trivial
  | n + 1, T, a, b, h => by
    refine h.imp (fun h => ⟨h.1, h.2.symm⟩) fun ⟨hT, h⟩ => ⟨hT, ?_⟩
    cases T with
    | TupleType Ts => obtain ⟨xs, ys, h1, h2, h⟩ := h; exact ⟨ys, xs, h2, h1, relTs_swap (fun _ _ _ => sameD_symm) h⟩
    | ADTType s tps =>
      obtain ⟨c, xs, ys, Fs, h1, h2, h3, h⟩ := h
      exact ⟨c, ys, xs, Fs, h2, h1, h3, relTs_swap (fun _ _ _ => sameD_symm) h⟩
    | FunctionType Ts U =>
      exact fun W w xs hx => ⟨fun r hr => let ⟨r', h1, h2⟩ := (h W w xs hx).2 r hr; ⟨r', h1, sameD_symm h2⟩,
        fun r hr => let ⟨r', h1, h2⟩ := (h W w xs hx).1 r hr; ⟨r', h1, sameD_symm h2⟩⟩
    | _ => exact h.elim

theorem sameD_trans : ∀ {n : Nat} {T : Ty} {a b c : Value}, SameD Ws O P n T a b → SameD Ws O P n T b c →
    SameD Ws O P n T a c
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, T, a, b, c, h, h' => by
    rcases h with ⟨hT, h⟩ | ⟨hT, h⟩ <;> rcases h' with ⟨hT', h'⟩ | ⟨hT', h'⟩
    · exact .inl ⟨hT, h.trans h'⟩
    · exact absurd hT hT'
    · exact absurd hT' hT
    refine .inr ⟨hT, ?_⟩
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, ys, rfl, rfl, h⟩ := h
      obtain ⟨_, zs, e, rfl, h'⟩ := h'
      cases e
      exact ⟨xs, zs, rfl, rfl, relTs_comp (N := SameD Ws O P n) (fun _ _ _ _ => sameD_trans) h h'⟩
    | ADTType s tps =>
      obtain ⟨c, xs, ys, Fs, rfl, rfl, h3, h⟩ := h
      obtain ⟨_, _, zs, Fs', e, rfl, h3', h'⟩ := h'
      cases e
      rw [h3] at h3'; cases h3'
      exact ⟨c, xs, zs, Fs, rfl, rfl, h3, relTs_comp (N := SameD Ws O P n) (fun _ _ _ _ => sameD_trans) h h'⟩
    | FunctionType Ts U =>
      refine fun W w xs hx => ⟨fun r hr => ?_, fun r hr => ?_⟩
      · obtain ⟨r1, h1, e1⟩ := (h W w xs hx).1 r hr
        obtain ⟨r2, h2, e2⟩ := (h' W w xs hx).1 r1 h1
        exact ⟨r2, h2, sameD_trans e1 e2⟩
      · obtain ⟨r1, h1, e1⟩ := (h' W w xs hx).2 r hr
        obtain ⟨r2, h2, e2⟩ := (h W w xs hx).2 r1 h1
        exact ⟨r2, h2, sameD_trans e2 e1⟩
    | _ => exact h.elim

/-- Values are the same at all depths where they are the same at each, for the results of functions: they are the same
with each oracle. -/
theorem sameD_results (hW : ∀ W, Ws W → Runs W P) {Ts : List Ty} {U : Ty} {f g : Value}
    (h : ∀ n, SameD Ws O P n (.FunctionType Ts U) f g) {W : Oracle} (w : Ws W) {xs : List Value} (hx : TCVL O P Ts xs)
    {r : Value} (hr : Has W P f xs r) : ∃ r', Has W P g xs r' ∧ ∀ n, SameD Ws O P n U r r' := by
  have h' : ∀ n, ∃ r', Has W P g xs r' ∧ SameD Ws O P n U r r' := fun n => by
    rcases h (n + 1) with ⟨h, -⟩ | ⟨-, h⟩
    · simp [foI, foTy] at h
    · exact (h W w xs hx).1 r hr
  obtain ⟨r', ⟨m, h1⟩, -⟩ := h' 0
  refine ⟨r', ⟨m, h1⟩, fun n => ?_⟩
  obtain ⟨r2, ⟨k, h2⟩, h3⟩ := h' n
  cases (hW W w).uniq h1 h2
  exact h3

/-! ## The leaf relation -/

/-- Type-checked closures that are the same up to the results of the functions in them, as a leaf relation. -/
def deepLeaf (Ws : Oracle → Prop) (O : Oracle) (P : Program) : LeafRel :=
  askLeaf (.admitted O P) P fun Ts U b c => TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c ∧
    DeepTy P (.FunctionType Ts U) ∧ ∀ n, SameD Ws O P n (.FunctionType Ts U) b c

instance [KeepsAdmitted O P] : Takes (.admitted O P) P (some (deepLeaf Ws O P)) :=
  inferInstanceAs (Takes _ P (some (askLeaf (.admitted O P) P _)))

instance : LeafSym P (deepLeaf Ws O P) := ⟨fun ⟨hb, hc, hT, h⟩ => ⟨hc, hb, hT, fun n => sameD_symm (h n)⟩, fun h => h.1.weak⟩

theorem trq_deep_asks {Vs : Oracle → Prop} {Ts : List Ty} {U : Ty} {a b : Value}
    (h : TRq Vs P (some (deepLeaf Ws O P)) (.FunctionType Ts U) a b) :
    TCV O P (.FunctionType Ts U) a ∧ TCV O P (.FunctionType Ts U) b :=
  trq_fn_asks (fun h => ⟨h.1, h.2.1⟩) h rfl rfl

/-- A value related to one that is the same as another is related to that one. -/
theorem trq_sameD {Vs : Oracle → Prop} : ∀ (k : Nat) {T : Ty} {a b c : Value}, sizeOf c < k → DeepTy P T →
    (∀ n, SameD Ws O P n T b c) → TCV O P T c → TRq Vs P (some (deepLeaf Ws O P)) T a b →
    TRq Vs P (some (deepLeaf Ws O P)) T a c
  | 0, _, _, _, _, h, _, _, _, _ => by omega
  | k + 1, T, a, b, c, hk, hT, hs, hc, h => by
    by_cases hf : foI P T
    · rcases hs 1 with ⟨-, he⟩ | ⟨hf', -⟩
      · exact .perm hf.1 hf.2 (tr_valTy h) (tcv_valTy hc) ((tr_fo h hf.1 hf.2).trans he)
      · exact absurd hf hf'
    have hs' : ∀ n, DeepRel Ws O P (SameD Ws O P n) T b c := fun n =>
      (hs (n + 1)).elim (fun h => absurd h.1 hf) And.right
    have hd := hT.step.resolve_left hf
    have lists : ∀ {Ts : List Ty} {xs ys zs : List Value}, (∀ T ∈ Ts, DeepTy P T) → (∀ z ∈ zs, sizeOf z < k) →
        (∀ n, RelTs (SameD Ws O P n) Ts ys zs) → TCVL O P Ts zs → TRLq Vs P (some (deepLeaf Ws O P)) Ts xs ys →
        TRLq Vs P (some (deepLeaf Ws O P)) Ts xs zs := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ _ _ _ h2 h3; cases h3; cases h2; exact .nil
      | cons T Ts ih =>
        intro _ _ _ hT hz h1 h2 h3
        cases h3 with | cons a3 b3 =>
        cases h2 with | cons a2 b2 =>
        exact .cons (trq_sameD k (hz _ (.head _)) (hT _ (.head _)) (fun n => (h1 n).1) a2 a3)
          (ih (fun T h => hT T (.tail _ h)) (fun z h => hz z (.tail _ h)) (fun n => (h1 n).2) b2 b3)
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, ys, rfl, rfl, -⟩ := hs' 0
      obtain ⟨_, e, hc⟩ := tcv_tuple hc
      cases e
      obtain ⟨_, _, rfl, e, t⟩ := tr_tuple_cases h
      cases e
      refine .tuple (lists hd (fun z hz => ?_) (fun n => ?_) hc t)
      · have := List.sizeOf_lt_of_mem hz
        simp only [Value.TupleV.sizeOf_spec] at hk; omega
      · obtain ⟨_, _, e, e', h⟩ := hs' n
        cases e; cases e'; exact h
    | ADTType s tps =>
      obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, -⟩ := hs' 0
      obtain ⟨_, _, Fs1, e, hF1, hc⟩ := tcv_adt hc
      cases e
      rw [hF] at hF1; cases hF1
      obtain ⟨d, t, zs, ws, Fs', rfl, e, hFs, t, heq⟩ := tr_adt_cases h
      simp only [Value.ADTV.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [hF] at hFs; cases hFs
      refine .adt hF (lists (hd _ _ hF) (fun z hz => ?_) (fun n => ?_) hc t) heq rfl
      · have := List.sizeOf_lt_of_mem hz
        simp only [Value.ADTV.sizeOf_spec] at hk; omega
      · obtain ⟨_, _, _, _, e, e', hF', h⟩ := hs' n
        cases e; cases e'
        rw [hF] at hF'; cases hF'; exact h
    | FunctionType Ts U =>
      have ha := trq_deep_asks h
      exact .comp (hs := trivial) h ⟨ha.2, hc, hT, hs⟩ (tcv_closure ha.1) (tcv_closure hc)
    | _ => exact hd.elim

section
variable [KeepsAdmitted O P] (hO : O.Sound) (hW : ∀ W, Ws W → RunsAt O W P) (hA : ∀ W, Ws W → ApplyMono W P)
include hO hW

/-- The results of type-checked closures, with an oracle of `Ws`, are such values. -/
theorem has_tcv_at {W : Oracle} (w : Ws W) {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVL O P Ts xs) {r : Value} (hr : Has W P f xs r) : TCV O P U r := by
  have hrun := hW W w
  have := collsOk_admitted (P := P) hO hrun.rest
  obtain ⟨n, hr⟩ := hr
  exact tcva_apply (fun _ => tcva_eval_at hrun.rest hrun.mono _) hf hx hr

/-- Equivalent values are the same at all depths. -/
theorem sameD_ev : ∀ (n : Nat) {T : Ty} {a b : Value}, DeepTy P T → TCV O P T a → TCV O P T b →
    Inox.Equivalent.EV a b → SameD Ws O P n T a b
  | 0, _, _, _, _, _, _, _ => trivial
  | n + 1, T, a, b, hT, ha, hb, h => by
    by_cases hf : foI P T
    · exact .inl ⟨hf, canonD_ev (foVal_of_tcv ha hf.1) h⟩
    refine .inr ⟨hf, ?_⟩
    have hd := hT.step.resolve_left hf
    have lists : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, DeepTy P T) → TCVL O P Ts xs → TCVL O P Ts ys →
        Inox.Equivalent.EVs xs ys → RelTs (SameD Ws O P n) Ts xs ys := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ h1 h2 _; cases h1; cases h2; trivial
      | cons T Ts ih =>
        intro _ _ hT h1 h2 h3
        cases h1 with | cons a1 b1 =>
        cases h2 with | cons a2 b2 =>
        simp only [Inox.Equivalent.EVs, equiv_values, Bool.and_eq_true] at h3
        exact ⟨sameD_ev n (hT _ (.head _)) a1 a2 h3.1, ih (fun T h => hT T (.tail _ h)) b1 b2 h3.2⟩
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
      obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
      obtain ⟨_, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      exact ⟨xs, ys, rfl, rfl, lists hd hx hy he⟩
    | ADTType s tps =>
      obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
      obtain ⟨_, ys, Fs', rfl, hF', hy⟩ := tcv_adt hb
      obtain ⟨_, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      rw [hF] at hF'; cases hF'
      exact ⟨c, xs, ys, Fs, rfl, rfl, hF, lists (hd _ _ hF) hx hy he⟩
    | FunctionType Ts U =>
      have go : ∀ {f g : Value}, TCV O P (.FunctionType Ts U) f → TCV O P (.FunctionType Ts U) g → Inox.Equivalent.EV f g →
          ∀ {W : Oracle}, Ws W → ∀ {xs : List Value}, TCVL O P Ts xs → ∀ {r : Value}, Has W P f xs r →
          ∃ r', Has W P g xs r' ∧ SameD Ws O P n U r r' := fun {f g} hf hg h {W} w {xs} hx {r} ⟨m, hr⟩ => by
        have he := (hW W w).ev (n := m) h (Inox.Equivalent.values_refl' xs)
        rw [hr] at he
        cases hr' : apply W P true m g xs with
        | Ok r' =>
          rw [hr'] at he
          exact ⟨r', ⟨m, hr'⟩, sameD_ev n hd (has_tcv_at hO hW w hf hx ⟨m, hr⟩) (has_tcv_at hO hW w hg hx ⟨m, hr'⟩) he⟩
        | _ => rw [hr'] at he; exact he.elim
      exact fun W w xs hx => ⟨fun r hr => go ha hb h w hx hr, fun r hr =>
        let ⟨r', h1, h2⟩ := go hb ha (Inox.Equivalent.eqv_symm h) w hx hr; ⟨r', h1, sameD_symm h2⟩⟩
    | _ => exact hd.elim

include hA

/-- Function values that are the same give related results at related arguments. -/
theorem deepLeaf_ok {V : Oracle → Prop} (hV : ∀ W, V W → Ws W) : LeafOk V P (some (deepLeaf Ws O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps fun W w =>
    ⟨(hW W (hV W w)).rest, (hW W (hV W w)).mono, collsOk_admitted hO (hW W (hV W w)).rest⟩, ?_⟩
  rintro Ts U b c ⟨-, hc, hT, hbc⟩ xs ys - hy W w n r hr
  have hy := leafAsksL_ask.1 hy
  obtain ⟨r', ⟨N, hr'⟩, he⟩ := sameD_results (fun W w => (hW W w).toRuns) hbc (hV W w) hy ⟨n, hr⟩
  exact ⟨N, r', fun m hm => hA W (hV W w) _ _ hm _ _ _ hr', fun a ha => trq_sameD _ (Nat.lt_succ_self _)
    (hT.step.resolve_left (by simp [foI, foTy])) he (has_tcv_at hO hW (hV W w) hc hy ⟨N, hr'⟩) ha⟩

/-- **Values that are related both ways are the same.** -/
theorem sameD_of_trq : ∀ (n : Nat) {T : Ty} {a b : Value}, DeepTy P T → TRq Ws P (some (deepLeaf Ws O P)) T a b →
    TRq Ws P (some (deepLeaf Ws O P)) T b a → SameD Ws O P n T a b
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, T, a, b, hT, h, h' => by
    by_cases hf : foI P T
    · exact .inl ⟨hf, tr_fo h hf.1 hf.2⟩
    refine .inr ⟨hf, ?_⟩
    have hd := hT.step.resolve_left hf
    have lists : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, DeepTy P T) →
        TRLq Ws P (some (deepLeaf Ws O P)) Ts xs ys → TRLq Ws P (some (deepLeaf Ws O P)) Ts ys xs →
        RelTs (SameD Ws O P n) Ts xs ys := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ h1 _; cases h1; trivial
      | cons T Ts ih =>
        intro _ _ hT h1 h2
        cases h1 with | cons a1 b1 =>
        cases h2 with | cons a2 b2 =>
        exact ⟨sameD_of_trq n (hT _ (.head _)) a1 a2, ih (fun T h => hT T (.tail _ h)) b1 b2⟩
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, ys, rfl, rfl, r⟩ := tr_tuple_cases h
      obtain ⟨_, _, e, e', r'⟩ := tr_tuple_cases h'
      cases e; cases e'
      exact ⟨xs, ys, rfl, rfl, lists hd r r'⟩
    | ADTType s tps =>
      obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, r, -⟩ := tr_adt_cases h
      obtain ⟨_, _, _, _, Fs', e, e', hF', r', -⟩ := tr_adt_cases h'
      cases e; cases e'
      rw [hF] at hF'; cases hF'
      have ht : t = tps := by
        have hv := tr_valTy h
        simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hv.1
      subst ht
      exact ⟨c, xs, ys, Fs, rfl, rfl, hF, lists (hd _ _ hF) r r'⟩
    | FunctionType Ts U =>
      have go : ∀ {f g : Value}, TRq Ws P (some (deepLeaf Ws O P)) (.FunctionType Ts U) f g →
          TRq Ws P (some (deepLeaf Ws O P)) (.FunctionType Ts U) g f → ∀ {W : Oracle}, Ws W → ∀ {xs : List Value},
          TCVL O P Ts xs → ∀ {r : Value}, Has W P f xs r → ∃ r', Has W P g xs r' ∧ SameD Ws O P n U r r' := by
        intro f g h h' W w xs hx r hr
        have hrun := hW W w
        have hok := deepLeaf_ok hO hW hA fun _ h => h
        have app : ∀ {f g : Value}, TRq Ws P (some (deepLeaf Ws O P)) (.FunctionType Ts U) f g → ∀ {r : Value},
            Has W P f xs r → ∃ r', Has W P g xs r' ∧ TRq Ws P (some (deepLeaf Ws O P)) U r r' := fun h r ⟨m, hr⟩ => by
          obtain ⟨N, r', hr', hrr⟩ := tr_apply_allR (A := .admitted O P) w hrun.toRuns hok hrun.adm h
            (tcvl_tr hx) (leafAsksL_ask.2 hx) (leafAsksL_ask.2 hx) hr
          exact ⟨r', ⟨N, hr'⟩, hrr⟩
        obtain ⟨r', hr', hrr⟩ := app h hr
        obtain ⟨r2, ⟨j, hr2⟩, hrr'⟩ := app h' hr'
        obtain ⟨m, hr⟩ := hr
        cases hrun.uniq hr hr2
        exact ⟨r', hr', sameD_of_trq n hd hrr hrr'⟩
      exact fun W w xs hx => ⟨fun r hr => go h h' w hx hr, fun r hr =>
        let ⟨r', h1, h2⟩ := go h' h w hx hr; ⟨r', h1, sameD_symm h2⟩⟩
    | _ => exact hd.elim

theorem deepLeaf_symm {V : Oracle → Prop} : LeafSymm V P (some (deepLeaf Ws O P)) := by
  intro T a b h
  refine trq_symm_of h fun L hL => ?_
  cases hL
  refine ⟨fun Ts U a b c hab hba ⟨_, hc, hT, hbc⟩ => ?_, fun h => absurd trivial h⟩
  have ha := (trq_deep_asks hab).1
  have : ByResults := ⟨false, [], []⟩
  exact .comp (hs := trivial) (tcv_tr hc) ⟨hc, ha, hT, fun n => sameD_trans (sameD_symm (hbc n))
    (sameD_of_trq hO hW hA n hT (trq_worlds hba (by simp)) (trq_worlds hab (by simp)))⟩ (tcv_closure hc) (tcv_closure ha)

theorem deepLeaf_oks : LeafOks Ws (.admitted O P) P (some (deepLeaf Ws O P)) :=
  ⟨⟨_, rfl⟩, fun _ => inferInstance, fun _ h => by cases h; infer_instance, fun _ _ hV _ => ⟨deepLeaf_ok hO hW hA hV, deepLeaf_symm hO hW hA⟩⟩

end

theorem DeepTy.fn {Ts : List Ty} {U : Ty} (h : DeepTy P U) : DeepTy P (.FunctionType Ts U) := by
  obtain ⟨S, h, hS⟩ := h
  refine ⟨fun T => T = .FunctionType Ts U ∨ S T, .inl rfl, ?_⟩
  rintro T (rfl | h')
  · exact .inr (.inr h)
  · refine (hS T h').imp id fun h => ?_
    cases T with
    | TupleType Ts => exact fun T hT => .inr (h T hT)
    | FunctionType Ts U => exact .inr h
    | ADTType s tps => exact fun c Fs hF F hm => .inr (h c Fs hF F hm)
    | _ => exact h.elim

/-! ## Classes -/

variable [ByResults] [KeepsAdmitted O P]

/-- **Function values with the same results are of one class**, up to the results of the functions in these. -/
theorem csame_of_sameD (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty} (hU : DeepTy P U)
    {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (h : ∀ n, SameD (World O P) O P n (.FunctionType Ts U) f g) : CSame O P (.FunctionType Ts U) f g := by
  have hW : ∀ W, World O P W → RunsAt O W P := fun _ => runs_world hO hTW
  have hA : ∀ W, World O P W → ApplyMono W P := by
    rintro W (rfl | ⟨-, qa, -, rfl⟩)
    · exact fun n m h f vs x hx => (apply_mono_all hO h f vs).ok hx
    · exact applyMono_withAnswers hO qa
  exact .step ⟨hf, hg, .inl (.tr _ (deepLeaf_oks hO hW hA)
    (trq_sameD _ (Nat.lt_succ_self _) hU.fn h hg.1 (tcv_tr hf.1))
    (trq_sameD _ (Nat.lt_succ_self _) hU.fn (fun n => sameD_symm (h n)) hf.1 (tcv_tr hg.1)))⟩

/-- Function values of one class have results of one class, with every oracle of `World`. -/
theorem csame_apply_at (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (off : ¬ByResults.on) {W : Oracle}
    (w : World O P W) {Ts : List Ty} {U : Ty} {xs : List Value} (hx : TCVL O P Ts xs) {f g : Value}
    (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ r, Has W P f xs r → ∃ r', Has W P g xs r' ∧ CSame O P U r r') ∧
      ∀ r', Has W P g xs r' → ∃ r, Has W P f xs r ∧ CSame O P U r r' := by
  have hW : ∀ W, World O P W → RunsAt O W P := fun _ => runs_world hO hTW
  refine gen_results (H := fun f r => Has W P f xs r) stepW_symm (fun {f g} hs r hr => ?_) h
  have self : ∀ {f r}, SelfT O P (.FunctionType Ts U) f → Has W P f xs r → SelfT O P U r := fun hf hr =>
    ⟨has_tcv_at hO hW w hf.1 hx hr, fun on => (off on).elim⟩
  have hrun := hW W w
  rcases hs.2.2 with h | h
  · cases h with
    | per on _ => exact (off on).elim
    | tr l hl h1 h2 =>
      have ht := hl.takes
      have hok := hl.ok world_self (worlds_world hO hTW).fits
      have hsy := hl.2.2.1
      obtain ⟨L, rfl⟩ := hl.1
      have := hsy _ rfl
      have hxl := (tcvla_iff.1 hx).imp fun _ _ => ht.asks
      obtain ⟨n, hn⟩ := hr
      obtain ⟨m, r', hr', h⟩ := tr_apply_allR (A := .admitted O P) w hrun.toRuns hok hrun.adm h1 (tcvl_tr hx) hxl hxl hn
      obtain ⟨_, r2, hr2, h'⟩ := tr_apply_allR (A := .admitted O P) w hrun.toRuns hok hrun.adm h2 (tcvl_tr hx) hxl hxl hr'
      cases hrun.uniq hn hr2
      exact ⟨r', ⟨m, hr'⟩, .step ⟨self hs.1 ⟨n, hn⟩, self hs.2.1 ⟨m, hr'⟩, .inl (.tr _ hl h h')⟩⟩
  · obtain ⟨n, hn⟩ := hr
    obtain ⟨r', hr', he⟩ := (hrun.ev h (Inox.Equivalent.values_refl' xs)).ok hn
    exact ⟨r', ⟨n, hr'⟩, .step ⟨self hs.1 ⟨n, hn⟩, self hs.2.1 ⟨n, hr'⟩, .inr he⟩⟩

/-- Values of one class are the same at all depths. -/
theorem sameD_of_csame (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (off : ¬ByResults.on) : ∀ (n : Nat) {T : Ty}
    {a b : Value}, DeepTy P T → CSame O P T a b → SameD (World O P) O P n T a b
  | 0, _, _, _, _, _ => trivial
  | n + 1, T, a, b, hT, h => by
    by_cases hf : foI P T
    · exact .inl ⟨hf, csame_fo hf.1 hf.2 h⟩
    refine .inr ⟨hf, ?_⟩
    have hd := hT.step.resolve_left hf
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, ys, rfl, rfl, hl⟩ := csame_tuple_inv h
      exact ⟨xs, ys, rfl, rfl, relTs_map (fun T hT _ _ => sameD_of_csame hO hTW off n (hd T hT)) hl⟩
    | ADTType s tps =>
      obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, hl⟩ := csame_adt_inv h
      exact ⟨c, xs, ys, Fs, rfl, rfl, hF, relTs_map (fun T hT _ _ => sameD_of_csame hO hTW off n (hd c Fs hF T hT)) hl⟩
    | FunctionType Ts U =>
      exact fun W w xs hx =>
        have h := csame_apply_at hO hTW off w hx h
        ⟨fun r hr => (h.1 r hr).imp fun _ h => ⟨h.1, sameD_of_csame hO hTW off n hd h.2⟩,
          fun r hr => (h.2 r hr).imp fun _ h => ⟨h.1, sameD_of_csame hO hTW off n hd h.2⟩⟩
    | _ => exact hd.elim

/-- **An admitted function value whose results are equivalent to those of one of a class is of it**, where the results
have no collections of functions (`DeepTy`). -/
theorem csame_of_ev_results (hO : O.Sound) (hTW : O.TypingWF P) {Ts : List Ty} {U : Ty}
    (hU : DeepTy P U) {f g : Value} (hf : SelfT O P (.FunctionType Ts U) f)
    (hg : TCV O P (.FunctionType Ts U) g)
    (h1 : ∀ {W : Oracle}, World O P W → ∀ {n : Int} {xs : List Value} {r : Value}, TCVL O P Ts xs →
      apply W P true n f xs = .Ok r → ∃ m r', apply W P true m g xs = .Ok r' ∧ Inox.Equivalent.EV r r')
    (h2 : ∀ {W : Oracle}, World O P W → ∀ {n : Int} {xs : List Value} {r : Value}, TCVL O P Ts xs →
      apply W P true n g xs = .Ok r → ∃ m r', apply W P true m f xs = .Ok r' ∧ Inox.Equivalent.EV r r') :
    CSame O P (.FunctionType Ts U) f g := by
  have hg := selfT_of_ev_results hO hTW hf hg (h1 world_self) (h2 world_self)
  have hW : ∀ W, World O P W → RunsAt O W P := fun _ => runs_world hO hTW
  by_cases on : ByResults.on
  · refine (csame_iff_per on hO hTW).2 ?_
    have pf := perT_fn (hf.per on)
    have pg := perT_fn (hg.per on)
    refine perT_fn_intro (hf.per on).1 pf.1 pg.1 fun xs ys hxy => ?_
    have hy := perL_tcvl_right hxy
    have hyy := perL_trans (perL_symm hxy) hxy
    -- the results of `f` and of `g` at `ys` are the same as functions
    have same : ∀ {s s' : Value}, Has O P f ys s → Has O P g ys s' → Inox.Equivalent.EV s s' → PerS O P U s s' :=
      fun {s s'} ⟨n, hs⟩ ⟨m, hs'⟩ he => by
        obtain ⟨_, _, h, e⟩ := (pf.2.2 ys ys hyy).2.1 n s hs
        cases (hW O world_self).uniq hs h
        obtain ⟨_, _, h, e'⟩ := (pg.2.2 ys ys hyy).2.1 m s' hs'
        cases (hW O world_self).uniq hs' h
        exact per_of_ev (hW O world_self).toRuns e e' he
    obtain ⟨h0, p1, p2⟩ := pf.2.2 xs ys hxy
    refine ⟨h0, fun n r hr => ?_, fun m r hr => ?_⟩
    · obtain ⟨m, s, hs, hrs⟩ := p1 n r hr
      obtain ⟨k, s', hs', he⟩ := h1 world_self hy hs
      exact ⟨k, s', hs', perT_trans _ _ _ _ hrs (same ⟨m, hs⟩ ⟨k, hs'⟩ he)⟩
    · obtain ⟨k, s, hs, he⟩ := h2 world_self hy hr
      obtain ⟨j, q, hq, hqs⟩ := p2 k s hs
      exact ⟨j, q, hq, perT_trans _ _ _ _ hqs (same ⟨k, hs⟩ ⟨m, hr⟩ (Inox.Equivalent.eqv_symm he))⟩
  · refine csame_of_sameD hO hTW hU hf hg fun n => ?_
    cases n with
    | zero => trivial
    | succ n =>
      refine .inr ⟨by simp [foI, foTy], fun W w xs hx => ⟨fun r ⟨m, hr⟩ => ?_, fun r ⟨m, hr⟩ => ?_⟩⟩
      · obtain ⟨k, r', hr', he⟩ := h1 w hx hr
        exact ⟨r', ⟨k, hr'⟩, sameD_ev hO hW n hU (has_tcv_at hO hW w hf.1 hx ⟨m, hr⟩)
          (has_tcv_at hO hW w hg.1 hx ⟨k, hr'⟩) he⟩
      · obtain ⟨k, r', hr', he⟩ := h2 w hx hr
        exact ⟨r', ⟨k, hr'⟩, sameD_symm (sameD_ev hO hW n hU (has_tcv_at hO hW w hg.1 hx ⟨m, hr⟩)
          (has_tcv_at hO hW w hf.1 hx ⟨k, hr'⟩) he)⟩

end Inox.Joined
