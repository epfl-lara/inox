/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerClass
public import Inox.Countable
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
# Codes by chains of the typed relation

One step relates values of type-checked closures related at their type both ways by the typed
relation, with a leaf relation or none and the oracles of `World` (`CStep`); a class is a chain of
steps (`CSame`). The property codes
need: function values of one class, applied to arguments of one class position by position, have
results of one class (`csame_apply`). Along the chain of the functions the arguments stay fixed
(`csame_apply_fun`); along the chains of the arguments the function stays fixed, which it can
since a type-checked function value is related to itself (`csame_apply_args`).

Where `ByResults` says so, the values of a class are the same as functions (`PerT`), and so is each
of them as itself: this is a step of its own, which each other step is one of (`sameW_per`), so that
a class is the relation `PerT` (`sameW_iff_per`), which application keeps by definition.
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [ByResults]

/-- Lists related position by position at the types `Ts`. -/
def RelTs (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelTs R Ts xs ys
  | _, _, _ => False

omit [ByResults] in
set_option smartUnfolding false in
theorem distinct_withAdmits (a : Program → Ty → Value → Bool) :
    distinct_values (withAdmits O a) = distinct_values O := by
  with_unfolding_all rfl

omit [ByResults] in
/-- An oracle that answers equivalent questions alike doesn't tell lists of equivalent values apart. -/
theorem distinctEv_of_respecting (hO : O.SoundRest) (hT : Respecting QEquiv.SQ O.answer) :
    DistinctEv O P := by
  have h : DistinctEv (withAdmits O Oracle.base.admits) P := distinctEv_of_respects (respects_answers hO hT)
  unfold DistinctEv at h ⊢
  rwa [distinct_withAdmits] at h

/-! ## Steps with several oracles, and classes -/

variable {Ws : Oracle → Prop} {A : Ask}

/-- The value `a` is one of `TCVA A` at the type `T`, and the same as itself as a function, with every
oracle of `Ws`, where the classes go by results. -/
def SelfW (Ws : Oracle → Prop) (A : Ask) (P : Program) (T : Ty) (a : Value) : Prop :=
  TCVA A P T a ∧ (ByResults.on → ∀ W, Ws W → PerS W P T a a)

/-- Values related with the leaf relation are related the other way around. -/
def LeafSymm (Ws : Oracle → Prop) (P : Program) (l : Leaf) : Prop :=
  ∀ T a b, TRq Ws P l T a b → TRq Ws P l T b a

/-- Evaluation with the oracles of `Ws` keeps the values of `TCVA A`, and `A` asks nothing of data. -/
structure Fits (Ws : Oracle → Prop) (A : Ask) (P : Program) : Prop where
  admits : EvalAdmits A P
  data : DataFree A
  keeps : ∀ W, Ws W → W.SoundRest ∧ CallMono W P ∧ CollsOk A W P

omit [ByResults] in
theorem Fits.mono {Vs : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) (h : Fits Ws A P) : Fits Vs A P :=
  ⟨h.admits, h.data, fun W w => h.keeps W (hs W w)⟩

/-- What the classes need of a leaf relation, with any oracles of `Ws`: applications keep it, and
values related with it are related the other way around. It asks of arguments only what values of
`TCVA A` have. It is a leaf relation, not none, so that chains of related values pass through values
of `TCVA A` only. -/
def LeafOks (Ws : Oracle → Prop) (A : Ask) (P : Program) (l : Leaf) : Prop :=
  (∃ L, l = some L) ∧ (EvalAdmits A P → Takes A P l) ∧ (∀ L, l = some L → LeafSym P L) ∧
    ∀ V : Oracle → Prop, (∃ W, V W) → (∀ W, V W → Ws W) → Fits V A P → LeafOk V P l ∧ LeafSymm V P l

omit [ByResults] in
theorem LeafOks.takes [h : EvalAdmits A P] {l : Leaf} (hl : LeafOks Ws A P l) : Takes A P l := hl.2.1 h

omit [ByResults] in
theorem LeafOks.ok (hm : Ws O) (hF : Fits Ws A P) {l : Leaf} (h : LeafOks Ws A P l) : LeafOk Ws P l :=
  (h.2.2.2 Ws ⟨O, hm⟩ (fun _ h => h) hF).1

omit [ByResults] in
theorem LeafOks.symm (hm : Ws O) (hF : Fits Ws A P) {l : Leaf} (h : LeafOks Ws A P l) : LeafSymm Ws P l :=
  (h.2.2.2 Ws ⟨O, hm⟩ (fun _ h => h) hF).2

omit [ByResults] in
theorem leafOks_self : LeafOks Ws A P (some (selfLeaf A P)) :=
  ⟨⟨_, rfl⟩, fun _ => inferInstance, fun _ h => by cases h; infer_instance, fun V _ _ hF => by
    have := hF.admits
    have := hF.data
    refine ⟨fun L hL => ?_, fun T a b h => trq_symm_of h fun L hL => ?_⟩
    · cases hL; exact ⟨trivial, askLeaf_keeps hF.keeps, fun _ _ _ _ h => h.elim⟩
    · cases hL; exact ⟨fun _ _ _ _ _ _ _ h => h.elim, fun h => absurd trivial h⟩⟩

omit [ByResults] in
theorem LeafOks.mono {Vs : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) {l : Leaf}
    (h : LeafOks Ws A P l) : LeafOks Vs A P l :=
  ⟨h.1, h.2.1, h.2.2.1, fun V hm hV => h.2.2.2 V hm fun W h => hs W (hV W h)⟩

omit [ByResults] in
/-- With one oracle, a leaf relation is one of `LeafOks` where it is with this oracle. -/
theorem leafOks_one {L : LeafRel} [ht : Takes A P (some L)] [hsl : LeafSym P L] (h : LeafOk (· = O) P (some L))
    (hs : LeafSymm (· = O) P (some L)) :
    LeafOks (· = O) A P (some L) := ⟨⟨L, rfl⟩, fun _ => ht, fun _ e => by cases e; exact hsl, fun V ⟨W, hW⟩ hV _ => by
  rw [show V = (· = O) from funext fun W' => propext ⟨hV W', fun h => h ▸ hV W hW ▸ hW⟩]
  exact ⟨h, hs⟩⟩

/-- Values related at the type `T` both ways, with a leaf relation that applications keep, or none,
or the same as functions with each oracle where the classes go by results. -/
inductive Both (Ws : Oracle → Prop) (A : Ask) (P : Program) (T : Ty) (a b : Value) : Prop where
  | tr (l : Leaf) (hl : LeafOks Ws A P l) (h : TRq Ws P l T a b) (h' : TRq Ws P l T b a)
  | per (on : ByResults.on) (h : ∀ W, Ws W → PerS W P T a b)

/-- `Both` position by position, with one leaf relation. -/
inductive Boths (Ws : Oracle → Prop) (A : Ask) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop where
  | tr (l : Leaf) (hl : LeafOks Ws A P l) (h : TRLq Ws P l Ts xs ys) (h' : TRLq Ws P l Ts ys xs)
  | per (on : ByResults.on) (h : ∀ W, Ws W → PerL (fnSpec W P) Ts xs ys)

theorem Both.symm {T : Ty} {a b : Value} : Both Ws A P T a b → Both Ws A P T b a
  | .tr l hl h1 h2 => .tr l hl h2 h1
  | .per on h => .per on fun W w => perT_symm _ _ _ (h W w)

theorem Boths.symm {Ts : List Ty} {xs ys : List Value} : Boths Ws A P Ts xs ys → Boths Ws A P Ts ys xs
  | .tr l hl h1 h2 => .tr l hl h2 h1
  | .per on h => .per on fun W w => perL_symm (h W w)

/-- Values related with some oracles are related with fewer. -/
theorem Both.mono {Vs : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) {T : Ty} {a b : Value} :
    Both Ws A P T a b → Both Vs A P T a b
  | .tr l hl h1 h2 => .tr l (hl.mono hs) (trq_mono hs h1) (trq_mono hs h2)
  | .per on h => .per on fun W w => h W (hs W w)

/-- Values of `Both` are related both ways with each of the oracles, with a leaf relation or none. -/
theorem Both.trq {W : Oracle} (w : Ws W) {T : Ty} {a b : Value} :
    Both Ws A P T a b → ∃ l : Leaf, TRq (· = W) P l T a b ∧ TRq (· = W) P l T b a
  | .tr l _ h1 h2 => ⟨l, trq_mono (fun _ e => e ▸ w) h1, trq_mono (fun _ e => e ▸ w) h2⟩
  | .per _ h => ⟨_, trq_of_perS (h W w), trq_of_perS (perT_symm _ _ _ (h W w))⟩

/-- First-order values of one normal form are related both ways. -/
theorem both_fo {T : Ty} {a b : Value} (hT : FoTy P T) (hTk : FoKeys P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (h : canonD a = canonD b) : Both Ws A P T a b :=
  .tr _ leafOks_self (.perm hT hTk ha hb h) (.perm hT hTk hb ha h.symm)

theorem both_self [EvalAdmits A P] {T : Ty} {a : Value} (h : TCVA A P T a) : Both Ws A P T a a :=
  .tr _ leafOks_self (tcv_tr h) (tcv_tr h)

/-- One step at the type `T`: values of type-checked closures related both ways with the oracles
of `Ws`, or equivalent: the same but for the names of their bound variables and for how their
closures bind type parameters. -/
def StepW (Ws : Oracle → Prop) (A : Ask) (P : Program) (T : Ty) (a b : Value) : Prop :=
  SelfW Ws A P T a ∧ SelfW Ws A P T b ∧ (Both Ws A P T a b ∨ Inox.Equivalent.EV a b)

theorem stepW_self [EvalAdmits A P] {T : Ty} {a : Value} (h : SelfW Ws A P T a) : StepW Ws A P T a a :=
  ⟨h, h, .inl (both_self h.1)⟩

theorem stepW_symm {T : Ty} {a b : Value} (h : StepW Ws A P T a b) : StepW Ws A P T b a :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => h.symm) Inox.Equivalent.eqv_symm⟩

/-- Values of one class at the type `T`, with the oracles of `Ws`. -/
abbrev SameW (Ws : Oracle → Prop) (A : Ask) (P : Program) (T : Ty) : Value → Value → Prop :=
  Gen (StepW Ws A P T)

theorem sameW_self {T : Ty} {a b : Value} (h : SameW Ws A P T a b) :
    SelfW Ws A P T a ∧ SelfW Ws A P T b := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem SelfW.mono {Ws' : Oracle → Prop} (hs : ∀ W, Ws' W → Ws W) {T : Ty} {a : Value}
    (h : SelfW Ws A P T a) : SelfW Ws' A P T a := ⟨h.1, fun on W w => h.2 on W (hs W w)⟩

/-- Classes with fewer oracles are coarser. -/
theorem sameW_mono {Ws' : Oracle → Prop} (hs : ∀ W, Ws' W → Ws W) {T : Ty} {a b : Value}
    (h : SameW Ws A P T a b) : SameW Ws' A P T a b := by
  induction h with
  | step h => exact .step ⟨h.1.mono hs, h.2.1.mono hs, h.2.2.imp_left fun h => h.mono hs⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The arguments `xs` are of `TCVA A` at the types `Ts`, and each the same as itself as a function,
with every oracle of `Ws`, where the classes go by results. -/
def SelfsW (Ws : Oracle → Prop) (A : Ask) (P : Program) (Ts : List Ty) (xs : List Value) : Prop :=
  TCVLA A P Ts xs ∧ (ByResults.on → ∀ W, Ws W → PerL (fnSpec W P) Ts xs xs)

/-- One step of lists of arguments of type-checked closures: related position by position both ways,
or equivalent. -/
def StepLW (Ws : Oracle → Prop) (A : Ask) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop :=
  SelfsW Ws A P Ts xs ∧ SelfsW Ws A P Ts ys ∧
    (Boths Ws A P Ts xs ys ∨ Inox.Equivalent.EVs xs ys)

theorem stepLW_symm {Ts : List Ty} {xs ys : List Value} (h : StepLW Ws A P Ts xs ys) :
    StepLW Ws A P Ts ys xs :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => h.symm) Inox.Equivalent.values_symm'⟩

/-- What steps with the oracles of `Ws` need of them, `O` being one: a result with `O` is one with
each of them. Evaluation with each of them gives values of `TCVA A`. -/
structure Worlds (Ws : Oracle → Prop) (A : Ask) (O : Oracle) (P : Program) : Prop where
  mem : Ws O
  admits : EvalAdmits A P
  data : DataFree A
  colls : ∀ {W : Oracle}, Ws W → CollsOk A W P
  runs : ∀ {W : Oracle}, Ws W → Runs W P
  up : ∀ {W : Oracle}, Ws W → ∀ {n : Int} {f : Value} {vs : List Value} {v : Value},
    apply O P true n f vs = .Ok v → apply W P true n f vs = .Ok v
  /-- nothing is asked of values, or what the semantics asks -/
  ask : ∀ {W : Oracle}, Ws W → AskOf A W P

omit [ByResults] in
theorem Worlds.fits [ByResults] (h : Worlds Ws A O P) : Fits Ws A P :=
  ⟨h.admits, h.data, fun _ w => ⟨(h.runs w).rest, (h.runs w).mono, h.colls w⟩⟩

/-- One oracle. -/
theorem worlds_one [ha : EvalAdmits A P] [hd : DataFree A] [hc : CollsOk A O P] (hO : Runs O P)
    (hA : AskOf A O P) :
    Worlds (· = O) A O P :=
  ⟨rfl, ha, hd, fun h => h ▸ hc, fun h => h ▸ hO, fun h => h ▸ id, fun h => h ▸ hA⟩

/-- The results of a type-checked function value at arguments of its types are of its results. -/
theorem results_self (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws A P (.FunctionType Ts U) f) {xs : List Value} (hx : SelfsW Ws A P Ts xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) : SelfW Ws A P U a := by
  have := hW.admits
  have := hW.colls hW.mem
  have hO := hW.runs hW.mem
  refine ⟨tcva_apply (fun _ => tcva_eval_at hO.rest hO.mono _) hf.1 hx.1 ha, fun on W h => ?_⟩
  have hp := perT_fn (hf.2 on W h)
  obtain ⟨m, b, hb, hab⟩ := (hp.2.2 xs xs (hx.2 on W h)).2.1 n a (hW.up h ha)
  cases (hW.runs h).uniq (hW.up h ha) hb
  exact hab

/-! ### Classes by results -/

/-- Where the classes go by results, values of one class are the same as functions. -/
theorem sameW_per (on : ByResults.on) (hW : Worlds Ws A O P) {T : Ty} {a b : Value}
    (h : SameW Ws A P T a b) {W : Oracle} (w : Ws W) : PerS W P T a b := by
  induction h with
  | step h =>
    have ha := h.1.2 on W w
    have hb := h.2.1.2 on W w
    rcases h.2.2 with h | h
    · cases h with
      | tr l hl h1 h2 =>
        have hsy := hl.2.2.1
        obtain ⟨L, rfl⟩ := hl.1
        have := hsy _ rfl
        have := hW.admits
        have := hl.takes
        exact per_of_both (A := A) (hW.runs w) (hW.ask w)
          (LeafOks.ok (O := W) (Ws := (· = W)) (A := A) rfl (hW.fits.mono fun _ e => e ▸ w) (hl.mono fun _ e => e ▸ w))
          (LeafOks.symm (O := W) (Ws := (· = W)) (A := A) rfl (hW.fits.mono fun _ e => e ▸ w) (hl.mono fun _ e => e ▸ w))
          (fun {Ts xs} hx => by
            have := hW.admits
            have := hl.takes
            have hx : TCVLA A P Ts xs := tcvla_iff.2 ((tcvla_iff.1 hx).imp fun _ _ => (hW.ask w).tcv)
            exact ⟨tcvl_tr hx, (tcvla_iff.1 hx).imp fun _ _ => this.asks⟩) ha hb
          (trq_mono (fun _ e => e ▸ w) h1) (trq_mono (fun _ e => e ▸ w) h2)
      | per _ h => exact h W w
    · exact per_of_ev (hW.runs w) ha hb h
  | symm _ ih => exact perT_symm _ _ _ ih
  | trans _ _ ih1 ih2 => exact perT_trans _ _ _ _ ih1 ih2

theorem selfW_of_per (_on : ByResults.on) (hW : Worlds Ws A O P) {T : Ty} {a : Value}
    (h : ∀ W, Ws W → PerS W P T a a) : SelfW Ws A P T a :=
  ⟨(hW.ask hW.mem).tcv (perT_tcv _ _ _ (h O hW.mem)), fun _ => h⟩

theorem stepW_of_per (on : ByResults.on) (hW : Worlds Ws A O P) {T : Ty} {a b : Value} (h : ∀ W, Ws W → PerS W P T a b) :
    StepW Ws A P T a b :=
  ⟨selfW_of_per on hW fun W w => perT_left (h W w), selfW_of_per on hW fun W w => perT_right (h W w),
    .inl (.per on h)⟩

/-- Where the classes go by results, they are the values that are the same as functions. -/
theorem sameW_iff_per (on : ByResults.on) (hW : Worlds Ws A O P) {T : Ty} {a b : Value} :
    SameW Ws A P T a b ↔ ∀ W, Ws W → PerS W P T a b :=
  ⟨fun h _ w => sameW_per on hW h w, fun h => .step (stepW_of_per on hW h)⟩

theorem relTs_per (on : ByResults.on) (hW : Worlds Ws A O P) {W : Oracle} (w : Ws W) :
    ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws A P) Ts xs ys → PerL (fnSpec W P) Ts xs ys
  | [], [], [], _ => by simp only [PerL]
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    simp only [PerL]; exact ⟨sameW_per on hW h w, relTs_per on hW w t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Functions that are the same with every oracle of `Ws`, at arguments that are. -/
theorem apply_per (on : ByResults.on) (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : ∀ W, Ws W → PerS W P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : ∀ W, Ws W → PerL (fnSpec W P) Ts xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameW Ws A P U a b := by
  have key : ∀ W, Ws W → ∃ m b, apply W P true m g ys = .Ok b ∧ PerS W P U a b := fun W w => by
    have hp := perT_fn (hf W w)
    exact (hp.2.2 xs ys (hx W w)).2.1 n a (hW.up w ha)
  obtain ⟨m, b, hb, -⟩ := key O hW.mem
  refine ⟨m, b, hb, .step (stepW_of_per on hW fun W w => ?_)⟩
  obtain ⟨m', b', hb', h⟩ := key W w
  cases (hW.runs w).uniq (hW.up w hb) hb'
  exact h

/-! ### Classes by the typed relation -/

/-- Function values related both ways, applied to arguments related both ways, with one leaf
relation, have results related both ways. -/
theorem results_tr (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws A P (.FunctionType Ts U) f) (hg : SelfW Ws A P (.FunctionType Ts U) g)
    {xs ys : List Value} (hx : SelfsW Ws A P Ts xs) (hy : SelfsW Ws A P Ts ys)
    (h : ∃ l : Leaf, LeafOks Ws A P l ∧ (TRq Ws P l (.FunctionType Ts U) f g ∧
      TRq Ws P l (.FunctionType Ts U) g f) ∧ TRLq Ws P l Ts xs ys ∧ TRLq Ws P l Ts ys xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws A P U a b := by
  obtain ⟨l, hl, hfg, hxy⟩ := h
  have hO := hW.runs hW.mem
  have := hW.admits
  have ht := hl.takes
  have hok := hl.ok hW.mem hW.fits
  have hsy := hl.2.2.1
  obtain ⟨L, rfl⟩ := hl.1
  have := hsy _ rfl
  have hxl := (tcvla_iff.1 hx.1).imp fun _ _ => ht.asks
  have hyl := (tcvla_iff.1 hy.1).imp fun _ _ => ht.asks
  obtain ⟨m, b, hb, hab⟩ := tr_apply_allR (A := A) hW.mem hO hok (hW.ask hW.mem) hfg.1 hxy.1 hxl hyl ha
  obtain ⟨_, a', ha', hba⟩ := tr_apply_allR (A := A) hW.mem hO hok (hW.ask hW.mem) hfg.2 hxy.2 hyl hxl hb
  cases hO.uniq ha ha'
  exact ⟨m, b, hb, results_self hW hf hx ha, results_self hW hg hy hb, .inl (.tr _ hl hab hba)⟩

/-- Equivalent function values, applied to equivalent arguments, have equivalent results. -/
theorem results_ev (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws A P (.FunctionType Ts U) f) (hg : SelfW Ws A P (.FunctionType Ts U) g)
    (hfg : Inox.Equivalent.EV f g) {xs ys : List Value} (hx : SelfsW Ws A P Ts xs)
    (hy : SelfsW Ws A P Ts ys) (hxy : Inox.Equivalent.EVs xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws A P U a b := by
  obtain ⟨b, hb, hab⟩ := ((hW.runs hW.mem).ev hfg hxy).ok ha
  exact ⟨n, b, hb, results_self hW hf hx ha, results_self hW hg hy hb, .inr hab⟩

/-- Function values of one step, applied to one list of arguments, give results of one step. -/
theorem stepW_fun (off : ¬ByResults.on) (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : StepW Ws A P (.FunctionType Ts U) f g) {xs : List Value} (hs : SelfsW Ws A P Ts xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g xs = .Ok b ∧ StepW Ws A P U a b :=
  hf.2.2.elim
    (fun h => results_tr hW hf.1 hf.2.1 hs hs (match h with
      | .tr l hl h1 h2 => have := hW.admits; have := hl.takes
        ⟨l, hl, ⟨h1, h2⟩, tcvl_tr hs.1, tcvl_tr hs.1⟩
      | .per on _ => (off on).elim) ha)
    fun h => results_ev hW hf.1 hf.2.1 h hs hs (Inox.Equivalent.values_refl' xs) ha

/-- One function value, applied to lists of arguments of one step, gives results of one step. -/
theorem stepW_args (off : ¬ByResults.on) (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws A P (.FunctionType Ts U) f) {xs ys : List Value} (hs : StepLW Ws A P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m f ys = .Ok b ∧ StepW Ws A P U a b :=
  hs.2.2.elim
    (fun h => results_tr hW hf hf hs.1 hs.2.1 (match h with
      | .tr l hl h1 h2 => have := hW.admits; have := hl.takes
        ⟨l, hl, ⟨tcv_tr hf.1, tcv_tr hf.1⟩, h1, h2⟩
      | .per on _ => (off on).elim) ha)
    fun h => results_ev hW hf hf (Inox.Equivalent.eqv_refl f) hs.1 hs.2.1 h ha

omit [ByResults] in
/-- Results that the steps of a chain keep, the chain keeps, both ways. -/
theorem gen_results {α : Type} {S : α → α → Prop} (hS : ∀ {a b}, S a b → S b a)
    {R : Value → Value → Prop} {H : α → Value → Prop}
    (h : ∀ {x y}, S x y → ∀ a, H x a → ∃ b, H y b ∧ Gen R a b) {x y : α} (hg : Gen S x y) :
    (∀ a, H x a → ∃ b, H y b ∧ Gen R a b) ∧ (∀ b, H y b → ∃ a, H x a ∧ Gen R a b) := by
  induction hg with
  | step hs =>
    refine ⟨h hs, fun b hb => ?_⟩
    obtain ⟨a, ha, hba⟩ := h (hS hs) b hb
    exact ⟨a, ha, .symm hba⟩
  | symm _ ih =>
    exact ⟨fun b hb => let ⟨a, ha, h⟩ := ih.2 b hb; ⟨a, ha, .symm h⟩,
      fun a ha => let ⟨b, hb, h⟩ := ih.1 a ha; ⟨b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · obtain ⟨b, hb, hab⟩ := ih1.1 a ha
      obtain ⟨c, hc, hbc⟩ := ih2.1 b hb
      exact ⟨c, hc, .trans hab hbc⟩
    · obtain ⟨b, hb, hbc⟩ := ih2.2 c hc
      obtain ⟨a, ha, hab⟩ := ih1.2 b hb
      exact ⟨a, ha, .trans hab hbc⟩

/-- Along a chain of function values, at fixed arguments related to themselves: results of one
class, both ways. -/
theorem sameW_apply_fun (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {xs : List Value}
    (hxs : SelfsW Ws A P Ts xs) {f g : Value} (h : SameW Ws A P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ SameW Ws A P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws A P U a b) := by
  by_cases on : ByResults.on
  · exact ⟨fun n a ha => apply_per on hW (fun W w => sameW_per on hW h w)
      (hxs.2 on) ha, fun n b hb =>
        let ⟨m, a, ha, h⟩ := apply_per on hW (fun W w => perT_symm _ _ _ (sameW_per on hW h w))
          (hxs.2 on) hb
        ⟨m, a, ha, .symm h⟩⟩
  obtain ⟨h1, h2⟩ := gen_results (H := fun f a => ∃ n, apply O P true n f xs = .Ok a) stepW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_fun on hW hs hxs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

/-- A function value related to itself, along a chain of lists of arguments: results of one
class, both ways. -/
theorem sameW_apply_args (off : ¬ByResults.on) (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws A P (.FunctionType Ts U) f) {xs ys : List Value} (h : Gen (StepLW Ws A P Ts) xs ys) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m f ys = .Ok b ∧ SameW Ws A P U a b) ∧
    (∀ n b, apply O P true n f ys = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws A P U a b) := by
  obtain ⟨h1, h2⟩ := gen_results (H := fun xs a => ∃ n, apply O P true n f xs = .Ok a) stepLW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_args off hW hf hs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

theorem selfsW_nil : SelfsW Ws A P [] [] := ⟨.nil, fun _ _ _ => by simp only [PerL]⟩

theorem selfsW_cons {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value} (h : SelfW Ws A P T x)
    (t : SelfsW Ws A P Ts xs) : SelfsW Ws A P (T :: Ts) (x :: xs) :=
  ⟨.cons h.1 t.1, fun on W w => by simp only [PerL]; exact ⟨h.2 on W w, t.2 on W w⟩⟩

theorem selfsW_consE {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfsW Ws A P (T :: Ts) (x :: xs)) : SelfW Ws A P T x ∧ SelfsW Ws A P Ts xs :=
  ⟨⟨by cases h.1 with | cons h _ => exact h, fun on W w => by
      have := h.2 on W w; simp only [PerL] at this; exact this.1⟩,
    ⟨by cases h.1 with | cons _ t => exact t, fun on W w => by
      have := h.2 on W w; simp only [PerL] at this; exact this.2⟩⟩

/-- Changing the head of the arguments along a chain. -/
theorem gen_head [EvalAdmits A P] {T : Ty} {Ts : List Ty} {xs : List Value} (hxs : SelfsW Ws A P Ts xs) {a b : Value}
    (h : SameW Ws A P T a b) : Gen (StepLW Ws A P (T :: Ts)) (a :: xs) (b :: xs) := by
  induction h with
  | step h =>
    exact .step ⟨selfsW_cons h.1 hxs, selfsW_cons h.2.1 hxs,
      h.2.2.imp (fun h => match h with
        | .tr l hl h1 h2 => have := hl.takes
          .tr l hl (.cons h1 (tcvl_tr hxs.1)) (.cons h2 (tcvl_tr hxs.1))
        | .per on h => .per on fun W w => by simp only [PerL]; exact ⟨h W w, hxs.2 on W w⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨h, Inox.Equivalent.values_refl' xs⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Changing the tail of the arguments along a chain. -/
theorem gen_tail [EvalAdmits A P] {T : Ty} {Ts : List Ty} {a : Value} (ha : SelfW Ws A P T a) {xs ys : List Value}
    (h : Gen (StepLW Ws A P Ts) xs ys) : Gen (StepLW Ws A P (T :: Ts)) (a :: xs) (a :: ys) := by
  induction h with
  | step h =>
    exact .step ⟨selfsW_cons ha h.1, selfsW_cons ha h.2.1,
      h.2.2.imp (fun h => match h with
        | .tr l hl h1 h2 => have := hl.takes
          .tr l hl (.cons (tcv_tr ha.1) h1) (.cons (tcv_tr ha.1) h2)
        | .per on h => .per on fun W w => by simp only [PerL]; exact ⟨ha.2 on W w, h W w⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨Inox.Equivalent.eqv_refl a, h⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem genL_self {Ts : List Ty} {xs ys : List Value} (h : Gen (StepLW Ws A P Ts) xs ys) :
    SelfsW Ws A P Ts xs ∧ SelfsW Ws A P Ts ys := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Arguments of one class position by position are one chain of lists. -/
theorem gen_of_relTs [EvalAdmits A P] : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws A P) Ts xs ys →
    Gen (StepLW Ws A P Ts) xs ys
  | [], [], [], _ => .step ⟨selfsW_nil, selfsW_nil, .inl (.tr _ leafOks_self .nil .nil)⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    have ht := gen_of_relTs t
    exact .trans (gen_head (genL_self ht).1 h) (gen_tail (sameW_self h).2 ht)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Function values of one class, applied to arguments of one class position by position, have
results of one class. -/
theorem sameW_apply (hW : Worlds Ws A O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SameW Ws A P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (SameW Ws A P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameW Ws A P U a b := by
  by_cases on : ByResults.on
  · exact apply_per on hW (fun W w => sameW_per on hW hf w) (fun W w => relTs_per on hW w hx) ha
  have := hW.admits
  have hg := gen_of_relTs hx
  obtain ⟨m, b, hb, hab⟩ := (sameW_apply_fun hW (genL_self hg).1 hf).1 n a ha
  obtain ⟨m', c, hc, hbc⟩ := (sameW_apply_args on hW (sameW_self hf).2 hg).1 m b hb
  exact ⟨m', c, hc, .trans hab hbc⟩

/-! ## The classes of the codes -/

/-- The oracles with which the values of one class are related: the oracle, and, where the program
doesn't compare functions, its evaluation with any answers that agree with determination. A
function value may assume a proposition that isn't determined; its typing speaks of its results
with all such answers. Extensional equality compares the results with the oracle's answers only, and
so do classes by results. -/
def World (O : Oracle) (P : Program) (W : Oracle) : Prop :=
  W = O ∨ (¬Inox.Bridge.IsExt P ∧ ¬ByResults.on) ∧ ∃ qa, O.ConsistentC qa ∧ W = O.withAnswers qa

theorem world_self : World O P O := .inl rfl

theorem world_ext (hE : Inox.Bridge.IsExt P) {W : Oracle} (h : World O P W) : W = O :=
  h.elim id fun h => (h.1.1 hE).elim

theorem KeepsAdmitted.world [h : KeepsAdmitted O P] {W : Oracle} (hW : World O P W) :
    CollsOk (.admitted O P) W P := by
  rcases hW with rfl | ⟨-, qa, hqa, rfl⟩
  · exact h.colls
  · exact h.collsWith hqa

theorem world_on (on : ByResults.on) {W : Oracle} (h : World O P W) : W = O :=
  h.elim id fun h => (h.1.2 on).elim

/-- The value `a` is one that the semantics admits at the type `T`, and, where the classes go by
results, the same as itself as a function. -/
abbrev SelfT (O : Oracle) (P : Program) : Ty → Value → Prop := SelfW (World O P) (.admitted O P) P

theorem SelfT.tcv {T : Ty} {a : Value} (h : SelfT O P T a) : TCV O P T a := h.1

theorem SelfT.tr {T : Ty} {a : Value} (h : SelfT O P T a) : TR (World O P) P T a a := tcv_tr h.1

/-- Values that the semantics admits are of a class; where the classes go by results, those that are
the same as themselves as functions. -/
theorem selfT_of_tcv {T : Ty} {v : Value} (h : TCV O P T v)
    (hp : ByResults.on → PerS O P T v v) : SelfT O P T v :=
  ⟨h, fun on _ hW => world_on on hW ▸ hp on⟩

theorem SelfT.per {T : Ty} {a : Value} (h : SelfT O P T a) (on : ByResults.on) : PerS O P T a a :=
  h.2 on O world_self

/-- Values of type-checked closures related both ways with the only oracle of `World`, where the
program compares functions, are one step of a class. -/
theorem cstep_ext (hE : Inox.Bridge.IsExt P) {T : Ty} {a b : Value} (ha : SelfT O P T a)
    (hb : SelfT O P T b) (h : Both (· = O) (.admitted O P) P T a b) :
    StepW (World O P) (.admitted O P) P T a b :=
  ⟨ha, hb, .inl (h.mono fun _ hW => world_ext hE hW)⟩

/-- The arguments `xs` are values that the semantics admits at the types `Ts`, each the same as itself
as a function where the classes go by results. -/
abbrev SelfTs (O : Oracle) (P : Program) : List Ty → List Value → Prop :=
  SelfsW (World O P) (.admitted O P) P

/-- One step of a class at the type `T`, with the oracles of `World`. -/
abbrev CStep (O : Oracle) (P : Program) : Ty → Value → Value → Prop :=
  StepW (World O P) (.admitted O P) P

theorem cstep_self [EvalAdmits (.admitted O P) P] {T : Ty} {a : Value} (h : SelfT O P T a) : CStep O P T a a := stepW_self h

/-- Values of one class at the type `T`. -/
abbrev CSame (O : Oracle) (P : Program) (T : Ty) : Value → Value → Prop := Gen (CStep O P T)

theorem csame_self {T : Ty} {a b : Value} (h : CSame O P T a b) :
    SelfT O P T a ∧ SelfT O P T b := sameW_self h

theorem runs_world [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {W : Oracle}
    (h : World O P W) : RunsAt O W P := by
  rcases h with rfl | ⟨-, qa, hqa, rfl⟩
  · exact ⟨runs_of_sound hO hT, rfl⟩
  · exact runsAt_withAnswers hO hqa

/-- A result with the oracle's answers is one with every oracle of `World`. -/
theorem apply_world {P' : Program} (hT : O.TypingWF P') {W : Oracle}
    (h : World O P W) {n : Int} {f : Value} {vs : List Value} {v : Value}
    (ha : apply O P true n f vs = .Ok v) : apply W P true n f vs = .Ok v := by
  rcases h with rfl | ⟨-, qa, hqa, rfl⟩
  · exact ha
  · classical
    rw [← Inox.QEquiv.apply_with_eq]
    rw [← apply_with_answer_eq] at ha
    let qa1 : Question → Bool := fun q => qa q || O.answer q
    have hag : AgreeGuard qa1 qa := by
      constructor <;> intro Q env p <;> simp only [qa1] <;>
        rw [Bool.or_eq_left_iff_imp] <;> intro hq <;>
        exact hqa.2 _ _ (hT.true_detC _ (by simp [Question.IsExt]) hq)
    rw [← apply_with_congr' (fun _ => hag)]
    exact apply_with_ok_mono (fun q hq => by simp [qa1, hq]) ha

theorem worlds_world [h : KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') :
    Worlds (World O P) (.admitted O P) O P := ⟨world_self, h.admits, inferInstance, h.world, fun h => (runs_world hO hT h).toRuns, apply_world hT,
    fun h => (runs_world hO hT h).adm⟩

/-- `sameW_apply_fun` for the classes of the codes. -/
theorem csame_apply_fun [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {xs : List Value} (hxs : SelfTs O P Ts xs) {f g : Value}
    (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) :=
  sameW_apply_fun (worlds_world hO hT) hxs h

/-- Codes by classes keep the application graph a function: function values of one class,
applied to arguments of one class position by position, have results of one class. -/
theorem csame_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f g : Value}
    (hf : CSame O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b :=
  sameW_apply (worlds_world hO hT) hf hx ha

/-- Where the classes go by results, they are the values that are the same as functions. -/
theorem csame_iff_per [KeepsAdmitted O P] (on : ByResults.on) (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {T : Ty}
    {a b : Value} : CSame O P T a b ↔ PerS O P T a b :=
  (sameW_iff_per on (worlds_world hO hT)).trans
    ⟨fun h => h O world_self, fun h _ w => world_on on w ▸ h⟩

/-! ## Codes by classes, at a type -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the
class. -/
noncomputable def crep (O : Oracle) (P : Program) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSame O P T v)

theorem crep_same [EvalAdmits (.admitted O P) P] {T : Ty} {v : Value} (hv : SelfT O P T v) : CSame O P T v (crep O P T v) :=
  @Classical.epsilon_spec Value (CSame O P T v) ⟨v, .step (cstep_self hv)⟩

theorem crep_eq {T : Ty} {v w : Value} (h : CSame O P T v w) : crep O P T v = crep O P T w := by
  have : CSame O P T v = CSame O P T w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold crep
  rw [this]

end Inox.Joined
