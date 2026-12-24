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

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [ByResults]

/-- Lists related position by position at the types `Ts`. -/
def RelTs (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelTs R Ts xs ys
  | _, _, _ => False

/-! ## Steps with several oracles, and classes -/

variable {Ws : Oracle → Prop}

/-- The value `a` is one of type-checked closures of the type `T`, with every oracle of `Ws`, and the
same as itself as a function where the classes go by results. -/
def SelfW (Ws : Oracle → Prop) (P : Program) (T : Ty) (a : Value) : Prop :=
  ∀ W, Ws W → TCV W P T a ∧ (ByResults.on → PerS W P T a a)

/-- Values related with the leaf relation are related the other way around. -/
def LeafSymm (Ws : Oracle → Prop) (P : Program) (l : Leaf) : Prop :=
  ∀ T a b, TRq Ws P l T a b → TRq Ws P l T b a

/-- What the classes need of a leaf relation, with any oracles of `Ws`: applications keep it, and
values related with it are related the other way around. -/
def LeafOks (Ws : Oracle → Prop) (P : Program) (l : Leaf) : Prop :=
  ∀ V : Oracle → Prop, (∃ W, V W) → (∀ W, V W → Ws W) → LeafOk V P l ∧ LeafSymm V P l

omit [ByResults] in
theorem leafOks_none : LeafOks Ws P none := fun _ _ _ => ⟨leafOk_none, fun _ _ _ => tr_symm⟩

omit [ByResults] in
theorem LeafOks.ok (hm : Ws O) {l : Leaf} (h : LeafOks Ws P l) : LeafOk Ws P l :=
  (h Ws ⟨O, hm⟩ fun _ h => h).1

omit [ByResults] in
theorem LeafOks.symm (hm : Ws O) {l : Leaf} (h : LeafOks Ws P l) : LeafSymm Ws P l :=
  (h Ws ⟨O, hm⟩ fun _ h => h).2

omit [ByResults] in
theorem LeafOks.syn (hm : Ws O) {l : Leaf} (h : LeafOks Ws P l) : Syn l := (h.ok hm).syn

omit [ByResults] in
theorem LeafOks.mono {Vs : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) {l : Leaf}
    (h : LeafOks Ws P l) : LeafOks Vs P l := fun V hm hV => h V hm fun W h => hs W (hV W h)

omit [ByResults] in
/-- With one oracle, a leaf relation is one of `LeafOks` where it is with this oracle. -/
theorem leafOks_one {l : Leaf} (h : LeafOk (· = O) P l) (hs : LeafSymm (· = O) P l) :
    LeafOks (· = O) P l := fun V ⟨W, hW⟩ hV => by
  rw [show V = (· = O) from funext fun W' => propext ⟨hV W', fun h => h ▸ hV W hW ▸ hW⟩]
  exact ⟨h, hs⟩

/-- Values related at the type `T` both ways, with a leaf relation that applications keep, or none,
or the same as functions with each oracle where the classes go by results. -/
inductive Both (Ws : Oracle → Prop) (P : Program) (T : Ty) (a b : Value) : Prop where
  | tr (l : Leaf) (hl : LeafOks Ws P l) (h : TRq Ws P l T a b) (h' : TRq Ws P l T b a)
  | per (on : ByResults.on) (h : ∀ W, Ws W → PerS W P T a b)

/-- `Both` position by position, with one leaf relation. -/
inductive Boths (Ws : Oracle → Prop) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop where
  | tr (l : Leaf) (hl : LeafOks Ws P l) (h : TRLq Ws P l Ts xs ys) (h' : TRLq Ws P l Ts ys xs)
  | per (on : ByResults.on) (h : ∀ W, Ws W → PerL (fnSpec W P) Ts xs ys)

theorem Both.symm {T : Ty} {a b : Value} : Both Ws P T a b → Both Ws P T b a
  | .tr l hl h1 h2 => .tr l hl h2 h1
  | .per on h => .per on fun W w => perT_symm _ _ _ (h W w)

theorem Boths.symm {Ts : List Ty} {xs ys : List Value} : Boths Ws P Ts xs ys → Boths Ws P Ts ys xs
  | .tr l hl h1 h2 => .tr l hl h2 h1
  | .per on h => .per on fun W w => perL_symm (h W w)

/-- Values related with some oracles are related with fewer. -/
theorem Both.mono {Vs : Oracle → Prop} (hs : ∀ W, Vs W → Ws W) {T : Ty} {a b : Value} :
    Both Ws P T a b → Both Vs P T a b
  | .tr l hl h1 h2 => .tr l (hl.mono hs) (trq_mono hs h1) (trq_mono hs h2)
  | .per on h => .per on fun W w => h W (hs W w)

/-- Values of `Both` are related both ways with each of the oracles, with a leaf relation or none. -/
theorem Both.trq {W : Oracle} (w : Ws W) {T : Ty} {a b : Value} :
    Both Ws P T a b → ∃ l : Leaf, TRq (· = W) P l T a b ∧ TRq (· = W) P l T b a
  | .tr l _ h1 h2 => ⟨l, trq_mono (fun _ e => e ▸ w) h1, trq_mono (fun _ e => e ▸ w) h2⟩
  | .per _ h => ⟨_, trq_of_perS (h W w), trq_of_perS (perT_symm _ _ _ (h W w))⟩

/-- First-order values of one normal form are related both ways. -/
theorem both_fo {T : Ty} {a b : Value} (hT : FoTy P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (h : canonD a = canonD b) : Both Ws P T a b :=
  .tr none leafOks_none (.perm hT ha hb h) (.perm hT hb ha h.symm)

theorem both_self {W : Oracle} {T : Ty} {a : Value} (h : TCV W P T a) : Both Ws P T a a :=
  .tr none leafOks_none (tcv_tr h) (tcv_tr h)

/-- One step at the type `T`: values of type-checked closures related both ways with the oracles
of `Ws`, or equivalent: the same but for the names of their bound variables and for how their
closures bind type parameters. -/
def StepW (Ws : Oracle → Prop) (P : Program) (T : Ty) (a b : Value) : Prop :=
  SelfW Ws P T a ∧ SelfW Ws P T b ∧ (Both Ws P T a b ∨ Inox.Equivalent.EV a b)

theorem stepW_self (hm : Ws O) {T : Ty} {a : Value} (h : SelfW Ws P T a) : StepW Ws P T a a :=
  ⟨h, h, .inl (both_self (h O hm).1)⟩

theorem stepW_symm {T : Ty} {a b : Value} (h : StepW Ws P T a b) : StepW Ws P T b a :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => h.symm) Inox.Equivalent.eqv_symm⟩

/-- Values of one class at the type `T`, with the oracles of `Ws`. -/
abbrev SameW (Ws : Oracle → Prop) (P : Program) (T : Ty) : Value → Value → Prop :=
  Gen (StepW Ws P T)

theorem sameW_self {T : Ty} {a b : Value} (h : SameW Ws P T a b) :
    SelfW Ws P T a ∧ SelfW Ws P T b := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Classes with fewer oracles are coarser. -/
theorem sameW_mono {Ws' : Oracle → Prop} (hs : ∀ W, Ws' W → Ws W) {T : Ty} {a b : Value}
    (h : SameW Ws P T a b) : SameW Ws' P T a b := by
  induction h with
  | step h => exact .step ⟨fun W hW => h.1 W (hs W hW), fun W hW => h.2.1 W (hs W hW),
      h.2.2.imp_left fun h => h.mono hs⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The arguments `xs` are of type-checked closures of the types `Ts`, with every oracle of `Ws`,
and each the same as itself as a function where the classes go by results. -/
def SelfsW (Ws : Oracle → Prop) (P : Program) (Ts : List Ty) (xs : List Value) : Prop :=
  ∀ W, Ws W → TCVL W P Ts xs ∧ (ByResults.on → PerL (fnSpec W P) Ts xs xs)

/-- One step of lists of arguments of type-checked closures: related position by position both ways,
or equivalent. -/
def StepLW (Ws : Oracle → Prop) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop :=
  SelfsW Ws P Ts xs ∧ SelfsW Ws P Ts ys ∧
    (Boths Ws P Ts xs ys ∨ Inox.Equivalent.EVs xs ys)

theorem stepLW_symm {Ts : List Ty} {xs ys : List Value} (h : StepLW Ws P Ts xs ys) :
    StepLW Ws P Ts ys xs :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h => h.symm) Inox.Equivalent.values_symm'⟩

/-- What steps with the oracles of `Ws` need of them, `O` being one: a result with `O` is one with
each of them. -/
structure Worlds (Ws : Oracle → Prop) (O : Oracle) (P : Program) : Prop where
  mem : Ws O
  runs : ∀ {W : Oracle}, Ws W → Runs W P
  up : ∀ {W : Oracle}, Ws W → ∀ {n : Int} {f : Value} {vs : List Value} {v : Value},
    apply O P true n f vs = .Ok v → apply W P true n f vs = .Ok v

omit [ByResults] in
/-- One oracle. -/
theorem worlds_one (hO : Runs O P) : Worlds (· = O) O P := ⟨rfl, fun h => h ▸ hO, fun h => h ▸ id⟩

/-- The results of a type-checked function value at arguments of its types are of its results. -/
theorem results_self (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) {xs : List Value} (hx : SelfsW Ws P Ts xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) : SelfW Ws P U a := fun W h => by
  refine ⟨tcv_apply (fun _ => tcv_eval (hW.runs h).rest (hW.runs h).mono _) (hf W h).1 (hx W h).1
    (hW.up h ha), fun on => ?_⟩
  have hp := perT_fn ((hf W h).2 on)
  obtain ⟨m, b, hb, hab⟩ := (hp.2.2 xs xs ((hx W h).2 on)).2.1 n a (hW.up h ha)
  cases (hW.runs h).uniq (hW.up h ha) hb
  exact hab

/-! ### Classes by results -/

/-- Where the classes go by results, values of one class are the same as functions. -/
theorem sameW_per (on : ByResults.on) (hW : Worlds Ws O P) {T : Ty} {a b : Value}
    (h : SameW Ws P T a b) {W : Oracle} (w : Ws W) : PerS W P T a b := by
  induction h with
  | step h =>
    have ha := (h.1 W w).2 on
    have hb := (h.2.1 W w).2 on
    rcases h.2.2 with h | h
    · cases h with
      | tr l hl h1 h2 =>
        exact per_of_both (hW.runs w)
          (LeafOks.ok (O := W) (Ws := (· = W)) rfl (hl.mono fun _ e => e ▸ w)) ha hb
          (trq_mono (fun _ e => e ▸ w) h1) (trq_mono (fun _ e => e ▸ w) h2)
      | per _ h => exact h W w
    · exact per_of_ev (hW.runs w) ha hb h
  | symm _ ih => exact perT_symm _ _ _ ih
  | trans _ _ ih1 ih2 => exact perT_trans _ _ _ _ ih1 ih2

theorem selfW_of_per {T : Ty} {a : Value} (h : ∀ W, Ws W → PerS W P T a a) : SelfW Ws P T a :=
  fun W w => ⟨perT_tcv _ _ _ (h W w), fun _ => h W w⟩

theorem stepW_of_per (on : ByResults.on) {T : Ty} {a b : Value} (h : ∀ W, Ws W → PerS W P T a b) :
    StepW Ws P T a b :=
  ⟨selfW_of_per fun W w => perT_left (h W w), selfW_of_per fun W w => perT_right (h W w),
    .inl (.per on h)⟩

/-- Where the classes go by results, they are the values that are the same as functions. -/
theorem sameW_iff_per (on : ByResults.on) (hW : Worlds Ws O P) {T : Ty} {a b : Value} :
    SameW Ws P T a b ↔ ∀ W, Ws W → PerS W P T a b :=
  ⟨fun h _ w => sameW_per on hW h w, fun h => .step (stepW_of_per on h)⟩

theorem relTs_per (on : ByResults.on) (hW : Worlds Ws O P) {W : Oracle} (w : Ws W) :
    ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys → PerL (fnSpec W P) Ts xs ys
  | [], [], [], _ => by simp only [PerL]
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    simp only [PerL]; exact ⟨sameW_per on hW h w, relTs_per on hW w t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Functions that are the same with every oracle of `Ws`, at arguments that are. -/
theorem apply_per (on : ByResults.on) (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : ∀ W, Ws W → PerS W P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : ∀ W, Ws W → PerL (fnSpec W P) Ts xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameW Ws P U a b := by
  have key : ∀ W, Ws W → ∃ m b, apply W P true m g ys = .Ok b ∧ PerS W P U a b := fun W w => by
    have hp := perT_fn (hf W w)
    exact (hp.2.2 xs ys (hx W w)).2.1 n a (hW.up w ha)
  obtain ⟨m, b, hb, -⟩ := key O hW.mem
  refine ⟨m, b, hb, .step (stepW_of_per on fun W w => ?_)⟩
  obtain ⟨m', b', hb', h⟩ := key W w
  cases (hW.runs w).uniq (hW.up w hb) hb'
  exact h

/-! ### Classes by the typed relation -/

/-- Function values related both ways, applied to arguments related both ways, with one leaf
relation, have results related both ways. -/
theorem results_tr (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) (hg : SelfW Ws P (.FunctionType Ts U) g)
    {xs ys : List Value} (hx : SelfsW Ws P Ts xs) (hy : SelfsW Ws P Ts ys)
    (h : ∃ l : Leaf, LeafOks Ws P l ∧ (TRq Ws P l (.FunctionType Ts U) f g ∧
      TRq Ws P l (.FunctionType Ts U) g f) ∧ TRLq Ws P l Ts xs ys ∧ TRLq Ws P l Ts ys xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws P U a b := by
  obtain ⟨l, hl, hfg, hxy⟩ := h
  have hO := hW.runs hW.mem
  obtain ⟨m, b, hb, hab⟩ := tr_apply_allR hW.mem hO (hl.ok hW.mem) hfg.1 hxy.1 ha
  obtain ⟨_, a', ha', hba⟩ := tr_apply_allR hW.mem hO (hl.ok hW.mem) hfg.2 hxy.2 hb
  cases hO.uniq ha ha'
  exact ⟨m, b, hb, results_self hW hf hx ha, results_self hW hg hy hb, .inl (.tr l hl hab hba)⟩

/-- Equivalent function values, applied to equivalent arguments, have equivalent results. -/
theorem results_ev (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) (hg : SelfW Ws P (.FunctionType Ts U) g)
    (hfg : Inox.Equivalent.EV f g) {xs ys : List Value} (hx : SelfsW Ws P Ts xs)
    (hy : SelfsW Ws P Ts ys) (hxy : Inox.Equivalent.EVs xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws P U a b := by
  obtain ⟨b, hb, hab⟩ := ((hW.runs hW.mem).ev hfg hxy).ok ha
  exact ⟨n, b, hb, results_self hW hf hx ha, results_self hW hg hy hb, .inr hab⟩

/-- Function values of one step, applied to one list of arguments, give results of one step. -/
theorem stepW_fun (off : ¬ByResults.on) (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : StepW Ws P (.FunctionType Ts U) f g) {xs : List Value} (hs : SelfsW Ws P Ts xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g xs = .Ok b ∧ StepW Ws P U a b :=
  hf.2.2.elim
    (fun h => results_tr hW hf.1 hf.2.1 hs hs (match h with
      | .tr l hl h1 h2 => have := hl.syn hW.mem
        ⟨l, hl, ⟨h1, h2⟩, tcvl_tr (hs O hW.mem).1, tcvl_tr (hs O hW.mem).1⟩
      | .per on _ => (off on).elim) ha)
    fun h => results_ev hW hf.1 hf.2.1 h hs hs (Inox.Equivalent.values_refl' xs) ha

/-- One function value, applied to lists of arguments of one step, gives results of one step. -/
theorem stepW_args (off : ¬ByResults.on) (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) {xs ys : List Value} (hs : StepLW Ws P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m f ys = .Ok b ∧ StepW Ws P U a b :=
  hs.2.2.elim
    (fun h => results_tr hW hf hf hs.1 hs.2.1 (match h with
      | .tr l hl h1 h2 => have := hl.syn hW.mem
        ⟨l, hl, ⟨tcv_tr (hf O hW.mem).1, tcv_tr (hf O hW.mem).1⟩, h1, h2⟩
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
theorem sameW_apply_fun (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {xs : List Value}
    (hxs : SelfsW Ws P Ts xs) {f g : Value} (h : SameW Ws P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ SameW Ws P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws P U a b) := by
  by_cases on : ByResults.on
  · exact ⟨fun n a ha => apply_per on hW (fun W w => sameW_per on hW h w)
      (fun W w => (hxs W w).2 on) ha, fun n b hb =>
        let ⟨m, a, ha, h⟩ := apply_per on hW (fun W w => perT_symm _ _ _ (sameW_per on hW h w))
          (fun W w => (hxs W w).2 on) hb
        ⟨m, a, ha, .symm h⟩⟩
  obtain ⟨h1, h2⟩ := gen_results (H := fun f a => ∃ n, apply O P true n f xs = .Ok a) stepW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_fun on hW hs hxs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

/-- A function value related to itself, along a chain of lists of arguments: results of one
class, both ways. -/
theorem sameW_apply_args (off : ¬ByResults.on) (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) {xs ys : List Value} (h : Gen (StepLW Ws P Ts) xs ys) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m f ys = .Ok b ∧ SameW Ws P U a b) ∧
    (∀ n b, apply O P true n f ys = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws P U a b) := by
  obtain ⟨h1, h2⟩ := gen_results (H := fun xs a => ∃ n, apply O P true n f xs = .Ok a) stepLW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_args off hW hf hs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

theorem selfsW_nil : SelfsW Ws P [] [] := fun _ _ => ⟨.nil, fun _ => by simp only [PerL]⟩

theorem selfsW_cons {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value} (h : SelfW Ws P T x)
    (t : SelfsW Ws P Ts xs) : SelfsW Ws P (T :: Ts) (x :: xs) := fun W w =>
  ⟨.cons (h W w).1 (t W w).1, fun on => by simp only [PerL]; exact ⟨(h W w).2 on, (t W w).2 on⟩⟩

theorem selfsW_consE {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfsW Ws P (T :: Ts) (x :: xs)) : SelfW Ws P T x ∧ SelfsW Ws P Ts xs :=
  ⟨fun W w => ⟨by cases (h W w).1 with | cons h _ => exact h, fun on => by
      have := (h W w).2 on; simp only [PerL] at this; exact this.1⟩,
    fun W w => ⟨by cases (h W w).1 with | cons _ t => exact t, fun on => by
      have := (h W w).2 on; simp only [PerL] at this; exact this.2⟩⟩

/-- Changing the head of the arguments along a chain. -/
theorem gen_head (hm : Ws O) {T : Ty} {Ts : List Ty} {xs : List Value} (hxs : SelfsW Ws P Ts xs) {a b : Value}
    (h : SameW Ws P T a b) : Gen (StepLW Ws P (T :: Ts)) (a :: xs) (b :: xs) := by
  induction h with
  | step h =>
    exact .step ⟨selfsW_cons h.1 hxs, selfsW_cons h.2.1 hxs,
      h.2.2.imp (fun h => match h with
        | .tr l hl h1 h2 => have := hl.syn hm
          .tr l hl (.cons h1 (tcvl_tr (hxs O hm).1)) (.cons h2 (tcvl_tr (hxs O hm).1))
        | .per on h => .per on fun W w => by simp only [PerL]; exact ⟨h W w, (hxs W w).2 on⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨h, Inox.Equivalent.values_refl' xs⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Changing the tail of the arguments along a chain. -/
theorem gen_tail (hm : Ws O) {T : Ty} {Ts : List Ty} {a : Value} (ha : SelfW Ws P T a) {xs ys : List Value}
    (h : Gen (StepLW Ws P Ts) xs ys) : Gen (StepLW Ws P (T :: Ts)) (a :: xs) (a :: ys) := by
  induction h with
  | step h =>
    exact .step ⟨selfsW_cons ha h.1, selfsW_cons ha h.2.1,
      h.2.2.imp (fun h => match h with
        | .tr l hl h1 h2 => have := hl.syn hm
          .tr l hl (.cons (tcv_tr (ha O hm).1) h1) (.cons (tcv_tr (ha O hm).1) h2)
        | .per on h => .per on fun W w => by simp only [PerL]; exact ⟨(ha W w).2 on, h W w⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨Inox.Equivalent.eqv_refl a, h⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem genL_self {Ts : List Ty} {xs ys : List Value} (h : Gen (StepLW Ws P Ts) xs ys) :
    SelfsW Ws P Ts xs ∧ SelfsW Ws P Ts ys := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Arguments of one class position by position are one chain of lists. -/
theorem gen_of_relTs (hm : Ws O) : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys →
    Gen (StepLW Ws P Ts) xs ys
  | [], [], [], _ => .step ⟨selfsW_nil, selfsW_nil, .inl (.tr none leafOks_none .nil .nil)⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    have ht := gen_of_relTs hm t
    exact .trans (gen_head hm (genL_self ht).1 h) (gen_tail hm (sameW_self h).2 ht)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Function values of one class, applied to arguments of one class position by position, have
results of one class. -/
theorem sameW_apply (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SameW Ws P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (SameW Ws P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameW Ws P U a b := by
  by_cases on : ByResults.on
  · exact apply_per on hW (fun W w => sameW_per on hW hf w) (fun W w => relTs_per on hW w hx) ha
  have hg := gen_of_relTs hW.mem hx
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

theorem world_on (on : ByResults.on) {W : Oracle} (h : World O P W) : W = O :=
  h.elim id fun h => (h.1.2 on).elim

/-- The value `a` is one of type-checked closures of the type `T`, with every oracle of `World`. -/
abbrev SelfT (O : Oracle) (P : Program) : Ty → Value → Prop := SelfW (World O P) P

theorem SelfT.tcv {T : Ty} {a : Value} (h : SelfT O P T a) : TCV O P T a := (h O world_self).1

theorem SelfT.tr {T : Ty} {a : Value} (h : SelfT O P T a) : TR (World O P) P T a a := tcv_tr h.tcv

/-- Type-checked closures are so with every oracle; where the classes go by results, those that are
the same as themselves as functions are of a class. -/
theorem selfT_of_tcv {O' : Oracle} {T : Ty} {v : Value} (h : TCV O' P T v)
    (hp : ByResults.on → PerS O P T v v) : SelfT O P T v :=
  fun _ hW => ⟨tcv_oracle h, fun on => world_on on hW ▸ hp on⟩

theorem SelfT.per {T : Ty} {a : Value} (h : SelfT O P T a) (on : ByResults.on) : PerS O P T a a :=
  (h O world_self).2 on

/-- Values of type-checked closures related both ways with the only oracle of `World`, where the
program compares functions, are one step of a class. -/
theorem cstep_ext (hE : Inox.Bridge.IsExt P) {T : Ty} {a b : Value} (ha : SelfT O P T a)
    (hb : SelfT O P T b) (h : Both (· = O) P T a b) : StepW (World O P) P T a b :=
  ⟨ha, hb, .inl (h.mono fun _ hW => world_ext hE hW)⟩

/-- The arguments `xs` are of type-checked closures of the types `Ts`, with every oracle of
`World`. -/
abbrev SelfTs (O : Oracle) (P : Program) : List Ty → List Value → Prop := SelfsW (World O P) P

/-- One step of a class at the type `T`, with the oracles of `World`. -/
abbrev CStep (O : Oracle) (P : Program) : Ty → Value → Value → Prop := StepW (World O P) P

theorem cstep_self {T : Ty} {a : Value} (h : SelfT O P T a) : CStep O P T a a := stepW_self world_self h

/-- Values of one class at the type `T`. -/
abbrev CSame (O : Oracle) (P : Program) (T : Ty) : Value → Value → Prop := Gen (CStep O P T)

theorem csame_self {T : Ty} {a b : Value} (h : CSame O P T a b) :
    SelfT O P T a ∧ SelfT O P T b := sameW_self h

theorem runs_world (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {W : Oracle}
    (h : World O P W) : Runs W P := by
  rcases h with rfl | ⟨-, qa, hqa, rfl⟩
  · exact runs_of_sound hO hT
  · exact runs_withAnswers hO hqa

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

theorem worlds_world (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') :
    Worlds (World O P) O P := ⟨world_self, runs_world hO hT, apply_world hT⟩

/-- `sameW_apply_fun` for the classes of the codes. -/
theorem csame_apply_fun (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {xs : List Value} (hxs : SelfTs O P Ts xs) {f g : Value}
    (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) :=
  sameW_apply_fun (worlds_world hO hT) hxs h

/-- Codes by classes keep the application graph a function: function values of one class,
applied to arguments of one class position by position, have results of one class. -/
theorem csame_apply (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f g : Value}
    (hf : CSame O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b :=
  sameW_apply (worlds_world hO hT) hf hx ha

/-- Where the classes go by results, they are the values that are the same as functions. -/
theorem csame_iff_per (on : ByResults.on) (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {T : Ty}
    {a b : Value} : CSame O P T a b ↔ PerS O P T a b :=
  (sameW_iff_per on (worlds_world hO hT)).trans
    ⟨fun h => h O world_self, fun h _ w => world_on on w ▸ h⟩

/-! ## Codes by classes, at a type -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the
class. -/
noncomputable def crep (O : Oracle) (P : Program) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSame O P T v)

theorem crep_same {T : Ty} {v : Value} (hv : SelfT O P T v) : CSame O P T v (crep O P T v) :=
  @Classical.epsilon_spec Value (CSame O P T v) ⟨v, .step (cstep_self hv)⟩

theorem crep_eq {T : Ty} {v w : Value} (h : CSame O P T v w) : crep O P T v = crep O P T w := by
  have : CSame O P T v = CSame O P T w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold crep
  rw [this]

end Inox.Joined
