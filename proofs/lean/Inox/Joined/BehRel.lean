/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.MonoAll

/-!
# Applicative bisimilarity of values

Propositions captured in lambda bodies may mention variables of any types, functions included.
Lowering replaces captured functions by decoded ones that behave alike but differ in syntax, so
the truth of a captured proposition must depend only on the behaviour of the values it captures.

The relation is applicative bisimilarity: closures are related when, on the *same* arguments,
they give related results, eventually, in both directions, and get stuck alike; data values are
related field by field; propositions when they are the same expression in related environments.
The step `BStep S` is monotone in `S`, so bisimilarity is its greatest fixed point
(`Bisim v w := ∃ S, S ⊆ BStep S ∧ S v w`).

A relation by levels (as `TRk`) or by steps of fuel doesn't do here: the oracle answers questions
about closures (`ext_equal`, quantifiers, the types of closures) by their whole behaviours, which
no relation up to a finite level fixes. Congruence of bisimilarity (related arguments give
related results) is Howe's method, in later steps.
-/

namespace Inox.Joined
open Inox.Semantics

/-- A relation lifted to lists, position by position. -/
def LRel (S : Value → Value → Prop) : List Value → List Value → Prop
  | [], [] => True
  | x :: xs, y :: ys => S x y ∧ LRel S xs ys
  | _, _ => False

/-- A relation lifted to the entries of bags, with the same multiplicities. -/
def BagRel (S : Value → Value → Prop) : List BagEntry → List BagEntry → Prop
  | [], [] => True
  | .BagEntry x k :: xs, .BagEntry y l :: ys => k = l ∧ S x y ∧ BagRel S xs ys
  | _, _ => False

/-- A relation lifted to the entries of maps, keys and values. -/
def MapRel (S : Value → Value → Prop) : List MapEntry → List MapEntry → Prop
  | [], [] => True
  | .MapEntry a b :: xs, .MapEntry c d :: ys => S a c ∧ S b d ∧ MapRel S xs ys
  | _, _ => False

/-- A relation lifted to bindings, with the same names. -/
def BindRel (S : Value → Value → Prop) : List Binding → List Binding → Prop
  | [], [] => True
  | .Binding x a :: xs, .Binding y b :: ys => x = y ∧ S a b ∧ BindRel S xs ys
  | _, _ => False

/-- Results alike, at any fuel: a value of either side is matched, eventually, by a related value
of the other, and either gets stuck exactly when the other does. -/
def Alike (S : Value → Value → Prop) (F G : Int → Result Value) : Prop :=
  (∀ n r, F n = .Ok r → ∃ m r', G m = .Ok r' ∧ S r r') ∧
  (∀ m r', G m = .Ok r' → ∃ n r, F n = .Ok r ∧ S r r') ∧
  ((∃ n, F n = .Stuck) ↔ (∃ m, G m = .Stuck))

/-- The values that are their own observations: neither data with fields nor closures nor
propositions. -/
def scalarV : Value → Bool
  | .TupleV _ | .ClosureV .. | .SetV .. | .BagV .. | .MapV .. | .ADTV .. | .PropV .. => false
  | _ => true

/-- One step of bisimulation, given the relation `S` of the components. -/
def BStep (O : Oracle) (P : Program) (S : Value → Value → Prop) : Value → Value → Prop
  | .TupleV xs, .TupleV ys => LRel S xs ys
  | .ADTV c t xs, .ADTV c' t' ys => c = c' ∧ t = t' ∧ LRel S xs ys
  | .SetV t xs, .SetV t' ys => t = t' ∧ LRel S xs ys
  | .BagV t xs, .BagV t' ys => t = t' ∧ BagRel S xs ys
  | .MapV k t xs a, .MapV k' t' ys b => k = k' ∧ t = t' ∧ MapRel S xs ys ∧ S a b
  | .PropV e (.Env tys vs), .PropV e' (.Env tys' ws) => e = e' ∧ tys = tys' ∧ BindRel S vs ws
  | .ClosureV ps b env, .ClosureV ps' b' env' =>
      ∀ gd xs, Alike S (fun n => apply O P gd n (.ClosureV ps b env) xs)
        (fun n => apply O P gd n (.ClosureV ps' b' env') xs)
  | v, w => v = w ∧ scalarV v = true

/-- `S` is a bisimulation: every pair it relates is a step of `S`. -/
def IsBisim (O : Oracle) (P : Program) (S : Value → Value → Prop) : Prop :=
  ∀ v w, S v w → BStep O P S v w

/-- Applicative bisimilarity: related by some bisimulation. -/
def Bisim (O : Oracle) (P : Program) (v w : Value) : Prop :=
  ∃ S, IsBisim O P S ∧ S v w

variable {O : Oracle} {P : Program}

theorem lrel_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b) :
    ∀ {xs ys}, LRel S xs ys → LRel S' xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, lrel_mono h h2⟩

theorem bagRel_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b) :
    ∀ {xs ys}, BagRel S xs ys → BagRel S' xs ys
  | [], [], _ => trivial
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h0, h _ _ h1, bagRel_mono h h2⟩

theorem mapRel_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b) :
    ∀ {xs ys}, MapRel S xs ys → MapRel S' xs ys
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h _ _ h0, h _ _ h1, mapRel_mono h h2⟩

theorem bindRel_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b) :
    ∀ {xs ys}, BindRel S xs ys → BindRel S' xs ys
  | [], [], _ => trivial
  | .Binding _ _ :: _, .Binding _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h0, h _ _ h1, bindRel_mono h h2⟩

theorem alike_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b)
    {F G : Int → Result Value} (hA : Alike S F G) : Alike S' F G := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨fun n r e => ?_, fun m r' e => ?_, h3⟩
  · obtain ⟨m, r', e', hs⟩ := h1 n r e; exact ⟨m, r', e', h _ _ hs⟩
  · obtain ⟨n, r, e', hs⟩ := h2 m r' e; exact ⟨n, r, e', h _ _ hs⟩

/-- The step is monotone in the relation of the components. -/
theorem bstep_mono {S S' : Value → Value → Prop} (h : ∀ a b, S a b → S' a b) :
    ∀ {v w}, BStep O P S v w → BStep O P S' v w := by
  intro v w hs
  cases v <;> cases w <;> (try (cases ‹Env›)) <;> (try (cases ‹Env›)) <;>
    simp only [BStep] at hs ⊢ <;>
    first
    | exact hs
    | exact lrel_mono h hs
    | exact ⟨hs.1, hs.2.1, lrel_mono h hs.2.2⟩
    | exact ⟨hs.1, lrel_mono h hs.2⟩
    | exact ⟨hs.1, bagRel_mono h hs.2⟩
    | exact ⟨hs.1, hs.2.1, mapRel_mono h hs.2.2.1, h _ _ hs.2.2.2⟩
    | exact ⟨hs.1, hs.2.1, bindRel_mono h hs.2.2⟩
    | exact fun gd xs => alike_mono h (hs gd xs)

/-- Bisimilarity is a bisimulation. -/
theorem bisim_isBisim : IsBisim O P (Bisim O P) := by
  intro v w ⟨S, hS, h⟩
  exact bstep_mono (fun a b hab => ⟨S, hS, hab⟩) (hS v w h)

theorem bisim_step {v w : Value} (h : Bisim O P v w) : BStep O P (Bisim O P) v w :=
  bisim_isBisim v w h

theorem lrel_refl {S : Value → Value → Prop} (h : ∀ a, S a a) : ∀ xs, LRel S xs xs
  | [] => trivial
  | _ :: xs => ⟨h _, lrel_refl h xs⟩

theorem bagRel_refl {S : Value → Value → Prop} (h : ∀ a, S a a) : ∀ xs, BagRel S xs xs
  | [] => trivial
  | .BagEntry _ _ :: xs => ⟨rfl, h _, bagRel_refl h xs⟩

theorem mapRel_refl {S : Value → Value → Prop} (h : ∀ a, S a a) : ∀ xs, MapRel S xs xs
  | [] => trivial
  | .MapEntry _ _ :: xs => ⟨h _, h _, mapRel_refl h xs⟩

theorem bindRel_refl {S : Value → Value → Prop} (h : ∀ a, S a a) : ∀ xs, BindRel S xs xs
  | [] => trivial
  | .Binding _ _ :: xs => ⟨rfl, h _, bindRel_refl h xs⟩

theorem alike_refl (F : Int → Result Value) : Alike (· = ·) F F :=
  ⟨fun n r e => ⟨n, r, e, rfl⟩, fun m r e => ⟨m, r, e, rfl⟩, Iff.rfl⟩

/-- Equality is a bisimulation. -/
theorem eq_isBisim : IsBisim O P (· = ·) := by
  intro v w h
  subst h
  have hr : ∀ a : Value, a = a := fun _ => rfl
  cases v with
  | TupleV xs => exact lrel_refl hr xs
  | ADTV c t xs => exact ⟨rfl, rfl, lrel_refl hr xs⟩
  | SetV t xs => exact ⟨rfl, lrel_refl hr xs⟩
  | BagV t xs => exact ⟨rfl, bagRel_refl hr xs⟩
  | MapV k t xs a => exact ⟨rfl, rfl, mapRel_refl hr xs, rfl⟩
  | PropV e env => cases env with | Env tys vs => exact ⟨rfl, rfl, bindRel_refl hr vs⟩
  | ClosureV ps b env => exact fun _ _ => alike_refl _
  | _ => exact ⟨rfl, rfl⟩

theorem bisim_refl (v : Value) : Bisim O P v v := ⟨_, eq_isBisim, rfl⟩

theorem lrel_symm {S : Value → Value → Prop} : ∀ {xs ys}, LRel S xs ys → LRel (fun a b => S b a) ys xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, lrel_symm h2⟩

theorem bagRel_symm {S : Value → Value → Prop} :
    ∀ {xs ys}, BagRel S xs ys → BagRel (fun a b => S b a) ys xs
  | [], [], _ => trivial
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h0.symm, h1, bagRel_symm h2⟩

theorem mapRel_symm {S : Value → Value → Prop} :
    ∀ {xs ys}, MapRel S xs ys → MapRel (fun a b => S b a) ys xs
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h0, h1, mapRel_symm h2⟩

theorem bindRel_symm {S : Value → Value → Prop} :
    ∀ {xs ys}, BindRel S xs ys → BindRel (fun a b => S b a) ys xs
  | [], [], _ => trivial
  | .Binding _ _ :: _, .Binding _ _ :: _, ⟨h0, h1, h2⟩ => ⟨h0.symm, h1, bindRel_symm h2⟩

theorem alike_symm {S : Value → Value → Prop} {F G : Int → Result Value} (h : Alike S F G) :
    Alike (fun a b => S b a) G F :=
  ⟨fun m r' e => h.2.1 m r' e, fun n r e => h.1 n r e, h.2.2.symm⟩

/-- The converse of a bisimulation is one. -/
theorem isBisim_symm {S : Value → Value → Prop} (hS : IsBisim O P S) :
    IsBisim O P (fun a b => S b a) := by
  intro v w h
  have hs := hS w v h
  cases v <;> cases w <;> (try (cases ‹Env›)) <;> (try (cases ‹Env›)) <;>
    simp only [BStep] at hs ⊢
  all_goals first
    | exact lrel_symm hs
    | exact ⟨hs.1.symm, hs.2.1.symm, lrel_symm hs.2.2⟩
    | exact ⟨hs.1.symm, lrel_symm hs.2⟩
    | exact ⟨hs.1.symm, bagRel_symm hs.2⟩
    | exact ⟨hs.1.symm, hs.2.1.symm, mapRel_symm hs.2.2.1, hs.2.2.2⟩
    | exact ⟨hs.1.symm, hs.2.1.symm, bindRel_symm hs.2.2⟩
    | exact fun gd xs => alike_symm (hs gd xs)
    | exact ⟨hs.1.symm, hs.1 ▸ hs.2⟩
    | simp_all
    | (obtain ⟨h1, h2⟩ := hs; subst h1; exact ⟨rfl, h2⟩)
    | (obtain ⟨h1, h2⟩ := hs; simp_all; omega)

theorem bisim_symm {v w : Value} (h : Bisim O P v w) : Bisim O P w v := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨_, isBisim_symm hS, h⟩

/-- The composition of two relations. -/
def Comp (S T : Value → Value → Prop) (a c : Value) : Prop := ∃ b, S a b ∧ T b c

theorem lrel_comp {S T : Value → Value → Prop} :
    ∀ {xs ys zs}, LRel S xs ys → LRel T ys zs → LRel (Comp S T) xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨k1, k2⟩ => ⟨⟨_, h1, k1⟩, lrel_comp h2 k2⟩

theorem bagRel_comp {S T : Value → Value → Prop} :
    ∀ {xs ys zs}, BagRel S xs ys → BagRel T ys zs → BagRel (Comp S T) xs zs
  | [], [], [], _, _ => trivial
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, .BagEntry _ _ :: _, ⟨h0, h1, h2⟩, ⟨k0, k1, k2⟩ =>
    ⟨h0.trans k0, ⟨_, h1, k1⟩, bagRel_comp h2 k2⟩

theorem mapRel_comp {S T : Value → Value → Prop} :
    ∀ {xs ys zs}, MapRel S xs ys → MapRel T ys zs → MapRel (Comp S T) xs zs
  | [], [], [], _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h0, h1, h2⟩, ⟨k0, k1, k2⟩ =>
    ⟨⟨_, h0, k0⟩, ⟨_, h1, k1⟩, mapRel_comp h2 k2⟩

theorem bindRel_comp {S T : Value → Value → Prop} :
    ∀ {xs ys zs}, BindRel S xs ys → BindRel T ys zs → BindRel (Comp S T) xs zs
  | [], [], [], _, _ => trivial
  | .Binding _ _ :: _, .Binding _ _ :: _, .Binding _ _ :: _, ⟨h0, h1, h2⟩, ⟨k0, k1, k2⟩ =>
    ⟨h0.trans k0, ⟨_, h1, k1⟩, bindRel_comp h2 k2⟩

theorem alike_comp {S T : Value → Value → Prop} {F G K : Int → Result Value}
    (h : Alike S F G) (k : Alike T G K) : Alike (Comp S T) F K := by
  refine ⟨fun n r e => ?_, fun m r e => ?_, h.2.2.trans k.2.2⟩
  · obtain ⟨m, r', e', hs⟩ := h.1 n r e
    obtain ⟨m', r'', e'', ht⟩ := k.1 m r' e'
    exact ⟨m', r'', e'', _, hs, ht⟩
  · obtain ⟨n, r', e', ht⟩ := k.2.1 m r e
    obtain ⟨n', r'', e'', hs⟩ := h.2.1 n r' e'
    exact ⟨n', r'', e'', _, hs, ht⟩

theorem bstep_scalar {S : Value → Value → Prop} {v u : Value} (hv : scalarV v = true)
    (h : BStep O P S v u) : u = v := by
  cases v <;> cases u <;> simp_all [BStep, scalarV]

theorem bstep_of_scalar {S : Value → Value → Prop} {v : Value} (hv : scalarV v = true) :
    BStep O P S v v := by
  cases v <;> simp_all [BStep, scalarV]

/-- The composition of two bisimulations is one. -/
theorem isBisim_comp {S T : Value → Value → Prop} (hS : IsBisim O P S) (hT : IsBisim O P T) :
    IsBisim O P (Comp S T) := by
  intro v w ⟨u, hvu, huw⟩
  have h1 := hS v u hvu
  have h2 := hT u w huw
  by_cases hv : scalarV v = true
  · have e1 := bstep_scalar hv h1; subst e1
    have e2 := bstep_scalar hv h2; subst e2
    exact bstep_of_scalar hv
  cases v <;> simp [scalarV] at hv <;> cases u <;> (try (cases ‹Env›)) <;> (try (cases ‹Env›)) <;>
    simp [BStep, scalarV] at h1 <;>
    cases w <;> (try (cases ‹Env›)) <;> simp [BStep, scalarV] at h2 ⊢
  all_goals first
    | exact lrel_comp h1 h2
    | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, lrel_comp h1.2.2 h2.2.2⟩
    | exact ⟨h1.1.trans h2.1, lrel_comp h1.2 h2.2⟩
    | exact ⟨h1.1.trans h2.1, bagRel_comp h1.2 h2.2⟩
    | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, mapRel_comp h1.2.2.1 h2.2.2.1,
        _, h1.2.2.2, h2.2.2.2⟩
    | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, bindRel_comp h1.2.2 h2.2.2⟩
    | exact fun gd xs => alike_comp (h1 gd xs) (h2 gd xs)
    | exact ⟨fun xs => alike_comp (h1.1 xs) (h2.1 xs), fun xs => alike_comp (h1.2 xs) (h2.2 xs)⟩

theorem bisim_trans {u v w : Value} (h1 : Bisim O P u v) (h2 : Bisim O P v w) :
    Bisim O P u w := by
  obtain ⟨S, hS, h1⟩ := h1
  obtain ⟨T, hT, h2⟩ := h2
  exact ⟨_, isBisim_comp hS hT, _, h1, h2⟩

/-! ## Howe's closure

`HV` relates values built alike from `HV`-related parts (`HC`), then followed by a bisimilarity
step. Closures are built alike when they are the same lambda in environments related by `HV`. -/

mutual
/-- Howe's closure of bisimilarity on values. -/
inductive HV (O : Oracle) (P : Program) : Value → Value → Prop where
  | mk {v u w : Value} (hc : HC O P v u) (hb : Bisim O P u w) : HV O P v w

/-- Values built alike from `HV`-related parts. -/
inductive HC (O : Oracle) (P : Program) : Value → Value → Prop where
  | scalar {v : Value} (h : scalarV v = true) : HC O P v v
  | tuple {xs ys : List Value} (h : HL O P xs ys) : HC O P (.TupleV xs) (.TupleV ys)
  | adt {c : Id} {t : List Ty} {xs ys : List Value} (h : HL O P xs ys) :
      HC O P (.ADTV c t xs) (.ADTV c t ys)
  | set {t : Ty} {xs ys : List Value} (h : HL O P xs ys) : HC O P (.SetV t xs) (.SetV t ys)
  | bag {t : Ty} {xs ys : List BagEntry} (h : HB O P xs ys) : HC O P (.BagV t xs) (.BagV t ys)
  | map {k t : Ty} {xs ys : List MapEntry} {a b : Value} (h : HM O P xs ys) (hd : HV O P a b) :
      HC O P (.MapV k t xs a) (.MapV k t ys b)
  | prop {e : Expr} {tys : List TypeBinding} {vs ws : List Binding} (h : HE O P vs ws) :
      HC O P (.PropV e (.Env tys vs)) (.PropV e (.Env tys ws))
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs ws : List Binding}
      (h : HE O P vs ws) : HC O P (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys ws))

/-- `HV` position by position. -/
inductive HL (O : Oracle) (P : Program) : List Value → List Value → Prop where
  | nil : HL O P [] []
  | cons {a b : Value} {as bs : List Value} (h : HV O P a b) (t : HL O P as bs) :
      HL O P (a :: as) (b :: bs)

/-- `HV` on the entries of bags, with the same multiplicities. -/
inductive HB (O : Oracle) (P : Program) : List BagEntry → List BagEntry → Prop where
  | nil : HB O P [] []
  | cons {a b : Value} {k : Int} {as bs : List BagEntry} (h : HV O P a b) (t : HB O P as bs) :
      HB O P (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- `HV` on the keys and values of maps. -/
inductive HM (O : Oracle) (P : Program) : List MapEntry → List MapEntry → Prop where
  | nil : HM O P [] []
  | cons {a b c d : Value} {as bs : List MapEntry} (h : HV O P a b) (hv : HV O P c d)
      (t : HM O P as bs) : HM O P (.MapEntry a c :: as) (.MapEntry b d :: bs)

/-- `HV` on bindings, with the same names. -/
inductive HE (O : Oracle) (P : Program) : List Binding → List Binding → Prop where
  | nil : HE O P [] []
  | cons {x : Id} {a b : Value} {as bs : List Binding} (h : HV O P a b) (t : HE O P as bs) :
      HE O P (.Binding x a :: as) (.Binding x b :: bs)
end

/-- A bisimilarity step after `HV` stays in `HV`. -/
theorem hv_bisim {u v w : Value} (h : HV O P u v) (hb : Bisim O P v w) : HV O P u w := by
  cases h with | mk hc hb' => exact .mk hc (bisim_trans hb' hb)

mutual
theorem hc_refl : ∀ v : Value, HC O P v v
  | .IntV _ => .scalar rfl
  | .BoolV _ => .scalar rfl
  | .UnitV => .scalar rfl
  | .CharV _ => .scalar rfl
  | .RealV _ _ => .scalar rfl
  | .StringV _ => .scalar rfl
  | .BVV _ _ _ => .scalar rfl
  | .FPV _ _ _ => .scalar rfl
  | .RoundingModeV _ => .scalar rfl
  | .TupleV xs => .tuple (hl_refl xs)
  | .ClosureV _ _ (.Env _ vs) => .clo (he_refl vs)
  | .SetV _ xs => .set (hl_refl xs)
  | .BagV _ xs => .bag (hb_refl xs)
  | .MapV _ _ xs a => .map (hm_refl xs) (hv_refl a)
  | .ADTV _ _ xs => .adt (hl_refl xs)
  | .PropV _ (.Env _ vs) => .prop (he_refl vs)

theorem hv_refl : ∀ v : Value, HV O P v v
  | v => .mk (hc_refl v) (bisim_refl v)

theorem hl_refl : ∀ xs : List Value, HL O P xs xs
  | [] => .nil
  | x :: xs => .cons (hv_refl x) (hl_refl xs)

theorem hb_refl : ∀ xs : List BagEntry, HB O P xs xs
  | [] => .nil
  | .BagEntry x _ :: xs => .cons (hv_refl x) (hb_refl xs)

theorem hm_refl : ∀ xs : List MapEntry, HM O P xs xs
  | [] => .nil
  | .MapEntry a b :: xs => .cons (hv_refl a) (hv_refl b) (hm_refl xs)

theorem he_refl : ∀ xs : List Binding, HE O P xs xs
  | [] => .nil
  | .Binding _ a :: xs => .cons (hv_refl a) (he_refl xs)
end

/-- Bisimilar values are related by Howe's closure. -/
theorem hv_of_bisim {v w : Value} (h : Bisim O P v w) : HV O P v w := .mk (hc_refl v) h

end Inox.Joined
