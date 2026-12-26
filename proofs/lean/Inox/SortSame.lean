/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnInsts
public import Inox.FnSortsArg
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
# Sameness of the values of datatypes that hold functions of types with refinements

A field of a datatype may hold functions whose parameters and results are refined, as in
`Box(f: {x : Int | 0 < x} => {y : Int | 0 < y})`. Such functions may not be of the type without the refinements, as they
may not terminate where these don't hold, but their values are of the types without the refinements at arguments of
these. This is enough (`FnOk`) for them to be the same exactly where their encodings are, with the same answers.

`SameFld` are the types of fields for which this holds, with refinements anywhere, and `insts_same` gives it for the
values of the datatypes with fields of these types.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-! ## Sameness of values -/

/-- At the depth `d`, the values `a` and `b` of the input are the same exactly where their encodings `a'` and `b'` are
with the answers `qa`, and with these answers where they are with those of the oracle. -/
def SameBoth (O : Oracle) (Ps P : Program) (qa : Question → Bool) (d : Int) (a a' b b' : Value) : Prop :=
  same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b' ∧
    same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a b

/-- `SameBoth` for the values of the type `t` below the size `n`, whatever the values of the variables, which `t` may
mention in refinements. -/
def SameIn (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ vars vars' a a' b b', sizeOf a < n → sizeOf b < n →
    Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] vars) a t = true → O.has_type Ps (.Env [] vars') b t = true →
    SameBoth O Ps P qa d a a' b b'

theorem SameIn.nonpos {d : Int} (hd : ¬ 0 < d) (t : Ty) (k : Kind) (n : Nat) :
    SameIn O Ps P N R E T0 S d t k n := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
  unfold SameBoth
  simp only [same_upto_nonpos (show d ≤ 0 by omega), and_self]

/-- What holds of the values below each size holds of all. -/
theorem SameIn.all {t : Ty} {k : Kind} (h : ∀ d n, SameIn O Ps P N R E T0 S d t k n) :
    SameTy O Ps P N R E T0 S t k ∧ SameAns O Ps P N R E T0 S t k :=
  ⟨fun a a' b b' ha hb ta tb qa hqa d =>
      (h d (sizeOf a + sizeOf b + 1) qa hqa [] [] a a' b b' (by omega) (by omega) ha hb ta tb).1,
    fun d a a' b b' ha hb ta tb qa hqa =>
      (h d (sizeOf a + sizeOf b + 1) qa hqa [] [] a a' b b' (by omega) (by omega) ha hb ta tb).2⟩

/-- Values of a type without refinements. -/
theorem sameIn_erased (hO : O.Sound) (hT : O.Answered) {t : Ty} {k : Kind} (he : erase t = t)
    (h : SameTy O Ps P N R E T0 S t k ∧ SameAns O Ps P N R E T0 S t k) (d : Int) (n : Nat) :
    SameIn O Ps P N R E T0 S d t k n := fun qa hqa vars vars' a a' b b' _ _ ha hb ta tb => by
  rw [has_type_vars hO hT he Ps _ []] at ta tb
  exact ⟨h.1 _ _ _ _ ha hb ta tb qa hqa d, h.2 d _ _ _ _ ha hb ta tb qa hqa⟩

/-- Values of the kinds without functions. -/
theorem sameIn_fo (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hel : ElemsSame O Ps S R E)
    {A : Id → Bool} (hA : S.fo A) {k : Kind} (hk : FK S A k) (d : Int) (t : Ty) (n : Nat) :
    SameIn O Ps P N R E T0 S d t k n := by
  by_cases hd : 0 < d
  swap
  · exact .nonpos hd _ _ _
  intro qa hqa _ _ a a' b b' _ _ ha hb _ _
  have key := fun qa => fo_same_size (P := P) (N := N) (T0 := T0) (qa := qa) hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS
    hB.pctorS hA (hel qa) (sizeOf a + sizeOf b + 1) hk (a := a) (b := b) (by omega) (by omega) ⟨_, ha⟩ ⟨_, hb⟩ d hd
  exact ⟨fo_sameUp hB hA hk ha hb qa hqa d, (key qa).trans (key _).symm⟩

/-! ## Functions -/

/-- What the sameness of functions needs of the types without refinements of their parameters and of their values. -/
structure FnSame (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ts : List Ty) (u : Ty) (ks : List Kind) (k : Kind) :
    Prop where
  args : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)
  det : TypeDet O Ps (.TupleType ts)
  same : SameTy O Ps P N R E T0 S u k
  ans : SameAns O Ps P N R E T0 S u k
  total : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions

theorem fnOk_fn (hO : O.Sound) (hT : O.Answered) {ts : List Ty} {u : Ty} {vars : List Binding} {f : Value}
    (hdet : TypeDet O Ps (.TupleType (erase_all ts)))
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) (ha : S.asms = false ∨ erase_all ts = ts)
    (h : O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true) : FnOk O Ps S (erase_all ts) (erase u) f := by
  rcases ha with ha | ha
  · obtain ⟨h1, h2, -⟩ := fn_parts hO hT h
    exact ⟨h1, fht_erased hO hT hdet h2, .inl ha⟩
  · have h := typed_erase_result hO hT ha h
    rw [has_type_vars hO hT (by simp only [erase, ha, erase_erase]) Ps _ []] at h
    rw [ha]
    exact fnOk_of_typed hO hT hA h

theorem fnOk_pi (hO : O.Sound) (hT : O.Answered) {ps : List Param} {u : Ty} {vars : List Binding} {f : Value}
    (hdet : TypeDet O Ps (.TupleType (erase_params ps)))
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (ha : S.asms = false ∨ erase_params ps = param_types ps)
    (h : O.has_type Ps (.Env [] vars) f (.PiType ps u) = true) : FnOk O Ps S (erase_params ps) (erase u) f := by
  rcases ha with ha | ha
  · obtain ⟨h1, h2, -⟩ := FnTyping.pi_parts hO hT h
    exact ⟨h1, pht_erased hO hT hdet h2, .inl ha⟩
  · exact fnOk_of_typed hO hT hA (pi_typed_erase hO hT ha hdet h)

/-! ## The types of fields -/

/-- The type `t` of a field and the kind `k` of its values: one of `B` without refinements, one of values without
functions, one of functions whose type without refinements is of `B`, where bodies have no assumptions or the
parameters have no refinements, a sort of `D`, or a refined type, tuple, set or map of these. -/
inductive SameFld (S : Sig) (A : Id → Bool) (B : Ty → Kind → Prop) (D : Id → List Ty → Kind → Prop) :
    Ty → Kind → Prop where
  | base {t : Ty} {k : Kind} (h : B t k) (he : erase t = t) : SameFld S A B D t k
  | fo {t : Ty} {k : Kind} (h : FK S A k) : SameFld S A B D t k
  | refine {x : Id} {t : Ty} {p : Expr} {k : Kind} (h : SameFld S A B D t k) :
      SameFld S A B D (.RefinementType x t p) k
  | fn {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
      (h : B (.FunctionType (erase_all ts) (erase u)) (.fn ks k)) (ha : S.asms = false ∨ erase_all ts = ts) :
      SameFld S A B D (.FunctionType ts u) (.fn ks k)
  | pi {ps : List Param} {u : Ty} {ks : List Kind} {k : Kind}
      (h : B (.FunctionType (erase_params ps) (erase u)) (.fn ks k))
      (ha : S.asms = false ∨ erase_params ps = param_types ps) : SameFld S A B D (.PiType ps u) (.fn ks k)
  | sort {s : Id} {args : List Ty} {k : Kind} (h : D s args k) : SameFld S A B D (.ADTType s args) k
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : SameFld S A B D t k)
      (hr : SameFld S A B D (.TupleType ts) (.tuple ks)) : SameFld S A B D (.TupleType (t :: ts)) (.tuple (k :: ks))
  | sigmaNil {u : Ty} {k : Kind} (h : SameFld S A B D u k) : SameFld S A B D (.SigmaType [] u) (.tuple [k])
  | sigmaCons {x : Id} {t u : Ty} {ps : List Param} {k : Kind} {ks : List Kind} (h : SameFld S A B D t k)
      (hr : SameFld S A B D (.SigmaType ps u) (.tuple ks)) :
      SameFld S A B D (.SigmaType (.Param x t :: ps) u) (.tuple (k :: ks))
  | set {t : Ty} {k : Kind} (h : SameFld S A B D t k) : SameFld S A B D (.SetType t) (.set k)
  | map {t u : Ty} {kk kv : Kind} (h : SameFld S A B D t kk) (h' : SameFld S A B D u kv) :
      SameFld S A B D (.MapType t u) (.map kk kv)

theorem SameFld.mono {A : Id → Bool} {B B' : Ty → Kind → Prop} {D D' : Id → List Ty → Kind → Prop}
    (hB : ∀ t k, B t k → erase t = t → B' t k) (hD : ∀ s args k, D s args k → D' s args k) {t : Ty} {k : Kind}
    (h : SameFld S A B D t k) : SameFld S A B' D' t k := by
  induction h with
  | base h he => exact .base (hB _ _ h he) he
  | fo h => exact .fo h
  | refine _ ih => exact .refine ih
  | fn h ha => exact .fn (hB _ _ h (by simp only [erase, erase_all_erase_all, erase_erase])) ha
  | pi h ha => exact .pi (hB _ _ h (by simp only [erase, erase_all_erase_params, erase_erase])) ha
  | sort h => exact .sort (hD _ _ _ h)
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | sigmaNil _ ih => exact .sigmaNil ih
  | sigmaCons _ _ ih ihr => exact .sigmaCons ih ihr
  | set _ ih => exact .set ih
  | map _ _ ih ih' => exact .map ih ih'

/-- `SameBoth` for tuples. -/
theorem sameAt_cons {qa : Question → Bool} {d : Int} (hd : 0 < d) {v v' w w' : Value} {vs vs' ws ws' : List Value}
    (h : SameBoth O Ps P qa d v v' w w') (hr : SameBoth O Ps P qa d (.TupleV vs) (.TupleV vs') (.TupleV ws) (.TupleV ws')) :
    SameBoth O Ps P qa d (.TupleV (v :: vs)) (.TupleV (v' :: vs')) (.TupleV (w :: ws)) (.TupleV (w' :: ws')) := by
  unfold SameBoth at *
  simp only [same_upto_tuple hd, all_same_upto_with] at *
  rw [h.1, h.2, hr.1, hr.2, ← h.1, ← hr.1]
  exact ⟨rfl, rfl⟩

theorem sameAt_nil {qa : Question → Bool} {d : Int} (hd : 0 < d) :
    SameBoth O Ps P qa d (.TupleV []) (.TupleV []) (.TupleV []) (.TupleV []) := by
  unfold SameBoth
  simp only [same_upto_tuple hd, all_same_upto_with, and_self]

/-- Elements that relate, each paired with itself. -/
theorem each_self {α : Type} {r : α → α → Prop} : ∀ {xs xs' : List α}, Each r xs xs' →
    Each (fun x y => x = y ∧ ∃ z, r x z) xs xs
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons ⟨rfl, _, h⟩ (each_self hr)

theorem entries_self {r r' : Value → Value → Prop} {xs xs' : List MapEntry} (h : Each (EntryRel r r') xs xs') :
    Each (EntryRel (fun x y => x = y ∧ ∃ z, r x z) fun x y => x = y ∧ ∃ z, r' x z) xs xs := by
  induction h with
  | nil => exact .nil
  | @cons x x' _ _ h _ ih =>
    cases x with
    | MapEntry k w =>
    cases x' with
    | MapEntry k' w' => exact .cons ⟨⟨rfl, _, h.1⟩, rfl, _, h.2⟩ ih

/-- `SameIn` for sets. -/
theorem set_sameIn (hO : O.Sound) (hT : O.Answered) {t : Ty} {k : Kind} {d : Int} (hd : 0 < d) {n : Nat}
    (h : SameIn O Ps P N R E T0 S d t k n) : SameIn O Ps P N R E T0 S d (.SetType t) (.set k) n := by
  intro qa hqa vars vars' a a' b b' hs hs' ha hb ta tb
  obtain ⟨t1, t1', xs, xs', rfl, rfl, hx, -⟩ := rel_set_inv ha
  obtain ⟨u1, u1', ys, ys', rfl, rfl, hy, -⟩ := rel_set_inv hb
  obtain ⟨_, _, e, -, hx1, -⟩ := (set_typed_iff hO hT).1 ta
  cases e
  obtain ⟨_, _, e, -, hy1, -⟩ := (set_typed_iff hO hT).1 tb
  cases e
  have sx : ∀ x ∈ xs, sizeOf x < n := fun x hm => by have := set_size t1 hm; omega
  have sy : ∀ y ∈ ys, sizeOf y < n := fun y hm => by have := set_size u1 hm; omega
  unfold SameBoth
  simp only [same_upto_set hd]
  constructor
  · rw [subset_transport hx hy fun x x' y y' mx my r1 r2 =>
        (h qa hqa _ _ x x' y y' (sx x mx) (sy y my) r1 r2 (hx1 x mx) (hy1 y my)).1,
      subset_transport hy hx fun y y' x x' my mx r1 r2 =>
        (h qa hqa _ _ y y' x x' (sy y my) (sx x mx) r1 r2 (hy1 y my) (hx1 x mx)).1]
  · rw [subset_transport (each_self hx) (each_self hy) fun x x' y y' mx my r1 r2 => by
        obtain ⟨rfl, _, r1⟩ := r1
        obtain ⟨rfl, _, r2⟩ := r2
        exact (h qa hqa _ _ _ _ _ _ (sx _ mx) (sy _ my) r1 r2 (hx1 _ mx) (hy1 _ my)).2,
      subset_transport (each_self hy) (each_self hx) fun y y' x x' my mx r1 r2 => by
        obtain ⟨rfl, _, r1⟩ := r1
        obtain ⟨rfl, _, r2⟩ := r2
        exact (h qa hqa _ _ _ _ _ _ (sy _ my) (sx _ mx) r1 r2 (hy1 _ my) (hx1 _ mx)).2]

/-- `SameIn` for maps. -/
theorem map_sameIn (hB : EqBase O Ps P N R E T0 S eq b1 b2) (hO : O.Sound) (hT : O.Answered) {t u : Ty} {kk kv : Kind} {d : Int} (hd : 0 < d) {n : Nat}
    (h : SameIn O Ps P N R E T0 S d t kk n) (h' : SameIn O Ps P N R E T0 S d u kv n) :
    SameIn O Ps P N R E T0 S d (.MapType t u) (.map kk kv) n := by
  intro qa hqa vars vars' a a' b b' hs hs' ha hb ta tb
  obtain ⟨t1, t1', t2, t2', xs, xs', d0, d0', rfl, rfl, hx, hd0, ht1, -⟩ := rel_map_inv ha
  obtain ⟨u1, u1', u2, u2', ys, ys', e0, e0', rfl, rfl, hy, he0, -, -⟩ := rel_map_inv hb
  obtain ⟨_, _, _, _, e, -, -, td, hx1, -⟩ := (map_typed_iff hO hT).1 ta
  cases e
  obtain ⟨_, _, _, _, e, -, -, te, hy1, -⟩ := (map_typed_iff hO hT).1 tb
  cases e
  let Kp : Value → Prop := fun x => sizeOf x < n ∧ ∃ vs, O.has_type Ps (.Env [] vs) x t = true
  let Vp : Value → Prop := fun x => sizeOf x < n ∧ ∃ vs, O.has_type Ps (.Env [] vs) x u = true
  have ex : EntriesOf Kp Vp xs := fun k w hm => by
    have := map_size (d := d0) t1 t2 hm
    exact ⟨⟨by omega, _, (hx1 k w hm).1⟩, by omega, _, (hx1 k w hm).2⟩
  have ey : EntriesOf Kp Vp ys := fun k w hm => by
    have := map_size (d := e0) u1 u2 hm
    exact ⟨⟨by omega, _, (hy1 k w hm).1⟩, by omega, _, (hy1 k w hm).2⟩
  have kd : Vp d0 := ⟨by have := default_size d0 xs t1 t2; omega, _, td⟩
  have ke : Vp e0 := ⟨by have := default_size e0 ys u1 u2; omega, _, te⟩
  have hK := fun a a' b b' (h1 : Kp a) (h2 : Kp b) r1 r2 =>
    let ⟨_, t1⟩ := h1.2
    let ⟨_, t2⟩ := h2.2
    h qa hqa _ _ a a' b b' h1.1 h2.1 r1 r2 t1 t2
  have hW := fun a a' b b' (h1 : Vp a) (h2 : Vp b) r1 r2 =>
    let ⟨_, t1⟩ := h1.2
    let ⟨_, t2⟩ := h2.2
    h' qa hqa _ _ a a' b b' h1.1 h2.1 r1 r2 t1 t2
  unfold SameBoth
  simp only [same_upto_map hd]
  constructor
  · have hK := fun a a' b b' h1 h2 r1 r2 => (hK a a' b b' h1 h2 r1 r2).1
    have hW := fun a a' b b' h1 h2 r1 r2 => (hW a a' b b' h1 h2 r1 r2).1
    rw [rel_covers hB ht1 hx hy, hW _ _ _ _ kd ke hd0 he0,
      entries_transport hK hW ke he0 hy ey .nil (fun _ _ h => by cases h) hx ex,
      entries_transport hK hW kd hd0 hx ex .nil (fun _ _ h => by cases h) hy ey]
  · have hK : ∀ a a' b b', Kp a → Kp b → (a = a' ∧ ∃ z, Rel O P N R E T0 S kk a z) →
        (b = b' ∧ ∃ z, Rel O P N R E T0 S kk b z) →
          same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a' b' := by
      rintro a _ b _ h1 h2 ⟨rfl, _, r1⟩ ⟨rfl, _, r2⟩
      exact (hK _ _ _ _ h1 h2 r1 r2).2
    have hW : ∀ a a' b b', Vp a → Vp b → (a = a' ∧ ∃ z, Rel O P N R E T0 S kv a z) →
        (b = b' ∧ ∃ z, Rel O P N R E T0 S kv b z) →
          same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a' b' := by
      rintro a _ b _ h1 h2 ⟨rfl, _, r1⟩ ⟨rfl, _, r2⟩
      exact (hW _ _ _ _ h1 h2 r1 r2).2
    rw [hW _ _ _ _ kd ke ⟨rfl, _, hd0⟩ ⟨rfl, _, he0⟩,
      entries_transport hK hW ke ⟨rfl, _, he0⟩ (entries_self hy) ey .nil (fun _ _ h => by cases h) (entries_self hx) ex,
      entries_transport hK hW kd ⟨rfl, _, hd0⟩ (entries_self hx) ex .nil (fun _ _ h => by cases h) (entries_self hy) ey]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hel : ElemsSame O Ps S R E) {A : Id → Bool} (hfo : S.fo A) {B : Ty → Kind → Prop}
  (hb : ∀ t k, B t k → erase t = t → SameTy O Ps P N R E T0 S t k ∧ SameAns O Ps P N R E T0 S t k)
  (hfn : ∀ ts u ks k, B (.FunctionType ts u) (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
    FnSame O Ps P N R E T0 S ts u ks k) {D : Id → List Ty → Kind → Prop}
include hB hR hSo hF htot hFt hel hfo hb hfn

/-- The values of the types of `SameFld` below a size, where this holds of those of the sorts of `D`. -/
theorem SameFld.sameIn {d : Int} {n : Nat}
    (hD : ∀ s args k, D s args k → SameIn O Ps P N R E T0 S d (.ADTType s args) k n) {t : Ty} {k : Kind}
    (h : SameFld S A B D t k) : SameIn O Ps P N R E T0 S d t k n := by
  have hO := hB.sound
  have hT := hB.typing
  by_cases hd : 0 < d
  swap
  · exact .nonpos hd _ _ _
  -- functions that have values of the types without refinements at arguments of these
  have fns : ∀ {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}, erase_all ts = ts →
      FnSame O Ps P N R E T0 S ts u ks k → ∀ {qa}, O.ConsistentC qa → ∀ {g g' h h' : Value},
      Rel O P N R E T0 S (.fn ks k) g g' → Rel O P N R E T0 S (.fn ks k) h h' → FnOk O Ps S ts u g →
      FnOk O Ps S ts u h → SameBoth O Ps P qa d g g' h h' := fun hets hf _ hqa _ _ _ _ hg hh okg okh =>
    ⟨fn_sameUpAt hB hSo hF htot hR hFt hf.total hets hf.args hd (hf.same.at (d - 1)) hg hh okg okh _ hqa,
      fn_sameAnsOk hB hSo hF htot hR (eqs_of_notBoth hf.total) hFt hets hf.args hf.det hd (hf.ans (d - 1)) hg hh okg okh
        hqa⟩
  induction h with
  | base h he => exact sameIn_erased hO hT he (hb _ _ h he) d n
  | fo h => exact sameIn_fo hB.toBaseCore hel hfo h d _ n
  | refine _ ih =>
    exact fun qa hqa _ _ _ _ _ _ hs hs' ha hb ta tb => ih qa hqa _ _ _ _ _ _ hs hs' ha hb
      ((refine_iff hO hT _ _ _ _ _ _ _).1 ta).1 ((refine_iff hO hT _ _ _ _ _ _ _).1 tb).1
  | fn h ha =>
    have hf := hfn _ _ _ _ h (by simp only [erase, erase_all_erase_all, erase_erase])
    exact fun qa hqa _ _ _ _ _ _ _ _ hg hh tg th => fns (erase_all_erase_all _) hf hqa hg hh
      (fnOk_fn hO hT hf.det hf.total ha tg) (fnOk_fn hO hT hf.det hf.total ha th)
  | pi h ha =>
    have hf := hfn _ _ _ _ h (by simp only [erase, erase_all_erase_params, erase_erase])
    exact fun qa hqa _ _ _ _ _ _ _ _ hg hh tg th => fns (erase_all_erase_params _) hf hqa hg hh
      (fnOk_pi hO hT hf.det hf.total ha tg) (fnOk_pi hO hT hf.det hf.total ha th)
  | sort h => exact hD _ _ _ h
  | tupleCons _ _ ih ihr =>
    intro qa hqa _ _ a a' b b' hs hs' ha hb ta tb
    cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 ta
    cases e
    obtain ⟨_, _, e, u1, u2⟩ := (tuple_cons_iff hO hT).1 tb
    cases e
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs hs'
    exact sameAt_cons hd (ih qa hqa _ _ _ _ _ _ (by omega) (by omega) a1 c1 t1 u1)
      (ihr qa hqa _ _ _ _ _ _ (by simp only [Value.TupleV.sizeOf_spec]; omega)
        (by simp only [Value.TupleV.sizeOf_spec]; omega) a2 c2 t2 u2)
  | sigmaNil _ ih =>
    intro qa hqa _ _ a a' b b' hs hs' ha hb ta tb
    obtain ⟨_, rfl, t1⟩ := (sigma_nil_typed_iff hO hT).1 ta
    obtain ⟨_, rfl, u1⟩ := (sigma_nil_typed_iff hO hT).1 tb
    cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    cases a2
    cases c2
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs hs'
    exact sameAt_cons hd (ih qa hqa _ _ _ _ _ _ (by omega) (by omega) a1 c1 t1 u1) (sameAt_nil hd)
  | sigmaCons _ _ ih ihr =>
    intro qa hqa _ _ a a' b b' hs hs' ha hb ta tb
    obtain ⟨_, _, rfl, t1, t2⟩ := (sigma_cons_typed_iff hO hT).1 ta
    obtain ⟨_, _, rfl, u1, u2⟩ := (sigma_cons_typed_iff hO hT).1 tb
    cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs hs'
    exact sameAt_cons hd (ih qa hqa _ _ _ _ _ _ (by omega) (by omega) a1 c1 t1 u1)
      (ihr qa hqa _ _ _ _ _ _ (by simp only [Value.TupleV.sizeOf_spec]; omega)
        (by simp only [Value.TupleV.sizeOf_spec]; omega) a2 c2 t2 u2)
  | set _ ih => exact set_sameIn hO hT hd ih
  | map _ _ ih ih' => exact map_sameIn hB.toBaseCore.eqs hO hT hd ih ih'

omit hB hR hSo hF htot hFt hel hfo hb hfn in
/-- The fields of a constructor. -/
theorem fields_sameIn (hO : O.Sound) (hT : O.Answered) {d : Int} (hd : 0 < d) {n : Nat} {tps : List Id}
    {args args' : List Ty} {ps ps' : List Param} {ks : List Kind}
    (h : FieldsRel (FieldOf Ps P (fun G _ k => SameIn O Ps P N R E T0 S d G k n) tps args args') ps ps' ks)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∀ {vs vs' ws ws' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') → (∀ v ∈ vs, sizeOf v < n) → (∀ v ∈ ws, sizeOf v < n) →
      ∀ vars vars', O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars') ws ps = true →
      SameBoth O Ps P qa d (.TupleV vs) (.TupleV vs') (.TupleV ws) (.TupleV ws') := by
  induction h with
  | nil => intro _ _ _ _ h1 h2 _ _ _ _ _ _; cases h1; cases h2; exact sameAt_nil hd
  | cons h _ ih =>
    intro _ _ _ _ h1 h2 hs hs' vars vars' hv hw
    obtain ⟨G, G', s1, -, -, -, h⟩ := h
    cases h1 with
    | tupleCons r1 r2 =>
    cases h2 with
    | tupleCons r3 r4 =>
    obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, u1, u2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hw
    cases q
    rw [s1.typed hT] at t1 u1
    exact sameAt_cons hd (h qa hqa _ _ _ _ _ _ (hs _ List.mem_cons_self) (hs' _ List.mem_cons_self) r1 r3 t1 u1)
      (ih r2 r4 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) (fun v hv => hs' v (List.mem_cons_of_mem _ hv)) _ _ t2 u2)

omit hB hR hSo hF htot hFt hel hfo hb hfn in
/-- The constructors of a sort without an equality have none. -/
theorem PlainSort.noEq {Q : Program} {s c : Id} {tps : List Id} {I : Option Id} {ps : List Param}
    (h : PlainSort Q s tps I) (hc : CtorDef Q c s ps) : sort_equality Q c = none := by
  cases Q
  obtain ⟨s3, h⟩ := h
  obtain ⟨c1, hc⟩ := hc
  simp [sort_equality, hc, h]

omit hB hR hSo hF htot hFt hel hfo hb hfn in
/-- The values of a sort below a size, where this holds of those of its fields below a smaller one. -/
theorem fnInst_sameIn (hO : O.Sound) (hT : O.Answered) {d : Int} {n : Nat} {s : Id} {args args' : List Ty} {k : Kind}
    {tps : List Id} (h : FnInst Ps P N S (fun G _ k => SameIn O Ps P N R E T0 S d G k n) s args args' k tps) :
    SameIn O Ps P N R E T0 S d (.ADTType s args) k (n + 1) := by
  by_cases hd : 0 < d
  swap
  · exact .nonpos hd _ _ _
  intro qa hqa _ _ a a' b b' hs hs' ha hb ta tb
  obtain ⟨c, ps, vs, rfl, hc, hv, -⟩ := (adt_typed_iff hO hT h.sortS.def).1 ta
  obtain ⟨c2, ps2, ws, rfl, hc2, hw, -⟩ := (adt_typed_iff hO hT h.sortS.def).1 tb
  obtain ⟨ps', ks, hc', hk, hF⟩ := h.ctorS c ps hc
  obtain ⟨ps2', ks2, -, hk2, -⟩ := h.ctorS c2 ps2 hc2
  obtain ⟨tys', vs', rfl, r1⟩ := rel_ctor_inv hk ha
  obtain ⟨us', ws', rfl, r2⟩ := rel_ctor_inv hk2 hb
  have e1 := h.sortS.noEq hc
  have e2 := h.sortP.noEq hc'
  unfold SameBoth
  simp only [same_upto_adt hd e1, same_upto_adt hd e2]
  by_cases hcc : c = c2
  swap
  · simp [hcc]
  subst hcc
  obtain rfl := hc.eq hc2
  have r2 := rel_ctor_fields hk hb
  have := fields_sameIn hO hT hd hF hqa r1 r2 (fields_size fun m e => by cases e; exact hs)
    (fields_size fun m e => by cases e; exact hs') _ _ hv hw
  unfold SameBoth at this
  simp only [same_upto_tuple hd] at this
  rw [this.2, this.1]
  exact ⟨rfl, rfl⟩

/-- **The values of the datatypes of `D` are the same where their encodings are**, with the same answers, where the types
of their fields are of `SameFld`, with the datatypes of `D` and those of `K`, for which this is known. -/
theorem insts_same {K : Id → List Ty → Kind → Prop}
    (hK : ∀ s args k, K s args k → ∀ d n, SameIn O Ps P N R E T0 S d (.ADTType s args) k n)
    (hD : ∀ s args k, D s args k → ∃ args' tps,
      FnInst Ps P N S (fun G _ k => SameFld S A B (fun s args k => K s args k ∨ D s args k) G k) s args args' k tps)
    {s : Id} {args : List Ty} {k : Kind} (h : D s args k) (d : Int) (n : Nat) :
    SameIn O Ps P N R E T0 S d (.ADTType s args) k n := by
  induction n generalizing s args k with
  | zero => exact fun _ _ _ _ _ _ _ _ h _ => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨args', tps, hI⟩ := hD _ _ _ h
    exact fnInst_sameIn hB.sound hB.typing (hI.mono fun h =>
      h.sameIn hB hR hSo hF htot hFt hel hfo hb hfn fun _ _ _ h => h.elim (hK _ _ _ · d n) ih)

end

end Inox.Encoded
