/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LeafTcv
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
# Type-checked closures take the same values to the same values

Two values are the same (`S n` for every `n`) when nothing that Inox evaluates tells them apart:
closures when they have the same values on all the arguments of their types, the other values part
by part. A type-checked closure may take closures as arguments, apply them, keep them in values and
pass them on, so that its results at arguments that are the same are the same isn't clear from its
code. The proof takes "the same" as the leaf relation of the typed relation (`sameLeaf`): evaluation
then keeps the relation (`tr_congr_leaf`), as closures that are the same give related results
(`sameLeaf_ok`), and values related both ways are the same (`same_of_trq`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- `S n` says that values are the same as far as `n` nested applications tell: what the proofs
need of `same-upto` of `semantics.md`, with the answers of `O` to the questions. -/
structure SameUpto (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) : Prop where
  zero : ∀ {n a b}, n ≤ 0 → S n a b
  clo : ∀ {n ps b e g}, 0 < n → (S n (.ClosureV ps b e) g ↔ (∃ ps' b' e', g = .ClosureV ps' b' e') ∧
    ∀ vs, O.have_types P (.Env [] []) vs
        (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
      (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧
        S (n - 1) x y)
  tuple : ∀ {n xs ys}, 0 < n → (S n (.TupleV xs) (.TupleV ys) ↔ List.Forall₂ (S n) xs ys)
  adt : ∀ {n s tps c t xs d t' ys Fs}, 0 < n → sortEq (pSs P) s = false →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    (S n (.ADTV c t xs) (.ADTV d t' ys) ↔ c = d ∧ List.Forall₂ (S n) xs ys)
  fo : ∀ {n T a b}, 0 < n → FoTy P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (S n a b ↔ canonD a = canonD b)
  map : ∀ {n K k t xs d k' t' ys e}, 0 < n → FoTy P K →
    (∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    (S n (.MapV k t xs d) (.MapV k' t' ys e) ↔ S n d e ∧
      (∀ x ∈ xs, S n (lookupK (eqKey (entryKey x)) xs d) (lookupK (eqKey (entryKey x)) ys e)) ∧
      ∀ y ∈ ys, S n (lookupK (eqKey (entryKey y)) ys e) (lookupK (eqKey (entryKey y)) xs d))

/-- More fuel keeps the values of applications. -/
def ApplyMono (O : Oracle) (P : Program) : Prop :=
  ∀ n m, n ≤ m → ∀ f vs x, apply O P true n f vs = .Ok x → apply O P true m f vs = .Ok x

theorem ApplyMono.unique {O : Oracle} {P : Program} (h : ApplyMono O P) {n m : Int} {f : Value}
    {vs : List Value} {x y : Value} (hx : apply O P true n f vs = .Ok x)
    (hy : apply O P true m f vs = .Ok y) : x = y := by
  have h1 := h n (max n m) (by omega) _ _ _ hx
  have h2 := h m (max n m) (by omega) _ _ _ hy
  rw [h1] at h2; cases h2; rfl

/-- Types whose values are of type-checked closures exactly where Inox types them. -/
def ArgsTold (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ TCVL O P Ts xs

/-- One step of `SameTy`: what a type is made of, of types of `E`. -/
inductive SameStep (O : Oracle) (P : Program) (E : Ty → Prop) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : SameStep O P E T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, E T) : SameStep O P E (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (heq : sortEq (pSs P) s = false)
      (h : ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, E T) :
      SameStep O P E (.ADTType s tps)
  | fn {Ts : List Ty} {U : Ty} (hG : ArgsTold O P Ts) (h : E U) :
      SameStep O P E (.FunctionType Ts U)
  | map {K V : Ty} (hK : FoTy P K)
      (hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = false)
      (hC : CmpTy (pCs P) (pSs P) V)
      (hu : ∀ {k t xs d}, TCV O P (.MapType K V) (.MapV k t xs d) → ∀ κ, (clsE κ xs).length ≤ 1)
      (h : E V) : SameStep O P E (.MapType K V)

/-- Types whose values are told apart by what evaluation finds of them: first-order types, tuples,
datatypes without an equality of their own, recursive ones included, and function types of such
results. -/
def SameTy (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∃ E : Ty → Prop, E T ∧ ∀ T, E T → SameStep O P E T

theorem SameTy.step {O : Oracle} {P : Program} {T : Ty} (h : SameTy O P T) :
    SameStep O P (SameTy O P) T := by
  obtain ⟨E, h, hE⟩ := h
  cases hE T h with
  | fo h1 => exact .fo h1
  | tuple h1 => exact .tuple fun T hT => ⟨E, h1 T hT, hE⟩
  | adt heq h1 => exact .adt heq fun c Fs hF T hT => ⟨E, h1 c Fs hF T hT, hE⟩
  | fn hG h1 => exact .fn hG ⟨E, h1, hE⟩
  | map hK hf hC hu h1 => exact .map hK hf hC hu ⟨E, h1, hE⟩

theorem SameTy.of_step {O : Oracle} {P : Program} {T : Ty} (h : SameStep O P (SameTy O P) T) :
    SameTy O P T := by
  refine ⟨fun T => SameStep O P (SameTy O P) T, h, fun T h => ?_⟩
  cases h with
  | fo h => exact .fo h
  | tuple h => exact .tuple fun T hT => (h T hT).step
  | adt heq h => exact .adt heq fun c Fs hF T hT => (h c Fs hF T hT).step
  | fn hG h => exact .fn hG h.step
  | map hK hf hC hu h => exact .map hK hf hC hu h.step

/-- Closures of a function type that are the same, as a leaf relation. -/
def sameLeaf (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) :
    LeafRel where
  rel Ts U b c := (∀ n, S n b c) ∧ TCV O P (.FunctionType Ts U) b ∧
    TCV O P (.FunctionType Ts U) c ∧ ArgsTold O P Ts ∧ SameTy O P U
  syn := True

instance {O : Oracle} {P : Program} {S : Int → Value → Value → Prop} :
    Syn (some (sameLeaf O P S)) := ⟨fun _ h => by cases h; trivial⟩

section
variable {O : Oracle} {P : Program} {S : Int → Value → Value → Prop}

theorem tcv_valTy {T : Ty} {v : Value} (h : TCV O P T v) : valTy (pCs P) (pSs P) T v = true :=
  tr_valTy (tcv_tr (Ws := (· = O)) (l := none) h)

theorem trq_sameLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (sameLeaf O P S)) T a b) :
    TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1, h.2.2.1⟩⟩

theorem trlq_sameLeaf {Ts : List Ty} {xs ys : List Value}
    (h : TRLq (· = O) P (some (sameLeaf O P S)) Ts xs ys) : TCVL O P Ts xs ∧ TCVL O P Ts ys :=
  trlq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1, h.2.2.1⟩⟩

variable (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P) (hS : SameUpto O P S)
include hO hM hA hS

omit hM hA in
/-- Applications of closures that are the same, to arguments of their types: both have no value, or
both have one and these are the same. -/
theorem same_apply {Ts : List Ty} {U : Ty} {f g : Value} {n : Int} (hn : 0 < n) (h : S n f g)
    (hf : TCV O P (.FunctionType Ts U) f) (hG : ArgsTold O P Ts) {vs : List Value}
    (hv : TCVL O P Ts vs) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧ S (n - 1) x y := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine ((hS.clo hn).mp h).2 vs ?_
  rw [tcv_params hO hf]
  exact (hG vs).mpr hv

omit hO hM hA hS in
theorem forall₂_symm {n : Int} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TCV O P T a → TCV O P T b → S n a b → S n b a) →
    TCVL O P Ts xs → TCVL O P Ts ys → List.Forall₂ (S n) xs ys → List.Forall₂ (S n) ys xs
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, ih, .cons ha ta, .cons hb tb, .cons h t =>
    .cons (ih _ (.head _) _ (.head _) _ ha hb h)
      (forall₂_symm (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) ta tb t)

omit hO hM hA hS in
theorem forall₂_of_trq {n : Int} {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TRq Ws P l T a b → TRq Ws P l T b a → S n a b) →
    TRLq Ws P l Ts xs ys → TRLq Ws P l Ts ys xs → List.Forall₂ (S n) xs ys
  | [], _, _, _, h, _ => by cases h; exact .nil
  | _ :: _, _, _, ih, h, h' => by
    cases h with | cons h t =>
    cases h' with | cons h' t' =>
    exact .cons (ih _ (.head _) _ (.head _) _ h h')
      (forall₂_of_trq (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) t t')

omit hO hM hA hS in
theorem trlq_same : ∀ {l : Leaf} {Ts : List Ty} {xs ys zs : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b c, TRq Ws P l T a b → (∀ n, S n b c) → TCV O P T c →
      TRq Ws P l T a c) →
    TRLq Ws P l Ts xs ys → (∀ n, 0 < n → List.Forall₂ (S n) ys zs) → (∀ {n a b}, n ≤ 0 → S n a b) →
    TCVL O P Ts zs → TRLq Ws P l Ts xs zs
  | _, _, _, _, _, _, .nil, _, _, hc => by cases hc; exact .nil
  | _, _, _, _, _, ih, .cons h t, hs, h0, hc => by
    cases hc with
    | cons hc tc =>
      refine .cons (ih _ (.head _) _ (.head _) _ _ h (fun n => ?_) hc) (trlq_same
        (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) t (fun n hn => ?_) h0 tc)
      · by_cases hn : 0 < n
        · cases hs n hn with | cons h _ => exact h
        · exact h0 (by omega)
      · cases hs n hn with | cons _ h => exact h

omit hO hM hA hS in
theorem sizeOf_map_default {k t : Ty} {xs : List MapEntry} {d : Value} :
    sizeOf d < sizeOf (Value.MapV k t xs d) := by
  simp only [Value.MapV.sizeOf_spec]; omega

omit hO hM hA hS in
theorem sizeOf_lookupK {k t : Ty} {xs : List MapEntry} {d : Value} (κ : Int) :
    sizeOf (lookupK κ xs d) < sizeOf (Value.MapV k t xs d) := by
  rcases lookupK_mem κ xs d with h | ⟨x, hx, h⟩ <;> rw [h]
  · exact sizeOf_map_default
  · have := List.sizeOf_lt_of_mem hx
    obtain ⟨_, _⟩ := x
    simp only [MapEntry.MapEntry.sizeOf_spec] at this
    simp only [Value.MapV.sizeOf_spec, entryVal]; omega

omit hO hM hA hS in
theorem keys_valTy {K V : Ty} {xs ys : List MapEntry}
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ys → TCV O P K k ∧ TCV O P V w) :
    ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := fun x hm => by
  obtain ⟨k, w⟩ := x
  rcases List.mem_append.1 hm with hm | hm
  · exact tcv_valTy (hx k w hm).1
  · exact tcv_valTy (hy k w hm).1

omit hO hM hA hS in
theorem tcv_lookupK {K V k t : Ty} {xs : List MapEntry} {d : Value}
    (h : TCV O P (.MapType K V) (.MapV k t xs d)) (κ : Int) : TCV O P V (lookupK κ xs d) := by
  obtain ⟨_, _, _, _, e, hx, hd, -⟩ := tcv_map h
  cases e
  rcases lookupK_mem κ xs d with h1 | ⟨x, hx', h1⟩ <;> rw [h1]
  · exact hd
  · obtain ⟨k, w⟩ := x
    exact (hx k w hx').2

omit hO hM hA hS in
/-- A class of keys of three maps, the first two related and the last two the same, at most once in
the last two: the first and the last are related. -/
theorem trc_same_step {l : Leaf} {K V : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hC : CmpTy (pCs P) (pSs P) V) {κ : Int} {da db dc : Value} {l1 l2 l3 : List MapEntry}
    (IH : ∀ a b c, (a = da ∨ ∃ x ∈ l1, a = entryVal x) → TRq (· = O) P l V a b → (∀ n, S n b c) →
      TCV O P V c → TRq (· = O) P l V a c)
    (h : TRCq (· = O) P l K V da db l1 l2) (hdd : TRq (· = O) P l V da db)
    (u2 : l2.length ≤ 1) (u3 : l3.length ≤ 1)
    (k1 : ∀ e ∈ l1, eqKey (entryKey e) = κ)
    (k3 : ∀ e ∈ l3, eqKey (entryKey e) = κ ∧ valTy (pCs P) (pSs P) K (entryKey e) = true)
    (t3 : ∀ e ∈ l3, TCV O P V (entryVal e)) (tc : TCV O P V dc)
    (hs : ∀ n, S n ((l2.head?.map entryVal).getD db) ((l3.head?.map entryVal).getD dc)) :
    TRCq (· = O) P l K V da dc l1 l3 := by
  cases h with
  | same h =>
    cases h with
    | nil =>
      match l3, u3, k3, t3, hs with
      | [], _, _, _, _ => exact .same .nil
      | [.MapEntry _ v], _, k3, t3, hs =>
        exact .right hC (k3 _ (.head _)).2 (IH da db v (.inl rfl) hdd hs (t3 _ (.head _)))
      | _ :: _ :: _, u3, _, _, _ => simp at u3
    | cons hk hv t =>
      cases t with
      | cons _ _ _ => simp at u2
      | nil =>
      match l3, u3, k3, t3, hs with
      | [], _, _, _, hs => exact .left hC (tr_valTy hk) (IH _ _ dc (.inr ⟨_, .head _, rfl⟩) hv hs tc)
      | [.MapEntry k v], _, k3, t3, hs =>
        exact .same (.cons (.perm hK (tr_valTy hk) (k3 _ (.head _)).2
          (eqKey_eq_iff.mp ((k1 _ (.head _)).trans (k3 _ (.head _)).1.symm)))
          (IH _ _ v (.inr ⟨_, .head _, rfl⟩) hv hs (t3 _ (.head _))) .nil)
      | _ :: _ :: _, u3, _, _, _ => simp at u3
  | @left _ _ _ _ _ _ k v _ hk h =>
    match l3, u3, k3, t3, hs with
    | [], _, _, _, hs => exact .left hC hk (IH v db dc (.inr ⟨_, .head _, rfl⟩) h hs tc)
    | [.MapEntry k' v'], _, k3, t3, hs =>
      exact .same (.cons (.perm hK hk (k3 _ (.head _)).2
        (eqKey_eq_iff.mp ((k1 _ (.head _)).trans (k3 _ (.head _)).1.symm)))
        (IH v db v' (.inr ⟨_, .head _, rfl⟩) h hs (t3 _ (.head _))) .nil)
    | _ :: _ :: _, u3, _, _, _ => simp at u3
  | @right _ _ _ _ _ _ k v _ hk h =>
    match l3, u3, k3, t3, hs with
    | [], _, _, _, _ => exact .same .nil
    | [.MapEntry _ v'], _, k3, t3, hs =>
      exact .right hC (k3 _ (.head _)).2 (IH da v v' (.inl rfl) h hs (t3 _ (.head _)))
    | _ :: _ :: _, u3, _, _, _ => simp at u3

omit hA in
/-- Values that are the same are so the other way around. -/
theorem same_symm : ∀ {T : Ty} (_ : SameTy O P T) (n : Int) (a : Value) {b : Value},
    TCV O P T a → TCV O P T b → S n a b → S n b a := by
  intro T hT n a b ha hb h
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT =>
    exact (hS.fo hn hT (tcv_valTy hb) (tcv_valTy ha)).mpr
      ((hS.fo hn hT (tcv_valTy ha) (tcv_valTy hb)).mp h).symm
  | @tuple Ts hTs =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    exact (hS.tuple hn).mpr (forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs T hT) n a) hx hy ((hS.tuple hn).mp h))
  | @adt s tps heq hTs =>
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
    obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
    obtain ⟨rfl, hl⟩ := (hS.adt hn heq hF).mp h
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs _ _ hF T hT) n a) hx hy hl⟩
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure hb
    refine (hS.clo hn).mpr ⟨tcv_closure ha, fun vs hv => ?_⟩
    rw [tcv_params hO hb] at hv
    have hv := (hG vs).mp hv
    rcases same_apply hO hS hn h ha hG hv with h | ⟨m, x, y, hx, hy, h⟩
    · exact .inl fun m x => (h m x).symm
    · exact .inr ⟨m, y, x, hy, hx, same_symm hU (n - 1) x
        (tcv_apply (fun _ => tcv_eval hO hM _) ha hv hx)
        (tcv_apply (fun _ => tcv_eval hO hM _) hb hv hy) h⟩
  | @map K V hK _ _ _ hV =>
    obtain ⟨k1, t1, xs, d, rfl, tx, td, -⟩ := tcv_map ha
    obtain ⟨_, _, ys, d', rfl, ty, td', -⟩ := tcv_map hb
    obtain ⟨h1, h2, h3⟩ := (hS.map hn hK (keys_valTy tx ty)).mp h
    have := sizeOf_map_default (k := k1) (t := t1) (xs := xs) (d := d)
    exact (hS.map hn hK (keys_valTy ty tx)).mpr ⟨same_symm hV n d td td' h1, h3, h2⟩
termination_by _ _ n a => (n.toNat, sizeOf a)

omit hA in
/-- A value that is the same as a related one is related. -/
theorem trq_same : ∀ {T : Ty} (_ : SameTy O P T) (a : Value) {b c : Value},
    TRq (· = O) P (some (sameLeaf O P S)) T a b → (∀ n, S n b c) → TCV O P T c →
    TRq (· = O) P (some (sameLeaf O P S)) T a c := by
  intro T hT a b c h hs hc
  cases hT.step with
  | fo hT =>
    have h1 := (hS.fo (n := 1) (by omega) hT (tr_valTy_r h) (tcv_valTy hc)).mp (hs 1)
    exact .perm hT (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT).trans h1)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨zs, rfl, hz⟩ := tcv_tuple hc
    have hs := fun n (hn : 0 < n) => (hS.tuple hn).mp (hs n)
    exact .tuple (trlq_same (fun T hT a hm _ _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs T hT) a) hl hs hS.zero hz)
  | @adt s tps heq hTs =>
    obtain ⟨c', t, xs, ys, Fs, rfl, rfl, hF, hl, _⟩ := tr_adt_cases h
    obtain ⟨d, zs, Gs, rfl, hG, hz⟩ := tcv_adt hc
    have hz' := fun n (hn : 0 < n) => (hS.adt hn heq hF).mp (hs n)
    obtain rfl := (hz' 1 (by omega)).1
    rw [hF] at hG; cases hG
    obtain ⟨_, _, _, ht, _, _⟩ := tcv_adt (trq_sameLeaf h).1
    simp only [Value.ADTV.injEq] at ht
    obtain ⟨-, rfl, -⟩ := ht
    refine .adt hF ?_ (by simp [heq]) rfl
    exact trlq_same (fun T hT a hm _ _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs _ _ hF T hT) a) hl (fun n hn => (hz' n hn).2) hS.zero hz
  | fn hG hU =>
    have hb := trq_sameLeaf h
    exact .comp (hs := trivial) h ⟨hs, hb.2, hc, hG, hU⟩ (tcv_closure hb.1) (tcv_closure hc)
  | @map K V hK hf hC hu hV =>
    have hfo : ¬ foI P (.MapType K V) := by simp [foI, hf]
    obtain ⟨ka, ta, xs, da, rfl, tx, tda, soa, eta⟩ := tcv_map (trq_sameLeaf h).1
    have tbv := (trq_sameLeaf h).2
    obtain ⟨_, _, ys, db, rfl, hcl, hdd⟩ := tr_map_cls hK hfo h
    obtain ⟨_, _, _, _, e1, ty, tdb, -⟩ := tcv_map tbv
    cases e1
    obtain ⟨_, _, zs, dc, rfl, tz, tdc, soc, etc⟩ := tcv_map hc
    have hm := fun n (hn : 0 < n) => (hS.map hn hK (keys_valTy ty tz)).mp (hs n)
    have hsd : ∀ n, S n db dc := fun n => by
      by_cases hn : 0 < n
      · exact (hm n hn).1
      · exact hS.zero (by omega)
    have hsk : ∀ κ n, S n (lookupK κ ys db) (lookupK κ zs dc) := fun κ n => by
      by_cases hn : 0 < n
      swap
      · exact hS.zero (by omega)
      by_cases hy : ∃ y ∈ ys, eqKey (entryKey y) = κ
      · obtain ⟨y, hy, rfl⟩ := hy
        exact (hm n hn).2.1 y hy
      by_cases hz : ∃ z ∈ zs, eqKey (entryKey z) = κ
      · obtain ⟨z, hz, rfl⟩ := hz
        exact same_symm hO hM hS hV n _ (tcv_lookupK hc _) (tcv_lookupK tbv _) ((hm n hn).2.2 z hz)
      have ny : clsE κ ys = [] := List.filter_eq_nil_iff.mpr fun e he hκ => hy ⟨e, he, by simpa using hκ⟩
      have nz : clsE κ zs = [] := List.filter_eq_nil_iff.mpr fun e he hκ => hz ⟨e, he, by simpa using hκ⟩
      rw [lookupK_nil ny, lookupK_nil nz]
      exact (hm n hn).1
    have := sizeOf_map_default (k := ka) (t := ta) (xs := xs) (d := da)
    refine .mapS hK (fun κ => trc_same_step hK hC (fun a b c ha h1 h2 h3 => ?_) (hcl κ) hdd
      (hu tbv κ) (hu hc κ) (fun e he => by simpa using (List.mem_filter.mp he).2)
      (fun e he => ⟨by simpa using (List.mem_filter.mp he).2, by
        obtain ⟨k, w⟩ := e; exact tcv_valTy (tz k w (List.mem_filter.mp he).1).1⟩)
      (fun e he => by obtain ⟨k, w⟩ := e; exact (tz k w (List.mem_filter.mp he).1).2) tdc
      (fun n => hsk κ n)) (trq_same hV da hdd hsd tdc) ⟨⟨soa, soc⟩, eta, etc⟩
    have : sizeOf a < sizeOf (Value.MapV ka ta xs da) := by
      rcases ha with rfl | ⟨x, hx, rfl⟩
      · exact sizeOf_map_default
      · have := List.sizeOf_lt_of_mem (List.mem_filter.mp hx).1
        obtain ⟨_, _⟩ := x
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        simp only [Value.MapV.sizeOf_spec, entryVal]; omega
    exact trq_same hV a h1 h2 h3
termination_by _ _ a => sizeOf a

/-- Closures that are the same give related results at related arguments. -/
theorem sameLeaf_ok : LeafOk (· = O) P (some (sameLeaf O P S)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, ?_⟩
  rintro Ts U b c hbc xs ys hxy W hW n r hr
  cases hW
  obtain ⟨hs, hb, hc, hG, hU⟩ := hbc
  have hy := (trlq_sameLeaf hxy).2
  have hn : ∀ n, 0 < n → ∃ m y, apply O P true m c ys = .Ok y ∧ S (n - 1) r y := fun n hn => by
    rcases same_apply hO hS hn (hs n) hb hG hy with h | ⟨m, x, y, hx, hy, h⟩
    · exact absurd hr (h _ _).1
    · rw [hA.unique hr hx]; exact ⟨m, y, hy, h⟩
  obtain ⟨N, r', hr', -⟩ := hn 1 (by omega)
  refine ⟨N, r', fun m hm => hA _ _ hm _ _ _ hr', fun a ha => ?_⟩
  refine trq_same hO hM hS hU _ ha (fun n => ?_)
    (tcv_apply (fun _ => tcv_eval hO hM _) hc hy hr')
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, y, hy, h⟩ := hn (n + 1) (by omega)
    rw [hA.unique hr' hy]
    simpa using h
  · exact hS.zero (by omega)

/-- Applications of values related with the leaf relation of closures that are the same. -/
theorem trq_apply {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TRq (· = O) P (some (sameLeaf O P S)) (.FunctionType Ts U) f g) {xs ys : List Value}
    (hxy : TRLq (· = O) P (some (sameLeaf O P S)) Ts xs ys) (n : Int) :
    ER (TRq (· = O) P (some (sameLeaf O P S)) U) (apply O P true n f xs)
      (fun m => apply O P true m g ys) :=
  tr_apply_leaf (Ws := (· = O)) rfl (fun _ => tr_congr_leaf (Ws := (· = O)) rfl hO hM (sameLeaf_ok hO hM hA hS) _)
    (sameLeaf_ok hO hM hA hS) hfg hxy

set_option maxRecDepth 4000 in
/-- Values related both ways are the same. -/
theorem same_of_trq : ∀ {T : Ty} (_ : SameTy O P T) (n : Int) (a : Value) {b : Value},
    TRq (· = O) P (some (sameLeaf O P S)) T a b → TRq (· = O) P (some (sameLeaf O P S)) T b a → S n a b := by
  intro T hT n a b h h'
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT => exact (hS.fo hn hT (tr_valTy h) (tr_valTy_r h)).mpr (tr_fo h hT)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨_, _, e1, e2, hl'⟩ := tr_tuple_cases h'
    cases e1; cases e2
    exact (hS.tuple hn).mpr (forall₂_of_trq (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_of_trq (hTs T hT) n a) hl hl')
  | @adt s tps heq hTs =>
    obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, hl, _⟩ := tr_adt_cases h
    obtain ⟨_, _, _, _, Gs, e1, e2, hG, hl', _⟩ := tr_adt_cases h'
    cases e1; cases e2
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_of_trq (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_of_trq (hTs _ _ hF T hT) n a) hl hl'⟩
  | @map K V hK hf _ _ hV =>
    have hfo : ¬ foI P (.MapType K V) := by simp [foI, hf]
    obtain ⟨k1, t1, xs, d, rfl, tx, td, -⟩ := tcv_map (trq_sameLeaf h).1
    obtain ⟨_, _, ys, d', rfl, hc, hd⟩ := tr_map_cls hK hfo h
    obtain ⟨_, _, _, _, e1, hc', hd'⟩ := tr_map_cls hK hfo h'
    cases e1
    obtain ⟨_, _, _, _, e1, ty, -, -⟩ := tcv_map (trq_sameLeaf h).2
    cases e1
    have hs : ∀ κ, S n (lookupK κ xs d) (lookupK κ ys d') := fun κ =>
      have := sizeOf_lookupK (k := k1) (t := t1) (xs := xs) (d := d) κ
      same_of_trq hV n _ (lookupK_rel (hc κ) hd) (lookupK_rel (hc' κ) hd')
    have := sizeOf_map_default (k := k1) (t := t1) (xs := xs) (d := d)
    exact (hS.map hn hK (keys_valTy tx ty)).mpr ⟨same_of_trq hV n d hd hd', fun _ _ => hs _,
      fun _ _ => same_symm hO hM hS hV n _ (tcv_lookupK (trq_sameLeaf h).1 _)
        (tcv_lookupK (trq_sameLeaf h).2 _) (hs _)⟩
  | fn hG hU =>
    obtain ⟨ha, hb⟩ := trq_sameLeaf h
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    refine (hS.clo hn).mpr ⟨tcv_closure hb, fun vs hv => ?_⟩
    rw [tcv_params hO ha] at hv
    have hr := tcvl_tr (Ws := (· = O)) (l := some (sameLeaf O P S)) ((hG vs).mp hv)
    by_cases hx : ∃ m x, apply O P true m (.ClosureV ps bd e) vs = .Ok x
    · obtain ⟨m, x, hx⟩ := hx
      obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS h hr m x hx
      have hy := hN N (Int.le_refl _)
      obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS h' hr N y hy
      rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
      exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
        same_of_trq hU (n - 1) x hxy hyx⟩
    · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
      obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS h' hr m x hy
      exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩
termination_by _ _ n a => (n.toNat, sizeOf a)

/-- A type-checked closure takes arguments that are the same to results that are the same: at both,
it has no value, or it has one at both and these are the same. -/
theorem same_results {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ T ∈ Ts, SameTy O P T) (hU : SameTy O P U) {vs ws : List Value}
    (hv : TCVL O P Ts vs) (hw : TCVL O P Ts ws) (h : ∀ n, 0 < n → List.Forall₂ (S n) vs ws) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  have hl : TRLq (· = O) P (some (sameLeaf O P S)) Ts vs ws :=
    trlq_same (fun T hT a _ _ _ => trq_same hO hM hS (hTs T hT) a) (tcvl_tr hv) h hS.zero hw
  have hl' : TRLq (· = O) P (some (sameLeaf O P S)) Ts ws vs := by
    refine trlq_same (fun T hT a _ _ _ => trq_same hO hM hS (hTs T hT) a) (tcvl_tr hw) (fun n hn => ?_)
      hS.zero hv
    exact forall₂_symm (fun T hT a _ _ => same_symm hO hM hS (hTs T hT) n a) hv hw (h n hn)
  have hr := tcv_tr (Ws := (· = O)) (l := some (sameLeaf O P S)) hf
  by_cases hx : ∃ m x, apply O P true m f vs = .Ok x
  · obtain ⟨m, x, hx⟩ := hx
    obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS hr hl m x hx
    obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS hr hl' N y (hN N (Int.le_refl _))
    rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
    exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
      fun n => same_of_trq hO hM hA hS hU n x hxy hyx⟩
  · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
    obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS hr hl' m x hy
    exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩

end
end Inox.Joined
