/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LeafTcv
public import Inox.Joined.MapRel
public import Inox.Joined.SetRel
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
  fo : ∀ {n T a b}, 0 < n → FoTy P T → FoKeys P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (S n a b ↔ canonD a = canonD b)
  map : ∀ {n K k t k' t' xs ys d e}, 0 < n → FoTy P K → FoKeys P K → keysInf P k = true →
    (∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    (∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) →
    (S n (.MapV k t xs d) (.MapV k' t' ys e) ↔
      S n d e ∧ LookR (S n) xs ys d e ∧ LookR (S n) ys xs e d)
  set : ∀ {n t t' xs ys}, 0 < n → (S n (.SetV t xs) (.SetV t' ys) ↔
    (∀ x ∈ xs, ∃ y ∈ ys, S n x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, S n y x)
  bag : ∀ {n K t t' xs ys}, 0 < n → FoTy P K → FoKeys P K →
    (∀ x k, .BagEntry x k ∈ xs → valTy (pCs P) (pSs P) K x = true) →
    (∀ y k, .BagEntry y k ∈ ys → valTy (pCs P) (pSs P) K y = true) →
    RB (fun x y => canonD x = canonD y) xs ys → S n (.BagV t xs) (.BagV t' ys)
  eq : ∀ {n s tps c t xs b Fs}, 0 < n → sortEq (pSs P) s = true →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    (S n (.ADTV c t xs) b ↔ ∃ m, O.value_eq P m (.ADTV c t xs) b = .Ok true)

/-- More fuel keeps the values of applications. -/
def ApplyMono (O : Oracle) (P : Program) : Prop :=
  ∀ n m, n ≤ m → ∀ f vs x, apply O P true n f vs = .Ok x → apply O P true m f vs = .Ok x

theorem ApplyMono.unique {O : Oracle} {P : Program} (h : ApplyMono O P) {n m : Int} {f : Value}
    {vs : List Value} {x y : Value} (hx : apply O P true n f vs = .Ok x)
    (hy : apply O P true m f vs = .Ok y) : x = y := by
  have h1 := h n (max n m) (by omega) _ _ _ hx
  have h2 := h m (max n m) (by omega) _ _ _ hy
  rw [h1] at h2; cases h2; rfl

/-- Types whose values are those of `TCVA A` exactly where Inox types them. -/
def ArgsTold (A : Ask) (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ TCVLA A P Ts xs

/-- The maps of which `A` holds have each class of first-order keys at most once. -/
def KeysOnce (A : Ask) (P : Program) (K V : Ty) : Prop :=
  ∀ k t xs d, A (.MapType K V) (.MapV k t xs d) →
    (∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) → ∀ κ, (clsE κ xs).length ≤ 1

theorem sort_equality_of_sortEq {P : Program} {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hs : sortEq (pSs P) s = true) :
    ∃ f, sort_equality P c = some f := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF hs ⊢
    simp only [sort_equality]
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        simp only [hss.1, hsr]
        simpa [sortEq, hsr, Option.isSome_iff_exists] using hs
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- One step of `SameTyW`: what a type is made of, of types of `E`. -/
inductive SameStep (pos st : Prop) (A : Ask) (O : Oracle) (P : Program) (E : Ty → Prop) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) (hk : FoKeys P T) : SameStep pos st A O P E T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, E T) : SameStep pos st A O P E (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (heq : sortEq (pSs P) s = false)
      (h : ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, E T) :
      SameStep pos st A O P E (.ADTType s tps)
  /-- data of an equality of their own that is reflexive, where `pos` holds -/
  | eq {s : Id} {tps : List Ty} (hp : pos) (heq : sortEq (pSs P) s = true)
      (hr : ∀ v, TCVA A P (.ADTType s tps) v → ∃ m, O.value_eq P m v v = .Ok true) :
      SameStep pos st A O P E (.ADTType s tps)
  | map {K V : Ty} (hK : FoTy P K) (hKk : FoKeys P (.MapType K V)) (hV : pos ∨ CmpP P V) (hn : ¬FoTy P (.MapType K V))
      (hA : KeysOnce A P K V) (h : E V) : SameStep pos st A O P E (.MapType K V)
  /-- sets, where `st` holds -/
  | set {T : Ty} (hs : st) (hT : CmpP P T) (hn : ¬FoTy P (.SetType T)) (h : E T) :
      SameStep pos st A O P E (.SetType T)
  /-- bags, where `pos` holds: those that are the same may list their entries in other orders -/
  | bag {T : Ty} (hp : pos) (hT : FoTy P T) (hk : FoKeys P T) : SameStep pos st A O P E (.BagType T)
  | fn {Ts : List Ty} {U : Ty} (hG : ArgsTold A O P Ts) (h : E U) :
      SameStep pos st A O P E (.FunctionType Ts U)

theorem SameStep.mono {pos st pos' st' : Prop} {A : Ask} {O : Oracle} {P : Program}
    {E E' : Ty → Prop} (hp : pos → pos') (hs : st → st') (hE : ∀ T, E T → E' T) {T : Ty}
    (h : SameStep pos st A O P E T) : SameStep pos' st' A O P E' T := by
  cases h with
  | fo h hk => exact .fo h hk
  | tuple h => exact .tuple fun T hT => hE _ (h T hT)
  | adt heq h => exact .adt heq fun c Fs hF T hT => hE _ (h c Fs hF T hT)
  | eq h heq hr => exact .eq (hp h) heq hr
  | map hK hKk hV hn hA h => exact .map hK hKk (hV.imp_left hp) hn hA (hE _ h)
  | set h hT hn h1 => exact .set (hs h) hT hn (hE _ h1)
  | bag h hT hk => exact .bag (hp h) hT hk
  | fn hG h => exact .fn hG (hE _ h)

/-- Types whose values are told apart by what evaluation finds of them: first-order types, tuples,
datatypes without an equality of their own, recursive ones included, maps of first-order keys, and
function types of such results. Where `st` holds, sets of such types, and where `pos` holds,
datatypes with a reflexive equality of their own: evaluation may tell apart data that such an
equality finds the same, but it gives data that are the same (`same_of_trq`). -/
def SameTyW (pos st : Prop) (A : Ask) (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∃ E : Ty → Prop, E T ∧ ∀ T, E T → SameStep pos st A O P E T

/-- `SameTyW` without sets and equalities of datatypes. -/
abbrev SameTy (A : Ask) (O : Oracle) (P : Program) (T : Ty) : Prop := SameTyW False False A O P T

theorem SameTyW.step {pos st : Prop} {A : Ask} {O : Oracle} {P : Program} {T : Ty}
    (h : SameTyW pos st A O P T) : SameStep pos st A O P (SameTyW pos st A O P) T := by
  obtain ⟨E, h, hE⟩ := h
  exact (hE T h).mono id id fun T h => ⟨E, h, hE⟩

theorem SameTyW.of_step {pos st : Prop} {A : Ask} {O : Oracle} {P : Program} {T : Ty}
    (h : SameStep pos st A O P (SameTyW pos st A O P) T) : SameTyW pos st A O P T :=
  ⟨fun T => SameStep pos st A O P (SameTyW pos st A O P) T, h,
    fun _ h => h.mono id id fun _ h => h.step⟩

theorem SameTyW.mono {pos st pos' st' : Prop} {A : Ask} {O : Oracle} {P : Program} {T : Ty}
    (hp : pos → pos') (hs : st → st') (h : SameTyW pos st A O P T) : SameTyW pos' st' A O P T :=
  let ⟨E, h, hE⟩ := h; ⟨E, h, fun _ h => (hE _ h).mono hp hs fun _ h => h⟩

theorem SameTy.of_step {A : Ask} {O : Oracle} {P : Program} {T : Ty}
    (h : SameStep False False A O P (SameTy A O P) T) : SameTy A O P T := SameTyW.of_step h

/-- Closures of a function type that are the same, as a leaf relation. -/
def sameLeaf (A : Ask) (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) : LeafRel :=
  askLeaf A P fun Ts U b c => (∀ n, S n b c) ∧ TCVA A P (.FunctionType Ts U) b ∧
    TCVA A P (.FunctionType Ts U) c ∧ ArgsTold A O P Ts ∧ SameTyW False True A O P U

section
variable {A : Ask} {O : Oracle} {P : Program} {S : Int → Value → Value → Prop}

set_option linter.unusedSectionVars false

instance [EvalAdmits A P] : Takes A P (some (sameLeaf A O P S)) :=
  inferInstanceAs (Takes A P (some (askLeaf A P _)))

theorem tcv_valTy {T : Ty} {v : Value} (h : TCVA A P T v) : valTy (pCs P) (pSs P) T v = true :=
  tr_valTy (tcv_tr (Ws := fun _ => True) (l := none) h)

theorem trq_sameLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (sameLeaf A O P S)) T a b) :
    TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1.weak, h.2.2.1.weak⟩, id⟩

variable [EvalAdmits A P] [DataFree A] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P)
  (hA : ApplyMono O P) (hS : SameUpto O P S)
include hO hM hA hS

omit hM hA in
/-- Applications of closures that are the same, to arguments of their types: both have no value, or
both have one and these are the same. -/
theorem same_apply {Ts : List Ty} {U : Ty} {f g : Value} {n : Int} (hn : 0 < n) (h : S n f g)
    (hf : TCVA A P (.FunctionType Ts U) f) (hG : ArgsTold A O P Ts) {vs : List Value}
    (hv : TCVLA A P Ts vs) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧ S (n - 1) x y := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine ((hS.clo hn).mp h).2 vs ?_
  rw [tcv_params hO hf]
  exact (hG vs).mpr hv

omit [EvalAdmits A P] [DataFree A] [CollsOk A O P] hO hM hA hS in
theorem keys_valTy {K V : Ty} {xs : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) :
    ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true
  | .MapEntry k w, hm => tcv_valTy (h k w hm).1

omit hO hM hA hS in
theorem forall₂_symm {n : Int} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TCVA A P T a → TCVA A P T b → S n a b → S n b a) →
    TCVLA A P Ts xs → TCVLA A P Ts ys → List.Forall₂ (S n) xs ys → List.Forall₂ (S n) ys xs
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, ih, .cons ha ta, .cons hb tb, .cons h t =>
    .cons (ih _ (.head _) _ (.head _) _ ha hb h)
      (forall₂_symm (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) ta tb t)

omit hO hM hA hS in
theorem forall₂_of_trq {n : Int} {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b ∈ ys, TCVA A P T a → TCVA A P T b → TRq Ws P l T a b → TRq Ws P l T b a →
      S n a b) → TCVLA A P Ts xs → TCVLA A P Ts ys →
    TRLq Ws P l Ts xs ys → TRLq Ws P l Ts ys xs → List.Forall₂ (S n) xs ys
  | [], _, _, _, _, _, h, _ => by cases h; exact .nil
  | _ :: _, _, _, ih, hx, hy, h, h' => by
    cases hx with | cons hx tx =>
    cases hy with | cons hy ty =>
    cases h with | cons h t =>
    cases h' with | cons h' t' =>
    exact .cons (ih _ (.head _) _ (.head _) _ (.head _) hx hy h h')
      (forall₂_of_trq (fun T hT a hm b hm' => ih T (.tail _ hT) a (.tail _ hm) b (.tail _ hm')) tx ty t t')

omit hO hM hA hS in
theorem trlq_same : ∀ {l : Leaf} {Ts : List Ty} {xs ys zs : List Value},
    (∀ T ∈ Ts, ∀ a, ∀ b ∈ ys, ∀ c, TRq Ws P l T a b → (∀ n, S n b c) → TCVA A P T b → TCVA A P T c →
      TRq Ws P l T a c) →
    TRLq Ws P l Ts xs ys → (∀ n, 0 < n → List.Forall₂ (S n) ys zs) → (∀ {n a b}, n ≤ 0 → S n a b) →
    TCVLA A P Ts ys → TCVLA A P Ts zs → TRLq Ws P l Ts xs zs
  | _, _, _, _, _, _, .nil, _, _, _, hc => by cases hc; exact .nil
  | _, _, _, _, _, ih, .cons h t, hs, h0, hb, hc => by
    cases hb with
    | cons hb tb =>
    cases hc with
    | cons hc tc =>
      refine .cons (ih _ (.head _) _ _ (.head _) _ h (fun n => ?_) hb hc) (trlq_same
        (fun T hT a b hm => ih T (.tail _ hT) a b (.tail _ hm)) t (fun n hn => ?_) h0 tb tc)
      · by_cases hn : 0 < n
        · cases hs n hn with | cons h _ => exact h
        · exact h0 (by omega)
      · cases hs n hn with | cons _ h => exact h

omit hA in
/-- Values that are the same are so the other way around. -/
theorem same_symm : ∀ {T : Ty} (_ : SameTyW False True A O P T) (n : Int) (a : Value) {b : Value},
    TCVA A P T a → TCVA A P T b → S n a b → S n b a := by
  intro T hT n a b ha hb h
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT hTk =>
    exact (hS.fo hn hT hTk (tcv_valTy hb) (tcv_valTy ha)).mpr
      ((hS.fo hn hT hTk (tcv_valTy ha) (tcv_valTy hb)).mp h).symm
  | @tuple Ts hTs =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    exact (hS.tuple hn).mpr (forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs T hT) n a) hx hy ((hS.tuple hn).mp h))
  | eq hp => exact hp.elim
  | bag hp => exact hp.elim
  | @adt s tps heq hTs =>
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
    obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
    obtain ⟨rfl, hl⟩ := (hS.adt hn heq hF).mp h
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs _ _ hF T hT) n a) hx hy hl⟩
  | @map K V hK hKk _ _ _ hV =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, hsa⟩ := tcv_map ha
    obtain ⟨k', t', ys, e, rfl, hy, he, hsb⟩ := tcv_map hb
    have kx := keys_valTy hx
    have ky := keys_valTy hy
    obtain ⟨h1, h2, h3⟩ := (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsa.1) kx ky).mp h
    have hd1 := same_symm hV n d hd he h1
    exact (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsb.1) ky kx).mpr ⟨hd1, h3, h2⟩
  | set _ _ _ _ =>
    obtain ⟨t, xs, rfl, -⟩ := tcv_set ha
    obtain ⟨t', ys, rfl, -⟩ := tcv_set hb
    exact (hS.set hn).mpr ((hS.set hn).mp h).symm
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure hb
    refine (hS.clo hn).mpr ⟨tcv_closure ha, fun vs hv => ?_⟩
    rw [tcv_params hO hb] at hv
    have hv := (hG vs).mp hv
    rcases same_apply hO hS hn h ha hG hv with h | ⟨m, x, y, hx, hy, h⟩
    · exact .inl fun m x => (h m x).symm
    · exact .inr ⟨m, y, x, hy, hx, same_symm hU (n - 1) x
        (tcva_apply (fun _ => tcva_eval_at hO hM _) ha hv hx)
        (tcva_apply (fun _ => tcva_eval_at hO hM _) hb hv hy) h⟩
termination_by _ _ n a => (n.toNat, sizeOf a)

omit hO hM hA hS in
theorem forall₂_tcv {R R' : Value → Value → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TCVA A P T a → TCVA A P T b → R a b → R' a b) →
    TCVLA A P Ts xs → TCVLA A P Ts ys → List.Forall₂ R xs ys → List.Forall₂ R' xs ys
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, ih, .cons ha ta, .cons hb tb, .cons h t =>
    .cons (ih _ (.head _) _ (.head _) _ ha hb h)
      (forall₂_tcv (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) ta tb t)

omit hA in
/-- Values that are the same as far as `n` applications tell are so as far as fewer tell. -/
theorem same_anti : ∀ {T : Ty} (_ : SameTyW False True A O P T) (n m : Int) (a : Value) {b : Value}, m ≤ n →
    TCVA A P T a → TCVA A P T b → S n a b → S m a b := by
  intro T hT n m a b hm ha hb h
  by_cases h0 : 0 < m
  case neg => exact hS.zero (by omega)
  have hn : 0 < n := by omega
  cases hT.step with
  | fo hT hTk =>
    exact (hS.fo h0 hT hTk (tcv_valTy ha) (tcv_valTy hb)).mpr
      ((hS.fo hn hT hTk (tcv_valTy ha) (tcv_valTy hb)).mp h)
  | @tuple Ts hTs =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    exact (hS.tuple h0).mpr (forall₂_tcv (fun T hT a hm' _ =>
      have := List.sizeOf_lt_of_mem hm'
      same_anti (hTs T hT) n m a hm) hx hy ((hS.tuple hn).mp h))
  | eq hp => exact hp.elim
  | bag hp => exact hp.elim
  | @adt s tps heq hTs =>
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
    obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
    obtain ⟨rfl, hl⟩ := (hS.adt hn heq hF).mp h
    rw [hF] at hG; cases hG
    exact (hS.adt h0 heq hF).mpr ⟨rfl, forall₂_tcv (fun T hT a hm' _ =>
      have := List.sizeOf_lt_of_mem hm'
      same_anti (hTs _ _ hF T hT) n m a hm) hx hy hl⟩
  | @map K V hK hKk _ _ _ hV =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, hsa⟩ := tcv_map ha
    obtain ⟨k', t', ys, e, rfl, hy, he, hsb⟩ := tcv_map hb
    have kx := keys_valTy hx
    have ky := keys_valTy hy
    obtain ⟨h1, h2, h3⟩ := (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsa.1) kx ky).mp h
    refine (hS.map h0 hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsa.1) kx ky).mpr ⟨same_anti hV n m d hm hd he h1, fun x hx' => ?_, fun y hy' => ?_⟩
    · have := sizeOf_lookupK (eqKey (entryKey x)) k t xs d
      exact same_anti hV n m _ hm (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he) (h2 x hx')
    · have := sizeOf_lookupK (eqKey (entryKey y)) k t xs d
      have h := same_symm hO hM hS hV n _ (tcva_lookupK _ hy he) (tcva_lookupK _ hx hd) (h3 y hy')
      exact same_symm hO hM hS hV m _ (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he)
        (same_anti hV n m _ hm (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he) h)
  | set _ _ _ hE =>
    obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set ha
    obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set hb
    obtain ⟨h1, h2⟩ := (hS.set hn).mp h
    refine (hS.set h0).mpr ⟨fun x hx' => ?_, fun y hy' => ?_⟩
    · obtain ⟨y, hy', h⟩ := h1 x hx'
      have := List.sizeOf_lt_of_mem hx'
      exact ⟨y, hy', same_anti hE n m x hm (hx x hx') (hy y hy') h⟩
    · obtain ⟨x, hx', h⟩ := h2 y hy'
      have := List.sizeOf_lt_of_mem hx'
      exact ⟨x, hx', same_symm hO hM hS hE m x (hx x hx') (hy y hy') (same_anti hE n m x hm
        (hx x hx') (hy y hy') (same_symm hO hM hS hE n y (hy y hy') (hx x hx') h))⟩
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    refine (hS.clo h0).mpr ⟨tcv_closure hb, fun vs hv => ?_⟩
    rw [tcv_params hO ha] at hv
    have hv := (hG vs).mp hv
    rcases same_apply hO hS hn h ha hG hv with h | ⟨k, x, y, hx, hy, h⟩
    · exact .inl h
    · exact .inr ⟨k, x, y, hx, hy, same_anti hU (n - 1) (m - 1) x (by omega)
        (tcva_apply (fun _ => tcva_eval_at hO hM _) ha hv hx)
        (tcva_apply (fun _ => tcva_eval_at hO hM _) hb hv hy) h⟩
termination_by _ _ n _ a => (n.toNat, sizeOf a)

omit hO hM hA hS in
/-- An element that one of finitely many is the same as, as far as any number of applications tells,
is the same as one of them as far as all tell. -/
theorem exists_uniform {R : Int → Value → Prop} {zs : List Value} (h : ∀ n, ∃ z ∈ zs, R n z)
    (ha : ∀ z ∈ zs, ∀ m n, m ≤ n → R n z → R m z) : ∃ z ∈ zs, ∀ n, R n z := by
  refine Classical.byContradiction fun hn => ?_
  have key : ∀ l : List Value, (∀ z ∈ l, z ∈ zs) → ∃ N, ∀ z ∈ l, ¬R N z := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨0, by simp⟩
    | cons z l ih =>
      intro hl
      obtain ⟨N, hN⟩ := ih fun z hz => hl z (.tail _ hz)
      obtain ⟨n, hz⟩ : ∃ n, ¬R n z := Classical.byContradiction fun h =>
        hn ⟨z, hl z (.head _), fun n => Classical.byContradiction fun h' => h ⟨n, h'⟩⟩
      refine ⟨max n N, fun w hw hR => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hz (ha _ (hl _ (.head _)) _ _ (by omega) hR)
      · exact hN w hw (ha _ (hl _ (.tail _ hw)) _ _ (by omega) hR)
  obtain ⟨N, hN⟩ := key zs fun _ h => h
  obtain ⟨z, hz, hR⟩ := h N
  exact hN z hz hR

set_option maxRecDepth 2000 in
omit hA in
/-- A value that is the same as a related one is related. -/
theorem trq_same : ∀ {T : Ty} (_ : SameTyW False True A O P T) (a b : Value) {c : Value},
    TRq (· = O) P (some (sameLeaf A O P S)) T a b → (∀ n, S n b c) → TCVA A P T b →
    TCVA A P T c → TRq (· = O) P (some (sameLeaf A O P S)) T a c := by
  intro T hT a b c h hs hb hc
  cases hT.step with
  | fo hT hTk =>
    have h1 := (hS.fo (n := 1) (by omega) hT hTk (tr_valTy_r h) (tcv_valTy hc)).mp (hs 1)
    exact .perm hT hTk (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT hTk).trans h1)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨_, h1, hy⟩ := tcv_tuple hb
    cases h1
    obtain ⟨zs, rfl, hz⟩ := tcv_tuple hc
    have hs := fun n (hn : 0 < n) => (hS.tuple hn).mp (hs n)
    exact .tuple (trlq_same (fun T hT a b hm _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs T hT) a b) hl hs hS.zero hy hz)
  | eq hp => exact hp.elim
  | bag hp => exact hp.elim
  | @adt s tps heq hTs =>
    obtain ⟨c', t, xs, ys, Fs, rfl, rfl, hF, hl, _⟩ := tr_adt_cases h
    obtain ⟨_, _, Gs, h1, hG, hy⟩ := tcv_adt hb
    cases h1
    rw [hF] at hG; cases hG
    obtain ⟨d, zs, Gs, rfl, hG, hz⟩ := tcv_adt hc
    have hz' := fun n (hn : 0 < n) => (hS.adt hn heq hF).mp (hs n)
    obtain rfl := (hz' 1 (by omega)).1
    rw [hF] at hG; cases hG
    refine .adt hF ?_ (by simp [heq]) rfl
    exact trlq_same (fun T hT a b hm _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs _ _ hF T hT) a b) hl (fun n hn => (hz' n hn).2) hS.zero hy hz
  | @map K V hK hKk hV hnf hA' hE =>
    obtain ⟨k, t, xs, d, ys, d', k', t', rfl, rfl⟩ : ∃ k t xs d ys d' k' t',
        a = .MapV k t xs d ∧ b = .MapV k' t' ys d' := by
      obtain ⟨_, _, _, _, rfl, -⟩ := tcv_map (trq_sameLeaf h).1
      obtain ⟨_, _, _, _, rfl, -⟩ := tcv_map (trq_sameLeaf h).2
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
    obtain ⟨_, _, _, _, e1, hX, hdd, -⟩ := tr_map_cls hK (FoKeys.mapK hKk) (fun h => hnf h.1) h
    cases e1
    obtain ⟨_, _, _, _, e1, hy, hd', hoky, hAy⟩ := tcva_map hb
    cases e1
    obtain ⟨k2, t2, zs, d2, rfl, hz, hd2, hokz, hAz⟩ := tcva_map hc
    obtain ⟨_, _, _, _, e1, _, _, hokx, htx⟩ := tcv_map (trq_sameLeaf h).1
    cases e1
    have ky := keys_valTy hy
    have kz := keys_valTy hz
    have uy := hA' _ _ _ _ hAy ky
    have hsd : ∀ n, S n d' d2 := fun n => by
      by_cases hn : 0 < n
      · exact ((hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hoky.1) ky kz).mp (hs n)).1
      · exact hS.zero (by omega)
    have hl : ∀ κ n, S n (lookupK κ ys d') (lookupK κ zs d2) := fun κ n => by
      by_cases hn : 0 < n
      · obtain ⟨h1, h2, h3⟩ := (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hoky.1) ky kz).mp (hs n)
        exact lookR_all h1 h2 (fun z hz' => same_symm hO hM hS hE n _
          (tcva_lookupK _ hz hd2) (tcva_lookupK _ hy hd') (h3 z hz')) κ
      · exact hS.zero (by omega)
    refine tr_map_lookup hK (FoKeys.key hKk) (hV.resolve_left id) (fun κ => trc_cls_le (hX κ) (uy κ)) (hA' _ _ _ _ hAz kz)
      (map_keys_valTy h).1 kz (fun κ => ?_) ?_ ⟨⟨hokx, hokz.1⟩, htx, hokz.2⟩
    · have := sizeOf_lookupK κ k' t' ys d'
      exact trq_same hE _ _ (lookupK_rel (hX κ) hdd) (hl κ) (tcva_lookupK _ hy hd') (tcva_lookupK _ hz hd2)
    · exact trq_same hE d d' hdd hsd hd' hd2
  | @set T0 _ hC0 _ hE =>
    obtain ⟨t, t', xs, ys, rfl, rfl, ⟨r1, r2⟩, hokx, -⟩ := tr_setRel h
    obtain ⟨_, _, e1, hy, -⟩ := tcv_set hb
    cases e1
    obtain ⟨t2, zs, rfl, hz, hokz⟩ := tcv_set hc
    have key : ∀ x y z, y ∈ ys → z ∈ zs → ERel (· = O) P (some (sameLeaf A O P S)) T0 x y →
        (∀ n, S n y z) → ERel (· = O) P (some (sameLeaf A O P S)) T0 x z := by
      intro x y z hy' hz' hr hs
      have := List.sizeOf_lt_of_mem hy'
      rcases hr.2.2 with h | h
      · exact erel_of_tr (trq_same hE x y h hs (hy y hy') (hz z hz'))
      · have h' := trq_same hE y y (tcv_tr (hy y hy')) hs (hy y hy') (hz z hz')
        exact ⟨hr.1, tcv_valTy (hz z hz'), .inr ⟨h.1.trans (tr_cf h' hC0 (.inl (cfV_of_noClo h.2.2))),
          h.2.1, (tr_contains_function h').symm.trans h.2.2⟩⟩
    refine setRel_tr hC0 ⟨fun x hx => ?_, fun z hz' => ?_⟩ ⟨hokx, hokz⟩
    · obtain ⟨y, hy', hr⟩ := r1 x hx
      obtain ⟨z, hz', hs'⟩ := exists_uniform (R := fun n z => S n y z) (zs := zs) (fun n => by
        by_cases hn : 0 < n
        · exact ((hS.set hn).mp (hs n)).1 y hy'
        · obtain ⟨z, hz', -⟩ := ((hS.set (n := 1) (by omega)).mp (hs 1)).1 y hy'
          exact ⟨z, hz', hS.zero (by omega)⟩)
        fun z hz' m n hm => same_anti hO hM hS hE n m y hm (hy y hy') (hz z hz')
      exact ⟨z, hz', key x y z hy' hz' hr hs'⟩
    · obtain ⟨y, hy', hs'⟩ := exists_uniform (R := fun n y => S n z y) (zs := ys) (fun n => by
        by_cases hn : 0 < n
        · exact ((hS.set hn).mp (hs n)).2 z hz'
        · obtain ⟨y, hy', -⟩ := ((hS.set (n := 1) (by omega)).mp (hs 1)).2 z hz'
          exact ⟨y, hy', hS.zero (by omega)⟩)
        fun y hy' m n hm => same_anti hO hM hS hE n m z hm (hz z hz') (hy y hy')
      obtain ⟨x, hx, hr⟩ := r2 y hy'
      exact ⟨x, hx, key x y z hy' hz' hr fun n =>
        same_symm hO hM hS hE n z (hz z hz') (hy y hy') (hs' n)⟩
  | fn hG hU =>
    exact .comp (hs := trivial) h ⟨hs, hb, hc, hG, hU⟩ (tcv_closure (trq_sameLeaf h).1)
      (tcv_closure hc)
termination_by _ _ _ b => sizeOf b

/-- Closures that are the same give related results at related arguments. -/
theorem sameLeaf_ok : LeafOk (· = O) P (some (sameLeaf A O P S)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps (Ws := (· = O)) (by rintro _ rfl; exact ⟨hO, hM, inferInstance⟩), ?_⟩
  rintro Ts U b c hbc xs ys hxy hy W hW n r hr
  cases hW
  obtain ⟨hs, hb, hc, hG, hU⟩ := hbc
  have hy := leafAsksL_ask.1 hy
  have hn : ∀ n, 0 < n → ∃ m y, apply O P true m c ys = .Ok y ∧ S (n - 1) r y := fun n hn => by
    rcases same_apply hO hS hn (hs n) hb hG hy with h | ⟨m, x, y, hx, hy, h⟩
    · exact absurd hr (h _ _).1
    · rw [hA.unique hr hx]; exact ⟨m, y, hy, h⟩
  obtain ⟨N, r', hr', -⟩ := hn 1 (by omega)
  refine ⟨N, r', fun m hm => hA _ _ hm _ _ _ hr', fun a ha => ?_⟩
  refine trq_same hO hM hS hU _ _ ha (fun n => ?_) (tcva_apply (fun _ => tcva_eval_at hO hM _) hb hy hr)
    (tcva_apply (fun _ => tcva_eval_at hO hM _) hc hy hr')
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, y, hy, h⟩ := hn (n + 1) (by omega)
    rw [hA.unique hr' hy]
    simpa using h
  · exact hS.zero (by omega)

omit hA in
/-- Closures that are the same are so both ways. -/
theorem sameLeaf_sym : LeafSym P (sameLeaf A O P S) :=
  ⟨fun ⟨hs, hb, hc, hG, hU⟩ =>
    ⟨fun n => same_symm hO hM hS (.of_step (.fn hG hU)) n _ hb hc (hs n), hc, hb, hG, hU⟩, fun h => h.2.1.weak⟩

omit hO hM hA hS [EvalAdmits A P] [CollsOk A O P] in
theorem asksL {l : Leaf} [Takes A P l] : ∀ {Ts : List Ty} {vs : List Value}, TCVLA A P Ts vs →
    List.Forall₂ (leafAsks l) Ts vs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (Takes.asks h) (asksL t)

omit hA hS in
/-- Applications of related values to related arguments. -/
theorem trq_apply {l : Leaf} [Takes A P l] (hl : LeafOk (· = O) P l) (hAs : AsmAt (· = O) O O P l) {Ts : List Ty} {U : Ty}
    {f g : Value} (hfg : TRq (· = O) P l (.FunctionType Ts U) f g) {xs ys : List Value}
    (hxy : TRLq (· = O) P l Ts xs ys) (hx : List.Forall₂ (leafAsks l) Ts xs)
    (hy : List.Forall₂ (leafAsks l) Ts ys) (n : Int) :
    ER (TRq (· = O) P l U) (apply O P true n f xs) (fun m => apply O P true m g ys) :=
  tr_apply_leaf (Ws := (· = O)) rfl (fun _ => id) (fun _ => tr_congr_leaf (Ws := (· = O)) rfl hO hM hl hAs _)
    hl hfg hxy hx hy

omit hA hS in
theorem eqResp_all (n : Int) : EqResp O P n :=
  eqResp_of hO fun _ => tr_congr_unguarded hO hM _ _ (Nat.le_refl _)

/-- The leaf relation that relates no closures, and asks that values are those of `TCVA A`. -/
abbrev selfLeaf (A : Ask) (P : Program) : LeafRel := askLeaf A P fun _ _ _ _ => False

omit hA hS in
theorem selfLeaf_ok : LeafOk (· = O) P (some (selfLeaf A P)) := fun L hL => by
  cases hL
  exact ⟨trivial, askLeaf_keeps (Ws := (· = O)) (by rintro _ rfl; exact ⟨hO, hM, inferInstance⟩),
    fun _ _ _ _ h => h.elim⟩

omit hO hM hA hS [EvalAdmits A P] [DataFree A] [CollsOk A O P] in
theorem symmAt_self {Ws : Oracle → Prop} : SymmAt Ws P (some (selfLeaf A P)) := fun L hL => by
  cases hL
  exact ⟨fun _ _ _ _ _ _ _ h => h.elim, fun h => absurd trivial h⟩

instance : LeafSym P (selfLeaf A P) := ⟨fun h => h.elim, fun h => h.elim⟩

omit hO hM hA in
theorem same_of_ce_aux {pos st : Prop} (k : Nat) : ∀ {T : Ty} (_ : SameTyW pos st A O P T) (_ : CmpP P T) (n : Int)
    (a b : Value), sizeOf a + sizeOf b < k → TCVA A P T a → TCVA A P T b → CE a b → S n a b := by
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ k ih =>
  intro T hT hC n a b hk ha hb h
  have hC := hC.step
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  obtain ⟨h, ca, cb⟩ := h
  have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b ∈ ys, TCVA A P T a →
      TCVA A P T b → CE a b → S n a b) → TCVLA A P Ts xs → TCVLA A P Ts ys →
      any_contains_function xs = false → any_contains_function ys = false →
      canonDs xs = canonDs ys → List.Forall₂ (S n) xs ys := by
    intro Ts xs ys ih hx hy cx cy hc
    induction Ts generalizing xs ys with
    | nil => cases hx; cases hy; exact .nil
    | cons T Ts IH =>
      cases hx with | cons ha ta =>
      cases hy with | cons hb tb =>
      simp only [any_contains_function, Bool.or_eq_false_iff] at cx cy
      simp only [canonDs, List.cons.injEq] at hc
      exact .cons (ih _ (.head _) _ (.head _) _ (.head _) ha hb ⟨hc.1, cx.1, cy.1⟩)
        (IH _ _ (fun T hT a hm b hm' => ih T (.tail _ hT) a (.tail _ hm) b (.tail _ hm')) ta tb cx.2 cy.2 hc.2)
  cases hT.step with
  | fo hT hTk => exact (hS.fo hn hT hTk (tcv_valTy ha) (tcv_valTy hb)).mpr h
  | @tuple Ts hTs =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    simp only [contains_function] at ca cb
    simp only [canonD, Value.TupleV.injEq] at h
    exact (hS.tuple hn).mpr (hl Ts xs ys (fun T hT a hm b hm' =>
      have := List.sizeOf_lt_of_mem hm
      have := List.sizeOf_lt_of_mem hm'
      ih (hTs T hT) (hC T hT) n a b (by simp at hk; omega)) hx hy ca cb h)
  | eq _ heq _ => rw [hC.1] at heq; cases heq
  | bag => exact hC.elim
  | @adt s tps heq hTs =>
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
    obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
    simp only [contains_function] at ca cb
    simp only [canonD, Value.ADTV.injEq] at h
    obtain ⟨rfl, -, h⟩ := h
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, hl _ xs ys (fun T hT a hm b hm' =>
      have := List.sizeOf_lt_of_mem hm
      have := List.sizeOf_lt_of_mem hm'
      ih (hTs _ _ hF T hT) (hC.2 _ _ hF T hT) n a b (by simp at hk; omega)) hx hy ca cb h⟩
  | @map K V hK hKk _ _ _ hV =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, hsa⟩ := tcv_map ha
    obtain ⟨k', t', ys, e, rfl, hy, he, hsb⟩ := tcv_map hb
    simp only [contains_function, Bool.or_eq_false_iff] at ca cb
    obtain ⟨h1, h2⟩ := canonD_map_iff.mp h
    have cl : ∀ κ, CE (lookupK κ xs d) (lookupK κ ys e) := fun κ =>
      ⟨h2 κ, lookupK_no_closure ca.1 ca.2, lookupK_no_closure cb.1 cb.2⟩
    have key : ∀ κ, S n (lookupK κ xs d) (lookupK κ ys e) := fun κ =>
      have := sizeOf_lookupK κ k t xs d
      have := sizeOf_lookupK κ k' t' ys e
      ih hV hC.2.2 n _ _ (by omega) (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he) (cl κ)
    have key' : ∀ κ, S n (lookupK κ ys e) (lookupK κ xs d) := fun κ =>
      have := sizeOf_lookupK κ k t xs d
      have := sizeOf_lookupK κ k' t' ys e
      ih hV hC.2.2 n _ _ (by omega) (tcva_lookupK _ hy he) (tcva_lookupK _ hx hd)
        ⟨(cl κ).1.symm, (cl κ).2.2, (cl κ).2.1⟩
    exact (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsa.1) (keys_valTy hx) (keys_valTy hy)).mpr
      ⟨ih hV hC.2.2 n d e (by simp at hk; omega) hd he ⟨h1, ca.2, cb.2⟩, fun _ _ => key _, fun _ _ => key' _⟩
  | set _ _ _ hE =>
    obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set ha
    obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set hb
    simp only [contains_function] at ca cb
    have hc : ∀ {l : List Value}, any_contains_function l = false → ∀ x ∈ l,
        contains_function x = false := fun h x hx => by
      cases hx' : contains_function x with
      | false => rfl
      | true => rw [any_contains_function_iff.mpr ⟨x, hx, hx'⟩] at h; cases h
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
    refine (hS.set hn).mpr ⟨fun x hx' => ?_, fun y hy' => ?_⟩
    · obtain ⟨y, hy', h⟩ := h1 x hx'
      have := List.sizeOf_lt_of_mem hx'
      have := List.sizeOf_lt_of_mem hy'
      exact ⟨y, hy', ih hE hC n x y (by simp at hk; omega) (hx x hx') (hy y hy') ⟨h.symm, hc ca x hx', hc cb y hy'⟩⟩
    · obtain ⟨x, hx', h⟩ := h2 y hy'
      have := List.sizeOf_lt_of_mem hx'
      have := List.sizeOf_lt_of_mem hy'
      exact ⟨x, hx', ih hE hC n y x (by simp at hk; omega) (hy y hy') (hx x hx') ⟨h.symm, hc cb y hy', hc ca x hx'⟩⟩
  | fn _ _ =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    simp [contains_function] at ca

omit hO hM hA in
/-- Values without closures that the equality finds the same are the same. -/
theorem same_of_ce {pos st : Prop} {T : Ty} (hT : SameTyW pos st A O P T) (hC : CmpP P T) (n : Int)
    (a b : Value) (ha : TCVA A P T a) (hb : TCVA A P T b) (h : CE a b) : S n a b :=
  same_of_ce_aux hS _ hT hC n a b (Nat.lt_succ_self _) ha hb h

set_option maxRecDepth 2000 in
theorem same_of_trq_aux {pos st : Prop} {l : Leaf} [Takes A P l] (hl : LeafOk (· = O) P l)
    (hAs : AsmAt (· = O) O O P l) (hsy : st → SymmAt (· = O) P l) (N : Nat) : ∀ (k : Nat) {T : Ty} (_ : SameTyW pos st A O P T) (n : Int) (a b : Value),
    n.toNat ≤ N → sizeOf a + sizeOf b < k → TCVA A P T a → TCVA A P T b → TRq (· = O) P l T a b → TRq (· = O) P l T b a → S n a b := by
  induction N with
  | zero => intro _ _ _ n _ _ hN; intros; exact hS.zero (by omega)
  | succ N ihN =>
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ k ih =>
  intro T hT n a b hN hk ha hb h h'
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT hTk => exact (hS.fo hn hT hTk (tr_valTy h) (tr_valTy_r h)).mpr (tr_fo h hT hTk)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := tr_tuple_cases h
    obtain ⟨_, _, e1, e2, hyx⟩ := tr_tuple_cases h'
    cases e1; cases e2
    obtain ⟨_, e1, hx⟩ := tcv_tuple ha
    obtain ⟨_, e2, hy⟩ := tcv_tuple hb
    cases e1; cases e2
    exact (hS.tuple hn).mpr (forall₂_of_trq (fun T hT a hm b hm' ha hb =>
      have := List.sizeOf_lt_of_mem hm
      have := List.sizeOf_lt_of_mem hm'
      ih (hTs T hT) n a b hN (by simp at hk; omega) ha hb) hx hy hxy hyx)
  | @adt s tps heq hTs =>
    obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, hxy, _⟩ := tr_adt_cases h
    obtain ⟨_, _, _, _, Gs, e1, e2, hG, hyx, _⟩ := tr_adt_cases h'
    cases e1; cases e2
    rw [hF] at hG; cases hG
    obtain ⟨_, _, _, e1, hG, hx⟩ := tcv_adt ha
    cases e1
    rw [hF] at hG; cases hG
    obtain ⟨_, _, _, e2, hG, hy⟩ := tcv_adt hb
    cases e2
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_of_trq (fun T hT a hm b hm' ha hb =>
      have := List.sizeOf_lt_of_mem hm
      have := List.sizeOf_lt_of_mem hm'
      ih (hTs _ _ hF T hT) n a b hN (by simp at hk; omega) ha hb) hx hy hxy hyx⟩
  | @eq s tps _ heq hr =>
    obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, hxy, hev⟩ := tr_adt_cases h
    obtain ⟨_, _, _, e1, hG, hx⟩ := tcv_adt ha
    cases e1
    rw [hF] at hG; cases hG
    obtain ⟨m, hm⟩ := hr _ ha
    obtain ⟨f, hf⟩ := sort_equality_of_sortEq hF heq
    obtain ⟨N, hN⟩ := eqResp_all hO hM m hf rfl hF (tcvl_tr (l := l) hx) (hev heq) hF hxy (hev heq) _ hm
    exact (hS.eq hn heq hF).mpr ⟨N, hN N (Int.le_refl _)⟩
  | @map K V hK hKk _ hnf _ hE =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, hsa⟩ := tcv_map ha
    obtain ⟨k', t', ys, e, rfl, hX, hdd, -⟩ := tr_map_cls hK (FoKeys.mapK hKk) (fun h => hnf h.1) h
    obtain ⟨_, _, _, _, e1, hY, hdd', -⟩ := tr_map_cls hK (FoKeys.mapK hKk) (fun h => hnf h.1) h'
    cases e1
    obtain ⟨_, _, _, _, e1, hy, he, -⟩ := tcv_map hb
    cases e1
    have key : ∀ κ, S n (lookupK κ xs d) (lookupK κ ys e) := fun κ =>
      have := sizeOf_lookupK κ k t xs d
      have := sizeOf_lookupK κ k' t' ys e
      ih hE n _ _ hN (by omega) (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he)
        (lookupK_rel (hX κ) hdd) (lookupK_rel (hY κ) hdd')
    have key' : ∀ κ, S n (lookupK κ ys e) (lookupK κ xs d) := fun κ =>
      have := sizeOf_lookupK κ k t xs d
      have := sizeOf_lookupK κ k' t' ys e
      ih hE n _ _ hN (by omega) (tcva_lookupK _ hy he) (tcva_lookupK _ hx hd)
        (lookupK_rel (hY κ) hdd') (lookupK_rel (hX κ) hdd)
    exact (hS.map hn hK (FoKeys.mapK hKk) (FoKeys.keysInf hKk hsa.1) (keys_valTy hx) (keys_valTy hy)).mpr
      ⟨ih hE n d e hN (by simp at hk; omega) hd he hdd hdd', fun _ _ => key _, fun _ _ => key' _⟩
  | @set T0 hst hC _ hE =>
    obtain ⟨t, t', xs, ys, rfl, rfl, ⟨r1, r2⟩, -⟩ := tr_setRel h
    obtain ⟨_, _, e1, hx, -⟩ := tcv_set ha
    cases e1
    obtain ⟨_, _, e1, hy, -⟩ := tcv_set hb
    cases e1
    have key : ∀ x y, x ∈ xs → y ∈ ys → ERel (· = O) P l T0 x y → S n x y ∧ S n y x :=
      fun x y hx' hy' hr => by
      have := List.sizeOf_lt_of_mem hx'
      have := List.sizeOf_lt_of_mem hy'
      rcases hr.2.2 with h | h
      · have h' := trq_symm_of h (hsy hst)
        exact ⟨ih hE n x y hN (by simp at hk; omega) (hx x hx') (hy y hy') h h',
          ih hE n y x hN (by simp at hk; omega) (hy y hy') (hx x hx') h' h⟩
      · exact ⟨same_of_ce hS hE hC n x y (hx x hx') (hy y hy') h,
          same_of_ce hS hE hC n y x (hy y hy') (hx x hx') ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    refine (hS.set hn).mpr ⟨fun x hx' => ?_, fun y hy' => ?_⟩
    · obtain ⟨y, hy', hr⟩ := r1 x hx'
      exact ⟨y, hy', (key x y hx' hy' hr).1⟩
    · obtain ⟨x, hx', hr⟩ := r2 y hy'
      exact ⟨x, hx', (key x y hx' hy' hr).2⟩
  | bag _ hB hBk =>
    obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag ha
    obtain ⟨t', ys, rfl, hy, -⟩ := tcv_bag hb
    exact hS.bag hn hB hBk (fun x k hm => tcv_valTy (hx x k hm)) (fun y k hm => tcv_valTy (hy y k hm))
      (rb_mono (fun _ _ h => tr_fo h hB hBk) (tr_bag_entries h))
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    refine (hS.clo hn).mpr ⟨tcv_closure hb, fun vs hv => ?_⟩
    rw [tcv_params hO ha] at hv
    have hv := (hG vs).mp hv
    have hr := tcvl_tr (Ws := (· = O)) (l := l) hv
    have has := asksL (l := l) hv
    by_cases hx : ∃ m x, apply O P true m (.ClosureV ps bd e) vs = .Ok x
    · obtain ⟨m, x, hx⟩ := hx
      obtain ⟨N, y, hxy, hN⟩ := trq_apply (A := A) hO hM hl hAs h hr has has m x hx
      have hy := hN N (Int.le_refl _)
      obtain ⟨N', x', hyx, hN'⟩ := trq_apply (A := A) hO hM hl hAs h' hr has has N y hy
      rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
      exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
        ihN _ hU (n - 1) x y (by omega) (Nat.lt_succ_self _) (tcva_apply (fun _ => tcva_eval_at hO hM _) ha hv hx)
          (tcva_apply (fun _ => tcva_eval_at hO hM _) hb hv hy) hxy hyx⟩
    · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
      obtain ⟨N', x', -, hN'⟩ := trq_apply (A := A) hO hM hl hAs h' hr has has m x hy
      exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩

/-- Values related both ways are the same, those of sets where the relation is symmetric. -/
theorem same_of_trq {pos st : Prop} {l : Leaf} [Takes A P l] (hl : LeafOk (· = O) P l)
    (hAs : AsmAt (· = O) O O P l) (hsy : st → SymmAt (· = O) P l) {T : Ty} (hT : SameTyW pos st A O P T) (n : Int) (a b : Value)
    (ha : TCVA A P T a) (hb : TCVA A P T b) (h : TRq (· = O) P l T a b)
    (h' : TRq (· = O) P l T b a) : S n a b :=
  same_of_trq_aux hO hM hA hS hl hAs hsy _ _ hT n a b (Nat.le_refl _) (Nat.lt_succ_self _) ha hb h h'

/-- A type-checked closure takes related arguments to results that are the same: at both, it has no
value, or it has one at both and these are the same. -/
theorem same_results_of {pos st : Prop} {l : Leaf} [Takes A P l] (hl : LeafOk (· = O) P l)
    (hAs : AsmAt (· = O) O O P l) (hsy : st → SymmAt (· = O) P l) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCVA A P (.FunctionType Ts U) f) (hU : SameTyW pos st A O P U) {vs ws : List Value}
    (hv : TCVLA A P Ts vs) (hw : TCVLA A P Ts ws) (h : TRLq (· = O) P l Ts vs ws)
    (h' : TRLq (· = O) P l Ts ws vs) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  have hr := tcv_tr (Ws := (· = O)) (l := l) hf
  have av := asksL (l := l) hv
  have aw := asksL (l := l) hw
  by_cases hx : ∃ m x, apply O P true m f vs = .Ok x
  · obtain ⟨m, x, hx⟩ := hx
    obtain ⟨N, y, hxy, hN⟩ := trq_apply (A := A) hO hM hl hAs hr h av aw m x hx
    obtain ⟨N', x', hyx, hN'⟩ := trq_apply (A := A) hO hM hl hAs hr h' aw av N y (hN N (Int.le_refl _))
    rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
    exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
      fun n => same_of_trq hO hM hA hS hl hAs hsy hU n x y (tcva_apply (fun _ => tcva_eval_at hO hM _) hf hv hx)
        (tcva_apply (fun _ => tcva_eval_at hO hM _) hf hw (hN N (Int.le_refl _))) hxy hyx⟩
  · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
    obtain ⟨N', x', -, hN'⟩ := trq_apply (A := A) hO hM hl hAs hr h' aw av m x hy
    exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩

/-- A type-checked closure takes arguments that are the same to results that are the same: at both,
it has no value, or it has one at both and these are the same. -/
theorem same_results (hAs : AsmAlike O P) (hq : AskOf A O P) {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    (hTs : ∀ T ∈ Ts, SameTyW False True A O P T) (hU : SameTyW True False A O P U) {vs ws : List Value}
    (hv : TCVLA A P Ts vs) (hw : TCVLA A P Ts ws) (h : ∀ n, 0 < n → List.Forall₂ (S n) vs ws) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y :=
  same_results_of hO hM hA hS (sameLeaf_ok hO hM hA hS)
    (hAs inferInstance (sameLeaf_sym hO hM hS) rfl (sameLeaf_ok hO hM hA hS) hq) False.elim hf hU hv hw
    (trlq_same (fun T hT a b _ _ => trq_same hO hM hS (hTs T hT) a b) (tcvl_tr hv) h hS.zero hv hw)
    (trlq_same (fun T hT a b _ _ => trq_same hO hM hS (hTs T hT) a b) (tcvl_tr hw)
      (fun n hn => forall₂_symm (fun T hT a _ _ => same_symm hO hM hS (hTs T hT) n a) hv hw (h n hn))
      hS.zero hw hv)

/-- `same_results` where the parameters are of first-order types: the results may be sets that hold
functions too. -/
theorem same_results_fo (hAs : AsmAlike O P) (hq : AskOf A O P) {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    (hTs : ∀ T ∈ Ts, FoTy P T ∧ FoKeys P T) (hU : SameTyW True True A O P U) {vs ws : List Value}
    (hv : TCVLA A P Ts vs) (hw : TCVLA A P Ts ws) (h : ∀ n, 0 < n → List.Forall₂ (S n) vs ws) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  have key : ∀ {Ts : List Ty} {vs ws : List Value}, (∀ T ∈ Ts, FoTy P T ∧ FoKeys P T) → TCVLA A P Ts vs →
      TCVLA A P Ts ws → List.Forall₂ (S 1) vs ws →
        TRLq (· = O) P (some (selfLeaf A P)) Ts vs ws ∧ TRLq (· = O) P (some (selfLeaf A P)) Ts ws vs := by
    intro Ts
    induction Ts with
    | nil => intro vs ws _ hv hw _; cases hv; cases hw; exact ⟨.nil, .nil⟩
    | cons T Ts ih =>
      intro vs ws hT hv hw h
      cases hv with | cons hv tv =>
      cases hw with | cons hw tw =>
      cases h with | cons h t =>
      obtain ⟨hF, hFk⟩ := hT T (.head _)
      have hc := (hS.fo (by omega) hF hFk (tcv_valTy hv) (tcv_valTy hw)).mp h
      have ih := ih (fun T hm => hT T (.tail _ hm)) tv tw t
      exact ⟨.cons (.perm hF hFk (tcv_valTy hv) (tcv_valTy hw) hc) ih.1,
        .cons (.perm hF hFk (tcv_valTy hw) (tcv_valTy hv) hc.symm) ih.2⟩
  have := key hTs hv hw (h 1 (by omega))
  exact same_results_of hO hM hA hS (selfLeaf_ok hO hM) (hAs inferInstance inferInstance rfl (selfLeaf_ok hO hM) hq)
    (fun _ => symmAt_self) hf hU hv hw this.1 this.2

end
end Inox.Joined
