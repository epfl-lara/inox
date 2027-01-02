/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassTold
public import Inox.Joined.CodedLow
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
# Values of the kinds of `ckT` that are lowered to equal values are of one class

`ck_csame` for the kinds and types of `ckT`, which also has datatypes and tuples that hold values of types of
`ToldTy`: these are the same where they are lowered to one value (`low_eq`), whatever the equality of their sort.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The constructor of values of a type of `ckTSort` that a kind reads, with the kinds and the types
of its fields. -/
theorem ckTSort_ctor {P : Program} {G : Id → Bool} {Fn : LK → Ty → Bool} {D DT : Id → Id → List Ty → Bool}
    {Td : Ty → Bool} {K : Id → List Ty → Option (Id × List LK)} {i s : Id} {tps : List Ty}
    (h : ckTSort P G Fn D DT Td K i s tps = true) {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∃ ks, K c tps = some (i, ks) ∧
      ckTs (pCs P) (pSs P) G Fn D DT Td ks (erase_all Fs) = true := by
  simp only [ckTSort, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨c0, fs, hlk⟩ : ∃ c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) := by
    unfold ctorTys at hF
    split at hF
    · next _ s1 fs _ _ _ _ h1 _ =>
      split at hF
      · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, _, h.1 ▸ h1⟩
      · cases hF
    · cases hF
  obtain ⟨hm, s1, fs1, he⟩ := Inox.Simplified.lookup_ctor_mem hlk
  cases he
  have h := h.2 _ hm
  simp only [bne_self_eq_false, Bool.false_or, hF] at h
  split at h
  · next i' ks Fs' hk hF' =>
    cases hF'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h'⟩ := h
    exact ⟨_, hk, h'⟩
  · cases h

theorem ckTSort_noEq {P : Program} {G : Id → Bool} {Fn : LK → Ty → Bool} {D DT : Id → Id → List Ty → Bool}
    {Td : Ty → Bool} {K : Id → List Ty → Option (Id × List LK)} {i s : Id} {tps : List Ty}
    (h : ckTSort P G Fn D DT Td K i s tps = true) : sortEq (pSs P) s = false := by
  simp only [ckTSort, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem ckTs_forall {cs : List Constructor} {ss : List ADTSort} {G : Id → Bool} {Fn : LK → Ty → Bool}
    {D DT : Id → Id → List Ty → Bool} {Td : Ty → Bool} : ∀ {ks : List LK} {Ts : List Ty},
      ckTs cs ss G Fn D DT Td ks Ts = true → List.Forall₂ (fun k T => ckT cs ss G Fn D DT Td k T = true) ks Ts
  | [], [], _ => .nil
  | k :: ks, T :: Ts, h => by
    simp only [ckTs, Bool.and_eq_true] at h; exact .cons h.1 (ckTs_forall h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [ckTs] at h

section
variable {O : Oracle} {P : Program} {br : ByResults} {G : Id → Bool}
  {Fn : LK → Ty → Bool} {D DT : Id → Id → List Ty → Bool} {Td : Ty → Bool} {K : CMap} {C : Codes} {CT CT' : DCodes}
  (hD : ∀ i s tps, D i s tps = true → ckSort P G Fn D K.kinds i s tps = true)
  (hDT : ∀ i s tps, DT i s tps = true → ckTSort P G Fn D DT Td K.kinds i s tps = true)
  (hTd : ∀ T, Td T = true → ToldTy P T)

include hD hDT hTd in
/-- Values of a kind and a type of `ckT` that are lowered to equal values are of one class, where
function values are. -/
theorem ckT_csame [KeepsAdmitted O P] (hO : O.Sound) (hr : C.Plain)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hKF : KindsFn K.kinds)
    (hG : FoCtors G K.kinds)
    (hFn : ∀ {k Ts U x y a b}, Fn k (.FunctionType Ts U) = true → CVal O P (.FunctionType Ts U) x →
      CVal O P (.FunctionType Ts U) y → VK K C k x a CT → VK K C k y b CT' → canonD a = canonD b →
        CSame O P (.FunctionType Ts U) x y) :
    ∀ (n : Nat) {k : LK} {U : Ty} {x y a b : Value}, sizeOf x < n →
      ckT (pCs P) (pSs P) G Fn D DT Td k U = true → CVal O P U x → CVal O P U y → VK K C k x a CT →
      VK K C k y b CT' → canonD a = canonD b → CSame O P U x y := by
  intro n
  induction n with
  | zero => intro k U x y a b h; omega
  | succ n ih =>
    have hl : ∀ {ks : List LK} {Us : List Ty} {xs ys as bs : List Value}, (∀ x ∈ xs, sizeOf x < n) →
        ckTs (pCs P) (pSs P) G Fn D DT Td ks Us = true → CVals O P Us xs → CVals O P Us ys →
        VKs K C ks xs as CT → VKs K C ks ys bs CT' → canonDs as = canonDs bs →
        RelTs (CSame O P) Us xs ys := by
      intro ks
      induction ks with
      | nil =>
        intro Us xs ys as bs _ hk tx ty _ _ _
        cases Us with
        | nil => cases tx.1; cases ty.1; trivial
        | cons => simp [ckTs] at hk
      | cons k ks ihs =>
        intro Us xs ys as bs hs hk tx ty h1 h2 hc
        cases Us with
        | nil => simp [ckTs] at hk
        | cons U Us =>
        cases xs with | nil => cases tx.1 | cons x xs =>
        cases ys with | nil => cases ty.1 | cons y ys =>
        obtain ⟨tx, tx'⟩ := vals_cons tx
        obtain ⟨ty, ty'⟩ := vals_cons ty
        cases as <;> simp only [VKs] at h1
        cases bs <;> simp only [VKs] at h2
        simp only [ckTs, Bool.and_eq_true] at hk
        simp only [canonDs, List.cons.injEq] at hc
        exact ⟨ih (hs _ (.head _)) hk.1 tx ty h1.1 h2.1 hc.1,
          ihs (fun v hv => hs v (.tail _ hv)) hk.2 tx' ty' h1.2 h2.2 hc.2⟩
    intro k U x y a b hs hk tx ty h1 h2 hc
    unfold ckT at hk
    split at hk
    · obtain ⟨xs, rfl, tl⟩ := val_tuple tx
      obtain ⟨ys, rfl, tl'⟩ := val_tuple ty
      cases a <;> simp only [VK] at h1
      cases b <;> simp only [VK] at h2
      simp only [canonD, Value.TupleV.injEq] at hc
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact csame_tuple (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hk tl tl' h1 h2 hc)
    · next i s tps =>
      simp only [Bool.or_eq_true] at hk
      rcases hk with (hk | hk) | hk
      · obtain ⟨c, xs, Fs, rfl, hF, tx', hfo⟩ := val_adt tx
        obtain ⟨d, ys, Fs', rfl, hF', ty', -⟩ := val_adt ty
        obtain ⟨c', _, _, ks, as, rfl, hc1, hk1, r1⟩ := vk_adt_iff.mp h1
        obtain ⟨d', _, _, ks', bs, rfl, hd1, hk2, r2⟩ := vk_adt_iff.mp h2
        rw [hr] at r1 r2
        simp only [canonD, Value.ADTV.injEq] at hc
        obtain ⟨rfl, -, hc⟩ := hc
        cases hK _ _ _ _ _ hc1 hd1
        rw [hF] at hF'; cases hF'
        have hsc := hDT _ _ _ hk
        obtain ⟨_, hk3, hks⟩ := ckTSort_ctor hsc hF
        obtain rfl := hKF hk1 hk3
        obtain rfl := hKF hk2 hk3
        rw [hk1] at hk2 hk3; cases hk2; cases hk3
        simp only [Value.ADTV.sizeOf_spec] at hs
        exact csame_adt hF (ckTSort_noEq hsc) hfo
          (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hks tx' ty' r1 r2 hc)
      · obtain rfl := low_eq hK (hTd _ hk) tx.1 ty.1 ((vk_own hr).mp h1) ((vk_own hr).mp h2) hc
        exact .step ⟨tx.selfT, tx.selfT, .inl (.tr _ leafOks_self (tcv_tr tx.1) (tcv_tr tx.1))⟩
      · exact ck_csame hD hO hr hK hKF hG hFn _ (Nat.lt_succ_self _) hk tx ty h1 h2 hc
    · exact ck_csame hD hO hr hK hKF hG hFn _ (Nat.lt_succ_self _) hk tx ty h1 h2 hc

/-- Values position by position, lowered at any kinds, hold the codes of their function values where
those of smaller values do. -/
theorem codedL_of {cd : Ty → Value → Int} {dt : Ty → Prop} {n : Nat} {A : LK → Ty → Prop}
    (ih : ∀ {k T x a}, sizeOf x < n → A k T → TCV O P T x → Own.VK K (codesT O P cd) k x a CT →
      Coded O P cd K CT dt T x a) :
    ∀ {Ts : List Ty} {ks : List LK} {xs as : List Value}, (∀ x ∈ xs, sizeOf x < n) →
      List.Forall₂ A ks Ts → TCVL O P Ts xs → Own.VKs K (codesT O P cd) ks xs as CT →
      CodedL O P cd K CT dt Ts xs as
  | _, _, _, as, _, .nil, .nil, h => by cases as <;> simp only [Own.VKs] at h; exact .nil
  | _, _, _, as, hs, .cons hA hAs, .cons tx txs, h => by
    cases as <;> simp only [Own.VKs] at h
    exact .cons (ih (hs _ (.head _)) hA tx h.1)
      (codedL_of ih (fun v hv => hs v (.tail _ hv)) hAs txs h.2)

end

end Inox.Joined
