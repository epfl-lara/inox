module

public import Inox.ArgVals
public import Inox.Joined.TypeBase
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
# The oracle's operations on collections keep any relation that its equality respects

Given a relation `R` of values that the oracle's equality respects (`HVr`, eventually the same
results on related values) and that keeps `contains_function`, the comparisons of lists, sets, bags and
maps (`values_eq`, `set_contains`, `subset`, `bag_get`, `sub_bag`, `map_get`, `same_entries`)
give related collections (lists related element by element, `RL`, `RB`, `RM`) eventually the same
results, and the operations that build them (`set_insert(_all)`, `set_filter`,
`bag_remove/set/merge/add_all`, `map_remove/put/without/take`) give related results.

These are the relators of collections: a relation of values that respects the oracle's equality
gets these lemmas for free, whatever type it follows (`TR` instantiates them, `Joined/LamTROracle.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- A result `r` that is a value has eventually a related value in `g`. -/
def ER {α β : Type} (R : α → β → Prop) (r : Result α) (g : Int → Result β) : Prop :=
  ∀ a, r = .Ok a → ∃ N b, R a b ∧ ∀ m, N ≤ m → g m = .Ok b

theorem absorbV {α β γ : Type} {R : α → β → Prop} {a : α} {A : Int → β → Prop}
    {G : Int → γ → Prop} {Q : γ → Prop} (h : ∃ N b, R a b ∧ ∀ m, N ≤ m → A m b)
    (k : ∀ b, R a b → ∃ N w, Q w ∧ ∀ m, N ≤ m → A m b → G m w) :
    ∃ N w, Q w ∧ ∀ m, N ≤ m → G m w := by
  obtain ⟨N1, b, hab, h1⟩ := h
  obtain ⟨N2, w, hw, h2⟩ := k b hab
  exact ⟨max N1 N2, w, hw, fun m hm => h2 m (by omega) (h1 m (by omega))⟩

theorem closeV {γ : Type} {G : Int → γ → Prop} {Q : γ → Prop} (N : Int) (w : γ)
    (hG : ∀ m, N ≤ m → G m w) (hQ : Q w) : ∃ N w, Q w ∧ ∀ m, N ≤ m → G m w :=
  ⟨N, w, hQ, hG⟩

/-- Lists of values related position by position. -/
inductive RL (R : Value → Value → Prop) : List Value → List Value → Prop where
  | nil : RL R [] []
  | cons {a b : Value} {as bs : List Value} (h : R a b) (t : RL R as bs) :
      RL R (a :: as) (b :: bs)

/-- Entries of bags of related values and the same counts, position by position. -/
inductive RB (R : Value → Value → Prop) : List BagEntry → List BagEntry → Prop where
  | nil : RB R [] []
  | cons {a b : Value} {k : Int} {as bs : List BagEntry} (h : R a b) (t : RB R as bs) :
      RB R (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- Entries of maps of related keys and related values, position by position. -/
inductive RM (R S : Value → Value → Prop) : List MapEntry → List MapEntry → Prop where
  | nil : RM R S [] []
  | cons {a b c d : Value} {as bs : List MapEntry} (h : R a b) (hv : S c d) (t : RM R S as bs) :
      RM R S (.MapEntry a c :: as) (.MapEntry b d :: bs)

/-- The equality of values gives related values smaller than `s` eventually the same results. -/
def HVr (O : Oracle) (P : Program) (R : Value → Value → Prop) (n : Int) (s : Nat) : Prop :=
  ∀ a b a' b', sizeOf a < s → sizeOf b < s → R a a' → R b b' →
    ER Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')

section
variable {O : Oracle} {P : Program} {R S : Value → Value → Prop} (hO : O.SoundRest) {n : Int} {s : Nat} (HV : HVr O P R n s)
include hO HV

theorem rr_set_contains {v v' : Value} (hv : sizeOf v < s) (hvv : R v v') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RL R xs xs' →
    ER Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v')
  | _, _, _, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.set_contains] at hr ⊢; exact hr⟩
  | x :: _, x' :: _, hsx, .cons hx tx => by
    intro r hr
    rw [hO.set_contains] at hr
    dsimp only at hr
    split at hr
    · rename_i same heq
      refine absorbV (HV x v x' v' (hsx x (.head _)) hv hx hvv same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · subst hs
        rw [dite_eq_left rfl] at hr
        exact closeV 0 r (fun m _ h1 => by dsimp only; rw [hO.set_contains]; simp only [h1, dite_true]; exact hr)
          rfl
      · rw [dite_eq_right hs] at hr
        refine absorbV (rr_set_contains hv hvv (fun z hz => hsx z (.tail _ hz)) tx r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h2 h1 => by
          dsimp only; rw [hO.set_contains]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact h2) rfl
    · cases hr
    · cases hr

theorem rr_subset {ys ys' : List Value} (hsy : ∀ y ∈ ys, sizeOf y < s) (hy : RL R ys ys') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RL R xs xs' →
    ER Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  | _, _, _, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.subset] at hr ⊢; exact hr⟩
  | x :: _, x' :: _, hsx, .cons hx tx => by
    intro r hr
    rw [hO.subset] at hr
    dsimp only at hr
    split at hr
    · rename_i inn heq
      refine absorbV (rr_set_contains hO HV (hsx x (.head _)) hx hsy hy inn heq) ?_
      intro b hb; subst hb
      by_cases hs : inn = true
      · subst hs
        rw [dite_eq_left rfl] at hr
        refine absorbV (rr_subset hsy hy (fun z hz => hsx z (.tail _ hz)) tx r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h2 h1 => by dsimp only; rw [hO.subset]; simp only [h1, dite_true]; exact h2)
          rfl
      · rw [dite_eq_right hs] at hr
        exact closeV 0 r (fun m _ h1 => by dsimp only; rw [hO.subset]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact hr)
          rfl
    · cases hr
    · cases hr

theorem rr_bag_get {v v' : Value} (hv : sizeOf v < s) (hvv : R v v') :
    ∀ {xs xs' : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) →
    RB R xs xs' → ER Eq (O.bag_get P n xs v) (fun m => O.bag_get P m xs' v')
  | _, _, _, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.bag_get] at hr ⊢; exact hr⟩
  | .BagEntry x k :: _, .BagEntry x' _ :: _, hsx, .cons hx tx => by
    intro r hr
    rw [hO.bag_get] at hr
    dsimp only at hr
    split at hr
    · rename_i same heq
      refine absorbV (HV x v x' v' (hsx x k (.head _)) hv hx hvv same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · subst hs
        rw [dite_eq_left rfl] at hr
        exact closeV 0 r (fun m _ h1 => by dsimp only; rw [hO.bag_get]; simp only [h1, dite_true]; exact hr)
          rfl
      · rw [dite_eq_right hs] at hr
        refine absorbV (rr_bag_get hv hvv (fun z j hz => hsx z j (.tail _ hz)) tx r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h2 h1 => by
          dsimp only; rw [hO.bag_get]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact h2) rfl
    · cases hr
    · cases hr

theorem rr_sub_bag {ys ys' : List BagEntry} (hsy : ∀ y k, BagEntry.BagEntry y k ∈ ys → sizeOf y < s)
    (hy : RB R ys ys') : ∀ {xs xs' : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) → RB R xs xs' →
    ER Eq (O.sub_bag P n xs ys) (fun m => O.sub_bag P m xs' ys')
  | _, _, _, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.sub_bag] at hr ⊢; exact hr⟩
  | .BagEntry x k :: _, .BagEntry x' _ :: _, hsx, .cons hx tx => by
    intro r hr
    rw [hO.sub_bag] at hr
    dsimp only at hr
    split at hr
    · rename_i j heq
      refine absorbV (rr_bag_get hO HV (hsx x k (.head _)) hx hsy hy j heq) ?_
      intro b hb; subst hb
      by_cases hs : k = j
      · subst hs
        rw [dite_eq_left rfl] at hr
        refine absorbV (rr_sub_bag hsy hy (fun z i hz => hsx z i (.tail _ hz)) tx r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h2 h1 => by dsimp only; rw [hO.sub_bag]; simp only [h1, dite_true]; exact h2)
          rfl
      · rw [dite_eq_right hs] at hr
        exact closeV 0 r (fun m _ h1 => by dsimp only; rw [hO.sub_bag]; simp only [h1, hs, dite_false]; exact hr)
          rfl
    · cases hr
    · cases hr

theorem rr_map_get {k k' d d' : Value} (hk : sizeOf k < s) (hkk : R k k') (hd : S d d') :
    ∀ {xs xs' : List MapEntry}, (∀ x w, MapEntry.MapEntry x w ∈ xs → sizeOf x < s) →
    RM R S xs xs' → ER S (O.map_get P n xs k d) (fun m => O.map_get P m xs' k' d')
  | _, _, _, .nil => fun r hr => by
    rw [hO.map_get] at hr; cases hr
    exact ⟨0, d', hd, fun m _ => by dsimp only; rw [hO.map_get]⟩
  | .MapEntry x w :: _, .MapEntry x' w' :: _, hsx, .cons hx hw tx => by
    intro r hr
    rw [hO.map_get] at hr
    dsimp only at hr
    split at hr
    · rename_i same heq
      refine absorbV (HV x k x' k' (hsx x w (.head _)) hk hx hkk same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · subst hs
        rw [dite_eq_left rfl] at hr
        cases hr
        exact closeV 0 w' (fun m _ h1 => by dsimp only; rw [hO.map_get]; simp only [h1, dite_true]) hw
      · rw [dite_eq_right hs] at hr
        refine absorbV (rr_map_get hk hkk hd (fun z j hz => hsx z j (.tail _ hz)) tx r hr) ?_
        intro c hc
        exact closeV 0 c (fun m _ h2 h1 => by
          dsimp only; rw [hO.map_get]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact h2) hc
    · cases hr
    · cases hr

end

/-- A value that `map_get` finds is the default or a value of the entries. -/
theorem map_get_mem {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {k d : Value} :
    ∀ {xs : List MapEntry} {r : Value}, O.map_get P n xs k d = .Ok r →
      r = d ∨ ∃ x, MapEntry.MapEntry x r ∈ xs
  | [], r, hr => by rw [hO.map_get] at hr; cases hr; exact .inl rfl
  | .MapEntry x w :: rest, r, hr => by
    rw [hO.map_get] at hr
    dsimp only at hr
    split at hr
    · split at hr
      · cases hr; exact .inr ⟨x, .head _⟩
      · rcases map_get_mem hO hr with h | ⟨z, hz⟩
        · exact .inl h
        · exact .inr ⟨z, .tail _ hz⟩
    · cases hr
    · cases hr

section
variable {O : Oracle} {P : Program} {R S : Value → Value → Prop} (hO : O.SoundRest) {n : Int} {s : Nat} (HV : HVr O P R n s)
  (HVs : HVr O P S n s)
include hO HV HVs

theorem rr_same_entries {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hsxs : ∀ x w, MapEntry.MapEntry x w ∈ xs → sizeOf x < s ∧ sizeOf w < s)
    (hsys : ∀ x w, MapEntry.MapEntry x w ∈ ys → sizeOf x < s ∧ sizeOf w < s)
    (hsd : sizeOf d < s) (hse : sizeOf e < s) (hx : RM R S xs xs') (hy : RM R S ys ys')
    (hd : S d d') (he : S e e') : ∀ {ks ks' : List MapEntry} {T : Value → Value → Prop},
    (∀ x w, MapEntry.MapEntry x w ∈ ks → sizeOf x < s) → RM R T ks ks' →
    ER Eq (O.same_entries P n ks xs d ys e) (fun m => O.same_entries P m ks' xs' d' ys' e')
  | _, _, _, _, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.same_entries] at hr ⊢; exact hr⟩
  | .MapEntry k w :: _, .MapEntry k' _ :: _, _, hsk, .cons hk _ tk => by
    intro r hr
    rw [hO.same_entries] at hr
    dsimp only at hr
    split at hr
    · rename_i a ha
      refine absorbV (rr_map_get hO HV (hsk k w (.head _)) hk hd
        (fun z j hz => (hsxs z j hz).1) hx a ha) ?_
      intro a' haa
      split at hr
      · rename_i b hb
        refine absorbV (rr_map_get hO HV (hsk k w (.head _)) hk he
          (fun z j hz => (hsys z j hz).1) hy b hb) ?_
        intro b' hbb
        have hsa : sizeOf a < s := by
          rcases map_get_mem hO ha with rfl | ⟨z, hz⟩
          · exact hsd
          · exact (hsxs z a hz).2
        have hsb : sizeOf b < s := by
          rcases map_get_mem hO hb with rfl | ⟨z, hz⟩
          · exact hse
          · exact (hsys z b hz).2
        split at hr
        · rename_i same heq
          refine absorbV (HVs a b a' b' hsa hsb haa hbb same heq) ?_
          intro c hc; subst hc
          split at hr
          · rename_i others ho
            refine absorbV (rr_same_entries hsxs hsys hsd hse hx hy hd he
              (fun z j hz => hsk z j (.tail _ hz)) tk others ho) ?_
            intro c hc; subst hc
            exact closeV 0 r (fun m _ h4 h3 h2 h1 => by
              dsimp only; rw [hO.same_entries]; simp only [h1, h2, h3, h4]; exact hr) rfl
          · cases hr
          · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr

end

section
variable {O : Oracle} {P : Program} {R S : Value → Value → Prop}

theorem RM.append {xs xs' ys ys' : List MapEntry} (hx : RM R S xs xs') (hy : RM R S ys ys') :
    RM R S (append_entries xs ys) (append_entries xs' ys') := by
  induction hx with
  | nil => simp only [append_entries]; exact hy
  | cons h hv _ ih => simp only [append_entries]; exact .cons h hv ih

variable (hO : O.SoundRest) {n : Int} {s : Nat} (HV : HVr O P R n s)
include hO HV

theorem rr_distinct_keys : ∀ {es es' : List MapEntry} {acc acc' : List Value},
    (∀ x w, MapEntry.MapEntry x w ∈ es → sizeOf x < s) → (∀ x ∈ acc, sizeOf x < s) → RM R S es es' → RL R acc acc' →
    ER Eq (distinct_keys O P n acc es) (fun m => distinct_keys O P m acc' es')
  | _, _, _, _, _, _, .nil, _ => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [distinct_keys] at hr ⊢; exact hr⟩
  | .MapEntry k w :: _, .MapEntry k' _ :: _, _, _, hse, hsa, .cons hk _ te, ha => by
    intro r hr
    rw [distinct_keys] at hr
    split at hr
    · rename_i c hc
      refine absorbV (rr_set_contains hO HV (hse k w (.head _)) hk hsa ha c hc) ?_
      intro b hb; subst hb
      split at hr
      · next hct =>
        refine absorbV (rr_distinct_keys (fun z j hz => hse z j (.tail _ hz)) hsa te ha r hr) ?_
        intro b hb; subst hb
        exact closeV 0 r (fun m _ h2 h1 => by
          dsimp only; rw [distinct_keys]; simp only [h1, hct, dite_true]; exact h2) rfl
      · next hct =>
        split at hr
        · rename_i m' hm'
          refine absorbV (rr_distinct_keys (fun z j hz => hse z j (.tail _ hz))
            (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hse k w (.head _)) (hsa x)) te (.cons hk ha) m' hm') ?_
          intro b hb; subst hb
          exact closeV 0 r (fun m _ h2 h1 => by
            dsimp only; rw [distinct_keys]; simp only [h1, hct, h2]; exact hr) rfl
        · cases hr
        · cases hr
    · cases hr
    · cases hr

theorem rr_keys_cover {xs xs' ys ys' : List MapEntry} (t : Ty)
    (hsx : ∀ x w, MapEntry.MapEntry x w ∈ xs → sizeOf x < s) (hsy : ∀ x w, MapEntry.MapEntry x w ∈ ys → sizeOf x < s)
    (hx : RM R S xs xs') (hy : RM R S ys ys') :
    ER Eq (keys_cover O P n t xs ys) (fun m => keys_cover O P m t xs' ys') := by
  intro r hr
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keys_cover] at hr ⊢
  split at hr
  · exact ⟨0, r, rfl, fun _ _ => hr⟩
  · split at hr
    · rename_i m' hm'
      refine absorbV (rr_distinct_keys hO HV (fun x w h => (mem_append_entries.1 h).elim (hsx x w) (hsy x w))
        (fun _ h => by cases h) (hx.append hy) .nil m' hm') ?_
      intro b hb; subst hb
      exact closeV 0 r (fun m _ h1 => by simp only [h1]; exact hr) rfl
    · cases hr
    · cases hr

end

section
variable {O : Oracle} {P : Program} {R S : Value → Value → Prop} (hO : O.SoundRest) {n : Int}
  (HV : ∀ s, HVr O P R n s)
include hO HV

theorem rr_set_contains' {xs xs' : List Value} {v v' : Value} (hx : RL R xs xs')
    (hv : R v v') : ER Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v') :=
  rr_set_contains hO (HV (sizeOf xs + sizeOf v + 1)) (by omega) hv
    (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega) hx

theorem rr_subset' {xs xs' ys ys' : List Value} (hx : RL R xs xs') (hy : RL R ys ys') :
    ER Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys') :=
  rr_subset hO (HV (sizeOf xs + sizeOf ys + 1))
    (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega) hy
    (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega) hx

theorem rr_bag_get' {xs xs' : List BagEntry} {v v' : Value} (hx : RB R xs xs')
    (hv : R v v') : ER Eq (O.bag_get P n xs v) (fun m => O.bag_get P m xs' v') :=
  rr_bag_get hO (HV (sizeOf xs + sizeOf v + 1)) (by omega) hv
    (fun x k hm => by
      have := List.sizeOf_lt_of_mem hm; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) hx

theorem rr_map_get' {xs xs' : List MapEntry} {k k' d d' : Value} (hx : RM R S xs xs')
    (hk : R k k') (hd : S d d') :
    ER S (O.map_get P n xs k d) (fun m => O.map_get P m xs' k' d') :=
  rr_map_get hO (HV (sizeOf xs + sizeOf k + 1)) (by omega) hk hd
    (fun x w hm => by
      have := List.sizeOf_lt_of_mem hm; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega) hx

omit hO in
theorem rr_value_eq' {a b a' b' : Value} (ha : R a a') (hb : R b b') :
    ER Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b') :=
  HV (max (sizeOf a) (sizeOf b) + 1) a b a' b' (by omega) (by omega) ha hb

end

section
variable {O : Oracle} {P : Program} {R : Value → Value → Prop} (hO : O.SoundRest) {n : Int}
  (HV : ∀ s, HVr O P (fun a b => R a b ∧ contains_function a = false) n s)
  (hRc : ∀ a b, R a b → contains_function a = contains_function b)
include hO HV hRc

omit hO HV in
theorem rr_without_functions : ∀ {xs xs' : List Value}, RL R xs xs' →
    RL (fun a b => R a b ∧ contains_function a = false) (without_functions xs) (without_functions xs')
  | _, _, .nil => .nil
  | _, _, .cons h t => by
    simp only [without_functions, hRc _ _ h]
    split
    · exact rr_without_functions t
    · next hc => exact .cons ⟨h, (hRc _ _ h).trans (Bool.eq_false_iff.mpr hc)⟩ (rr_without_functions t)

/-- Insertion compares only the elements without functions, so it keeps a relation that the
equality respects on those. -/
theorem rr_set_insert {xs xs' : List Value} {v v' : Value} (hx : RL R xs xs')
    (hv : R v v') : ER (RL R) (set_insert O P n xs v) (fun m => set_insert O P m xs' v') := by
  intro r hr
  rw [set_insert] at hr
  have hc := hRc _ _ hv
  by_cases hcl : contains_function v = true
  · rw [dite_eq_left hcl] at hr
    cases hr
    exact closeV 0 _ (fun m _ => by dsimp only; rw [set_insert, dite_eq_left (hc ▸ hcl)]) (.cons hv hx)
  · rw [dite_eq_right hcl] at hr
    have hcl' : ¬ contains_function v' = true := hc ▸ hcl
    split at hr
    · rename_i inn heq
      refine absorbV (rr_set_contains' hO HV (rr_without_functions hRc hx) ⟨hv, Bool.eq_false_iff.mpr hcl⟩ inn heq) ?_
      intro b hb; subst hb
      by_cases hi : inn = true
      · rw [dite_eq_left hi] at hr; cases hr
        exact closeV 0 _ (fun m _ h1 => by
          dsimp only; rw [set_insert, dite_eq_right hcl']; simp only [h1, hi, dite_true]) hx
      · rw [dite_eq_right hi] at hr; cases hr
        exact closeV 0 _ (fun m _ h1 => by
          dsimp only; rw [set_insert, dite_eq_right hcl']; simp only [h1, hi, Bool.false_eq_true, dite_false])
          (.cons hv hx)
    · cases hr
    · cases hr

theorem rr_set_insert_all : ∀ {vs ws xs ys : List Value}, RL R xs ys → RL R vs ws →
    ER (RL R) (set_insert_all O P n xs vs) (fun m => set_insert_all O P m ys ws)
  | _, _, _, _, hx, .nil => fun r hr => by
    rw [set_insert_all] at hr; cases hr
    exact ⟨0, _, hx, fun m _ => by dsimp only; rw [set_insert_all]⟩
  | _, _, _, _, hx, .cons hv t => by
    intro r hr
    rw [set_insert_all] at hr
    split at hr
    · rename_i zs hz
      refine absorbV (rr_set_insert hO HV hRc hx hv zs hz) ?_
      intro zs' hzz
      refine absorbV (rr_set_insert_all hzz t r hr) ?_
      intro w hw
      exact closeV 0 w (fun m _ h2 h1 => by
        dsimp only; rw [set_insert_all]; simp only [h1]; exact h2) hw
    · cases hr
    · cases hr

end

section
variable {O : Oracle} {P : Program} {R S : Value → Value → Prop} (hO : O.SoundRest) {n : Int}
  (HV : ∀ s, HVr O P R n s)
include hO HV

theorem rr_set_filter (keep : Bool) {ys ys' : List Value} (hy : RL R ys ys') :
    ∀ {xs xs' : List Value}, RL R xs xs' →
      ER (RL R) (set_filter O P n xs ys keep) (fun m => set_filter O P m xs' ys' keep)
  | _, _, .nil => fun r hr => by
    rw [set_filter] at hr; cases hr
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [set_filter]⟩
  | _, _, .cons hx t => by
    intro r hr
    rw [set_filter] at hr
    split at hr
    · rename_i inn heq
      refine absorbV (rr_set_contains' hO HV hy hx inn heq) ?_
      intro b hb; subst hb
      split at hr
      · rename_i zs hz
        refine absorbV (rr_set_filter keep hy t zs hz) ?_
        intro zs' hzz
        by_cases hk : inn = keep
        · rw [dite_eq_left hk] at hr; cases hr
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [set_filter]; simp only [h1, h2, hk, dite_true]) (.cons hx hzz)
        · rw [dite_eq_right hk] at hr; cases hr
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [set_filter]; simp only [h1, h2, hk, dite_false]) hzz
      · cases hr
      · cases hr
    · cases hr
    · cases hr

omit hO in
theorem rr_bag_remove {v v' : Value} (hv : R v v') : ∀ {xs ys : List BagEntry},
    RB R xs ys → ER (RB R) (bag_remove O P n xs v) (fun m => bag_remove O P m ys v')
  | _, _, .nil => fun r hr => by
    rw [bag_remove] at hr; cases hr
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [bag_remove]⟩
  | _, _, .cons hx t => by
    intro r hr
    rw [bag_remove] at hr
    split at hr
    · rename_i same heq
      refine absorbV (rr_value_eq' HV hx hv same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · rw [dite_eq_left hs] at hr
        refine absorbV (rr_bag_remove hv t r hr) ?_
        intro zs' hzz
        exact closeV 0 _ (fun m _ h2 h1 => by
          dsimp only; rw [bag_remove]; simp only [h1, h2, hs, dite_true]) hzz
      · rw [dite_eq_right hs] at hr
        split at hr
        · rename_i zs hz
          cases hr
          refine absorbV (rr_bag_remove hv t zs hz) ?_
          intro zs' hzz
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [bag_remove]; simp only [h1, h2, hs, Bool.false_eq_true, dite_false]) (.cons hx hzz)
        · cases hr
        · cases hr
    · cases hr
    · cases hr

omit hO in
theorem rr_bag_set (k : Int) {xs ys : List BagEntry} {v v' : Value} (hx : RB R xs ys)
    (hv : R v v') : ER (RB R) (bag_set O P n xs v k) (fun m => bag_set O P m ys v' k) := by
  intro r hr
  rw [bag_set] at hr
  split at hr
  · rename_i zs hz
    refine absorbV (rr_bag_remove HV hv hx zs hz) ?_
    intro zs' hzz
    by_cases hk : (0 : Int) < k
    · rw [dite_eq_left hk] at hr; cases hr
      exact closeV 0 _ (fun m _ h1 => by
        dsimp only; rw [bag_set]; simp only [h1, hk, dite_true]) (.cons hv hzz)
    · rw [dite_eq_right hk] at hr; cases hr
      exact closeV 0 _ (fun m _ h1 => by
        dsimp only; rw [bag_set]; simp only [h1, hk, dite_false]) hzz
  · cases hr
  · cases hr

theorem rr_bag_merge (op : BagOp) {ys ys' : List BagEntry} (hy : RB R ys ys') :
    ∀ {xs xs' acc acc' : List BagEntry}, RB R acc acc' → RB R xs xs' →
      ER (RB R) (bag_merge O P n op acc xs ys) (fun m => bag_merge O P m op acc' xs' ys')
  | _, _, _, _, ha, .nil => fun r hr => by
    rw [bag_merge] at hr; cases hr
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [bag_merge]⟩
  | _, _, _, _, ha, .cons hx t => by
    intro r hr
    rw [bag_merge] at hr
    split at hr
    · rename_i j hj
      refine absorbV (rr_bag_get' hO HV hy hx j hj) ?_
      intro b hb; subst hb
      split at hr
      · rename_i acc2 h2
        refine absorbV (rr_bag_set HV _ ha hx acc2 h2) ?_
        intro acc2' ha2
        refine absorbV (rr_bag_merge op hy ha2 t r hr) ?_
        intro w hw
        exact closeV 0 w (fun m _ h3 h2 h1 => by
          dsimp only; rw [bag_merge]; simp only [h1, h2]; exact h3) hw
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem rr_bag_add_all : ∀ {xs xs' acc acc' : List BagEntry}, RB R acc acc' →
    RB R xs xs' → ER (RB R) (bag_add_all O P n acc xs) (fun m => bag_add_all O P m acc' xs')
  | _, _, _, _, ha, .nil => fun r hr => by
    rw [bag_add_all] at hr; cases hr
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [bag_add_all]⟩
  | _, _, _, _, ha, .cons hx t => by
    intro r hr
    rw [bag_add_all] at hr
    split at hr
    · rename_i j hj
      refine absorbV (rr_bag_get' hO HV ha hx j hj) ?_
      intro b hb; subst hb
      split at hr
      · rename_i acc2 h2
        refine absorbV (rr_bag_set HV _ ha hx acc2 h2) ?_
        intro acc2' ha2
        refine absorbV (rr_bag_add_all ha2 t r hr) ?_
        intro w hw
        exact closeV 0 w (fun m _ h3 h2 h1 => by
          dsimp only; rw [bag_add_all]; simp only [h1, h2]; exact h3) hw
      · cases hr
      · cases hr
    · cases hr
    · cases hr

omit hO in
theorem rr_map_remove {k k' : Value} (hk : R k k') : ∀ {xs ys : List MapEntry},
    RM R S xs ys → ER (RM R S) (map_remove O P n xs k) (fun m => map_remove O P m ys k')
  | _, _, .nil => fun r hr => by
    rw [map_remove] at hr; cases hr
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [map_remove]⟩
  | _, _, .cons hx hw t => by
    intro r hr
    rw [map_remove] at hr
    split at hr
    · rename_i same heq
      refine absorbV (rr_value_eq' HV hx hk same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · rw [dite_eq_left hs] at hr
        refine absorbV (rr_map_remove hk t r hr) ?_
        intro zs' hzz
        exact closeV 0 _ (fun m _ h2 h1 => by
          dsimp only; rw [map_remove]; simp only [h1, h2, hs, dite_true]) hzz
      · rw [dite_eq_right hs] at hr
        split at hr
        · rename_i zs hz
          cases hr
          refine absorbV (rr_map_remove hk t zs hz) ?_
          intro zs' hzz
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [map_remove]; simp only [h1, h2, hs, Bool.false_eq_true, dite_false]) (.cons hx hw hzz)
        · cases hr
        · cases hr
    · cases hr
    · cases hr

omit hO in
theorem rr_map_put {xs ys : List MapEntry} {k k' v v' : Value} (hx : RM R S xs ys)
    (hk : R k k') (hv : S v v') :
    ER (RM R S) (map_put O P n xs k v) (fun m => map_put O P m ys k' v') := by
  intro r hr
  rw [map_put] at hr
  split at hr
  · rename_i zs hz
    cases hr
    refine absorbV (rr_map_remove HV hk hx zs hz) ?_
    intro zs' hzz
    exact closeV 0 _ (fun m _ h1 => by dsimp only; rw [map_put]; simp only [h1]) (.cons hk hv hzz)
  · cases hr
  · cases hr

theorem rr_map_without {ks ks' : List Value} (hks : RL R ks ks') : ∀ {xs ys : List MapEntry},
    RM R S xs ys → ER (RM R S) (map_without O P n xs ks) (fun m => map_without O P m ys ks')
  | _, _, .nil => fun r hr => by
    rw [map_without] at hr; cases hr
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [map_without]⟩
  | _, _, .cons hx hw t => by
    intro r hr
    rw [map_without] at hr
    split at hr
    · rename_i inn heq
      refine absorbV (rr_set_contains' hO HV hks hx inn heq) ?_
      intro b hb; subst hb
      split at hr
      · rename_i zs hz
        refine absorbV (rr_map_without hks t zs hz) ?_
        intro zs' hzz
        by_cases hi : inn = true
        · rw [dite_eq_left hi] at hr; cases hr
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [map_without]; simp only [h1, h2, hi, dite_true]) hzz
        · rw [dite_eq_right hi] at hr; cases hr
          exact closeV 0 _ (fun m _ h2 h1 => by
            dsimp only; rw [map_without]; simp only [h1, h2, hi, Bool.false_eq_true, dite_false]) (.cons hx hw hzz)
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem rr_map_take {xs xs' : List MapEntry} {d d' : Value} (hx : RM R S xs xs')
    (hd : S d d') : ∀ {ks ks' : List Value} {acc acc' : List MapEntry}, RM R S acc acc' →
      RL R ks ks' →
      ER (RM R S) (map_take O P n acc ks xs d) (fun m => map_take O P m acc' ks' xs' d')
  | _, _, _, _, ha, .nil => fun r hr => by
    rw [map_take] at hr; cases hr
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [map_take]⟩
  | _, _, _, _, ha, .cons hk t => by
    intro r hr
    rw [map_take] at hr
    split at hr
    · rename_i v hv
      refine absorbV (rr_map_get' hO HV hx hk hd v hv) ?_
      intro v' hvv
      split at hr
      · rename_i acc2 h2
        refine absorbV (rr_map_put HV ha hk hvv acc2 h2) ?_
        intro acc2' ha2
        refine absorbV (rr_map_take hx hd ha2 t r hr) ?_
        intro w hw
        exact closeV 0 w (fun m _ h3 h2 h1 => by
          dsimp only; rw [map_take]; simp only [h1, h2]; exact h3) hw
      · cases hr
      · cases hr
    · cases hr
    · cases hr

end

/-- The values that are compared by themselves: not tuples, collections, data values, closures or
propositions. -/
def leafV : Value → Bool
  | .TupleV _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ADTV _ _ _ | .ClosureV _ _ _
  | .PropV _ _ => false
  | _ => true

/-- Lists of values related position by position at the indices `is`. -/
inductive RLi {I : Type} (R : I → Value → Value → Prop) : List I → List Value → List Value → Prop where
  | nil : RLi R [] [] []
  | cons {i : I} {is : List I} {a b : Value} {as bs : List Value} (h : R i a b)
      (t : RLi R is as bs) : RLi R (i :: is) (a :: as) (b :: bs)

theorem rr_values_eq_i {I : Type} {O : Oracle} {P : Program} {R : I → Value → Value → Prop}
    (hO : O.SoundRest) {n : Int} {s : Nat} (HV : ∀ i, HVr O P (R i) n s) :
    ∀ {is : List I} {xs xs' ys ys' : List Value}, (∀ x ∈ xs, sizeOf x < s) →
    (∀ y ∈ ys, sizeOf y < s) → RLi R is xs xs' → RLi R is ys ys' →
    ER Eq (O.values_eq P n xs ys) (fun m => O.values_eq P m xs' ys')
  | _, _, _, _, _, _, _, .nil, .nil => fun r hr =>
    ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.values_eq] at hr ⊢; exact hr⟩
  | i :: _, x :: _, x' :: _, y :: _, y' :: _, hsx, hsy, .cons hx tx, .cons hy ty => by
    intro r hr
    rw [hO.values_eq] at hr
    dsimp only at hr
    split at hr
    · rename_i same heq
      refine absorbV (HV i x y x' y' (hsx x (.head _)) (hsy y (.head _)) hx hy same heq) ?_
      intro b hb; subst hb
      by_cases hs : same = true
      · subst hs
        rw [dite_eq_left rfl] at hr
        refine absorbV (rr_values_eq_i hO HV (fun z hz => hsx z (.tail _ hz))
          (fun z hz => hsy z (.tail _ hz)) tx ty r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h2 h1 => by
          dsimp only; rw [hO.values_eq]; simp only [h1, dite_true]; exact h2) rfl
      · rw [dite_eq_right hs] at hr
        exact closeV 0 r (fun m _ h1 => by
          dsimp only; rw [hO.values_eq]; simp only [h1, hs, Bool.false_eq_true, dite_false]
          exact hr) rfl
    · cases hr
    · cases hr

/-- A structural relation of values, indexed (by types, say): it relates leaves to themselves,
and tuples, sets, bags, maps and data values only to values of the same shape whose parts are
related at the indices that the index gives them (`tup`, `el`, `key`, `val`, `adt`). On
closures and propositions it may relate anything, since the oracle's equality is stuck on them.
The oracle compares two values related at one index, so their parts too. At the indices `fo`, the
relation may be anything that the oracle's equality respects (`hFo` of `rr_value_eq_s`), such as
sets and maps that list their elements in another order; at the indices `mc`, sets and maps may be
related otherwise, as long as the equality of values related at smaller sizes gives the equality of those
(`hMc`). -/
structure Structural {I : Type} (R : I → Value → Value → Prop) (fo mc : I → Prop) (tup : I → List I)
    (el key val : I → I) (adt : I → Id → List I) : Prop where
  leaf : ∀ {i : I} {a w : Value}, ¬ fo i → R i a w → leafV a = true → w = a
  tuple : ∀ {i : I} {xs : List Value} {w : Value}, ¬ fo i → R i (.TupleV xs) w →
    ∃ ys, w = .TupleV ys ∧ RLi R (tup i) xs ys
  set : ∀ {i : I} {t : Ty} {xs : List Value} {w : Value}, ¬ fo i → ¬ mc i → R i (.SetV t xs) w →
    ∃ ys, w = .SetV t ys ∧ RL (R (el i)) xs ys
  bag : ∀ {i : I} {t : Ty} {xs : List BagEntry} {w : Value}, ¬ fo i → R i (.BagV t xs) w →
    ∃ ys, w = .BagV t ys ∧ RB (R (el i)) xs ys
  map : ∀ {i : I} {k t : Ty} {xs : List MapEntry} {d w : Value}, ¬ fo i → ¬ mc i → R i (.MapV k t xs d) w →
    ∃ ys d', w = .MapV k t ys d' ∧ RM (R (key i)) (R (val i)) xs ys ∧ R (val i) d d'
  adt : ∀ {i : I} {c : Id} {tps : List Ty} {xs : List Value} {w : Value}, ¬ fo i → R i (.ADTV c tps xs) w →
    ∃ ys, w = .ADTV c tps ys ∧ RLi R (adt i c) xs ys

section
variable {I : Type} {O : Oracle} {P : Program} {R : I → Value → Value → Prop} {tup : I → List I}
  {el key val : I → I} {adt : I → Id → List I} (hO : O.SoundRest) {n : Int}
  {fo mc : I → Prop} (hS : Structural R fo mc tup el key val adt)
  (hFo : ∀ i, fo i → ∀ s, HVr O P (R i) n s)
  (hMc : ∀ i s, ¬ fo i → mc i → (∀ j, HVr O P (R j) n s) → HVr O P (R i) n (s + 1))
  (hEq : ∀ i f c tps xs d tps2 ys a' b', sort_equality P c = some f →
    R i (.ADTV c tps xs) a' → R i (.ADTV d tps2 ys) b' → ∀ v,
    O.value_eq P n (.ADTV c tps xs) (.ADTV d tps2 ys) = .Ok v →
    ∃ N, ∀ m, N ≤ m → O.value_eq P m a' b' = .Ok v)
include hO hS hFo hMc hEq

set_option maxHeartbeats 4000000 in
theorem rr_value_eq_s : ∀ s i, HVr O P (R i) n s := by
  intro s
  induction s with
  | zero => intro i a _ _ _ ha; omega
  | succ s ih =>
    intro i a b a' b' hsa hsb ha hb r hr
    by_cases hfi : fo i
    · exact hFo i hfi _ a b a' b' hsa hsb ha hb r hr
    by_cases hmi : mc i
    · exact hMc i s hfi hmi ih a b a' b' hsa hsb ha hb r hr
    rw [hO.value_eq] at hr
    cases a
    all_goals dsimp only at hr
    case TupleV xs =>
      obtain ⟨xs', rfl, hxs⟩ := hS.tuple hfi ha
      split at hr
      · rename_i ys
        obtain ⟨ys', rfl, hys⟩ := hS.tuple hfi hb
        simp only [Value.TupleV.sizeOf_spec] at hsa hsb
        refine absorbV (rr_values_eq_i hO ih
          (fun z hz => by have := List.sizeOf_lt_of_mem hz; omega)
          (fun z hz => by have := List.sizeOf_lt_of_mem hz; omega) hxs hys r hr) ?_
        intro c hc; subst hc
        exact closeV 0 r (fun m _ h1 => by dsimp only; rw [hO.value_eq]; exact h1) rfl
      · cases hr
    case SetV t xs =>
      obtain ⟨xs', rfl, hxs⟩ := hS.set hfi hmi ha
      split at hr
      · rename_i u ys
        obtain ⟨ys', rfl, hys⟩ := hS.set hfi hmi hb
        simp only [Value.SetV.sizeOf_spec] at hsa hsb
        have sx : ∀ z ∈ xs, sizeOf z < s := fun z hz => by
          have := List.sizeOf_lt_of_mem hz; omega
        have sy : ∀ z ∈ ys, sizeOf z < s := fun z hz => by
          have := List.sizeOf_lt_of_mem hz; omega
        split at hr
        · rename_i sub heq
          refine absorbV (rr_subset hO (ih _) sy hys sx hxs sub heq) ?_
          intro c hc; subst hc
          by_cases hs : sub = true
          · subst hs
            rw [dite_eq_left rfl] at hr
            refine absorbV (rr_subset hO (ih _) sx hxs sy hys r hr) ?_
            intro c hc; subst hc
            exact closeV 0 r (fun m _ h2 h1 => by
              dsimp only; rw [hO.value_eq]; simp only [h1, dite_true]; exact h2) rfl
          · rw [dite_eq_right hs] at hr
            exact closeV 0 r (fun m _ h1 => by
              dsimp only; rw [hO.value_eq]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact hr) rfl
        · cases hr
        · cases hr
      · cases hr
    case BagV t xs =>
      obtain ⟨xs', rfl, hxs⟩ := hS.bag hfi ha
      split at hr
      · rename_i u ys
        obtain ⟨ys', rfl, hys⟩ := hS.bag hfi hb
        simp only [Value.BagV.sizeOf_spec] at hsa hsb
        have sx : ∀ z k, BagEntry.BagEntry z k ∈ xs → sizeOf z < s := fun z k hz => by
          have := List.sizeOf_lt_of_mem hz; simp only [BagEntry.BagEntry.sizeOf_spec] at this
          omega
        have sy : ∀ z k, BagEntry.BagEntry z k ∈ ys → sizeOf z < s := fun z k hz => by
          have := List.sizeOf_lt_of_mem hz; simp only [BagEntry.BagEntry.sizeOf_spec] at this
          omega
        split at hr
        · rename_i sub heq
          refine absorbV (rr_sub_bag hO (ih _) sy hys sx hxs sub heq) ?_
          intro c hc; subst hc
          by_cases hs : sub = true
          · subst hs
            rw [dite_eq_left rfl] at hr
            refine absorbV (rr_sub_bag hO (ih _) sx hxs sy hys r hr) ?_
            intro c hc; subst hc
            exact closeV 0 r (fun m _ h2 h1 => by
              dsimp only; rw [hO.value_eq]; simp only [h1, dite_true]; exact h2) rfl
          · rw [dite_eq_right hs] at hr
            exact closeV 0 r (fun m _ h1 => by
              dsimp only; rw [hO.value_eq]; simp only [h1, hs, Bool.false_eq_true, dite_false]; exact hr) rfl
        · cases hr
        · cases hr
      · cases hr
    case MapV kt vt xs d =>
      obtain ⟨xs', d', rfl, hxs, hd⟩ := hS.map hfi hmi ha
      split at hr
      · rename_i kt2 vt2 ys e
        obtain ⟨ys', e', rfl, hys, he⟩ := hS.map hfi hmi hb
        simp only [Value.MapV.sizeOf_spec] at hsa hsb
        have sx : ∀ z w, MapEntry.MapEntry z w ∈ xs → sizeOf z < s ∧ sizeOf w < s :=
          fun z w hz => by
            have := List.sizeOf_lt_of_mem hz; simp only [MapEntry.MapEntry.sizeOf_spec] at this
            omega
        have sy : ∀ z w, MapEntry.MapEntry z w ∈ ys → sizeOf z < s ∧ sizeOf w < s :=
          fun z w hz => by
            have := List.sizeOf_lt_of_mem hz; simp only [MapEntry.MapEntry.sizeOf_spec] at this
            omega
        split at hr
        · rename_i same heq
          refine absorbV (ih _ d e d' e' (by omega) (by omega) hd he same heq) ?_
          intro c hc; subst hc
          by_cases hs : same = true
          · subst hs
            rw [dite_eq_left rfl] at hr
            split at hr
            · rename_i l hl
              refine absorbV (rr_same_entries hO (ih _) (ih _) sx sy (by omega) (by omega) hxs hys hd he
                (fun z w hz => (sx z w hz).1) hxs l hl) ?_
              intro c hc; subst hc
              by_cases hl2 : l = true
              · subst hl2
                rw [dite_eq_left rfl] at hr
                refine absorbV (rr_same_entries hO (ih _) (ih _) sx sy (by omega) (by omega) hxs hys hd he
                  (fun z w hz => (sy z w hz).1) hys r hr) ?_
                intro c hc; subst hc
                exact closeV 0 r (fun m _ h3 h2 h1 => by
                  dsimp only; rw [hO.value_eq]; simp only [h1, h2, dite_true]; exact h3) rfl
              · rw [dite_eq_right hl2] at hr
                exact closeV 0 r (fun m _ h2 h1 => by
                  dsimp only; rw [hO.value_eq]; simp only [h1, h2, hl2, dite_true, Bool.false_eq_true, dite_false]; exact hr) rfl
            · cases hr
            · cases hr
          · rw [dite_eq_right hs] at hr
            split at hr
            · rename_i all hall
              refine absorbV (rr_keys_cover hO (ih _) kt (fun z w hz => (sx z w hz).1) (fun z w hz => (sy z w hz).1)
                hxs hys all hall) ?_
              intro c hc; subst hc
              by_cases hal : all = true
              · subst hal
                rw [dite_eq_left rfl] at hr
                split at hr
                · rename_i l hl
                  refine absorbV (rr_same_entries hO (ih _) (ih _) sx sy (by omega) (by omega) hxs hys hd he
                    (fun z w hz => (sx z w hz).1) hxs l hl) ?_
                  intro c hc; subst hc
                  by_cases hl2 : l = true
                  · subst hl2
                    rw [dite_eq_left rfl] at hr
                    refine absorbV (rr_same_entries hO (ih _) (ih _) sx sy (by omega) (by omega) hxs hys hd he
                      (fun z w hz => (sy z w hz).1) hys r hr) ?_
                    intro c hc; subst hc
                    exact closeV 0 r (fun m _ h4 h3 h2 h1 => by
                      dsimp only; rw [hO.value_eq]
                      simp only [h1, h2, h3, hs, Bool.false_eq_true, dite_true, dite_false]; exact h4) rfl
                  · rw [dite_eq_right hl2] at hr
                    exact closeV 0 r (fun m _ h3 h2 h1 => by
                      dsimp only; rw [hO.value_eq]
                      simp only [h1, h2, h3, hs, hl2, Bool.false_eq_true, dite_true, dite_false]; exact hr) rfl
                · cases hr
                · cases hr
              · rw [dite_eq_right hal] at hr
                exact closeV 0 r (fun m _ h2 h1 => by
                  dsimp only; rw [hO.value_eq]
                  simp only [h1, h2, hs, hal, Bool.false_eq_true, dite_false]; exact hr) rfl
            · cases hr
            · cases hr
        · cases hr
        · cases hr
      · cases hr
    case ADTV c tps xs =>
      have ha0 := ha
      obtain ⟨xs', rfl, hxs⟩ := hS.adt hfi ha
      split at hr
      · rename_i d tps2 ys
        have hb0 := hb
        obtain ⟨ys', rfl, hys⟩ := hS.adt hfi hb
        simp only [Value.ADTV.sizeOf_spec] at hsa hsb
        split at hr
        · rename_i f hf
          have hv : O.value_eq P n (.ADTV c tps xs) (.ADTV d tps2 ys) = .Ok r := by
            rw [hO.value_eq]; simp only [hf]; exact hr
          obtain ⟨N, hN⟩ := hEq i f _ _ _ _ _ _ _ _ hf ha0 hb0 r hv
          exact ⟨N, r, rfl, fun m hm => by dsimp only; exact hN m hm⟩
        · rename_i hf
          split at hr
          · rename_i hcd
            subst hcd
            refine absorbV (rr_values_eq_i hO ih
              (fun z hz => by have := List.sizeOf_lt_of_mem hz; omega)
              (fun z hz => by have := List.sizeOf_lt_of_mem hz; omega) hxs hys r hr) ?_
            intro c hc; subst hc
            exact closeV 0 r (fun m _ h1 => by
              dsimp only; rw [hO.value_eq]; simp only [hf, dite_true]; exact h1) rfl
          · rename_i hcd
            exact closeV 0 r (fun m _ => by
              dsimp only; rw [hO.value_eq]; simp only [hf, hcd, dite_false]; exact hr) rfl
      · cases hr
    case ClosureV => cases hr
    case PropV => cases hr
    all_goals
      have ha := hS.leaf hfi ha rfl
      subst ha
      split at hr
      · rename_i heqb
        have hb := hS.leaf hfi hb rfl
        subst hb
        exact ⟨0, r, rfl, fun m _ => by dsimp only; rw [hO.value_eq]; exact hr⟩
      · cases hr


end

end Inox.Joined
