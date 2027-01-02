module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Fit
public import Inox.BagInput.CtorKeys
public import Inox.KeysCov
public import Inox.Refined
public import Inox.EncodesMove
public import Inox.QuotPremises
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
# The elements of bags of the encoder of a coverage

`fit_of_with` describes the program in `sigOf C`, the signature of the coverage `C` with the elements of
every other type past those of the coverage. This file gives what `Coverage.encoded` assumes of the
elements of bags (`Base`) in that signature, from what the checks of the coverage give in the
signature of the coverage. The two signatures differ only in the kinds of the elements past those
of the coverage, which the coverage reads as elements (`.elem i`), and in the functions. What the
checks give at kinds that mention only the elements of the coverage (`kindBelow`) carries over.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## Kinds that mention only the first elements -/

mutual
/-- The kind mentions only the elements below `n`. -/
def kindBelow (n : Nat) : Kind → Bool
  | .elem i => decide (i < n)
  | .bag i => decide (i < n)
  | .tuple ks => kindsBelow n ks
  | .fn ks k => kindsBelow n ks && kindBelow n k
  | .set k => kindBelow n k
  | .app _ ks => kindsBelow n ks
  | .map k v => kindBelow n k && kindBelow n v
  | _ => true
def kindsBelow (n : Nat) : List Kind → Bool
  | [] => true
  | k :: ks => kindBelow n k && kindsBelow n ks
end

theorem kindsBelow_getElem? {n : Nat} : ∀ {ks : List Kind}, kindsBelow n ks = true → ∀ (i : Nat),
    kindBelow n ((ks[i]?).getD .int) = true
  | [], _, i => by simp [kindBelow]
  | k :: ks, h, i => by
    simp only [kindsBelow, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using kindsBelow_getElem? h.2 i

mutual
theorem kindBelow_subst {n : Nat} {ks : List Kind} (hks : kindsBelow n ks = true) :
    ∀ k, kindBelow n k = true → kindBelow n (substKind ks k) = true
  | .param i, _ => by simpa only [substKind] using kindsBelow_getElem? hks i
  | .tuple ls, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindsBelow_subst hks ls h
  | .fn ls l, h => by
    simp only [kindBelow, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨kindsBelow_subst hks ls h.1, kindBelow_subst hks l h.2⟩
  | .set l, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindBelow_subst hks l h
  | .app s ls, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindsBelow_subst hks ls h
  | .map k v, h => by
    simp only [kindBelow, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨kindBelow_subst hks k h.1, kindBelow_subst hks v h.2⟩
  | .elem _, h | .int, h | .bool, h | .bag _, h | .adt _, h | .prim _, h | .other _, h
  | .prop, h => by simpa only [substKind] using h
theorem kindsBelow_subst {n : Nat} {ks : List Kind} (hks : kindsBelow n ks = true) :
    ∀ ls, kindsBelow n ls = true → kindsBelow n (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [kindsBelow, substKinds, Bool.and_eq_true] at h ⊢
    exact ⟨kindBelow_subst hks l h.1, kindsBelow_subst hks ls h.2⟩
end

theorem kindsBelow_map {n : Nat} (f : Kind → Kind) :
    ∀ {fs : List (Id × Kind)}, kindsBelow n (fs.map Prod.snd) = true →
      (∀ k, kindBelow n k = true → kindBelow n (f k) = true) →
      kindsBelow n ((fs.map fun p => (p.1, f p.2)).map Prod.snd) = true
  | [], _, _ => rfl
  | p :: fs, h, hf => by
    simp only [List.map_cons, kindsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨hf _ h.1, kindsBelow_map f h.2 hf⟩

/-! ## Moving to a signature with more elements -/

section Below
variable {O : Oracle} {P : Program} {N : Names} {T0 : Nat → Ty}

/-- Values without functions relate alike in signatures with the same constructors and with other
elements past `n`, at kinds below `n`, where the constructors have fields below `n`, and where the
types of keys of maps of the first signature are types of keys of the second at kinds of keys below `n`
of `othersOk`, at kinds of `keysCov`. -/
theorem rel_below {S S' : Sig} {R R' : Nat → Value → Value → Prop} {E E' : Nat → Value → Value → Bool}
    {n : Nat} (h1 : S'.ctors = S.ctors) (h2 : S'.pctors = S.pctors)
    (hfo : ∀ i, i < n → S.foElem i = true → S'.foElem i = true)
    (hR : ∀ i, i < n → R' i = R i) (hE : ∀ i, i < n → E' i = E i)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    {ok : Id → Bool} {ar : Id → Option Nat} {pkOk : Bool} {kp : Id → Bool} {pa : Bool}
    (hcK : ∀ c s fs, S.ctors c = some (s, fs) → keysCovs ok ar pkOk kp pa (fs.map Prod.snd) = true)
    (hpcK : ∀ c s fs, S.pctors c = some (s, fs) → keysCovs ok ar pkOk kp (kp s) (fs.map Prod.snd) = true)
    (hky : ∀ k t, kindBelow n k = true → othersOk ok ar pkOk pa k = true →
      S.keyTy (fun i T => T = T0 i) k t → S'.keyTy (fun i T => T = T0 i) k t)
    {A : Id → Bool} (hA : S.fo A) {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S k v v') :
    foKind A k = true → kindBelow n k = true → keysCov ok ar pkOk kp pa k = true →
      Rel O P N R' E' T0 S' k v v' := by
  induction h with
  | elem i v v' h =>
    intro _ hb _
    simp only [kindBelow, decide_eq_true_eq] at hb
    exact .elem i v v' (by rw [hR i hb]; exact h)
  | int n => exact fun _ _ _ => .int n
  | bool b => exact fun _ _ _ => .bool b
  | bag i t xs c args hxs henc hc' ht hto hfo' =>
    intro _ hb _
    simp only [kindBelow, decide_eq_true_eq] at hb
    exact .bag i t xs c args (by rw [hR i hb, hE i hb]; exact hxs) (by rw [hR i hb, hE i hb]; exact henc)
      hc' ht hto (hfo i hb hfo')
  | tupleNil => exact fun _ _ _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk hb hkc
    simp only [foKind, foKinds, kindBelow, kindsBelow, keysCov, keysCovs, Bool.and_eq_true] at hk hb hkc ihr
    exact .tupleCons (ih hk.1 hb.1 hkc.1) (ihr hk.2 hb.2 hkc.2)
  | adt h _ htps ih =>
    exact fun hk _ _ => .adt (h1 ▸ h) (ih (hA.1 _ _ _ h hk).1 (hc _ _ _ h) (hcK _ _ _ h)) htps
  | closure | const => intro hk; simp [foKind] at hk
  | prim c v h => exact fun _ _ _ => .prim c v h
  | other a n => exact fun _ _ _ => .other a n
  | app h _ htps hnb ih =>
    intro hk hb hkc
    simp only [foKind, kindBelow, keysCov, Bool.and_eq_true] at hk hb hkc
    refine .app (h2 ▸ h) (ih ?_ ?_ ?_) htps hnb
    · simp only [foKind, substFields_snd]
      exact foKinds_subst hk.2 _ (hA.2 _ _ _ h hk.1).1
    · simp only [kindBelow]
      exact kindsBelow_map (substKind _) (hpc _ _ _ h) (kindBelow_subst hb)
    · simp only [keysCov]
      refine keysCovs_map (substKind _) (hpcK _ _ _ h) (keysCov_subst hkc.1 fun hs => ?_)
      have := hkc.2
      simp only [hs, Bool.not_true, Bool.false_or] at this
      exact this
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hky' ihk ihw ihd =>
    intro hk hb hkc
    simp only [foKind, kindBelow, keysCov, Bool.and_eq_true] at hk hb hkc
    exact .map kt kt' vt vt' xs xs' d d' hl (fun k w k' w' hm => ihk k w k' w' hm hk.1 hb.1 hkc.1.2)
      (fun k w k' w' hm => ihw k w k' w' hm hk.2 hb.2 hkc.2) (ihd hk.2 hb.2 hkc.2) hkt hvt
      (hky _ _ hb.1 hkc.1.1 hky')
  | set t t' xs xs' hl _ ht ih =>
    intro hk hb hkc
    simp only [keysCov] at hkc
    exact .set t t' xs xs' hl (fun x x' hm => ih x x' hm hk hb hkc) ht
  | prop => intro hk; simp [foKind] at hk

mutual
/-- The kinds whose elements are of `F`, where `F` holds only below `n`, are below `n`. -/
theorem elemsFo_below {F : Nat → Bool} {n : Nat} (hF : ∀ i, F i = true → i < n) :
    ∀ k, elemsFo F k = true → kindBelow n k = true
  | .elem i, e | .bag i, e => by simp only [kindBelow, decide_eq_true_eq]; exact hF i e
  | .app _ ks, e | .tuple ks, e => elemsFos_below hF ks e
  | .fn ks k, e => by
    simp only [elemsFo, kindBelow, Bool.and_eq_true] at e ⊢; exact ⟨elemsFos_below hF ks e.1, elemsFo_below hF k e.2⟩
  | .set k, e => elemsFo_below hF k e
  | .map k v, e => by
    simp only [elemsFo, kindBelow, Bool.and_eq_true] at e ⊢; exact ⟨elemsFo_below hF k e.1, elemsFo_below hF v e.2⟩
  | .int, _ | .bool, _ | .prim _, _ | .other _, _ | .prop, _ | .adt _, _ | .param _, _ => rfl
theorem elemsFos_below {F : Nat → Bool} {n : Nat} (hF : ∀ i, F i = true → i < n) :
    ∀ ks, elemsFos F ks = true → kindsBelow n ks = true
  | [], _ => rfl
  | k :: ks, e => by
    simp only [elemsFos, kindsBelow, Bool.and_eq_true] at e ⊢; exact ⟨elemsFo_below hF k e.1, elemsFos_below hF ks e.2⟩
end

set_option linter.unusedSectionVars false in
mutual
/-- The kinds below `n` have bags below `n`. -/
theorem bagsBelow_of_kindBelow {n : Nat} : ∀ k, kindBelow n k = true → bagsBelow n k = true
  | .bag _, e => by simpa only [kindBelow, bagsBelow] using e
  | .app _ ks, e | .tuple ks, e => bagsBelows_of_kindsBelow ks e
  | .fn ks k, e => by
    simp only [kindBelow, bagsBelow, Bool.and_eq_true] at e ⊢
    exact ⟨bagsBelows_of_kindsBelow ks e.1, bagsBelow_of_kindBelow k e.2⟩
  | .set k, e => bagsBelow_of_kindBelow k e
  | .map k v, e => by
    simp only [kindBelow, bagsBelow, Bool.and_eq_true] at e ⊢
    exact ⟨bagsBelow_of_kindBelow k e.1, bagsBelow_of_kindBelow v e.2⟩
  | .elem _, _ | .int, _ | .bool, _ | .prop, _ | .other _, _ | .param _, _ | .adt _, _ | .prim _, _ => by
    simp [bagsBelow]
theorem bagsBelows_of_kindsBelow {n : Nat} : ∀ ks, kindsBelow n ks = true → bagsBelows n ks = true
  | [], _ => rfl
  | k :: ks, e => by
    simp only [kindsBelow, bagsBelows, Bool.and_eq_true] at e ⊢
    exact ⟨bagsBelow_of_kindBelow k e.1, bagsBelows_of_kindsBelow ks e.2⟩
end

/-- The kind of type parameters of a coverage whose elements are fine is of its elements. -/
theorem paramKind_below {C : Coverage} (hel : elemsOk C.plain = true) : kindBelow (top C) C.sig.paramKind = true :=
  elemsFo_below (fun _ h => foElem_lt (C := C) h) _ (foElemsOk_sound (foElemsOk_of hel)).2.2

theorem paramKind_bags {C : Coverage} (hel : elemsOk C.plain = true) : bagsBelow (top C) C.sig.paramKind = true :=
  bagsBelow_of_kindBelow _ (paramKind_below hel)

/-- The relation of the elements below `n`, and of none past them. -/
def relBelow (n : Nat) (R : Nat → Value → Value → Prop) (i : Nat) : Value → Value → Prop :=
  if i < n then R i else fun _ _ => False

theorem relBelow_lt {n : Nat} {R : Nat → Value → Value → Prop} {i : Nat} (h : i < n) : relBelow n R i = R i := by
  simp only [relBelow, h, ↓reduceIte]

/-- Values without functions relate alike for relations of the elements that agree at the
first-order elements, at kinds whose elements are first-order, in signatures with the same
constructors and first-order elements. -/
theorem rel_congr_fo {S S' : Sig} {R R' : Nat → Value → Value → Prop} {E E' : Nat → Value → Value → Bool}
    (h1 : S'.ctors = S.ctors) (h2 : S'.pctors = S.pctors) (h3 : S'.foElem = S.foElem)
    (hR : ∀ i, S.foElem i = true → R' i = R i) (hE : ∀ i, S.foElem i = true → E' i = E i)
    (hky : ∀ k t, S.keyTy (fun i T => T = T0 i) k t → S'.keyTy (fun i T => T = T0 i) k t)
    {A : Id → Bool} (hA : S.fo A) {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S k v v') :
    foKind A k = true → elemsFo S.foElem k = true → Rel O P N R' E' T0 S' k v v' := by
  induction h with
  | elem i v v' h =>
    intro _ hb
    exact .elem i v v' (by rw [hR i hb]; exact h)
  | int n => exact fun _ _ => .int n
  | bool b => exact fun _ _ => .bool b
  | bag i t xs c args hxs henc hc' ht hto hfo' =>
    intro _ _
    exact .bag i t xs c args (by rw [hR i hfo', hE i hfo']; exact hxs) (by rw [hR i hfo', hE i hfo']; exact henc)
      hc' ht hto (h3 ▸ hfo')
  | tupleNil => exact fun _ _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk hb
    simp only [foKind, foKinds, elemsFo, elemsFos, Bool.and_eq_true] at hk hb ihr
    exact .tupleCons (ih hk.1 hb.1) (ihr hk.2 hb.2)
  | adt h _ htps ih => exact fun hk _ => .adt (h1 ▸ h) (ih (hA.1 _ _ _ h hk).1 (hA.1 _ _ _ h hk).2) htps
  | closure | const => intro hk; simp [foKind] at hk
  | prim c v h => exact fun _ _ => .prim c v h
  | other a n => exact fun _ _ => .other a n
  | app h _ htps hnb ih =>
    intro hk hb
    simp only [foKind, elemsFo, Bool.and_eq_true] at hk hb
    refine .app (h2 ▸ h) (ih ?_ ?_) htps hnb
    · simp only [foKind, substFields_snd]
      exact foKinds_subst hk.2 _ (hA.2 _ _ _ h hk.1).1
    · simp only [elemsFo, substFields_snd]
      exact elemsFos_subst hb _ (hA.2 _ _ _ h hk.1).2
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hky' ihk ihw ihd =>
    intro hk hb
    simp only [foKind, elemsFo, Bool.and_eq_true] at hk hb
    exact .map kt kt' vt vt' xs xs' d d' hl (fun k w k' w' hm => ihk k w k' w' hm hk.1 hb.1)
      (fun k w k' w' hm => ihw k w k' w' hm hk.2 hb.2) (ihd hk.2 hb.2) hkt hvt (hky _ _ hky')
  | set t t' xs xs' hl _ ht ih =>
    exact fun hk hb => .set t t' xs xs' hl (fun x x' hm => ih x x' hm hk hb) ht
  | prop => intro hk; simp [foKind] at hk

/-- The elements of bags of the first-order elements relate alike whatever the predicates of refined
types, where their kinds have no functions and first-order elements. -/
theorem elems_refine_fo {Ps : Program} {S : Sig} {κ : Nat → Kind} {A : Id → Bool} (hA : S.fo A)
    (hk : ∀ i, S.foElem i = true → foKind A (κ i) = true ∧ elemsFo S.foElem (κ i) = true)
    (r : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Id → Expr → Expr → Prop) :
    ∀ i, S.foElem i = true → elems O Ps P N T0 { S with refine := r } κ i = elems O Ps P N T0 S κ i := by
  have h : ∀ n i, S.foElem i = true → stage O Ps P N T0 { S with refine := r } κ n i = stage O Ps P N T0 S κ n i := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro i hi
      funext v v'
      simp only [stage]
      exact propext ⟨fun h => rel_congr_fo (S := { S with refine := r }) (S' := S) rfl rfl rfl
          (fun j hj => (ih j hj).symm) (fun _ _ => rfl) (fun _ _ h => h) hA h (hk i hi).1 (hk i hi).2,
        fun h => rel_congr_fo (S := S) (S' := { S with refine := r }) rfl rfl rfl
          (fun j hj => ih j hj) (fun _ _ => rfl) (fun _ _ h => h) hA h (hk i hi).1 (hk i hi).2⟩
  intro i hi
  funext v v'
  simp only [elems]
  exact propext (exists_congr fun n => by rw [h n i hi])

/-- The elements of bags of kinds of values that are only passed around are. -/
theorem elems_passed {Ps : Program} {S : Sig} {κ : Nat → Kind} {i : Nat} (hk : passedKind (κ i) = true)
    {v v' : Value} (h : elems O Ps P N T0 S κ i v v') : Passed v v' := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => exact h.elim
  | succ n => exact rel_passed hk h

/-- `Base` for another relation of the elements, which agrees at the first-order elements and relates
only values that are passed around at the others, where the kinds of the first-order elements and of
the predicates of refined types have no functions and first-order elements. -/
theorem Base.congrFo {Ps : Program} {S : Sig} {R R' : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id} {A : Id → Bool} (hA : S.fo A)
    (hR : ∀ i, S.foElem i = true → R' i = R i)
    (hP : ∀ i, S.foElem i = false → ∀ v v', R' i v v' → Passed v v')
    (hEk : ∀ i, S.foElem i = true → foKind A (S.elemKind i) = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hrf : ∀ Te Γ k x p p', S.refine Te Γ k x p p' → Fo S k ∧ ∀ y ky, Γ.lookup y = some ky → Fo S ky)
    (h : Base O Ps P N R E T0 S inv bi eq b1 b2) : Base O Ps P N R' E T0 S inv bi eq b1 b2 := by
  have mv : ∀ {A'} (hA' : S.fo A') {k v v'}, Rel O P N R E T0 S k v v' → foKind A' k = true →
      elemsFo S.foElem k = true → Rel O P N R' E T0 S k v v' := fun {_} hA' {_ _ _} hr hk he =>
    rel_congr_fo rfl rfl rfl hR (fun _ _ => rfl) (fun _ _ h => h) hA' hr hk he
  have mv' : ∀ {A'} (hA' : S.fo A') {k v v'}, Rel O P N R' E T0 S k v v' → foKind A' k = true →
      elemsFo S.foElem k = true → Rel O P N R E T0 S k v v' := fun {_} hA' {_ _ _} hr hk he =>
    rel_congr_fo rfl rfl rfl (fun i hi => (hR i hi).symm) (fun _ _ => rfl) (fun _ _ h => h) hA' hr hk he
  exact {
    sound := h.sound, typing := h.typing, names := h.names, bags := h.bags, sort := h.sort,
    wrap := h.wrap, onlyTrees := h.onlyTrees, onlyWrap := h.onlyWrap, equals := h.equals, h12 := h.h12
    counts := h.counts
    keyS := fun i hi => by rw [hR i hi]; exact h.keyS i hi
    keyT := fun hn i hi => by rw [hR i hi]; exact h.keyT hn i hi
    key := fun i hi => by rw [hR i hi]; exact h.key i hi
    flat := fun i hi hfl a a' b b' ha hb => by
      rw [hR i hi] at ha hb; exact h.flat i hi hfl a a' b b' ha hb
    ctorS := h.ctorS, ctor := h.ctor, pctorS := h.pctorS, merge := h.merge, pctor := h.pctor
    noClosure := fun i hi v v' hr => by rw [hR i hi] at hr; exact h.noClosure i hi v v' hr
    passed := hP
    quantFo := h.quantFo, paramFo := h.paramFo, erased := h.erased, noBag := h.noBag
    quot := h.quot.mono fun s hs _ _ hr => let ⟨_, hA', hk, he⟩ := h.quotFo s hs; mv' hA' hr hk he
    quotFo := h.quotFo, drop := h.drop, dropKey := h.dropKey
    keyAt := h.keyAt, keyPure := h.keyPure
    keyMaps := h.keyMaps.mono (fun _ h => h) (fun _ _ h => h) fun _ ⟨_, hA', hk, he⟩ _ ⟨v', hr⟩ =>
      ⟨v', mv' hA' hr hk he⟩
    erasedFns := fun f hf => let ⟨h1, h2, h3, h4⟩ := h.erasedFns f hf
      ⟨h1, fun i hi a b a' b' hr ha hb => by rw [hR i hi] at hr ⊢; exact h2 i hi a b a' b' hr ha hb, h3, h4⟩
    kindR := fun i hi v v' hr => by
      rw [hR i hi]; exact h.kindR i hi v v' (mv' hA hr (hEk i hi).1 (hEk i hi).2)
    relK := fun i hi v v' hr => by
      rw [hR i hi] at hr; exact mv hA (h.relK i hi v v' hr) (hEk i hi).1 (hEk i hi).2
    keyK := fun k ⟨A', hA', hk, hF⟩ => by
      obtain ⟨E', h'⟩ := h.keyK k ⟨A', hA', hk, hF⟩
      refine ⟨E', ?_⟩
      have e : Dom (Rel O P N R' E T0 S k) = Dom (Rel O P N R E T0 S k) := by
        funext v
        exact propext (exists_congr fun v' => ⟨fun hr => mv' hA' hr hk hF, fun hr => mv hA' hr hk hF⟩)
      rw [e]
      exact h'
    sortsS := h.sortsS, sortsP := h.sortsP, closed := h.closed
    ext := fun i hi a a' b b' ha hb => by
      rw [hR i hi] at ha hb; exact h.ext i hi a a' b b' ha hb
    same := fun i hi a a' b b' ha hb => by
      rw [hR i hi] at ha hb; exact h.same i hi a a' b b' ha hb
    sameS := fun i hi => by rw [hR i hi]; exact h.sameS i hi
    funEq := h.funEq, elemTys := h.elemTys
    typed := fun i hq => by rw [hR i (h.quantFo i hq).1]; exact h.typed i hq
    inhab := h.inhab
    refined := fun Te Γ k x p p' hr tys tys' hT vars vars' hΓ v v' hv => by
      obtain ⟨⟨A1, hA1, hk1, he1⟩, hΓk⟩ := hrf Te Γ k x p p' hr
      refine h.refined Te Γ k x p p' hr tys tys' hT vars vars' (fun y ky hy => ?_) v v' (mv' hA1 hv hk1 he1)
      obtain ⟨w, w', e1, e2, hw⟩ := hΓ y ky hy
      obtain ⟨A2, hA2, hk2, he2⟩ := hΓk y ky hy
      exact ⟨w, w', e1, e2, mv' hA2 hw hk2 he2⟩ }

end Below

section Move
variable {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
  {ta : Id → List Ty → Bool} {qt : Nat → Bool}
  {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool}
  {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop}
  {er : Id → Bool}

/-- `Fo` holds in a signature with more first-order elements. -/
theorem fo_withElems (hfo : ∀ i, S.foElem i = true → fe i = true) {k : Kind} (h : Fo S k) :
    Fo (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) k :=
  let ⟨A, hA, hk, he⟩ := h
  ⟨A, ⟨fun c s fs hc hA' => ⟨(hA.1 c s fs hc hA').1, elemsFos_mono hfo _ (hA.1 c s fs hc hA').2⟩,
    fun c s fs hc hA' => ⟨(hA.2 c s fs hc hA').1, elemsFos_mono hfo _ (hA.2 c s fs hc hA').2⟩⟩,
    hk, elemsFo_mono hfo _ he⟩

/-- The types of elements of `ElemOf` at kinds below `n` carry over to a signature with other
elements, where the elements below `n` are the same. -/
theorem elemOf_move {N : Names} {oks : Id → Bool} {F : Id → List Ty → Kind → Prop}
    {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {n : Nat}
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true) (hfo : ∀ i, S.foElem i = true → fe i = true)
    (hK : ∀ k t, S.keyTy (fun i T => T = T0 i) k t → ky (fun i T => T = T0' i) k t) {T : Ty} {k : Kind}
    (h : ElemOf S N oks F T0 κ T k) : kindBelow n k = true →
      ElemOf (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N oks F T0' κ' T k := by
  induction h with
  | tparam a => exact fun _ => .tparam a
  | pure h hb' hp => exact fun _ => .pure h hb' hp
  | sort h => exact fun _ => .sort h
  | @elem i _ hi hfo' ih =>
    intro hk
    have hi' : i < n := by simpa [kindBelow] using hk
    have := ElemOf.elem (S := S.withElems ek fa ta qt fu fl tot fe un lt et ky er) (N := N) (oks := oks) (F := F) (T0 := T0') (κ := κ')
      (i := i) (by rw [hT i hi', hκ i hi']; exact ih (hb i hi')) (by rw [hκ i hi']; exact hi) (hfo i hfo')
    rwa [hT i hi'] at this
  | @bag i _ hfo' ih =>
    intro hk
    have hi' : i < n := by simpa [kindBelow] using hk
    have := ElemOf.bag (S := S.withElems ek fa ta qt fu fl tot fe un lt et ky er) (N := N) (oks := oks) (F := F) (T0 := T0') (κ := κ')
      (i := i) (by rw [hT i hi', hκ i hi']; exact ih (hb i hi')) (hfo i hfo')
    rwa [hT i hi'] at this
  | set _ hk ih =>
    intro hb'
    simp only [kindBelow] at hb'
    exact .set (ih hb') (fo_withElems hfo hk)
  | map _ _ hk hkk ih ih' =>
    intro hb'
    simp only [kindBelow, Bool.and_eq_true] at hb'
    exact .map (ih hb'.1) (ih' hb'.2) (fo_withElems hfo hk) (hK _ _ hkk)
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hb'
    simp only [kindBelow, kindsBelow, Bool.and_eq_true] at hb'
    exact .tupleCons (ih hb'.1) (ihr (by simpa only [kindBelow] using hb'.2))

theorem fieldsEnc_move {N : Names} {pred : Kind → Id → Expr → Expr → Prop}
    {field field' : Ty → Kind → Prop} {tps : List Id} {args : List Ty} {n : Nat}
    (hf : ∀ T k, kindBelow n k = true → field T k → field' T k) :
    ∀ {ps ps' : List Param} {ks : List Kind}, FieldsEnc N pred field tps args ps ps' ks →
      kindsBelow n ks = true → FieldsEnc N pred field' tps args ps ps' ks := by
  intro ps ps' ks h
  induction h with
  | nil => exact fun _ => .nil
  | cons h hfd _ ih =>
    intro hb
    simp only [kindsBelow, Bool.and_eq_true] at hb
    exact .cons h (hf _ _ hb.1 hfd) (ih hb.2)

/-- The encodings of the sorts of `F` carry over to a signature with other elements, where the
kinds of `F` and those of the fields of constructors mention only the elements below `n`, which
are the same. -/
theorem sortsOf_move {Ps P : Program} {N : Names} {oks : Id → Bool}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {F : Id → List Ty → Kind → Prop}
    {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {n : Nat}
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true)
    (hF : ∀ s args k, F s args k → kindBelow n k = true)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hfo : ∀ i, S.foElem i = true → fe i = true)
    (hK : ∀ k t, S.keyTy (fun i T => T = T0 i) k t → ky (fun i T => T = T0' i) k t)
    (h : SortsOf Ps P S N oks pred F T0 κ) : SortsOf Ps P (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N oks pred F T0' κ' := by
  intro s args k hFk
  obtain ⟨he, hp, tps, hs⟩ := h s args k hFk
  refine ⟨he, hp, tps, ⟨hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hd => ?_, hs.ctorP⟩⟩
  obtain ⟨ps', ks, hd', hck, hfe⟩ := hs.ctorS c ps hd
  refine ⟨ps', ks, hd', hck, fieldsEnc_move (fun T k hk hf => ⟨elemOf_move hT hκ hb hfo hK hf.1 hk, hf.2⟩)
    hfe ?_⟩
  rcases hck with ⟨_, rfl, fs, hfs, rfl⟩ | ⟨fs, κs, rfl, hfs, rfl⟩
  · exact hc _ _ _ hfs
  · have hk := hF s args _ hFk
    simp only [kindBelow] at hk
    exact kindsBelow_map (substKind κs) (hpc _ _ _ hfs) (kindBelow_subst hk)


variable {rf : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Id → Expr → Expr → Prop}

/-- `Sig.withElems` with other predicates of refined types. -/
@[reducible] def _root_.Inox.Encoded.Sig.withRefs (S : Sig) (ek : Nat → Kind)
    (fa : Id → List Ty → Option (List Kind × Kind)) (ta : Id → List Ty → Bool) (qt : Nat → Bool)
    (fu : Id → List Nat → Option (List Kind × Kind)) (fl tot : Id → List Nat → Bool) (fe : Nat → Bool)
    (un : Id → List Nat → Option (List Kind × Kind))
    (lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop) (et : (Nat → Ty) → Prop)
    (ky : (Nat → Ty → Prop) → Kind → Ty → Prop)
    (rf : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Id → Expr → Expr → Prop) (er : Id → Bool := S.erased) : Sig :=
  { S.withElems ek fa ta qt fu fl tot fe un lt et ky er with refine := rf }

/-- What `BaseCore` assumes in a signature with other elements gives it in `S`, where the kinds of
the elements of `S` are either the elements themselves or those of the other signature, without
functions. -/
theorem BaseCore.restrict {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {A : Id → Bool} (hA : S.fo A)
    (hE : ∀ i, S.elemKind i = .elem i ∨ (ek i = S.elemKind i ∧ foKind A (S.elemKind i) = true))
    (hqf : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hpf : elemsFo S.foElem S.paramKind = true)
    (h : BaseCore O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) inv bi eq b1 b2) :
    BaseCore O Ps P N R E T0 S inv bi eq b1 b2 :=
  { h with
    quantFo := hqf, paramFo := hpf, quot := (h.quot.mono fun s hs _ _ hr =>
      let ⟨_, hA', hk, _⟩ := h.quotFo s hs
      rel_ctors (S := S) (S' := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) rfl rfl rfl rfl hA' hr hk).sig
      (fun _ => rfl) fun _ h => h
    keyMaps := h.keyMaps.mono (fun _ h => h) (fun _ _ h => h) fun _ ⟨_, hA', hk, _⟩ _ ⟨v', hr⟩ =>
      ⟨v', rel_ctors (S := S) (S' := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er)
        rfl rfl rfl rfl hA' hr hk⟩
    kindR := fun i hi v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he] at hr; cases hr; assumption
      · refine h.kindR i hi v v' ?_
        show Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (ek i) v v'
        rw [he]; exact rel_ctors (S := S) (S' := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) rfl rfl rfl rfl hA hr hk
    relK := fun i hi v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he]; exact .elem i v v' hr
      · have := h.relK i hi v v' hr
        change Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (ek i) v v' at this
        rw [he] at this
        exact rel_ctors (S := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (S' := S) rfl rfl rfl rfl hA this hk
    keyK := fun k ⟨A', hA', hk, hF⟩ => by
      obtain ⟨E', h'⟩ := h.keyK k ⟨A', hA', hk, hF⟩
      refine ⟨E', ?_⟩
      have e : Dom (Rel O P N R E T0 S k) = Dom (Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) k) := by
        funext v
        exact propext (exists_congr fun v' =>
          ⟨fun hr => rel_ctors (S := S) (S' := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) rfl rfl rfl rfl hA' hr hk,
            fun hr => rel_ctors (S := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (S' := S) rfl rfl rfl rfl hA' hr hk⟩)
      rw [e]
      exact h' }

/-- The invariants of a sort have the same truth on values that relate alike in a signature with
other elements, at a kind without functions. -/
theorem invAlike_move {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {s : Id} {args : List Ty}
    {k : Kind} {A : Id → Bool} (hA : S.fo A) (hk : foKind A k = true)
    (h : InvAlike O Ps P N R E T0 S s args k) :
    InvAlike O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) s args k :=
  fun g hg v v' hv => h g hg v v' (rel_ctors (S := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (S' := S) rfl rfl rfl rfl hA hv hk)

/-- So do the predicates of `pred`, at kinds without functions. -/
theorem predsAlike_move {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {pred : Kind → Id → Expr → Expr → Prop} {tys tys' : List TypeBinding} {A : Id → Bool}
    (hA : S.fo A) (hk : ∀ k x p p', pred k x p p' → foKind A k = true)
    (h : PredsAlike O Ps P N R E T0 S pred tys tys') :
    PredsAlike O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) pred tys tys' :=
  fun k x p p' hp vars vars' v v' hv =>
    h k x p p' hp vars vars' v v' (rel_ctors (S := S.withRefs ek fa ta qt fu fl tot S.foElem un lt S.elemTys S.keyTy rf er) (S' := S) rfl rfl rfl rfl hA hv
      (hk k x p p' hp))


mutual
/-- `elemsFo` of a kind below `n`, where the elements below `n` are first-order in `G` as in `F`. -/
theorem elemsFo_of_below {F G : Nat → Bool} {n : Nat} (h : ∀ i, i < n → F i = true → G i = true) :
    ∀ k, kindBelow n k = true → elemsFo F k = true → elemsFo G k = true
  | .elem i, hb, e | .bag i, hb, e => h i (by simpa only [kindBelow, decide_eq_true_eq] using hb) e
  | .app _ ks, hb, e | .tuple ks, hb, e => elemsFos_of_below h ks hb e
  | .fn ks k, hb, e => by
    simp only [kindBelow, elemsFo, Bool.and_eq_true] at hb e ⊢
    exact ⟨elemsFos_of_below h ks hb.1 e.1, elemsFo_of_below h k hb.2 e.2⟩
  | .set k, hb, e => elemsFo_of_below h k hb e
  | .map k v, hb, e => by
    simp only [kindBelow, elemsFo, Bool.and_eq_true] at hb e ⊢
    exact ⟨elemsFo_of_below h k hb.1 e.1, elemsFo_of_below h v hb.2 e.2⟩
  | .int, _, _ | .bool, _, _ | .prim _, _, _ | .other _, _, _ | .prop, _, _ | .adt _, _, _ | .param _, _, _ => rfl
theorem elemsFos_of_below {F G : Nat → Bool} {n : Nat} (h : ∀ i, i < n → F i = true → G i = true) :
    ∀ ks, kindsBelow n ks = true → elemsFos F ks = true → elemsFos G ks = true
  | [], _, _ => rfl
  | k :: ks, hb, e => by
    simp only [kindsBelow, elemsFos, Bool.and_eq_true] at hb e ⊢
    exact ⟨elemsFo_of_below h k hb.1 e.1, elemsFos_of_below h ks hb.2 e.2⟩
end

/-- `BaseCore.restrict` where the other signature has other first-order elements past `n`: what
`BaseCore` assumes there gives it in `S` for the relation of the elements below `n` (`relBelow`),
where `S` has first-order elements only below `n` and the same ones as the other signature, and its
kinds below `n` are below `n`. -/
theorem BaseCore.restrictBelow {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id} {n : Nat}
    {A : Id → Bool} (hA : S.fo A)
    (hn : ∀ i, S.foElem i = true → i < n) (hfe : ∀ i, i < n → fe i = S.foElem i)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hEk : ∀ i, S.foElem i = true → kindBelow n (S.elemKind i) = true)
    (hE : ∀ i, S.elemKind i = .elem i ∨ (ek i = S.elemKind i ∧ foKind A (S.elemKind i) = true))
    (hqf : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hpf : elemsFo S.foElem S.paramKind = true) (hqF : ∀ s, S.eqs s ≠ none → Fo S (.adt s))
    (het : S.elemTys T0) {ok : Id → Bool} {ar : Id → Option Nat} {pkOk : Bool} {kp : Id → Bool}
    (hcK : ∀ c s fs, S.ctors c = some (s, fs) → keysCovs ok ar pkOk kp false (fs.map Prod.snd) = true)
    (hpcK : ∀ c s fs, S.pctors c = some (s, fs) → keysCovs ok ar pkOk kp (kp s) (fs.map Prod.snd) = true)
    (hEkK : ∀ i, S.foElem i = true → keysCov ok ar pkOk kp false (S.elemKind i) = true)
    (hkyU : ∀ k t, S.keyTy (fun i T => T = T0 i) k t → ky (fun i T => T = T0 i) k t)
    (hkyD : ∀ k t, kindBelow n k = true → othersOk ok ar pkOk false k = true →
      ky (fun i T => T = T0 i) k t → S.keyTy (fun i T => T = T0 i) k t)
    (hKA : KeyAt O N S T0) (hKP : KeyPure S T0)
    (h : BaseCore O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) inv bi eq b1 b2) :
    BaseCore O Ps P N (relBelow n R) E T0 S inv bi eq b1 b2 := by
  have hf : ∀ i, S.foElem i = true → fe i = true := fun i hi => by rw [hfe i (hn i hi)]; exact hi
  have hf' : ∀ i, i < n → fe i = true → S.foElem i = true := fun i hi h => by rw [← hfe i hi]; exact h
  have hl : ∀ i, S.foElem i = true → relBelow n R i = R i := fun i hi => relBelow_lt (hn i hi)
  have hS : (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er).fo A :=
    ⟨fun c s fs hc hA' => ⟨(hA.1 c s fs hc hA').1, elemsFos_mono hf _ (hA.1 c s fs hc hA').2⟩,
      fun c s fs hc hA' => ⟨(hA.2 c s fs hc hA').1, elemsFos_mono hf _ (hA.2 c s fs hc hA').2⟩⟩
  have fo_back : ∀ {A'}, (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er).fo A' → S.fo A' := fun hA' =>
    ⟨fun c s fs hc' hA'' => ⟨(hA'.1 c s fs hc' hA'').1,
      elemsFos_of_below hf' _ (hc c s fs hc') (hA'.1 c s fs hc' hA'').2⟩,
      fun c s fs hc' hA'' => ⟨(hA'.2 c s fs hc' hA'').1,
        elemsFos_of_below hf' _ (hpc c s fs hc') (hA'.2 c s fs hc' hA'').2⟩⟩
  have foUp : ∀ {k}, Fo S k → Fo (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) k :=
    fun ⟨A', hA', hk, hF⟩ =>
      ⟨A', ⟨fun c s fs hc hA'' => ⟨(hA'.1 c s fs hc hA'').1, elemsFos_mono hf _ (hA'.1 c s fs hc hA'').2⟩,
          fun c s fs hc hA'' => ⟨(hA'.2 c s fs hc hA'').1, elemsFos_mono hf _ (hA'.2 c s fs hc hA'').2⟩⟩,
        hk, elemsFo_mono hf _ hF⟩
  -- from `S` with `relBelow n R` to the other signature with `R`, and back
  have up : ∀ {A'} (hA' : S.fo A') {k v v'}, Rel O P N (relBelow n R) E T0 S k v v' → foKind A' k = true →
      kindBelow n k = true → Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) k v v' :=
    fun {_} hA' {k} {_} {_} hr hk hb => rel_below (S := S) (S' := S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) rfl rfl (fun i _ h => hf i h)
      (fun i hi => (relBelow_lt hi).symm) (fun _ _ => rfl) hc hpc (ok := fun _ => true) (pkOk := true)
      (kp := fun _ => true) (pa := true) (fun _ _ _ _ => keysCovs_true ar _ _) (fun _ _ _ _ => keysCovs_true ar _ _)
      (fun _ _ _ _ h => hkyU _ _ h) hA' hr hk hb (keysCov_true ar _ k)
  have down : ∀ {A'} (hA' : (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er).fo A') {k v v'},
      Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) k v v' → foKind A' k = true →
      kindBelow n k = true → keysCov ok ar pkOk kp false k = true → Rel O P N (relBelow n R) E T0 S k v v' :=
    fun hA' _ _ _ hr => rel_below (S := S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) (S' := S) rfl rfl hf'
      (fun i hi => relBelow_lt hi) (fun _ _ => rfl) hc hpc hcK hpcK hkyD hA' hr
  exact {
    sound := h.sound, typing := h.typing, names := h.names, bags := h.bags, sort := h.sort,
    wrap := h.wrap, onlyTrees := h.onlyTrees, onlyWrap := h.onlyWrap, equals := h.equals, h12 := h.h12
    counts := h.counts
    keyS := fun i hi => by rw [hl i hi]; exact h.keyS i (hf i hi)
    key := fun i hi => by rw [hl i hi]; exact h.key i (hf i hi)
    keyT := fun hn i hi => by rw [hl i hi]; exact h.keyT hn i (hf i hi)
    quot := (h.quot.mono fun s hs _ _ hr =>
      let ⟨_, hA', hk, hF⟩ := hqF s hs
      up hA' hr hk (elemsFo_below hn _ hF)).sig (fun _ => rfl) fun _ h => h
    quotFo := hqF
    flat := fun i hi hfl a a' b b' ha hb => by
      rw [hl i hi] at ha hb; exact h.flat i (hf i hi) hfl a a' b b' ha hb
    ctorS := h.ctorS, ctor := h.ctor, pctorS := h.pctorS, merge := h.merge, pctor := h.pctor
    noClosure := fun i hi v v' hr => by rw [hl i hi] at hr; exact h.noClosure i (hf i hi) v v' hr
    passed := fun i hi v v' hr => by
      by_cases hlt : i < n
      · rw [relBelow_lt hlt] at hr
        exact h.passed i (show fe i = false by rw [hfe i hlt]; exact hi) v v' hr
      · simp only [relBelow, hlt, ↓reduceIte] at hr
    quantFo := hqf, paramFo := hpf, erased := h.erased, noBag := h.noBag
    kindR := fun i hi v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he] at hr; cases hr; assumption
      · rw [hl i hi]
        refine h.kindR i (hf i hi) v v' ?_
        show Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) (ek i) v v'
        rw [he]; exact up hA hr hk (hEk i hi)
    relK := fun i hi v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he]; exact .elem i v v' hr
      · rw [hl i hi] at hr
        have := h.relK i (hf i hi) v v' hr
        change Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) (ek i) v v' at this
        rw [he] at this
        exact down hS this hk (hEk i hi) (hEkK i hi)
    keyK := fun k hF => by
      obtain ⟨E', h'⟩ := h.keyK k (foUp hF)
      obtain ⟨A', hA', hk, hF⟩ := hF
      have sub : ∀ v, Dom (Rel O P N (relBelow n R) E T0 S k) v →
          Dom (Rel O P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) k) v :=
        fun _ ⟨v', hr⟩ => ⟨v', up hA' hr hk (elemsFo_below hn k hF)⟩
      exact ⟨E', fun a b ha hb => h'.eq a b (sub a ha) (sub b hb), fun a ha => h'.refl a (sub a ha),
        fun a b ha hb => h'.symm a b (sub a ha) (sub b hb),
        fun a b c ha hb hc => h'.trans a b c (sub a ha) (sub b hb) (sub c hc)⟩
    keyAt := hKA, keyPure := hKP
    keyMaps := h.keyMaps.mono (fun _ hF => foUp hF) hkyU fun k ⟨A', hA', hk, hF⟩ _ ⟨v', hr⟩ =>
      ⟨v', up hA' hr hk (elemsFo_below hn k hF)⟩
    sortsS := h.sortsS, sortsP := h.sortsP, closed := h.closed
    ext := fun i hi a a' b b' ha hb => by
      rw [hl i hi] at ha hb; exact h.ext i (hf i hi) a a' b b' ha hb
    same := fun i hi a a' b b' ha hb => by
      rw [hl i hi] at ha hb; exact h.same i (hf i hi) a a' b b' ha hb
    sameS := fun i hi => by rw [hl i hi]; exact h.sameS i (hf i hi)
    funEq := h.funEq, elemTys := het }

/-- The invariants of a sort have the same truth on values that relate alike in a signature with
other elements past `n`, from `relBelow n R` in `S`, at a kind below `n` without functions. -/
theorem invAlike_below {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {s : Id} {args : List Ty} {n : Nat}
    {k : Kind} {A : Id → Bool} (hA : (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er).fo A) (hk : foKind A k = true)
    (hb : kindBelow n k = true) (hfe : ∀ i, i < n → fe i = S.foElem i)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    {ok : Id → Bool} {ar : Id → Option Nat} {pkOk : Bool} {kp : Id → Bool}
    (hcK : ∀ c s fs, S.ctors c = some (s, fs) → keysCovs ok ar pkOk kp false (fs.map Prod.snd) = true)
    (hpcK : ∀ c s fs, S.pctors c = some (s, fs) → keysCovs ok ar pkOk kp (kp s) (fs.map Prod.snd) = true)
    (hkyD : ∀ k t, kindBelow n k = true → othersOk ok ar pkOk false k = true →
      ky (fun i T => T = T0 i) k t → S.keyTy (fun i T => T = T0 i) k t)
    (hkc : keysCov ok ar pkOk kp false k = true)
    (h : InvAlike O Ps P N (relBelow n R) E T0 S s args k) :
    InvAlike O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) s args k :=
  fun g hg v v' hv => h g hg v v' (rel_below (S := S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) (S' := S) rfl rfl
    (fun i hi h => by rw [← hfe i hi]; exact h) (fun i hi => relBelow_lt hi) (fun _ _ => rfl) hc hpc hcK hpcK hkyD
    hA hv hk hb hkc)

/-- So do the predicates of `pred`, at kinds below `n` without functions. -/
theorem predsAlike_below {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {n : Nat}
    {pred : Kind → Id → Expr → Expr → Prop} {tys tys' : List TypeBinding} {A : Id → Bool}
    (hA : (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er).fo A)
    {ok : Id → Bool} {ar : Id → Option Nat} {pkOk : Bool} {kp : Id → Bool}
    (hk : ∀ k x p p', pred k x p p' → foKind A k = true ∧ kindBelow n k = true ∧
      keysCov ok ar pkOk kp false k = true)
    (hfe : ∀ i, i < n → fe i = S.foElem i)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hcK : ∀ c s fs, S.ctors c = some (s, fs) → keysCovs ok ar pkOk kp false (fs.map Prod.snd) = true)
    (hpcK : ∀ c s fs, S.pctors c = some (s, fs) → keysCovs ok ar pkOk kp (kp s) (fs.map Prod.snd) = true)
    (hkyD : ∀ k t, kindBelow n k = true → othersOk ok ar pkOk false k = true →
      ky (fun i T => T = T0 i) k t → S.keyTy (fun i T => T = T0 i) k t)
    (h : PredsAlike O Ps P N (relBelow n R) E T0 S pred tys tys') :
    PredsAlike O Ps P N R E T0 (S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) pred tys tys' :=
  fun k x p p' hp vars vars' v v' hv =>
    h k x p p' hp vars vars' v v' (rel_below (S := S.withRefs ek fa ta qt fu fl tot fe un lt et ky rf er) (S' := S) rfl rfl
      (fun i hi h => by rw [← hfe i hi]; exact h) (fun i hi => relBelow_lt hi) (fun _ _ => rfl) hc hpc hcK hpcK hkyD
      hA hv (hk k x p p' hp).1 (hk k x p p' hp).2.1 (hk k x p p' hp).2.2)

end Move

/-! ## The elements of `sigOf C` -/

section Coverage
variable {C : Coverage}

/-- The kinds of the elements of `sigOf C`: those of the coverage, as `base_of` reads them, then the
kinds of the types of the others. -/
noncomputable def κOf (C : Coverage) (i : Nat) : Kind :=
  if i < top C then elemKindAt C.sig i
  else if fnElem C (elemsAt C i) then .other "" else kindOf (K_of C) (elemsAt C i)

/-- What the coverage gives of the elements past its own: the kinds of their types mention only its
elements, and the kinds of the sorts that quantifiers range over and of the predicates of their
fields have no functions. -/
def belowCheck (C : Coverage) : Bool :=
  (List.range (top C)).all (fun i => kindBelow (top C) (elemKindAt C.sig i)) &&
    C.ranges.all (fun (_, _, k) => kindBelow (top C) k && foKind (foOf C.sig) k) &&
    C.sig.ctors.all (fun (_, _, fs) => kindsBelow (top C) (fs.map Prod.snd)) &&
    C.sig.pctors.all (fun (_, _, fs) => kindsBelow (top C) (fs.map Prod.snd)) &&
    C.refs.all (fun (_, _, _, _, rs) => rs.all fun (k, _, _, _) => kindBelow (top C) k && foKind (foOf C.sig) k)

theorem elemsAt_lt {i : Nat} (h : i < top C) : elemsAt C i = elemTy C.elems i := by
  simp only [elemsAt, h, ↓reduceIte]

theorem κOf_lt {i : Nat} (h : i < top C) : κOf C i = elemKindAt C.sig i := by
  simp only [κOf, h, ↓reduceIte]

theorem elems_none {i : Nat} (h : ¬ i < top C) : C.sig.elems[i]? = none :=
  List.getElem?_eq_none (by simp only [top] at h; omega)

/-- The elements past those of the coverage are of types of `okTy`, of functions (`fnElem`), or integers:
erased, without the datatypes of the encoder, and without functions where they are first-order. -/
theorem elemsAt_ge {i : Nat} (h : ¬ i < top C) :
    erase (elemsAt C i) = elemsAt C i ∧ noBag C.names (elemsAt C i) = true ∧
      ((sigOf C).foElem i = true → foKind (foOf C.sig) (kindOf (K_of C) (elemsAt C i)) = true) := by
  refine ⟨?_, noBag_elemsAt_ge h, fun hf => ?_⟩
  · simp only [elemsAt, h, ↓reduceIte]
    split
    · exact erase_erase _
    · rfl
  · have := okTy_elemsAt h hf
    simp only [okTy, Bool.and_eq_true] at this
    rw [kindOf_K]; exact this.1.1.2

/-- The kinds past the coverage of the first-order elements are those of their types. -/
theorem κOf_ge_fo {i : Nat} (h : ¬ i < top C) (hf : (sigOf C).foElem i = true) :
    κOf C i = kindOf (K_of C) (elemsAt C i) := by
  have := foElem_ge_fn h hf
  simp only [κOf, h, ↓reduceIte, this, Bool.false_eq_true]

/-- The elements past the coverage that are only passed around are of the kind `.other ""`. -/
theorem κOf_ge_passed {i : Nat} (h : ¬ i < top C) (hf : (sigOf C).foElem i = false) : κOf C i = .other "" := by
  simp only [κOf, h, ↓reduceIte, fnElem_ge h hf]

theorem sigOf_elemKind_lt {i : Nat} (h : i < top C) : (sigOf C).elemKind i = C.sig.sig.elemKind i := by
  simp only [sigOf, h, ↓reduceIte]

theorem sigOf_elemKind_ge {i : Nat} (h : ¬ i < top C) : (sigOf C).elemKind i = κOf C i := by
  simp only [sigOf, κOf, h, ↓reduceIte]

theorem fnElem_tparam (a : Id) : fnElem C (.TypeParameter a) = false := by
  simp [fnElem, okTy, noGen, noBag, foKind, bagsFo, Encoded.kindOf, K0]

theorem sig_elemKind_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.elemKind i = .elem i := by
  simp only [CSig.sig, elems_none h]

/-! ## Kinds whose keys the coverage types as `sigOf C` does -/

/-- The type parameters that the coverage types keys of: those of its first-order elements of the
kind `.other a` and the type `a`. -/
def tpOk (C : Coverage) (a : Id) : Bool :=
  (List.range (top C)).any fun j => C.sig.sig.foElem j && kindEq (C.sig.sig.elemKind j) (.other a) &&
    tyEq (elemTy C.elems j) (.TypeParameter a)

/-- Whether the coverage types keys of the kind of the type parameters of sorts as `sigOf C` does. -/
def pkOkOf (C : Coverage) : Bool := othersOk (tpOk C) C.sig.arity true false C.sig.paramKind

/-- The sorts with type arguments whose fields may put them in keys, from none, adding those with a
field that isn't of `keysCov` without type arguments in keys. -/
def kpStep (C : Coverage) (kp : Id → Bool) (s : Id) : Bool :=
  kp s || C.sig.pctors.any fun (_, s', fs) =>
    s' == s && !keysCovs (tpOk C) C.sig.arity (pkOkOf C) kp false (fs.map Prod.snd)

/-- `kpStep` as many times as there are constructors of sorts with type arguments. -/
def kpOf (C : Coverage) : Id → Bool := Nat.repeat (kpStep C) (C.sig.pctors.length + 1) (fun _ => false)

/-- The kinds of the coverage have keys of maps that the coverage types as `sigOf C` does
(`keyTy_sigOf_back`): the kinds of its elements, of the values that quantifiers range over, of the
predicates of refined types, and the fields of its constructors. -/
def keysCovCheck (C : Coverage) : Bool :=
  let K := keysCov (tpOk C) C.sig.arity (pkOkOf C) (kpOf C)
  (List.range (top C)).all (fun i => K false (C.sig.sig.elemKind i)) &&
    C.ranges.all (fun (_, _, k) => K false k) &&
    C.sig.ctors.all (fun (_, _, fs) => keysCovs (tpOk C) C.sig.arity (pkOkOf C) (kpOf C) false (fs.map Prod.snd)) &&
    C.sig.pctors.all (fun (_, s, fs) =>
      keysCovs (tpOk C) C.sig.arity (pkOkOf C) (kpOf C) (kpOf C s) (fs.map Prod.snd)) &&
    C.refs.all (fun (_, _, _, _, rs) => rs.all fun (k, _, _, _) => K false k) &&
    C.sig.preds.all (fun (_, Γ, k, _, _, _) => K false k && Γ.all fun (_, k') => K false k')

theorem kindsBelow_take {n : Nat} : ∀ (m : Nat) {ks : List Kind}, kindsBelow n ks = true →
    kindsBelow n (ks.take m) = true
  | 0, _, _ => by simp [kindsBelow]
  | _ + 1, [], _ => by simp [kindsBelow]
  | m + 1, k :: ks, h => by
    simp only [kindsBelow, Bool.and_eq_true, List.take_succ_cons] at h ⊢
    exact ⟨h.1, kindsBelow_take m h.2⟩

theorem othersOks_take {ok : Id → Bool} {ar : Id → Option Nat} {pkOk pa : Bool} : ∀ (m : Nat) {ks : List Kind},
    othersOks ok ar pkOk pa ks = true → othersOks ok ar pkOk pa (ks.take m) = true
  | 0, _, _ => by simp [othersOks]
  | _ + 1, [], _ => by simp [othersOks]
  | m + 1, k :: ks, h => by
    simp only [othersOks, Bool.and_eq_true, List.take_succ_cons] at h ⊢
    exact ⟨h.1, othersOks_take m h.2⟩

theorem kindsBelow_replicate {n : Nat} {k : Kind} (h : kindBelow n k = true) :
    ∀ m, kindsBelow n (List.replicate m k) = true
  | 0 => rfl
  | m + 1 => by simp only [List.replicate_succ, kindsBelow, Bool.and_eq_true]; exact ⟨h, kindsBelow_replicate h m⟩

theorem othersOks_replicate {ok : Id → Bool} {ar : Id → Option Nat} {pkOk pa : Bool} {k : Kind}
    (h : othersOk ok ar pkOk pa k = true) : ∀ m, othersOks ok ar pkOk pa (List.replicate m k) = true
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, othersOks, Bool.and_eq_true]; exact ⟨h, othersOks_replicate h m⟩

section Back
variable (hel : elemsOk C.plain = true) (hpk : kindBelow (top C) C.sig.paramKind = true)
include hel hpk

set_option linter.unusedSectionVars false in
mutual
/-- `keyTy_sigOf_back` on `KTy`. -/
theorem kty_sigOf_back : ∀ {k : Kind} {t : Ty},
    KTy C.sig.arity C.sig.paramKind (sigOf C).elemKind (fun i T => T = elemsAt C i ∧ keyElem C i = true) k t →
    kindBelow (top C) k = true → othersOk (tpOk C) C.sig.arity (pkOkOf C) false k = true →
    KTy C.sig.arity C.sig.paramKind C.sig.sig.elemKind
      (fun i T => T = elemsAt C i ∧ C.sig.sig.foElem i = true) k t
  | _, _, .elem (i := i) h, _, ho => by
    by_cases hi : i < top C
    · have hk : keyElem C i = true := h.2
      simp only [keyElem, hi, ↓reduceIte] at hk
      rw [show (sigOf C).elemKind i = C.sig.sig.elemKind i from sigOf_elemKind_lt hi]
      exact .elem ⟨h.1, hk⟩
    · have hk : keyElem C i = true := h.2
      simp only [keyElem, hi, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hk
      have he : (sigOf C).elemKind i = Encoded.kindOf (K0 C) (elemsAt C i) := by
        rw [sigOf_elemKind_ge hi]; simp only [κOf, hi, hk.1, ↓reduceIte, Bool.false_eq_true]; exact kindOf_K C _
      rw [he] at ho ⊢
      obtain ⟨rfl, -⟩ := h
      have hk' := keyOkK_of_others (K := K0 C) (fun _ => rfl) ho hk.2
      have := kty_kindOf (K0 C) (ek := C.sig.sig.elemKind)
        (E := fun i T => T = elemsAt C i ∧ C.sig.sig.foElem i = true) [] (fun a ha => by
          rw [subst_nil]
          simp only [erase, Encoded.kindOf, K0]
          simp only [tpOk, List.any_eq_true, List.mem_range, Bool.and_eq_true] at ha
          obtain ⟨j, hj, ⟨hf, hke⟩, hte⟩ := ha
          rw [← kindEq_eq hke]
          exact .elem ⟨by rw [elemsAt_lt hj, tyEq_eq hte], hf⟩) (K0_inner C) hk'
      simp only [subst_nil, elemsAt_erase hel] at this
      exact this
  | _, _, .elemK (i := i) h, hb, _ => by
    simp only [kindBelow, decide_eq_true_eq] at hb
    have hk : keyElem C i = true := h.2
    simp only [keyElem, hb, ↓reduceIte] at hk
    exact .elemK ⟨h.1, hk⟩
  | _, _, .refine h, hb, ho => .refine (kty_sigOf_back h hb ho)
  | _, _, .int, _, _ => .int
  | _, _, .bool, _, _ => .bool
  | _, _, .prim, _, _ => .prim
  | _, _, .bag, _, _ => .bag
  | _, _, .fn h, _, _ => .fn h
  | _, _, .tuple h, hb, ho => by
    simp only [kindBelow, othersOk] at hb ho; exact .tuple (ktys_sigOf_back h hb ho)
  | _, _, .sigma h, hb, ho => by
    simp only [kindBelow, othersOk] at hb ho; exact .sigma (ktys_sigOf_back h hb ho)
  | _, _, .set h, hb, ho => by
    simp only [kindBelow, othersOk] at hb ho; exact .set (kty_sigOf_back h hb ho)
  | _, _, .map h h', hb, ho => by
    simp only [kindBelow, othersOk, Bool.and_eq_true] at hb ho
    exact .map (kty_sigOf_back h hb.1 ho.1) (kty_sigOf_back h' hb.2 ho.2)
  | _, _, .app ha he h, hb, ho => by
    simp only [kindBelow, othersOk] at hb ho
    exact .app ha he (ktys_sigOf_back h (kindsBelow_take _ hb) (othersOks_take _ ho))
  | _, _, .adt (ts := ts) ha hp h, _, ho => by
    have ho' : othersOks (tpOk C) C.sig.arity (pkOkOf C) false (List.replicate ts.length C.sig.paramKind) = true := by
      cases ts with
      | nil => rfl
      | cons t ts =>
        have hp' : pkOkOf C = true := by simpa [othersOk, ha] using ho
        exact othersOks_replicate (by rw [hp']; exact hp') _
    exact .adt ha hp (ktys_sigOf_back h (kindsBelow_replicate hpk _) ho')
theorem ktys_sigOf_back : ∀ {ks : List Kind} {ts : List Ty},
    KTys C.sig.arity C.sig.paramKind (sigOf C).elemKind (fun i T => T = elemsAt C i ∧ keyElem C i = true) ks ts →
    kindsBelow (top C) ks = true → othersOks (tpOk C) C.sig.arity (pkOkOf C) false ks = true →
    KTys C.sig.arity C.sig.paramKind C.sig.sig.elemKind
      (fun i T => T = elemsAt C i ∧ C.sig.sig.foElem i = true) ks ts
  | _, _, .nil, _, _ => .nil
  | _, _, .cons h hs, hb, ho => by
    simp only [kindsBelow, othersOks, Bool.and_eq_true] at hb ho
    exact .cons (kty_sigOf_back h hb.1 ho.1) (ktys_sigOf_back hs hb.2 ho.2)
end

/-- The types of keys of `sigOf C` at the types of the elements, at kinds below the coverage whose
type parameters the coverage types keys of (`othersOk` at `tpOk`), are types of keys of the coverage. -/
theorem keyTy_sigOf_back {k : Kind} {t : Ty} (h : (sigOf C).keyTy (fun i T => T = elemsAt C i) k t)
    (hb : kindBelow (top C) k = true) (ho : othersOk (tpOk C) C.sig.arity (pkOkOf C) false k = true) :
    C.sig.sig.keyTy (fun i T => T = elemsAt C i) k t :=
  kty_sigOf_back hel hpk h hb ho
end Back

/-- What `keysCovCheck` gives of the coverage. -/
theorem keysCovCheck_parts (h : keysCovCheck C = true) :
    let K := keysCov (tpOk C) C.sig.arity (pkOkOf C) (kpOf C)
    (∀ i, C.sig.sig.foElem i = true → K false (C.sig.sig.elemKind i) = true) ∧
    (∀ s args k, (s, args, k) ∈ C.ranges → K false k = true) ∧
    (∀ c s fs, C.sig.sig.ctors c = some (s, fs) →
      keysCovs (tpOk C) C.sig.arity (pkOkOf C) (kpOf C) false (fs.map Prod.snd) = true) ∧
    (∀ c s fs, C.sig.sig.pctors c = some (s, fs) →
      keysCovs (tpOk C) C.sig.arity (pkOkOf C) (kpOf C) (kpOf C s) (fs.map Prod.snd) = true) ∧
    (∀ e ∈ C.refs, ∀ r ∈ e.2.2.2.2, K false r.1 = true) ∧
    (∀ e ∈ C.sig.preds, K false e.2.2.1 = true ∧ ∀ y ∈ e.2.1, K false y.2 = true) := by
  simp only [keysCovCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨he, hr⟩, hc⟩, hp⟩, hf⟩, hq⟩ := h
  refine ⟨fun i hi => he i (foElem_lt hi), fun s args k hm => hr _ hm, fun c s fs h => hc _ (lookup_mem h),
    fun c s fs h => hp _ (lookup_mem h), fun e he r hr => hf e he r hr, fun e he => ?_⟩
  exact hq e he

theorem sig_flatElem_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.flatElem i = false := by
  simp only [CSig.sig, elems_none h]

theorem sig_quant_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.quant i = false := by
  simp only [CSig.sig, elems_none h]

theorem sigOf_quant_lt {i : Nat} (h : i < top C) : (sigOf C).quant i = C.sig.sig.quant i := by
  simp only [sigOf, quantOf, h, ↓reduceIte]

/-- Quantifiers range over the elements past those of the coverage that are type parameters. -/
theorem sigOf_quant_ge {i : Nat} (h : ¬ i < top C) (hq : (sigOf C).quant i = true) :
    ∃ a, elemsAt C i = .TypeParameter a ∧ κOf C i = .other a := by
  simp only [sigOf, quantOf, h, ↓reduceIte] at hq
  cases he : elemsAt C i with
  | TypeParameter a =>
    refine ⟨a, rfl, ?_⟩
    simp only [he, isTParam] at hq
    simp only [κOf, h, ↓reduceIte, he, fnElem_tparam, Bool.false_eq_true]
    simp only [Encoded.kindOf, K_of, K0]
  | _ => simp [he, isTParam] at hq

/-- The sorts without functions of the coverage are without functions in `sigOf C`. -/
theorem sigOf_fo {A : Id → Bool} (h : C.sig.sig.fo A) : (sigOf C).fo A :=
  ⟨fun c s fs hc hA => ⟨(h.1 c s fs hc hA).1, elemsFos_mono (fun _ => foElem_sigOf) _ (h.1 c s fs hc hA).2⟩,
    fun c s fs hc hA => ⟨(h.2 c s fs hc hA).1, elemsFos_mono (fun _ => foElem_sigOf) _ (h.2 c s fs hc hA).2⟩⟩


variable (hel : elemsOk C.plain = true)
include hel


/-- The kinds of the first-order elements of `sigOf C` have first-order elements. -/
theorem elemsFo_κOf (i : Nat) (hi : (sigOf C).foElem i = true) : elemsFo (sigOf C).foElem (κOf C i) = true := by
  by_cases hlt : i < top C
  · rw [κOf_lt hlt]
    rw [sigOf_foElem_lt hlt] at hi
    exact elemsFo_mono (fun _ => foElem_sigOf) _ ((foElemsOk_sound (foElemsOk_of hel)).2.1 i hi)
  · rw [κOf_ge_fo hlt hi]
    have := okTy_elemsAt hlt hi
    simp only [okTy, Bool.and_eq_true, Bool.or_eq_true] at this
    exact elemsFo_kindOf _ this.1.2 this.2

/-- The elements that `sigOf C` only passes around are of kinds of `passedKind`. -/
theorem passed_κOf (i : Nat) (hi : (sigOf C).foElem i = false) : passedKind (κOf C i) = true := by
  by_cases hlt : i < top C
  · rw [κOf_lt hlt]
    rw [sigOf_foElem_lt hlt] at hi
    exact ((foElemsOk_sound (foElemsOk_of hel)).1 i hi).1
  · rw [κOf_ge_passed hlt hi]; rfl

/-- The elements that quantifiers range over in `sigOf C` are first-order, and so are those of
their kinds. -/
theorem quantFo_sigOf (i : Nat) (hq : (sigOf C).quant i = true) :
    (sigOf C).foElem i = true ∧ elemsFo (sigOf C).foElem ((sigOf C).elemKind i) = true := by
  by_cases hlt : i < top C
  · rw [sigOf_quant_lt hlt] at hq
    obtain ⟨h1, h2⟩ := quant_fo hel i hq
    rw [sigOf_foElem_lt hlt, sigOf_elemKind_lt hlt]
    exact ⟨h1, elemsFo_mono (fun _ => foElem_sigOf) _ h2⟩
  · obtain ⟨a, he, _⟩ := sigOf_quant_ge hlt hq
    have hf : (sigOf C).foElem i = true := foElem_ge hlt (by rw [he]; exact fnElem_tparam a)
    rw [sigOf_elemKind_ge hlt]
    refine ⟨hf, ?_⟩
    exact elemsFo_κOf hel i hf

theorem quant_fo_plain (i : Nat) (hq : C.sig.noPreds.sig.quant i = true) :
    C.sig.noPreds.sig.foElem i = true ∧
      elemsFo C.sig.noPreds.sig.foElem (C.sig.noPreds.sig.elemKind i) = true :=
  quant_fo hel i hq

theorem elemsFo_elemKind_sigOf (i : Nat) (hi : (sigOf C).foElem i = true) :
    elemsFo (sigOf C).foElem ((sigOf C).elemKind i) = true := by
  by_cases hlt : i < top C
  · rw [sigOf_elemKind_lt hlt]
    rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
    · rw [show C.sig.sig.elemKind i = .elem i from h]; exact hi
    · rw [show C.sig.sig.elemKind i = elemKindAt C.sig i from h, ← κOf_lt hlt]; exact elemsFo_κOf hel i hi
  · rw [sigOf_elemKind_ge hlt]; exact elemsFo_κOf hel i hi

theorem paramFo_sigOf : elemsFo (sigOf C).foElem (sigOf C).paramKind = true :=
  elemsFo_mono (fun _ => foElem_sigOf) _ (foElemsOk_sound (foElemsOk_of hel)).2.2

end Coverage

/-- The sorts without functions don't depend on the predicates of refined types. -/
theorem foOf_noPreds (S : CSig) : foOf S.noPreds = foOf S := by
  have h : ∀ n A, foSorts.go S.noPreds n A = foSorts.go S n A := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro A
      rw [foSorts.go, foSorts.go]
      simp only [ih]
      rfl
  funext s
  exact congrArg (fun A : List Id => !S.allCtors.any (fun e => e.2.1 == s) || A.contains s) (h _ _)

/-- `sigOf C` without the predicates of refined types. -/
noncomputable def bareOf (C : Coverage) : Sig := { sigOf C with refine := C.sig.noPreds.sig.refine }

/-- What has no functions in the signature of the coverage has none in `bareOf`, whose elements past
the coverage are first-order but for those of `fnElem`. -/
theorem bareOf_fo {C : Coverage} {k : Kind} (h : Fo C.sig.sig k) : Fo (bareOf C) k := by
  obtain ⟨A, ⟨h1, h2⟩, hk, he⟩ := h
  have hm : ∀ i, C.sig.sig.foElem i = true → (bareOf C).foElem i = true := fun i hi => by
    show (sigOf C).foElem i = true
    rw [sigOf_foElem_lt (foElem_lt hi)]; exact hi
  exact ⟨A, ⟨fun c s fs hc hs => ⟨(h1 c s fs hc hs).1, elemsFos_mono hm _ (h1 c s fs hc hs).2⟩,
    fun c s fs hc hs => ⟨(h2 c s fs hc hs).1, elemsFos_mono hm _ (h2 c s fs hc hs).2⟩⟩, hk,
    elemsFo_mono hm _ he⟩


/-- The typing in the encoded program at the encodings of the types of elements that quantifiers may
range over is determined. -/
def ElemsFixed (O : Oracle) (C : Coverage) (Re : InputRead) : Prop :=
  ∀ T k, ElemOf (bareOf C) C.names (fun _ => false) (fun s args k => (s, args, k) ∈ C.ranges) (elemsAt C)
    (κOf C) T k → erase T = T → noBag C.names T = true → ∀ n, Fixed O Re.program (encTy C.names T) n

/-- An encoded type that `walk` drops the inner keys of, of a type without the datatype of the encoder, is that of
a bag. -/
theorem enc_wbag {N : Names} {T A : Ty} (hn : noBag N T = true) (h : encTy N T = .ADTType N.wbag [A]) :
    ∃ B, T = .BagType B ∧ encTy N B = A := by
  have e := dec_enc N T hn
  rw [h] at e
  simp only [Encoded.decTy, ↓reduceIte] at e
  subst e
  simp only [encTy, Ty.ADTType.injEq, List.cons.injEq, and_true, true_and] at h
  exact ⟨_, rfl, h⟩

/-- `Base.dropKey` at `bareOf C`, from the one at the elements of the coverage (`dropKeysCheck`). -/
theorem dropKey_bareOf {C : Coverage} (hel : elemsOk C.plain = true) (hbl : belowCheck C = true)
    (hdk : ∀ d, C.sig.sig.drop = some d → ∀ i, C.sig.sig.foElem i = true → ∀ A,
      Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (elemTy C.elems i)) = some (d, A) →
      ∃ j, C.sig.sig.elemKind i = .bag j ∧ encTy C.names (elemTy C.elems j) = A) :
    ∀ d, (bareOf C).drop = some d → ∀ i, (bareOf C).foElem i = true → ∀ A,
      Inox.Bags.innerOf C.names d (bareOf C).dropTys (encTy C.names (elemsAt C i)) = some (d, A) →
      ∃ j, (bareOf C).elemKind i = .bag j ∧ encTy C.names (elemsAt C j) = A := by
  intro d hd i hi A hA
  by_cases hlt : i < top C
  · have hf : C.sig.sig.foElem i = true := by rw [← sigOf_foElem_lt hlt]; exact hi
    rw [elemsAt_lt hlt] at hA
    obtain ⟨j, hj, e⟩ := hdk d hd i hf A hA
    have hjt : j < top C := by
      simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
      have hb := hbl.1.1.1.1 i hlt
      rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · change C.sig.sig.elemKind i = _ at h
        rw [h] at hj; cases hj
      · change C.sig.sig.elemKind i = elemKindAt C.sig i at h
        rw [← h, hj] at hb
        simpa [kindBelow] using hb
    refine ⟨j, ?_, by rw [elemsAt_lt hjt]; exact e⟩
    rw [show (bareOf C).elemKind i = _ from sigOf_elemKind_lt hlt]; exact hj
  · obtain ⟨-, he0, -⟩ := innerOf_some hA
    obtain ⟨he, hn, -⟩ := elemsAt_ge (C := C) hlt
    obtain ⟨B, hB, rfl⟩ := enc_wbag hn he0
    rw [hB] at he hn
    have hBe : erase B = B := by simpa [erase] using he
    have hBn : noBag C.names B = true := by simpa [noBag] using hn
    refine ⟨bagOf C B, ?_, by rw [(elemsAt_bagOf_nb hel B hBe hBn).1]⟩
    rw [show (bareOf C).elemKind i = _ from sigOf_elemKind_ge hlt, κOf_ge_fo hlt hi, hB]
    simp only [Inox.Encoded.kindOf, hBe]; rfl

/-- The erased types of the elements of `bareOf C` for the comparison of maps: those of `tfOf` in the
coverage, those past it that key types may hold (`keyElem`), and a type parameter at the others. -/
noncomputable def tfBare (C : Coverage) (i : Nat) : Ty :=
  if i < top C then tfOf C.plain i else if keyElem C i then elemsAt C i else .TypeParameter ""

/-- The elements past the coverage that key types may hold are of `KTyF` at their kinds. -/
theorem ktyF_keyElem (hel : elemsOk C.plain = true) {i : Nat} (hi : ¬ i < top C) (hk : keyElem C i = true)
    {T : Nat → Ty} : KTyF C.sig.arity C.sig.paramKind T (κOf C i) (elemsAt C i) := by
  simp only [keyElem, hi, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hk
  have he : erase (elemsAt C i) = elemsAt C i := elemsAt_erase hel i
  have hfo : foK (κOf C i) = true := by
    have hf : (sigOf C).foElem i = true := by simp only [sigOf, hi, ↓reduceIte, hk.1, Bool.not_false]
    rw [κOf_ge_fo hi hf]; exact foKind_true ((elemsAt_ge hi).2.2 hf)
  have hκ : κOf C i = kindOf (K0 C) (erase (elemsAt C i)) := by
    simp only [κOf, hi, hk.1, Bool.false_eq_true, ↓reduceIte]; rw [he, kindOf_K]
  rw [hκ] at hfo ⊢
  have := ktyF_kindOf (K0 C) (T := T) (fun _ => rfl) (K0_inner C) hk.2 hfo
  rw [he] at this ⊢; exact this

/-- **`KeysBase` for `bareOf C`** from the checks. -/
theorem keysBase_bareOf {R0 : InputRead} (hel : elemsOk C.plain = true) (hkc : keysCheck C.plain R0 = true)
    (hA : C.sig.sig.fo (foOf C.sig)) :
    KeysBase R0.program (elemsAt C) (bareOf C) (κOf C) C.sig.arity (keyElem C) (tfBare C) := by
  have hT : ∀ j u, keyElemTyAt C.plain j = some u → tfBare C j = u := fun j u h => by
    have hf : C.plain.sig.sig.foElem j = true := by
      simp only [keyElemTyAt] at h; split at h
      · assumption
      · cases h
    have hj : j < top C := foElem_lt (C := C) hf
    simp only [tfBare, hj, ↓reduceIte]
    exact keyElemTyAt_tfOf hkc j u h
  have hlt : ∀ i, i < top C → keyElemOk C.plain i = true →
      KTyF C.sig.arity C.sig.paramKind (tfBare C) (elemKindAt C.sig i) (tfBare C i) := fun i hi h => by
    have h' := h
    simp only [keyElemOk, Bool.and_eq_true] at h'
    simp only [tfBare, hi, ↓reduceIte, tfOf, h]
    exact ktyFB_sound hT h'.2
  have hk' := hkc
  simp only [keysCheck, Bool.and_eq_true] at hk'
  have hTF : ∀ i, erase (tfBare C i) = tfBare C i := fun i => by
    simp only [tfBare, tfOf]; split
    · split
      · exact erase_erase _
      · rfl
    · split
      · exact elemsAt_erase hel _
      · rfl
  have hAb : (bareOf C).fo (foOf C.sig) := sigOf_fo hA
  refine ⟨{ keys := fun _ _ _ => Iff.rfl, tys := fun i hk => ?_, elems := fun i hk hfo => ?_,
             ctors := ctorKeysCheck_ctors_fo hk'.2 hTF rfl rfl,
             pctors := ctorKeysCheck_pctors_fo hk'.2 hTF rfl rfl },
    ValueCount.sortsInhabitedB_sound hk'.1.2, hTF, fun i => ?_⟩
  · by_cases hi : i < top C
    · have hf : C.sig.sig.foElem i = true := by simpa only [keyElem, hi, ↓reduceIte] using hk
      simp only [tfBare, hi, ↓reduceIte, tfOf, keyElemOk_fo hkc hf, elemsAt_lt hi]
      rfl
    · simp only [tfBare, hi, ↓reduceIte, hk]; exact (elemsAt_erase hel i).symm
  · by_cases hi : i < top C
    · have hf : C.sig.sig.foElem i = true := by simpa only [keyElem, hi, ↓reduceIte] using hk
      rw [show (bareOf C).elemKind i = _ from sigOf_elemKind_lt hi] at hfo ⊢
      rw [show C.sig.sig.elemKind i = C.sig.noPreds.sig.elemKind i from rfl]
      rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · rw [h]; exact .elem i
      · rw [h]; exact hlt i hi (keyElemOk_fo hkc hf)
    · rw [show (bareOf C).elemKind i = _ from sigOf_elemKind_ge hi] at hfo ⊢
      simp only [tfBare, hi, ↓reduceIte, hk]
      exact ktyF_keyElem hel hi hk
  · by_cases hi : i < top C
    · rw [κOf_lt hi]
      cases h : keyElemOk C.plain i
      · refine .inr fun j => ?_
        simp only [tfBare, hi, ↓reduceIte, tfOf, h, Bool.false_eq_true]
        rw [count_upto.eq_def]
      · refine .inl ⟨⟨_, hAb, ?_⟩, hlt i hi h⟩
        simp only [keyElemOk, Bool.and_eq_true] at h
        exact foOf_noPreds C.sig ▸ h.1.2
    · cases hk : keyElem C i
      · refine .inr fun j => ?_
        simp only [tfBare, hi, ↓reduceIte, hk, Bool.false_eq_true]
        rw [count_upto.eq_def]
      · simp only [tfBare, hi, ↓reduceIte, hk]
        refine .inl ⟨⟨_, hAb, ?_⟩, ktyF_keyElem hel hi hk⟩
        have hf : (sigOf C).foElem i = true := by
          simp only [keyElem, hi, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hk
          simp only [sigOf, hi, ↓reduceIte, hk.1, Bool.not_false]
        rw [κOf_ge_fo hi hf]; exact (elemsAt_ge hi).2.2 hf

open Inox.Local in
/-- What `Coverage.encoded` assumes of the elements of bags (`Base`), in the signature `sigOf C` of
the encoder of the coverage without the predicates of refined types (`bareOf C`) and with the elements `elemsAt C`, from the checks of the coverage and
what the programs give of its signature: the definitions of its constructors and sorts, that they
have no functions in them (`hA`, and `hqF` of the sorts with an equality) and the bags whose equality
needs no more fuel (`hf`), the functions that predicates call (`hC`), what the input gives of the sorts
with an equality (`hQ`), and the invariants (`hI`) and predicates (`hR`) of the sorts that quantifiers
range over. -/
theorem base_bareOf {O : Oracle} (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.Answered) (hSo : C.sig.sig.Ok) (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true) (hel : elemsOk C.plain = true)
    (hF : rangesCheck L.N C.sig.noPreds C.refs (elemTy C.elems) C.ranges R0.program Re.program = true)
    (hcmp : (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) = true)
    (hbl : belowCheck C = true) (hkv : keysCovCheck C = true)
    (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (hKB : KeysBase R0.program (elemsAt C) (bareOf C) (κOf C) C.sig.arity (keyElem C) (tfBare C))
    (hCK : CountsKept C.names R0.program Re.program)
    (hqF : ∀ s, C.sig.sig.eqs s ≠ none → Fo C.sig.sig (.adt s)) {V : Id → Value → Prop}
    (hQ : QuotPremises O R0.program Re.program C.names (elemsAt C) (bareOf C) (κOf C) V)
    (cS : ∀ c s fs, C.sig.sig.ctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs R0.program C.sig.sig.eqs)
    (cP : ∀ c s fs, C.sig.sig.ctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs Re.program C.sig.sig.eqs)
    (pS : ∀ c s fs, C.sig.sig.pctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs R0.program)
    (pP : ∀ c s fs, C.sig.sig.pctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs Re.program)
    (hm : ∀ f g, C.sig.sig.merge = some (f, g) → MergeIn f g (C.sig.sig.mergeTys (elemsAt C)) Re.program)
    (hd : ∀ d, C.sig.sig.drop = some d → ∃ walk, ∀ T, C.sig.sig.dropTys T = true →
      HasDrop C.names walk d (innerOf C.names d C.sig.sig.dropTys T) T Re.program ∧ closedTy T = true ∧ erase T = T)
    (hdk : ∀ d, C.sig.sig.drop = some d → ∀ i, C.sig.sig.foElem i = true → ∀ A,
      Inox.Bags.innerOf C.names d C.sig.sig.dropTys (encTy C.names (elemTy C.elems i)) = some (d, A) →
      ∃ j, C.sig.sig.elemKind i = .bag j ∧ encTy C.names (elemTy C.elems j) = A)
    (sS : SortsIn C.sig.sig.sorts C.sig.sig.invs R0.program)
    (sP : SortsIn C.sig.sig.sorts C.sig.sig.invs Re.program)
    (hA : C.sig.sig.fo (foOf C.sig))
    (hf : ∀ i, C.sig.sig.flatElem i = true → Nb C.sig.sig (elemKindAt C.sig i))
    (hI : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemsAt C)
      C.sig.noPreds.sig L.inv L.bi L.eq L.b1 L.b2 → ∀ s args k, (s, args, k) ∈ C.ranges →
        InvAlike O R0.program Re.program C.names R E (elemsAt C) C.sig.noPreds.sig s args k)
    (hR : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemsAt C)
      C.sig.noPreds.sig L.inv L.bi L.eq L.b1 L.b2 → ∀ s args tps, args.length = tps.length →
        PredsAlike O R0.program Re.program C.names R E (elemsAt C) C.sig.noPreds.sig
          (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps) (bind_types tps args [])
            (bind_types tps (encTys C.names args) []))
    (hEr : ∀ f, C.erased.contains f = true → O.Respects ∧ ∀ As,
      Inox.TypeFree.CallsErased As noGraph O R0.program f ∧ Inox.TypeFree.CallsErased As noGraph O Re.program f) :
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (bareOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (bareOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
      ElemsFixed O C Re := by
  unfold ElemsFixed
  rw [hnames] at hI hR hQ hCK ⊢
  have qlt : ∀ {i}, i < top C → (bareOf C).quant i = C.sig.sig.quant i := sigOf_quant_lt
  have elt : ∀ {i}, i < top C → (bareOf C).elemKind i = C.sig.sig.elemKind i := sigOf_elemKind_lt
  have ege : ∀ {i}, ¬ i < top C → (bareOf C).elemKind i = κOf C i := sigOf_elemKind_ge
  have eag : ∀ {i}, ¬ i < top C → (sigOf C).foElem i = true → foKind (foOf C.sig) (kindOf (K_of C) (elemsAt C i)) = true :=
    fun h => (elemsAt_ge h).2.2
  obtain ⟨hN, hP, hS, hEq, -, -, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  have okf : ∀ i, foKind (foOf C.sig) (elemKindAt C.sig i) = true := fun i =>
    foOf_noPreds C.sig ▸ (ok i).1.1.2
  have hdk' := dropKey_bareOf hel hbl hdk
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, hbf⟩ := hbl
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := hbe
  have hT : ∀ i, i < top C → elemsAt C i = elemTy C.elems i := fun i h => elemsAt_lt h
  have hκ : ∀ i, i < top C → κOf C i = elemKindAt C.sig i := fun i h => κOf_lt h
  have hE : ∀ i, C.sig.sig.elemKind i = .elem i ∨ ((bareOf C).elemKind i = C.sig.sig.elemKind i ∧
      foKind (foOf C.sig) (C.sig.sig.elemKind i) = true) := fun i => by
    by_cases hi : i < top C
    · rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · exact .inl h
      · exact .inr ⟨elt hi, h ▸ okf i⟩
    · exact .inl (sig_elemKind_ge hi)
  have hsF := sortsOf_move (S := C.sig.noPreds.sig) (er := (bareOf C).erased) (κ := elemKindAt C.sig.noPreds) (ek := (bareOf C).elemKind) (fa := (bareOf C).funsAt)
    (ta := (bareOf C).totalAt) (qt := (bareOf C).quant) (fu := (bareOf C).funs) (fl := (bareOf C).flat)
    (tot := (bareOf C).total) (fe := (bareOf C).foElem) (un := (bareOf C).unint) (lt := (bareOf C).lamTys) (et := (bareOf C).elemTys)
    (ky := (bareOf C).keyTy) (T0' := elemsAt C) (κ' := κOf C) hT hκ hbe
    (fun s args k h => (hbr _ h).1)
    (fun c s fs h => hbc _ (lookup_mem h))
    (fun c s fs h => hbp _ (lookup_mem h)) (fun _ h => foElem_sigOf h)
    (fun _ _ h => keyTy_sigOf_map (fun i T hT hf => by rw [hT, elemsAt_lt (foElem_lt hf)]) h)
    (rangesCheck_sound (S := C.sig.noPreds) hF)
  have hc0 : ∀ c s fs, C.sig.noPreds.sig.ctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbc _ (lookup_mem h)
  have hpc0 : ∀ c s fs, C.sig.noPreds.sig.pctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbp _ (lookup_mem h)
  have hEk : ∀ i, C.sig.noPreds.sig.foElem i = true → kindBelow (top C) (C.sig.noPreds.sig.elemKind i) = true :=
    fun i hi => by
      have hlt := foElem_lt (C := C) hi
      rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · rw [h]; simp only [kindBelow, decide_eq_true_eq]; exact hlt
      · rw [h]; exact hbe i hlt
  have hfe : ∀ i, i < top C → (bareOf C).foElem i = C.sig.noPreds.sig.foElem i := fun i h => sigOf_foElem_lt h
  have hqf0 : ∀ i, C.sig.noPreds.sig.quant i = true →
      C.sig.noPreds.sig.foElem i = true ∧ elemsFo C.sig.noPreds.sig.foElem (C.sig.noPreds.sig.elemKind i) = true :=
    quant_fo_plain hel
  have hpf0 : elemsFo C.sig.noPreds.sig.foElem C.sig.noPreds.sig.paramKind = true :=
    (foElemsOk_sound (foElemsOk_of hel)).2.2
  obtain ⟨kE, kR, kC, kP, kF, -⟩ := keysCovCheck_parts hkv
  have hpk : kindBelow (top C) C.sig.paramKind = true := elemsFo_below (fun i h => foElem_lt (C := C) h) _ hpf0
  have hkyU : ∀ k t, C.sig.noPreds.sig.keyTy (fun i T => T = elemsAt C i) k t →
      (bareOf C).keyTy (fun i T => T = elemsAt C i) k t := fun _ _ h => keyTy_sigOf_map (fun _ _ h _ => h) h
  have hkyD : ∀ k t, kindBelow (top C) k = true → othersOk (tpOk C) C.sig.arity (pkOkOf C) false k = true →
      (bareOf C).keyTy (fun i T => T = elemsAt C i) k t → C.sig.noPreds.sig.keyTy (fun i T => T = elemsAt C i) k t :=
    fun _ _ hb ho h => keyTy_sigOf_back hel hpk h hb ho
  have hKA := KeysK.at (CSig.keysK C.sig.noPreds) hO L.N (elemsAt C)
  have hKP := KeysK.pure (CSig.keysK C.sig.noPreds) (elemsAt C)
  exact base_exists_fixed (S := bareOf C) (κ := κOf C) (A := foOf C.sig) (oks := fun _ => false)
    hO hTW hN hP hS hW hoT hoW hEq h12 hCK hSo hC hKB
    (fun s h => let ⟨A, hA, hk, he⟩ := hqF s h; ⟨A, sigOf_fo hA, hk, elemsFo_mono (fun _ => foElem_sigOf) _ he⟩) hQ.stages cS cP pS pP hm sS sP
    (fun i => by
      by_cases hi : i < top C
      · rw [elt hi, κOf_lt hi]; exact elemKind_or (S := C.sig.noPreds) (elemOk_all hel i)
      · exact .inr (ege hi))
    (sigOf_fo hA)
    (fun i hf => ⟨by
      by_cases hi : i < top C
      · rw [κOf_lt hi]; exact okf i
      · rw [κOf_ge_fo hi hf]; exact eag hi hf, elemsFo_κOf hel i hf⟩)
    (passed_κOf hel) (quantFo_sigOf hel) (paramFo_sigOf hel)
    (fun i _ h => by
      by_cases hi : i < top C
      · rw [κOf_lt hi]; exact hf i h
      · change C.sig.sig.flatElem i = true at h
        rw [sig_flatElem_ge hi] at h; cases h)
    (fun ⟨ks, hks⟩ => by
      have hne : C.sig.cmpArgs.isEmpty = false := by
        have hks : C.sig.cmpArgs.any (kindsEq ks) = true := hks
        cases hl : C.sig.cmpArgs with
        | nil => simp [hl] at hks
        | cons => rfl
      simp only [hne, Bool.false_or, beq_iff_eq] at hcmp
      simp only [InputRead.program, ComparesFns, hcmp])
    rfl
    (fun i => Inox.Bridge.resolve_empty hO _)
    (fun i => by
      by_cases hi : i < top C
      · rw [hT i hi]; exact tyEq_eq (ok i).1.1.1.1.2
      · exact (elemsAt_ge hi).1)
    (fun i => by
      by_cases hi : i < top C
      · rw [hT i hi, ← hnames]; exact (ok i).1.1.1.2
      · rw [← hnames]; exact (elemsAt_ge hi).2.1)
    (plainSorts_none _) (plainSorts_none _) hsF (rangesCheck_moves (S := C.sig.noPreds) hF hO)
    (fun hB s args k hr =>
      invAlike_below (S := C.sig.noPreds.sig) (er := (bareOf C).erased) (sigOf_fo hA) (hbr _ hr).2 (hbr _ hr).1 hfe hc0 hpc0 kC kP hkyD
        (kR s args k hr)
        (hI (BaseCore.restrictBelow (er := (bareOf C).erased) hA (fun i h => foElem_lt (C := C) h) hfe hc0 hpc0 hEk hE hqf0 hpf0 hqF trivial
          kC kP kE hkyU hkyD hKA hKP hB) s args k hr))
    (fun hB s args _ tps _ hl => predsAlike_below (S := C.sig.noPreds.sig) (er := (bareOf C).erased) (sigOf_fo hA)
      (fun k x p p' h => by
        obtain ⟨L', rs, hm', hr'⟩ := refsFor_mem h
        exact ⟨(hbf (_, _, _, L', rs) hm' (k, x, p, p') hr').2, (hbf (_, _, _, L', rs) hm' (k, x, p, p') hr').1,
          kF (_, _, _, L', rs) hm' (k, x, p, p') hr'⟩) hfe hc0 hpc0 kC kP hkyD
      (hR (BaseCore.restrictBelow (er := (bareOf C).erased) hA (fun i h => foElem_lt (C := C) h) hfe hc0 hpc0 hEk hE hqf0 hpf0 hqF trivial
        kC kP kE hkyU hkyD hKA hKP hB) s args tps hl))
    (fun i hi => by
      by_cases hlt : i < top C
      swap
      · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hlt hi
        rw [he, hk]
        exact ⟨.tparam a, fun _ => rfl⟩
      rw [qlt hlt] at hi
      have h := (ok i).2
      simp only [show C.plain.sig.sig.quant i = true from hi, Bool.not_true, Bool.false_or] at h
      rw [Bool.and_eq_true] at h
      rw [hT i hlt, hκ i hlt]
      refine ⟨elemOf_move (S := C.plain.sig.sig) (er := (bareOf C).erased) (ek := (bareOf C).elemKind) (fa := (bareOf C).funsAt)
        (ta := (bareOf C).totalAt) (qt := (bareOf C).quant) (fu := (bareOf C).funs) (fl := (bareOf C).flat)
        (tot := (bareOf C).total) (fe := (bareOf C).foElem) (un := (bareOf C).unint)
        (lt := (bareOf C).lamTys) (et := (bareOf C).elemTys) (ky := (bareOf C).keyTy) hT hκ hbe
        (fun _ h => foElem_sigOf (C := C) h)
        (fun _ _ h => keyTy_sigOf_map (fun i T hT hf => by rw [hT, elemsAt_lt (foElem_lt hf)]) h)
        (hnames ▸ elemOfCheck_sound _ h.1) (hbe i hlt), fun he => ?_⟩
      rw [elt hlt] at he
      have h := h.2
      rwa [show C.plain.sig.sig.elemKind i = _ from he, Bool.false_or] at h)
    (fun _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h)
    (hnames ▸ hd) (hnames ▸ hdk') hEr

/-- The elements of bags relate alike whatever the predicates of refined types, as they hold no
functions. -/
theorem elems_refine {O : Oracle} {Ps P : Program} {N : Names} {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind}
    {A : Id → Bool} (hA : S.fo A) (hk : ∀ i, foKind A (κ i) = true)
    (r : (Nat → Ty → Prop) → List (Id × Kind) → Kind → Id → Expr → Expr → Prop) :
    elems O Ps P N T0 { S with refine := r } κ = elems O Ps P N T0 S κ := by
  have h : ∀ n, stage O Ps P N T0 { S with refine := r } κ n = stage O Ps P N T0 S κ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i v v'
      simp only [stage, ih]
      exact propext ⟨fun h => rel_ctors (S := { S with refine := r }) (S' := S) rfl rfl rfl rfl hA h (hk i),
        fun h => rel_ctors (S := S) (S' := { S with refine := r }) rfl rfl rfl rfl hA h (hk i)⟩
  funext i v v'
  simp only [elems, h]

/-- The kinds of the elements of `sigOf C` have no functions. -/
theorem κOf_fo {C : Coverage} (hel : elemsOk C.plain = true) {i : Nat} (hf : i < top C ∨ (sigOf C).foElem i = true) :
    foKind (foOf C.sig) (κOf C i) = true := by
  by_cases hi : i < top C
  · have ok := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at ok
    rw [κOf_lt hi, ← foOf_noPreds]
    exact ok.1.1.2
  · rw [κOf_ge_fo hi (hf.resolve_left hi)]
    exact (elemsAt_ge hi).2.2 (hf.resolve_left hi)

/-- The kind of an element of `sigOf C` is the element or has no functions. -/
theorem sigOf_elemKind_fo {C : Coverage} (hel : elemsOk C.plain = true) {i : Nat} (hf : i < top C ∨ (sigOf C).foElem i = true) :
    foKind (foOf C.sig) ((sigOf C).elemKind i) = true := by
  by_cases hi : i < top C
  · rw [sigOf_elemKind_lt hi]
    have ok := elemOk_all hel i
    rcases elemKind_or _ ok with h | h
    · change C.sig.sig.elemKind i = _ at h
      rw [h]; rfl
    · change C.sig.sig.elemKind i = elemKindAt C.sig i at h
      rw [h, ← κOf_lt hi]
      exact κOf_fo hel hf
  · rw [sigOf_elemKind_ge hi]
    exact κOf_fo hel hf

/-- `Base` at `sigOf C`, from the one without the predicates of refined types, where the sorts with an
equality are first order (`hqF`). -/
theorem base_refined {O : Oracle} {C : Coverage} (hok : C.Ok) {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}
    (hel : elemsOk C.plain = true) (hA : C.sig.sig.fo (foOf C.sig)) (hbl : belowCheck C = true)
    (hkv : keysCovCheck C = true) (hqF : ∀ s, C.sig.sig.eqs s ≠ none → Fo C.sig.sig (.adt s))
    (hFs : C.FunsDefs O Ps P (elemsAt C))
    (hB : Base O Ps P C.names R E (elemsAt C) (bareOf C) inv bi eq b1 b2) :
    Base O Ps P C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2 := by
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, -⟩, hbc⟩, hbp⟩, -⟩ := hbl
  have hc0 : ∀ c s fs, C.sig.sig.ctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbc _ (lookup_mem h)
  have hpc0 : ∀ c s fs, C.sig.sig.pctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbp _ (lookup_mem h)
  have hEk : ∀ i, C.sig.noPreds.sig.foElem i = true → kindBelow (top C) (C.sig.noPreds.sig.elemKind i) = true :=
    fun i hi => by
      have hlt := foElem_lt (C := C) hi
      rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · rw [h]; simp only [kindBelow, decide_eq_true_eq]; exact hlt
      · rw [h]; exact hbe i hlt
  have hfe : ∀ i, i < top C → (bareOf C).foElem i = C.sig.noPreds.sig.foElem i := fun i h => sigOf_foElem_lt h
  have hE : ∀ i, C.sig.noPreds.sig.elemKind i = .elem i ∨
      ((bareOf C).elemKind i = C.sig.noPreds.sig.elemKind i ∧
        foKind (foOf C.sig) (C.sig.noPreds.sig.elemKind i) = true) := fun i => by
    by_cases hi : i < top C
    · have h := sigOf_elemKind_lt hi
      exact .inr ⟨h, h ▸ sigOf_elemKind_fo hel (.inl hi)⟩
    · exact .inl (sig_elemKind_ge (C := C) hi)
  have hq : ∀ i, C.sig.sig.quant i = true → (sigOf C).quant i = true := fun i h => by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    rw [sigOf_quant_lt hi]
    exact h
  have hql : ∀ i, C.sig.sig.quant i = true → i < top C := fun i h => by
    by_contra hi
    rw [sig_quant_ge hi] at h
    cases h
  obtain ⟨kE, -, kC, kP, -, kQ⟩ := keysCovCheck_parts hkv
  have hpk : kindBelow (top C) C.sig.paramKind = true :=
    elemsFo_below (fun i h => foElem_lt (C := C) h) _ (foElemsOk_sound (foElemsOk_of hel)).2.2
  have h0 : BaseCore O Ps P C.names (relBelow (top C) R) E (elemsAt C) C.sig.noPreds.sig inv bi eq b1 b2 :=
    BaseCore.restrictBelow (S := C.sig.noPreds.sig) (er := (bareOf C).erased) (A := foOf C.sig) hA (fun i h => foElem_lt (C := C) h) hfe
      hc0 hpc0 hEk hE (quant_fo_plain hel) (foElemsOk_sound (foElemsOk_of hel)).2.2 hqF trivial kC kP kE
      (fun _ _ h => keyTy_sigOf_map (fun _ _ h _ => h) h) (fun _ _ hb ho h => keyTy_sigOf_back hel hpk h hb ho)
      (KeysK.at (CSig.keysK C.sig.noPreds) hB.sound C.names (elemsAt C)) (KeysK.pure (CSig.keysK C.sig.noPreds) (elemsAt C))
      hB.toBaseCore
  have h1 : Base O Ps P C.names (relBelow (top C) R) E (elemsAt C) C.sig.noPreds.sig inv bi eq b1 b2 :=
    { h0 with
      drop := fun d h => hB.drop d h
      dropKey := fun d h i hi A hA => by
        have hlt := foElem_lt (C := C) hi
        obtain ⟨j, hj, e⟩ := hB.dropKey d h i (by rw [hfe i hlt]; exact hi) A hA
        exact ⟨j, by rw [show (bareOf C).elemKind i = _ from sigOf_elemKind_lt hlt] at hj; exact hj, e⟩
      typed := fun i h => by rw [relBelow_lt (hql i h)]; exact hB.typed i (hq i h)
      inhab := fun i h hk => hB.inhab i (hq i h) (by
        have hi : i < top C := by
          by_contra hi
          have := sig_quant_ge (C := C) hi
          exact absurd h (by rw [show C.sig.noPreds.sig.quant i = _ from this]; exact Bool.false_ne_true)
        rwa [show (bareOf C).elemKind i = _ from sigOf_elemKind_lt hi])
      refined := fun _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h }
  have h2 := Coverage.base hok h1 hFs
  have hp := hok.2.2.2.1
  simp only [predsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hp
  refine hB.under (S' := sigOf C) (fun i hi => ⟨_, sigOf_fo hA, sigOf_elemKind_fo hel (.inr hi), elemsFo_elemKind_sigOf hel i hi⟩)
    fun Te Γ k x p p' hr tys tys' hT vars vars' hΓ v v' hv => ?_
  obtain ⟨L, hm, rfl⟩ := hr
  rcases hp with hp1 | ⟨-, hp⟩
  · rw [hp1] at hm; cases hm
  have h := hp _ hm
  simp only [predOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h3⟩, -⟩ := h
  obtain ⟨A, hA', hk⟩ := foCheck_sound h1
  have mv : ∀ {A'} (hA' : C.sig.sig.fo A') {k v v'}, Rel O P C.names R E (elemsAt C) (sigOf C) k v v' →
      foKind A' k = true → elemsFo C.sig.sig.foElem k = true →
      keysCov (tpOk C) C.sig.arity (pkOkOf C) (kpOf C) false k = true →
      Rel O P C.names (relBelow (top C) R) E (elemsAt C) C.sig.sig k v v' := fun {_} hA' {k _ _} hr hk he hkc =>
    rel_below (S := sigOf C) (S' := C.sig.sig) rfl rfl (fun i hi h => by rw [← sigOf_foElem_lt hi]; exact h)
      (fun i hi => relBelow_lt hi) (fun _ _ => rfl) hc0 hpc0 kC kP
      (fun _ _ hb ho h => keyTy_sigOf_back hel hpk h hb ho) (sigOf_fo hA') hr hk
      (elemsFo_below (fun i h => foElem_lt (C := C) h) k he) hkc
  exact h2.refined _ Γ k x p p' ⟨L, hm, rfl⟩ tys tys' (hT.mono hq) vars vars'
    (fun y ky hy => let ⟨A, hA, hk⟩ := foCheck_sound (h3 _ (mem_of_lookup' hy))
      let ⟨w, w', e1, e2, hr⟩ := hΓ y ky hy
      ⟨w, w', e1, e2, mv hA hr hk.1 hk.2 ((kQ _ hm).2 _ (mem_of_lookup' hy))⟩) v v'
    (mv hA' hv hk.1 hk.2 (kQ _ hm).1)

/-- `base_sigOf` where the coverage is checked (`coverCheck`), given its functions at the elements `elemsAt C` (`hFs`, from `funsDefs_elemsAt`) and the interpretations of the
encoded input (`hi`). The sorts with an equality are quotients by decided formulas
(`Inox.Encoded.quotsCheck`), which give what they need of the input (`Inox.Encoded.quotPremises_of_shapes`). -/
theorem coverCheck_base_sigOf {O : Oracle} (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) {L : BagLink}
    {C : Coverage} (hok : C.Ok) {R0 Re : InputRead} (h : coverCheck L C R0 Re = true)
    (hbl : belowCheck C = true) (hkv : keysCovCheck C = true)
    (hFs : C.FunsDefs O R0.program Re.program (elemsAt C)) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) :
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
      ElemsFixed O C Re := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hb⟩, hsig⟩, hel⟩, hF⟩, -⟩, hcmp⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, hm⟩, hfo⟩, hnb⟩, hc0⟩, hce⟩, hs0⟩, hse, hcnt⟩, ⟨-, hec⟩, hdk, hkc⟩ := hsig
  -- the functions of `Coverage.erased` give equivalent values at type arguments and at their erasures
  have hE : ∀ f, C.erased.contains f = true → O.Respects ∧ ∀ As,
      Inox.TypeFree.CallsErased As noGraph O R0.program f ∧ Inox.TypeFree.CallsErased As noGraph O Re.program f :=
    fun f hf => ⟨hR, fun _ => ⟨Inox.TypeFree.erasedOfAt_calls hO hR (erasedCheck_sound hec hf).1,
      Inox.TypeFree.erasedOfAt_calls hO hR (erasedCheck_sound hec hf).2⟩⟩
  have hCK : CountsKept C.names R0.program Re.program := fun _ _ ht => by
    unfold sameCount; exact Inox.Encoded.countsCheck_keys hcnt ht
  have hTe : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = elemsAt C i := by
    intro i T hm
    have h := hel
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hi := h.1.1 _ hm
    rw [elemsAt_lt (C := C) hi.1]
    exact elems_res (C := C.plain) hO hel i T hm
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  have hA : C.sig.sig.fo (foOf C.sig) := foOf_noPreds C.sig ▸ fo_of (S := C.sig.noPreds) hfo
  have hf : ∀ i, C.sig.sig.flatElem i = true → Nb C.sig.sig (elemKindAt C.sig i) := fun i hi => by
    have h := (ok i).1.2
    rw [show C.plain.sig.sig.flatElem i = true from hi, Bool.not_true, Bool.false_or] at h
    exact ⟨nbOf C.sig.noPreds, nb_of (S := C.sig.noPreds) hnb, h⟩
  have hqF := quotFo_of (S := C.sig.noPreds) hfo
  have hQ : QuotPremises O R0.program Re.program C.names (elemsAt C) (bareOf C) (κOf C)
      (QuotV O Re.program C.names (elemsAt C) (bareOf C)) :=
    quotPremises_of_shapes (S := bareOf C) hO.toSoundRest
      (quotsCheck_sound (S := C.sig.noPreds) (Ps := R0.program) (P := Re.program) hq)
      (ctors_of (S := C.sig.noPreds) hc0) (ctors_of (S := C.sig.noPreds) hce)
  obtain ⟨hB, hfx⟩ := base_bareOf hO hTW (sigOk_sound (S := C.sig) hok.1) hnames hb hel hF hcmp hbl hkv
    (Coverage.funs_parts hok hFs).2.2 (keysBase_bareOf hel hkc hA) hCK hqF hQ
    (ctors_of (S := C.sig.noPreds) hc0) (ctors_of (S := C.sig.noPreds) hce)
    (pctors_of (S := C.sig.noPreds) hc0) (pctors_of (S := C.sig.noPreds) hce)
    (fun f g h => mergeIn_of (S := C.sig.noPreds) hm hi.merges (elemsAt C) f g h)
    (drop_of_added (S := C.sig.noPreds) hm hi) (dropKey_of hdk)
    (sorts_of (S := C.sig.noPreds) hs0) (sorts_of (S := C.sig.noPreds) hse) hA hf
    (fun hB s args k hr => C.invs hok hB hFs hTe hr)
    (fun hB s args tps hl => C.fields hok hB hFs hTe (s := s) hl) hE
  refine ⟨?_, hfx⟩
  have hb := base_refined hok hel hA hbl hkv hqF hFs hB
  have hp := hok.2.2.2.1
  simp only [predsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true] at hp
  refine Base.congrFo (sigOf_fo hA)
    (fun i hi => (elems_refine_fo (S := sigOf C) (sigOf_fo hA)
      (fun i hi => ⟨κOf_fo hel (.inr hi), elemsFo_κOf hel i hi⟩) C.sig.noPreds.sig.refine i hi).symm)
    (fun i hi v v' h => elems_passed (passed_κOf hel i hi) h)
    (fun i hi => ⟨sigOf_elemKind_fo hel (.inr hi), elemsFo_elemKind_sigOf hel i hi⟩)
    (fun Te Γ k x p p' hr => ?_) hb
  obtain ⟨L, hm, rfl⟩ := hr
  rcases hp with hp1 | ⟨-, hp⟩
  · rw [hp1] at hm; cases hm
  have h := hp _ hm
  simp only [predOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h3⟩, -⟩ := h
  have lo : ∀ {k}, Fo (C.sig.low C.low C.lowAt).sig k → Fo (sigOf C) k := fun ⟨A, hA, hk, he⟩ => fo_sigOf ⟨A, hA, hk, he⟩
  exact ⟨lo (foCheck_sound h1), fun y ky hy => lo (foCheck_sound (h3 _ (mem_of_lookup' hy)))⟩

/-- The constructors of `sigOf C` have no functions in their fields, and nor do the kinds of the
elements that quantifiers range over, where the checks hold. -/
theorem coverCheck_fo_sigOf {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (h : coverCheck L C R0 Re = true) :
    (sigOf C).fo (foOf C.sig) ∧
      ∀ i, (sigOf C).quant i = true → foKind (foOf C.sig) ((sigOf C).elemKind i) = true := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfo⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsig
  exact ⟨sigOf_fo (foOf_noPreds C.sig ▸ fo_of (S := C.sig.noPreds) hfo), fun i hq => sigOf_elemKind_fo hel (.inr (quantFo_sigOf hel i hq).1)⟩

end Inox.BagInput
