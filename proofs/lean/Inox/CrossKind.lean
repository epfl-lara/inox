/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnBack
public import Inox.FnTyDet
public import Inox.Joined.SameMix
public import Inox.Joined.OpsAgreeOf
public import Inox.BagOrder
import all Inox.Semantics

@[expose] public section

/-!
# Functions of the input are congruent where equal arguments share an encoding

Two bags of the input that are the same may list their elements in other orders, and a function of the input might
tell them apart. The encoder makes both the same tree, so where the function has an encoding, its values at both are
those that the encoding has at the tree (`congr_cross`). The kinds whose values that are the same share their encodings
are those of `crossK`: bags, primitive values, and tuples and data of these (`CrossSorts`). Parameters of other kinds
may be next to them where functions don't tell their values that are the same apart (`congr_mix`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

mutual
/-- The kinds whose values that are the same encode alike, where those of the sorts `X` at such type arguments do. -/
def crossK (X : Id → Bool) : Kind → Bool
  | .int | .bool | .other _ | .prim _ | .bag _ | .param _ => true
  | .tuple ks => crossKs X ks
  | .adt s => X s
  | .app s ks => X s && crossKs X ks
  | _ => false
/-- `crossK` of each kind. -/
def crossKs (X : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => crossK X k && crossKs X ks
end

theorem crossKs_iff {X : Id → Bool} : ∀ {ks : List Kind}, crossKs X ks = true ↔ ∀ k ∈ ks, crossK X k = true
  | [] => by simp [crossKs]
  | k :: ks => by simp [crossKs, crossKs_iff (ks := ks)]

mutual
theorem crossK_subst {X : Id → Bool} {ks : List Kind} (h : crossKs X ks = true) :
    ∀ k, crossK X k = true → crossK X (substKind ks k) = true
  | .param i, _ => by
    simp only [substKind]
    cases hi : ks[i]? with
    | none => rfl
    | some k => exact crossKs_iff.1 h k (List.mem_of_getElem? hi)
  | .tuple ls, hk => by simp only [crossK, substKind] at hk ⊢; exact crossKs_subst h ls hk
  | .app s ls, hk => by
    simp only [crossK, substKind, Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, crossKs_subst h ls hk.2⟩
  | .int, _ | .bool, _ | .other _, _ | .prim _, _ | .bag _, _ => rfl
  | .adt _, hk => hk
  | .elem _, hk | .set _, hk | .map _ _, hk | .fn _ _, hk | .prop, hk => by simp [crossK] at hk
theorem crossKs_subst {X : Id → Bool} {ks : List Kind} (h : crossKs X ks = true) :
    ∀ ls, crossKs X ls = true → crossKs X (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, hk => by
    simp only [crossKs, substKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨crossK_subst h l hk.1, crossKs_subst h ls hk.2⟩
end

/-- The values of the sorts `X` of the program are compared by their fields, which are of kinds of `crossK`. -/
def CrossSorts (S : Sig) (Ps : Program) (X : Id → Bool) : Prop :=
  ∀ c c' s0 fs0, lookup_ctor (Inox.Joined.pCs Ps) c = .Ok (.Constructor c' s0 fs0) → ∀ s fs,
    S.ctors c = some (s, fs) ∨ S.pctors c = some (s, fs) → X s = true →
      sort_equality Ps c = none ∧ crossKs X (fs.map Prod.snd) = true

mutual
/-- The types and kinds whose values that are the same encode alike, or are told apart by no function (`cg`), or tuples
of such values. -/
def mixK (X : Id → Bool) (cg : Ty → Bool) : Ty → Kind → Bool
  | t, k => crossK X k || cg t || mixTup X cg t k
/-- `mixK` of the parts of a tuple. -/
def mixTup (X : Id → Bool) (cg : Ty → Bool) : Ty → Kind → Bool
  | .TupleType ts, .tuple ks => mixKs X cg ts ks
  | _, _ => false
/-- `mixK` of each type and kind. -/
def mixKs (X : Id → Bool) (cg : Ty → Bool) : List Ty → List Kind → Bool
  | [], [] => true
  | t :: ts, k :: ks => mixK X cg t k && mixKs X cg ts ks
  | _, _ => false
end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

open Classical in
open Inox.Joined in
/-- Data of one type that are the same, of a sort of `CrossSorts`, are of one constructor and of the same type arguments,
and have fields that are the same. -/
theorem cross_adt {X : Id → Bool} (hX : CrossSorts S Ps X) {d : Int} (hd : 0 < d) {A : Ask} {C : Id → Option (Id × List (Id × Kind))}
    (hC : ∀ {c s fs}, C c = some (s, fs) → S.ctors c = some (s, fs) ∨ S.pctors c = some (s, fs)) {c c2 s : Id}
    {fs : List (Id × Kind)} {t t2 : List Ty} {xs ys : List Value} (hs : X s = true) (hc : C c = some (s, fs)) {T : Ty}
    (ha : TCVA A Ps T (.ADTV c t xs)) (hb : TCVA A Ps T (.ADTV c2 t2 ys))
    (h : same_upto_with O O.answer Ps d (.ADTV c t xs) (.ADTV c2 t2 ys) = true) :
    c = c2 ∧ t = t2 ∧ (crossKs X (fs.map Prod.snd) = true ∧ same_upto_with O O.answer Ps d (.TupleV xs) (.TupleV ys) = true) ∧
      ∃ Fs, TCVLA A Ps Fs xs ∧ TCVLA A Ps Fs ys := by
  obtain ⟨ha, hn⟩ := tcva_to_unref T ha
  obtain ⟨hb, -⟩ := tcva_to_unref T hb
  generalize unrefTy T = T at ha hb hn
  cases ha with
  | base h => simp [baseV] at h
  | refine _ => exact absurd rfl (hn _ _ _)
  | @adt s0 tps _ _ _ Fs hF hx _ hta =>
  cases hb with
  | base h => simp [baseV] at h
  | @adt _ _ _ _ _ Gs hG hy _ htb =>
  subst hta htb
  have hl : ∃ c' fs0, lookup_ctor (pCs Ps) c = .Ok (.Constructor c' s0 fs0) := by
    unfold ctorTys at hF
    split at hF
    · next c' s' fs0 _ _ _ _ hl _ =>
      split at hF
      · next he =>
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        exact ⟨c', fs0, he.1 ▸ hl⟩
      · cases hF
    · cases hF
  obtain ⟨c', fs0, hl⟩ := hl
  obtain ⟨he, hk⟩ := hX _ _ _ _ hl _ _ (hC hc) hs
  rw [same_upto_with_answer] at h ⊢
  obtain ⟨rfl, h2⟩ := (Inox.Joined.same_adt hd he).1 h
  rw [hF] at hG
  cases hG
  exact ⟨rfl, rfl, ⟨hk, (Inox.Joined.same_tuple hd).2 h2⟩, _, hx, hy⟩

open Classical in
/-- **The values of the kinds of `crossK` that are the same in the input share their encodings.** Data of one sort may
differ in their type arguments, so they are of one type. -/
theorem cross_rel (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {X : Id → Bool} (hX : CrossSorts S Ps X) {d : Int}
    (hd : 0 < d) {A : Inox.Joined.Ask} {k : Kind} {a a' : Value} (ha : Rel O P N R E T0 S k a a') :
    crossK X k = true → ∀ {T : Ty} {b b' : Value}, Rel O P N R E T0 S k b b' → Inox.Joined.TCVA A Ps T a → Inox.Joined.TCVA A Ps T b →
      same_upto_with O O.answer Ps d a b = true → Rel O P N R E T0 S k b a' := by
  have hO := hB.sound
  induction ha with
  | int n =>
    intro _ _ b b' hb _ _ h
    cases hb with
    | int m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .int _
  | bool n =>
    intro _ _ b b' hb _ _ h
    cases hb with
    | bool m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .bool _
  | other x n =>
    intro _ _ b b' hb _ _ h
    cases hb with
    | other _ m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .other _ _
  | prim c v hv =>
    intro _ _ b b' hb _ _ h
    cases hb with
    | prim _ _ hw =>
    have : v = b := by
      rw [same_upto_leaf hd (by
        cases c <;> cases v <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at hv <;> trivial),
        decide_eq_true_iff] at h
      obtain ⟨_, h⟩ := h
      rw [prim_value_eq hO hv hw] at h
      simpa using h
    subst this
    exact .prim _ _ hv
  | bag i t xs c args hxs henc hc ht hto hfo =>
    intro _ _ b b' hb _ _ h
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 hu hto2 _ =>
    have hE := hB.keyS i hfo
    have hs := fun a b ha hb => hB.sameS i hfo a b ha hb d hd
    rw [same_upto_bag hd, counts_sub hE hs hys hxs (by simp), counts_sub hE hs hxs hys (by simp),
      bag_eq_sub hE hxs hys, decide_eq_true_iff] at h
    exact .bag i u ys c args hys ⟨henc.1, fun w w' hw => by
      obtain ⟨m, hm⟩ := henc.2 w w' hw
      exact ⟨m, by rwa [← h w ⟨_, hw⟩]⟩⟩ hc hu hto hfo
  | tupleNil => intro _ _ b b' hb _ _ _; cases hb; exact .tupleNil
  | tupleCons h1 h2 ih1 ih2 =>
    intro hk T b b' hb ta tb h
    cases hb with
    | tupleCons g1 g2 =>
    simp only [crossK, crossKs, Bool.and_eq_true] at hk ih2
    obtain ⟨Ts, e1, ta⟩ := Inox.Joined.tcva_tuple_inv ta
    obtain ⟨_, e2, tb⟩ := Inox.Joined.tcva_tuple_inv tb
    rw [e1] at e2
    cases e2
    cases ta with | cons ta1 ta2 =>
    cases tb with | cons tb1 tb2 =>
    rw [same_upto_tuple hd] at h
    simp only [all_same_upto_with, Bool.and_eq_true] at h
    exact .tupleCons (ih1 hk.1 g1 ta1 tb1 h.1)
      (ih2 hk.2 g2 (.tuple ta2) (.tuple tb2) (by rw [same_upto_tuple hd]; exact h.2))
  | adt hc hr ht ih =>
    intro hk T b b' hb ta tb h
    cases hb with
    | adt gc gr gt =>
    obtain ⟨rfl, rfl, h, hf⟩ := cross_adt (C := S.ctors) hX hd (fun h => .inl h) hk hc ta tb h
    rw [hc] at gc
    cases gc
    obtain ⟨_, t1, t2⟩ := hf
    exact .adt hc (ih (by simpa only [crossK] using h.1) gr (.tuple t1) (.tuple t2) h.2) ht
  | app hc hr ht hn ih =>
    intro hk T b b' hb ta tb h
    cases hb with
    | app gc gr gt gn =>
    simp only [crossK, Bool.and_eq_true] at hk
    obtain ⟨rfl, rfl, h, hf⟩ := cross_adt (C := S.pctors) hX hd (fun h => .inr h) hk.1 hc ta tb h
    rw [hc] at gc
    cases gc
    obtain ⟨_, t1, t2⟩ := hf
    exact .app hc (ih (by
      simp only [crossK, crossKs_iff, List.mem_map, substFields] at h ⊢
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact crossK_subst hk.2 _ (h.1 _ ⟨f, hf, rfl⟩)) gr (.tuple t1) (.tuple t2) h.2) ht hn
  | _ => intro hk; simp [crossK] at hk

/-- A value of a kind without functions is the same as itself. -/
theorem fo_same_self (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A : Id → Bool} (hA : S.fo A) {k : Kind}
    (hk : FK S A k) {a a' : Value} (ha : Rel O P N R E T0 S k a a') (d : Int) :
    same_upto_with O O.answer Ps d a a = true := by
  by_cases hd : 0 < d
  · rw [fo_same_size hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA
      (fun i hi a b ha hb d hd => hB.sameS i hi a b ha hb d hd) (sizeOf a + sizeOf a + 1) hk (by omega) (by omega)
      ⟨_, ha⟩ ⟨_, ha⟩ d hd]
    exact (rel_keyEq hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA hk.1 hk.2).refl _ ⟨_, ha⟩
  · exact same_upto_nonpos (by omega) _ _

/-- Values of `mixK` that are the same: one with the encoding of the first is the second, but where the second is the
same at a type that functions don't tell apart. -/
theorem mix_rel (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered)
    {X : Id → Bool} (hX : CrossSorts S Ps X) {A : Inox.Joined.Ask} (cg : Ty → Bool) {k : Kind}
    {a a' : Value} (ha : Rel O P N R E T0 S k a a') : ∀ {t : Ty}, mixK X cg t k = true → ∀ {b b' : Value},
      Rel O P N R E T0 S k b b' → O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
      Inox.Joined.TCVA A Ps t a → Inox.Joined.TCVA A Ps t b →
      (∀ d, same_upto_with O O.answer Ps d a b = true) →
      ∃ c, Rel O P N R E T0 S k c a' ∧ O.has_type Ps (.Env [] []) c t = true ∧
        Inox.Joined.SameMix (fun T => cg T = true) (fun v w => ∀ n, same_upto_with O O.answer Ps n v w = true) t c b := by
  have hO := hB.sound
  have base : ∀ {k : Kind} {a a' : Value}, Rel O P N R E T0 S k a a' → ∀ {t : Ty},
      crossK X k = true ∨ cg t = true → ∀ {b b' : Value},
      Rel O P N R E T0 S k b b' → O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
      Inox.Joined.TCVA A Ps t a → Inox.Joined.TCVA A Ps t b →
      (∀ d, same_upto_with O O.answer Ps d a b = true) →
      ∃ c, Rel O P N R E T0 S k c a' ∧ O.has_type Ps (.Env [] []) c t = true ∧
        Inox.Joined.SameMix (fun T => cg T = true) (fun v w => ∀ n, same_upto_with O O.answer Ps n v w = true) t c b := by
    intro k a a' ha t h b b' hb ta tb ca cb hs
    rcases h with h | h
    · exact ⟨b, cross_rel hB hX Int.one_pos ha h hb ca cb (hs 1), tb, .refl _⟩
    · exact ⟨a, ha, ta, .same h hs⟩
  have ha0 := ha
  induction ha with
  | tupleNil =>
    intro t _ b b' hb ta _ _ _ _
    cases hb
    exact ⟨_, .tupleNil, ta, .refl _⟩
  | tupleCons h1 h2 ih1 ih2 =>
    intro t hm b b' hb ta tb ca cb hs
    unfold mixK at hm
    simp only [Bool.or_eq_true] at hm
    rcases hm with hc | hm
    · exact base ha0 hc hb ta tb ca cb hs
    unfold mixTup at hm
    split at hm
    swap
    · cases hm
    next ts ks heq =>
    cases heq
    cases hb with
    | tupleCons g1 g2 =>
    cases ts with
    | nil => simp [mixKs] at hm
    | cons t ts =>
    simp only [mixKs, Bool.and_eq_true] at hm
    have split : ∀ {x : Value} {xs : List Value}, O.has_type Ps (.Env [] []) (.TupleV (x :: xs)) (.TupleType (t :: ts)) = true ↔
        O.has_type Ps (.Env [] []) x t = true ∧ O.has_type Ps (.Env [] []) (.TupleV xs) (.TupleType ts) = true := by
      intro x xs
      rw [tuple_cons_iff hO hT]
      exact ⟨fun ⟨_, _, e, h⟩ => by cases e; exact h, fun h => ⟨_, _, rfl, h⟩⟩
    have hs1 : ∀ d, same_upto_with O O.answer Ps d _ _ = true ∧ same_upto_with O O.answer Ps d (.TupleV _) (.TupleV _) = true :=
      fun d => by
        by_cases hd : 0 < d
        · have := hs d
          rw [same_upto_tuple hd] at this
          simp only [all_same_upto_with, Bool.and_eq_true] at this
          exact ⟨this.1, by rw [same_upto_tuple hd]; exact this.2⟩
        · exact ⟨same_upto_nonpos (by omega) _ _, same_upto_nonpos (by omega) _ _⟩
    obtain ⟨_, e, ca⟩ := Inox.Joined.tcva_tuple_inv ca
    cases e
    obtain ⟨_, e, cb⟩ := Inox.Joined.tcva_tuple_inv cb
    cases e
    cases ca with | cons ca1 ca2 =>
    cases cb with | cons cb1 cb2 =>
    obtain ⟨ta1, ta2⟩ := split.1 ta
    obtain ⟨tb1, tb2⟩ := split.1 tb
    obtain ⟨c, r1, t1, m1⟩ := ih1 h1 hm.1 g1 ta1 tb1 ca1 cb1 fun d => (hs1 d).1
    obtain ⟨cs, r2, t2, m2⟩ := ih2 h2 (t := .TupleType ts) (by unfold mixK; simp [mixTup, hm.2]) g2 ta2 tb2 (.tuple ca2)
      (.tuple cb2) fun d => (hs1 d).2
    obtain ⟨cs, _, rfl, -⟩ := rel_tuple_inv r2 rfl
    exact ⟨_, .tupleCons r1 r2, split.2 ⟨t1, t2⟩, .cons m1 m2⟩
  | _ =>
    intro t hm
    refine base ha0 ?_
    unfold mixK at hm
    simpa [mixTup] using hm

/-- **A function of the input with an encoding is congruent**, where it takes arguments that are one value, or the same
at types that functions don't tell apart, to the same results (`hmix`), and the parameters are of `mixK`. -/
theorem congr_mix (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hR : O.Respects)
    (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true)
    {X : Id → Bool} (hX : CrossSorts S Ps X) {A' : Inox.Joined.Ask}
    (htc : ∀ vs, O.have_types Ps (.Env [] []) vs ts = true → Inox.Joined.TCVLA A' Ps ts vs)
    {cg : Ty → Bool} (hks : mixKs X cg ts ks = true)
    (hmix : ∀ vs ws, O.have_types Ps (.Env [] []) vs ts = true → O.have_types Ps (.Env [] []) ws ts = true →
      Inox.Joined.SameMix (fun T => cg T = true) (fun v w => ∀ n, same_upto_with O O.answer Ps n v w = true) (.TupleType ts)
        (.TupleV vs) (.TupleV ws) →
      (∀ m x, apply_with O O.answer Ps true m f vs ≠ .Ok x ∧ apply_with O O.answer Ps true m f ws ≠ .Ok x) ∨
        ∃ m x y, apply_with O O.answer Ps true m f vs = .Ok x ∧ apply_with O O.answer Ps true m f ws = .Ok y ∧
          ∀ n, same_upto_with O O.answer Ps n x y = true) : O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  refine congr_back_of hB hSo hF htot hR h0 hFt hets hargs hdet hsa hsq hres hrq hf hp hA hty
    fun g' hg _ xs ys vs' ws' rv rw' tx ty _ _ hsame => ⟨ws', rw', ?_⟩
  obtain ⟨_, rz, tz, hm⟩ := mix_rel hB.toBaseCore hT hX cg rv (t := .TupleType ts)
    (by unfold mixK; simp [mixTup, hks]) rw' tx ty
    (.tuple (htc _ ((tupleV_iff hO hT).1 tx))) (.tuple (htc _ ((tupleV_iff hO hT).1 ty))) fun d => by
      by_cases hd : 0 < d
      · exact hsame d hd
      · exact same_upto_nonpos (by omega) _ _
  obtain ⟨zs, _, rfl, -⟩ := rel_tuple_inv rz rfl
  have fwd := fun {vs vs'} (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n x}
    (e : apply_with O O.answer Ps true n f vs = .Ok x) =>
    apply_fwdE hB hSo hF htot hR h0 hFt hg (Inox.Equivalent.eqv_refl _) hv
      (Inox.Equivalent.values_refl' _) hT.consistentC e
  have back := fun {vs vs'} (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true)
    (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n x}
    (e : apply_with O O.answer P true n g' vs' = .Ok x) =>
    apply_backE hB hSo hF htot hR hg (Inox.Equivalent.eqv_refl _) hv
      (Inox.Equivalent.values_refl' _) hT.consistentC (hA.imp id fun h => terminates_at hO hT h.1 h.2 tv) e
  rcases hmix zs ys ((tupleV_iff hO hT).1 tz) ((tupleV_iff hO hT).1 ty) hm with hn | ⟨m, x, y, ex, ey, hs⟩
  · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨m, x, e⟩ := back tz rz e
      exact (hn m x).1 e
    · obtain ⟨m, x, e⟩ := back ty rw' e
      exact (hn m x).2 e
  · obtain ⟨m1, x', x2, rx, qx, fx⟩ := fwd rz ex
    obtain ⟨m2, y', y2, ry, qy, fy⟩ := fwd rw' ey
    have tx := (Inox.Joined.fht_with hO hT hty hT.consistentC ex).2 ((tupleV_iff hO hT).1 tz)
    have ty := (Inox.Joined.fht_with hO hT hty hT.consistentC ey).2 ((tupleV_iff hO hT).1 ty)
    refine .inr ⟨max m1 m2, x2, y2, ⟨fx _ (Int.le_max_left ..), fy _ (Int.le_max_right ..)⟩,
      fun _ _ _ _ _ _ _ _ _ _ d => ?_⟩
    rw [← (hres _ _ _ _ rx ry tx ty).ev hO hR qx qy O.answer hT.consistentC d]
    exact hs d

/-- **A function of the input with an encoding is congruent**, where equal arguments share their encodings
(`crossK`), its results hold no functions, and it has values of their type at the arguments of its types. -/
theorem congr_cross (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hR : O.Respects)
    (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true)
    {X : Id → Bool} (hX : CrossSorts S Ps X) {A' : Inox.Joined.Ask}
    (htc : ∀ vs, O.have_types Ps (.Env [] []) vs ts = true → Inox.Joined.TCVLA A' Ps ts vs)
    {A : Id → Bool} (hfo : S.fo A) (hk : FK S A k) (hks : crossKs X ks = true) : O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  refine congr_back_of hB hSo hF htot hR h0 hFt hets hargs hdet hsa hsq hres hrq hf hp hA hty
    fun g' _ _ xs ys vs' ws' rv rw' tx ty _ _ hsame =>
      ⟨vs', cross_rel hB.toBaseCore hX Int.one_pos rv (k := .tuple ks) (by simpa only [crossK] using hks) rw'
        (.tuple (htc _ ((tupleV_iff hO hT).1 tx))) (.tuple (htc _ ((tupleV_iff hO hT).1 ty))) (hsame 1 Int.one_pos), ?_⟩
  by_cases h : ∃ n x, apply_with O O.answer P true n g' vs' = .Ok x
  · obtain ⟨n, x, h⟩ := h
    exact .inr ⟨n, x, x, ⟨h, h⟩, fun x1 x' _ _ hx _ ex _ tx _ d => by
      rw [← (hres _ _ _ _ hx hx tx tx).ev hO hR ex ex O.answer hT.consistentC d]
      exact fo_same_self hB.toBaseCore hfo hk hx d⟩
  · exact .inl fun n x => ⟨fun e => h ⟨n, x, e⟩, fun e => h ⟨n, x, e⟩⟩

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  {G : Ty → Kind → Prop} (hA : AsmsFns S Ps G) {A : Id → Bool} (hfo : S.fo A)
  (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
  (hpk : S.ParamFo A)
  (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
  {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f') {D : Bool → Id → List Ty → Kind → Prop}
  (hD : SortsAlike O Ps P N R E T0 S D)
  (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
    plain (encTy N (O.resolve tys t)))
  (hadm : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D
      (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
    (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
  (hel : ElemsSame O Ps S R E)
  (hdt : S.asms = false ∨ ∀ ts u ks k,
    FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u → ArgTy S N Te (.TupleType ts) (.tuple ks))
  (hfw : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    ∀ f, admitted O Ps (O.resolve tys (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f')
include hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw

/-- `congr_cross` and `congr_mix` at the types of `FnsTy`. -/
theorem fnTy_congr
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hA0 : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hf : S.asms = false ∨ ArgTy S N Te (.TupleType ts) (.tuple ks))
    (hts : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false (.TupleType ts) (.tuple ks))
    (hu : FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D u k)
    (ht : erase (.FunctionType ts u) = .FunctionType ts u) (hkf : argFo A (.fn ks k) = true)
    {f f' : Value} (hr : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (O.resolve tys (.FunctionType ts u)) f = true)
    (h1 : O.function_has_type Ps (.Env [] []) f (O.resolve_all tys ts) (O.resolve tys u) = true)
    (h2 : O.function_terminates Ps (.Env [] []) f (O.resolve_all tys ts) = true)
    {X : Id → Bool} (hX : CrossSorts S Ps X) {A' : Inox.Joined.Ask}
    (htc : ∀ vs, O.have_types Ps (.Env [] []) vs (O.resolve_all tys ts) = true →
      Inox.Joined.TCVLA A' Ps (O.resolve_all tys ts) vs)
    (hks : FK S A k ∧ crossKs X ks = true ∨ ∃ cg, mixKs X cg (O.resolve_all tys ts) ks = true ∧ ∀ vs ws,
      O.have_types Ps (.Env [] []) vs (O.resolve_all tys ts) = true →
      O.have_types Ps (.Env [] []) ws (O.resolve_all tys ts) = true →
      Inox.Joined.SameMix (fun T => cg T = true) (fun v w => ∀ n, same_upto_with O O.answer Ps n v w = true)
        (.TupleType (O.resolve_all tys ts)) (.TupleV vs) (.TupleV ws) →
      (∀ m x, apply_with O O.answer Ps true m f vs ≠ .Ok x ∧ apply_with O O.answer Ps true m f ws ≠ .Ok x) ∨
        ∃ m x y, apply_with O O.answer Ps true m f vs = .Ok x ∧ apply_with O O.answer Ps true m f ws = .Ok y ∧
          ∀ n, same_upto_with O O.answer Ps n x y = true) :
    O.congruent Ps f = true := by
  have hO := hB.sound
  have htf := ht
  simp only [erase, Ty.FunctionType.injEq] at ht
  simp only [argFo, Bool.and_eq_true] at hkf
  have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
  have al := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hts hp hadm hte
    (by simp only [argFo]; exact hkf.1)
  have alu := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hu hp hadm ht.2 hkf.2
  have ht1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hts hte
    (by simp only [argFo]; exact hkf.1)
  have hu1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hu ht.2 hkf.2
  have det : TypeDet O Ps (O.resolve tys (.TupleType ts)) :=
    hf.elim ht1.1 fun h => argTy_det hB hSo hC hT h hte
  rw [hO.resolve] at al ht1 det hc
  simp only [erase, Ty.TupleType.injEq] at al hc
  rcases hks with ⟨hk, hks⟩ | ⟨cg, hks, hmix⟩
  · exact congr_cross hB hSo hF htot hR (eqs_of_notBoth hA0) hFt al.1 al.2.2.1 det al.2.2.2 ht1.2 alu.2.2.2 hu1.2 hr
      (closure_params hO hr hc) (hA0.imp id fun h => ⟨h, h2⟩) h1 hX htc hfo hk hks
  · exact congr_mix hB hSo hF htot hR (eqs_of_notBoth hA0) hFt al.1 al.2.2.1 det al.2.2.2 ht1.2 alu.2.2.2 hu1.2 hr
      (closure_params hO hr hc) (hA0.imp id fun h => ⟨h, h2⟩) h1 hX htc hks hmix

end

end Inox.Encoded
