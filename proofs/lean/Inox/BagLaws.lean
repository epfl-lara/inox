/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagOrder
public import Inox.FSound
public import Inox.MonoAll
import all Inox.Semantics

@[expose] public section

/-!
# The equality of the encoder of bags is an equivalence

The encoder makes a bag the class of a tree under its function `equals`, which compares the
multiplicities of the elements of both trees. Every tree of the datatype whose elements have
multiplicities of zero or more, as its invariant says, encodes a bag (`tree_enc`), so that
`equals` decides whether two trees give the same multiplicities (`tree_equal`). On these trees it
gives a Boolean with some fuel, and is reflexive, symmetric and transitive
(`equals_equivalence`): the laws that the equality of a quotient sort has to satisfy. What the
encoder makes of bag operations respects it: the function `get` (`get_congr`) and the nodes of the
operations (`node_congr`). `tree_enc`, and that a value of the type of the trees is such a tree
(`tree_of_typed`), are in `BagTyping`.
-/

namespace Inox.Bags
open Inox.Semantics Inox.Encoded

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool}

open Classical in
/-- `equals` decides whether two trees give each element the same multiplicity, which is `m`. -/
theorem tree_equal (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) :
    ∃ m : Value → Value → Int,
      (∀ t, Tree N K t → ∃ d, ∀ w, K w → Mult O P N t w d (m t w)) ∧
      ∀ s t, Tree N K s → Tree N K t → ∀ tps,
      ∃ n, call O P false n eq tps [] [s, t] =
        .Ok (.BoolV (decide (∀ w, K w → m s w = m t w))) := by
  refine ⟨fun t => if h : Tree N K t then mult E (tree_enc hO hN hP hE h).choose else fun _ => 0,
    fun t ht => ?_, fun s t hs ht tps => ?_⟩
  · simp only [dite_eq_left ht]
    exact (tree_enc hO hN hP hE ht).choose_spec.2.2
  obtain ⟨c1, e1⟩ := (tree_enc hO hN hP hE hs).choose_spec
  obtain ⟨c2, e2⟩ := (tree_enc hO hN hP hE ht).choose_spec
  obtain ⟨_, n, hn⟩ := enc_equal hO hN hP hQ h12 hE (tps := tps) c1 c2 e1 e2
  refine ⟨n, Inox.FMono.fcall_sound (Eq.trans (hn n (Int.le_refl n)) ?_)⟩
  simp only [dite_eq_left hs, dite_eq_left ht]

/-- The laws of an equivalence, of the function `f` of the program on the values of `R`: it gives
a Boolean on any two of them, with some fuel, and is reflexive, symmetric and transitive. -/
structure Equivalence (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (R : Value → Prop) :
    Prop where
  total : ∀ x y, R x → R y → ∃ n b, call O P false n f tps [] [x, y] = .Ok (.BoolV b)
  refl : ∀ x, R x → ∃ n, call O P false n f tps [] [x, x] = .Ok (.BoolV true)
  symm : ∀ x y n, R x → R y → call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    ∃ m, call O P false m f tps [] [y, x] = .Ok (.BoolV true)
  trans : ∀ x y z n n', R x → R y → R z →
    call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    call O P false n' f tps [] [y, z] = .Ok (.BoolV true) →
      ∃ m, call O P false m f tps [] [x, z] = .Ok (.BoolV true)

open Classical in
/-- The equality of the encoder of bags is an equivalence on its trees. -/
theorem equals_equivalence (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) (tps : List Ty) :
    Equivalence O P eq tps (Tree N K) := by
  obtain ⟨m, -, hm⟩ := tree_equal hO hN hP hQ h12 hE
  have holds : ∀ {x y}, Tree N K x → Tree N K y → (∀ w, K w → m x w = m y w) →
      ∃ n, call O P false n eq tps [] [x, y] = .Ok (.BoolV true) := fun {x y} hx hy h => by
    obtain ⟨n, hn⟩ := hm x y hx hy tps
    exact ⟨n, by rw [hn, decide_eq_true h]⟩
  have same : ∀ {x y n}, Tree N K x → Tree N K y →
      call O P false n eq tps [] [x, y] = .Ok (.BoolV true) → ∀ w, K w → m x w = m y w :=
    fun {x y n} hx hy h => by
      obtain ⟨n', hn⟩ := hm x y hx hy tps
      have e := call_det hO (g := false) (P := P) (f := eq) (tps := tps) (tenv := [])
        (vs := [x, y]) (n := n) (m := n') (by rw [h]; nofun) (by rw [hn]; nofun)
      rw [h, hn] at e
      simpa using e
  exact {
    total := fun x y hx hy => by
      obtain ⟨n, hn⟩ := hm x y hx hy tps
      exact ⟨n, _, hn⟩
    refl := fun x hx => holds hx hx fun _ _ => rfl
    symm := fun x y n hx hy h => holds hy hx fun w hw => (same hx hy h w hw).symm
    trans := fun x y z n n' hx hy hz h h' =>
      holds hx hz fun w hw => (same hx hy h w hw).trans (same hy hz h' w hw) }

open Classical in
/-- `equals` gives `true` exactly where the trees give each element the same multiplicity. -/
theorem equals_iff (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) (tps : List Ty) :
    ∃ m : Value → Value → Int,
      (∀ t, Tree N K t → ∃ d, ∀ w, K w → Mult O P N t w d (m t w)) ∧
      ∀ s t, Tree N K s → Tree N K t →
        ((∃ n, call O P false n eq tps [] [s, t] = .Ok (.BoolV true)) ↔
          ∀ w, K w → m s w = m t w) := by
  obtain ⟨m, hd, hm⟩ := tree_equal hO hN hP hQ h12 hE
  refine ⟨m, hd, fun s t hs ht => ?_⟩
  obtain ⟨n', hn⟩ := hm s t hs ht tps
  constructor
  · rintro ⟨n, h⟩
    have e := call_det hO (by rw [h]; nofun) (by rw [hn]; nofun)
    rw [h, hn] at e
    simpa using e
  · intro h
    exact ⟨n', by rw [hn, decide_eq_true h]⟩

/-- `get` gives an element the same multiplicity in two trees that are equal. -/
theorem get_congr (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) {tps tps' : List Ty}
    {tenv : List TypeBinding} {s t w : Value} {n : Int} (hs : Tree N K s) (ht : Tree N K t)
    (hw : K w) (h : call O P false n eq tps [] [s, t] = .Ok (.BoolV true)) :
    ∃ k m, call O P false m N.get tps' tenv [w, s] = .Ok (.IntV k) ∧
      call O P false m N.get tps' tenv [w, t] = .Ok (.IntV k) := by
  obtain ⟨m, hd, hm⟩ := equals_iff hO hN hP hQ h12 hE tps
  have e := (hm s t hs ht).1 ⟨n, h⟩ w hw
  obtain ⟨d1, h1⟩ := hd s hs
  obtain ⟨d2, h2⟩ := hd t ht
  refine ⟨m s w, max d1 d2 + 1, Inox.FMono.fcall_sound
    (get_eval hO hN hP (h1 w hw) _ tps' tenv (by omega)), ?_⟩
  rw [e]
  exact Inox.FMono.fcall_sound (get_eval hO hN hP (h2 w hw) _ tps' tenv (by omega))

/-- The nodes of an operation on trees that are equal are equal. -/
theorem node_congr (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) {tps ts ts' : List Ty}
    {op : Int} {a a' b b' : Value} {n n' : Int} (ha : Tree N K a) (ha' : Tree N K a')
    (hb : Tree N K b) (hb' : Tree N K b')
    (h : call O P false n eq tps [] [a, a'] = .Ok (.BoolV true))
    (h' : call O P false n' eq tps [] [b, b'] = .Ok (.BoolV true)) :
    ∃ m, call O P false m eq tps []
      [.ADTV N.node ts [.IntV op, a, b], .ADTV N.node ts' [.IntV op, a', b']] =
        .Ok (.BoolV true) := by
  obtain ⟨m, hd, hm⟩ := equals_iff hO hN hP hQ h12 hE tps
  have mult_node : ∀ {ts a b}, Tree N K a → Tree N K b → ∀ w, K w →
      m (.ADTV N.node ts [.IntV op, a, b]) w = combine op (m a w) (m b w) :=
    fun {ts a b} ha hb w hw => by
      obtain ⟨_, h0⟩ := hd _ (.node ts op a b ha hb)
      obtain ⟨_, h1⟩ := hd a ha
      obtain ⟨_, h2⟩ := hd b hb
      exact mult_func hO hN hP (h0 w hw) (.node ts op a b w _ _ _ _ (h1 w hw) (h2 w hw))
  refine (hm _ _ (.node ts op a b ha hb) (.node ts' op a' b' ha' hb')).2 fun w hw => ?_
  rw [mult_node ha hb w hw, mult_node ha' hb' w hw, (hm a a' ha ha').1 ⟨n, h⟩ w hw,
    (hm b b' hb hb').1 ⟨n', h'⟩ w hw]

end

end Inox.Bags
