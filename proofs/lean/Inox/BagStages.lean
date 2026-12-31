/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEq
import all Inox.Semantics

@[expose] public section


/-!
# The relation of the elements of bags to what the encoder makes of them

Elements of bags may hold bags themselves, and a sort may have bags of its own values, such as
`case class Tree(children: Bag[Tree])`. The relation of elements to their encodings (`elems`) is
therefore the union of stages: the elements of the stage `n + 1` are the values of the kinds `κ i` that
relate (`Rel`) where the elements of the bags in them are of the stage `n`. The equality of the values
of a stage is decided in both programs, by that of the stage before (`stage_ok`), and values that relate
where their elements relate at some stage do so at one stage (`rel_lower`), as they hold finitely many.
-/

namespace Inox.Bags
open Inox.Semantics

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R R' : Value → Value → Prop}
  {E : Value → Value → Bool} {K K' : Value → Prop}

theorem canon_of : ∀ {xs : List BagEntry}, Canon E K xs →
    (∀ x n, BagEntry.BagEntry x n ∈ xs → K' x) → Canon E K' xs
  | [], _, _ => trivial
  | .BagEntry x n :: xs, ⟨_, h2, h3, h4⟩, h =>
    ⟨h x n (by simp), h2, h3, canon_of h4 fun y m hm => h y m (by simp [hm])⟩

theorem shape_of {t : Value} {d : Nat} {ks : List Value} (h : Shape N K t d ks) :
    (∀ k ∈ ks, K' k) → Shape N K' t d ks := by
  induction h with
  | leaf tps => exact fun _ => .leaf tps
  | elem tps k n _ => exact fun h => .elem tps k n (h k (by simp))
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    exact fun h => .node tps op l r d1 d2 ks1 ks2 (ih1 fun k hk => h k (by simp [hk]))
      (ih2 fun k hk => h k (by simp [hk]))

/-- Elements that are equal have the same multiplicity in a tree. -/
theorem shape_same (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E) {v v' w w' : Value}
    (hv : R v v') (hw : R w w') (e : E v w = true) {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N (Cod R) t d ks) : ∃ d d' m, Mult O P N t v' d m ∧ Mult O P N t w' d' m := by
  induction h with
  | leaf tps => exact ⟨0, 0, 0, .leaf tps v', .leaf tps w'⟩
  | elem tps k' n hk =>
    obtain ⟨k, hk⟩ := hk
    obtain ⟨d, h1⟩ := mult_elem (N := N) hR hk hv n tps
    obtain ⟨d', h2⟩ := mult_elem (N := N) hR hk hw n tps
    rw [← keyEq_iff hE ⟨v', hv⟩ ⟨w', hw⟩ ⟨k', hk⟩ e] at h2
    exact ⟨d, d', _, h1, h2⟩
  | node tps op l r _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨_, _, _, h1, h1'⟩ := ih1
    obtain ⟨_, _, _, h2, h2'⟩ := ih2
    exact ⟨_, _, _, .node tps op l r v' _ _ _ _ h1 h2, .node tps op l r w' _ _ _ _ h1' h2'⟩

theorem KeyRel.sub (hR : KeyRel O P R' E) (h : ∀ v v', R v v' → R' v v') : KeyRel O P R E :=
  ⟨fun a a' b b' ha hb => hR.eq a a' b b' (h _ _ ha) (h _ _ hb)⟩

/-- What encodes a bag of elements that relate by `R` encodes it where more elements relate. -/
theorem enc_lift (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hs : ∀ v v', R v v' → R' v v') (hE : KeyEq O Ps (Dom R') E) (hR : KeyRel O P R' E)
    {xs : List BagEntry} {t : Value} (hx : Canon E (Dom R) xs) (h : Enc O P N R E xs t) :
    Enc O P N R' E xs t := by
  obtain ⟨⟨d, ks, sh⟩, hm⟩ := h
  have hd : ∀ v, Dom R v → Dom R' v := fun v ⟨v', h⟩ => ⟨v', hs _ _ h⟩
  have hx' : Canon E (Dom R') xs := canon_of hx fun x n hm => hd x (canon_key hx hm)
  have hc : ∀ k' ∈ ks, Cod R k' := shape_keys sh
  have sh' : Shape N (Cod R') t d ks :=
    shape_of sh fun k' hk => let ⟨k, h⟩ := hc k' hk; ⟨k, hs _ _ h⟩
  refine ⟨⟨d, ks, sh'⟩, fun w w' hw => ?_⟩
  by_cases c : ∃ k' ∈ ks, ∃ k, R k k' ∧ E k w = true
  · obtain ⟨k', _, k, hk, e⟩ := c
    obtain ⟨_, d', m, h1, h2⟩ := shape_same hE hR (hs _ _ hk) hw e sh'
    obtain ⟨_, h3⟩ := hm k k' hk
    rw [← mult_congr hE hx' ⟨k', hs _ _ hk⟩ ⟨w', hw⟩ e, ← mult_func hO hN hP h1 h3]
    exact ⟨d', h2⟩
  · have h0 : mult E xs w = 0 := by
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨x, n, hmem, e, hn⟩ := mult_entry hne
      have hxk := canon_key hx hmem
      obtain ⟨x', hxx⟩ := hxk
      have hEr : KeyEq O Ps (Dom R) E := {
        eq := fun a b ha hb => hE.eq a b (hd a ha) (hd b hb)
        refl := fun a ha => hE.refl a (hd a ha)
        symm := fun a b ha hb => hE.symm a b (hd a ha) (hd b hb)
        trans := fun a b c ha hb hc => hE.trans a b c (hd a ha) (hd b hb) (hd c hc) }
      obtain ⟨k', hk', k, hk, e'⟩ := enc_support hO hN hP (hR.sub hs) sh hm hxx (by
        rw [mult_mem hEr hx hmem, hn]; exact hne)
      exact c ⟨k', hk', k, hk, hE.trans k x w ⟨k', hs _ _ hk⟩ ⟨x', hs _ _ hxx⟩ ⟨w', hw⟩ e' e⟩
    obtain ⟨d', m, h1, h2⟩ := shape_mult (O := O) (P := P) hR sh' hw
    by_cases hm0 : m = 0
    · rw [h0, ← hm0]; exact ⟨d', h1⟩
    · obtain ⟨k', hk', k2, hk2, e⟩ := h2 hm0
      obtain ⟨k, hk⟩ := hc k' hk'
      -- two elements with one encoding are equal
      have ek : E k k2 = true := by
        obtain ⟨m1, e1⟩ := hR.eq _ _ _ _ (hs _ _ hk) (hs _ _ hk)
        obtain ⟨m2, e2⟩ := hR.eq _ _ _ _ (hs _ _ hk) hk2
        have e1 := e1 (max m1 m2 : Nat) (by omega)
        have e2 := e2 (max m1 m2 : Nat) (by omega)
        rw [e1] at e2
        rw [← Result.Ok.inj e2]
        exact hE.refl k ⟨k', hs _ _ hk⟩
      exact absurd ⟨k', hk', k, hk, hE.trans k k2 w ⟨k', hs _ _ hk⟩ ⟨k', hk2⟩ ⟨w', hw⟩ ek e⟩ c
end

end Inox.Bags

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R R' : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {eq b1 b2 : Id}

/-- Values that relate do so where more elements relate. -/
theorem rel_lift (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    (hs : ∀ i v v', R i v v' → R' i v v') (hE : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (R' i)) (E i))
    (hR : ∀ i, S.foElem i = true → KeyRel O P (R' i) (E i)) {k : Kind} {v v' : Value}
    (h : Rel O P N R E T0 S k v v') : Rel O P N R' E T0 S k v v' := by
  induction h with
  | elem i v v' h => exact .elem i v v' (hs i _ _ h)
  | int n => exact .int n
  | bool b => exact .bool b
  | bag i t xs c args hxs henc hc ht hto hfo =>
    exact .bag i t xs c args (canon_of hxs fun x n hm =>
        let ⟨x', h⟩ := canon_key hxs hm; ⟨x', hs i _ _ h⟩)
      (enc_lift hO hN hP (hs i) (hE i hfo) (hR i hfo) hxs henc) hc ht hto hfo
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | adt h _ htps ih => exact .adt h ih htps
  | closure hub hcb Γ0 hp hT hb _ hv hv' hps hnb hty ih =>
    exact .closure hub hcb Γ0 hp hT hb ih hv hv' hps hnb hty
  | const hb _ hp ht hty ih => exact .const hb ih hp ht hty
  | prim c v h => exact .prim c v h
  | other a n => exact .other a n
  | app h _ htps hnb ih => exact .app h ih htps hnb
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hkk ihk ihw ihd =>
    exact .map kt kt' vt vt' xs xs' d d' hl ihk ihw ihd hkt hvt hkk
  | set t t' xs xs' hl _ ht ih => exact .set t t' xs xs' hl ih ht
  | prop p p' he hcl hT hd _ ih => exact .prop p p' he hcl hT hd ih

/-- Finitely many facts that hold from some stage on hold at one. -/
theorem exists_stage {α : Type _} {p : Nat → α → Prop} (hm : ∀ n m x, n ≤ m → p n x → p m x) :
    ∀ {l : List α}, (∀ x ∈ l, ∃ n, p n x) → ∃ n, ∀ x ∈ l, p n x
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | x :: l, h => by
    obtain ⟨n, hn⟩ := h x (by simp)
    obtain ⟨m, hm'⟩ := exists_stage hm fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨max n m, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hm _ _ _ (Nat.le_max_left ..) hn
    · exact hm _ _ _ (Nat.le_max_right ..) (hm' y hy)

/-- Values of a kind without functions that relate where their elements relate at some stage do so
at one. -/
theorem rel_lower (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    {St : Nat → Nat → Value → Value → Prop} (hs : ∀ n m i v v', n ≤ m → St n i v v' → St m i v v')
    (hE : ∀ n i, S.foElem i = true → KeyEq O Ps (Dom (St n i)) (E i))
    (hR : ∀ n i, S.foElem i = true → KeyRel O P (St n i) (E i))
    {A : Id → Bool} (hA : S.fo A) {k : Kind} {v v' : Value}
    (h : Rel O P N (fun i v v' => ∃ n, St n i v v') E T0 S k v v') : foKind A k = true →
      ∃ n, Rel O P N (St n) E T0 S k v v' := by
  have up : ∀ {n m k v v'}, n ≤ m → Rel O P N (St n) E T0 S k v v' →
      Rel O P N (St m) E T0 S k v v' := fun {n m k v v'} h =>
    rel_lift hO hN hP (fun i v v' => hs n m i v v' h) (hE m) (hR m)
  induction h with
  | elem i v v' h => exact fun _ => let ⟨n, h⟩ := h; ⟨n, .elem i v v' h⟩
  | int n => exact fun _ => ⟨0, .int n⟩
  | bool b => exact fun _ => ⟨0, .bool b⟩
  | bag i t xs c args hxs henc hc ht hto hfo =>
    intro _
    obtain ⟨⟨d, ks, sh⟩, hm⟩ := henc
    obtain ⟨n1, h1⟩ := exists_stage (p := fun n k' => Cod (St n i) k')
      (fun n m k' h ⟨k, hk⟩ => ⟨k, hs n m i _ _ h hk⟩) fun k' hk =>
        let ⟨k, n, h⟩ := shape_keys sh k' hk; ⟨n, k, h⟩
    obtain ⟨n2, h2⟩ := exists_stage (l := xs)
      (p := fun n e => match e with | .BagEntry x _ => Dom (St n i) x)
      (fun n m e h h' => match e, h' with | .BagEntry x _, ⟨x', hx⟩ => ⟨x', hs n m i _ _ h hx⟩)
      fun e he => match e, he with
        | .BagEntry x n, he => let ⟨x', n, h⟩ := canon_key hxs he; ⟨n, x', h⟩
    refine ⟨max n1 n2, .bag i t xs c args (canon_of hxs fun x n hx => ?_)
      ⟨⟨d, ks, shape_of sh fun k' hk => ?_⟩, fun w w' hw => hm w w' ⟨_, hw⟩⟩ hc ht hto hfo⟩
    · obtain ⟨x', hx⟩ := h2 _ hx
      exact ⟨x', hs _ _ i _ _ (Nat.le_max_right ..) hx⟩
    · obtain ⟨k, hk⟩ := h1 k' hk
      exact ⟨k, hs _ _ i _ _ (Nat.le_max_left ..) hk⟩
  | tupleNil => exact fun _ => ⟨0, .tupleNil⟩
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [foKind, foKinds, Bool.and_eq_true] at hk ihr
    obtain ⟨n, h⟩ := ih hk.1
    obtain ⟨m, h'⟩ := ihr hk.2
    exact ⟨max n m, .tupleCons (up (Nat.le_max_left ..) h) (up (Nat.le_max_right ..) h')⟩
  | adt h _ htps ih =>
    intro hk
    obtain ⟨n, h'⟩ := ih (by simpa only [foKind] using (hA.1 _ _ _ h (by simpa only [foKind] using hk)).1)
    exact ⟨n, .adt h h' htps⟩
  | closure | const | prop => intro hk; simp [foKind] at hk
  | prim c v h => exact fun _ => ⟨0, .prim c v h⟩
  | other a n => exact fun _ => ⟨0, .other a n⟩
  | app h _ htps hnb ih =>
    intro hk
    simp only [foKind, Bool.and_eq_true] at hk
    obtain ⟨n, h'⟩ := ih (by
      simp only [foKind, substFields_snd]
      exact foKinds_subst hk.2 _ (hA.2 _ _ _ h hk.1).1)
    exact ⟨n, .app h h' htps hnb⟩
  | @map kk kv kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hkk ihk ihw ihd =>
    intro hk
    simp only [foKind, Bool.and_eq_true] at hk
    obtain ⟨n, h1⟩ := exists_stage (l := xs.zip xs') (p := fun n p => match p with
        | (.MapEntry k w, .MapEntry k' w') =>
          Rel O P N (St n) E T0 S kk k k' ∧ Rel O P N (St n) E T0 S kv w w')
      (fun n m p h h' => match p, h' with
        | (.MapEntry k w, .MapEntry k' w'), ⟨h1, h2⟩ => ⟨up h h1, up h h2⟩)
      fun p hp => match p, hp with
        | (.MapEntry k w, .MapEntry k' w'), hp => by
          obtain ⟨n, h1⟩ := ihk k w k' w' hp hk.1
          obtain ⟨m, h2⟩ := ihw k w k' w' hp hk.2
          exact ⟨max n m, up (Nat.le_max_left ..) h1, up (Nat.le_max_right ..) h2⟩
    obtain ⟨m, h2⟩ := ihd hk.2
    exact ⟨max n m, .map kt kt' vt vt' xs xs' d d' hl
      (fun k w k' w' hm => up (Nat.le_max_left ..) (h1 _ hm).1)
      (fun k w k' w' hm => up (Nat.le_max_left ..) (h1 _ hm).2) (up (Nat.le_max_right ..) h2) hkt hvt hkk⟩
  | set t t' xs xs' hl _ ht ih =>
    intro hk
    simp only [foKind] at hk
    obtain ⟨n, h⟩ := exists_stage (l := xs.zip xs')
      (p := fun n p => Rel O P N (St n) E T0 S _ p.1 p.2) (fun n m p h => up h)
      fun p hp => ih p.1 p.2 hp hk
    exact ⟨n, .set t t' xs xs' hl (fun x x' hm => h (x, x') hm) ht⟩

/-- The sorts with an equality, which have no functions in them, compare the values that relate where
the elements of any stage relate with an equivalence, alike in both programs, where they compare
those of each stage with one. -/
theorem quot_stages (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P)
    {St : Nat → Nat → Value → Value → Prop} (hs : ∀ n m i v v', n ≤ m → St n i v v' → St m i v v')
    (hE : ∀ n i, S.foElem i = true → KeyEq O Ps (Dom (St n i)) (E i))
    (hR : ∀ n i, S.foElem i = true → KeyRel O P (St n i) (E i))
    (hF : ∀ s, S.eqs s ≠ none → Fo S (.adt s))
    (hq : ∀ n, QuotEqs O Ps P S (Rel O P N (St n) E T0 S)) :
    QuotEqs O Ps P S (Rel O P N (fun i v v' => ∃ n, St n i v v') E T0 S) := by
  have up : ∀ {n m k v v'}, n ≤ m → Rel O P N (St n) E T0 S k v v' →
      Rel O P N (St m) E T0 S k v v' := fun {n m k v v'} h =>
    rel_lift hO hN hP (fun i v v' => hs n m i v v' h) (hE m) (hR m)
  have low : ∀ {s}, S.eqs s ≠ none → ∀ {a a'},
      Rel O P N (fun i v v' => ∃ n, St n i v v') E T0 S (.adt s) a a' →
      ∃ n, Rel O P N (St n) E T0 S (.adt s) a a' := fun {_} he {_ _} h =>
    let ⟨_, hA, hk, _⟩ := hF _ he
    rel_lower hO hN hP hs hE hR hA h hk
  have two : ∀ {s}, S.eqs s ≠ none → ∀ {a a' b b'},
      Rel O P N (fun i v v' => ∃ n, St n i v v') E T0 S (.adt s) a a' →
      Rel O P N (fun i v v' => ∃ n, St n i v v') E T0 S (.adt s) b b' →
      ∃ n, Rel O P N (St n) E T0 S (.adt s) a a' ∧ Rel O P N (St n) E T0 S (.adt s) b b' :=
    fun {_} he {_ _ _ _} ha hb =>
      let ⟨n, h1⟩ := low he ha
      let ⟨m, h2⟩ := low he hb
      ⟨max n m, up (Nat.le_max_left ..) h1, up (Nat.le_max_right ..) h2⟩
  exact {
    total := fun s hs a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two hs ha hb; (hq n).total s hs a a' b b' h1 h2
    refl := fun s hs a a' ha => let ⟨n, h⟩ := low hs ha; (hq n).refl s hs a a' h
    symm := fun s hs a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two hs ha hb; (hq n).symm s hs a a' b b' h1 h2
    trans := fun s hs a a' b b' c c' ha hb hc =>
      let ⟨n, h1, h2⟩ := two hs ha hb
      let ⟨m, h3⟩ := low hs hc
      (hq (max n m)).trans s hs a a' b b' c c' (up (Nat.le_max_left ..) h1)
        (up (Nat.le_max_left ..) h2) (up (Nat.le_max_right ..) h3)
    same := fun s hs a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two hs ha hb; (hq n).same s hs a a' b b' h1 h2
    fuel := fun s hs B hB hb a a' b b' f r ha hb' =>
      let ⟨n, h1, h2⟩ := two hs ha hb'; (hq n).fuel s hs B hB hb a a' b b' f r h1 h2 }

/-- The elements of lists of the same length are in the pairs of their positions. -/
theorem mem_zip_both {α β : Type} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    (∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys) ∧ ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _ => ⟨nofun, nofun⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    obtain ⟨h1, h2⟩ := mem_zip_both (xs := xs) (ys := ys) (by simpa using h)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, by simp⟩
    · exact (h1 a ha).imp fun _ h => by simp [h]
    · exact ⟨x, by simp⟩
    · exact (h2 a ha).imp fun _ h => by simp [h]

/-- Values of a kind without functions have no functions in them. -/
theorem rel_noClosure {A : Id → Bool} (hA : S.fo A)
    (hR : ∀ i, S.foElem i = true → ∀ v v', R i v v' →
      contains_function v = false ∧ contains_function v' = false)
    {k : Kind} {v v' : Value}
    (h : Rel O P N R E T0 S k v v') : foKind A k = true → elemsFo S.foElem k = true →
      contains_function v = false ∧ contains_function v' = false := by
  induction h with
  | elem i v v' h => exact fun _ hF => hR i (by simpa only [elemsFo] using hF) v v' h
  | bag i t xs c args hxs henc hc ht hto hfo =>
    obtain ⟨⟨_, _, h⟩, _⟩ := henc
    have := shape_closure (fun v' ⟨v, h⟩ => (hR i hfo v v' h).2) h
    simp only [contains_function, any_contains_function, Bool.or_false] at this ⊢
    refine fun _ _ => ⟨Inox.any_no_closure_bag_iff.2 fun x n hm => ?_, this⟩
    obtain ⟨v', h⟩ := canon_key hxs hm
    exact (hR i hfo x v' h).1
  | set t t' xs xs' hl _ _ ih =>
    intro hk hF
    simp only [foKind] at hk
    simp only [elemsFo] at hF
    obtain ⟨h1, h2⟩ := mem_zip_both hl
    simp only [contains_function]
    exact ⟨Inox.any_no_closure_iff.2 fun x hx => let ⟨y, hy⟩ := h1 x hx; (ih x y hy hk hF).1,
      Inox.any_no_closure_iff.2 fun y hy => let ⟨x, hx⟩ := h2 y hy; (ih x y hx hk hF).2⟩
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ _ _ _ ihk ihw ihd =>
    intro hk hF
    simp only [foKind, Bool.and_eq_true] at hk
    simp only [elemsFo, Bool.and_eq_true] at hF
    obtain ⟨h1, h2⟩ := mem_zip_both hl
    simp only [contains_function, Bool.or_eq_false_iff]
    refine ⟨⟨Inox.any_no_closure_map_iff.2 fun x w hx => ?_, (ihd hk.2 hF.2).1⟩,
      Inox.any_no_closure_map_iff.2 fun y z hy => ?_, (ihd hk.2 hF.2).2⟩
    · obtain ⟨⟨y, z⟩, hy⟩ := h1 _ hx
      exact ⟨(ihk x w y z hy hk.1 hF.1).1, (ihw x w y z hy hk.2 hF.2).1⟩
    · obtain ⟨⟨x, w⟩, hx⟩ := h2 _ hy
      exact ⟨(ihk x w y z hx hk.1 hF.1).2, (ihw x w y z hx hk.2 hF.2).2⟩
  | tupleCons _ _ ih ihr =>
    intro hk hF
    simp only [foKind, foKinds, Bool.and_eq_true] at hk ihr
    simp only [elemsFo, elemsFos, Bool.and_eq_true] at hF ihr
    have h1 := ih hk.1 hF.1
    have h2 := ihr hk.2 hF.2
    simp only [contains_function, any_contains_function] at h2 ⊢
    simp [h1.1, h1.2, h2.1, h2.2]
  | adt h _ _ ih =>
    intro hk _
    have hc := hA.1 _ _ _ h (by simpa only [foKind] using hk)
    simpa only [contains_function] using
      ih (by simpa only [foKind] using hc.1) (by simpa only [elemsFo] using hc.2)
  | app h _ _ _ ih =>
    intro hk hF
    simp only [foKind, Bool.and_eq_true] at hk
    simpa only [contains_function] using ih (by
      simp only [foKind, substFields_snd]
      exact foKinds_subst hk.2 _ (hA.2 _ _ _ h hk.1).1) (by
      simp only [elemsFo, substFields_snd]
      exact elemsFos_subst (by simpa only [elemsFo] using hF) _ (hA.2 _ _ _ h hk.1).2)
  | closure | const | prop => intro hk; simp [foKind] at hk
  | prim c v h =>
    intro _ _
    cases c <;> cases v <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at h <;>
      simp [contains_function]
  | _ => simp [contains_function, any_contains_function]

/-- The kinds of elements that are only passed around (`Passed`): functions and type parameters. -/
def passedKind : Kind → Bool
  | .fn _ _ | .other _ => true
  | _ => false

theorem rel_passed {k : Kind} (hk : passedKind k = true) {v v' : Value}
    (h : Rel O P N R E T0 S k v v') : Passed v v' := by
  cases h <;> simp_all [passedKind, Passed]

/-! ## Stages -/

/-- The elements `i` of bags of the stage `n` and what the encoder makes of them: the values of the
kind `κ i` that relate where the elements of the bags in them are of the stage before. -/
def stage (O : Oracle) (Ps P : Program) (N : Names) (T0 : Nat → Ty) (S : Sig)
    (κ : Nat → Kind) : Nat → Nat → Value → Value → Prop
  | 0, _, _, _ => False
  | n + 1, i, v, v' =>
    Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (κ i) v v'

/-- The elements `i` of bags and what the encoder makes of them, of any stage. -/
def elems (O : Oracle) (Ps P : Program) (N : Names) (T0 : Nat → Ty) (S : Sig)
    (κ : Nat → Kind) (i : Nat) (v v' : Value) : Prop := ∃ n, stage O Ps P N T0 S κ n i v v'

variable {κ : Nat → Kind}

/-- The equality of the elements of a stage is decided in both programs, and the stages increase,
where the sorts with an equality compare the values of each stage with an equivalence, alike in both
programs (`hq`). -/
theorem stage_ok (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hW : HasWrap N eq P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hCK : CountsKept N Ps P)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs P)
    (hq : ∀ n, QuotEqs O Ps P S (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S))
    (hKM : ∀ n, KeyMaps O Ps P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S) (hKP : KeyPure S T0)
    {A : Id → Bool} (hA : S.fo A)
    (hκ : ∀ i, S.foElem i = true → foKind A (κ i) = true ∧ elemsFo S.foElem (κ i) = true)
    (hp : ∀ i, S.foElem i = false → passedKind (κ i) = true)
    (hf : ∀ i, S.foElem i = true → S.flatElem i = true → Nb S (κ i)) : ∀ n,
      EqBase O Ps P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S eq b1 b2 ∧
      ∀ i v v', stage O Ps P N T0 S κ n i v v' → stage O Ps P N T0 S κ (n + 1) i v v' := by
  intro n
  induction n with
  | zero =>
    refine ⟨{
      sound := hO, names := hN, bags := hP, wrap := hW, equals := hQ, h12 := h12, counts := hCK
      ctorS := cS, ctor := cP, pctorS := pS, pctor := pP, quot := hq 0, keyMaps := hKM 0, keyPure := hKP
      keyS := fun i _ => ?_, keyT := fun _ _ _ _ a _ h => absurd h (fun ⟨_, h⟩ => h)
      key := fun i _ => ⟨fun _ _ _ _ h => h.elim⟩
      flat := fun _ _ _ _ _ _ _ h => h.elim, passed := fun _ _ _ _ h => h.elim }, fun _ _ _ h => h.elim⟩
    have no : ∀ v, ¬ Dom (stage O Ps P N T0 S κ 0 i) v := fun _ ⟨_, h⟩ => h
    exact ⟨fun _ a _ h => absurd h (no a), fun a h => absurd h (no a), fun a _ h => absurd h (no a),
      fun a _ _ h => absurd h (no a)⟩
  | succ n ih =>
    obtain ⟨hB, up⟩ := ih
    have keyS : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (stage O Ps P N T0 S κ (n + 1) i)) (veq O Ps) :=
      fun i hi => rel_keyEq hO hB.keyS (hq n) (hKM n) cS pS hA (hκ i hi).1 (hκ i hi).2
    have keyT : (∀ s, S.eqs s = none) → ∀ i, S.foElem i = true →
        KeyAll O Ps (Dom (stage O Ps P N T0 S κ (n + 1) i)) (veq O Ps) :=
      fun h0 i hi => rel_keyAll hO hB.keyS (hB.keyT h0) h0 (hKM n) (fun c s fs h => (cS c s fs h).noEq (h0 s))
        pS hA (hκ i hi).1 (hκ i hi).2
    have at0 : ∀ (fuel : Int) i, S.foElem i = true → ∀ a a' b b' r,
        stage O Ps P N T0 S κ (n + 1) i a a' → stage O Ps P N T0 S κ (n + 1) i b b' →
        O.value_eq Ps fuel a b = .Ok r → Up (Nb S (κ i)) fuel fun f => O.value_eq P f a' b' = .Ok r :=
      fun fuel i hi a a' b b' r ha hb he => hB.value_eq a a' b b' r ha hb he
    have key : ∀ i, S.foElem i = true → KeyRel O P (stage O Ps P N T0 S κ (n + 1) i) (veq O Ps) :=
      fun i hi => ⟨fun a a' b b' ha hb => by
        obtain ⟨N0, hN0⟩ := ((keyS i hi).eq a b ⟨_, ha⟩ ⟨_, hb⟩).ev
        obtain ⟨m, _, h⟩ := at0 N0 i hi a a' b b' _ ha hb (hN0 N0 (Int.le_refl _))
        exact ⟨m.toNat, fun f hf => h f (by omega)⟩⟩
    refine ⟨{
      sound := hO, names := hN, bags := hP, wrap := hW, equals := hQ, h12 := h12, counts := hCK
      ctorS := cS, ctor := cP, pctorS := pS, pctor := pP, quot := hq (n + 1)
      keyMaps := hKM (n + 1), keyPure := hKP
      keyS := keyS, keyT := keyT, key := key
      flat := fun i hfo hi a a' b b' ha hb fuel r he => by
        obtain ⟨m, h1, h⟩ := at0 fuel i hfo a a' b b' r ha hb he
        exact h fuel (h1 (hf i hfo hi))
      passed := fun i hi v v' h => rel_passed (hp i hi) h }, fun i v v' h => ?_⟩
    exact rel_lift hO hN hP up keyS key h

/-- The kinds without functions (`foKind`) whose elements are first-order are of `NoFnKinds`. -/
theorem noFnKinds_fo {A : Id → Bool} (hA : S.fo A) :
    NoFnKinds S (fun k => foKind A k = true ∧ elemsFo S.foElem k = true) where
  fn _ _ h := by simp [foKind] at h
  elem _ h := by simpa only [elemsFo] using h.2
  prop h := by simp [foKind] at h
  tuple _ _ h := by
    simp only [foKind, foKinds, elemsFo, elemsFos, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  adt c s fs hc h := by
    have := hA.1 c s fs hc (by simpa only [foKind] using h.1)
    exact ⟨by simpa only [foKind] using this.1, by simpa only [elemsFo] using this.2⟩
  app c s fs ks hc h := by
    obtain ⟨h1, h3⟩ := h
    simp only [foKind, Bool.and_eq_true] at h1
    exact ⟨by simp only [foKind, substFields_snd]; exact foKinds_subst h1.2 _ (hA.2 _ _ _ hc h1.1).1,
      by simp only [elemsFo, substFields_snd]
         exact elemsFos_subst (by simpa only [elemsFo] using h3) _ (hA.2 _ _ _ hc h1.1).2⟩
  map _ _ h := by
    simp only [foKind, elemsFo, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  set _ h := ⟨by simpa only [foKind] using h.1, by simpa only [elemsFo] using h.2⟩

/-- The equality of values of a program respects their equivalence, where the oracle does. -/
theorem veq_ev_eq (hR : O.Respects) {a b a' b' : Value} (ha : Inox.Equivalent.EV a a')
    (hb : Inox.Equivalent.EV b b') : veq O P a' b' = veq O P a b := by
  unfold veq
  congr 1
  exact propext (exists_congr fun fuel => by rw [Inox.Equivalent.value_eq_eq (P := P) (fuel := fuel) hR ha hb])

/-- **The elements of bags of every stage respect the equivalence of values**, where they are
first-order: their kinds have no functions. -/
theorem stage_ev (hR : O.Respects) {A : Id → Bool} (hA : S.fo A)
    (hfo : ∀ i, S.foElem i = true → foKind A (κ i) = true ∧ elemsFo S.foElem (κ i) = true) :
    ∀ n i, S.foElem i = true → ∀ a b a' b', stage O Ps P N T0 S κ n i a b →
      Inox.Equivalent.EV a a' → Inox.Equivalent.EV b b' → stage O Ps P N T0 S κ n i a' b'
  | 0, _, _, _, _, _, _, h, _, _ => h.elim
  | n + 1, i, hi, _, _, _, _, h, ha, hb =>
    rel_ev hR (noFnKinds_fo hA) (stage_ev hR hA hfo n)
      (fun _ _ _ _ _ _ ha hb => veq_ev_eq hR ha hb) h (hfo i hi) ha hb

/-- The elements of bags respect the equivalence of values where they are first-order. -/
theorem elems_ev (hR : O.Respects) {A : Id → Bool} (hA : S.fo A)
    (hfo : ∀ i, S.foElem i = true → foKind A (κ i) = true ∧ elemsFo S.foElem (κ i) = true)
    (i : Nat) (hi : S.foElem i = true) (a b a' b' : Value) (h : elems O Ps P N T0 S κ i a b)
    (ha : Inox.Equivalent.EV a a') (hb : Inox.Equivalent.EV b b') : elems O Ps P N T0 S κ i a' b' :=
  let ⟨n, h⟩ := h
  ⟨n, stage_ev hR hA hfo n i hi a b a' b' h ha hb⟩

/-- **A function of `Sig.erased` is of `ErasedFn`** for the elements of bags and their equality, where
its calls give equivalent values at type arguments and at their erasures in both programs and the
oracle respects the equivalence of values. -/
theorem erasedFn_elems (hR : O.Respects) {A : Id → Bool} (hA : S.fo A)
    (hfo : ∀ i, S.foElem i = true → foKind A (κ i) = true ∧ elemsFo S.foElem (κ i) = true) {f : Id}
    (hC : ∀ As, Inox.TypeFree.CallsErased As noGraph O Ps f ∧ Inox.TypeFree.CallsErased As noGraph O P f) :
    ErasedFn O Ps P (elems O Ps P N T0 S κ) (fun _ => veq O Ps) S f :=
  ⟨hR, elems_ev hR hA hfo, fun _ _ _ _ _ _ ha hb => veq_ev_eq hR ha hb, hC⟩
end

end Inox.Encoded
