/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CollOps
public import Inox.Quotient.ValueEq
import all Inox.Semantics

@[expose] public section

/-!
# The comparisons of the input that return

The equality of a quotient calls its equivalence, a function of the program, so the comparison of
two values can run out of fuel. The laws of the equivalences include that they return
(`Inox.Quotient.Laws.total`): two values of a kind of elements then compare with a Boolean from
some fuel on (`EqHalts`). This is so where the equality of each sort that has one returns on the
representations of the values of the kinds (`OwnHalts`, `eqHalts_of`), also for the sets, maps,
tuples and datatypes that have such values inside. The values of the kinds that may have function
values inside (`clK`) compare where they have none, which is where the insertions into sets compare
them (`set_insert`). No fuel serves for all the values, but some serves for finitely many
(`EqHalts.list`, `EqHalts.listFree`).
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Bridge
open Inox.Quotient (Veq Laws eqB veq_eqB)

section
variable {O : Oracle} {P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E F : Id → Bool} {Rep : Id → List Ty → Value → Prop}

/-- Two values of a kind of elements compare with a Boolean from some fuel on (`el`), and so do two
values of a kind of `clK` without function values inside (`free`). -/
structure EqHalts (O : Oracle) (P : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E F : Id → Bool) : Prop where
  el : ∀ {k : LK} {a b : Value}, elK E k = true → Has T Cd k a → Has T Cd k b → ∃ r, Veq O P a b r
  free : ∀ {k : LK} {a b : Value}, clK E F k = true → contains_function a = false →
    contains_function b = false → Has T Cd k a → Has T Cd k b → ∃ r, Veq O P a b r

/-- The equality that a sort of `E` has of its own returns on the values of each kind of the sort,
which have one field. -/
def OwnHalts (O : Oracle) (P : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) : Prop :=
  ∀ {c d f s : Id} {tps tps' : List Ty} {vs ws : List Value}, sort_equality P c = some f →
    E s = true → Has T Cd (.data s) (.ADTV c tps vs) → Has T Cd (.data s) (.ADTV d tps' ws) →
    ∃ x y n b, vs = [x] ∧ ws = [y] ∧ call O P false n f tps [] [x, y] = .Ok (.BoolV b)

theorem ownHalts_of_noOwn (h : NoOwnEq E T P) : OwnHalts O P T Cd E := by
  intro c d f s tps tps' vs ws hc hs ha _
  cases ha with
  | data hk _ _ => rw [h _ _ _ _ hk hs] at hc; cases hc

/-- The equalities that have the laws of an equivalence on the representations `Rep` return on the
values of the kinds, where the fields of these are such representations and a kind has one
constructor of the sort at one list of type arguments. -/
theorem ownHalts_of_laws (hL : Laws O P Rep)
    (hone : ∀ {c d f s : Id} {tps tps' : List Ty} {ks ks' : List LK}, sort_equality P c = some f →
      T c tps = some (s, ks) → T d tps' = some (s, ks') → c = d ∧ tps = tps')
    (hrep : ∀ {c f s : Id} {tps : List Ty} {vs : List Value}, sort_equality P c = some f →
      E s = true → Has T Cd (.data s) (.ADTV c tps vs) → ∃ x, vs = [x] ∧ Rep f tps x) :
    OwnHalts O P T Cd E := by
  intro c d f s tps tps' vs ws hc hs ha hb
  obtain ⟨x, rfl, hx⟩ := hrep hc hs ha
  have e : c = d ∧ tps = tps' := by
    cases ha with
    | data h1 _ _ => cases hb with | data h2 _ _ => exact hone hc h1 h2
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨y, rfl, hy⟩ := hrep hc hs hb
  obtain ⟨n, b, h⟩ := hL.total c f tps x y hc hx hy
  exact ⟨x, y, n, b, rfl, rfl, h⟩

/-- Two tuples compare where their first components do and the tuples of the others do. -/
theorem veq_cons (hO : O.Sound) {x y : Value} {xs ys : List Value} {r r' : Bool}
    (h : Veq O P x y r) (h' : Veq O P (.TupleV xs) (.TupleV ys) r') :
    Veq O P (.TupleV (x :: xs)) (.TupleV (y :: ys)) (r && r') := by
  obtain ⟨N, hN⟩ := h.and h'
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨e1, e2⟩ := hN m hm
  rw [Inox.Quotient.ve_tuple hO.toSoundRest] at e2
  dsimp only
  rw [Inox.Quotient.ve_tuple hO.toSoundRest, hO.values_eq]
  simp only [e1]
  cases r <;> simp [e2]

theorem eqHalts_step (hO : O.Sound) (hF : ClCtors E F T) (hs : OwnHalts O P T Cd F)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    ∀ (n : Nat) {k : LK} {a b : Value}, sizeOf a < n → sizeOf b < n → clK E F k = true →
      contains_function a = false → contains_function b = false →
        Has T Cd k a → Has T Cd k b → ∃ r, Veq O P a b r
  | 0, _, _, _, h, _, _, _, _, _, _ => by omega
  | n + 1, k, a, b, na, nb, hk, ca, cb, ha, hb => by
    have ih : ∀ {k : LK} {a b : Value}, sizeOf a < n → sizeOf b < n → clK E F k = true →
        contains_function a = false → contains_function b = false →
          Has T Cd k a → Has T Cd k b → ∃ r, Veq O P a b r := fun na nb hk ca cb ha hb =>
      eqHalts_step hO hF hs hcl n na nb hk ca cb ha hb
    have hR := hO.toSoundRest
    have ha0 := ha
    have hb0 := hb
    cases ha with
    | tupleNil =>
      cases hb
      exact ⟨true, 0, fun m _ => by
        dsimp only; rw [Inox.Quotient.ve_tuple hR, hO.values_eq]⟩
    | tupleCons h hr =>
      simp only [clK, clKs, Bool.and_eq_true] at hk
      simp only [contains_function, any_contains_function, Bool.or_eq_false_iff] at ca
      cases hb with
      | tupleCons h' hr' =>
        simp only [contains_function, any_contains_function, Bool.or_eq_false_iff] at cb
        simp at na nb
        obtain ⟨r, h1⟩ := ih (by omega) (by omega) hk.1 ca.1 cb.1 h h'
        obtain ⟨r', h2⟩ := ih (k := .tuple _) (by simp; omega) (by simp; omega) hk.2
          (by simpa only [contains_function] using ca.2)
          (by simpa only [contains_function] using cb.2) hr hr'
        exact ⟨_, veq_cons hO h1 h2⟩
    | @data _ c tps _ xs hc h =>
      cases hb with
      | @data _ d tps' _ ys hc' h' =>
        have p1 : 1 ≤ sizeOf tps := by cases tps <;> simp; omega
        have p2 : 1 ≤ sizeOf tps' := by cases tps' <;> simp; omega
        simp at na nb
        cases hq : sort_equality P c with
        | some f =>
          obtain ⟨x, y, m, r, rfl, rfl, hm⟩ := hs hq hk ha0 hb0
          exact ⟨r, Inox.Quotient.ev_of_mono (fun _ _ h => value_eq_mono_all hO h _ _)
            (Inox.Quotient.ve_adt_quot hR hq hm)⟩
        | none =>
          by_cases e : c = d
          · subst e
            obtain rfl := hF.1 hc hc'
            rw [hc] at hc'; cases hc'
            obtain ⟨r, N, hN⟩ := ih (k := .tuple _) (by simp; omega) (by simp; omega)
              (hF.2.2 _ _ _ _ hc hk) (by simpa only [contains_function] using ca)
              (by simpa only [contains_function] using cb) h h'
            refine ⟨r, N, fun m hm => ?_⟩
            have := hN m hm
            dsimp only at this
            rw [Inox.Quotient.ve_tuple hR] at this
            dsimp only
            rw [Inox.Quotient.ve_adt_none hR hq]
            simpa using this
          · exact ⟨false, 0, fun m _ => by
              dsimp only; rw [Inox.Quotient.ve_adt_none hR hq]; simp [e]⟩
    | @mset e _ _ xs h _ _ =>
      cases hb with
      | @mset _ _ _ ys h' _ _ =>
        simp at na nb
        simp only [contains_function, any_no_closure_iff] at ca cb
        have key : ∀ x ∈ xs ++ ys, sizeOf x < n ∧ contains_function x = false ∧ Has T Cd e x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · have := List.sizeOf_lt_of_mem hx; exact ⟨by omega, ca x hx, h x hx⟩
          · have := List.sizeOf_lt_of_mem hx; exact ⟨by omega, cb x hx, h' x hx⟩
        exact ⟨_, Inox.Quotient.veq_set hR (eqB O P) fun x hx y hy =>
          veq_eqB (ih (k := e) (key x hx).1 (key y hy).1 hk (key x hx).2.1 (key y hy).2.1
            (key x hx).2.2 (key y hy).2.2)⟩
    | @mmap k w _ _ _ _ xs d h1 h2 h3 _ _ _ =>
      simp only [clK, Bool.and_eq_true] at hk
      cases hb with
      | @mmap _ _ _ _ _ _ ys e h1' h2' h3' _ _ _ =>
        simp at na nb
        simp only [contains_function, Bool.or_eq_false_iff, any_no_closure_map_iff] at ca cb
        have ent : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys →
            (sizeOf x < n ∧ contains_function x = false ∧ Has T Cd k x) ∧
              sizeOf v < n ∧ contains_function v = false ∧ Has T Cd w v := by
          intro x v hx
          rcases List.mem_append.mp hx with hx | hx
          · have := List.sizeOf_lt_of_mem hx; simp at this
            exact ⟨⟨by omega, (ca.1 _ _ hx).1, h1 _ _ hx⟩, by omega, (ca.1 _ _ hx).2, h2 _ _ hx⟩
          · have := List.sizeOf_lt_of_mem hx; simp at this
            exact ⟨⟨by omega, (cb.1 _ _ hx).1, h1' _ _ hx⟩, by omega, (cb.1 _ _ hx).2, h2' _ _ hx⟩
        have val : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) e a →
            sizeOf a < n ∧ contains_function a = false ∧ Has T Cd w a := by
          rintro a ((rfl | ⟨x, hx⟩) | (rfl | ⟨x, hx⟩))
          · exact ⟨by omega, ca.2, h3⟩
          · exact (ent x a hx).2
          · exact ⟨by omega, cb.2, h3'⟩
          · exact (ent x a hx).2
        exact Inox.Quotient.veq_map_total hR (eqB O P)
          (fun x v hx y v' hy => veq_eqB
            (ih (ent x v hx).1.1 (ent y v' hy).1.1 (elK_clK hF.2.1 hk.1.1) (ent x v hx).1.2.1
              (ent y v' hy).1.2.1 (ent x v hx).1.2.2 (ent y v' hy).1.2.2))
          fun a b ha hb => veq_eqB
            (ih (val a ha).1 (val b hb).1 hk.2 (val a ha).2.1 (val b hb).2.1 (val a ha).2.2
              (val b hb).2.2)
    | code h =>
      obtain ⟨_, _, _, rfl⟩ := hcl h
      simp [contains_function] at ca
    | prim | any | fn | tupd | truth => simp [clK] at hk
    | _ => cases hb; exact ⟨_, 0, fun m _ => by dsimp only; rw [hO.value_eq]⟩

/-- **The comparisons of the values of the kinds of elements return**, and those of the values of
the kinds of `clK` without function values inside, where the equalities that the sorts have of their
own return on them. -/
theorem eqHalts_of (hO : O.Sound) (hE : ElCtors E T) (hF : ClCtors E F T) (hs : OwnHalts O P T Cd F)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    EqHalts O P T Cd E F := by
  have hfree : ∀ {k : LK} {a b : Value}, clK E F k = true → contains_function a = false →
      contains_function b = false → Has T Cd k a → Has T Cd k b → ∃ r, Veq O P a b r :=
    fun {_ a b} hk ca cb ha hb => eqHalts_step hO hF hs hcl (max (sizeOf a) (sizeOf b) + 1)
      (by omega) (by omega) hk ca cb ha hb
  refine ⟨fun hk ha hb => hfree (elK_clK hF.2.1 hk) ?_ ?_ ha hb, hfree⟩
  · exact foV_noClo (has_foV hE.fo ha (elK_foK hk))
  · exact foV_noClo (has_foV hE.fo hb (elK_foK hk))

/-- Values that compare from some fuel on don't get the comparison stuck with any. -/
theorem veq_ns (hO : O.Sound) {a b : Value} {n : Int} (h : ∃ r, Veq O P a b r) :
    O.value_eq P n a b ≠ .Stuck := by
  obtain ⟨r, N, hN⟩ := h
  intro h
  have := (value_eq_mono_all hO (Int.le_max_left n N) _ _).stuck h
  cases this.symm.trans (hN (max n N) (Int.le_max_right _ _))

/-- Two values of the kinds that the semantics always compares (`eqLKt`) don't run out of fuel with
enough of it. -/
theorem EqHalts.eqLKt (hO : O.Sound) (h : EqHalts O P T Cd E F) : ∀ {k : LK} {a b : Value},
    eqLKt E k = true → Has T Cd k a → Has T Cd k b →
      ∃ N : Int, ∀ m, N ≤ m → O.value_eq P m a b ≠ .OutOfFuel := by
  have key : ∀ {k : LK} {a b : Value}, elK E k = true → Has T Cd k a → Has T Cd k b →
      ∃ N : Int, ∀ m, N ≤ m → O.value_eq P m a b ≠ .OutOfFuel := fun hk ha hb => by
    obtain ⟨r, N, hN⟩ := h.el hk ha hb
    exact ⟨N, fun m hm => by have := hN m hm; dsimp only at this; rw [this]; simp⟩
  intro k a b hk ha
  induction ha generalizing b with
  | prim hp =>
    rename_i v
    intro hb
    refine ⟨0, fun m _ => ?_⟩
    rw [hO.value_eq]
    cases v <;> simp [Inox.Encoded.IsPrim] at hp <;> cases b <;> simp
  | tupleNil =>
    intro hb
    cases hb
    exact ⟨0, fun m _ => by rw [hO.value_eq]; dsimp only; rw [hO.values_eq]; simp⟩
  | tupleCons _ _ ih ihr =>
    intro hb
    cases hb with
    | tupleCons h1 h2 =>
      simp only [Inox.Lowered.eqLKt, eqLKts, Bool.and_eq_true] at hk
      obtain ⟨N, hN⟩ := ih hk.1 h1
      obtain ⟨N', hN'⟩ := ihr (by simpa [Inox.Lowered.eqLKt] using hk.2) h2
      refine ⟨max N N', fun m hm => ?_⟩
      have e1 := hN m (by omega)
      have e2 := hN' m (by omega)
      rw [hO.value_eq] at e2 ⊢
      dsimp only at e2 ⊢
      rw [hO.values_eq]
      dsimp only
      split
      · split
        · exact e2
        · simp
      · simp
      · exact fun _ => e1 ‹_›
  | @data s _ _ _ _ hc hv hd => exact fun hb => key (k := .data s) hk (.data hc hv hd) hb
  | @mset e A _ _ hv hA hn hl => exact fun hb => key (k := .mset A e) hk (.mset hv hA hn hl) hb
  | @mmap k w A B _ _ _ _ h1 h2 h3 hA hB hn hl =>
    exact fun hb => key (k := .mmap A B k w) hk (.mmap h1 h2 h3 hA hB hn hl) hb
  | tupd _ ih =>
    intro hb
    cases hb with
    | tupd h1 => exact ih (by simpa [Inox.Lowered.eqLKt] using hk) h1
  | any | code | fn => simp [Inox.Lowered.eqLKt] at hk
  | _ => intro hb; cases hb; exact ⟨0, fun m _ => by rw [hO.value_eq]; simp⟩

/-- From some fuel on, any two values of a list compare that do so each from some fuel on. -/
theorem veq_list (O : Oracle) (P : Program) (l : List Value) :
    ∃ N : Int, ∀ m, N ≤ m → ∀ a ∈ l, ∀ b ∈ l, (∃ r, Veq O P a b r) →
      ∃ r, O.value_eq P m a b = .Ok r := by
  classical
  obtain ⟨N, hN⟩ := Inox.Quotient.ev_all
    (fun p : Value × Value => fun m => if ∃ r, Veq O P p.1 p.2 r then O.value_eq P m p.1 p.2 else .Ok true)
    (fun p => if h : ∃ r, Veq O P p.1 p.2 r then h.choose else true)
    (l.flatMap fun a => l.map fun b => (a, b)) (by
      intro p _
      by_cases hp : ∃ r, Veq O P p.1 p.2 r
      · obtain ⟨N, hN⟩ := hp.choose_spec
        exact ⟨N, fun m hm => by simp only [hp, ite_true, dite_true]; exact hN m hm⟩
      · exact ⟨0, fun m _ => by simp only [hp, ite_false, dite_false]⟩)
  refine ⟨N, fun m hm a ha b hb hr => ?_⟩
  have := hN m hm (a, b) (by
    simp only [List.mem_flatMap, List.mem_map]; exact ⟨a, ha, b, hb, rfl⟩)
  simp only [hr, ite_true, dite_true] at this
  exact ⟨_, this⟩

/-- From some fuel on, any two values of a list that are of a common kind of elements compare. -/
theorem EqHalts.list (h : EqHalts O P T Cd E F) (l : List Value) :
    ∃ N : Int, ∀ m, N ≤ m → ∀ {k : LK}, elK E k = true → ∀ {a b : Value},
      (a ∈ l ∧ Has T Cd k a) → (b ∈ l ∧ Has T Cd k b) → ∃ r, O.value_eq P m a b = .Ok r := by
  obtain ⟨N, hN⟩ := veq_list O P l
  exact ⟨N, fun m hm k hk a b ha hb => hN m hm a ha.1 b hb.1 (h.el hk ha.2 hb.2)⟩

/-- From some fuel on, any two values of a list without function values inside compare that are of a
common kind of `clK`. -/
theorem EqHalts.listFree (h : EqHalts O P T Cd E F) (l : List Value) :
    ∃ N : Int, ∀ m, N ≤ m → ∀ {k : LK}, clK E F k = true → ∀ {a b : Value},
      contains_function a = false → contains_function b = false →
        (a ∈ l ∧ Has T Cd k a) → (b ∈ l ∧ Has T Cd k b) → ∃ r, O.value_eq P m a b = .Ok r := by
  obtain ⟨N, hN⟩ := veq_list O P l
  exact ⟨N, fun m hm k hk a b ca cb ha hb => hN m hm a ha.1 b hb.1 (h.free hk ca cb ha.2 hb.2)⟩

end

end Inox.Lowered
