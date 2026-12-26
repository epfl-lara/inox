/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuotPremises
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section

/-!
# What the laws of the quotients of the input give of the premises of the stages

`QuotPremises` asks, of the sorts with an equality, that the values that relate at each stage of the
elements of bags are values `V` of their sort (`dom`), that the equality of the input is an
equivalence on these (`total`, `refl`, `symm`, `trans`), and that both programs compare the values
that relate alike (`same`, `fuel`).

* The equivalence laws are those of `value_eq` on the values of a shape (`Inox.Quotient.veq_total` to
  `veq_trans`), under the laws of the equalities of the quotients (`Inox.Quotient.Laws`):
  `QuotPremises.ofShapes`, with `V s` the values of the shape `Sh s`. On the values of comparable
  types, which have the shapes of their types (`Inox.Quotient.hasS_of_hasE`), this is
  `QuotPremises.ofTyped`, with `V s` the values of the type `T s` (`HasE`).
* The equality of a value of a sort with an equality calls the equality `f` of the sort on the single
  fields of both values, with the type arguments of the first, in both programs alike (the
  constructors of the signature give their sorts the same equality in both, `CtorIn`). `same` and
  `fuel` are therefore those of the calls of `f` on fields that relate (`QuotCalls`): `QuotCalls.ev`
  and `QuotCalls.ok`.

`dom` and `QuotCalls` stay premises. `dom` because `Rel` doesn't type values: the representations that
relate at the kind of the field of a quotient are any values of that kind, those that a refinement of
the type of the field excludes too. `QuotCalls` because relating the calls of an equality in both
programs is what `encodes_both` does from a `Base`, whose `quot` is what the stages are built to give
(`base_exists` takes `QuotEqs` at each stage).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- A tuple of one value relates to a tuple of one value, of the kind of the only component. -/
theorem rel_one_left {ks : List Kind} {x : Value} {vs' : List Value}
    (h : Rel O P N R E T0 S (.tuple ks) (.TupleV [x]) (.TupleV vs')) :
    ∃ k x', ks = [k] ∧ vs' = [x'] ∧ Rel O P N R E T0 S k x x' := by
  cases h with
  | tupleCons h hr =>
    cases hr
    exact ⟨_, _, rfl, rfl, h⟩

/-- A tuple that relates to a tuple of one value has one value. -/
theorem rel_one_right {ks : List Kind} {vs : List Value} {x' : Value}
    (h : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV [x'])) :
    ∃ k x, ks = [k] ∧ vs = [x] ∧ Rel O P N R E T0 S k x x' := by
  cases h with
  | tupleCons h hr =>
    cases hr
    exact ⟨_, _, rfl, rfl, h⟩

end

/-- The equality of a value of a sort with an equality gives a Boolean only on values of one field. -/
theorem ve_quot_one {O : Oracle} (hO : O.SoundRest) {Q : Program} {c d f : Id} {tps tps' : List Ty}
    {xs ys : List Value} {n : Int} {r : Bool} (hc : sort_equality Q c = some f)
    (h : O.value_eq Q n (.ADTV c tps xs) (.ADTV d tps' ys) = .Ok r) : ∃ x y, xs = [x] ∧ ys = [y] := by
  rw [hO.value_eq] at h
  simp only [hc] at h
  rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rcases ys with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
    first | exact ⟨_, _, rfl, rfl⟩ | simp at h

/-- The calls of the equalities of the sorts with an equality on the fields of values that relate by `D`
give the same eventual Boolean in both programs (`same`), and on sorts without bags (`B`), the same
Boolean with the same fuel (`fuel`). The equality `f` of the sort `s` compares the value of the
constructor `c` of field `x` to that of the constructor `d` of field `y` (of the same sort) with the type
arguments `tps` of the first, which are those of the encoded program (`tps'`) as `Rel` relates them. -/
structure QuotCalls (O : Oracle) (Ps P : Program) (N : Names) (S : Sig)
    (D : Kind → Value → Value → Prop) : Prop where
  same : ∀ s f, S.eqs s = some f → ∀ c fs k d gs l tps tps' x x' y y',
    S.ctors c = some (s, fs) → fs.map Prod.snd = [k] → S.ctors d = some (s, gs) → gs.map Prod.snd = [l] →
    (tps' = tps ∧ encTys N tps = tps ∨ tps' = encTys N tps ∧ noBags N tps = true) →
    D k x x' → D l y y' → ∀ r,
      Inox.Quotient.Ev (fun m => call O Ps false m f tps [] [x, y]) (.BoolV r) ↔
        Inox.Quotient.Ev (fun m => call O P false m f tps' [] [x', y']) (.BoolV r)
  fuel : ∀ s f, S.eqs s = some f → ∀ B, S.nb B → B s = true → ∀ c fs k d gs l tps tps' x x' y y',
    S.ctors c = some (s, fs) → fs.map Prod.snd = [k] → S.ctors d = some (s, gs) → gs.map Prod.snd = [l] →
    (tps' = tps ∧ encTys N tps = tps ∨ tps' = encTys N tps ∧ noBags N tps = true) →
    D k x x' → D l y y' → ∀ m r, call O Ps false m f tps [] [x, y] = .Ok (.BoolV r) →
      call O P false m f tps' [] [x', y'] = .Ok (.BoolV r)

namespace QuotCalls
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- The values of a sort with an equality that relate get the same eventual Boolean in both
programs, where the calls of the equality on their fields do. -/
theorem ev (h : QuotCalls O Ps P N S (Rel O P N R E T0 S)) (hO : O.Sound)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs) :
    ∀ s, S.eqs s ≠ none → ∀ a a' b b', Rel O P N R E T0 S (.adt s) a a' →
      Rel O P N R E T0 S (.adt s) b b' → ∀ r,
        Inox.Quotient.Ev (fun m => O.value_eq Ps m a b) r ↔
          Inox.Quotient.Ev (fun m => O.value_eq P m a' b') r := by
  intro s hs a a' b b' ha hb r
  cases hf : S.eqs s with
  | none => exact absurd hf hs
  | some f =>
  cases ha with
  | @adt c _ fs tps tps' vs vs' hc hr htps =>
  cases hb with
  | @adt d _ gs _ _ ws ws' hd hr2 _ =>
  have e1 : sort_equality Ps c = some f := (sort_equality_ctorQ (cS _ _ _ hc)).trans hf
  have e2 : sort_equality P c = some f := (sort_equality_ctorQ (cP _ _ _ hc)).trans hf
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨x, y, rfl, rfl⟩ := ve_quot_one hO.toSoundRest e1 (hM M (Int.le_refl _))
    obtain ⟨k, x', hk, rfl, hx⟩ := rel_one_left hr
    obtain ⟨l, y', hl, rfl, hy⟩ := rel_one_left hr2
    obtain ⟨M', hM'⟩ := (h.same s f hf c fs k d gs l tps tps' x x' y y' hc
      (by simpa using hk) hd (by simpa using hl) htps hx hy r).1
      ⟨M, fun m hm => Inox.Quotient.ve_adt_quot' hO.toSoundRest e1 (hM m hm)⟩
    exact ⟨M', fun m hm => Inox.Quotient.ve_adt_quot hO.toSoundRest e2 (hM' m hm)⟩
  · rintro ⟨M, hM⟩
    obtain ⟨x', y', rfl, rfl⟩ := ve_quot_one hO.toSoundRest e2 (hM M (Int.le_refl _))
    obtain ⟨k, x, hk, rfl, hx⟩ := rel_one_right hr
    obtain ⟨l, y, hl, rfl, hy⟩ := rel_one_right hr2
    obtain ⟨M', hM'⟩ := (h.same s f hf c fs k d gs l tps tps' x x' y y' hc
      (by simpa using hk) hd (by simpa using hl) htps hx hy r).2
      ⟨M, fun m hm => Inox.Quotient.ve_adt_quot' hO.toSoundRest e2 (hM m hm)⟩
    exact ⟨M', fun m hm => Inox.Quotient.ve_adt_quot hO.toSoundRest e1 (hM' m hm)⟩

/-- On sorts without bags, the values of a sort with an equality that relate get the same Boolean with
the same fuel in both programs, where the calls of the equality on their fields do. -/
theorem ok (h : QuotCalls O Ps P N S (Rel O P N R E T0 S)) (hO : O.Sound)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs) :
    ∀ s, S.eqs s ≠ none → ∀ B, S.nb B → B s = true → ∀ a a' b b' m r,
      Rel O P N R E T0 S (.adt s) a a' → Rel O P N R E T0 S (.adt s) b b' →
        O.value_eq Ps m a b = .Ok r → O.value_eq P m a' b' = .Ok r := by
  intro s hs B hB hBs a a' b b' m r ha hb he
  cases hf : S.eqs s with
  | none => exact absurd hf hs
  | some f =>
  cases ha with
  | @adt c _ fs tps tps' vs vs' hc hr htps =>
  cases hb with
  | @adt d _ gs _ _ ws ws' hd hr2 _ =>
  have e1 : sort_equality Ps c = some f := (sort_equality_ctorQ (cS _ _ _ hc)).trans hf
  have e2 : sort_equality P c = some f := (sort_equality_ctorQ (cP _ _ _ hc)).trans hf
  obtain ⟨x, y, rfl, rfl⟩ := ve_quot_one hO.toSoundRest e1 he
  obtain ⟨k, x', hk, rfl, hx⟩ := rel_one_left hr
  obtain ⟨l, y', hl, rfl, hy⟩ := rel_one_left hr2
  exact Inox.Quotient.ve_adt_quot hO.toSoundRest e2
    (h.fuel s f hf B hB hBs c fs k d gs l tps tps' x x' y y' hc (by simpa using hk) hd
      (by simpa using hl) htps hx hy m r (Inox.Quotient.ve_adt_quot' hO.toSoundRest e1 he))

end QuotCalls

namespace QuotPremises
variable {O : Oracle} {Ps P : Program} {N : Names} {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind}

/-- **The premises of the stages from the laws of the quotients of the input**, with `V s` the values
of the shape `Sh s`: the values that relate at each stage at a sort with an equality are of its shape
(`dom`), and the calls of the equalities on the fields of the values that relate at each stage are alike
in both programs (`calls`). -/
theorem ofShapes (hO : O.Sound) {F : Id → List Ty → Option (List Inox.Quotient.Shape)}
    {Rep : Id → List Ty → Value → Prop} (hL : Inox.Quotient.Laws O Ps Rep)
    (Sh : Id → Inox.Quotient.Shape)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
    (dom : ∀ n s, S.eqs s ≠ none → ∀ a a',
      Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' →
        Inox.Quotient.HasS O Ps F Rep (Sh s) a)
    (calls : ∀ n, QuotCalls O Ps P N S
      (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S)) :
    QuotPremises O Ps P N T0 S κ (fun s => Inox.Quotient.HasS O Ps F Rep (Sh s)) where
  dom := dom
  total _ _ _ _ ha hb := Inox.Quotient.veq_total hO hL ha hb
  refl _ _ _ ha := Inox.Quotient.veq_refl hO hL ha
  symm _ _ _ _ ha hb h := Inox.Quotient.veq_symm hO hL ha hb h
  trans _ _ _ _ _ ha hb hc h1 h2 := Inox.Quotient.veq_trans hO hL ha hb hc h1 h2
  same n := (calls n).ev hO cS cP
  fuel n := (calls n).ok hO cS cP

/-- **The premises of the stages from the laws of the quotients of the input, on values of comparable
types**, with `V s` the values of the type `T s` (`HasE`), a comparable type (`hT`) in a program whose
sorts are comparable (`hC`), where the typed representations of the quotients are of `Rep` (`hR`), on
which the laws hold (`hL`). -/
theorem ofTyped (hO : O.Sound) {Ec : Bool → Id → Bool} (hC : Inox.Quotient.SortsCmp Ec Ps)
    {Rep : Id → List Ty → Value → Prop} (hL : Inox.Quotient.Laws O Ps Rep)
    (hR : ∀ f tps x, Inox.Quotient.TypedRep (Inox.Quotient.CmpArgs Ec) O Ps f tps x → Rep f tps x)
    (T : Id → Ty) (hT : ∀ s, S.eqs s ≠ none → Inox.Quotient.cmpT Ec false (T s) = true)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
    (dom : ∀ n s, S.eqs s ≠ none → ∀ a a',
      Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' →
        Inox.Quotient.HasE O Ps (T s) a)
    (calls : ∀ n, QuotCalls O Ps P N S
      (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S)) :
    QuotPremises O Ps P N T0 S κ (fun s => Inox.Quotient.HasE O Ps (T s)) := by
  have sh : ∀ s, S.eqs s ≠ none → ∀ a, Inox.Quotient.HasE O Ps (T s) a →
      Inox.Quotient.HasS O Ps (Inox.Quotient.fieldShapes Ps) Rep (Inox.Quotient.shapeT (T s)) a :=
    fun s hs _ ha => Inox.Quotient.hasS_of_hasE hC hO hL hR ha (hT s hs)
  exact {
    dom := dom
    total := fun s hs _ _ ha hb => Inox.Quotient.veq_total hO hL (sh s hs _ ha) (sh s hs _ hb)
    refl := fun s hs _ ha => Inox.Quotient.veq_refl hO hL (sh s hs _ ha)
    symm := fun s hs _ _ ha hb h => Inox.Quotient.veq_symm hO hL (sh s hs _ ha) (sh s hs _ hb) h
    trans := fun s hs _ _ _ ha hb hc h1 h2 =>
      Inox.Quotient.veq_trans hO hL (sh s hs _ ha) (sh s hs _ hb) (sh s hs _ hc) h1 h2
    same := fun n => (calls n).ev hO cS cP
    fuel := fun n => (calls n).ok hO cS cP }

/-- The premises for the values `V` that also satisfy `Q`, where `Q` follows from the values that
relate at each stage at the sorts with an equality, and the premises hold for `V` where `Q` does: as
where `Q` says that the program has quotients, which the laws of its quotients take. -/
theorem guard {V : Id → Value → Prop} {Q : Prop} (h : Q → QuotPremises O Ps P N T0 S κ V)
    (hQ : ∀ n s, S.eqs s ≠ none → ∀ a a',
      Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S (.adt s) a a' → Q) :
    QuotPremises O Ps P N T0 S κ (fun s a => Q ∧ V s a) where
  dom n s hs a a' ha := ⟨hQ n s hs a a' ha, (h (hQ n s hs a a' ha)).dom n s hs a a' ha⟩
  total s hs a b ha hb := (h ha.1).total s hs a b ha.2 hb.2
  refl s hs a ha := (h ha.1).refl s hs a ha.2
  symm s hs a b ha hb := (h ha.1).symm s hs a b ha.2 hb.2
  trans s hs a b c ha hb hc := (h ha.1).trans s hs a b c ha.2 hb.2 hc.2
  same n s hs a a' b b' ha := (h (hQ n s hs a a' ha)).same n s hs a a' b b' ha
  fuel n s hs B hB hb a a' b b' m r ha := (h (hQ n s hs a a' ha)).fuel n s hs B hB hb a a' b b' m r ha

/-- The program of the input has quotients where values relate at a sort with an equality. -/
theorem hasQuotients_of_rel
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {s : Id} (hs : S.eqs s ≠ none)
    {a a' : Value} (ha : Rel O P N R E T0 S (.adt s) a a') : Inox.Quotient.HasQuotients Ps := by
  cases hf : S.eqs s with
  | none => exact absurd hf hs
  | some f =>
  cases ha with
  | @adt c _ fs _ _ _ _ hc _ _ => exact ⟨c, f, (sort_equality_ctorQ (cS _ _ _ hc)).trans hf⟩

end QuotPremises

end Inox.Encoded

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined Inox.Bags

/-- **What the input gives of the sorts with an equality of a coverage, from the laws of its
quotients** (`QuotPremises.ofTyped`), on values of comparable types `T s`. -/
theorem _root_.Inox.Input.Coverage.QuotOk.ofTyped {O : Oracle} (hO : O.Sound) {C : Coverage}
    {R0 Re : InputRead} {Ec : Bool → Id → Bool} (hC : Inox.Quotient.SortsCmp Ec R0.program)
    {Rep : Id → List Ty → Value → Prop} (hL : Inox.Quotient.Laws O R0.program Rep)
    (hR : ∀ f tps x, Inox.Quotient.TypedRep (Inox.Quotient.CmpArgs Ec) O R0.program f tps x →
      Rep f tps x)
    (T : Id → Ty) (hT : ∀ s, C.plain.sig.sig.eqs s ≠ none → Inox.Quotient.cmpT Ec false (T s) = true)
    (cS : ∀ c s fs, C.plain.sig.sig.ctors c = some (s, fs) →
      CtorIn C.plain.sig.sig.invs c s fs R0.program C.plain.sig.sig.eqs)
    (cP : ∀ c s fs, C.plain.sig.sig.ctors c = some (s, fs) →
      CtorIn C.plain.sig.sig.invs c s fs Re.program C.plain.sig.sig.eqs)
    (dom : ∀ n s, C.plain.sig.sig.eqs s ≠ none → ∀ a a',
      Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig
        (.adt s) a a' → Inox.Quotient.HasE O R0.program (T s) a)
    (calls : ∀ n, QuotCalls O R0.program Re.program C.names C.plain.sig.sig
      (Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig)) :
    C.QuotOk O R0 Re (fun s => Inox.Quotient.HasE O R0.program (T s)) :=
  QuotPremises.ofTyped hO hC hL hR T hT cS cP dom calls

/-- The constructors of the coverage that `coverCheck` accepts are those of both programs, with the
equalities of the coverage. -/
theorem coverCheck_ctors {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (h : coverCheck L C R0 Re = true) :
    (∀ c s fs, C.plain.sig.sig.ctors c = some (s, fs) →
      CtorIn C.plain.sig.sig.invs c s fs R0.program C.plain.sig.sig.eqs) ∧
    ∀ c s fs, C.plain.sig.sig.ctors c = some (s, fs) →
      CtorIn C.plain.sig.sig.invs c s fs Re.program C.plain.sig.sig.eqs := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hc0⟩, hce⟩, -⟩, -⟩, -⟩ := hsig
  exact ⟨ctors_of hc0, ctors_of hce⟩

/-- `Coverage.QuotOk.ofTyped`, with the constructors of the coverage in both programs from
`coverCheck`. -/
theorem _root_.Inox.Input.Coverage.QuotOk.ofCover {O : Oracle} (hO : O.Sound) {L : BagLink}
    {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) {Ec : Bool → Id → Bool}
    (hC : Inox.Quotient.SortsCmp Ec R0.program)
    {Rep : Id → List Ty → Value → Prop} (hL : Inox.Quotient.Laws O R0.program Rep)
    (hR : ∀ f tps x, Inox.Quotient.TypedRep (Inox.Quotient.CmpArgs Ec) O R0.program f tps x →
      Rep f tps x)
    (T : Id → Ty) (hT : ∀ s, C.plain.sig.sig.eqs s ≠ none → Inox.Quotient.cmpT Ec false (T s) = true)
    (dom : ∀ n s, C.plain.sig.sig.eqs s ≠ none → ∀ a a',
      Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig
        (.adt s) a a' → Inox.Quotient.HasE O R0.program (T s) a)
    (calls : ∀ n, QuotCalls O R0.program Re.program C.names C.plain.sig.sig
      (Rel O Re.program C.names (stage O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
        (elemKindAt C.plain.sig) n) (fun _ => veq O R0.program) (elemTy C.elems) C.plain.sig.sig)) :
    C.QuotOk O R0 Re (fun s => Inox.Quotient.HasE O R0.program (T s)) :=
  .ofTyped hO hC hL hR T hT (coverCheck_ctors h).1 (coverCheck_ctors h).2 dom calls

end Inox.BagInput
