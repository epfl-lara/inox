/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassLower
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
# Tuples and data values of one class

Tuples are of one class exactly where their components are, position by position (`csame_tuple`,
`csame_tuple_inv`), and so are values of a constructor of a datatype without an equality of its own
whose fields are (`csame_adt`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Classes

variable {A : Ask} {O : Oracle} {P : Program}

theorem tcvla_cons {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : TCVLA A P (T :: Ts) (x :: xs)) : TCVA A P T x ∧ TCVLA A P Ts xs :=
  match h with
  | .cons h t => ⟨h, t⟩

variable {O : Oracle} {P : Program} {br : ByResults}

theorem selfTs_consW {Ws : Oracle → Prop} {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfsW Ws A P (T :: Ts) (x :: xs)) : SelfW Ws A P T x ∧ SelfsW Ws A P Ts xs :=
  selfsW_consE h

theorem ev_tuple_iff {xs ys : List Value} :
    Inox.Equivalent.EV (.TupleV xs) (.TupleV ys) ↔ Inox.Equivalent.EVs xs ys := by
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨fun ⟨_, he, h⟩ => by cases he; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem relTs_of_stepLW {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    StepLW Ws A P Ts xs ys → RelTs (SameW Ws A P) Ts xs ys
  | [], _, _, ⟨h1, h2, _⟩ => by
    cases h1.1; cases h2.1; trivial
  | T :: Ts, xs, ys, ⟨h1, h2, h⟩ => by
    match xs, ys, h1.1, h2.1 with
    | x :: xs, y :: ys, _, _ =>
      obtain ⟨a1, t1⟩ := selfTs_consW h1
      obtain ⟨a2, t2⟩ := selfTs_consW h2
      rcases h with h | h
      · exact ⟨.step ⟨a1, a2, .inl (boths_cons h).1⟩,
          relTs_of_stepLW ⟨t1, t2, .inl (boths_cons h).2⟩⟩
      · simp only [Inox.Equivalent.EVs, equiv_values, Bool.and_eq_true] at h
        exact ⟨.step ⟨a1, a2, .inr h.1⟩, relTs_of_stepLW ⟨t1, t2, .inr h.2⟩⟩

theorem relTs_symm {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws A P) Ts xs ys →
    RelTs (SameW Ws A P) Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨.symm h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_trans {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs (SameW Ws A P) Ts xs ys →
    RelTs (SameW Ws A P) Ts ys zs → RelTs (SameW Ws A P) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨.trans h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ | [], _, [], _ :: _, _, h | _ :: _, _, _ :: _, [], _, h => h.elim

/-- A map that keeps the steps of a relation keeps its chains. -/
theorem gen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → S (f a) (f b)) {a b : α} (hg : Inox.Classes.Gen R a b) :
    Inox.Classes.Gen S (f a) (f b) := by
  induction hg with
  | step h1 => exact .step (h _ _ h1)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem selfsW_tuple {Ws : Oracle → Prop} {Ts : List Ty} {xs : List Value} (h : SelfsW Ws A P Ts xs) :
    SelfW Ws A P (.TupleType Ts) (.TupleV xs) :=
  ⟨.tuple h.1, fun on W hW => perT_tuple.2 ⟨_, _, rfl, rfl, h.2 on W hW⟩⟩

theorem selfsW_tupleE {Ws : Oracle → Prop} {Ts : List Ty} {xs : List Value}
    (h : SelfW Ws A P (.TupleType Ts) (.TupleV xs)) : SelfsW Ws A P Ts xs := by
  refine ⟨?_, fun on W hW => ?_⟩
  · obtain ⟨_, h1, h⟩ := tcv_tuple h.1
    cases h1; exact h
  · obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h.2 on W hW)
    cases e1; cases e2; exact h

/-- Values of a constructor of a datatype that `PerT` tells the values of, related field by field,
are related. -/
theorem perT_adt_intro {W : Oracle} {B : Ask} {s c : Id} {tps Fs : List Ty} {xs ys : List Value}
    (hp : perTy P (.ADTType s tps) = true) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (ha : TCVA B P (.ADTType s tps) (.ADTV c tps xs))
    (h : PerL (fnSpec W P) (erase_all Fs) xs ys) :
    PerS W P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  rcases (em (foI P (.ADTType s tps))).symm with hf | hf
  · exact (perT_adt hf).2 ⟨hp, c, xs, ys, Fs, rfl, rfl, hF, h⟩
  · have heq : sortEq (pSs P) s = true → EqEv P s tps Fs := by
      cases ha with
      | base h => simp [baseV] at h
      | adt hF' _ heq _ => cases hF.symm.trans hF'; exact heq
    exact perT_of_foI _ _ _ hf.1 hf.2 hp (.adt hF (perL_tcvl h) heq rfl)
      (.adt hF (perL_tcvl_right h) heq rfl)
      (by simp only [canonD, perL_foI (foTys_all.1 (ctorTys_foTys hF hf.1))
        (FoKeys.ctorTys hF hf.2) h])

/-- Values of a constructor of a sort without an equality of its own, whose fields are of one
class position by position at their types, are of one class. Where the classes go by results, the
datatype is one that `PerT` tells the values of. -/
theorem csame_adt [EvalAdmits (.admitted O P) P] {s c : Id} {tps Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (heq : sortEq (pSs P) s = false) (hp : ByResults.on → perTy P (.ADTType s tps) = true)
    {xs ys : List Value} (h : RelTs (CSame O P) (erase_all Fs) xs ys) :
    CSame O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  refine gen_map (R := StepLW (World O P) (.admitted O P) P (erase_all Fs)) (S := CStep O P (.ADTType s tps)) (Value.ADTV c tps) ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  have a1 : TCVA (.admitted O P) P (.ADTType s tps) (.ADTV c tps as) := .adt hF h1.1 (by simp [heq]) rfl
  have b1 : TCVA (.admitted O P) P (.ADTType s tps) (.ADTV c tps bs) := .adt hF h2.1 (by simp [heq]) rfl
  refine ⟨⟨a1, fun on W hW => perT_adt_intro (hp on) hF a1 (h1.2 on W hW)⟩,
    ⟨b1, fun on W hW => perT_adt_intro (hp on) hF b1 (h2.2 on W hW)⟩,
    h3.imp (fun h => match h with
      | .tr l hl a b => .tr l hl (.adt hF a (by simp [heq]) rfl) (.adt hF b (by simp [heq]) rfl)
      | .per on h => .per on fun W hW => perT_adt_intro (hp on) hF a1 (h W hW)) fun h => ?_⟩
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨bs, rfl, h⟩

/-- Tuples of components of one class position by position are of one class. -/
theorem csame_tuple [EvalAdmits (.admitted O P) P] {Ts : List Ty} {xs ys : List Value} (h : RelTs (CSame O P) Ts xs ys) :
    CSame O P (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  refine gen_map (R := StepLW (World O P) (.admitted O P) P Ts) (S := CStep O P (.TupleType Ts)) Value.TupleV ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  exact ⟨selfsW_tuple h1, selfsW_tuple h2,
    h3.imp (fun h => match h with
      | .tr l hl a b => .tr l hl (.tuple a) (.tuple b)
      | .per on h => .per on fun W hW => perT_tuple.2 ⟨_, _, rfl, rfl, h W hW⟩) ev_tuple_iff.mpr⟩

/-- Tuples of one class are of one class component by component. -/
theorem sameW_tuple_inv {Ws : Oracle → Prop} {Ts : List Ty} {a b : Value} (h : SameW Ws A P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (SameW Ws A P) Ts xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h⟩ := h
    obtain ⟨xs, rfl, -⟩ := tcv_tuple h1.1
    obtain ⟨ys, rfl, -⟩ := tcv_tuple h2.1
    exact ⟨xs, ys, rfl, rfl, relTs_of_stepLW ⟨selfsW_tupleE h1, selfsW_tupleE h2,
      h.imp both_tuple ev_tuple_iff.mp⟩⟩
  | symm _ ih =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih
    exact ⟨ys, xs, rfl, rfl, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih1
    obtain ⟨ys', zs, he, rfl, h'⟩ := ih2
    cases he
    exact ⟨xs, zs, rfl, rfl, relTs_trans h h'⟩

theorem csame_tuple_inv {Ts : List Ty} {a b : Value} (h : CSame O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (CSame O P) Ts xs ys :=
  sameW_tuple_inv h

/-- Values related both ways at a datatype are of one constructor. -/
theorem both_adt_ctor {Ws : Oracle → Prop} (hm : Ws O) {s c c' : Id} {tps t t' : List Ty}
    {xs ys : List Value} (h : Both Ws A P (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)) : c' = c := by
  cases h with
  | tr l hl h1 h2 =>
    obtain ⟨_, _, _, _, _, e1, e2, -⟩ := tr_adt_cases h1
    simp only [Value.ADTV.injEq] at e1 e2
    exact e2.1.trans e1.1.symm
  | per on h =>
    rcases (em (foI P (.ADTType s tps))).symm with hf | hf
    · obtain ⟨-, _, _, _, _, e1, e2, -⟩ := (perT_adt hf).1 (h O hm)
      simp only [Value.ADTV.injEq] at e1 e2
      exact e2.1.trans e1.1.symm
    · obtain ⟨-, h⟩ := perT_foI hf (fun _ h => by cases h) (h O hm)
      simp only [canonD, Value.ADTV.injEq] at h
      exact h.1.symm

/-- The fields of a data value the same as itself are the same as themselves. -/
theorem selfsW_adtE {Ws : Oracle → Prop} {s c : Id} {tps Fs : List Ty} {xs : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : SelfW Ws A P (.ADTType s tps) (.ADTV c tps xs)) : SelfsW Ws A P (erase_all Fs) xs := by
  obtain ⟨_, _, Fs', e, hF', hx⟩ := tcv_adt h.1
  simp only [Value.ADTV.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [hF] at hF'
  cases hF'
  refine ⟨hx, fun on W hW => ?_⟩
  rcases (em (foI P (.ADTType s tps))).symm with hf | hf
  · obtain ⟨-, _, _, _, _, e1, e2, hF', hl⟩ := (perT_adt hf).1 (h.2 on W hW)
    simp only [Value.ADTV.injEq, true_and] at e1 e2
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨-, rfl⟩ := e2
    rw [hF] at hF'
    cases hF'
    exact hl
  · obtain ⟨_, _, _, e, hF', hx⟩ := tcv_adt (perT_tcv _ _ _ (h.2 on W hW))
    simp only [Value.ADTV.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    cases hF.symm.trans hF'
    exact perL_self_foI (foTys_all.1 (ctorTys_foTys hF hf.1)) (FoKeys.ctorTys hF hf.2)
      (perTy_fields (perT_perTy (h.2 on W hW)) hf.1 hF) hx

/-- Data values of one class are of one constructor, whose fields are of one class position by
position. -/
theorem sameW_adt_inv {Ws : Oracle → Prop} (hm : Ws O) {s : Id} {tps : List Ty} {a b : Value}
    (h : SameW Ws A P (.ADTType s tps) a b) :
    ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs (SameW Ws A P) (erase_all Fs) xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h⟩ := h
    obtain ⟨c, xs, Fs, rfl, hF, -⟩ := tcv_adt h1.1
    obtain ⟨c', ys, Fs', rfl, hF', -⟩ := tcv_adt h2.1
    have e : c' = c := by
      rcases h with h | h
      · exact both_adt_ctor hm h
      · obtain ⟨_, e, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
        simp only [Value.ADTV.injEq] at e
        exact e.1
    subst e
    rw [hF] at hF'
    cases hF'
    refine ⟨_, xs, ys, Fs, rfl, rfl, hF, relTs_of_stepLW ⟨selfsW_adtE hF h1, selfsW_adtE hF h2,
      h.imp (both_adt hF hm) fun h => ?_⟩⟩
    obtain ⟨_, e, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Value.ADTV.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact h
  | symm _ ih =>
    obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, h⟩ := ih
    exact ⟨c, ys, xs, Fs, rfl, rfl, hF, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, h⟩ := ih1
    obtain ⟨c', ys', zs, Fs', he, rfl, hF', h'⟩ := ih2
    simp only [Value.ADTV.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hF] at hF'
    cases hF'
    exact ⟨c, xs, zs, Fs, rfl, rfl, hF, relTs_trans h h'⟩

theorem csame_adt_inv {s : Id} {tps : List Ty} {a b : Value} (h : CSame O P (.ADTType s tps) a b) :
    ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs (CSame O P) (erase_all Fs) xs ys :=
  sameW_adt_inv world_self h

end Inox.Joined
