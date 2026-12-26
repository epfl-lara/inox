/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesCheck
public import Inox.QuotEqBody
import all Inox.Semantics

@[expose] public section

/-!
# The check that the sorts with an equality are quotients by decided formulas

`quotsCheck S fs0 fse` checks, of each sort with an equality of the signature `S` (`CSig.eqs`), that it
has the shape of `Inox.Encoded.QuotShape` in programs with the functions `fs0` and `fse`: one constructor of one field, of
a sort with one constructor of integer and Boolean fields, and an equality whose body is the same
formula over these fields in both programs (`funFormB`), decided to be an equivalence. `quotsCheck_sound`
gives the shapes, from which `Inox.Encoded.quotPremises_of_shapes` gives the premises of the sorts with an
equality.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Input
open Inox.Quotient (EqForm FunOk progFuns eqBodyOk parseEq)

/-- The formula of the body of the equality `f` of the program, where it has two parameters and the
formula is decided to be an equivalence. -/
def funFormB (fs : List FunDef) (f : Id) (names : List Id) (ks : List Inox.Quotient.Kind) : Option EqForm :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ _ [x, y] _ _ body) =>
    if eqBodyOk x y names ks body then parseEq x y names ks body else none
  | _ => none

theorem funFormB_sound {P : Program} {f : Id} {names : List Id} {ks : List Inox.Quotient.Kind}
    {φ : EqForm} (h : funFormB (progFuns P) f names ks = some φ) : FunOk P f names ks φ := by
  unfold funFormB at h
  split at h
  · rename_i f' tps0 x y pts r body hf
    split at h
    · exact ⟨f', tps0, x, y, pts, r, body, hf, by assumption, h⟩
    · cases h
  · cases h

/-- The sort `s` with the equality `f` is a quotient of a constructor of scalar fields by a decided
formula, the same in both programs. -/
def quotShapeB (S : CSig) (fs0 fse : List FunDef) (s f : Id) : Bool :=
  match S.ctors.filter (fun e => e.2.1 == s) with
  | [(_, _, [(_, .adt p)])] =>
    match S.ctors.filter (fun e => e.2.1 == p) with
    | [(c, _, fsP)] =>
      (match S.ctors.lookup c with
        | some (p', _) => p' == p
        | none => false) &&
      match fsP.mapM (fun q => scalarKind q.2) with
      | some ks =>
        match funFormB fs0 f (fsP.map Prod.fst) ks, funFormB fse f (fsP.map Prod.fst) ks with
        | some φ, some φ' => φ == φ'
        | _, _ => false
      | none => false
    | _ => false
  | _ => false

/-- Every sort with an equality is a quotient of a constructor of scalar fields by a decided formula. -/
def quotsCheck (S : CSig) (fs0 fse : List FunDef) : Bool :=
  S.eqs.all fun e => quotShapeB S fs0 fse e.1 e.2

theorem lookup_mem' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β}, l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    simp only [List.lookup_cons] at h
    by_cases e : c = d
    · subst e
      simp only [beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · have : (c == d) = false := by simpa using e
      simp only [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- The entries of a sort, where the constructors of the sort are one. -/
theorem filter_one {l : List (Id × Id × List (Id × Kind))} {s c t : Id} {fs : List (Id × Kind)}
    (h : l.filter (fun e => e.2.1 == s) = [(c, t, fs)]) {c' : Id} {fs' : List (Id × Kind)}
    (hm : l.lookup c' = some (s, fs')) : c' = c ∧ fs' = fs := by
  have h1 : (c', s, fs') ∈ l.filter (fun e => e.2.1 == s) := List.mem_filter.mpr ⟨lookup_mem' hm, by simp⟩
  rw [h] at h1
  simp only [List.mem_singleton, Prod.mk.injEq] at h1
  exact ⟨h1.1, h1.2.2⟩

theorem quotShapeB_sound {S : CSig} {Ps P : Program} {s f : Id}
    (h : quotShapeB S (progFuns Ps) (progFuns P) s f = true) :
    QuotShape S.sig Ps P s f := by
  unfold quotShapeB at h
  split at h
  · rename_i cq t fq p hs
    split at h
    · rename_i c t' fsP hp
      simp only [Bool.and_eq_true] at h
      obtain ⟨hl, h⟩ := h
      split at hl
      · rename_i p' fsL hc
        simp only [beq_iff_eq] at hl
        subst hl
        obtain ⟨-, rfl⟩ := filter_one hp hc
        split at h
        · rename_i ks hk
          split at h
          · rename_i φ φ' h0 h1
            simp only [beq_iff_eq] at h
            subst h
            exact ⟨cq, fq, p', c, fsL, ks, φ, fun c' fs hm => filter_one hs hm,
              fun c' fs hm => filter_one hp hm, hc, hk, funFormB_sound h0, funFormB_sound h1⟩
          · cases h
        · cases h
      · cases hl
    · cases h
  · cases h

theorem quotsCheck_sound {S : CSig} {Ps P : Program} (h : quotsCheck S (progFuns Ps) (progFuns P) = true) :
    ∀ s f, S.sig.eqs s = some f → QuotShape S.sig Ps P s f := by
  intro s f hs
  exact quotShapeB_sound (List.all_eq_true.mp h _ (lookup_mem' hs))

end Inox.Encoded
