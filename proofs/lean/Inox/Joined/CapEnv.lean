/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CapRep
public import Inox.Joined.PureTerms
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Closures whose captured values are replaced

A map `q` of values that keeps the primitive ones replaces the values that a closure captures (`mapCaps`)
where the variables of its environment are given the replaced values (`capture_map`), and the expressions of
`pkind`, which read variables of primitive values only, have the same values there (`pkind_map`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge
open Inox.Quotient (mapBind mapCaps lookup_mapBind)

theorem trim_map (q : Value → Value) (e : Expr) : ∀ (vs : List Binding) (seen : List Id),
    trim_vars e seen (vs.map (mapBind q)) = (trim_vars e seen vs).map (mapBind q)
  | [], _ => by simp only [List.map_nil, trim_vars]
  | .Binding y v :: vs, seen => by
    simp only [List.map_cons, mapBind, trim_vars, trim_map q e vs]
    split <;> rfl

theorem insert_map (q : Value → Value) (b : Binding) : ∀ vs : List Binding,
    insert_binding (mapBind q b) (vs.map (mapBind q)) = (insert_binding b vs).map (mapBind q)
  | [] => by simp only [List.map_nil, insert_binding, List.map_cons]
  | .Binding y v :: vs => by
    obtain ⟨x, w⟩ := b
    have := insert_map q (.Binding x w) vs
    simp only [mapBind] at this
    simp only [List.map_cons, mapBind, insert_binding, this]
    split <;> rfl

theorem sort_map (q : Value → Value) : ∀ vs : List Binding,
    sort_bindings (vs.map (mapBind q)) = (sort_bindings vs).map (mapBind q)
  | [] => by simp only [List.map_nil, sort_bindings]
  | b :: vs => by simp only [List.map_cons, sort_bindings, sort_map q vs, insert_map]

/-- What a closure captures in an environment of replaced values is what it captures, replaced. -/
theorem capture_map (q : Value → Value) (tys : List TypeBinding) (vs : List Binding) (ps : List Param) (b : Expr)
    (e : Expr) :
    mapCaps q (.ClosureV ps b (capture (.Env tys vs) e)) = .ClosureV ps b (capture (.Env tys (vs.map (mapBind q))) e) := by
  simp only [capture, mapCaps, trim_map, sort_map]

mutual
/-- The expressions of `pkind` read variables that have kinds only. -/
theorem pkind_free : ∀ (e : Expr) (kd : Id → Option ValK), (pkind kd e).isSome = true →
    ∀ z, occurs_free z e = true → (kd z).isSome = true
  | e, kd, h, z, hz => by
    obtain ⟨κ, h⟩ := Option.isSome_iff_exists.mp h
    cases e with
    | Variable y =>
      simp only [occurs_free, decide_eq_true_eq] at hz
      subst hz
      simpa only [pkind] using Option.isSome_iff_exists.mpr ⟨_, h⟩
    | Let x v b =>
      simp only [pkind] at h
      simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hz
      split at h
      · next k hk =>
        rcases hz with hz | ⟨hz1, hz2⟩
        · exact pkind_free v kd (by simp [hk]) z hz
        · have := pkind_free b _ (Option.isSome_iff_exists.mpr ⟨_, h⟩) z hz2
          split at this
          · next he => simp [he] at hz1
          · exact this
      · cases h
    | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | StringConcat a b
    | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [pkind] at h
      obtain ⟨ha, hb⟩ := binK_isSome h
      simp only [occurs_free, Bool.or_eq_true] at hz
      exact hz.elim (pkind_free a kd ha z) (pkind_free b kd hb z)
    | Not a | UMinus a | BVNot a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, -⟩ := h
      simp only [occurs_free] at hz
      exact pkind_free a kd (by simp [hk]) z hz
    | StringLength a | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a
    | BVNarrowingCast a _ | BVWideningCast a _ | IntToBV _ _ a =>
      have ha : (pkind kd a).isSome = true := by
        cases hk : pkind kd a <;> simp [pkind, hk] at h ⊢
      simp only [occurs_free] at hz
      exact pkind_free a kd ha z hz
    | IfExpr c a b | SubString c a b =>
      have hc : (pkind kd c).isSome = true ∧ (pkind kd a).isSome = true ∧
          (pkind kd b).isSome = true := by
        cases hk : pkind kd c <;> cases hk1 : pkind kd a <;> cases hk2 : pkind kd b <;>
          simp [pkind, hk, hk1, hk2, binK] at h ⊢ <;> split at h <;> simp at h
      simp only [occurs_free, Bool.or_eq_true] at hz
      rcases hz with hz | hz | hz
      · exact pkind_free c kd hc.1 z hz
      · exact pkind_free a kd hc.2.1 z hz
      · exact pkind_free b kd hc.2.2 z hz
    | And es | Or es =>
      simp only [pkind] at h
      split at h
      · next hs => simp only [occurs_free] at hz; exact pkindL_free es kd hs z hz
      · cases h
    | _ => simp [pkind, occurs_free] at h hz
theorem pkindL_free : ∀ (es : List Expr) (kd : Id → Option ValK),
    es.all (fun e => pkind kd e = some .bool) = true → ∀ z, occurs_free_exprs z es = true → (kd z).isSome = true
  | [], _, _, _, hz => by simp [occurs_free_exprs] at hz
  | e :: es, kd, h, z, hz => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [occurs_free_exprs, Bool.or_eq_true] at hz
    exact hz.elim (pkind_free e kd (by simp [h.1]) z) (pkindL_free es kd h.2 z)
end

/-- Values of the kinds of `pkind` but `other` are primitive. -/
theorem ValK.prim {κ : ValK} (h : κ ≠ .other) {w : Value} (hw : κ.has w) : Inox.Encoded.IsPrim w = true := by
  cases κ with
  | other => exact absurd rfl h
  | int => obtain ⟨_, rfl⟩ := hw; rfl
  | bool => obtain ⟨_, rfl⟩ := hw; rfl
  | real => obtain ⟨_, _, rfl, -⟩ := hw; rfl
  | char => obtain ⟨_, rfl⟩ := hw; rfl
  | str => obtain ⟨_, rfl⟩ := hw; rfl
  | bv => obtain ⟨_, rfl⟩ := hw; rfl

end Inox.Joined
