/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyKindOf
import all Inox.Semantics

@[expose] public section

/-!
# Kinds whose map keys a signature types alike

A signature types the keys of maps of the kind `.other a` only at the types of its elements of that
kind. A signature with more elements may type more of them: `othersOk ok` asks that the type
parameters `.other a` at the kinds of keys are of `ok`, those that both signatures type alike.
`keysCov` asks it of the kinds of the keys of every map in a kind, also of those that the fields of
sorts with type arguments put at their type arguments (the sorts of `kp`), and `keysCov_subst`
gives it for the fields of a sort at its type arguments.
-/

namespace Inox.Encoded

open Inox.Semantics

section
variable (ok : Id → Bool) (ar : Id → Option Nat) (pkOk : Bool)

mutual
/-- The type parameters of a kind of keys, outside functions, are of `ok`, its type arguments are
there only where `pa`, and its datatypes have type arguments, of the kind of the type parameters of
sorts, only where `pkOk`. -/
def othersOk (pa : Bool) : Kind → Bool
  | .other a => ok a
  | .param _ => pa
  | .adt s => ar s == some 0 || pkOk
  | .tuple ks => othersOks pa ks
  | .app _ ks => othersOks pa ks
  | .set k => othersOk pa k
  | .map k v => othersOk pa k && othersOk pa v
  | _ => true
/-- `othersOk` at each kind. -/
def othersOks (pa : Bool) : List Kind → Bool
  | [] => true
  | k :: ks => othersOk pa k && othersOks pa ks
end

variable (kp : Id → Bool)

mutual
/-- The kinds of the keys of the maps of a kind are of `othersOk`, also the type arguments of the
sorts of `kp`, which their fields may put in keys. -/
def keysCov (pa : Bool) : Kind → Bool
  | .map k v => othersOk ok ar pkOk pa k && keysCov pa k && keysCov pa v
  | .tuple ks => keysCovs pa ks
  | .set k => keysCov pa k
  | .app s ks => keysCovs pa ks && (!kp s || othersOks ok ar pkOk pa ks)
  | _ => true
/-- `keysCov` at each kind. -/
def keysCovs (pa : Bool) : List Kind → Bool
  | [] => true
  | k :: ks => keysCov pa k && keysCovs pa ks
end
end

section
variable {ok : Id → Bool} {ar : Id → Option Nat} {pkOk : Bool} {kp : Id → Bool}

theorem othersOks_getD {pa : Bool} : ∀ {ks : List Kind}, othersOks ok ar pkOk pa ks = true → ∀ (i : Nat),
    othersOk ok ar pkOk pa ((ks[i]?).getD .int) = true
  | [], _, _ => by simp [othersOk]
  | k :: ks, h, i => by
    simp only [othersOks, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using othersOks_getD h.2 i

theorem keysCovs_getD {pa : Bool} : ∀ {ks : List Kind}, keysCovs ok ar pkOk kp pa ks = true → ∀ (i : Nat),
    keysCov ok ar pkOk kp pa ((ks[i]?).getD .int) = true
  | [], _, _ => by simp [keysCov]
  | k :: ks, h, i => by
    simp only [keysCovs, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using keysCovs_getD h.2 i

mutual
/-- `othersOk` at the fields of a sort, at type arguments of `othersOk`. -/
theorem othersOk_subst {b pa : Bool} {ks : List Kind} (hks : b = true → othersOks ok ar pkOk pa ks = true) :
    ∀ k, othersOk ok ar pkOk b k = true → othersOk ok ar pkOk pa (substKind ks k) = true
  | .param i, h => by
    simp only [othersOk] at h
    simpa only [substKind] using othersOks_getD (hks h) i
  | .tuple ls, h => by
    simp only [othersOk, substKind] at h ⊢; exact othersOks_subst hks ls h
  | .app s ls, h => by
    simp only [othersOk, substKind] at h ⊢; exact othersOks_subst hks ls h
  | .set l, h => by
    simp only [othersOk, substKind] at h ⊢; exact othersOk_subst hks l h
  | .map k v, h => by
    simp only [othersOk, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨othersOk_subst hks k h.1, othersOk_subst hks v h.2⟩
  | .fn ls l, _ => by simp only [substKind, othersOk]
  | .elem _, h | .int, h | .bool, h | .bag _, h | .adt _, h | .prim _, h | .other _, h
  | .prop, h => by revert h; simp only [substKind, othersOk]; exact id
theorem othersOks_subst {b pa : Bool} {ks : List Kind} (hks : b = true → othersOks ok ar pkOk pa ks = true) :
    ∀ ls, othersOks ok ar pkOk b ls = true → othersOks ok ar pkOk pa (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [othersOks, substKinds, Bool.and_eq_true] at h ⊢
    exact ⟨othersOk_subst hks l h.1, othersOks_subst hks ls h.2⟩
end

mutual
/-- `keysCov` at the fields of a sort, at type arguments of `keysCov`, and of `othersOk` where the
fields may put them in keys (`b`). -/
theorem keysCov_subst {b pa : Bool} {ks : List Kind} (hks : keysCovs ok ar pkOk kp pa ks = true)
    (hko : b = true → othersOks ok ar pkOk pa ks = true) :
    ∀ k, keysCov ok ar pkOk kp b k = true → keysCov ok ar pkOk kp pa (substKind ks k) = true
  | .param i, _ => by simpa only [substKind] using keysCovs_getD hks i
  | .tuple ls, h => by
    simp only [keysCov, substKind] at h ⊢; exact keysCovs_subst hks hko ls h
  | .app s ls, h => by
    simp only [keysCov, substKind, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨keysCovs_subst hks hko ls h.1, h.2.imp id (othersOks_subst hko ls)⟩
  | .set l, h => by
    simp only [keysCov, substKind] at h ⊢; exact keysCov_subst hks hko l h
  | .map k v, h => by
    simp only [keysCov, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨⟨othersOk_subst hko k h.1.1, keysCov_subst hks hko k h.1.2⟩, keysCov_subst hks hko v h.2⟩
  | .fn ls l, _ => by simp only [substKind, keysCov]
  | .elem _, h | .int, h | .bool, h | .bag _, h | .adt _, h | .prim _, h | .other _, h
  | .prop, h => by revert h; simp only [substKind, keysCov]; exact id
theorem keysCovs_subst {b pa : Bool} {ks : List Kind} (hks : keysCovs ok ar pkOk kp pa ks = true)
    (hko : b = true → othersOks ok ar pkOk pa ks = true) :
    ∀ ls, keysCovs ok ar pkOk kp b ls = true → keysCovs ok ar pkOk kp pa (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [keysCovs, substKinds, Bool.and_eq_true] at h ⊢
    exact ⟨keysCov_subst hks hko l h.1, keysCovs_subst hks hko ls h.2⟩
end

theorem keysCovs_map (f : Kind → Kind) {b pa : Bool} :
    ∀ {fs : List (Id × Kind)}, keysCovs ok ar pkOk kp b (fs.map Prod.snd) = true →
      (∀ k, keysCov ok ar pkOk kp b k = true → keysCov ok ar pkOk kp pa (f k) = true) →
      keysCovs ok ar pkOk kp pa ((fs.map fun p => (p.1, f p.2)).map Prod.snd) = true
  | [], _, _ => rfl
  | p :: fs, h, hf => by
    simp only [List.map_cons, keysCovs, Bool.and_eq_true] at h ⊢
    exact ⟨hf _ h.1, keysCovs_map f h.2 hf⟩
end

mutual
/-- Every type parameter and type argument is of `othersOk` where all are allowed. -/
theorem othersOk_true (ar : Id → Option Nat) : ∀ k, othersOk (fun _ => true) ar true true k = true
  | .tuple ks => by simp only [othersOk]; exact othersOks_true ar ks
  | .app _ ks => by simp only [othersOk]; exact othersOks_true ar ks
  | .set k => by simp only [othersOk]; exact othersOk_true ar k
  | .map k v => by simp only [othersOk, Bool.and_eq_true]; exact ⟨othersOk_true ar k, othersOk_true ar v⟩
  | .adt _ => by simp [othersOk]
  | .other _ | .param _ | .fn _ _ | .elem _ | .int | .bool | .bag _ | .prim _ | .prop => by
    simp only [othersOk]
theorem othersOks_true (ar : Id → Option Nat) : ∀ ks, othersOks (fun _ => true) ar true true ks = true
  | [] => rfl
  | k :: ks => by simp only [othersOks, Bool.and_eq_true]; exact ⟨othersOk_true ar k, othersOks_true ar ks⟩
end

mutual
/-- Every kind is of `keysCov` where all type parameters and type arguments are allowed. -/
theorem keysCov_true (ar : Id → Option Nat) (kp : Id → Bool) :
    ∀ k, keysCov (fun _ => true) ar true kp true k = true
  | .tuple ks => by simp only [keysCov]; exact keysCovs_true ar kp ks
  | .app _ ks => by
    simp only [keysCov, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨keysCovs_true ar kp ks, .inr (othersOks_true ar ks)⟩
  | .set k => by simp only [keysCov]; exact keysCov_true ar kp k
  | .map k v => by
    simp only [keysCov, Bool.and_eq_true]
    exact ⟨⟨othersOk_true ar k, keysCov_true ar kp k⟩, keysCov_true ar kp v⟩
  | .adt _ | .other _ | .param _ | .fn _ _ | .elem _ | .int | .bool | .bag _ | .prim _ | .prop => by
    simp only [keysCov]
theorem keysCovs_true (ar : Id → Option Nat) (kp : Id → Bool) :
    ∀ ks, keysCovs (fun _ => true) ar true kp true ks = true
  | [] => rfl
  | k :: ks => by
    simp only [keysCovs, Bool.and_eq_true]; exact ⟨keysCov_true ar kp k, keysCovs_true ar kp ks⟩
end

/-! ## Written types of keys whose type parameters are of `ok` -/

section
variable {K : EncCfg} {ar : Id → Option Nat} {pk : Kind}

mutual
/-- A closed type of `keyOkK` is of `keyOkK` whatever type parameters it allows. -/
theorem keyOkK_closed {tp tp' : Id → Bool} : ∀ {t : Ty}, closedK t = true →
    keyOkK K ar pk tp t = true → keyOkK K ar pk tp' t = true
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .BagType _, _, _ => by simp only [keyOkK]
  | .TupleType ts, hc, h => by
    simp only [closedK, keyOkK] at hc h ⊢; exact keyOkKs_closed hc h
  | .SetType t, hc, h => by
    simp only [closedK, keyOkK] at hc h ⊢; exact keyOkK_closed hc h
  | .RefinementType _ t _, hc, h => by
    simp only [closedK, keyOkK] at hc h ⊢; exact keyOkK_closed hc h
  | .MapType k v, hc, h => by
    simp only [closedK, keyOkK, Bool.and_eq_true] at hc h ⊢
    exact ⟨keyOkK_closed hc.1 h.1, keyOkK_closed hc.2 h.2⟩
  | .ADTType s ts, hc, h => by
    simp only [closedK] at hc
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte] at h2 ⊢; exact keyOksK_closed hc h2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h2 ⊢
      exact h2.imp id fun h => ⟨h.1, keyArgsK_closed h.2⟩
  | .TypeParameter _, hc, _ | .FunctionType _ _, hc, _ | .PiType _ _, hc, _ | .PropType, hc, _
  | .SigmaType _ _, hc, _ => by simp [closedK] at hc
theorem keyOkKs_closed {tp tp' : Id → Bool} : ∀ {ts : List Ty}, closedKs ts = true →
    keyOkKs K ar pk tp ts = true → keyOkKs K ar pk tp' ts = true
  | [], _, _ => rfl
  | _ :: _, hc, h => by
    simp only [closedKs, keyOkKs, Bool.and_eq_true] at hc h ⊢
    exact ⟨keyOkK_closed hc.1 h.1, keyOkKs_closed hc.2 h.2⟩
theorem keyOksK_closed {tp tp' : Id → Bool} : ∀ {ts : List Ty}, closedKs ts = true →
    keyOkKs K ar pk tp ts = true → keyOkKs K ar pk tp' ts = true := keyOkKs_closed
theorem keyArgsK_closed {tp tp' : Id → Bool} : ∀ {ts : List Ty},
    keyArgsK K ar pk tp ts = true → keyArgsK K ar pk tp' ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [keyArgsK, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, keyOkK_closed h.1.1.1 h.1.2⟩, keyArgsK_closed h.2⟩
end

theorem othersOks_append_left {ok : Id → Bool} {pkOk pa : Bool} :
    ∀ {ks : List Kind} {ls : List Kind}, othersOks ok ar pkOk pa (ks ++ ls) = true → othersOks ok ar pkOk pa ks = true
  | [], _, _ => rfl
  | _ :: _, _, h => by
    simp only [List.cons_append, othersOks, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, othersOks_append_left h.2⟩

theorem othersOks_append_right {ok : Id → Bool} {pkOk pa : Bool} :
    ∀ {ks : List Kind} {ls : List Kind}, othersOks ok ar pkOk pa (ks ++ ls) = true → othersOks ok ar pkOk pa ls = true
  | [], _, h => h
  | _ :: _, _, h => by
    simp only [List.cons_append, othersOks, Bool.and_eq_true] at h
    exact othersOks_append_right h.2

variable (hK : ∀ a, K.tparam a = .other a) {ok : Id → Bool} {pkOk pa : Bool}
include hK

set_option linter.unusedSectionVars false in
mutual
/-- A written type of keys whose kind has type parameters of `ok` is of `keyOkK` at `ok`. -/
theorem keyOkK_of_others : ∀ {t : Ty}, othersOk ok ar pkOk pa (kindOf K t) = true →
    keyOkK K ar pk (fun _ => true) t = true → keyOkK K ar pk ok t = true
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .BagType _, _, _ | .FunctionType _ _, _, _ | .PiType _ _, _, _ | .PropType, _, _ => by simp only [keyOkK]
  | .TypeParameter a, ho, _ => by simpa only [kindOf, hK, othersOk, keyOkK] using ho
  | .TupleType ts, ho, h => by
    simp only [kindOf, othersOk] at ho; simp only [keyOkK] at h ⊢; exact keyOkKs_of_others ho h
  | .SetType t, ho, h => by
    simp only [kindOf, othersOk] at ho; simp only [keyOkK] at h ⊢; exact keyOkK_of_others ho h
  | .RefinementType _ t _, ho, h => by
    simp only [kindOf] at ho; simp only [keyOkK] at h ⊢; exact keyOkK_of_others ho h
  | .MapType k v, ho, h => by
    simp only [kindOf, othersOk, Bool.and_eq_true] at ho
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    exact ⟨keyOkK_of_others ho.1 h.1, keyOkK_of_others ho.2 h.2⟩
  | .SigmaType ps t, ho, h => by
    simp only [kindOf, othersOk] at ho
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    have h2 := othersOks_append_right ho
    simp only [othersOks, Bool.and_eq_true] at h2
    exact ⟨keyOkKP_of_others (othersOks_append_left ho) h.1, keyOkK_of_others h2.1 h.2⟩
  | .ADTType s ts, ho, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [kindOf] at ho
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte, othersOk] at h2 ho ⊢
      exact keyOkKs_of_others (othersOks_append_left ho) h2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h2 ⊢
      exact h2.imp id fun h => ⟨h.1, keyArgsK_closed h.2⟩
theorem keyOkKs_of_others : ∀ {ts : List Ty}, othersOks ok ar pkOk pa (kindsOf K ts) = true →
    keyOkKs K ar pk (fun _ => true) ts = true → keyOkKs K ar pk ok ts = true
  | [], _, _ => rfl
  | _ :: _, ho, h => by
    simp only [kindsOf, othersOks, Bool.and_eq_true] at ho
    simp only [keyOkKs, Bool.and_eq_true] at h ⊢
    exact ⟨keyOkK_of_others ho.1 h.1, keyOkKs_of_others ho.2 h.2⟩
theorem keyOkKP_of_others : ∀ {ps : List Param}, othersOks ok ar pkOk pa (kindsOfP K ps) = true →
    keyOkKP K ar pk (fun _ => true) ps = true → keyOkKP K ar pk ok ps = true
  | [], _, _ => rfl
  | .Param _ _ :: _, ho, h => by
    simp only [kindsOfP, othersOks, Bool.and_eq_true] at ho
    simp only [keyOkKP, Bool.and_eq_true] at h ⊢
    exact ⟨keyOkK_of_others ho.1 h.1, keyOkKP_of_others ho.2 h.2⟩
end
end

end Inox.Encoded
