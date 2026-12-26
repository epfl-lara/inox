/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# The values of the query that values of the input are lowered to

The relation of the values of the input with those of the query (`VK`) goes from the input to the
query. For the kinds and the types that `lamArgB` accepts it covers the query: every value of the
type is one that a value of the input of the kind is lowered to (`lamArgs_back`). These are the
primitive types, the tuples of these types, the types of the values of the type parameters, and the
datatypes, recursive ones included, whose constructors are all those of constructors of the input,
with fields of such types.

Function values are not of these: an integer may be the code of none. A datatype with such a field
has no preimage at that value either, and `lamArgB` refuses it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge Inox.Encoded
open Smtm Eo SmtEval

/-- The datatype `s` of the query has constructions of `c` alone, of one integer: it is that of the
values of a type parameter of the input. -/
def wrapsB (D : List Data) (c s : Id) : Bool :=
  D.all fun d => decide (d.name ≠ s) || d.ctors.all fun (c', fs) =>
    decide (c' = c) && (match fs with
      | [(_, .IntegerType)] => true
      | _ => false)

mutual
/-- Every value of the type `T` of the query is one that a value of the kind `k` is lowered to, where the pairs of `A` are sorts of the input and datatypes of the query of which
this holds. -/
def backB (D : List Data) (A : List (Id × Id)) : LK → Ty → Bool
  | .int, .IntegerType | .bool, .BooleanType | .real, .RealType | .str, .StringType => true
  | .prim, .IntegerType | .prim, .BooleanType | .prim, .RealType | .prim, .StringType
  | .prim, .BVType _ _ => true
  | .bv s w, .BVType s' w' => decide (s = s') && decide (w = w')
  | .data s, .ADTType s' [] => A.contains (s, s')
  | .tuple ks, .TupleType Ts => backsB D A ks Ts
  | .char, .BVType s w => decide (s = false ∧ w = 16)
  | .sbv w, .BVType s w' => decide (s = false ∧ w = w')
  | .wrap w, .ADTType s' [] => wrapsB D w.2 s'
  | _, _ => false
/-- `backB` of each kind and type. -/
def backsB (D : List Data) (A : List (Id × Id)) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => backB D A k T && backsB D A ks Ts
  | _, _ => false
end

/-- Each constructor of a datatype of `A` is that of a constructor of its sort of the input, at the
type arguments of one of `cs`, whose fields `backB` accepts. -/
def dataBackB (D : List Data) (K : Id → List Ty → Option Id) (T : Id → List Ty → Option (Id × List LK))
    (cs : List (Id × List Ty)) (A : List (Id × Id)) : Bool :=
  A.all fun (s, s') => D.all fun d => decide (d.name ≠ s') || d.ctors.all fun (c', fs) =>
    cs.any fun (c, θ) => decide (K c θ = some c') && (match T c θ with
      | some (s1, ks) => decide (s1 = s) && backsB D A ks (fs.map Prod.snd)
      | none => false)

mutual
/-- The sorts of the input of the kind `k`, with the datatypes of the query at their places in the
type `T`. -/
def kindPairs : LK → Ty → List (Id × Id)
  | .data s, .ADTType s' _ => [(s, s')]
  | .tuple ks, .TupleType Ts => kindsPairs ks Ts
  | _, _ => []
/-- `kindPairs` of each kind and type. -/
def kindsPairs : List LK → List Ty → List (Id × Id)
  | k :: ks, T :: Ts => kindPairs k T ++ kindsPairs ks Ts
  | _, _ => []
end

/-- The pairs `A` with those that the fields of their constructors reach in `n` steps. -/
def closePairs (D : List Data) (K : Id → List Ty → Option Id) (T : Id → List Ty → Option (Id × List LK))
    (cs : List (Id × List Ty)) : Nat → List (Id × Id) → List (Id × Id)
  | 0, A => A
  | n + 1, A => closePairs D K T cs n (A ++ A.flatMap fun (s, s') =>
      (D.filter (·.name == s')).flatMap fun (d : Data) => d.ctors.flatMap fun (c', fs) =>
        cs.flatMap fun (c, θ) => if K c θ = some c' then (match T c θ with
          | some (s1, ks) => if s1 = s then kindsPairs ks (fs.map Prod.snd) else []
          | none => []) else []).eraseDups

/-- Every value of the types `Ts` of the query is one that values of the kinds `ks` of the input are
lowered to, for the constructors `cs` of the input at type arguments. -/
def lamArgsB (D : List Data) (K : Id → List Ty → Option Id) (T : Id → List Ty → Option (Id × List LK))
    (cs : List (Id × List Ty)) (ks : List LK) (Ts : List Ty) : Bool :=
  let A := closePairs D K T cs (D.length + 1) (kindsPairs ks Ts)
  dataBackB D K T cs A && backsB D A ks Ts

section
variable [FunTyping] {D : List Data} {K : CMap} {cs : List (Id × List Ty)} {A : List (Id × Id)}
  {Cd : Vals} {C : Codes} {CT : DCodes}
  (hdir : ∀ p ∈ A, ∀ c tps ks, K.kinds c tps = some (p.1, ks) → ∀ vs,
    C.rep c tps vs = vs ∧ Cd.data (.ADTV c tps vs))

include hdir

-- `back_vals` needs `hdir` through `back_val` alone
set_option linter.unusedSectionVars false in
mutual
theorem back_val (hA : dataBackB D K K.kinds cs A = true) : ∀ (w : Value) {k : LK} {U : Ty},
    backB D A k U = true → HasV D w U →
      ∃ v, Has K.kinds Cd k v ∧ VK K C k v w CT
  | w, k, U, h, hw => by
    have prim : ∀ {k : LK}, k.primLike = true → Has K.kinds Cd k w →
        ∃ v, Has K.kinds Cd k v ∧ VK K C k v w CT := fun hp hh => ⟨w, hh, vk_primLike hp hh⟩
    unfold backB at h
    split at h
    case h_11 s s' =>
      match w, hw with
      | .ADTV c' tps vs, hw =>
        simp only [HasV] at hw
        obtain ⟨rfl, d, i, fs, hf, hd, hvs⟩ := hw
        obtain ⟨hdD, hci⟩ := findCtor_spec hf
        have h1 := List.all_eq_true.mp hA _ (List.contains_iff_mem.mp h)
        have h2 := List.all_eq_true.mp h1 _ hdD
        simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at h2
        have h3 := List.all_eq_true.mp h2 _ (List.mem_of_getElem? hci)
        obtain ⟨⟨c, tps⟩, -, h4⟩ := List.any_eq_true.mp h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        obtain ⟨hK, h4⟩ := h4
        split at h4
        · next s1 ks hT =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
          obtain ⟨rfl, h4⟩ := h4
          obtain ⟨us, hH, hV⟩ := back_vals hA vs h4 hvs
          have hd := hdir _ (List.contains_iff_mem.mp h) _ _ _ hT us
          exact ⟨.ADTV c tps us, .data hT hH hd.2,
            vk_adt_iff.mpr ⟨_, _, _, _, _, rfl, hK, hT, by rw [hd.1]; exact hV⟩⟩
        · cases h4
    case h_12 ks Ts =>
      match w, hw with
      | .TupleV vs, hw =>
        simp only [HasV] at hw
        obtain ⟨us, hH, hV⟩ := back_vals hA vs h hw.2
        exact ⟨.TupleV us, hH, by simpa only [VK] using hV⟩
    case h_13 =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
      obtain ⟨x, rfl, -, h0, h1⟩ := hasV_bv hw
      exact ⟨.CharV x, .char ⟨h0, h1⟩, by simp only [VK]; exact ⟨x, rfl, rfl, by decide, h0, h1⟩⟩
    case h_14 =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
      obtain ⟨x, rfl, hr⟩ := hasV_bv hw
      exact ⟨.BVV true _ x, .sbv hr, by simp only [VK]; exact ⟨x, rfl, rfl, hr⟩⟩
    case h_10 s w0 s' w' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨x, rfl, hr⟩ := hasV_bv hw
      exact prim rfl (.bv hr)
    case h_15 a s' =>
      match w, hw with
      | .ADTV c' tps vs, hw =>
        simp only [HasV] at hw
        obtain ⟨rfl, d, i, fs, hf, hd, hvs⟩ := hw
        obtain ⟨hdD, hci⟩ := findCtor_spec hf
        have h2 := List.all_eq_true.mp h _ hdD
        simp only [hd, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at h2
        have h3 := List.all_eq_true.mp h2 _ (List.mem_of_getElem? hci)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨rfl, h3⟩ := h3
        split at h3
        swap
        · cases h3
        match vs, hvs with
        | [.IntV i], _ => exact ⟨.GenericV a.1 i, .wrap i, by simp only [VK]; exact ⟨i, [], rfl, rfl⟩⟩
    case h_16 => cases h
    all_goals
      cases w <;> try (no_hasV hw)
    case h_1 => exact prim rfl (.int _)
    case h_2 => exact prim rfl (.bool _)
    case h_3 =>
      simp only [HasV] at hw
      obtain ⟨q, rfl, rfl⟩ := hw
      exact prim rfl (.real (rat_canon q))
    case h_4 =>
      simp only [HasV] at hw
      exact prim rfl (.str hw)
    all_goals exact prim rfl (.prim rfl)
theorem back_vals (hA : dataBackB D K K.kinds cs A = true) : ∀ (ws : List Value) {ks : List LK}
    {Us : List Ty}, backsB D A ks Us = true → HasVs D ws Us →
      ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs ws CT
  | [], ks, Us, h, hw => by
    cases Us with
    | cons => simp [HasVs] at hw
    | nil =>
      cases ks with
      | cons => simp [backsB] at h
      | nil => exact ⟨[], .tupleNil, by simp only [VKs]⟩
  | w :: ws, ks, Us, h, hw => by
    cases Us with
    | nil => simp [HasVs] at hw
    | cons U Us =>
      cases ks with
      | nil => simp [backsB] at h
      | cons k ks =>
        simp only [backsB, Bool.and_eq_true] at h
        simp only [HasVs] at hw
        obtain ⟨v, h1, h2⟩ := back_val hA w h.1 hw.1
        obtain ⟨vs, h4, h5⟩ := back_vals hA ws h.2 hw.2
        exact ⟨v :: vs, .tupleCons h1 h4, by simp only [VKs]; exact ⟨h2, h5⟩⟩
end

omit hdir in
/-- **Values of the query of the types `Us` are ones that values of the input are lowered to**, for
the kinds and types that `lamArgsB` accepts. -/
theorem lamArgs_back {ks : List LK} {Us : List Ty} {ws : List Value}
    (h : lamArgsB D K K.kinds cs ks Us = true)
    (hdir : ∀ p ∈ closePairs D K K.kinds cs (D.length + 1) (kindsPairs ks Us), ∀ c tps ks',
      K.kinds c tps = some (p.1, ks') → ∀ vs, C.rep c tps vs = vs ∧ Cd.data (.ADTV c tps vs))
    (hw : List.Forall₂ (HasV D) ws Us) :
    ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs ws CT := by
  simp only [lamArgsB, Bool.and_eq_true] at h
  exact back_vals hdir h.1 ws h.2 (hasVs_iff.mpr hw)

end

end Inox.Joined
