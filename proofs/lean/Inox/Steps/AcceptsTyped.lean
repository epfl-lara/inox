/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsCalls
public import Inox.Joined.StepCtx
import all Inox.Semantics

@[expose] public section

/-!
# Steps that the typed steps accept by the types of their terms

The steps that need the type of a term that is not a variable, which only the typed steps know
(`Joined.StepCtx.stepRoot`, through `tcE`).

- D8: `SimplifierWithPC.simplifyData` rewrites `(e._1, ..., e._n)` into `e` where `e` is of a tuple
  type of `n` components, for any `e`: `stepRoot` takes it where `tcE` gives `e` that type
  (`tuple_typed`).
- D7: it rewrites `C[tps](e.f_1, ..., e.f_n)` into `e` where `e` is of the type of the construction
  and of the constructor `C`, for any type arguments and any `e`: `stepRoot` takes it where `tcE`
  gives both the same type of data, the sort has no invariant, the fields have distinct names and
  some field is a field of no other constructor (`eta_typed_some`; and `eta_typed` for the first
  field). Where the step has to keep where the term gets stuck (`keep`), the sort must have no other
  constructor.

The check is `Joined.StepCtx.adtEtaT` in `stepRootV`. The gaps that remain of D7, where Inox
(`SimplifierWithPC.simplifyData`) makes the step whenever the path or the form of `e` says that `e`
is of `C` and `C` has a field:
- sorts with invariants (the construction checks the invariant on the fields of `e`, which a value
  of `e` needn't satisfy);
- constructors all of whose fields are fields of other constructors too (`someOnly`), and, with
  `keep`, sorts of several constructors (`soleCtor`): the facts of the path that make `e` of `C`
  aren't read.
-/

namespace Inox.Steps.AcceptsTyped

open Inox.Semantics Inox.Simplified Inox.Joined Inox.Steps.Accepts

/-- The selections of the components of `e` from the position `k + 1`, `n` of them. -/
def selsE (e : Expr) (k : Nat) : Nat → List Expr
  | 0 => []
  | n + 1 => .TupleSelect e ((k : Int) + 1) :: selsE e (k + 1) n

theorem selsE_length (e : Expr) : ∀ (k n : Nat), (selsE e k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [selsE, selsE_length e (k + 1) n]

theorem selsAt_selsE (e : Expr) : ∀ (k n : Nat), selsAt e ((k : Int) + 1) (selsE e k n) = true
  | _, 0 => rfl
  | k, n + 1 => by
    simp only [selsE, selsAt, exprEq_self, Bool.true_and]
    rw [show (k : Int) + 1 + 1 = ((k + 1 : Nat) : Int) + 1 by omega]
    exact selsAt_selsE e (k + 1) n

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {Γ : List (Id × Ty)}

theorem tcL_selsE {e : Expr} {Ts : List Ty} (hT : tcE cs ss GT [] Γ e = some (.TupleType Ts)) :
    ∀ (k n : Nat), k + n ≤ Ts.length → (tcL cs ss GT [] Γ (selsE e k n)).isSome = true
  | _, 0, _ => rfl
  | k, n + 1, h => by
    have hk : Ts[k]? = some Ts[k] := List.getElem?_eq_getElem (by omega)
    have ih := tcL_selsE hT (k + 1) n (by omega)
    obtain ⟨Us, hUs⟩ := Option.isSome_iff_exists.1 ih
    have hsel : tcE cs ss GT [] Γ (.TupleSelect e ((k : Int) + 1)) = some Ts[k] := by
      have h1 : (1 : Int) ≤ (k : Int) + 1 := by omega
      simp only [tcE, hT, h1, ↓reduceIte]
      simp [hk]
    simp [selsE, tcL, hsel, hUs]

/-- D8: the tuple of the components of a term of a tuple type of at least one component, whatever
the term, is the term, as `Joined.StepCtx.stepRoot` takes it. -/
theorem tuple_typed (fns : List FunDef) (pos : List Nat) (keep : Bool) (Gs : List Fact) {e : Expr}
    {Ts : List Ty} (hT : tcE cs ss GT [] Γ e = some (.TupleType Ts)) (hn : Ts ≠ []) :
    stepRoot cs ss GT fns ⟨"tuple", pos, e⟩ keep Γ Gs (.Tuple (selsE e 0 Ts.length)) = some e := by
  have ht : (tcE cs ss GT [] Γ (.Tuple (selsE e 0 Ts.length))).isSome = true := by
    obtain ⟨Us, hUs⟩ := Option.isSome_iff_exists.1 (tcL_selsE hT 0 Ts.length (by omega))
    simp [tcE, hUs]
  have hc : tupleEtaT cs ss GT Γ (.Tuple (selsE e 0 Ts.length)) e = true := by
    simp only [tupleEtaT, hT, tupleOfSels, selsE_length, beq_self_eq_true, Bool.and_true]
    have hs := selsAt_selsE e 0 Ts.length
    simp only [Nat.cast_zero, Int.zero_add] at hs
    simp only [hs, Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff]
    intro h
    exact hn (List.eq_nil_of_length_eq_zero (by simpa [selsE_length] using congrArg List.length h))
  simp [stepRoot, stepRootV, ht, hc]

/-- The selections of the fields `fs` of `e`, in order. -/
def selsA (e : Expr) (fs : List Param) : List Expr := fs.map fun p => .ADTSelector e (fieldName p)

theorem selsAdt_selsA (e : Expr) : ∀ fs : List Param, selsAdt e fs (selsA e fs) = true
  | [] => rfl
  | p :: fs => by
    have := selsAdt_selsA e fs
    simp only [selsA] at this
    simp [selsA, selsAdt, exprEq_self, this]

/-- D7: the construction of the fields of a term of its type, of a sort without invariant, with
some field that is a field of no other constructor, is the term, for any type arguments and any
term, as `Joined.StepCtx.stepRoot` takes it. -/
theorem eta_typed_some (fns : List FunDef) (pos : List Nat) (keep : Bool) (Gs : List Fact)
    {e : Expr} {c c0 s : Id} {fs : List Param} {tps A : List Ty}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hTt : tcE cs ss GT [] Γ (.ADT c tps (selsA e fs)) = some (.ADTType s A))
    (hTe : tcE cs ss GT [] Γ e = some (.ADTType s A)) (hi : Inox.Closures.noInvCtor cs ss c = true)
    (hd : (fs.map fieldName).Nodup) (hf : someOnly cs c fs = true)
    (hk : keep = true → soleCtor cs s c = true) :
    stepRoot cs ss GT fns ⟨"eta", pos, e⟩ keep Γ Gs (.ADT c tps (selsA e fs)) = some e := by
  have ha : adtOfSels cs (.ADT c tps (selsA e fs)) e = true := by
    simp [adtOfSels, hc, hd, selsAdt_selsA, hf]
  have hk' : (!keep || soleCtor cs s c) = true := by
    cases keep
    · rfl
    · simp [hk rfl]
  have hc' : adtEtaT cs ss GT keep Γ (.ADT c tps (selsA e fs)) e = true := by
    simp only [adtEtaT, hTt, hTe, Inox.tyBeq_refl, hi, ha, hk', Bool.and_self]
  simp [stepRoot, stepRootV, hTt, hc']

/-- D7: the construction of the fields of a term of its type, of a sort without invariant, whose
first field is a field of no other constructor, is the term, for any type arguments and any term, as
`Joined.StepCtx.stepRoot` takes it. -/
theorem eta_typed (fns : List FunDef) (pos : List Nat) (keep : Bool) (Gs : List Fact) {e : Expr}
    {c c0 s : Id} {fs : List Param} {tps A : List Ty}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hTt : tcE cs ss GT [] Γ (.ADT c tps (selsA e fs)) = some (.ADTType s A))
    (hTe : tcE cs ss GT [] Γ e = some (.ADTType s A)) (hi : Inox.Closures.noInvCtor cs ss c = true)
    (hd : (fs.map fieldName).Nodup) (hf : firstOnly cs c fs = true)
    (hk : keep = true → soleCtor cs s c = true) :
    stepRoot cs ss GT fns ⟨"eta", pos, e⟩ keep Γ Gs (.ADT c tps (selsA e fs)) = some e :=
  eta_typed_some fns pos keep Gs hc hTt hTe hi hd (firstOnly_someOnly hf) hk

end

end Inox.Steps.AcceptsTyped
