/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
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
# Printed expressions read back

`sourceCheck` (`Inox/Source.lean`) reads the terms that Inox prints back as expressions (`back`)
and checks that their translations (`tr`) are the terms. This file proves the converse at the
level of expressions. The term that Inox prints of an expression `e` is its translation with its
assumptions marked (`trM`, as `markAssumes` of `Inox/Terms.lean` marks them). If `e` is of the
fragment (`infer` gives it a kind), that term reads back as an expression of the fragment, of the
kind of `e` with the signedness of its bit-vectors forgotten (`K.unsign`), which translates to the
translation of `e`:

    infer (back (trM e)) = (infer e).map K.unsign ∧ tr (back (trM e)) = tr e

(`readBack`). The signedness is forgotten because the sorts of SMT-LIB don't have it: the reader
types the variables, the functions and the fields at unsigned bit-vectors (`tyOf`), and reads the
signed operations as the unsigned ones between `BVUnsignedToSigned` and `BVSignedToUnsigned`.

What Inox must print for this is stated as premises:

- `ReadsBack`: the names, the hints and the sorts that the reader is given agree with the program:
  its variables, functions and fields are of unsigned types, the variables are not read as calls,
  the functions of no parameters are, the dispatchers of applications are the functions that the
  hints name as such, the predicates of the hints are predicates, the function values of the hints
  are variables of their types, the tuples are the datatypes that the hints name as such, and the
  constructors and the fields of the datatypes other than tuples have the names that the reader
  gives them;
- `Printable`: the expression has no `let`, which the lowering inlines, nor assumption of a
  proposition, calls no dispatcher directly, names no constructor, test or field of a datatype of
  tuples, and its sets of no or one element are of a type that
  reads back (`setTyOf`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

/-- The sizes of the expressions that an expression is made of. -/
macro "size_tac" : tactic => `(tactic| first | (simp; done) | (simp; omega))

set_option hygiene false in
/-- The sorts of a term that Inox prints and of the translation: those of the terms it is made of. -/
macro "ty_tac" : tactic => `(tactic| first
  | (simp only [tr, trM]; (try split_ifs) <;> simp only [substSmt, __smtx_typeof, *])
  | simp only [tr, trM, substSmt, __smtx_typeof, *]
  | rfl)

set_option hygiene false in
/-- The parts of `ReadsAs` about the head of a translation: every branch of its `if`s. -/
macro "top_tac" : tactic => `(tactic| first
  | (simp only [trM]; split_ifs <;> (try simp only [substSmt]) <;> rfl)
  | ((try simp only [trM, substSmt]) <;> rfl))

variable [FunTyping] [FunCodes]

/-! ## Names -/

theorem idOf_nm (x : Id) : idOf (nm x) = x := by
  simp only [idOf, nm, List.map_map]
  have : (Char.ofNat ∘ Char.toNat) = id := by
    funext c; simp [Char.ofNat_toNat]
  rw [this, List.map_id, String.ofList_toList]

/-! ## Signedness -/

/-- The kind `k` with unsigned bit-vectors in place of the signed ones. -/
def K.unsign : K → K
  | .bv _ w => .bv false w
  | .set k => .set k.unsign
  | .map a b => .map a.unsign b.unsign
  | .cons k ks => .cons k.unsign ks.unsign
  | .tuple ks => .tuple ks.unsign
  | .fn as b => .fn as.unsign b.unsign
  | k => k

mutual
/-- The type `T` has no signed bit-vectors. -/
def tyUnsigned : Ty → Bool
  | .BVType s _ => !s
  | .SetType A => tyUnsigned A
  | .BagType A => tyUnsigned A
  | .MapType A B => tyUnsigned A && tyUnsigned B
  | .FunctionType As B => tysUnsigned As && tyUnsigned B
  | .TupleType Ts => tysUnsigned Ts
  | .ADTType _ Ts => tysUnsigned Ts
  | _ => true

/-- The types `Ts` have no signed bit-vectors. -/
def tysUnsigned : List Ty → Bool
  | [] => true
  | T :: Ts => tyUnsigned T && tysUnsigned Ts
end

mutual
/-- Forgetting the signedness of a kind changes nothing in its type where it has none. -/
theorem K.unsign_ty : ∀ k : K, tyUnsigned k.ty = true → k.unsign.ty = k.ty
  | .int, _ | .bool, _ | .real, _ | .str, _ | .data _, _ | .nil, _ => rfl
  | .cons _ _, _ => rfl
  | .bv s w, h => by
    cases s
    · rfl
    · simp [K.ty, tyUnsigned] at h
  | .set k, h => by
    simp only [K.ty, tyUnsigned] at h
    simp only [K.unsign, K.ty, K.unsign_ty k h]
  | .map a b, h => by
    simp only [K.ty, tyUnsigned, Bool.and_eq_true] at h
    simp only [K.unsign, K.ty, K.unsign_ty a h.1, K.unsign_ty b h.2]
  | .tuple ks, h => by
    simp only [K.ty, tyUnsigned] at h
    simp only [K.unsign, K.ty, K.unsign_tys ks h]
  | .fn as b, h => by
    simp only [K.ty, tyUnsigned, Bool.and_eq_true] at h
    simp only [K.unsign, K.ty, K.unsign_tys as h.1, K.unsign_ty b h.2]

/-- `K.unsign_ty`, of the kinds of components. -/
theorem K.unsign_tys : ∀ ks : K, tysUnsigned (K.tys ks) = true → K.tys ks.unsign = K.tys ks
  | .cons k ks, h => by
    simp only [K.tys, tysUnsigned, Bool.and_eq_true] at h
    simp only [K.unsign, K.tys, K.unsign_ty k h.1, K.unsign_tys ks h.2]
  | .int, _ | .bool, _ | .real, _ | .str, _ | .data _, _ | .nil, _ | .bv _ _, _ | .set _, _
  | .map _ _, _ | .tuple _, _ | .fn _ _, _ => by simp [K.unsign, K.tys]
end

mutual
/-- The kind of an unsigned type is unsigned. -/
theorem kind_unsign {D : List Data} : ∀ (T : Ty) (k : K), kind D T = some k → tyUnsigned T = true →
    k.unsign = k
  | .IntegerType, k, h, _ | .BooleanType, k, h, _ | .RealType, k, h, _ | .StringType, k, h, _ => by
    simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .BVType s w, k, h, hu => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      cases s
      · rfl
      · simp [tyUnsigned] at hu
    · cases h
  | .ADTType s [], k, h, _ => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .SetType A, k, h, hu => by
    simp only [kind] at h
    split at h
    · rename_i k' hk
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [tyUnsigned] at hu
        simp only [K.unsign, kind_unsign A k' hk hu]
      · cases h
    · cases h
  | .FunctionType As B, k, h, hu => by
    simp only [kind] at h
    split at h
    · rename_i ks b hks hb
      simp only [Option.some.injEq] at h; subst h
      simp only [tyUnsigned, Bool.and_eq_true] at hu
      simp only [K.unsign, kinds_unsign As ks hks hu.1, kind_unsign B b hb hu.2]
    · cases h
  | .MapType A B, k, h, hu => by
    simp only [kind] at h
    split at h
    · rename_i a b ha hb
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [tyUnsigned, Bool.and_eq_true] at hu
        simp only [K.unsign, kind_unsign A a ha hu.1, kind_unsign B b hb hu.2]
      · cases h
    · cases h
  | .TupleType Ts, k, h, hu => by
    simp only [kind] at h
    split at h
    · rename_i ks hks
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [tyUnsigned] at hu
        simp only [K.unsign, kinds_unsign Ts ks hks hu]
      · cases h
    · cases h
  | .ADTType _ (_ :: _), _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _ | .TypeParameter _, _, h, _
  | .BagType _, _, h, _
  | .RefinementType _ _ _, _, h, _ | .PropType, _, h, _ | .PiType _ _, _, h, _
  | .SigmaType _ _, _, h, _ => by simp [kind] at h

/-- `kind_unsign`, of the kinds of components. -/
theorem kinds_unsign {D : List Data} : ∀ (Ts : List Ty) (ks : K), kinds D Ts = some ks →
    tysUnsigned Ts = true → ks.unsign = ks
  | [], ks, h, _ => by simp only [kinds, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, h, hu => by
    simp only [kinds] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [tysUnsigned, Bool.and_eq_true] at hu
      simp only [K.unsign, kind_unsign T k hk hu.1, kinds_unsign Ts ks' hks hu.2]
    · cases h
end

theorem K.unsign_unsign : ∀ k : K, k.unsign.unsign = k.unsign
  | .bv _ _ => rfl
  | .set k => by simp only [K.unsign, K.unsign_unsign k]
  | .map a b => by simp only [K.unsign, K.unsign_unsign a, K.unsign_unsign b]
  | .cons k ks => by simp only [K.unsign, K.unsign_unsign k, K.unsign_unsign ks]
  | .tuple ks => by simp only [K.unsign, K.unsign_unsign ks]
  | .fn as b => by simp only [K.unsign, K.unsign_unsign as, K.unsign_unsign b]
  | .int | .bool | .real | .str | .data _ | .nil => rfl

theorem K.isFoD_unsign (fo : List Id) : ∀ k : K, k.unsign.isFoD fo = k.isFoD fo
  | .bv _ _ => rfl
  | .set k => by simp only [K.unsign, K.isFoD, K.isFoD_unsign fo k]
  | .map a b => by simp only [K.unsign, K.isFoD, K.isFoD_unsign fo a, K.isFoD_unsign fo b]
  | .cons k ks => by simp only [K.unsign, K.isFoD, K.isFoD_unsign fo k, K.isFoD_unsign fo ks]
  | .tuple ks => by simp only [K.unsign, K.isFoD, K.isFoD_unsign fo ks]
  | .fn as b => rfl
  | .int | .bool | .real | .str | .data _ | .nil => rfl

theorem K.isElD_unsign (fo : List Id) : ∀ k : K, k.unsign.isElD fo = k.isElD fo
  | .fn _ _ => rfl
  | .bv s w => K.isFoD_unsign fo (.bv s w)
  | .set a => K.isFoD_unsign fo (.set a)
  | .map a b => K.isFoD_unsign fo (.map a b)
  | .cons a b => K.isFoD_unsign fo (.cons a b)
  | .tuple a => K.isFoD_unsign fo (.tuple a)
  | .int | .bool | .real | .str | .data _ | .nil => rfl

theorem K.unsign_eq_bool {k : K} : k.unsign = .bool ↔ k = .bool := by
  cases k <;> simp [K.unsign]

mutual
theorem trT_unsign (D : List Data) : ∀ k : K, trT D k.unsign.ty = trT D k.ty
  | .bv _ _ => rfl
  | .set k => by simp only [K.unsign, K.ty, trT, trT_unsign D k]
  | .map a b => by simp only [K.unsign, K.ty, trT, trT_unsign D a, trT_unsign D b]
  | .tuple ks => by simp only [K.unsign, K.ty, trT, trTs_unsign D ks]
  | .fn _ _ => rfl
  | .cons _ _ => rfl
  | .int | .bool | .real | .str | .data _ | .nil => rfl

theorem trTs_unsign (D : List Data) : ∀ ks : K, trTs D (K.tys ks.unsign) = trTs D (K.tys ks)
  | .cons k ks => by simp only [K.unsign, K.tys, trTs, trT_unsign D k, trTs_unsign D ks]
  | .bv _ _ | .set _ | .map _ _ | .tuple _ | .fn _ _ | .int | .bool | .real | .str | .data _
  | .nil => rfl
end

mutual
/-- The type `T` with unsigned bit-vectors in place of the signed ones, as the sorts of SMT-LIB
read it. -/
def tyU : Ty → Ty
  | .BVType _ w => .BVType false w
  | .SetType A => .SetType (tyU A)
  | .BagType A => .BagType (tyU A)
  | .MapType A B => .MapType (tyU A) (tyU B)
  | .FunctionType As B => .FunctionType (tysU As) (tyU B)
  | .TupleType Ts => .TupleType (tysU Ts)
  | .ADTType s Ts => .ADTType s (tysU Ts)
  | T => T

/-- `tyU` of each type. -/
def tysU : List Ty → List Ty
  | [] => []
  | T :: Ts => tyU T :: tysU Ts
end

mutual
theorem K.unsign_ty' : ∀ k : K, k.unsign.ty = tyU k.ty
  | .int | .bool | .real | .str | .nil => rfl
  | .data _ => rfl
  | .cons _ _ => rfl
  | .bv _ _ => rfl
  | .set k => by simp only [K.unsign, K.ty, tyU, K.unsign_ty' k]
  | .map a b => by simp only [K.unsign, K.ty, tyU, K.unsign_ty' a, K.unsign_ty' b]
  | .tuple ks => by simp only [K.unsign, K.ty, tyU, K.unsign_tys' ks]
  | .fn as b => by simp only [K.unsign, K.ty, tyU, K.unsign_tys' as, K.unsign_ty' b]

theorem K.unsign_tys' : ∀ ks : K, K.tys ks.unsign = tysU (K.tys ks)
  | .cons k ks => by simp only [K.unsign, K.tys, tysU, K.unsign_ty' k, K.unsign_tys' ks]
  | .int | .bool | .real | .str | .nil | .data _ | .bv _ _ | .set _ | .map _ _ | .tuple _
  | .fn _ _ => by simp [K.unsign, K.tys, tysU]
end

theorem tyU_tuple (Ts : List Ty) : tyU (.TupleType Ts) = .TupleType (tysU Ts) := rfl

theorem finTag_tyU : ∀ T : Ty, finTag (tyU T) = finTag T := by
  intro T; cases T <;> rfl

mutual
theorem finFree_tyU (dt : Bool) : ∀ T : Ty, finFree dt (tyU T) = finFree dt T
  | .SetType A => by simp only [tyU, finFree, finFree_tyU dt A]
  | .MapType A B => by simp only [tyU, finFree, finTag_tyU, finFree_tyU dt A, finFree_tyU dt B]
  | .TupleType Ts => by simp only [tyU, finFree, finFrees_tyU dt Ts]
  | .ADTType _ _ => by simp only [tyU, finFree]
  | .BagType _ | .FunctionType _ _ | .BVType _ _ | .IntegerType | .BooleanType | .UnitType
  | .CharType | .RealType | .StringType | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp [tyU, finFree]

theorem finFrees_tyU (dt : Bool) : ∀ Ts : List Ty, finFrees dt (tysU Ts) = finFrees dt Ts
  | [] => rfl
  | T :: Ts => by simp only [tysU, finFrees, finFree_tyU dt T, finFrees_tyU dt Ts]
end

mutual
theorem trT_tyU (D : List Data) : ∀ T : Ty, trT D (tyU T) = trT D T
  | .SetType A => by simp only [tyU, trT, trT_tyU D A]
  | .MapType A B => by simp only [tyU, trT, trT_tyU D A, trT_tyU D B]
  | .TupleType Ts => by simp only [tyU, trT, trTs_tyU D Ts]
  | .ADTType _ [] => by simp only [tyU, tysU]
  | .ADTType _ (_ :: _) => by simp [tyU, tysU, trT]
  | .BagType _ | .FunctionType _ _ | .BVType _ _ | .IntegerType | .BooleanType | .UnitType
  | .CharType | .RealType | .StringType | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp [tyU, trT]

theorem trTs_tyU (D : List Data) : ∀ Ts : List Ty, trTs D (tysU Ts) = trTs D Ts
  | [] => rfl
  | T :: Ts => by simp only [tysU, trTs, trT_tyU D T, trTs_tyU D Ts]
end

mutual
/-- The kind of a type read back without signedness is its kind without signedness. -/
theorem kind_tyU {D : List Data} : ∀ T : Ty, kind D (tyU T) = (kind D T).map K.unsign
  | .IntegerType | .BooleanType | .RealType | .StringType => rfl
  | .BVType s w => by
    simp only [tyU, kind]; split <;> rfl
  | .ADTType s [] => by
    simp only [tyU, tysU, kind]; split <;> rfl
  | .ADTType s (_ :: _) => by simp [tyU, tysU, kind]
  | .SetType A => by
    simp only [tyU, kind, kind_tyU A]
    cases kind D A with
    | none => rfl
    | some k => simp only [Option.map_some, K.isElD_unsign]; split <;> rfl
  | .FunctionType As B => by
    simp only [tyU, kind, kinds_tysU As, kind_tyU B]
    cases kinds D As <;> cases kind D B <;> rfl
  | .MapType A B => by
    simp only [tyU, kind, kind_tyU A, kind_tyU B, trT_tyU, finFreeD, finFree_tyU]
    rcases kind D A with _ | a <;> rcases kind D B with _ | b
    all_goals try rfl
    simp only [Option.map_some, K.isFoD_unsign]
    by_cases hc : (infSort (trT D A) = true ∨ (finKey (trT D A) = true ∧ simpleSort (trT D B) = true)) ∧
        a.isFoD (foNames D) = true ∧ b.isFoD (foNames D) = true ∧ finFree (dataFinFree D) A = true
    · simp [hc, K.unsign]
    · simp [hc]
  | .TupleType Ts => by
    simp only [tyU, kind, kinds_tysU Ts, trTs_tyU]
    cases kinds D Ts with
    | none => rfl
    | some ks => simp only [Option.map_some]; split <;> rfl
  | .UnitType | .CharType | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp [tyU, kind]

theorem kinds_tysU {D : List Data} : ∀ Ts : List Ty, kinds D (tysU Ts) = (kinds D Ts).map K.unsign
  | [] => rfl
  | T :: Ts => by
    simp only [tysU, kinds, kind_tyU T, kinds_tysU Ts]
    cases kind D T <;> cases kinds D Ts <;> rfl
end

theorem K.nth_unsign : ∀ (ks : K) (j : Nat), K.nth ks.unsign j = (K.nth ks j).map K.unsign
  | .cons k ks, 0 => rfl
  | .cons _ ks, j + 1 => K.nth_unsign ks j
  | .int, _ | .bool, _ | .real, _ | .str, _ | .nil, _ | .data _, _ | .bv _ _, _ | .set _, _
  | .map _ _, _ | .tuple _, _ | .fn _ _, _ => by cases ‹Nat› <;> rfl

theorem isBv_unsign (k : K) : k.unsign.ty.isBv = k.ty.isBv := by
  cases k <;> rfl

theorem isSigned_unsign (k : K) : k.unsign.ty.isSigned = false := by
  cases k <;> rfl

theorem width_unsign (k : K) : k.unsign.ty.width = k.ty.width := by
  cases k <;> rfl

theorem isReal_unsign (k : K) : k.unsign.ty.isReal = k.ty.isReal := by
  cases k <;> rfl

/-! ## The terms that Inox prints -/

/-- The expression `e` is an assumption under `let`s (`letsAssumption` of `Inox/Terms.lean`). -/
def letsAssumptionE : Expr → Bool
  | .Let _ _ b => letsAssumptionE b
  | .Assume _ _ | .PropAssume _ _ => true
  | _ => false

/-- Inox keeps the `let` of `x` around the body `b` (`markAssumes` of `Inox/Terms.lean`): a `let`
that a source expression introduces for an assumption. -/
def keepLet (x : Id) (b : Expr) : Bool := x.startsWith "src.let" && letsAssumptionE b

/-- The value `t` of the variable `s` of a kept `let`, marked with its name (`markVar`). -/
def markV (s : native_String) (t : SmtTerm) : SmtTerm :=
  .ite (.xor (.eq (.String s) (.String s)) (.Boolean true)) t t

/-- The body `t` of a kept `let` of the variable `s` of the sort `T`, marked with it (`markBody`). -/
def markB (s : native_String) (T : SmtType) (t : SmtTerm) : SmtTerm :=
  .ite (.xor (.eq (.UConst s T) (.UConst s T)) (.Boolean true)) t t

mutual
/-- The term that Inox prints of the expression `e`: its translation (`tr`), with each of its
assumptions marked as `markAssumes` of `Inox/Terms.lean` marks it, as `(ite (xor c false) b b)` of
the term `c` of its condition and `b` of its body, and each `let` that Inox keeps (`keepLet`) with
its value and its body marked (`markV`, `markB`), as Logos has it once it substitutes the value for
the variable. -/
def trM (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → SmtTerm
  | .Variable x =>
    match Γ.lookup x with
    | some T => .UConst (nm x) (trT D T)
    | none => .Boolean false
  | .IntegerLiteral i => .Numeral i
  | .BVToInt a => if isSigned D S Γ a then .sbv_to_int (trM D S Γ a) else .ubv_to_int (trM D S Γ a)
  | .IntToBV w _ a => .int_to_bv (.Numeral w) (trM D S Γ a)
  | .StringLiteral cs => .String (cs.map Int.toNat)
  | .StringConcat a b => .str_concat (trM D S Γ a) (trM D S Γ b)
  | .StringLength a => .str_len (trM D S Γ a)
  | .SubString a b c => .str_substr (trM D S Γ a) (trM D S Γ b) (.neg (trM D S Γ c) (trM D S Γ b))
  | .BooleanLiteral b => .Boolean b
  | .IfExpr c a b => .ite (trM D S Γ c) (trM D S Γ a) (trM D S Γ b)
  | .And es => andT (trsM D S Γ es)
  | .Or es => orT (trsM D S Γ es)
  | .Not a => .not (trM D S Γ a)
  | .Implies a b => .imp (trM D S Γ a) (trM D S Γ b)
  | .Equals a b => .eq (trM D S Γ a) (trM D S Γ b)
  | .BVLiteral _ w x => .Binary w x
  -- a fraction of a negative denominator, which Inox doesn't write, is a rational literal of
  -- Logos, which ends its sums and products of reals (`back`)
  | .FractionLiteral n d => if d < 0 then .Rational (native_mk_rational (-n) (-d))
    else .qdiv (lit n) (lit d)
  | .Plus a b =>
    if isBv D S Γ a then .bvadd (trM D S Γ a) (trM D S Γ b) else .plus (trM D S Γ a) (trM D S Γ b)
  | .Minus a b =>
    if isBv D S Γ a then .bvsub (trM D S Γ a) (trM D S Γ b) else .neg (trM D S Γ a) (trM D S Γ b)
  | .Times a b =>
    if isBv D S Γ a then .bvmul (trM D S Γ a) (trM D S Γ b) else .mult (trM D S Γ a) (trM D S Γ b)
  | .Division a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsdiv (trM D S Γ a) (trM D S Γ b)
      else .bvudiv (trM D S Γ a) (trM D S Γ b)
    else if isReal D S Γ a then .qdiv (trM D S Γ a) (trM D S Γ b)
    else .div (trM D S Γ a) (trM D S Γ b)
  | .Remainder a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsrem (trM D S Γ a) (trM D S Γ b)
      else .bvurem (trM D S Γ a) (trM D S Γ b)
    else .mod (trM D S Γ a) (trM D S Γ b)
  | .Modulo a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsmod (trM D S Γ a) (trM D S Γ b)
      else .bvurem (trM D S Γ a) (trM D S Γ b)
    else .mod (trM D S Γ a) (trM D S Γ b)
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a => trM D S Γ a
  | .UMinus a => if isBv D S Γ a then .bvneg (trM D S Γ a) else .uneg (trM D S Γ a)
  | .BVNot a => .bvnot (trM D S Γ a)
  | .BVAnd a b => .bvand (trM D S Γ a) (trM D S Γ b)
  | .BVOr a b => .bvor (trM D S Γ a) (trM D S Γ b)
  | .BVXor a b => .bvxor (trM D S Γ a) (trM D S Γ b)
  | .BVShiftLeft a b => .bvshl (trM D S Γ a) (trM D S Γ b)
  | .BVAShiftRight a b => .bvashr (trM D S Γ a) (trM D S Γ b)
  | .BVLShiftRight a b => .bvlshr (trM D S Γ a) (trM D S Γ b)
  | .BVNarrowingCast a v => .extract (.Numeral (v - 1)) (.Numeral 0) (trM D S Γ a)
  | .BVWideningCast a v =>
    if isSigned D S Γ a then .sign_extend (.Numeral (v - width D S Γ a)) (trM D S Γ a)
    else .zero_extend (.Numeral (v - width D S Γ a)) (trM D S Γ a)
  | .LessThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvslt (trM D S Γ a) (trM D S Γ b)
      else .bvult (trM D S Γ a) (trM D S Γ b)
    else .lt (trM D S Γ a) (trM D S Γ b)
  | .GreaterThan a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsgt (trM D S Γ a) (trM D S Γ b)
      else .bvugt (trM D S Γ a) (trM D S Γ b)
    else .gt (trM D S Γ a) (trM D S Γ b)
  | .LessEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsle (trM D S Γ a) (trM D S Γ b)
      else .bvule (trM D S Γ a) (trM D S Γ b)
    else .leq (trM D S Γ a) (trM D S Γ b)
  | .GreaterEquals a b =>
    if isBv D S Γ a then
      if isSigned D S Γ a then .bvsge (trM D S Γ a) (trM D S Γ b)
      else .bvuge (trM D S Γ a) (trM D S Γ b)
    else .geq (trM D S Γ a) (trM D S Γ b)
  | .FunctionInvocation f _ args =>
    match findSig S f with
    | some s => spine (.UConst (nm f) (s.toDef D).ty) (trsM D S Γ args)
    | none => .Boolean false
  | .Application f args =>
    match tyE D S Γ f with
    | .FunctionType As B =>
      match findApp S As B with
      | some s => spine (.UConst (nm s.name) (s.toDef D).ty) (trM D S Γ f :: trsM D S Γ args)
      | none => .Boolean false
    | _ => .Boolean false
  | .Assume p b | .PropAssume p b =>
    .ite (.xor (trM D S Γ p) (.Boolean false)) (trM D S Γ b) (trM D S Γ b)
  | .Let x v b =>
    if keepLet x b then
      substSmt [(nm x, trT D (tyE D S Γ v), markV (nm x) (trM D S Γ v))]
        (markB (nm x) (trT D (tyE D S Γ v)) (trM D S ((x, tyE D S Γ v) :: Γ) b))
    else
      substSmt [(nm x, trT D (tyE D S Γ v), trM D S Γ v)] (trM D S ((x, tyE D S Γ v) :: Γ) b)
  | .ADT c _ args =>
    match findCtor D c with
    | some (d, i, _) => spine (.DtCons (nm d.name) d.decl i) (trsM D S Γ args)
    | none => .Boolean false
  | .IsConstructor a c =>
    match findCtor D c with
    | some (d, i, _) => .Apply (.DtTester (nm d.name) d.decl i) (trM D S Γ a)
    | none => .Boolean false
  | .ADTSelector a x =>
    match findSel D x with
    | some (d, i, j, _) => .Apply (.DtSel (nm d.name) d.decl i j) (trM D S Γ a)
    | none => .Boolean false
  | .Tuple es =>
    match trT D (.TupleType (tyEs D S Γ es)) with
    | .Datatype s dd => spine (.DtCons s dd 0) (trsM D S Γ es)
    | _ => .Boolean false
  | .TupleSelect e i =>
    match trT D (tyE D S Γ e) with
    | .Datatype s dd => .Apply (.DtSel s dd 0 (i - 1).toNat) (trM D S Γ e)
    | _ => .Boolean false
  | .FiniteSet es A =>
    match trsM D S Γ es with
    | [] => .set_empty (trT D A)
    | [t] => .set_singleton t
    | _ => .Boolean false
  | .SetAdd s a => .set_union (.set_singleton (trM D S Γ a)) (trM D S Γ s)
  | .ElementOfSet a s => .set_member (trM D S Γ a) (trM D S Γ s)
  | .SubsetOf s u => .set_subset (trM D S Γ s) (trM D S Γ u)
  | .SetUnion s u => .set_union (trM D S Γ s) (trM D S Γ u)
  | .SetIntersection s u => .set_inter (trM D S Γ s) (trM D S Γ u)
  | .SetDifference s u => .set_minus (trM D S Γ s) (trM D S Γ u)
  | .MapApply m k => .select (trM D S Γ m) (trM D S Γ k)
  | .MapUpdated m k w => .store (trM D S Γ m) (trM D S Γ k) (trM D S Γ w)
  | .Forall ps b =>
    .not (exs (ptys D (paramPairs ps)) (.not (substSmt (boundSubst (ptys D (paramPairs ps)))
      (trM D S (paramPairs ps ++ Γ) b))))
  | .PropAnd es => andT (trsM D S Γ es)
  | .PropOr es => orT (trsM D S Γ es)
  | .PropNot a => .not (trM D S Γ a)
  | .PropImplies a b => .imp (trM D S Γ a) (trM D S Γ b)
  | .PropEquals a b => .eq (trM D S Γ a) (trM D S Γ b)
  | .PropIf c a b => .ite (trM D S Γ c) (trM D S Γ a) (trM D S Γ b)
  | _ => .Boolean false

def trsM (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List SmtTerm
  | [] => []
  | e :: es => trM D S Γ e :: trsM D S Γ es
end

theorem trsM_eq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, trsM D S Γ es = es.map (trM D S Γ)
  | [] => by simp [trsM]
  | e :: es => by simp [trsM, trsM_eq D S Γ es]

/-! ## Bound variables

In the body of a quantifier, the constants of its parameters are bound variables
(`boundSubst`), which read back as the variables that the constants do. -/

theorem substConst_bound (ks : List (native_String × SmtType)) (s : native_String) (T : SmtType) :
    substConst (boundSubst ks) s T = .UConst s T ∨ substConst (boundSubst ks) s T = .Var s T := by
  unfold substConst
  split
  · rename_i e he
    have hm := List.find?_some he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    right
    simp only [hm.1, hm.2]
  · exact .inl rfl

theorem substConst_free {ks : List (native_String × SmtType)} {s : native_String} {T : SmtType}
    (h : ∀ k ∈ ks, k.1 ≠ s) : substConst (boundSubst ks) s T = .UConst s T := by
  unfold substConst
  split
  · rename_i e he
    have hm := List.find?_some he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact absurd hm.1 (h k hk)
  · rfl

theorem substSmt_nil (t : SmtTerm) : substSmt [] t = t := by
  fun_induction substSmt [] t <;> simp_all [substConst]


theorem substSmt_spine_map (σ : List (native_String × SmtType × SmtTerm)) (h : SmtTerm) :
    ∀ ts : List SmtTerm, substSmt σ (spine h ts) = spine (substSmt σ h) (ts.map (substSmt σ))
  | [] => rfl
  | t :: ts => by
    simp only [spine, List.map_cons]
    rw [substSmt_spine_map σ (.Apply h t) ts]
    rfl

theorem substSmt_andT (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ ts : List SmtTerm, substSmt σ (andT ts) = andT (ts.map (substSmt σ))
  | [] => rfl
  | t :: ts => by simp only [andT, substSmt, List.map_cons, substSmt_andT σ ts]

theorem substSmt_orT (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ ts : List SmtTerm, substSmt σ (orT ts) = orT (ts.map (substSmt σ))
  | [] => rfl
  | t :: ts => by simp only [orT, substSmt, List.map_cons, substSmt_orT σ ts]

/-- The terms whose readings `backG` doesn't read as their own constructors: the marks of
assumptions and of `let`s, and the existential quantifiers. -/
def plainTop : SmtTerm → Bool
  | .xor _ _ | .exists _ _ _ => false
  | _ => true

/-- A numeral, or the opposite of one. -/
def isNumT : SmtTerm → Bool
  | .Numeral _ | .uneg (.Numeral _) => true
  | _ => false

/-- The bound variables `ks` are named after no function of `S`, nor after a function value that
the hints name. -/
structure BoundOk (al : BackHints) (S : List Sig) (ks : List (native_String × SmtType)) : Prop where
  notFun : ∀ k ∈ ks, ∀ s ∈ S, k.1 ≠ nm s.name
  notHinted : ∀ k ∈ ks, al.vars.lookup (idOf k.1) = none

/-- The term that `σ` substitutes for a constant is the constant itself, or the term of a binding
of its name and sort. -/
theorem substConst_cases (σ : List (native_String × SmtType × SmtTerm)) (s : native_String)
    (T : SmtType) : substConst σ s T = .UConst s T ∨
      ∃ p ∈ σ, p.1 = s ∧ p.2.1 = T ∧ substConst σ s T = p.2.2 := by
  unfold substConst
  split
  · rename_i e he
    have hm := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact .inr ⟨e, List.mem_of_find?_eq_some he, hm.1, hm.2, rfl⟩
  · exact .inl rfl

theorem substConst_notin {σ : List (native_String × SmtType × SmtTerm)} {s : native_String}
    {T : SmtType} (h : ∀ p ∈ σ, p.1 ≠ s) : substConst σ s T = .UConst s T := by
  rcases substConst_cases σ s T with he | ⟨p, hp, h1, -, -⟩
  · exact he
  · exact absurd h1 (h p hp)

/-- The substitution `σ` of the printed terms, of the bound variables of quantifiers and of the
variables of the kept `let`s by their marked values: its terms read back as the variables that they
stand for, as their own constructors, are no numerals and are of the sorts of the constants that
they replace, whose names are those of no function of `S`. -/
structure ReadSubst (tl : List native_String) (al : BackHints) (S : List Sig)
    (σ : List (native_String × SmtType × SmtTerm)) : Prop where
  reads : ∀ p ∈ σ, backG tl al al.calls p.2.2 = .Variable (idOf p.1) ∧ plainTop p.2.2 = true ∧
    isNumT p.2.2 = false ∧ __smtx_typeof p.2.2 = __smtx_typeof (.UConst p.1 p.2.1)
  notFun : ∀ p ∈ σ, ∀ s ∈ S, p.1 ≠ nm s.name

theorem ReadSubst.nil (tl : List native_String) (al : BackHints) (S : List Sig) :
    ReadSubst tl al S [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem BoundOk.readSubst {tl : List native_String} {al : BackHints} {S : List Sig}
    {ks : List (native_String × SmtType)} (h : BoundOk al S ks) : ReadSubst tl al S (boundSubst ks) where
  reads p hp := by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp only [backG], rfl, rfl, by simp only [__smtx_typeof]⟩
  notFun p hp := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact h.notFun k hk

/-- Substituting in a term with one constant substituted is substituting for both at once. -/
theorem substSmt_substConst1 (σ : List (native_String × SmtType × SmtTerm)) (s : native_String)
    (T : SmtType) (M : SmtTerm) (s' : native_String) (T' : SmtType) :
    substSmt σ (substConst [(s, T, M)] s' T') = substConst ((s, T, substSmt σ M) :: σ) s' T' := by
  simp only [substConst, List.find?]
  cases hb : (s == s' && T == T') <;> simp only [hb, substSmt, substConst]

theorem substSmt_cons (σ : List (native_String × SmtType × SmtTerm)) (s : native_String)
    (T : SmtType) (M : SmtTerm) (t : SmtTerm) :
    substSmt σ (substSmt [(s, T, M)] t) = substSmt ((s, T, substSmt σ M) :: σ) t := by
  fun_induction substSmt [(s, T, M)] t <;> simp_all [substSmt, substSmt_substConst1]

/-! ## Reading back applications -/

theorem spine_append (h : SmtTerm) (ts : List SmtTerm) (a : SmtTerm) :
    spine h (ts ++ [a]) = .Apply (spine h ts) a := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih => exact ih (.Apply h t)

/-- A spine is its head or an application. -/
theorem spine_cases (h : SmtTerm) : ∀ ts : List SmtTerm, spine h ts = h ∨ ∃ f a, spine h ts = .Apply f a
  | [] => .inl rfl
  | t :: ts => by
    rcases List.eq_nil_or_concat (t :: ts) with hn | ⟨ts', a, he⟩
    · cases hn
    · exact .inr ⟨_, _, by rw [he, List.concat_eq_append, spine_append]⟩

section
variable (tl : List native_String) (al : BackHints) (gl : List native_String)

/-- The arguments that a spine over a head that is no application already has. -/
theorem backArgsG_spine {h : SmtTerm} (hh : ∀ f a, h ≠ .Apply f a) :
    ∀ ts : List SmtTerm, backArgsG tl al gl (spine h ts) = ts.map (backG tl al gl) := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil =>
    simp only [spine, List.map_nil]
    cases h <;> first | rfl | exact absurd rfl (hh _ _)
  | append_singleton ts a ih =>
    rw [spine_append, backArgsG, ih, List.map_append, List.map_singleton]

theorem backHead_spine_uconst (s : native_String) (T : SmtType) :
    ∀ ts : List SmtTerm, backHead (spine (.UConst s T) ts) = idOf s := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts a ih => rw [spine_append, backHead, ih]

theorem backCtor_spine_uconst (s : native_String) (T : SmtType) :
    ∀ ts : List SmtTerm, backCtor (spine (.UConst s T) ts) = none := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts a ih => rw [spine_append, backCtor, ih]

theorem backCtor_spine_dtCons (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) :
    ∀ ts : List SmtTerm, backCtor (spine (.DtCons s dd i) ts) = some (s, i) := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => rfl
  | append_singleton ts a ih => rw [spine_append, backCtor, ih]

/-- The reading of an application whose function is an application or a constant. -/
theorem backG_apply_of {f : SmtTerm} (hf : (∃ s T, f = .UConst s T) ∨ (∃ g b, f = .Apply g b) ∨
      (∃ s dd i, f = .DtCons s dd i)) (a : SmtTerm) :
    backG tl al gl (.Apply f a) =
      match backCtor f with
      | some (s, i) =>
        if tl.contains s then .Tuple (backArgsG tl al gl f ++ [backG tl al gl a])
        else .ADT (ctorName s i) [] (backArgsG tl al gl f ++ [backG tl al gl a])
      | none =>
        if al.apps.contains (backHead f) then
          match backArgsG tl al gl f ++ [backG tl al gl a] with
          | g :: xs => .Application g xs
          | [] => .Error
        else .FunctionInvocation (backHead f) [] (backArgsG tl al gl f ++ [backG tl al gl a]) := by
  rcases hf with ⟨s, T, rfl⟩ | ⟨g, b, rfl⟩ | ⟨s, dd, i, rfl⟩ <;> (simp only [backG]; try rfl)

/-- The reading of a call: of the function of the head where it is no dispatcher. -/
theorem backG_spine_call (s : native_String) (T : SmtType) {ts : List SmtTerm} (hts : ts ≠ [])
    (ha : al.apps.contains (idOf s) = false) :
    backG tl al gl (spine (.UConst s T) ts) = .FunctionInvocation (idOf s) [] (ts.map (backG tl al gl)) := by
  obtain ⟨ts', a, rfl⟩ := (List.eq_nil_or_concat ts).resolve_left hts
  rw [List.concat_eq_append, spine_append, backG_apply_of tl al gl (by
    rcases spine_cases (.UConst s T) ts' with h | ⟨g, b, h⟩
    · exact .inl ⟨s, T, h⟩
    · exact .inr (.inl ⟨g, b, h⟩)), backCtor_spine_uconst]
  simp only [backHead_spine_uconst, ha, Bool.false_eq_true, ↓reduceIte, backArgsG_spine tl al gl (h := .UConst s T) (fun _ _ => by simp), List.map_append, List.map_singleton]

/-- The reading of an application of a dispatcher. -/
theorem backG_spine_app (s : native_String) (T : SmtType) (t : SmtTerm) (ts : List SmtTerm)
    (ha : al.apps.contains (idOf s) = true) :
    backG tl al gl (spine (.UConst s T) (t :: ts)) =
      .Application (backG tl al gl t) (ts.map (backG tl al gl)) := by
  obtain ⟨ts', a, he⟩ := (List.eq_nil_or_concat (t :: ts)).resolve_left (List.cons_ne_nil t ts)
  rw [List.concat_eq_append] at he
  rw [he, spine_append, backG_apply_of tl al gl (by
    rcases spine_cases (.UConst s T) ts' with h | ⟨g, b, h⟩
    · exact .inl ⟨s, T, h⟩
    · exact .inr (.inl ⟨g, b, h⟩)), backCtor_spine_uconst]
  have hm : List.map (backG tl al gl) ts' ++ [backG tl al gl a] =
      backG tl al gl t :: ts.map (backG tl al gl) := by
    rw [← List.map_singleton, ← List.map_append, ← he, List.map_cons]
  simp only [backHead_spine_uconst, ha, ↓reduceIte, backArgsG_spine tl al gl (h := .UConst s T) (fun _ _ => by simp), List.map_nil]
  rw [hm]

/-- The reading of a construction. -/
theorem backG_spine_ctor (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) (ts : List SmtTerm) :
    backG tl al gl (spine (.DtCons s dd i) ts) =
      if tl.contains s then .Tuple (ts.map (backG tl al gl))
      else .ADT (ctorName s i) [] (ts.map (backG tl al gl)) := by
  rcases List.eq_nil_or_concat ts with rfl | ⟨ts', a, rfl⟩
  · simp only [spine, backG, List.map_nil]
  · rw [List.concat_eq_append, spine_append, backG_apply_of tl al gl (by
      rcases spine_cases (.DtCons s dd i) ts' with h | ⟨g, b, h⟩
      · exact .inr (.inr ⟨s, dd, i, h⟩)
      · exact .inr (.inl ⟨g, b, h⟩)), backCtor_spine_dtCons]
    simp only [backArgsG_spine tl al gl (h := .DtCons s dd i) (fun _ _ => by simp), List.map_append, List.map_singleton]

theorem backAndG_andT : ∀ ts : List SmtTerm,
    backAndG tl al gl (andT ts) = ts.map (backG tl al gl)
  | [] => by simp only [andT, backAndG, List.map_nil]
  | t :: ts => by simp only [andT, backAndG, backAndG_andT ts, List.map_cons]

theorem backOrG_orT : ∀ ts : List SmtTerm,
    backOrG tl al gl (orT ts) = ts.map (backG tl al gl)
  | [] => by simp only [orT, backOrG, List.map_nil]
  | t :: ts => by simp only [orT, backOrG, backOrG_orT ts, List.map_cons]

end

/-! ## What Inox prints -/

/-- What the reader is given agrees with the program of `D` and `S` and the variables `Γ`: the
sorts, the hints and the names of the certificate are those of the program. -/
structure ReadsBack (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Prop where
  sig : SigOk D S
  fo : FoData D
  /-- The variables, the functions and the fields are of unsigned types, which is all that the
  reader gives them (`tyOf`). -/
  varsUnsigned : ∀ x T, Γ.lookup x = some T → tyUnsigned T = true
  sigsUnsigned : ∀ s ∈ S, tyUnsigned s.ret = true ∧ ∀ p ∈ s.params, tyUnsigned p.2 = true
  ctorsUnsigned : ∀ c d i fs, findCtor D c = some (d, i, fs) → ∀ f ∈ fs, tyUnsigned f.2 = true
  selsUnsigned : ∀ x d i j T, findSel D x = some (d, i, j, T) → tyUnsigned T = true
  /-- A variable is not read as a call. -/
  varNotCall : ∀ x T, Γ.lookup x = some T → al.calls.contains (nm x) = false
  /-- The functions of no parameters are read as calls. -/
  calls : ∀ s ∈ S, s.params = [] → al.calls.contains (nm s.name) = true
  /-- The dispatchers of the applications are read as such. -/
  apps : ∀ As B s, findApp S As B = some s → al.apps.contains s.name = true
  /-- The predicates of the hints are predicates. -/
  props : ∀ f s, findSig S f = some s → s.prop = false → al.props.contains f = false
  /-- The function values of the hints are variables of their types. -/
  vars : ∀ x T, al.vars.lookup x = some T → Γ.lookup x = some T ∧ findSig S x = none
  /-- The datatypes of the tuples are those of the hints. -/
  tuples : ∀ Ts s dd, trT D (.TupleType Ts) = .Datatype s dd → tl.contains s = true
  /-- The constructors and the fields of the datatypes other than tuples have the names that the
  reader gives them, and these datatypes are not those of tuples for the reader either. -/
  ctors : ∀ c d i fs, findCtor D c = some (d, i, fs) → d.tuple = false →
    c = ctorName (nm d.name) i ∧ tl.contains (nm d.name) = false
  sels : ∀ x d i j T, findSel D x = some (d, i, j, T) → d.tuple = false →
    x = fieldName (nm d.name) i j ∧ tl.contains (nm d.name) = false

/-- The type that the reader gives the set `FiniteSet es A`, of no or one element, that Inox prints
as the term of `tr`: that of the sort of the set, or of the function value of its element. -/
def setTyOf (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (σ : List (native_String × SmtType × SmtTerm)) (es : List Expr) (A : Ty) : Ty :=
  match es with
  | [a] => (al.fnOf (substSmt σ (trM D S Γ a))).getD
    (tyOf tl (__smtx_typeof (substSmt σ (trM D S Γ a))))
  | _ => tyOf tl (trT D A)

/-- What the node `e` of a printed expression must be: no `let` but those that Inox keeps
(`keepLet`), of a value of an unsigned type and of a variable that is not read as a call nor named
by the hints, no direct call of a dispatcher, no constructor, test or field of a datatype of tuples, which Inox
prints as tuples, and a set of no or one element of a type that reads back as that
type up to signedness (`setTyOf`). -/
def printableNode (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (σ : List (native_String × SmtType × SmtTerm)) : Expr → Bool
  | .Let x v b => keepLet x b && native_string_valid (nm x) && tyUnsigned (tyE D S Γ v) &&
    !al.calls.contains (nm x) &&
    (al.vars.lookup x).isNone
  | .PropAssume _ _ => false
  | .FunctionInvocation f _ _ => !al.apps.contains f
  | .ADT c _ _ | .IsConstructor _ c => match findCtor D c with
    | some (d, _, _) => !d.tuple
    | none => true
  | .ADTSelector _ x => match findSel D x with
    | some (d, _, _, _) => !d.tuple
    | none => true
  | .FiniteSet es A =>
    decide (kind D (setTyOf tl al D S Γ σ es A) = (kind D A).map K.unsign) &&
      (!es.isEmpty || decide (trT D (setTyOf tl al D S Γ σ es A) = trT D A))
  | _ => true

/-- The expressions of the fragment that `e` is made of and that the term that Inox prints of it
keeps. -/
def readSubs : Expr → List Expr
  | .IfExpr c a b => [c, a, b]
  | .And es | .Or es | .Tuple es | .FunctionInvocation _ _ es | .ADT _ _ es | .FiniteSet es _ => es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .StringLength a | .IntToBV _ _ a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .PropAssume _ a | .Let _ a _ => [a]
  | .Assume a b | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b
  | .Remainder a b | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .StringConcat a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b
  | .SubsetOf a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .MapApply a b =>
    [a, b]
  | .SubString a b c | .MapUpdated a b c => [a, b, c]
  | .Application f args => f :: args
  | _ => []

/-- The bodies of the kept `let`s, with the variables and the substitution that they are under:
the variable of the `let`, and its marked value (`markV`). -/
def bodySubs (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (σ : List (native_String × SmtType × SmtTerm)) :
    Expr → List (List (Id × Ty) × List (native_String × SmtType × SmtTerm) × Expr)
  | .Let x v b => [((x, tyE D S Γ v) :: Γ,
      (nm x, trT D (tyE D S Γ v), substSmt σ (markV (nm x) (trM D S Γ v))) :: σ, b)]
  | _ => []

/-- The expression `e` is one that Inox prints (`printableNode`, at each expression that it is
made of, the bodies of `let`s under their variables). -/
inductive Printable (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) :
    List (Id × Ty) → List (native_String × SmtType × SmtTerm) → Expr → Prop where
  | mk {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)} {e : Expr} :
      printableNode tl al D S Γ σ e = true →
      (∀ e' ∈ readSubs e, Printable tl al D S Γ σ e') →
      (∀ p ∈ bodySubs D S Γ σ e, Printable tl al D S p.1 p.2.1 p.2.2) → Printable tl al D S Γ σ e

theorem Printable.node {tl al D S Γ σ} {e : Expr} (h : Printable tl al D S Γ σ e) :
    printableNode tl al D S Γ σ e = true := by cases h; assumption

theorem Printable.sub {tl al D S Γ σ} {e : Expr} (h : Printable tl al D S Γ σ e) :
    ∀ e' ∈ readSubs e, Printable tl al D S Γ σ e' := by cases h; assumption

theorem Printable.body {tl al D S Γ σ} {e : Expr} (h : Printable tl al D S Γ σ e) :
    ∀ p ∈ bodySubs D S Γ σ e, Printable tl al D S p.1 p.2.1 p.2.2 := by cases h; assumption

/-- The expression `e` says that no quantifier holds (`forallOf`), nor is it a conjunction of which
a conjunct does. -/
def noForallTop : Expr → Bool
  | .And es => !es.any isForall
  | e => !isForall e

theorem forallOf_of_noForallTop {q : Expr} (h : noForallTop q = true) : forallOf q = none := by
  unfold noForallTop at h
  split at h
  · rfl
  · cases hq : forallOf q with
    | none => rfl
    | some _ => simp [isForall, hq] at h

/-- The expression `e'` read back from the translation of `e`, of the kind `k`, is of the
fragment, of the kind `k` with its signedness forgotten, and translates as `e` does; it is no
proposition, and the translation of `e` is read as its own constructor and, where it is a real,
is no numeral. -/
def ReadsAs (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (σ : List (native_String × SmtType × SmtTerm)) (e e' : Expr)
    (k : K) : Prop :=
  infer D S Γ e' = some k.unsign ∧ tr D S Γ e' = tr D S Γ e ∧ al.propE e' = false ∧
    plainTop (substSmt σ (trM D S Γ e)) = true ∧
    (k = .real → isNumT (substSmt σ (trM D S Γ e)) = false) ∧
    __smtx_typeof (substSmt σ (trM D S Γ e)) = __smtx_typeof (tr D S Γ e) ∧
    noForallTop e' = true

/-! ## The round trip, case by case -/

section Cases

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}

theorem lookup_append_of_none {x : Id} :
    ∀ {qs : List (Id × Ty)}, (∀ p ∈ qs, p.1 ≠ x) → (qs ++ Γ).lookup x = Γ.lookup x
  | [], _ => rfl
  | p :: qs, h => by
    have hp : (x == p.1) = false := by
      simpa [beq_iff_eq] using fun e => h p (List.mem_cons_self ..) e.symm
    simp only [List.cons_append, List.lookup, hp]
    exact lookup_append_of_none fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem lookup_append_cases {x : Id} {T : Ty} :
    ∀ {qs : List (Id × Ty)}, (qs ++ Γ).lookup x = some T → (x, T) ∈ qs ∨ Γ.lookup x = some T
  | [], h => Or.inr h
  | p :: qs, h => by
    simp only [List.cons_append, List.lookup] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h
      simp only [beq_iff_eq] at hx
      subst hx h
      exact Or.inl (List.mem_cons_self ..)
    · rcases lookup_append_cases h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'

/-- The hints read the bound variables `qs` of unsigned types as variables too. -/
theorem ReadsBack.bind (hR : ReadsBack tl al D S Γ) {qs : List (Id × Ty)}
    (hu : ∀ p ∈ qs, tyUnsigned p.2 = true) (hc : ∀ p ∈ qs, al.calls.contains (nm p.1) = false)
    (hv : ∀ p ∈ qs, al.vars.lookup p.1 = none) : ReadsBack tl al D S (qs ++ Γ) where
  sig := hR.sig
  fo := hR.fo
  varsUnsigned x T h := by
    rcases lookup_append_cases h with h' | h'
    · exact hu _ h'
    · exact hR.varsUnsigned x T h'
  sigsUnsigned := hR.sigsUnsigned
  ctorsUnsigned := hR.ctorsUnsigned
  selsUnsigned := hR.selsUnsigned
  varNotCall x T h := by
    rcases lookup_append_cases h with h' | h'
    · exact hc _ h'
    · exact hR.varNotCall x T h'
  calls := hR.calls
  apps := hR.apps
  props := hR.props
  vars x T h := by
    have hn : ∀ p ∈ qs, p.1 ≠ x := fun p hp e => by
      have h' := hv p hp
      rw [e, h] at h'
      cases h'
    rw [lookup_append_of_none hn]
    exact hR.vars x T h
  tuples := hR.tuples
  ctors := hR.ctors
  sels := hR.sels

/-- `ReadsAs` of the expressions below the size `n`. -/
def RBBelow (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (σ : List (native_String × SmtType × SmtTerm)) (n : Nat) : Prop :=
  ∀ e, sizeOf e < n → Printable tl al D S Γ σ e → ∀ k, infer D S Γ e = some k →
    ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k

/-- What the types of an expression of the fragment choose of its translation. -/
theorem facts (hR : ReadsBack tl al D S Γ) {e : Expr} {k : K} (h : infer D S Γ e = some k) :
    isBv D S Γ e = k.ty.isBv ∧ isSigned D S Γ e = k.ty.isSigned ∧ width D S Γ e = k.ty.width ∧
      isReal D S Γ e = k.ty.isReal ∧ tyE D S Γ e = k.ty := by
  have ht := infer_sound hR.sig.data hR.fo S Γ e k h
  exact ⟨isBv_eq ht, isSigned_eq ht, width_eq ht, isReal_eq ht, tyE_eq ht⟩

/-- `facts`, of an expression read back, whose kind has no signedness. -/
theorem factsU (hR : ReadsBack tl al D S Γ) {e : Expr} {k : K} (h : infer D S Γ e = some k.unsign) :
    isBv D S Γ e = k.ty.isBv ∧ isSigned D S Γ e = false ∧ width D S Γ e = k.ty.width ∧
      isReal D S Γ e = k.ty.isReal ∧ tyE D S Γ e = k.unsign.ty := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := facts hR h
  exact ⟨h1.trans (isBv_unsign k), h2.trans (isSigned_unsign k), h3.trans (width_unsign k),
    h4.trans (isReal_unsign k), h5⟩

theorem rb_variable (hR : ReadsBack tl al D S Γ) (hσ : ReadSubst tl al S σ) {x : Id} {k : K}
    (h : infer D S Γ (.Variable x) = some k) :
    ReadsAs al D S Γ σ (.Variable x) (back tl al (substSmt σ (trM D S Γ (.Variable x)))) k := by
  simp only [infer] at h
  cases hx : Γ.lookup x with
  | none => simp [hx] at h
  | some T =>
    simp only [hx, Option.bind_some] at h
    have hu := kind_unsign T k h (hR.varsUnsigned x T hx)
    have hc := hR.varNotCall x T hx
    unfold ReadsAs
    simp only [back, trM, tr, hx, substSmt]
    rcases substConst_cases σ (nm x) (trT D T) with he | ⟨p, hp, h1, h2, he⟩ <;> rw [he]
    · simp only [backG, hc, Bool.false_eq_true, ↓reduceIte, idOf_nm]
      exact ⟨by simp only [infer, hx, Option.bind_some, h, hu], by simp only [tr, hx],
        by simp [BackHints.propE], rfl, fun _ => rfl, trivial, rfl⟩
    · obtain ⟨hb, hpl, hn, hty⟩ := hσ.reads p hp
      rw [hb, h1, idOf_nm]
      exact ⟨by simp only [infer, hx, Option.bind_some, h, hu], by simp only [tr, hx],
        by simp [BackHints.propE], hpl, fun _ => hn, by rw [hty, h1, h2], rfl⟩

theorem rb_integerLiteral {i : Int} {k : K} (h : infer D S Γ (.IntegerLiteral i) = some k) :
    ReadsAs al D S Γ σ (.IntegerLiteral i) (back tl al (substSmt σ (trM D S Γ (.IntegerLiteral i)))) k := by
  simp only [infer, Option.some.injEq] at h; subst h
  simp only [back, tr, trM, substSmt, backG]
  exact ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩

theorem rb_booleanLiteral {b : Bool} {k : K} (h : infer D S Γ (.BooleanLiteral b) = some k) :
    ReadsAs al D S Γ σ (.BooleanLiteral b) (back tl al (substSmt σ (trM D S Γ (.BooleanLiteral b)))) k := by
  simp only [infer, Option.some.injEq] at h; subst h
  simp only [back, tr, trM, substSmt, backG]
  exact ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩

theorem backG_ite_plain (gl : List native_String) {c a b : SmtTerm} (hc : plainTop c = true) :
    backG tl al gl (.ite c a b) =
      if al.propE (backG tl al gl c) || al.propE (backG tl al gl a) || al.propE (backG tl al gl b)
      then .PropIf (backG tl al gl c) (backG tl al gl a) (backG tl al gl b)
      else .IfExpr (backG tl al gl c) (backG tl al gl a) (backG tl al gl b) := by
  rw [backG]
  all_goals first | rfl | (intros; subst_vars; simp_all [plainTop, isNumT])

theorem rb_ifExpr (_hR : ReadsBack tl al D S Γ) {c a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.IfExpr c a b)))
    (hp : Printable tl al D S Γ σ (.IfExpr c a b)) (h : infer D S Γ (.IfExpr c a b) = some k) :
    ReadsAs al D S Γ σ (.IfExpr c a b) (back tl al (substSmt σ (trM D S Γ (.IfExpr c a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ka kb hc ha hb
    split at h
    · rename_i hk; subst hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ic, tc, pc, qc, -, sc, -⟩ := ih c (by size_tac) (hp.sub c (by simp [readSubs])) _ hc
      obtain ⟨ia, ta, pa, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, pb, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ic tc pc ia ta pa ib tb pb ⊢
      simp only [tr, trM, substSmt, backG_ite_plain _ qc, pc, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
      · simp only [infer, ic, ia, ib, K.unsign, ↓reduceIte]
      · simp only [tr, trM, substSmt, tc, ta, tb]
    · cases h
  · cases h

theorem backG_not_plain (gl : List native_String) {a : SmtTerm} (ha : plainTop a = true) :
    backG tl al gl (.not a) =
      if al.propE (backG tl al gl a) then .PropNot (backG tl al gl a) else .Not (backG tl al gl a) := by
  rw [backG]
  all_goals first | rfl | (intros; subst_vars; simp_all [plainTop, isNumT])

theorem inferAll_iff : ∀ es : List Expr,
    inferAll D S Γ es = true ↔ ∀ e ∈ es, infer D S Γ e = some .bool
  | [] => by simp [inferAll]
  | e :: es => by simp [inferAll, inferAll_iff es]

theorem typeof_andT_congr : ∀ {ts ts' : List SmtTerm}, ts.map __smtx_typeof = ts'.map __smtx_typeof →
    __smtx_typeof (andT ts) = __smtx_typeof (andT ts')
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | t :: ts, t' :: ts', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [andT, __smtx_typeof, h.1, typeof_andT_congr h.2]

theorem typeof_orT_congr : ∀ {ts ts' : List SmtTerm}, ts.map __smtx_typeof = ts'.map __smtx_typeof →
    __smtx_typeof (orT ts) = __smtx_typeof (orT ts')
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | t :: ts, t' :: ts', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [orT, __smtx_typeof, h.1, typeof_orT_congr h.2]

/-- The Booleans `es` read back as Booleans of the same translations. -/
theorem rb_bools (al : BackHints) {es : List Expr} {f : Expr → Expr}
    (h : ∀ e ∈ es, ReadsAs al D S Γ σ e (f e) .bool) :
    inferAll D S Γ (es.map f) = true ∧ trs D S Γ (es.map f) = trs D S Γ es ∧
      (es.map f).any al.propE = false := by
  refine ⟨(inferAll_iff _).mpr fun e he => ?_, ?_, ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact (h e0 he0).1
  · rw [trs_eq, trs_eq, List.map_map]
    exact List.map_congr_left fun e he => (h e he).2.1
  · simp only [List.any_map, List.any_eq_false, Function.comp, Bool.not_eq_true]
    exact fun e he => (h e he).2.2.1

theorem rb_and (_hR : ReadsBack tl al D S Γ) {es : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.And es)))
    (hp : Printable tl al D S Γ σ (.And es)) (h : infer D S Γ (.And es) = some k) :
    ReadsAs al D S Γ σ (.And es) (back tl al (substSmt σ (trM D S Γ (.And es)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h; subst h
    have hrb : ∀ e ∈ es, ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) .bool := fun e he =>
      ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
        (hp.sub e (by simpa [readSubs] using he)) _ ((inferAll_iff es).mp hall e he)
    obtain ⟨hi, ht, hq⟩ := rb_bools al hrb
    cases es with
    | nil => exact ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩
    | cons e es =>
      have hty : ((trsM D S Γ (e :: es)).map (substSmt σ)).map __smtx_typeof =
          (trs D S Γ (e :: es)).map __smtx_typeof := by
        rw [trsM_eq, trs_eq, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun x hx => (hrb x hx).2.2.2.2.2.1
      have hnf : ∀ x ∈ e :: es, isForall (back tl al (substSmt σ (trM D S Γ x))) = false :=
        fun x hx => by
          have := forallOf_of_noForallTop (hrb x hx).2.2.2.2.2.2
          simp [isForall, this]
      have hback : back tl al (substSmt σ (trM D S Γ (.And (e :: es)))) =
          .And ((e :: es).map fun x => back tl al (substSmt σ (trM D S Γ x))) := by
        have hm : ((trsM D S Γ es).map (substSmt σ)).map (backG tl al al.calls) =
            es.map fun x => back tl al (substSmt σ (trM D S Γ x)) := by
          rw [trsM_eq, List.map_map, List.map_map]; rfl
        have hq2 : (backG tl al al.calls (substSmt σ (trM D S Γ e)) ::
            es.map (fun x => backG tl al al.calls (substSmt σ (trM D S Γ x)))).any
              al.propE = false := by simpa [back] using hq
        simp only [back, trM, trsM, substSmt, substSmt_andT, List.map_cons, andT, backG, backAndG_andT, hm,
          hq2, Bool.false_eq_true, ↓reduceIte]
      rw [hback]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h),
        by simp only [tr, trM, substSmt_andT]; exact typeof_andT_congr hty, ?_⟩
      · simp only [infer]; rw [if_pos hi]; rfl
      · simp only [tr]; rw [ht]
      · simpa [noForallTop, List.any_eq_false] using hnf
  · cases h

theorem rb_or (_hR : ReadsBack tl al D S Γ) {es : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Or es)))
    (hp : Printable tl al D S Γ σ (.Or es)) (h : infer D S Γ (.Or es) = some k) :
    ReadsAs al D S Γ σ (.Or es) (back tl al (substSmt σ (trM D S Γ (.Or es)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h; subst h
    have hrb : ∀ e ∈ es, ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) .bool := fun e he =>
      ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
        (hp.sub e (by simpa [readSubs] using he)) _ ((inferAll_iff es).mp hall e he)
    obtain ⟨hi, ht, hq⟩ := rb_bools al hrb
    cases es with
    | nil => exact ⟨rfl, rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩
    | cons e es =>
      have hty : ((trsM D S Γ (e :: es)).map (substSmt σ)).map __smtx_typeof =
          (trs D S Γ (e :: es)).map __smtx_typeof := by
        rw [trsM_eq, trs_eq, List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun x hx => (hrb x hx).2.2.2.2.2.1
      have hnf : ∀ x ∈ e :: es, isForall (back tl al (substSmt σ (trM D S Γ x))) = false :=
        fun x hx => by
          have := forallOf_of_noForallTop (hrb x hx).2.2.2.2.2.2
          simp [isForall, this]
      have hback : back tl al (substSmt σ (trM D S Γ (.Or (e :: es)))) =
          .Or ((e :: es).map fun x => back tl al (substSmt σ (trM D S Γ x))) := by
        have hm : ((trsM D S Γ es).map (substSmt σ)).map (backG tl al al.calls) =
            es.map fun x => back tl al (substSmt σ (trM D S Γ x)) := by
          rw [trsM_eq, List.map_map, List.map_map]; rfl
        have hq2 : (backG tl al al.calls (substSmt σ (trM D S Γ e)) ::
            es.map (fun x => backG tl al al.calls (substSmt σ (trM D S Γ x)))).any
              al.propE = false := by simpa [back] using hq
        simp only [back, trM, trsM, substSmt, substSmt_orT, List.map_cons, orT, backG, backOrG_orT, hm,
          hq2, Bool.false_eq_true, ↓reduceIte]
      rw [hback]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h),
        by simp only [tr, trM, substSmt_orT]; exact typeof_orT_congr hty, ?_⟩
      · simp only [infer]; rw [if_pos hi]; rfl
      · simp only [tr]; rw [ht]
      · rfl
  · cases h

theorem rb_not (_hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Not a)))
    (hp : Printable tl al D S Γ σ (.Not a)) (h : infer D S Γ (.Not a) = some k) :
    ReadsAs al D S Γ σ (.Not a) (back tl al (substSmt σ (trM D S Γ (.Not a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, pa, qa, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    simp only [back] at ia ta pa ⊢
    simp only [tr, trM, substSmt, backG_not_plain _ qa, pa, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign, ↓reduceIte]
    · simp only [tr, trM, substSmt, ta]
  · cases h

theorem rb_implies (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Implies a b)))
    (hp : Printable tl al D S Γ σ (.Implies a b)) (h : infer D S Γ (.Implies a b) = some k) :
    ReadsAs al D S Γ σ (.Implies a b) (back tl al (substSmt σ (trM D S Γ (.Implies a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, pa, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ hab.1
    obtain ⟨ib, tb, pb, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hab.2
    simp only [back] at ia ta pa ib tb pb ⊢
    simp only [tr, trM, substSmt, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
    · simp only [tr, trM, substSmt, ta, tb]
  · cases h

/-- The comparisons that `infer` accepts of a kind, it accepts of the kind without signedness. -/
theorem fnEqB_unsign (hR : ReadsBack tl al D S Γ) {k : K} (h : fnEqB S k = true) :
    fnEqB S k.unsign = true := by
  cases k with
  | fn ks b =>
    simp only [fnEqB, Option.isSome_iff_exists] at h
    obtain ⟨s, hs⟩ := h
    obtain ⟨hsS, _, hps, _⟩ := findApp_spec hs
    have hu : tyUnsigned (K.fn ks b).ty = true := by
      have hm : (K.fn ks b).ty ∈ s.params.map Prod.snd := by rw [hps]; exact List.mem_cons_self
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      rw [← hpe]; exact (hR.sigsUnsigned s hsS).2 p hp
    have he := K.unsign_ty _ hu
    simp only [K.unsign, K.ty, Ty.FunctionType.injEq] at he
    simp only [K.unsign, fnEqB, he.1, he.2, hs, Option.isSome_some]
  | _ => simp [fnEqB] at h

theorem setFnEqB_unsign (hR : ReadsBack tl al D S Γ) {k : K} (h : setFnEqB S k = true) :
    setFnEqB S k.unsign = true := by
  cases k with
  | set k => simpa [setFnEqB, K.unsign] using fnEqB_unsign hR (by simpa [setFnEqB] using h)
  | _ => simp [setFnEqB] at h

theorem cmpB_unsign (hR : ReadsBack tl al D S Γ) {k : K}
    (h : (k.isFoD (foNames D) || fnEqB S k || setFnEqB S k) = true) :
    (k.unsign.isFoD (foNames D) || fnEqB S k.unsign || setFnEqB S k.unsign) = true := by
  simp only [Bool.or_eq_true] at h ⊢
  rw [K.isFoD_unsign]
  rcases h with (h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (fnEqB_unsign hR h))
  · exact .inr (setFnEqB_unsign hR h)

theorem rb_equals (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Equals a b)))
    (hp : Printable tl al D S Γ σ (.Equals a b)) (h : infer D S Γ (.Equals a b) = some k) :
    ReadsAs al D S Γ σ (.Equals a b) (back tl al (substSmt σ (trM D S Γ (.Equals a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ka kb ha hb
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, pa, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, pb, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta pa ib tb pb ⊢
      simp only [tr, trM, substSmt, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, true_and, cmpB_unsign hR hc, ↓reduceIte, K.unsign]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_plus (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Plus a b)))
    (hp : Printable tl al D S Γ σ (.Plus a b)) (h : infer D S Γ (.Plus a b) = some k) :
    ReadsAs al D S Γ σ (.Plus a b) (back tl al (substSmt σ (trM D S Γ (.Plus a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := (facts hR ha).1
      have fa' := (factsU hR ia).1
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, ↓reduceIte, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, qa, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, qb, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_minus (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Minus a b)))
    (hp : Printable tl al D S Γ σ (.Minus a b)) (h : infer D S Γ (.Minus a b) = some k) :
    ReadsAs al D S Γ σ (.Minus a b) (back tl al (substSmt σ (trM D S Γ (.Minus a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := (facts hR ha).1
      have fa' := (factsU hR ia).1
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, ↓reduceIte, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, qa, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, qb, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_times (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Times a b)))
    (hp : Printable tl al D S Γ σ (.Times a b)) (h : infer D S Γ (.Times a b) = some k) :
    ReadsAs al D S Γ σ (.Times a b) (back tl al (substSmt σ (trM D S Γ (.Times a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := (facts hR ha).1
      have fa' := (factsU hR ia).1
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, ↓reduceIte, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, qa, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, qb, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem backG_qdiv_plain (gl : List native_String) {a b : SmtTerm} (hb : isNumT b = false) :
    backG tl al gl (.qdiv a b) = .Division (backG tl al gl a) (backG tl al gl b) := by
  rw [backG]
  all_goals first | rfl | (intros; subst_vars; simp_all [plainTop, isNumT])

/-- The typing facts of the expressions of signed bit-vectors that `back` reads the signed
operations with. -/
theorem infer_u2s {a : Expr} {w : Int} (h : infer D S Γ a = some (.bv false w)) :
    infer D S Γ (.BVUnsignedToSigned a) = some (.bv true w) := by
  simp only [infer, h]

theorem rb_division (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Division a b)))
    (hp : Printable tl al D S Γ σ (.Division a b)) (h : infer D S Γ (.Division a b) = some k) :
    ReadsAs al D S Γ σ (.Division a b) (back tl al (substSmt σ (trM D S Γ (.Division a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := facts hR ha
    have fa' := factsU hR ia
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.2.2.1, K.ty, Ty.isBv, Ty.isReal, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      have fa' := factsU hR ia
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [K.unsign] at ia ib
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, qb, sb, -⟩ := ihb _ hb
    have fa := facts hR ha
    have fa' := factsU hR ia
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal, Bool.false_eq_true, ↓reduceIte]
    rw [backG_qdiv_plain _ (qb rfl)]
    refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.2.2.1, K.ty, Ty.isBv, Ty.isReal, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_remainder (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Remainder a b)))
    (hp : Printable tl al D S Γ σ (.Remainder a b)) (h : infer D S Γ (.Remainder a b) = some k) :
    ReadsAs al D S Γ σ (.Remainder a b) (back tl al (substSmt σ (trM D S Γ (.Remainder a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := facts hR ha
    have fa' := factsU hR ia
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      have fa' := factsU hR ia
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [K.unsign] at ia ib
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · cases h

theorem rb_modulo (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Modulo a b)))
    (hp : Printable tl al D S Γ σ (.Modulo a b)) (h : infer D S Γ (.Modulo a b) = some k) :
    ReadsAs al D S Γ σ (.Modulo a b) (back tl al (substSmt σ (trM D S Γ (.Modulo a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := facts hR ha
    have fa' := factsU hR ia
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      have fa' := factsU hR ia
      simp only [back] at ia ta ib tb fa' ⊢
      simp only [K.unsign] at ia ib
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · cases h

theorem rb_u2s (_hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVUnsignedToSigned a)))
    (hp : Printable tl al D S Γ σ (.BVUnsignedToSigned a))
    (h : infer D S Γ (.BVUnsignedToSigned a) = some k) :
    ReadsAs al D S Γ σ (.BVUnsignedToSigned a) (back tl al (substSmt σ (trM D S Γ (.BVUnsignedToSigned a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i w ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, pa, qa, -, sa, na⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    simp only [tr, trM, substSmt] at ta ⊢
    exact ⟨by simpa [K.unsign] using ia, ta, pa, qa, (fun h => by cases h), sa, na⟩
  · cases h

theorem rb_s2u (_hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVSignedToUnsigned a)))
    (hp : Printable tl al D S Γ σ (.BVSignedToUnsigned a))
    (h : infer D S Γ (.BVSignedToUnsigned a) = some k) :
    ReadsAs al D S Γ σ (.BVSignedToUnsigned a) (back tl al (substSmt σ (trM D S Γ (.BVSignedToUnsigned a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i w ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, pa, qa, -, sa, na⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    simp only [tr, trM, substSmt] at ta ⊢
    exact ⟨by simpa [K.unsign] using ia, ta, pa, qa, (fun h => by cases h), sa, na⟩
  · cases h

theorem rb_uMinus (hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.UMinus a)))
    (hp : Printable tl al D S Γ σ (.UMinus a)) (h : infer D S Γ (.UMinus a) = some k) :
    ReadsAs al D S Γ σ (.UMinus a) (back tl al (substSmt σ (trM D S Γ (.UMinus a)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta]
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, ↓reduceIte, ta]
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, qa, sa, -⟩ := iha _ ha
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, fun _ => ?_, by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta]
    · have hq := qa rfl
      simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte]
      revert hq
      generalize substSmt σ (trM D S Γ a) = t
      intro hq
      cases t <;> first | rfl | (simp [isNumT] at hq)
  · cases h

theorem rb_bvAnd (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVAnd a b)))
    (hp : Printable tl al D S Γ σ (.BVAnd a b)) (h : infer D S Γ (.BVAnd a b) = some k) :
    ReadsAs al D S Γ σ (.BVAnd a b) (back tl al (substSmt σ (trM D S Γ (.BVAnd a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvOr (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVOr a b)))
    (hp : Printable tl al D S Γ σ (.BVOr a b)) (h : infer D S Γ (.BVOr a b) = some k) :
    ReadsAs al D S Γ σ (.BVOr a b) (back tl al (substSmt σ (trM D S Γ (.BVOr a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvXor (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVXor a b)))
    (hp : Printable tl al D S Γ σ (.BVXor a b)) (h : infer D S Γ (.BVXor a b) = some k) :
    ReadsAs al D S Γ σ (.BVXor a b) (back tl al (substSmt σ (trM D S Γ (.BVXor a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvShiftLeft (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVShiftLeft a b)))
    (hp : Printable tl al D S Γ σ (.BVShiftLeft a b)) (h : infer D S Γ (.BVShiftLeft a b) = some k) :
    ReadsAs al D S Γ σ (.BVShiftLeft a b) (back tl al (substSmt σ (trM D S Γ (.BVShiftLeft a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvAShiftRight (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVAShiftRight a b)))
    (hp : Printable tl al D S Γ σ (.BVAShiftRight a b)) (h : infer D S Γ (.BVAShiftRight a b) = some k) :
    ReadsAs al D S Γ σ (.BVAShiftRight a b) (back tl al (substSmt σ (trM D S Γ (.BVAShiftRight a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvLShiftRight (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVLShiftRight a b)))
    (hp : Printable tl al D S Γ σ (.BVLShiftRight a b)) (h : infer D S Γ (.BVLShiftRight a b) = some k) :
    ReadsAs al D S Γ σ (.BVLShiftRight a b) (back tl al (substSmt σ (trM D S Γ (.BVLShiftRight a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_bvNot (_hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVNot a)))
    (hp : Printable tl al D S Γ σ (.BVNot a)) (h : infer D S Γ (.BVNot a) = some k) :
    ReadsAs al D S Γ σ (.BVNot a) (back tl al (substSmt σ (trM D S Γ (.BVNot a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    simp only [back] at ia ta ⊢
    simp only [tr, trM, substSmt, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign]
    · simp only [tr, trM, substSmt, ta]
  · cases h

theorem rb_bvNarrowingCast (_hR : ReadsBack tl al D S Γ) {a : Expr} {v : Int} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVNarrowingCast a v)))
    (hp : Printable tl al D S Γ σ (.BVNarrowingCast a v))
    (h : infer D S Γ (.BVNarrowingCast a v) = some k) :
    ReadsAs al D S Γ σ (.BVNarrowingCast a v) (back tl al (substSmt σ (trM D S Γ (.BVNarrowingCast a v)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [back] at ia ta ⊢
      simp only [tr, trM, substSmt, backG, Int.sub_add_cancel]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, K.unsign, hv, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta]
    · cases h
  · cases h

/-- The width that `back` reads from the term of a bit-vector of the fragment. -/
theorem widthOf_tr (hR : ReadsBack tl al D S Γ) {a : Expr} {s : Bool} {w : Int}
    (h : infer D S Γ a = some (.bv s w)) : widthOf (tr D S Γ a) = w := by
  have ht := infer_sound hR.sig.data hR.fo S Γ a _ h
  have hw : 0 < w := HasTy.fragTy hR.sig ht
  simp only [widthOf, tr_typeof hR.sig ht, K.ty, trT]
  omega

theorem rb_bvWideningCast (hR : ReadsBack tl al D S Γ) {a : Expr} {v : Int} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVWideningCast a v)))
    (hp : Printable tl al D S Γ σ (.BVWideningCast a v))
    (h : infer D S Γ (.BVWideningCast a v) = some k) :
    ReadsAs al D S Γ σ (.BVWideningCast a v) (back tl al (substSmt σ (trM D S Γ (.BVWideningCast a v)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      have fa := facts hR ha
      have hwa := widthOf_tr hR ha
      have hwa' : widthOf (substSmt σ (trM D S Γ a)) = w := by rw [← hwa]; unfold widthOf; rw [sa]
      simp only [back] at ia ta ⊢
      simp only [K.unsign] at ia
      have fa' := facts hR ia
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.2.1, fa.2.2.1, K.ty, Ty.isSigned, Ty.width, Bool.false_eq_true, ↓reduceIte, backG, hwa', hwa, Int.sub_add_cancel]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, K.unsign, hv, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.2.1, fa'.2.2.1, K.ty, Ty.isSigned, Ty.width, Bool.false_eq_true, ↓reduceIte, ta]
      | true =>
        simp only [tr, trM, substSmt, fa.2.1, fa.2.2.1, K.ty, Ty.isSigned, Ty.width, ↓reduceIte, backG, hwa', hwa, Int.sub_add_cancel]
        have iua := infer_u2s ia
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, K.unsign, hv, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.2.1, fu.2.2.1, K.ty, Ty.isSigned, Ty.width, ↓reduceIte, ta]
    · cases h
  · cases h

theorem rb_bvToInt (hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.BVToInt a)))
    (hp : Printable tl al D S Γ σ (.BVToInt a)) (h : infer D S Γ (.BVToInt a) = some k) :
    ReadsAs al D S Γ σ (.BVToInt a) (back tl al (substSmt σ (trM D S Γ (.BVToInt a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    have fa := facts hR ha
    simp only [back] at ia ta ⊢
    simp only [K.unsign] at ia
    have fa' := facts hR ia
    cases s with
    | false =>
      simp only [tr, trM, substSmt, fa.2.1, K.ty, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, K.unsign]
      · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.2.1, K.ty, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, ta]
    | true =>
      simp only [tr, trM, substSmt, fa.2.1, K.ty, Ty.isSigned, ↓reduceIte, backG]
      have iua := infer_u2s ia
      have fu := facts hR iua
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, K.unsign]
      · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.2.1, K.ty, Ty.isSigned, ↓reduceIte, ta]
  · cases h

theorem rb_intToBV (_hR : ReadsBack tl al D S Γ) {w : Int} {s : Bool} {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.IntToBV w s a)))
    (hp : Printable tl al D S Γ σ (.IntToBV w s a)) (h : infer D S Γ (.IntToBV w s a) = some k) :
    ReadsAs al D S Γ σ (.IntToBV w s a) (back tl al (substSmt σ (trM D S Γ (.IntToBV w s a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [back] at ia ta ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, K.unsign, hw, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, ta]
    · cases h
  · cases h

theorem rb_bvLiteral {s : Bool} {w x : Int} {k : K} (h : infer D S Γ (.BVLiteral s w x) = some k) :
    ReadsAs al D S Γ σ (.BVLiteral s w x) (back tl al (substSmt σ (trM D S Γ (.BVLiteral s w x)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hw
    simp only [Option.some.injEq] at h; subst h
    simp only [back, tr, trM, substSmt, backG]
    exact ⟨by simp only [infer, hw, and_self, ↓reduceIte, K.unsign], rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩
  · cases h

theorem rb_fractionLiteral {n d : Int} {k : K} (h : infer D S Γ (.FractionLiteral n d) = some k) :
    ReadsAs al D S Γ σ (.FractionLiteral n d) (back tl al (substSmt σ (trM D S Γ (.FractionLiteral n d)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h; subst h
    simp only [back, tr, trM, substSmt]
    split
    · rename_i hneg
      simp only [substSmt, backG]
      have hden : (0 : Int) < ((native_mk_rational (-n) (-d)).den : Int) := by
        exact_mod_cast (native_mk_rational (-n) (-d)).den_pos
      refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
      · simp only [infer, K.unsign]; rw [if_pos (by omega)]
      · simp only [tr, trM, substSmt]
        rw [if_pos (by omega)]
        simp only [neg_neg, native_mk_rational, Int.cast_natCast, Rat.num_div_den, hneg, ↓reduceIte]
    · rename_i hnn
      have hd' : 0 < d := by omega
      simp only [substSmt, lit, show (0 : Int) ≤ d from by omega, ↓reduceIte]
      split
      · rename_i hn
        simp only [substSmt, backG]
        exact ⟨by simp only [infer, K.unsign]; rw [if_pos hd], by simp only [tr, trM, substSmt, hnn, ↓reduceIte, lit, hn, show (0 : Int) ≤ d from by omega], rfl, by top_tac, (fun _ => by top_tac), by simp only [tr, trM, substSmt, hnn, ↓reduceIte, lit, hn, show (0 : Int) ≤ d from by omega], rfl⟩
      · rename_i hn
        simp only [substSmt, backG, neg_neg]
        exact ⟨by simp only [infer, K.unsign]; rw [if_pos hd], by simp only [tr, trM, substSmt, hnn, ↓reduceIte, lit, hn, show (0 : Int) ≤ d from by omega], rfl, by top_tac, (fun _ => by top_tac), by simp only [tr, trM, substSmt, hnn, ↓reduceIte, lit, hn, show (0 : Int) ≤ d from by omega], rfl⟩
  · cases h

theorem rb_stringLiteral {cs : List Int} {k : K} (h : infer D S Γ (.StringLiteral cs) = some k) :
    ReadsAs al D S Γ σ (.StringLiteral cs) (back tl al (substSmt σ (trM D S Γ (.StringLiteral cs)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    have hcs : (cs.map Int.toNat).map Int.ofNat = cs := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id cs]
      apply List.map_congr_left
      intro c hc'
      have := (List.all_eq_true.mp hc) c hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp [Int.toNat_of_nonneg this.1]
    simp only [back, tr, trM, substSmt, backG, hcs]
    exact ⟨by simp only [infer, hc, ↓reduceIte, K.unsign], rfl, rfl, rfl, (fun h => by cases h), rfl, rfl⟩
  · cases h

theorem rb_stringConcat (_hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.StringConcat a b)))
    (hp : Printable tl al D S Γ σ (.StringConcat a b)) (h : infer D S Γ (.StringConcat a b) = some k) :
    ReadsAs al D S Γ σ (.StringConcat a b) (back tl al (substSmt σ (trM D S Γ (.StringConcat a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ hab.1
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hab.2
    simp only [back] at ia ta ib tb ⊢
    simp only [tr, trM, substSmt, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
    · simp only [tr, trM, substSmt, ta, tb]
  · cases h

theorem rb_stringLength (_hR : ReadsBack tl al D S Γ) {a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.StringLength a)))
    (hp : Printable tl al D S Γ σ (.StringLength a)) (h : infer D S Γ (.StringLength a) = some k) :
    ReadsAs al D S Γ σ (.StringLength a) (back tl al (substSmt σ (trM D S Γ (.StringLength a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    simp only [back] at ia ta ⊢
    simp only [tr, trM, substSmt, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, K.unsign, ↓reduceIte]
    · simp only [tr, trM, substSmt, ta]
  · cases h

theorem rb_subString (_hR : ReadsBack tl al D S Γ) {a b c : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SubString a b c)))
    (hp : Printable tl al D S Γ σ (.SubString a b c)) (h : infer D S Γ (.SubString a b c) = some k) :
    ReadsAs al D S Γ σ (.SubString a b c) (back tl al (substSmt σ (trM D S Γ (.SubString a b c)))) k := by
  simp only [infer] at h
  split at h
  · rename_i habc
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ habc.1
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ habc.2.1
    obtain ⟨ic, tc, -, -, -, sc, -⟩ := ih c (by size_tac) (hp.sub c (by simp [readSubs])) _ habc.2.2
    simp only [back] at ia ta ib tb ic tc ⊢
    simp only [tr, trM, substSmt, backG, ↓reduceIte]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, ic, K.unsign, and_self, ↓reduceIte]
    · simp only [tr, trM, substSmt, ta, tb, tc]
  · cases h

theorem rb_lessThan (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.LessThan a b)))
    (hp : Printable tl al D S Γ σ (.LessThan a b)) (h : infer D S Γ (.LessThan a b) = some k) :
    ReadsAs al D S Γ σ (.LessThan a b) (back tl al (substSmt σ (trM D S Γ (.LessThan a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      simp only [back] at ia ta ib tb ⊢
      simp only [K.unsign] at ia ib
      have fa' := facts hR ia
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_greaterThan (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.GreaterThan a b)))
    (hp : Printable tl al D S Γ σ (.GreaterThan a b)) (h : infer D S Γ (.GreaterThan a b) = some k) :
    ReadsAs al D S Γ σ (.GreaterThan a b) (back tl al (substSmt σ (trM D S Γ (.GreaterThan a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      simp only [back] at ia ta ib tb ⊢
      simp only [K.unsign] at ia ib
      have fa' := facts hR ia
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_lessEquals (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.LessEquals a b)))
    (hp : Printable tl al D S Γ σ (.LessEquals a b)) (h : infer D S Γ (.LessEquals a b) = some k) :
    ReadsAs al D S Γ σ (.LessEquals a b) (back tl al (substSmt σ (trM D S Γ (.LessEquals a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      simp only [back] at ia ta ib tb ⊢
      simp only [K.unsign] at ia ib
      have fa' := facts hR ia
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

theorem rb_greaterEquals (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.GreaterEquals a b)))
    (hp : Printable tl al D S Γ σ (.GreaterEquals a b)) (h : infer D S Γ (.GreaterEquals a b) = some k) :
    ReadsAs al D S Γ σ (.GreaterEquals a b) (back tl al (substSmt σ (trM D S Γ (.GreaterEquals a b)))) k := by
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs]))
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs]))
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
      have fa := facts hR ha
      simp only [back] at ia ta ib tb ⊢
      simp only [K.unsign] at ia ib
      have fa' := facts hR ia
      cases s with
      | false =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, K.unsign, and_self, ↓reduceIte]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fa'.1, fa'.2.1, K.ty, Ty.isBv, Ty.isSigned, Bool.false_eq_true, ↓reduceIte, ta, tb]
      | true =>
        simp only [tr, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, backG]
        have iua := infer_u2s ia
        have iub := infer_u2s ib
        have fu := facts hR iua
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
        · simp only [infer, ia, ib, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, fa.1, fa.2.1, fa.2.2.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isSigned, Ty.isReal, Ty.width, fu.1, fu.2.1, K.ty, Ty.isBv, Ty.isSigned, ↓reduceIte, ta, tb]
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ia, ta, -, -, -, sa, -⟩ := iha _ ha
    obtain ⟨ib, tb, -, -, -, sb, -⟩ := ihb _ hb
    have fa := (facts hR ha).1
    have fa' := (factsU hR ia).1
    simp only [back] at ia ta ib tb fa' ⊢
    simp only [tr, trM, substSmt, fa, K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, backG]
    refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
    · simp only [infer, ia, ib, K.unsign]
    · simp only [tr, trM, substSmt, fa, fa', K.ty, Ty.isBv, Bool.false_eq_true, ↓reduceIte, ta, tb]
  · cases h

/-- The arguments `es` of the types `Ts`, read back as expressions of their kinds without
signedness, are still of the types `Ts`, where these have no signedness. -/
theorem inferArgs_map {f : Expr → Expr} :
    ∀ {es : List Expr} {Ts : List Ty}, (∀ T ∈ Ts, tyUnsigned T = true) →
      (∀ e ∈ es, ∀ k, infer D S Γ e = some k → infer D S Γ (f e) = some k.unsign) →
      inferArgs D S Γ es Ts = true → inferArgs D S Γ (es.map f) Ts = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [inferArgs] at h
  | _ :: _, [], _, _, h => by simp [inferArgs] at h
  | e :: es, T :: Ts, hTs, hf, h => by
    simp only [inferArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, hk⟩, hr⟩ := h
    obtain ⟨k, he⟩ := Option.isSome_iff_exists.mp hs
    rw [he] at hk
    have hu := kind_unsign T k hk.symm (hTs T (.head _))
    have he' := hf e (.head _) k he
    rw [hu] at he'
    rw [List.map_cons, inferArgs, he', ← hk]
    simp only [Option.isSome_some, decide_true, Bool.true_and]
    exact inferArgs_map (fun T hT => hTs T (.tail _ hT)) (fun e he => hf e (.tail _ he)) hr

theorem inferArgs_isSome : ∀ {es : List Expr} {Ts : List Ty}, inferArgs D S Γ es Ts = true →
    ∀ e ∈ es, (infer D S Γ e).isSome = true
  | [], _, _ => fun e he => by cases he
  | _ :: _, [], h => by simp [inferArgs] at h
  | a :: es, T :: Ts, h => fun e he => by
    simp only [inferArgs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1.1
    · exact inferArgs_isSome h.2 e he

theorem inferArgs_nil {Ts : List Ty} (h : inferArgs D S Γ [] Ts = true) : Ts = [] := by
  cases Ts
  · rfl
  · simp [inferArgs] at h

/-- The kinds of arguments read back. -/
theorem inferList_map {f : Expr → Expr} :
    ∀ {es : List Expr} {ks : K},
      (∀ e ∈ es, ∀ k, infer D S Γ e = some k → infer D S Γ (f e) = some k.unsign) →
      inferList D S Γ es = some ks → inferList D S Γ (es.map f) = some ks.unsign
  | [], ks, _, h => by simp only [inferList, Option.some.injEq] at h; subst h; rfl
  | e :: es, ks, hf, h => by
    simp only [inferList] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [List.map_cons, inferList, hf e (.head _) k hk, inferList_map (fun e he => hf e (.tail _ he)) hks, K.unsign]
    · cases h

/-- The types of arguments of their kinds. -/
theorem tyEs_of_inferList (hR : ReadsBack tl al D S Γ) :
    ∀ {es : List Expr} {ks : K}, inferList D S Γ es = some ks → tyEs D S Γ es = K.tys ks
  | [], ks, h => by simp only [inferList, Option.some.injEq] at h; subst h; rfl
  | e :: es, ks, h => by
    simp only [inferList] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [tyEs, (facts hR hk).2.2.2.2, tyEs_of_inferList hR hks, K.tys]
    · cases h

theorem trs_map {f : Expr → Expr} {es : List Expr} (h : ∀ e ∈ es, tr D S Γ (f e) = tr D S Γ e) :
    trs D S Γ (es.map f) = trs D S Γ es := by
  rw [trs_eq, trs_eq, List.map_map]
  exact List.map_congr_left h

theorem plainTop_spine {h : SmtTerm} (hh : plainTop h = true) (hn : isNumT h = false)
    (ts : List SmtTerm) : plainTop (spine h ts) = true ∧ isNumT (spine h ts) = false := by
  rcases spine_cases h ts with he | ⟨f, a, he⟩ <;> rw [he]
  · exact ⟨hh, hn⟩
  · exact ⟨rfl, rfl⟩

/-- Spines of heads of the same sort over arguments of the same sorts are of the same sort. -/
theorem typeof_spine_congr : ∀ {h h' : SmtTerm} {ts ts' : List SmtTerm},
    plainHead h = true → plainHead h' = true →
    __smtx_typeof h = __smtx_typeof h' → ts.map __smtx_typeof = ts'.map __smtx_typeof →
    __smtx_typeof (spine h ts) = __smtx_typeof (spine h' ts')
  | _, _, [], [], _, _, hh, _ => hh
  | _, _, [], _ :: _, _, _, _, h => by simp at h
  | _, _, _ :: _, [], _, _, _, h => by simp at h
  | _, _, t :: ts, t' :: ts', a1, a2, hh, hts => by
    simp only [List.map_cons, List.cons.injEq] at hts
    simp only [spine]
    exact typeof_spine_congr rfl rfl
      (by rw [typeof_apply_plain a1, typeof_apply_plain a2, hh, hts.1]) hts.2
        
theorem typeofs_trsM {σ : List (native_String × SmtType × SmtTerm)} {es : List Expr}
    (h : ∀ e ∈ es, __smtx_typeof (substSmt σ (trM D S Γ e)) = __smtx_typeof (tr D S Γ e)) :
    ((trsM D S Γ es).map (substSmt σ)).map __smtx_typeof =
      (trs D S Γ es).map __smtx_typeof := by
  rw [trsM_eq, trs_eq, List.map_map, List.map_map, List.map_map]
  exact List.map_congr_left h

theorem rb_call (hR : ReadsBack tl al D S Γ) (hσ : ReadSubst tl al S σ) {f : Id} {args : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.FunctionInvocation f [] args)))
    (hp : Printable tl al D S Γ σ (.FunctionInvocation f [] args))
    (h : infer D S Γ (.FunctionInvocation f [] args) = some k) :
    ReadsAs al D S Γ σ (.FunctionInvocation f [] args)
      (back tl al (substSmt σ (trM D S Γ (.FunctionInvocation f [] args)))) k := by
  simp only [infer] at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hnp, hargs⟩ := hc
      obtain ⟨hsS, hsn⟩ := findSig_spec hs
      have hfree : ∀ T, substConst (σ) (nm f) T = .UConst (nm f) T := fun T =>
        substConst_notin fun k hk => by rw [← hsn]; exact hσ.notFun k hk s hsS
      have hku := kind_unsign _ k h (hR.sigsUnsigned s hsS).1
      have hrb : ∀ e ∈ args, ∀ k, infer D S Γ e = some k →
          ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k := fun e he =>
        ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he))
      have hprop := hR.props f s hs hnp
      have happ : al.apps.contains f = false := by
        have := hp.node; simpa [printableNode] using this
      simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]
      cases args with
      | nil =>
        have hps : s.params = [] := by
          have := inferArgs_nil hargs; simpa using this
        have hcall := hR.calls s hsS hps
        rw [hsn] at hcall
        simp only [trs, trsM, List.map_nil, spine, substSmt, hfree, back, backG, hcall, ↓reduceIte, idOf_nm]
        refine ⟨?_, ?_, ?_, by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]; rfl, fun _ => by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]; rfl,
          by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs, trs, trsM, List.map_nil], rfl⟩
        · simp only [infer, hs, hnp, Bool.not_false, Bool.true_and, hargs, ↓reduceIte, h, hku]
        · simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs, trs, trsM, spine]
        · simp only [BackHints.propE, hprop]
      | cons a rest =>
        have hne : (trsM D S Γ (a :: rest)).map (substSmt σ) ≠ [] := by simp [trsM]
        simp only [back]
        rw [backG_spine_call tl al al.calls _ _ hne (by rw [idOf_nm]; exact happ), idOf_nm]
        have hmap : ((trsM D S Γ (a :: rest)).map (substSmt σ)).map (backG tl al al.calls) =
            (a :: rest).map (fun e => back tl al (substSmt σ (trM D S Γ e))) := by
          rw [trsM_eq, List.map_map, List.map_map]; rfl
        rw [hmap]
        refine ⟨?_, ?_, ?_, by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]; exact (plainTop_spine rfl rfl _).1,
          fun _ => by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]; exact (plainTop_spine rfl rfl _).2,
          by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs]; exact typeof_spine_congr rfl rfl
                    rfl (typeofs_trsM fun e he => by
                      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
                      exact (hrb e he k' hk').2.2.2.2.2.1), rfl⟩
        · simp only [infer, hs, hnp, Bool.not_false, Bool.true_and]
          rw [if_pos (inferArgs_map (fun T hT => by
              obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hT
              exact (hR.sigsUnsigned s hsS).2 p hp')
            (fun e he k hk => (hrb e he k hk).1) hargs), h, hku]
        · simp only [tr, trM, substSmt, substSmt_spine_map, hfree, hs, trs_map (fun e he => by
            obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
            exact (hrb e he k' hk').2.1)]
        · simp only [BackHints.propE, hprop]
    · cases h
  · cases h

theorem inferList_mem : ∀ {es : List Expr} {ks : K}, inferList D S Γ es = some ks →
    ∀ e ∈ es, ∃ k, infer D S Γ e = some k
  | [], _, _ => fun e he => by cases he
  | a :: es, ks, h => fun e he => by
    simp only [inferList] at h
    split at h
    · rename_i k ks' hk hks
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨k, hk⟩
      · exact inferList_mem hks e he
    · cases h

theorem rb_application (hR : ReadsBack tl al D S Γ) (hσ : ReadSubst tl al S σ) {f : Expr} {args : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Application f args)))
    (hp : Printable tl al D S Γ σ (.Application f args))
    (h : infer D S Γ (.Application f args) = some k) :
    ReadsAs al D S Γ σ (.Application f args) (back tl al (substSmt σ (trM D S Γ (.Application f args)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ks b hf
    split at h
    · rename_i hc
      obtain ⟨hsome, hargs⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hsS, _, hps, _⟩ := findApp_spec hs
      have hfree : ∀ T, substConst (σ) (nm s.name) T = .UConst (nm s.name) T := fun T =>
        substConst_notin fun k hk => hσ.notFun k hk s hsS
      have hpu : ∀ T ∈ s.params.map Prod.snd, tyUnsigned T = true := fun T hT => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hT
        exact (hR.sigsUnsigned s hsS).2 p hp'
      have hfu : tyUnsigned (K.fn ks b).ty = true := hpu _ (by rw [hps]; exact List.mem_cons_self)
      have hasU : ∀ T ∈ K.tys ks, tyUnsigned T = true := fun T hT =>
        hpu T (by rw [hps]; exact List.mem_cons_of_mem _ hT)
      have he := K.unsign_ty _ hfu
      simp only [K.unsign, K.ty, Ty.FunctionType.injEq] at he
      obtain ⟨if', tf, -, -, -, sf', -⟩ := ih f (by size_tac) (hp.sub f (by simp [readSubs])) _ hf
      have hrb : ∀ e ∈ args, ∀ k, infer D S Γ e = some k →
          ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k := fun e he =>
        ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simp [readSubs, he]))
      have ff := (facts hR hf).2.2.2.2
      have ff' := (factsU hR if').2.2.2.2
      have happ := hR.apps _ _ s hs
      simp only [tr, trM, substSmt, substSmt_spine_map, hfree, ff, K.ty, hs]
      simp only [back, List.map_cons]
      rw [backG_spine_app tl al al.calls _ _ _ _ (by rw [idOf_nm]; exact happ)]
      have hmap : ((trsM D S Γ args).map (substSmt σ)).map (backG tl al al.calls) =
          args.map (fun e => back tl al (substSmt σ (trM D S Γ e))) := by
        rw [trsM_eq, List.map_map, List.map_map]; rfl
      rw [hmap]
      simp only [back] at if' tf ff'
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, ff, K.ty, hs]; exact (plainTop_spine rfl rfl _).1,
        fun _ => by simp only [tr, trM, substSmt, substSmt_spine_map, hfree, ff, K.ty, hs]; exact (plainTop_spine rfl rfl _).2,
          by
            simp only [tr, trM, substSmt, substSmt_spine_map, hfree, ff, K.ty, hs]
            exact typeof_spine_congr rfl rfl
                      rfl (by simp only [trs, trsM, List.map_cons, sf', typeofs_trsM fun e he => by
                        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
                        exact (hrb e he k' hk').2.2.2.2.2.1]), rfl⟩
      · simp only [infer, if', K.unsign, he.1, he.2, hs, Option.isSome_some, true_and]
        rw [if_pos (inferArgs_map hasU (fun e he k hk => (hrb e he k hk).1) hargs)]
      · simp only [tr, trM, substSmt, substSmt_spine_map, hfree, ff, ff', K.unsign, K.ty, he.1, he.2, hs, tf]
        rw [trs_map (fun e he => by
          obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
          exact (hrb e he k' hk').2.1)]
    · cases h
  · cases h

/-- The reading of the mark of an assumption whose condition reads as no quantifier nor
proposition. -/
theorem backG_mark (gl : List native_String) {c a : SmtTerm}
    (hc : noForallTop (backG tl al gl c) = true) (hp : al.propE (backG tl al gl c) = false) :
    backG tl al gl (.ite (.xor c (.Boolean false)) a a) =
      assumeOf al (backG tl al gl c) (backG tl al gl a) := by
  simp only [backG]
  split
  · rename_i es hes
    rw [hes] at hc ⊢
    simp only [noForallTop, Bool.not_eq_true'] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
  · rename_i es hes
    rw [hes] at hp
    simp [BackHints.propE] at hp
  · rfl

theorem rb_assume (hR : ReadsBack tl al D S Γ) {p b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Assume p b)))
    (hp : Printable tl al D S Γ σ (.Assume p b)) (h : infer D S Γ (.Assume p b) = some k) :
    ReadsAs al D S Γ σ (.Assume p b) (back tl al (substSmt σ (trM D S Γ (.Assume p b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i hpb
    obtain ⟨ip, tp, pp, -, -, sp, np⟩ := ih p (by size_tac) (hp.sub p (by simp [readSubs])) _ hpb
    obtain ⟨ib, tb, pb, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ h
    have hpT := tr_typeof hR.sig (infer_sound hR.sig.data hR.fo S Γ p _ hpb)
    simp only [K.ty, trT] at hpT
    simp only [back] at ip tp pp np ib tb pb ⊢
    have hf := forallOf_of_noForallTop np
    simp only [trM, substSmt, backG_mark _ np pp, assumeOf, hf, pp, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, rfl, fun _ => rfl, ?_, rfl⟩
    · simp only [infer, ip, K.unsign, ↓reduceIte]; exact ib
    · simp only [tr, tb]
    · simp only [BackHints.propE, pb]
    · simp [trM, substSmt, tr, __smtx_typeof, __smtx_typeof_ite, sp, sb, hpT, native_ite, native_Teq]
  · cases h

theorem rb_adt (hR : ReadsBack tl al D S Γ) {c : Id} {args : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.ADT c [] args)))
    (hp : Printable tl al D S Γ σ (.ADT c [] args)) (h : infer D S Γ (.ADT c [] args) = some k) :
    ReadsAs al D S Γ σ (.ADT c [] args) (back tl al (substSmt σ (trM D S Γ (.ADT c [] args)))) k := by
  simp only [infer] at h
  split at h
  · rename_i d i fs hc
    split at h
    · rename_i hargs
      simp only [Option.some.injEq] at h; subst h
      have hnt : d.tuple = false := by
        have := hp.node; simp only [printableNode, hc] at this; simpa using this
      obtain ⟨hcn, htl⟩ := hR.ctors c d i fs hc hnt
      have hfu : ∀ T ∈ fs.map Prod.snd, tyUnsigned T = true := fun T hT => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
        exact hR.ctorsUnsigned c d i fs hc f hf
      have hrb : ∀ e ∈ args, ∀ k, infer D S Γ e = some k →
          ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k := fun e he =>
        ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he))
      simp only [tr, trM, substSmt, substSmt_spine_map, hc, back, backG_spine_ctor, htl, Bool.false_eq_true, ↓reduceIte, ← hcn]
      have hmap : ((trsM D S Γ args).map (substSmt σ)).map (backG tl al al.calls) =
          args.map (fun e => back tl al (substSmt σ (trM D S Γ e))) := by
        rw [trsM_eq, List.map_map, List.map_map]; rfl
      rw [hmap]
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, substSmt_spine_map, hc]; exact (plainTop_spine rfl rfl _).1,
        fun _ => by simp only [tr, trM, substSmt, substSmt_spine_map, hc]; exact (plainTop_spine rfl rfl _).2,
          by simp only [tr, trM, substSmt, substSmt_spine_map, hc]; exact typeof_spine_congr rfl rfl
                    rfl (typeofs_trsM fun e he => by
                      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
                      exact (hrb e he k' hk').2.2.2.2.2.1), rfl⟩
      · simp only [infer, hc]
        rw [if_pos (inferArgs_map hfu (fun e he k hk => (hrb e he k hk).1) hargs)]
        rfl
      · simp only [tr, trM, substSmt, substSmt_spine_map, hc]
        rw [trs_map (fun e he => by
          obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
          exact (hrb e he k' hk').2.1)]
    · cases h
  · cases h

theorem rb_isConstructor (hR : ReadsBack tl al D S Γ) {a : Expr} {c : Id} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.IsConstructor a c)))
    (hp : Printable tl al D S Γ σ (.IsConstructor a c))
    (h : infer D S Γ (.IsConstructor a c) = some k) :
    ReadsAs al D S Γ σ (.IsConstructor a c) (back tl al (substSmt σ (trM D S Γ (.IsConstructor a c)))) k := by
  simp only [infer] at h
  split at h
  · rename_i d i fs hc
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h
      have hnt : d.tuple = false := by
        have := hp.node; simp only [printableNode, hc] at this; simpa using this
      obtain ⟨hcn, -⟩ := hR.ctors c d i fs hc hnt
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [back] at ia ta ⊢
      simp only [tr, trM, substSmt, hc, backG, ← hcn]
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, hc]; rfl, (fun h => by cases h), by simp only [tr, trM, substSmt, hc]; simp only [__smtx_typeof, sa], rfl⟩
      · simp only [infer, hc, ia, K.unsign, ↓reduceIte]
      · simp only [tr, trM, substSmt, hc, ta]
    · cases h
  · cases h

theorem rb_adtSelector (hR : ReadsBack tl al D S Γ) {a : Expr} {x : Id} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.ADTSelector a x)))
    (hp : Printable tl al D S Γ σ (.ADTSelector a x))
    (h : infer D S Γ (.ADTSelector a x) = some k) :
    ReadsAs al D S Γ σ (.ADTSelector a x) (back tl al (substSmt σ (trM D S Γ (.ADTSelector a x)))) k := by
  simp only [infer] at h
  split at h
  · rename_i d i j T hx
    split at h
    · rename_i ha
      have hnt : d.tuple = false := by
        have := hp.node; simp only [printableNode, hx] at this; simpa using this
      obtain ⟨hxn, htl⟩ := hR.sels x d i j T hx hnt
      have hku := kind_unsign T k h (hR.selsUnsigned x d i j T hx)
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [back] at ia ta ⊢
      simp only [tr, trM, substSmt, hx, backG, htl, Bool.false_eq_true, ↓reduceIte, ← hxn]
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, hx]; rfl, fun _ => by simp only [tr, trM, substSmt, hx]; rfl, by simp only [tr, trM, substSmt, hx]; simp only [__smtx_typeof, sa], rfl⟩
      · simp only [infer, hx, ia, K.unsign, ↓reduceIte, h, hku]
      · simp only [tr, trM, substSmt, hx, ta]
    · cases h
  · cases h

theorem rb_tuple (hR : ReadsBack tl al D S Γ) {es : List Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.Tuple es)))
    (hp : Printable tl al D S Γ σ (.Tuple es)) (h : infer D S Γ (.Tuple es) = some k) :
    ReadsAs al D S Γ σ (.Tuple es) (back tl al (substSmt σ (trM D S Γ (.Tuple es)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ks hks
    split at h
    · rename_i hsome
      simp only [Option.some.injEq] at h; subst h
      have hrb : ∀ e ∈ es, ∀ k, infer D S Γ e = some k →
          ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k := fun e he =>
        ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he))
      have hty := tyEs_of_inferList hR hks
      have hks' := inferList_map (f := fun e => back tl al (substSmt σ (trM D S Γ e)))
        (fun e he k hk => (hrb e he k hk).1) hks
      have hty' := tyEs_of_inferList hR hks'
      -- the sort of the tuples
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hsome
      have ht0 := infer_sound hR.sig.data hR.fo S Γ _ _ (show infer D S Γ (.Tuple es) = some (.tuple ks) by
        simp only [infer, hks, hsome, ↓reduceIte])
      have hfr := HasTy.fragTy hR.sig ht0
      simp only [K.ty, FragTy] at hfr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hfr.2
      have htT : trT D (.TupleType (K.tys ks)) = .Datatype (nm d.name) d.decl := by
        simp only [trT, hd]
      have htl := hR.tuples _ _ _ htT
      simp only [tr, trM, substSmt, substSmt_spine_map, hty, htT, back, backG_spine_ctor, htl, ↓reduceIte]
      have hmap : ((trsM D S Γ es).map (substSmt σ)).map (backG tl al al.calls) =
          es.map (fun e => back tl al (substSmt σ (trM D S Γ e))) := by
        rw [trsM_eq, List.map_map, List.map_map]; rfl
      rw [hmap]
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, substSmt_spine_map, hty, htT]; exact (plainTop_spine rfl rfl _).1,
        fun _ => by simp only [tr, trM, substSmt, substSmt_spine_map, hty, htT]; exact (plainTop_spine rfl rfl _).2,
          by simp only [tr, trM, substSmt, substSmt_spine_map, hty, htT]; exact typeof_spine_congr rfl rfl
                    rfl (typeofs_trsM fun e he => by
                      obtain ⟨k', hk'⟩ := inferList_mem hks e he
                      exact (hrb e he k' hk').2.2.2.2.2.1), rfl⟩
      · simp only [infer, hks']
        rw [if_pos]
        · rfl
        · rw [K.unsign_tys', ← tyU_tuple, kind_tyU, hk0]; rfl
      · simp only [tr, trM, substSmt, substSmt_spine_map, hty, hty', K.unsign_tys', ← tyU_tuple, trT_tyU, htT]
        rw [trs_map (fun e he => by
          obtain ⟨k', hk'⟩ := inferList_mem hks e he
          exact (hrb e he k' hk').2.1)]
    · cases h
  · cases h

theorem rb_tupleSelect (hR : ReadsBack tl al D S Γ) {e : Expr} {i : Int} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.TupleSelect e i)))
    (hp : Printable tl al D S Γ σ (.TupleSelect e i)) (h : infer D S Γ (.TupleSelect e i) = some k) :
    ReadsAs al D S Γ σ (.TupleSelect e i) (back tl al (substSmt σ (trM D S Γ (.TupleSelect e i)))) k := by
  simp only [infer] at h
  split at h
  · rename_i ks he
    split at h
    · rename_i hi
      obtain ⟨ie, te, -, -, -, se, -⟩ := ih e (by size_tac) (hp.sub e (by simp [readSubs])) _ he
      have fe := (facts hR he).2.2.2.2
      have hfr := HasTy.fragTy hR.sig (infer_sound hR.sig.data hR.fo S Γ _ _ he)
      simp only [K.ty, FragTy] at hfr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hfr.2
      have htT : trT D (.TupleType (K.tys ks)) = .Datatype (nm d.name) d.decl := by
        simp only [trT, hd]
      have htl := hR.tuples _ _ _ htT
      simp only [back] at ie te ⊢
      have fe' := (factsU hR ie).2.2.2.2
      have hj : (((i - 1).toNat : Nat) : Int) + 1 = i := by omega
      simp only [tr, trM, substSmt, fe, K.ty, htT, backG, htl, ↓reduceIte, hj]
      refine ⟨?_, ?_, rfl, by simp only [tr, trM, substSmt, fe, K.ty, htT]; rfl,
        fun _ => by simp only [tr, trM, substSmt, fe, K.ty, htT]; rfl, by simp only [tr, trM, substSmt, fe, K.ty, htT]; simp only [__smtx_typeof, se], rfl⟩
      · simp only [infer, ie, K.unsign, hi, ↓reduceIte, K.nth_unsign, h, Option.map_some]
      · simp only [tr, trM, substSmt, fe, fe', K.unsign, K.ty, K.unsign_tys', ← tyU_tuple, trT_tyU, htT, te]
    · cases h
  · cases h

theorem rb_finiteSet (_hR : ReadsBack tl al D S Γ) {es : List Expr} {A : Ty} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.FiniteSet es A)))
    (hp : Printable tl al D S Γ σ (.FiniteSet es A)) (h : infer D S Γ (.FiniteSet es A) = some k) :
    ReadsAs al D S Γ σ (.FiniteSet es A) (back tl al (substSmt σ (trM D S Γ (.FiniteSet es A)))) k := by
  have hn := hp.node
  simp only [printableNode, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
  obtain ⟨hkA, hnil⟩ := hn
  simp only [infer] at h
  split at h
  · rename_i ka hka
    split at h
    · rename_i hc
      obtain ⟨⟨hlen, hel⟩, hargs⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      rw [hka] at hkA
      simp only [Option.map_some] at hkA
      match es, hlen, hnil, hargs, hkA with
      | [], _, hnil, _, hkA =>
        have ht : trT D (setTyOf tl al D S Γ σ [] A) = trT D A := by
          rcases hnil with h' | h'
          · exact absurd h' (by simp)
          · exact h'
        simp only [setTyOf] at hkA ht
        simp only [back, tr, trM, substSmt, trs, trsM, backG]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by simp only [tr, trM, substSmt, trs, trsM], rfl⟩
        · simp only [infer, hkA, K.isElD_unsign, hel, inferArgs, List.map_nil, List.length_nil, Nat.zero_le, and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, trs, trsM, ht]
      | [a], _, _, hargs, hkA =>
        simp only [setTyOf] at hkA
        have ha : infer D S Γ a = some ka := by
          simp only [List.map_cons, List.map_nil, inferArgs, Bool.and_eq_true] at hargs
          obtain ⟨⟨hs, he⟩, -⟩ := hargs
          simpa [hka] using he
        obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
        simp only [back, tr, trM, substSmt, trs, trsM, backG] at ia ta ⊢
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by simp only [tr, trM, substSmt, trs, trsM]; simp only [__smtx_typeof, sa], rfl⟩
        · simp only [infer, hkA, K.isElD_unsign, hel, List.map_cons, List.map_nil, inferArgs, ia, Option.isSome_some, List.length_singleton, le_refl, and_self, decide_true, Bool.and_self, ↓reduceIte, K.unsign]
        · simp only [tr, trM, substSmt, trs, trsM, ta]
    · cases h
  · cases h

/-- The sets whose elements are of the type `T` keep their types at `T`. -/
theorem reBase_id_lt : ∀ (n : Nat) (e : Expr) {k : K}, sizeOf e < n →
    infer D S Γ e = some (.set k) → reBase k.ty e = e
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, e, k, hn, h => by
    cases e
    case FiniteSet es A =>
      simp only [infer] at h
      split at h
      · rename_i ka hka
        split at h
        · simp only [Option.some.injEq, K.set.injEq] at h; subst h
          simp only [reBase, ← kind_spec hka]
        · cases h
      · cases h
    case SetAdd s a =>
      simp only [infer] at h
      split at h
      · rename_i k1 k2 hs ha
        split at h
        · simp only [Option.some.injEq, K.set.injEq] at h; subst h
          simp only [reBase, reBase_id_lt n s (by simp at hn; omega) hs]
        · cases h
      · cases h
    case SetUnion s u =>
      simp only [infer] at h
      split at h
      · rename_i k1 k2 hs hu
        split at h
        · rename_i hk
          obtain ⟨rfl, -⟩ := hk
          simp only [Option.some.injEq, K.set.injEq] at h; subst h
          simp only [reBase, reBase_id_lt n s (by simp at hn; omega) hs, reBase_id_lt n u (by simp at hn; omega) hu]
        · cases h
      · cases h
    case SetIntersection s u =>
      simp only [infer] at h
      split at h
      · rename_i k1 k2 hs hu
        split at h
        · rename_i hk
          obtain ⟨rfl, -⟩ := hk
          simp only [Option.some.injEq, K.set.injEq] at h; subst h
          simp only [reBase, reBase_id_lt n s (by simp at hn; omega) hs, reBase_id_lt n u (by simp at hn; omega) hu]
        · cases h
      · cases h
    case SetDifference s u =>
      simp only [infer] at h
      split at h
      · rename_i k1 k2 hs hu
        split at h
        · rename_i hk
          obtain ⟨rfl, -⟩ := hk
          simp only [Option.some.injEq, K.set.injEq] at h; subst h
          simp only [reBase, reBase_id_lt n s (by simp at hn; omega) hs, reBase_id_lt n u (by simp at hn; omega) hu]
        · cases h
      · cases h
    case IfExpr c a b =>
      simp only [infer] at h
      split at h
      · rename_i k1 k2 hc ha hb
        split at h
        · rename_i hk; subst hk
          simp only [Option.some.injEq] at h; subst h
          simp only [reBase, reBase_id_lt n a (by simp at hn; omega) ha, reBase_id_lt n b (by simp at hn; omega) hb]
        · cases h
      · cases h
    all_goals first | rfl | (simp [infer] at h) | (simp only [reBase])

theorem reBase_id (e : Expr) {k : K} (h : infer D S Γ e = some (.set k)) : reBase k.ty e = e :=
  reBase_id_lt (sizeOf e + 1) e (Nat.lt_succ_self _) h

/-- The reading of the set of an element or of a membership keeps its type. -/
theorem reSet_id (hR : ReadsBack tl al D S Γ) {t : SmtTerm} {k : K}
    (ht : infer D S Γ (back tl al t) = some k) {e : Expr} (he : infer D S Γ e = some (.set k)) :
    al.reSet t e = e := by
  unfold BackHints.reSet
  split
  · rename_i T hT
    cases t
    case UConst s0 T0 =>
      simp only [BackHints.fnOf] at hT
      obtain ⟨hx, hsig⟩ := hR.vars _ _ hT
      simp only [back, backG] at ht
      split at ht
      · simp [infer, hsig] at ht
      · simp only [infer, hx, Option.bind_some] at ht
        rw [kind_spec ht]
        exact reBase_id e he
    all_goals simp [BackHints.fnOf] at hT
  · rfl

theorem rb_subsetOf (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SubsetOf a b)))
    (hp : Printable tl al D S Γ σ (.SubsetOf a b)) (h : infer D S Γ (.SubsetOf a b) = some k) :
    ReadsAs al D S Γ σ (.SubsetOf a b) (back tl al (substSmt σ (trM D S Γ (.SubsetOf a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 ha hb
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, true_and, hc', ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_setIntersection (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SetIntersection a b)))
    (hp : Printable tl al D S Γ σ (.SetIntersection a b)) (h : infer D S Γ (.SetIntersection a b) = some k) :
    ReadsAs al D S Γ σ (.SetIntersection a b) (back tl al (substSmt σ (trM D S Γ (.SetIntersection a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 ha hb
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, true_and, hc', ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_setDifference (hR : ReadsBack tl al D S Γ) {a b : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SetDifference a b)))
    (hp : Printable tl al D S Γ σ (.SetDifference a b)) (h : infer D S Γ (.SetDifference a b) = some k) :
    ReadsAs al D S Γ σ (.SetDifference a b) (back tl al (substSmt σ (trM D S Γ (.SetDifference a b)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 ha hb
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      simp only [back] at ia ta ib tb ⊢
      simp only [tr, trM, substSmt, backG]
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, ia, ib, K.unsign, true_and, hc', ↓reduceIte]
      · simp only [tr, trM, substSmt, ta, tb]
    · cases h
  · cases h

theorem rb_setAdd (hR : ReadsBack tl al D S Γ) {s a : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SetAdd s a)))
    (hp : Printable tl al D S Γ σ (.SetAdd s a)) (h : infer D S Γ (.SetAdd s a) = some k) :
    ReadsAs al D S Γ σ (.SetAdd s a) (back tl al (substSmt σ (trM D S Γ (.SetAdd s a)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs ha
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨is, ts, -, -, -, ss, -⟩ := ih s (by size_tac) (hp.sub s (by simp [readSubs])) _ hs
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [K.unsign] at is
      have hre := reSet_id hR ia is
      simp only [back] at is ts ia ta hre ⊢
      simp only [tr, trM, substSmt, backG, hre]
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, is, ia, K.unsign, true_and, hc', ↓reduceIte]
      · simp only [tr, trM, substSmt, ts, ta]
    · cases h
  · cases h

theorem rb_elementOfSet (hR : ReadsBack tl al D S Γ) {a s : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.ElementOfSet a s)))
    (hp : Printable tl al D S Γ σ (.ElementOfSet a s)) (h : infer D S Γ (.ElementOfSet a s) = some k) :
    ReadsAs al D S Γ σ (.ElementOfSet a s) (back tl al (substSmt σ (trM D S Γ (.ElementOfSet a s)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k2 k1 ha hs
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨is, ts, -, -, -, ss, -⟩ := ih s (by size_tac) (hp.sub s (by simp [readSubs])) _ hs
      obtain ⟨ia, ta, -, -, -, sa, -⟩ := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      simp only [K.unsign] at is
      have hre := reSet_id hR ia is
      simp only [back] at is ts ia ta hre ⊢
      simp only [tr, trM, substSmt, backG, hre]
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, is, ia, K.unsign, true_and, hc', ↓reduceIte]
      · simp only [tr, trM, substSmt, ts, ta]
    · cases h
  · cases h

theorem backG_set_union_plain (gl : List native_String) {a b : SmtTerm}
    (ha : ∀ x, a ≠ .set_singleton x) :
    backG tl al gl (.set_union a b) = .SetUnion (backG tl al gl a) (backG tl al gl b) := by
  rw [backG]
  all_goals first | rfl | (intros; subst_vars; simp_all [plainTop, isNumT])

theorem rb_setUnion (hR : ReadsBack tl al D S Γ) {s u : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.SetUnion s u)))
    (hp : Printable tl al D S Γ σ (.SetUnion s u)) (h : infer D S Γ (.SetUnion s u) = some k) :
    ReadsAs al D S Γ σ (.SetUnion s u) (back tl al (substSmt σ (trM D S Γ (.SetUnion s u)))) k := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨rfl, hc⟩ := hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨is, ts, -, -, -, ss, -⟩ := ih s (by size_tac) (hp.sub s (by simp [readSubs])) _ hs
      obtain ⟨iu, tu, -, -, -, su, -⟩ := ih u (by size_tac) (hp.sub u (by simp [readSubs])) _ hu
      have hc' : (k1.unsign.isFoD (foNames D) || fnEqB S k1.unsign) = true := by
        rw [K.isFoD_unsign]
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · simp [hc]
        · simp [fnEqB_unsign hR hc]
      simp only [K.unsign] at is iu
      simp only [back] at is ts iu tu ⊢
      simp only [tr, trM, substSmt]
      by_cases hsg : ∃ x, substSmt σ (trM D S Γ s) = .set_singleton x
      · obtain ⟨x, hx⟩ := hsg
        rw [hx] at is ts ⊢
        simp only [backG] at is ts ⊢
        -- the element of the set of one element
        have ix : infer D S Γ (backG tl al al.calls x) = some k1.unsign := by
          simp only [infer] at is
          split at is
          · split at is
            · rename_i hcc
              obtain ⟨-, hargs⟩ := hcc
              simp only [Option.some.injEq, K.set.injEq] at is
              simp only [List.map_cons, List.map_nil, inferArgs, Bool.and_eq_true] at hargs
              obtain ⟨⟨hs', he'⟩, -⟩ := hargs
              rename_i kk hkk
              rw [← is]
              simpa [hkk] using he'
            · cases is
          · cases is
        have tx : tr D S Γ s = .set_singleton (tr D S Γ (backG tl al al.calls x)) := by
          rw [← ts]; simp [tr, trs]
        have hre := reSet_id hR (t := x) (by simpa only [back] using ix) iu
        rw [hre]
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by simp only [tr, trM, substSmt]; simp only [__smtx_typeof, ss, su], rfl⟩
        · simp only [infer, iu, ix, K.unsign, true_and, hc', ↓reduceIte]
        · simp only [tr, trM, substSmt, tx, tu]
      · have hsg' : ∀ x, substSmt σ (trM D S Γ s) ≠ .set_singleton x := fun x hx => hsg ⟨x, hx⟩
        rw [backG_set_union_plain _ hsg']
        refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by simp only [tr, trM, substSmt]; simp only [__smtx_typeof, ss, su], rfl⟩
        · simp only [infer, is, iu, K.unsign, true_and, hc', ↓reduceIte]
        · simp only [tr, trM, substSmt, ts, tu]
    · cases h
  · cases h

theorem rb_mapApply (_hR : ReadsBack tl al D S Γ) {m x : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.MapApply m x)))
    (hp : Printable tl al D S Γ σ (.MapApply m x)) (h : infer D S Γ (.MapApply m x) = some k) :
    ReadsAs al D S Γ σ (.MapApply m x) (back tl al (substSmt σ (trM D S Γ (.MapApply m x)))) k := by
  simp only [infer] at h
  split at h
  · rename_i a b a' hm hx
    split at h
    · rename_i ha; subst ha
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨im, tm, -, -, -, sm, -⟩ := ih m (by size_tac) (hp.sub m (by simp [readSubs])) _ hm
      obtain ⟨ix, tx, -, -, -, sx, -⟩ := ih x (by size_tac) (hp.sub x (by simp [readSubs])) _ hx
      simp only [back] at im tm ix tx ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun _ => by top_tac), by ty_tac, rfl⟩
      · simp only [infer, im, ix, K.unsign, ↓reduceIte]
      · simp only [tr, trM, substSmt, tm, tx]
    · cases h
  · cases h

theorem rb_mapUpdated (_hR : ReadsBack tl al D S Γ) {m x w : Expr} {k : K}
    (ih : RBBelow tl al D S Γ σ (sizeOf (Expr.MapUpdated m x w)))
    (hp : Printable tl al D S Γ σ (.MapUpdated m x w)) (h : infer D S Γ (.MapUpdated m x w) = some k) :
    ReadsAs al D S Γ σ (.MapUpdated m x w) (back tl al (substSmt σ (trM D S Γ (.MapUpdated m x w)))) k := by
  simp only [infer] at h
  split at h
  · rename_i a b a' b' hm hx hw
    split at h
    · rename_i hab
      obtain ⟨rfl, rfl⟩ := hab
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨im, tm, -, -, -, sm, -⟩ := ih m (by size_tac) (hp.sub m (by simp [readSubs])) _ hm
      obtain ⟨ix, tx, -, -, -, sx, -⟩ := ih x (by size_tac) (hp.sub x (by simp [readSubs])) _ hx
      obtain ⟨iw, tw, -, -, -, sw, -⟩ := ih w (by size_tac) (hp.sub w (by simp [readSubs])) _ hw
      simp only [back] at im tm ix tx iw tw ⊢
      simp only [tr, trM, substSmt, backG]
      refine ⟨?_, ?_, rfl, by top_tac, (fun h => by cases h), by ty_tac, rfl⟩
      · simp only [infer, im, ix, iw, K.unsign, and_self, ↓reduceIte]
      · simp only [tr, trM, substSmt, tm, tx, tw]
    · cases h
  · cases h

end Cases

section Main

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}

/-- `RBBelow`, under all the variables and substitutions that read back. -/
def RBAll (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) (n : Nat) :
    Prop :=
  ∀ Γ σ, ReadsBack tl al D S Γ → ReadSubst tl al S σ → RBBelow tl al D S Γ σ n

theorem backG_let (gl : List native_String) (s : native_String) (V B : SmtTerm) :
    backG tl al gl (.ite (.xor (.eq (markV s V) (markV s V)) (.Boolean true)) B B) =
      .Let (idOf s) (backG tl al gl V) (backG tl al gl B) := by
  simp only [markV, backG, backLets]

theorem backG_let' (gl : List native_String) (σ : List (native_String × SmtType × SmtTerm))
    (s : native_String) (V B : SmtTerm) :
    backG tl al gl (.ite (.xor (.eq (substSmt σ (markV s V)) (substSmt σ (markV s V)))
      (.Boolean true)) B B) = .Let (idOf s) (backG tl al gl (substSmt σ V)) (backG tl al gl B) := by
  simp only [markV, substSmt, backG, backLets]

theorem substSmt_markB {σ : List (native_String × SmtType × SmtTerm)} {s : native_String}
    {T : SmtType} {M B : SmtTerm} :
    substSmt ((s, T, M) :: σ) (markB s T B) =
      .ite (.xor (.eq M M) (.Boolean true)) (substSmt ((s, T, M) :: σ) B)
        (substSmt ((s, T, M) :: σ) B) := by
  simp [markB, substSmt, substConst, List.find?]

theorem rb_let (hR : ReadsBack tl al D S Γ) (hσ : ReadSubst tl al S σ) {x : Id} {v b : Expr}
    {k : K} (ih : RBAll tl al D S (sizeOf (Expr.Let x v b)))
    (hp : Printable tl al D S Γ σ (.Let x v b)) (h : infer D S Γ (.Let x v b) = some k) :
    ReadsAs al D S Γ σ (.Let x v b) (back tl al (substSmt σ (trM D S Γ (.Let x v b)))) k := by
  have hn := hp.node
  simp only [printableNode, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hn
  obtain ⟨⟨⟨⟨hkeep, hvalid⟩, hu⟩, hc⟩, hvn⟩ := hn
  have hlet := infer_sound hR.sig.data hR.fo S Γ _ k h
  simp only [infer] at h
  split at h
  · rename_i kv hkv
    split at h
    · rename_i hxc
      have hxc' := hxc
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hxc'
      have hsv := infer_sound hR.sig.data hR.fo S Γ v kv hkv
      have hty := tyE_eq hsv
      rw [hty] at hu
      have hku : kv.unsign.ty = kv.ty := K.unsign_ty kv hu
      obtain ⟨iv, tv, -, -, -, sv, -⟩ :=
        ih Γ σ hR hσ v (by simp; omega) (hp.sub v (by simp [readSubs])) kv hkv
      have hvT := tr_typeof hR.sig hsv
      have hwf : __smtx_type_wf (trT D kv.ty) = true := trT_wf hR.sig.data (HasTy.fragTy hR.sig hsv)
      -- the variable and the substitution of the body
      have hR' : ReadsBack tl al D S ((x, tyE D S Γ v) :: Γ) :=
        hR.bind (qs := [(x, tyE D S Γ v)])
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; rw [hty]; exact hu)
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hc)
          (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hvn)
      have hσ' : ReadSubst tl al S ((nm x, trT D (tyE D S Γ v),
          substSmt σ (markV (nm x) (trM D S Γ v))) :: σ) := by
        refine ⟨fun p hp' => ?_, fun p hp' s hs => ?_⟩
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · refine ⟨by simp only [markV, substSmt, backG], rfl, rfl, ?_⟩
            simp only [markV, substSmt, hty, typeof_uconst_wf hwf]
            simp [__smtx_typeof, __smtx_typeof_ite, __smtx_typeof_eq, __smtx_typeof_guard, hvalid,
              sv, hvT, native_ite, native_Teq]
          · exact hσ.reads p hp'
        · rcases List.mem_cons.mp hp' with rfl | hp'
          · exact fun e => hxc'.1 s hs (nm_inj e)
          · exact hσ.notFun p hp' s hs
      rw [← hty] at h
      obtain ⟨ib, tb, -, -, -, sb, -⟩ := ih _ _ hR' hσ' b (by simp <;> omega)
        (hp.body _ (List.mem_singleton_self _)) k h
      have hsb := infer_sound hR.sig.data hR.fo S _ b k h
      have hne : trT D kv.ty ≠ .None := fun e => absurd (e ▸ hwf) (by decide +kernel)
      have e2 : __smtx_typeof (substSmt σ (markV (nm x) (trM D S Γ v))) = trT D kv.ty := by
        simp [markV, substSmt, __smtx_typeof, __smtx_typeof_ite, __smtx_typeof_eq,
          __smtx_typeof_guard, hvalid, sv, hvT, native_ite, native_Teq]
      have e1 := sb.trans (tr_typeof hR.sig hsb)
      have hv' := (factsU hR iv).2.2.2.2
      simp only [back] at ib tb iv tv hv'
      unfold ReadsAs
      simp only [trM, hkeep, ↓reduceIte]
      rw [substSmt_cons, substSmt_markB]
      simp only [back]
      rw [backG_let', idOf_nm]
      refine ⟨?_, ?_, rfl, rfl, fun _ => rfl, ?_, by simp [noForallTop, isForall, forallOf]⟩
      · simp only [infer, iv, hxc, ↓reduceIte, hku, ← hty, ib]
      · simp only [tr, hv', hku, ← hty, tv, tb]
      · rw [tr_typeof hR.sig hlet]
        generalize substSmt σ (markV (nm x) (trM D S Γ v)) = M at e1 e2 ⊢
        generalize substSmt _ (trM D S ((x, tyE D S Γ v) :: Γ) b) = B at e1 ⊢
        simp [__smtx_typeof, __smtx_typeof_ite, __smtx_typeof_eq, __smtx_typeof_guard, e1, e2,
          hne, native_ite, native_Teq]
    · cases h
  · cases h

private theorem rb_step {n : Nat} (ih : RBAll tl al D S n) : RBAll tl al D S (n + 1) := by
  intro Γ σ hR hσ e he hp k h
  have ih' : RBBelow tl al D S Γ σ (sizeOf e) := fun e' he' => ih Γ σ hR hσ e' (by omega)
  cases e with
  | Variable x => exact rb_variable hR hσ h
  | IntegerLiteral i => exact rb_integerLiteral h
  | BooleanLiteral b => exact rb_booleanLiteral h
  | IfExpr c a b => exact rb_ifExpr hR ih' hp h
  | And es => exact rb_and hR ih' hp h
  | Or es => exact rb_or hR ih' hp h
  | Not a => exact rb_not hR ih' hp h
  | Implies a b => exact rb_implies hR ih' hp h
  | Equals a b => exact rb_equals hR ih' hp h
  | BVLiteral s w x => exact rb_bvLiteral h
  | FractionLiteral n d => exact rb_fractionLiteral h
  | Plus a b => exact rb_plus hR ih' hp h
  | Minus a b => exact rb_minus hR ih' hp h
  | Times a b => exact rb_times hR ih' hp h
  | Division a b => exact rb_division hR ih' hp h
  | Remainder a b => exact rb_remainder hR ih' hp h
  | Modulo a b => exact rb_modulo hR ih' hp h
  | BVUnsignedToSigned a => exact rb_u2s hR ih' hp h
  | BVSignedToUnsigned a => exact rb_s2u hR ih' hp h
  | UMinus a => exact rb_uMinus hR ih' hp h
  | BVNot a => exact rb_bvNot hR ih' hp h
  | BVAnd a b => exact rb_bvAnd hR ih' hp h
  | BVOr a b => exact rb_bvOr hR ih' hp h
  | BVXor a b => exact rb_bvXor hR ih' hp h
  | BVShiftLeft a b => exact rb_bvShiftLeft hR ih' hp h
  | BVAShiftRight a b => exact rb_bvAShiftRight hR ih' hp h
  | BVLShiftRight a b => exact rb_bvLShiftRight hR ih' hp h
  | BVNarrowingCast a v => exact rb_bvNarrowingCast hR ih' hp h
  | BVWideningCast a v => exact rb_bvWideningCast hR ih' hp h
  | BVToInt a => exact rb_bvToInt hR ih' hp h
  | StringLiteral cs => exact rb_stringLiteral h
  | StringConcat a b => exact rb_stringConcat hR ih' hp h
  | StringLength a => exact rb_stringLength hR ih' hp h
  | SubString a b c => exact rb_subString hR ih' hp h
  | IntToBV w s a => exact rb_intToBV hR ih' hp h
  | LessThan a b => exact rb_lessThan hR ih' hp h
  | GreaterThan a b => exact rb_greaterThan hR ih' hp h
  | LessEquals a b => exact rb_lessEquals hR ih' hp h
  | GreaterEquals a b => exact rb_greaterEquals hR ih' hp h
  | FunctionInvocation f tps args =>
    cases tps with
    | nil => exact rb_call hR hσ ih' hp h
    | cons _ _ => simp [infer] at h
  | Application f args => exact rb_application hR hσ ih' hp h
  | Assume p b => exact rb_assume hR ih' hp h
  | PropAssume p b => have := hp.node; simp [printableNode] at this
  | Let x a b => exact rb_let hR hσ (fun Γ σ hR hσ e' he' => ih Γ σ hR hσ e' (by omega)) hp h
  | ADT c tps args =>
    cases tps with
    | nil => exact rb_adt hR ih' hp h
    | cons _ _ => simp [infer] at h
  | IsConstructor a c => exact rb_isConstructor hR ih' hp h
  | ADTSelector a x => exact rb_adtSelector hR ih' hp h
  | Tuple es => exact rb_tuple hR ih' hp h
  | TupleSelect e i => exact rb_tupleSelect hR ih' hp h
  | FiniteSet es A => exact rb_finiteSet hR ih' hp h
  | SetAdd s a => exact rb_setAdd hR ih' hp h
  | ElementOfSet a s => exact rb_elementOfSet hR ih' hp h
  | SubsetOf s u => exact rb_subsetOf hR ih' hp h
  | SetUnion s u => exact rb_setUnion hR ih' hp h
  | SetIntersection s u => exact rb_setIntersection hR ih' hp h
  | SetDifference s u => exact rb_setDifference hR ih' hp h
  | MapApply m x => exact rb_mapApply hR ih' hp h
  | MapUpdated m x w => exact rb_mapUpdated hR ih' hp h
  | _ => simp [infer] at h

private theorem rb_below : ∀ n, RBAll tl al D S n
  | 0 => fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => rb_step (rb_below n)

/-- **The round trip.** An expression of the fragment that Inox prints reads back from the term
that Inox prints of it as an expression of the fragment, of its kind without signedness, which
translates to the same term. -/
theorem readsAs (hR : ReadsBack tl al D S Γ) (hσ : ReadSubst tl al S σ) {e : Expr}
    (hp : Printable tl al D S Γ σ e) {k : K} (h : infer D S Γ e = some k) :
    ReadsAs al D S Γ σ e (back tl al (substSmt σ (trM D S Γ e))) k :=
  rb_below (sizeOf e + 1) Γ σ hR hσ e (Nat.lt_succ_self _) hp k h

/-- `readsAs`, as the round trip of the printed term, outside of quantifiers. -/
theorem readBack (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e) {k : K}
    (h : infer D S Γ e = some k) :
    infer D S Γ (back tl al (trM D S Γ e)) = some k.unsign ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e := by
  have h' := readsAs hR (ReadSubst.nil tl al S) hp h
  rw [substSmt_nil] at h'
  exact ⟨h'.1, h'.2.1⟩

end Main

/-! ## Reading back quantifiers

The assumptions of the query that are universal quantifiers (`formulaCheck`) read back as the
quantifiers over the same parameters, whose bodies read back as expressions of the fragment
(`readsAs`, under the bound variables of the parameters). -/

section Quantifiers

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

theorem tysUnsigned_map {α : Type} (f : α → Ty) (hf : ∀ x, tyUnsigned (f x) = true) :
    ∀ l : List α, tysUnsigned (l.map f) = true
  | [] => rfl
  | x :: l => by simp only [List.map_cons, tysUnsigned, hf x, tysUnsigned_map f hf l, Bool.and_self]

/-- The reader gives no signed bit-vectors. -/
theorem tyUnsigned_tyOfN (tl : List native_String) : ∀ n T, tyUnsigned (tyOfN tl n T) = true
  | 0, _ => rfl
  | n + 1, T => by
    simp only [tyOfN]
    split <;> (try split) <;>
      simp only [tyUnsigned, tysUnsigned, tyUnsigned_tyOfN tl n,
        tysUnsigned_map _ (tyUnsigned_tyOfN tl n), Bool.and_self, Bool.not_false]

theorem tyUnsigned_tyOf (tl : List native_String) (T : SmtType) : tyUnsigned (tyOf tl T) = true :=
  tyUnsigned_tyOfN tl 1000 T

/-- The parameters read back from the bound variables of the parameters `ps`, whose types read
back as themselves. -/
theorem params_readBack : ∀ (ps : List Param), (∀ p ∈ paramPairs ps, tyOf tl (trT D p.2) = p.2) →
    (ptys D (paramPairs ps)).map (fun k => Param.Param (idOf k.1) (tyOf tl k.2)) = ps
  | [], _ => rfl
  | .Param x T :: ps, h => by
    have h' := params_readBack ps fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [paramPairs, ptys, List.map_cons] at h' ⊢
    rw [h', idOf_nm, h (x, T) (List.mem_cons_self ..)]

/-- The reading of the existential quantifiers of the bound variables `ks` over the negation of a
term that reads as no quantifier nor implication of one. -/
theorem backExG_exs (gl : List native_String) {b : SmtTerm}
    (hb : ∀ ps q, backG tl al gl b ≠ .Forall ps q)
    (hi : ∀ p ps q, backG tl al gl b ≠ .PropImplies p (.Forall ps q)) :
    ∀ ks : List (native_String × SmtType), backExG tl al gl (exs ks (.not b)) =
      (ks.map (fun k => Param.Param (idOf k.1) (tyOf tl k.2)), backG tl al gl b)
  | [] => by
    simp only [exs, backExG, List.map_nil]
    try (split <;> first | rfl | (exfalso; rename_i h; exact hb _ _ h) |
      (exfalso; rename_i h; exact hi _ _ _ h))
  | k :: ks => by
    simp only [exs, backExG, backExG_exs gl hb hi ks, List.map_cons]

theorem backG_not_exists (gl : List native_String) (s : native_String) (T : SmtType) (r : SmtTerm) :
    backG tl al gl (.not (.exists s T r)) =
      .Forall (.Param (idOf s) (tyOf tl T) :: (backExG tl al gl r).1) (backExG tl al gl r).2 := by
  rw [backG]

/-- What `formulaCheck` asks of a quantifier. -/
theorem formulaCheck_forall {ps : List Param} {q : Expr}
    (h : formulaCheck D S Γ (.Forall ps q) = true) :
    ps ≠ [] ∧ (∀ p ∈ paramPairs ps, ∀ s ∈ S, p.1 ≠ s.name) ∧
      infer D S (paramPairs ps ++ Γ) q = some .bool := by
  match ps, h with
  | [], h => simp [formulaCheck, paramPairs] at h
  | [.Param x T], h =>
    simp only [formulaCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at h
    refine ⟨by simp, ?_, by simpa [paramPairs] using h.2⟩
    intro p hp s hs
    simp only [paramPairs, List.mem_singleton] at hp
    subst hp
    exact h.1.1.2 s hs
  | .Param x T :: p2 :: rest, h =>
    simp only [formulaCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at h
    exact ⟨by simp, fun p hp s hs => (h.1.2 p hp).1.2 s hs, h.2⟩

/-- `formulaCheck` asks only the type of the body of a quantifier. -/
theorem formulaCheck_body {ps : List Param} {q q' : Expr}
    (h : infer D S (paramPairs ps ++ Γ) q' = infer D S (paramPairs ps ++ Γ) q) :
    formulaCheck D S Γ (.Forall ps q') = formulaCheck D S Γ (.Forall ps q) := by
  match ps, h with
  | [.Param x T], h =>
    simp only [paramPairs, List.cons_append, List.nil_append] at h
    simp only [formulaCheck, h]
  | [], h => simp only [formulaCheck, h]
  | .Param x T :: p2 :: rest, h => simp only [formulaCheck, h]

/-- The quantifier `∀ ps. q` reads back from the term that Inox prints of it as a quantifier of the
fragment over the same parameters, of a body of the fragment that translates as `q` does. -/
def QuantReads (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ps : List Param) (q : Expr) : Prop :=
  ∃ ps' q', back tl al (trM D S Γ (.Forall ps q)) = .Forall ps' q' ∧ paramPairs ps' = paramPairs ps ∧
    formulaCheck D S Γ (.Forall ps' q') = true ∧ tr D S Γ (.Forall ps' q') = tr D S Γ (.Forall ps q)

/-- What the quantifier `∀ ps. q` must be for its term to read back (`QuantReads`): its parameters
are of types that read back as themselves, named after no call nor function value of the hints, and
its body is printable under their bound variables. -/
structure PrintableQ (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ps : List Param) (q : Expr) : Prop where
  tys : ∀ p ∈ paramPairs ps, tyOf tl (trT D p.2) = p.2
  notCall : ∀ p ∈ paramPairs ps, al.calls.contains (nm p.1) = false
  notHinted : ∀ p ∈ paramPairs ps, al.vars.lookup p.1 = none
  body : Printable tl al D S (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps))) q

/-- **The round trip of the quantifiers.** -/
theorem forallReads (hR : ReadsBack tl al D S Γ) {ps : List Param} {q : Expr}
    (hq : PrintableQ tl al D S Γ ps q) (hf : formulaCheck D S Γ (.Forall ps q) = true) :
    QuantReads tl al D S Γ ps q := by
  obtain ⟨hne, hnf, hinf⟩ := formulaCheck_forall hf
  have hu : ∀ p ∈ paramPairs ps, tyUnsigned p.2 = true := fun p hp => by
    rw [← hq.tys p hp]; exact tyUnsigned_tyOf tl _
  have hR' := hR.bind hu hq.notCall hq.notHinted
  have hB : BoundOk al S (ptys D (paramPairs ps)) := by
    constructor
    · intro k hk s hs e
      simp only [ptys, List.mem_map] at hk
      obtain ⟨p, hp, rfl⟩ := hk
      exact hnf p hp s hs (nm_inj e)
    · intro k hk
      simp only [ptys, List.mem_map] at hk
      obtain ⟨p, hp, rfl⟩ := hk
      rw [idOf_nm]; exact hq.notHinted p hp
  have hr := readsAs hR' hB.readSubst hq.body hinf
  obtain ⟨hi, ht, hpe, -, -, -, hnt⟩ := hr
  generalize hb : substSmt (boundSubst (ptys D (paramPairs ps))) (trM D S (paramPairs ps ++ Γ) q) = b
    at hi ht hpe hnt
  have hb1 : ∀ ps q, backG tl al al.calls b ≠ .Forall ps q := fun ps q e => by
    simp only [back] at hnt; rw [e] at hnt; simp [noForallTop, isForall, forallOf] at hnt
  have hb2 : ∀ p ps q, backG tl al al.calls b ≠ .PropImplies p (.Forall ps q) := fun p ps q e => by
    simp only [back] at hpe; rw [e] at hpe; simp [BackHints.propE] at hpe
  have hread : back tl al (trM D S Γ (.Forall ps q)) = .Forall ps (back tl al b) := by
    obtain ⟨⟨x, T⟩, ps0, rfl⟩ : ∃ p ps0, ps = p :: ps0 := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p ps0 => exact ⟨p, ps0, rfl⟩
    simp only [trM, hb]
    simp only [paramPairs, ptys, List.map_cons, exs, back]
    rw [backG_not_exists]
    have := backExG_exs (tl := tl) (al := al) al.calls hb1 hb2 (ptys D (paramPairs ps0))
    simp only [ptys] at this
    rw [this]
    have hps := params_readBack (tl := tl) (D := D) (.Param x T :: ps0) hq.tys
    simp only [paramPairs, ptys, List.map_cons] at hps
    exact congrArg (fun ps => Expr.Forall ps (backG tl al al.calls b)) hps
  refine ⟨ps, back tl al b, hread, rfl, ?_, ?_⟩
  · rw [formulaCheck_body (hi.trans hinf.symm)]; exact hf
  · simp only [tr, ht]

end Quantifiers

end Inox.Bridge
