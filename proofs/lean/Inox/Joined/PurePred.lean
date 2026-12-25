/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Typing
public import Inox.Input
public import Inox.Data
public import Inox.Founded
public import Inox.Joined.TotalOps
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
# Predicates on a value, whatever its type

A predicate of `Inox.Typing.PureExpr` is on one variable, and computes with integers, Booleans,
reals, bit-vectors and characters only. Values of the other types, such as datatypes, sets, maps
and tuples, only pass through it (`Inert`): an operation on them gets stuck. So where it has a
value, it has the same one on any two values that are the same or both of these types (`Alike`),
as a value of the query and that of the input it is lowered from are, in any two programs
(`eval_pure_alike`).

The values of a type are of its kind (`valKOf_has`), for the predicates that have a value on each
value of it (`Inox.Joined.pkind`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Typing (PureExpr ScalarV scalarOut)

variable {O : Oracle}

/-- A value that the operations of predicates get stuck on: a tuple, datatype, set, bag, map or
closure. -/
def Inert : Value → Prop
  | .TupleV _ | .ADTV _ _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ClosureV _ _ _ => True
  | _ => False

/-- The values `v` and `v'` are the same to a predicate: they are equal, or both are of
`Inert`. -/
def Alike (v v' : Value) : Prop := v = v' ∨ (Inert v ∧ Inert v')

theorem Alike.symm {v v' : Value} : Alike v v' → Alike v' v
  | .inl h => .inl h.symm
  | .inr h => .inr h.symm

theorem np_of_alike {v v' : Value} (h : Alike v v') (hn : ∀ a e, v' ≠ .PropV a e) :
    ∀ a e, v ≠ .PropV a e := by
  rintro a e rfl
  rcases h with h | h
  · exact hn a e h.symm
  · exact h.1.elim

theorem Alike.bool {b : Bool} {v : Value} (h : Alike (.BoolV b) v) : v = .BoolV b := by
  rcases h with h | h
  · exact h.symm
  · exact h.1.elim

theorem inert_not_scalar {v : Value} (h : Inert v) : ¬ ScalarV v := by
  cases v <;> simp_all [Inert, ScalarV]

/-- The values of an operation that gets stuck on values of `Inert` are those of `Alike` ones. -/
theorem op_alike {β : Type} {f : Value → Value → Result β}
    (hf : ∀ a b, Inert a ∨ Inert b → ∀ w, f a b ≠ .Ok w) {a a' b b' : Value} (ha : Alike a a')
    (hb : Alike b b') {w : β} (h : f a b = .Ok w) : f a' b' = .Ok w := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact h
    · exact absurd h (hf _ _ (.inr hb.1) _)
  · exact absurd h (hf _ _ (.inl ha.1) _)

theorem plus_inert (a b : Value) (h : Inert a ∨ Inert b) (w : Value) : arith_plus a b ≠ .Ok w := by
  cases a <;> cases b <;> simp_all [Inert, arith_plus]
theorem minus_inert (a b : Value) (h : Inert a ∨ Inert b) (w : Value) : arith_minus a b ≠ .Ok w := by
  cases a <;> cases b <;> simp_all [Inert, arith_minus]
theorem times_inert (a b : Value) (h : Inert a ∨ Inert b) (w : Value) : arith_times a b ≠ .Ok w := by
  cases a <;> cases b <;> simp_all [Inert, arith_times]
theorem lt_inert (a b : Value) (h : Inert a ∨ Inert b) (w : Bool) : arith_lt a b ≠ .Ok w := by
  cases a <;> cases b <;> simp_all [Inert, arith_lt]
theorem le_inert (a b : Value) (h : Inert a ∨ Inert b) (w : Bool) : arith_le a b ≠ .Ok w := by
  cases a <;> cases b <;> simp_all [Inert, arith_le, arith_lt]

theorem value_eq_inert (hO : O.Sound) {P : Program} {fuel : Int} {a b : Value}
    (h : Inert a ∧ ScalarV b ∨ ScalarV a ∧ Inert b) (w : Bool) : O.value_eq P fuel a b ≠ .Ok w := by
  rw [hO.value_eq]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases a <;> cases b <;>
    simp_all [Inert, ScalarV]

theorem eval_bool_ok {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool} :
    eval_bool O Q true fuel env e = .Ok b ↔ eval O Q true fuel env e = .Ok (.BoolV b) := by
  rw [eval_bool]
  cases eval O Q true fuel env e with
  | Ok v => cases v <;> simp
  | _ => simp

/-- A predicate that has a value has it too, or both have one of `Inert`, on values that are
`Alike`, in any program, whatever the other variables. -/
theorem eval_pure_alike (hO : O.Sound) {Q Q' : Program} {x : Id} {v v' : Value} {p : Expr}
    (h : PureExpr x p) (hv : Alike v v') {fuel : Int} {t t' : List TypeBinding}
    {vs vs' : List Binding} {w : Value}
    (hw : eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok w) :
    ∃ w', eval O Q' true fuel (.Env t' (.Binding x v' :: vs')) p = .Ok w' ∧ Alike w w' := by
  induction h generalizing w with
  | var =>
    simp only [eval, env_vars, lookup_var, dite_true, Result.Ok.injEq] at hw ⊢
    subst hw
    exact ⟨_, rfl, hv⟩
  | int n | bool b =>
    simp only [eval, Result.Ok.injEq] at hw ⊢
    exact ⟨_, rfl, .inl hw.symm⟩
  | plus _ _ iha ihb | minus _ _ iha ihb | times _ _ iha ihb | lt _ _ iha ihb | gt _ _ iha ihb
  | le _ _ iha ihb | ge _ _ iha ihb =>
    simp only [eval] at hw ⊢
    split at hw
    · next wa hwa =>
      split at hw
      · next wb hwb =>
        obtain ⟨wa', ha, sa⟩ := iha hwa
        obtain ⟨wb', hb, sb⟩ := ihb hwb
        rw [ha, hb]
        refine ⟨w, ?_, .inl rfl⟩
        first
        | exact op_alike plus_inert sa sb hw
        | exact op_alike minus_inert sa sb hw
        | exact op_alike times_inert sa sb hw
        | (simp only
           split at hw
           · next r hr =>
             first
             | rw [op_alike lt_inert sa sb hr]
             | rw [op_alike lt_inert sb sa hr]
             | rw [op_alike le_inert sa sb hr]
             | rw [op_alike le_inert sb sa hr]
             exact hw
           · cases hw
           · cases hw)
      · cases hw
      · cases hw
    · cases hw
    · cases hw
  | not _ iha =>
    simp only [eval] at hw ⊢
    split at hw
    · next b hb =>
      obtain ⟨wa', ha, sa⟩ := iha (eval_bool_ok.mp hb)
      rw [eval_bool_ok.mpr (sa.bool ▸ ha)]
      exact ⟨w, hw, .inl rfl⟩
    · cases hw
    · cases hw
  | implies _ _ iha ihb =>
    simp only [eval] at hw ⊢
    split at hw
    · next b hb =>
      obtain ⟨wa', ha, sa⟩ := iha (eval_bool_ok.mp hb)
      rw [eval_bool_ok.mpr (sa.bool ▸ ha)]
      cases b
      · exact ⟨w, by simpa using hw, .inl rfl⟩
      · simp only [dite_true] at hw ⊢
        split at hw
        · next c hc =>
          obtain ⟨wb', hb', sb⟩ := ihb (eval_bool_ok.mp hc)
          rw [eval_bool_ok.mpr (sb.bool ▸ hb')]
          exact ⟨w, hw, .inl rfl⟩
        · cases hw
        · cases hw
    · cases hw
    · cases hw
  | assume _ _ iha ihb =>
    simp only [eval] at hw ⊢
    split at hw
    · next b hb =>
      obtain ⟨wa', ha, sa⟩ := iha (eval_bool_ok.mp hb)
      rw [eval_bool_ok.mpr (sa.bool ▸ ha)]
      cases b
      · simp at hw
      · simp only [dite_true] at hw ⊢
        exact ihb hw
    · cases hw
    · cases hw
  | @eq a b _ _ hs iha ihb =>
    simp only [eval] at hw ⊢
    split at hw
    · next wa hwa =>
      split at hw
      · next wb hwb =>
        obtain ⟨wa', ha, sa⟩ := iha hwa
        obtain ⟨wb', hb, sb⟩ := ihb hwb
        rw [ha, hb]
        refine ⟨w, ?_, .inl rfl⟩
        have hsc : ScalarV wa ∨ ScalarV wb := by
          rcases hs with hs | hs
          · exact .inl (Inox.Typing.eval_scalarOut hs hwa)
          · exact .inr (Inox.Typing.eval_scalarOut hs hwb)
        simp only
        split at hw
        · next r hr =>
          have hwa' : wa = wa' := by
            rcases sa with h | h
            · exact h
            · rcases hsc with hc | hc
              · exact absurd hc (inert_not_scalar h.1)
              · exact absurd hr (value_eq_inert hO (.inl ⟨h.1, hc⟩) _)
          have hwb' : wb = wb' := by
            rcases sb with h | h
            · exact h
            · rcases hsc with hc | hc
              · exact absurd hr (value_eq_inert hO (.inr ⟨hc, h.1⟩) _)
              · exact absurd hc (inert_not_scalar h.1)
          subst hwa' hwb'
          rw [← Inox.Typing.value_eq_scalar hO (P := Q) hsc, hr]
          exact hw
        · cases hw
        · cases hw
      · cases hw
      · cases hw
    · cases hw
    · cases hw

/-- A predicate that holds of a value holds of one that is `Alike`, in any program. -/
theorem eval_pure_alike_true (hO : O.Sound) {Q Q' : Program} {x : Id} {v v' : Value} {p : Expr}
    (h : PureExpr x p) (hv : Alike v v') {fuel : Int} {t t' : List TypeBinding}
    {vs vs' : List Binding} {b : Bool}
    (hw : eval O Q true fuel (.Env t (.Binding x v :: vs)) p = .Ok (.BoolV b)) :
    eval O Q' true fuel (.Env t' (.Binding x v' :: vs')) p = .Ok (.BoolV b) := by
  obtain ⟨w', h', s⟩ := eval_pure_alike hO (Q' := Q') (t' := t') (vs' := vs') h hv hw
  rwa [s.bool] at h'

/-! ## The kinds of the values of a type -/

/-- The values of a type are of its kind. -/
theorem valKOf_has (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {v : Value} :
    ∀ {T : Ty}, O.has_type P E v T = true → (valKOf T).has v
  | .RefinementType _ T _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact valKOf_has (E := E) (T := T) hO hTW h.1
  | .IntegerType, h | .BooleanType, h | .CharType, h | .StringType, h | .BVType _ _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    simp_all [valKOf, ValK.has]
  | .RealType, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    exact ⟨_, _, rfl, by omega⟩
  | .UnitType, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .TypeParameter _, _ | .ADTType _ _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _
  | .MapType _ _, _ | .FunctionType _ _, _ | .PiType _ _, _ | .SigmaType _ _, _ => trivial

/-- A type other than those of suspended propositions, and other than a type parameter unless `b`,
possibly refined. -/
def npTy (b : Bool) : Ty → Bool
  | .PropType => false
  | .TypeParameter _ => b
  | .RefinementType _ T _ => npTy b T
  | _ => true

/-- No value of a type of `npTy` is a suspended proposition, where its type parameters are not
bound if it is one. -/
theorem np_of_has_type (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {b : Bool} {E : Env}
    (hE : b = true → env_types E = []) {v : Value} :
    ∀ {T : Ty}, npTy b T = true → O.has_type P E v T = true → ∀ a e, v ≠ .PropV a e
  | .RefinementType _ T _, hn, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact np_of_has_type (E := E) (v := v) hO hTW hE (T := T) (by simpa only [npTy] using hn) h.1
  | .TypeParameter x, hn, h => by
    rintro a e rfl
    have hE := hE hn
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    rw [hE] at h
    simp [lookup_type] at h
  | .PropType, hn, _ => by simp [npTy] at hn
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .ADTType _ _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType _ _, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    rintro a e rfl
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp at h

end Inox.Joined
