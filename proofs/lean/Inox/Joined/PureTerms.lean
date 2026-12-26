/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TotalOps
import all Inox.FEval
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
# Expressions whose values depend on those of their variables only

The value of an expression of `pkind` is the same with every oracle, in every program and with any
fuel (`pkind_same`), as it computes with integers, Booleans, reals, bit-vectors, characters and strings
alone.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The equality of two values of a kind doesn't depend on the oracle, the program and the fuel. -/
theorem value_eq_same {O O' : Oracle} (hO : O.SoundRest) (hO' : O'.SoundRest) {P P' : Program}
    {n n' : Int} {k : ValK} (hk : k ≠ .other) {a b : Value} (ha : k.has a) (hb : k.has b) :
    O.value_eq P n a b = O'.value_eq P' n' a b := by
  rw [hO.value_eq, hO'.value_eq]
  cases k
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rfl
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rfl
  · obtain ⟨n, d, rfl, -⟩ := ha; obtain ⟨m, e, rfl, -⟩ := hb; rfl
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rfl
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rfl
  · obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; rfl
  · exact absurd rfl hk

section
variable {O O' : Oracle} {P P' : Program} {A A' : Asm} {G G' : Graph} {n n' : Int}

mutual
/-- **An expression of `pkind` has one value** with every sound oracle, in every program and with any
fuel, where its variables have values of their kinds. -/
theorem pkind_same (hO : O.SoundRest) (hO' : O'.SoundRest) :
    ∀ (e : Expr) (kd : Id → Option ValK) (env : Env),
    (∀ z k, kd z = some k → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ k.has w) →
    (pkind kd e).isSome = true → fevalA A G O P n env e = fevalA A' G' O' P' n' env e
  | e, kd, env, hy, h => by
    obtain ⟨κ, h⟩ := Option.isSome_iff_exists.mp h
    cases e with
    | Variable z => simp only [fevalA]
    | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _ | StringLiteral _ | BVLiteral _ _ _
    | FractionLiteral _ _ => simp only [fevalA]
    | Let z v b =>
      simp only [pkind] at h
      split at h
      · next k hk =>
        obtain ⟨wv, ev, sv⟩ := pkind_eval (A := A) (G := G) (P := P) (fuel := n) hO v env kd k hy hk
        have ev' := ev
        rw [pkind_same hO hO' v kd env hy (by simp [hk])] at ev'
        simp only [fevalA, ev, ev']
        refine pkind_same hO hO' b (fun y => if y = z then some k else kd y) _ (fun y k' hy' => ?_)
          (by simp [h])
        obtain ⟨tys, vars⟩ := env
        simp only [env_bind, env_vars, lookup_var]
        by_cases hyz : y = z
        · subst hyz
          simp only [ite_true, Option.some.injEq] at hy'
          subst hy'
          exact ⟨wv, by simp, sv⟩
        · rw [ite_eq_right hyz] at hy'
          obtain ⟨w, h1, h2⟩ := hy y k' hy'
          exact ⟨w, by simpa [hyz, env_vars] using h1, h2⟩
      · cases h
    | Equals a b =>
      simp only [pkind] at h
      obtain ⟨k, ha, hb, hk⟩ := binK_spec h
      obtain ⟨wa, ea, sa⟩ := pkind_eval (A := A) (G := G) (P := P) (fuel := n) hO a env kd k hy ha
      obtain ⟨wb, eb, sb⟩ := pkind_eval (A := A) (G := G) (P := P) (fuel := n) hO b env kd k hy hb
      have ea' := ea
      have eb' := eb
      rw [pkind_same hO hO' a kd env hy (by simp [ha])] at ea'
      rw [pkind_same hO hO' b kd env hy (by simp [hb])] at eb'
      have hne : k ≠ .other := by
        intro he
        subst he
        simp [eqK] at hk
      simp only [fevalA, ea, eb, ea', eb', value_eq_same hO hO' (P := P) (P' := P') (n := n) (n' := n') hne sa sb]
    | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Implies a b | StringConcat a b
    | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [pkind] at h
      obtain ⟨ha, hb⟩ := binK_isSome h
      simp only [fevalA, feval_boolA, feval_stringA, pkind_same hO hO' a kd env hy ha,
        pkind_same hO hO' b kd env hy hb]
    | Not a | UMinus a | BVNot a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, -⟩ := h
      simp only [fevalA, feval_boolA, pkind_same hO hO' a kd env hy (by simp [hk])]
    | StringLength a | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a
    | BVNarrowingCast a _ | BVWideningCast a _ | IntToBV _ _ a =>
      have ha : (pkind kd a).isSome = true := by
        cases hk : pkind kd a <;> simp [pkind, hk] at h ⊢
      simp only [fevalA, feval_stringA, feval_intA, pkind_same hO hO' a kd env hy ha]
    | IfExpr c a b | SubString c a b =>
      have hc : (pkind kd c).isSome = true ∧ (pkind kd a).isSome = true ∧
          (pkind kd b).isSome = true := by
        cases hk : pkind kd c <;> cases hk1 : pkind kd a <;> cases hk2 : pkind kd b <;>
          simp [pkind, hk, hk1, hk2, binK] at h ⊢ <;> split at h <;> simp at h
      simp only [fevalA, feval_boolA, feval_stringA, feval_intA, pkind_same hO hO' c kd env hy hc.1,
        pkind_same hO hO' a kd env hy hc.2.1, pkind_same hO hO' b kd env hy hc.2.2]
    | And es | Or es =>
      simp only [pkind] at h
      split at h
      · next hs =>
        have := pkindL_same hO hO' es kd env hy hs
        simp only [fevalA, this.1, this.2]
      · cases h
    | _ => simp [pkind] at h
/-- `pkind_same` of each conjunct or disjunct. -/
theorem pkindL_same (hO : O.SoundRest) (hO' : O'.SoundRest) :
    ∀ (es : List Expr) (kd : Id → Option ValK) (env : Env),
    (∀ z k, kd z = some k → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ k.has w) →
    es.all (fun e => pkind kd e = some .bool) = true →
    feval_andA A G O P n env es = feval_andA A' G' O' P' n' env es ∧
      feval_orA A G O P n env es = feval_orA A' G' O' P' n' env es
  | [], _, _, _, _ => by simp [feval_andA, feval_orA]
  | e :: es, kd, env, hy, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := pkind_same hO hO' e kd env hy (by simp [h.1])
    have h2 := pkindL_same hO hO' es kd env hy h.2
    constructor
    · rw [feval_andA, feval_andA]; simp only [feval_boolA, h1, h2.1]
    · rw [feval_orA, feval_orA]; simp only [feval_boolA, h1, h2.2]
end
end

section
variable {O : Oracle} {P : Program} {A : Asm} {G : Graph} {n : Int} {qa : Question → Bool} {g : Bool}

mutual
/-- The evaluator of the semantics evaluates an expression of `pkind` as that of the proofs does. -/
theorem pkind_with : ∀ (e : Expr) (kd : Id → Option ValK) (env : Env),
    (pkind kd e).isSome = true → eval_with O qa P g n env e = fevalA A G O P n env e
  | e, kd, env, h => by
    obtain ⟨κ, h⟩ := Option.isSome_iff_exists.mp h
    cases e with
    | Variable z => simp only [fevalA, eval_with]
    | IntegerLiteral _ | BooleanLiteral _ | CharLiteral _ | StringLiteral _ | BVLiteral _ _ _
    | FractionLiteral _ _ => simp only [fevalA, eval_with]
    | Let z v b =>
      simp only [pkind] at h
      split at h
      · next k hk =>
        simp only [fevalA, eval_with, pkind_with v kd env (by simp [hk])]
        cases fevalA A G O P n env v with
        | Ok w => exact pkind_with b (fun y => if y = z then some k else kd y) _ (by simp [h])
        | _ => rfl
      · cases h
    | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b | StringConcat a b
    | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
      simp only [pkind] at h
      obtain ⟨ha, hb⟩ := binK_isSome h
      simp only [fevalA, feval_boolA, feval_stringA, eval_with, eval_bool_with, eval_string_with,
        pkind_with a kd env ha, pkind_with b kd env hb]
      first | done | rfl
    | Not a | UMinus a | BVNot a =>
      simp only [pkind, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, -⟩ := h
      simp only [fevalA, feval_boolA, eval_with, eval_bool_with, pkind_with a kd env (by simp [hk])]
      first | done | rfl
    | StringLength a | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a
    | BVNarrowingCast a _ | BVWideningCast a _ | IntToBV _ _ a =>
      have ha : (pkind kd a).isSome = true := by
        cases hk : pkind kd a <;> simp [pkind, hk] at h ⊢
      simp only [fevalA, feval_stringA, feval_intA, eval_with, eval_string_with, eval_int_with,
        pkind_with a kd env ha]
      first | done | rfl
    | IfExpr c a b | SubString c a b =>
      have hc : (pkind kd c).isSome = true ∧ (pkind kd a).isSome = true ∧
          (pkind kd b).isSome = true := by
        cases hk : pkind kd c <;> cases hk1 : pkind kd a <;> cases hk2 : pkind kd b <;>
          simp [pkind, hk, hk1, hk2, binK] at h ⊢ <;> split at h <;> simp at h
      simp only [fevalA, feval_boolA, feval_stringA, feval_intA, eval_with, eval_bool_with,
        eval_string_with, eval_int_with, pkind_with c kd env hc.1, pkind_with a kd env hc.2.1,
        pkind_with b kd env hc.2.2]
      first | done | rfl
    | And es | Or es =>
      simp only [pkind] at h
      split at h
      · next hs =>
        have := pkindL_with es kd env hs
        simp only [fevalA, eval_with, this.1, this.2]
      · cases h
    | _ => simp [pkind] at h
/-- `pkind_with` of each conjunct or disjunct. -/
theorem pkindL_with : ∀ (es : List Expr) (kd : Id → Option ValK) (env : Env),
    es.all (fun e => pkind kd e = some .bool) = true →
    eval_and_with O qa P g n env es = feval_andA A G O P n env es ∧
      eval_or_with O qa P g n env es = feval_orA A G O P n env es
  | [], _, _, _ => by simp [feval_andA, feval_orA, eval_and_with, eval_or_with]
  | e :: es, kd, env, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := pkind_with e kd env (by simp [h.1])
    have h2 := pkindL_with es kd env h.2
    constructor
    · rw [feval_andA, eval_and_with]; simp only [feval_boolA, eval_bool_with, h1, h2.1]; first | done | rfl
    · rw [feval_orA, eval_or_with]; simp only [feval_boolA, eval_bool_with, h1, h2.2]; first | done | rfl
end
end

/-- **An expression of `pkind` has a value of its kind**, the same with every sound oracle, in every
program and with any fuel, for the evaluator of the semantics and for that of the proofs. -/
theorem pkind_value {e : Expr} {kd : Id → Option ValK} {κ : ValK} {env : Env}
    (hy : ∀ z k, kd z = some k → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ k.has w)
    (h : pkind kd e = some κ) {O0 : Oracle} (h0 : O0.SoundRest) :
    ∃ w, κ.has w ∧ (∀ (O : Oracle), O.SoundRest → ∀ P g n, eval O P g n env e = .Ok w) ∧
      ∀ (O : Oracle), O.SoundRest → ∀ A G P n, fevalA A G O P n env e = .Ok w := by
  let P0 : Program := .Program [] [] [] [] .NoFunctionEquality .TotalFunctions
  let A0 : Asm := ⟨fun _ _ _ => none, fun _ _ => none⟩
  obtain ⟨w, hw, hk⟩ := pkind_eval (A := A0) (G := noGraph) (P := P0) (fuel := 0) h0 e env kd κ hy h
  have key : ∀ (O : Oracle), O.SoundRest → ∀ A G P n, fevalA A G O P n env e = .Ok w :=
    fun O hO A G P n => by
      rw [← hw]
      exact pkind_same hO h0 e kd env hy (by simp [h])
  refine ⟨w, hk, fun O hO P g n => ?_, key⟩
  rw [← eval_with_answer, pkind_with (A := A0) (G := noGraph) e kd env (by simp [h])]
  exact key O hO _ _ _ _

end Inox.Joined
