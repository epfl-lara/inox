/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.Reached.Fields
import Inox.QuantSubst
import Inox.TypingClass

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The models of a solution -/

/-! ## Ground terms -/

theorem spine_snoc (a : SmtTerm) : ∀ (as : List SmtTerm) (f : SmtTerm),
    spine f (as ++ [a]) = .Apply (spine f as) a
  | [], _ => rfl
  | b :: bs, f => by simp only [List.cons_append, spine]; exact spine_snoc a bs _

theorem spine_ctorHead (t : SmtTerm) {s : SmtEval.native_String} {dd : SmtDatatypeDecl}
    {i : SmtEval.native_Nat} (h : ctorHead t = some (s, dd, i)) :
    t = spine (.DtCons s dd i) (smtArgs t) := by
  cases t
  case DtCons =>
    simp only [ctorHead, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  case Apply f a =>
    simp only [ctorHead] at h
    rw [smtArgs, spine_snoc, ← spine_ctorHead f h]
  all_goals simp [ctorHead] at h
termination_by structural t

/-- The type that a sort of the type of the parameter of a quantifier gives back is that type: no
sort gives back a bit vector or a tuple. -/
theorem tyOfD_binder {D : List Data} {S : List Sig} {x : Id} {T A : Ty} (hD : DataOk D)
    (hB : QBinder D S x T) (hA : tyOfD D (trT D T) = some A) : A = T := by
  rcases hB.data with (rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩) | hq | hm | _
  · simp [trT, tyOfD] at hA; exact hA.symm
  · simp [trT, tyOfD] at hA; exact hA.symm
  · simp [trT, tyOfD] at hA
  · simp [trT, tyOfD] at hA
  · have hT := hB.ty
    cases T
    case TupleType Ts =>
      obtain ⟨_, d, _, hd, hts, htT⟩ := fragTy_tuple hT
      rw [htT] at hA
      simp only [tyOfD] at hA
      obtain ⟨d', hf, h⟩ := Option.bind_eq_some_iff.mp hA
      have hd' := List.mem_of_find?_eq_some hf
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      have hnm := nm_inj this
      have : d' = d := by
        have h1 := findData_of_mem hD.nodup hd'
        rw [hnm, findData_of_mem hD.nodup hd] at h1
        exact (Option.some.inj h1).symm
      subst this
      rw [(tupSorts_spec hts).1] at h
      cases h
    case ADTType a targs =>
      simp only [qTopN, List.isEmpty_iff, Bool.and_eq_true] at hsd
      obtain rfl := hsd.1.1
      simp only [FragTy] at hT
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hT
      obtain ⟨_, rfl⟩ := findData_spec hd
      simp only [trT, hd, tyOfD] at hA
      obtain ⟨d', hf, h⟩ := Option.bind_eq_some_iff.mp hA
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      split at h
      · cases h
      · cases h; rw [nm_inj this]
    all_goals first | (simp [trT, tyOfD] at hA; exact hA.symm) | (simp [trT, tyOfD] at hA; done) | (simp [qTopN] at hsd)
  · simp [trT, tyOfD] at hA
  · simp [trT, tyOfD] at hA
  · simp [trT, tyOfD] at hA

mutual
theorem peval_sound {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (e : Expr) {v : Value}
    (h : peval y w e = some v) : eval O P true fuel env e = .Ok v := by
  cases e
  case IntegerLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval]
  case BooleanLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval]
  case Variable x =>
    simp only [peval] at h
    split at h
    · next hx => subst hx; cases h; rw [eval]; exact hy
    · cases h
  case LessThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case GreaterThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case LessEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case GreaterEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case Not a =>
    simp only [peval] at h
    split at h
    · next b ha =>
      cases h
      rw [eval, Semantics.eval_bool, peval_sound hO hy a ha]
    · cases h
  case Plus a b | Minus a b | Times a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [arith_plus, arith_minus, arith_times]
    · cases h
  case Equals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      simp [hO.value_eq]
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hO hy a ha, peval_sound hO hy b hb]
      cases m <;> cases k <;> simp [hO.value_eq]
    · cases h
  case Implies a b =>
    simp only [peval] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval, Semantics.eval_bool, Semantics.eval_bool, peval_sound hO hy a ha, peval_sound hO hy b hb]
      cases c <;> simp
    · cases h
  case And es =>
    simp only [peval] at h
    rw [eval]
    exact pevalAnd_sound hO hy es h
  case Or es =>
    simp only [peval] at h
    rw [eval]
    exact pevalOr_sound hO hy es h
  case IfExpr c a b =>
    simp only [peval] at h
    split at h
    · next hc => rw [eval, Semantics.eval_bool, peval_sound hO hy c hc]; simpa using peval_sound hO hy a h
    · next hc => rw [eval, Semantics.eval_bool, peval_sound hO hy c hc]; simpa using peval_sound hO hy b h
    · cases h
  case Assume c a =>
    simp only [peval] at h
    split at h
    · next hc => rw [eval, Semantics.eval_bool, peval_sound hO hy c hc]; simpa using peval_sound hO hy a h
    · cases h
  all_goals simp [peval] at h
termination_by structural e

theorem pevalAnd_sound {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr) {v : Value}
    (h : pevalAndV y w es = some v) : eval_and O P true fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalAndV, Option.some.injEq] at h; subst h; rw [eval_and]
  | cons e es =>
    simp only [pevalAndV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval_and, Semantics.eval_bool, peval_sound hO hy e ha]
      cases c
      · simp
      · simpa using pevalAnd_sound hO hy es hb
    · cases h
termination_by structural es

theorem pevalOr_sound {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr) {v : Value}
    (h : pevalOrV y w es = some v) : eval_or O P true fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalOrV, Option.some.injEq] at h; subst h; rw [eval_or]
  | cons e es =>
    simp only [pevalOrV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval_or, Semantics.eval_bool, peval_sound hO hy e ha]
      cases c
      · simpa using pevalOr_sound hO hy es hb
      · simp
    · cases h
termination_by structural es
end

mutual
theorem peval_with_sound {O : Oracle} {qa : Question → Bool} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (e : Expr) {v : Value}
    (h : peval y w e = some v) : eval_with O qa P true fuel env e = .Ok v := by
  cases e
  case IntegerLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval_with]
  case BooleanLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval_with]
  case Variable x =>
    simp only [peval] at h
    split at h
    · next hx => subst hx; cases h; rw [eval_with]; exact hy
    · cases h
  case LessThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case GreaterThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case LessEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case GreaterEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case Not a =>
    simp only [peval] at h
    split at h
    · next b ha =>
      cases h
      rw [eval_with, Semantics.eval_bool_with, peval_with_sound hO hy a ha]
    · cases h
  case Plus a b | Minus a b | Times a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [arith_plus, arith_minus, arith_times]
    · cases h
  case Equals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      simp [hO.value_eq]
    · next m k ha hb =>
      cases h
      rw [eval_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      cases m <;> cases k <;> simp [hO.value_eq]
    · cases h
  case Implies a b =>
    simp only [peval] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval_with, Semantics.eval_bool_with, Semantics.eval_bool_with, peval_with_sound hO hy a ha, peval_with_sound hO hy b hb]
      cases c <;> simp
    · cases h
  case And es =>
    simp only [peval] at h
    rw [eval_with]
    exact pevalAnd_with_sound hO hy es h
  case Or es =>
    simp only [peval] at h
    rw [eval_with]
    exact pevalOr_with_sound hO hy es h
  case IfExpr c a b =>
    simp only [peval] at h
    split at h
    · next hc => rw [eval_with, Semantics.eval_bool_with, peval_with_sound hO hy c hc]; simpa using peval_with_sound hO hy a h
    · next hc => rw [eval_with, Semantics.eval_bool_with, peval_with_sound hO hy c hc]; simpa using peval_with_sound hO hy b h
    · cases h
  case Assume c a =>
    simp only [peval] at h
    split at h
    · next hc => rw [eval_with, Semantics.eval_bool_with, peval_with_sound hO hy c hc]; simpa using peval_with_sound hO hy a h
    · cases h
  all_goals simp [peval] at h
termination_by structural e

theorem pevalAnd_with_sound {O : Oracle} {qa : Question → Bool} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr) {v : Value}
    (h : pevalAndV y w es = some v) : eval_and_with O qa P true fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalAndV, Option.some.injEq] at h; subst h; rw [eval_and_with]
  | cons e es =>
    simp only [pevalAndV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval_and_with, Semantics.eval_bool_with, peval_with_sound hO hy e ha]
      cases c
      · simp
      · simpa using pevalAnd_with_sound hO hy es hb
    · cases h
termination_by structural es

theorem pevalOr_with_sound {O : Oracle} {qa : Question → Bool} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr) {v : Value}
    (h : pevalOrV y w es = some v) : eval_or_with O qa P true fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalOrV, Option.some.injEq] at h; subst h; rw [eval_or_with]
  | cons e es =>
    simp only [pevalOrV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [eval_or_with, Semantics.eval_bool_with, peval_with_sound hO hy e ha]
      cases c
      · simpa using pevalOr_with_sound hO hy es hb
      · simp
    · cases h
termination_by structural es
end

mutual
theorem fpeval_sound {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {y : Id} {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (e : Expr) {v : Value}
    (h : peval y w e = some v) : fevalA A G O P fuel env e = .Ok v := by
  cases e
  case IntegerLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [fevalA]
  case BooleanLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [fevalA]
  case Variable x =>
    simp only [peval] at h
    split at h
    · next hx => subst hx; cases h; rw [fevalA]; exact hy
    · cases h
  case LessThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case GreaterThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [arith_lt]
    · cases h
  case LessEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case GreaterEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case Not a =>
    simp only [peval] at h
    split at h
    · next b ha =>
      cases h
      rw [fevalA, feval_boolA, fpeval_sound hO hy a ha]
    · cases h
  case Plus a b | Minus a b | Times a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [arith_plus, arith_minus, arith_times]
    · cases h
  case Equals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      simp [hO.value_eq]
    · next m k ha hb =>
      cases h
      rw [fevalA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      cases m <;> cases k <;> simp [hO.value_eq]
    · cases h
  case Implies a b =>
    simp only [peval] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [fevalA, feval_boolA, feval_boolA, fpeval_sound hO hy a ha, fpeval_sound hO hy b hb]
      cases c <;> simp
    · cases h
  case And es =>
    simp only [peval] at h
    rw [fevalA]
    exact fpevalAnd_sound hO hy es h
  case Or es =>
    simp only [peval] at h
    rw [fevalA]
    exact fpevalOr_sound hO hy es h
  case IfExpr c a b =>
    simp only [peval] at h
    split at h
    · next hc => rw [fevalA, feval_boolA, fpeval_sound hO hy c hc]; simpa using fpeval_sound hO hy a h
    · next hc => rw [fevalA, feval_boolA, fpeval_sound hO hy c hc]; simpa using fpeval_sound hO hy b h
    · cases h
  case Assume c a =>
    simp only [peval] at h
    split at h
    · next hc => rw [fevalA, feval_boolA, fpeval_sound hO hy c hc]; simpa using fpeval_sound hO hy a h
    · cases h
  all_goals simp [peval] at h
termination_by structural e

theorem fpevalAnd_sound {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {y : Id} {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr)
    {v : Value} (h : pevalAndV y w es = some v) : feval_andA A G O P fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalAndV, Option.some.injEq] at h; subst h; rw [feval_andA]
  | cons e es =>
    simp only [pevalAndV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [feval_andA, feval_boolA, fpeval_sound hO hy e ha]
      cases c
      · simp
      · simpa using fpevalAnd_sound hO hy es hb
    · cases h
termination_by structural es

theorem fpevalOr_sound {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {y : Id} {w : Value} (hy : lookup_var (env_vars env) y = .Ok w) (es : List Expr)
    {v : Value} (h : pevalOrV y w es = some v) : feval_orA A G O P fuel env es = .Ok v := by
  cases es with
  | nil => simp only [pevalOrV, Option.some.injEq] at h; subst h; rw [feval_orA]
  | cons e es =>
    simp only [pevalOrV] at h
    split at h
    · next c d ha hb =>
      cases h
      rw [feval_orA, feval_boolA, fpeval_sound hO hy e ha]
      cases c
      · simpa using fpevalOr_sound hO hy es hb
      · simp
    · cases h
termination_by structural es
end

open Classical in
theorem has_type_refOk {O : Oracle} (hO : O.Sound) {P : Program} {R : List Refinement}
    {c f : Id} {v : Value} (h : refOk R c f v = true) (env : Env) (T : Ty)
    (hv : O.Det (.has_type P env v T) true) :
    O.Det (.has_type P env v (refineTy R c f T)) true := by
  unfold refOk at h
  unfold refineTy
  split
  · next y q hf =>
    rw [hf] at h
    simp only at h
    split at h
    · next hpe =>
      have hev : eval O P true 0 (env_bind env y v) q = .Ok (.BoolV true) := by
        cases env
        exact peval_sound hO (by simp [env_bind, env_vars, lookup_var]) q hpe
      have hh : O.Det (.holds P (env_bind env y v) q) true := Oracle.Det.step fun qa _ => by
        simp only [Oracle.rhsWith]
        have hev' : eval_with O qa P true 0 (env_bind env y v) q = .Ok (.BoolV true) := by
          cases env
          exact peval_with_sound hO (by simp [env_bind, env_vars, lookup_var]) q hpe
        exact decide_eq_true ⟨0, .BoolV true, by simp [hev', value_holds_with]⟩
      exact Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hh, Bool.and_self]
    · cases h
  · exact hv

section Ground
variable {O : Oracle} {D : List Data} {R : List Refinement}

theorem groundVs_spec (hD : DataOk D) (M : SmtModel) {n : Nat}
    (ih : ∀ t T v, groundV D R n t T = some v →
      __smtx_model_eval M t = trV D v ∧ HasV D v T) :
    ∀ {c : Id} {ts : List SmtTerm} {fs : List (Id × Ty)} {vs : List Value},
      groundVs D R n c ts fs = some vs →
        ts.map (__smtx_model_eval M) = vs.map (trV D) ∧
          List.Forall₂ (HasV D) vs (fs.map Prod.snd)
  | _, [], [], vs, h => by
    unfold groundVs at h; cases h; exact ⟨rfl, .nil⟩
  | _, [], _ :: _, _, h => by unfold groundVs at h; cases h
  | _, _ :: _, [], _, h => by unfold groundVs at h; cases h
  | c, t :: ts, f :: fs, vs, h => by
    unfold groundVs at h
    split at h
    · next v vs' hv hvs =>
      split at h
      · cases h
        obtain ⟨h1, h2⟩ := ih _ _ _ hv
        obtain ⟨h3, h4⟩ := groundVs_spec hD M ih hvs
        exact ⟨by simp [h1, h3], .cons h2 h4⟩
      · cases h
    · cases h

/-- A ground term has the value of `groundV`, of its type. -/
theorem groundV_spec (hD : DataOk D) (M : SmtModel) : ∀ (n : Nat) (t : SmtTerm) (T : Ty)
    (v : Value), groundV D R n t T = some v → __smtx_model_eval M t = trV D v ∧ HasV D v T
  | 0, _, _, _, h => by simp [groundV] at h
  | n + 1, t, T, v, h => by
    unfold groundV at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, trivial⟩
      · cases h
    · split at h
      · cases h; exact ⟨rfl, trivial⟩
      · cases h
    · next a =>
      split at h
      · next s dd i d hh hd =>
        split at h
        · next hsd =>
          obtain ⟨hs, rfl⟩ := hsd
          split at h
          · next c fs hci =>
            obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hdm, rfl⟩ := findData_spec hd
            have hfc := findCtor_of hD hdm hci
            obtain ⟨h1, h2⟩ := groundVs_spec hD M (groundV_spec hD M n) hvs
            refine ⟨?_, hasV_adt hfc h2⟩
            subst hs
            rw [spine_ctorHead t hh, eval_spine M _ _ rfl]
            simp only [trV, hfc, trVs_eq]
            rw [h1]
            apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
            intro w hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            clear h1 hvs h hw
            generalize fs.map Prod.snd = Ts at h2
            induction h2 with
            | nil => cases hu
            | cons hx _ ihh =>
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact trV_ne hD hx
              · exact ihh hu'
          · cases h
        · cases h
      · cases h
    · cases h

theorem groundVs_types (hO : O.Sound) (hD : DataOk D) {P : Program} {n : Nat}
    (ih : ∀ t T v env, groundV D R n t T = some v → O.Det (.has_type P env v T) true) :
    ∀ {c : Id} {ts : List SmtTerm} {fs : List (Id × Ty)} {vs : List Value} (env : Env),
      groundVs D R n c ts fs = some vs →
        O.Det (.params_have_types P env vs (refineParams R c fs)) true
  | _, [], [], vs, _, h => by
    unfold groundVs at h; cases h; simp only [refineParams, List.map_nil]
    exact Oracle.Det.leaf fun _ _ => rfl
  | _, [], _ :: _, _, _, h => by unfold groundVs at h; cases h
  | _, _ :: _, [], _, _, h => by unfold groundVs at h; cases h
  | c, t :: ts, f :: fs, vs, env, h => by
    unfold groundVs at h
    split at h
    · next v vs' hv hvs =>
      split at h
      · next hu =>
        cases h
        simp only [refineParams, List.map_cons] at *
        have h1 := has_type_refOk hO hu env _ (ih _ _ _ env hv)
        have h2 := groundVs_types hO hD ih (env_bind env f.1 v) hvs
        exact Oracle.Det.step fun qa hqa => by
          simp only [refineParams] at h2
          simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, Bool.and_self]
      · cases h
    · cases h

/-- The value of a ground term is of its type in the program with the refinements `R`. -/
theorem groundV_det (hO : O.Sound) (hD : DataOk D) (eqs : List Equation)
    (extra : List FunDef) : ∀ (n : Nat) (t : SmtTerm) (T : Ty) (v : Value) (env : Env),
      groundV D R n t T = some v → O.Det (.has_type (programWithR D R eqs extra fe) env v T) true
  | 0, _, _, _, _, h => by simp [groundV] at h
  | n + 1, t, T, v, env, h => by
    unfold groundV at h
    split at h
    · split at h
      · cases h; exact Oracle.Det.leaf fun _ _ => rfl
      · cases h
    · split at h
      · cases h; exact Oracle.Det.leaf fun _ _ => rfl
      · cases h
    · next a =>
      split at h
      · next s dd i d hh hd =>
        split at h
        · split at h
          · next c fs hci =>
            obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hdm, rfl⟩ := findData_spec hd
            have hfc := findCtor_of hD hdm hci
            refine Oracle.Det.step fun qa hqa => ?_
            simp only [Oracle.rhsWith, programWithR]
            rw [lookup_ctor_ofR R hfc, lookup_sort_of hdm]
            simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all]
            exact hqa _ _ (groundVs_types hO hD (groundV_det hO hD eqs extra n) _ hvs)
          · cases h
        · cases h
      · cases h
    · cases h

theorem groundV_has_type (hO : O.Sound) (hD : DataOk D) (eqs : List Equation)
    (extra : List FunDef) (n : Nat) (t : SmtTerm) (T : Ty) (v : Value) (env : Env)
    (h : groundV D R n t T = some v) :
    O.has_type (programWithR D R eqs extra fe) env v T = true :=
  hO.det (groundV_det hO hD eqs extra n t T v env h)

end Ground

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- What the guard `g` of a universal quantifier over `x` of type `T` asks: it has a Boolean value
at each value of `T`, and where it is true, a value of the same SMT value is one that the
program gives the type `T`, such as where `g` is the call of the typing function of a refined
type. -/
structure GuardOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env) (x : Id)
    (T : Ty) (g : Expr) : Prop where
  total : ∀ u, HasV D u T →
    ∃ n bb, feval G O P n (.Env (env_types env) (.Binding x u :: env_vars env)) g = .Ok (.BoolV bb)
  typed : ∀ u n, HasV D u T →
    feval G O P n (.Env (env_types env) (.Binding x u :: env_vars env)) g = .Ok (.BoolV true) →
    ∃ v, trV D v = trV D u ∧ HasV D v T ∧ ∀ env', O.has_type P env' v T = true

/-- The body `b` of a universal quantifier over `x` of type `T` is guarded by a guard of
`GuardOk`. -/
def QGuarded (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env) (x : Id)
    (T : Ty) (b : Expr) : Prop :=
  ∃ g b', b = .Implies g b' ∧ GuardOk G O P D env x T g

/-- The calls of the symbols of `gs` of one parameter are guards of `GuardOk` of the type of their
parameter: what `allBodies` takes of the typing symbols that guard quantifiers. -/
def GuardsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (env : Env)
    (gs : List Id) : Prop :=
  ∀ s ∈ S, gs.contains s.name = true → ∀ y A, s.params = [(y, A)] → ∀ x,
    GuardOk G O P D env x A (.FunctionInvocation s.name [] [.Variable x])

theorem guardsOk_nil {env : Env} : GuardsOk G O P D S env [] := fun _ _ h => by simp at h

/-- `GuardsOk` holds of fewer symbols. -/
theorem guardsOk_mono {env : Env} {gs gs' : List Id} (h : GuardsOk G O P D S env gs)
    (hs : ∀ g ∈ gs', g ∈ gs) : GuardsOk G O P D S env gs' := fun s hs' hc =>
  h s hs' (List.contains_iff_mem.mpr (hs _ (List.contains_iff_mem.mp hc)))

/-- What the check is about: a well-formed model where the calls and the variables of the query
agree, the base clauses are expressions of the query that have values, the definitions and the
known literals hold, and an activation literal holds only if one of its blockers does. -/
structure Ctx (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (p : Paths) (M : SmtModel) : Prop where
  wf : model_wf M
  calls : ∀ m, CallsOk G O P D S m M
  vars : VarsOk D Γ env M
  base : ∀ t ∈ p.base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
    ∃ n v, feval G O P n env q = .Ok v
  defs : ∀ d ∈ p.defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true
  enab : ∀ q ∈ p.enab, q.2 ≠ [] → __smtx_model_eval M q.1 = SmtValue.Boolean true →
    ∃ b ∈ q.2, __smtx_model_eval M b = SmtValue.Boolean true
  known : KSound M p.K0
  eqs : ∀ e ∈ p.eqs, ∃ s ∈ S, EqFor G P D S s e
  alls : ∀ a ∈ p.alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
    (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
    HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true

/-- What a true constant makes true: its definition, or its only blocker. -/
theorem Ctx.close {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) : ∀ d ∈ p.defs ++ p.ones,
      __smtx_model_eval M d.1 = SmtValue.Boolean true →
      __smtx_model_eval M d.2 = SmtValue.Boolean true := by
  intro d hd h1
  rcases List.mem_append.mp hd with hd | hd
  · have h2 := hM.defs d hd
    simp only [__smtx_model_eval, h1] at h2
    exact Inox.eq_eq_true h2
  · obtain ⟨q, hq, hd⟩ := List.mem_filterMap.mp hd
    split at hd
    · next b hb =>
      cases hd
      obtain ⟨b', hb', ht⟩ := hM.enab q hq (by rw [hb]; simp) h1
      rw [hb] at hb'
      cases List.mem_singleton.mp hb'
      exact ht
    · cases hd

/-- The guards of `J` imply that their calls give values. -/
def Inv (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (J : List (SmtTerm × SmtTerm)) : Prop :=
  ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → Called G O P D S M q.2

theorem uconst_inj {a b : native_String} {A B : SmtType}
    (h : SmtTerm.UConst a A = SmtTerm.UConst b B) : a = b := by
  cases h; rfl

/-- A call that the body of a call that gives a value reaches gives a value. -/
theorem called_of_reachesBody (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : reachesBody eqs K c c' = true) : Called G O P D S M c := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, -, body, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  rw [hterm] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead,
    smtArgs, List.nil_append] at h
  obtain ⟨⟨hhead, hparams⟩, hr⟩ := h
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D s.params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S s.params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  refine ⟨s2, hs2, us0.map (substSmt (bindParams e.params us)), vs0, ?_, ?_, hvs0, hcall0⟩
  · rw [substSmt_spine]
    congr 1
    simp only [substSmt, substConst]
    rw [List.find?_eq_none.mpr]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hm := mem_bindParams hb
    rw [hpe] at hm
    simp only [ptys, List.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have h1 : nm q.1 = b.1 := congrArg Prod.fst hqe
    exact hS.fresh s hs q hq s2 hs2 (nm_inj (h1.trans hbe.1))
  · rw [List.map_map]
    exact hus0

theorem noVarB_andT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noVarB t = true) →
    noVarB (andT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, noVarB, Bool.and_eq_true]
    exact ⟨h t (.head _), noVarB_andT ts fun u hu => h u (.tail _ hu)⟩

theorem noVarB_orT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noVarB t = true) →
    noVarB (orT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, noVarB, Bool.and_eq_true]
    exact ⟨h t (.head _), noVarB_orT ts fun u hu => h u (.tail _ hu)⟩

theorem noVarB_spine : ∀ (us : List SmtTerm) (f : SmtTerm), noVarB f = true →
    (∀ u ∈ us, noVarB u = true) → noVarB (spine f us) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, h =>
    noVarB_spine as (.Apply f a) (by simp [noVarB, hf, h a (.head _)])
      fun u hu => h u (.tail _ hu)

/-- Substituting terms without variables keeps a term without variables. -/
private theorem noVarB_substSmt' {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, noVarB e.2.2 = true) (t : SmtTerm) (h : noVarB t = true) :
    noVarB (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    first
    | (simp [noVarB] at h; done)
    | (simp only [noVarB, Bool.and_eq_true] at h
       first
       | simp only [substSmt, noVarB, noVarB_substSmt' hσ _ h]
       | simp_all [noVarB, substSmt, noVarB_substSmt' hσ])
termination_by structural t

/-- The term of an expression of the fragment has no variable. -/
theorem noVarB_tr {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : noVarB (tr D S Γ e) = true := by
  induction h with
  | var hx hT => simp [tr, hx, noVarB]
  | int i => rfl
  | bool b => rfl
  | @and Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noVarB_andT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @or Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noVarB_orT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @invoke Γ s args hs hl _ _ ih =>
    simp only [tr, hs, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    simp only [tr, tyE_eq hf, hs, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ihf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) hl ih e he
  | assume _ _ _ ihb => simpa [tr] using ihb
  | assumeAll _ _ _ _ ihb => simpa [tr] using ihb
  | assumeAlls _ _ _ _ _ _ ihb => simpa [tr] using ihb
  | letIn _ _ ha _ iha ihb =>
    simp only [tr, tyE_eq ha]
    refine noVarB_substSmt' (fun e he => ?_) _ ihb
    simp only [List.mem_singleton] at he
    subst he; exact iha
  | @adt Γ c d i fs args hc hl _ ih =>
    simp only [tr, hc, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @tuple Γ es Ts _ hl _ ih =>
    simp only [tr, trs_eq]
    split
    · refine noVarB_spine _ _ rfl fun t ht => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) hl ih e he
    · rfl
  | isCons hc _ ih => simpa [tr, hc, noVarB] using ih
  | sel hx _ ih => simpa [tr, hx, noVarB] using ih
  | frac _ => simp only [tr, lit]; split <;> (try split) <;> (try split) <;> simp [noVarB]
  | setEmpty _ => simp [tr, trs, noVarB]
  | setOne _ _ ih => simpa [tr, trs, noVarB] using ih
  | _ => simp only [tr]; (try split) <;> (try split) <;> simp_all [noVarB]

/-- A call that an expression `e` over `x` reaches, with an argument `u` of the call for `x` whose
value is that of a value `u'` of the type of `x` where `e` has a value, gives a value. -/
theorem called_of_reaches_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    (hE : EnvTy D Γ (.Env tys vars))
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hV : VarsOk D Γ (.Env tys vars) M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {x : Id} {T : Ty} (hB : QBinder D S x T)
    {e : Expr} (he : HasTy D S ((x, T) :: Γ) e .BooleanType) {u' : Value} (huT : HasV D u' T)
    {m : Int} {bv : Value} (hi : feval G O P m (.Env tys (.Binding x u' :: vars)) e = .Ok bv)
    {u c : SmtTerm} (hp : paramsB [(nm x, trT D T)] [u] = true)
    (hu' : trV D u' = __smtx_model_eval M u)
    (hr : reachesW (substSmt (bindParams [(nm x, trT D T)] [u])) K c true
      (tr D S ((x, T) :: Γ) e) = true) :
    Called G O P D S M c := by
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp
  have hct := call_ty' hO hty hS hP
  have hThr : Through D S ((x, T) :: Γ) (substSmt (bindParams [(nm x, trT D T)] [u])) M
      (boundModel D M x T (trV D u')) := by
    intro e T' h'
    rw [eval_subst hσ M _ (noBinder_tr h'), boundModel, ← push_setConsts,
      eval_push_noVar _ _ _ _ _ (noVarB_tr h'), bindingValues_bindParams]
    simp [bindValues, hu']
  have hty2 := typed_trV hS.data M (nm x) huT
  obtain ⟨s, hs, us, vs, hcs, hus, hvs, hres⟩ := called_of_reachesW hO hty hS hP (hct m) he _ _
    (envTy_bound hE huT) hi _ (wf_bound hw x T hty2.1 hty2.2) (callsOk_bound hB (hc m) _)
    (varsOk_bound hV x T u') M _ hw hThr K hK c hr
  refine ⟨s, hs, us.map (substSmt (bindParams [(nm x, trT D T)] [u])), vs, ?_, ?_, hvs, hres⟩
  · rw [hcs, substSmt_spine]
    congr 1
    have hne : nm x ≠ nm s.name := fun h => hB.fresh s hs (nm_inj h)
    simp [substSmt, substConst, bindParams, hne]
  · rw [List.map_map]
    exact hus

/-- A call that the body of a universal quantifier that holds reaches, with an argument of the
call for the parameter, gives a value, where the program gives the type of the parameter to its
values (`QTyped`), or where the body is guarded by a guard that says so where it holds
(`QGuarded`). -/
theorem called_of_reachesAll (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {x : Id} {T : Ty} {b : Expr}
    (hT : QTyped O P D T ∨ QGuarded G O P D env x T b) (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType) (ha : asmC G O P env [.Param x T] b = some true)
    {u c : SmtTerm} (h : reachesAll K c (nm x, trT D T, tr D S ((x, T) :: Γ) b) u = true) :
    Called G O P D S M c := by
  cases env with
  | Env tys vars =>
  simp only [reachesAll, Bool.and_eq_true] at h
  obtain ⟨⟨hRT, hp⟩, hr⟩ := h
  obtain ⟨hσ, hty1⟩ := params_of_paramsB hty hw hp
  obtain ⟨⟨hTy, hcan⟩, -⟩ := List.forall₂_cons.mp hty1
  obtain ⟨u', hu', huT, hnd⟩ := value_of_typeof hS.data hB hRT hTy hcan
  rcases Inox.FLocal.asmC_inv hO ha with ⟨e, -⟩ | ⟨-, h3⟩
  · cases e
  have hct := call_ty' hO hty hS hP
  -- the body holds at a value `v` of the type, of the value of `u`, that the program types
  have hinst : ∀ v, HasV D v T → trV D v = __smtx_model_eval M u → (∀ env', O.has_type P env' v T = true) →
      Called G O P D S M c := by
    intro v hvT hv hhas
    have hpu : O.WFC (.params_have_types P
        (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) [v] [.Param x T]) →
        O.params_have_types P
        (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) [v] [.Param x T]
        = true := fun hwp => by
      rw [(hTW.so hO).params_have_types _ _ _ _ hwp]
      simp only [hhas, Bool.true_and]
      rw [hO.params_have_types _ _ _ _ (by wf_leaf)]
    obtain ⟨m, hi⟩ := h3 [v] hpu
    replace hi := Inox.FMono.ftinstance_bool hi
      (by rw [instance_one]; exact bool_of_ev (ev hO hty hS hP.data (hct m) hb) (envTy_bound hE hvT))
    rw [instance_one] at hi
    exact called_of_reaches_at hO hty hS hP hE hw hc hV hK hB hb hvT hi hp hv hr
  rcases hT with hQ | ⟨g, b', rfl, hG⟩
  · exact hinst u' huT hu' fun env' => hQ env' u' huT hnd
  · cases hb with
    | implies hg hb' =>
    obtain ⟨n, bb, hfe⟩ := hG.total u' huT
    simp only [tr, reachesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with hrG | ⟨hred, -⟩
    · exact called_of_reaches_at hO hty hS hP hE hw hc hV hK hB hg huT hfe hp hu' hrG
    · -- the guard holds at `u`, so it does at `u'`, which gives a typed value of its SMT value
      have hThr : Through D S ((x, T) :: Γ) (substSmt (bindParams [(nm x, trT D T)] [u])) M
          (boundModel D M x T (trV D u')) := by
        intro e T' h'
        rw [eval_subst hσ M _ (noBinder_tr h'), boundModel, ← push_setConsts,
          eval_push_noVar _ _ _ _ _ (noVarB_tr h'), bindingValues_bindParams]
        simp [bindValues, hu']
      have hty2 := typed_trV hS.data M (nm x) huT
      have hev := ((ev hO hty hS hP.data (hct n) hg) _ _ (envTy_bound hE huT) hfe).2
        _ (wf_bound hw x T hty2.1 hty2.2) (callsOk_bound hB (hc n) _) (varsOk_bound hV x T u')
      have hgv : __smtx_model_eval M (substSmt (bindParams [(nm x, trT D T)] [u])
          (tr D S ((x, T) :: Γ) g)) = trV D (.BoolV bb) := by
        rw [hThr g _ hg, hev]
      have hbb := red_agrees hty hw hK hgv hred
      subst hbb
      obtain ⟨v, hv, hvT, hhas⟩ := hG.typed u' n huT hfe
      exact hinst v hvT (by rw [hv]; exact hu') hhas

theorem eval_eq_true_eq {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hy : ∀ r, __smtx_model_eval M y ≠ .RegLan r) :
    __smtx_model_eval M x = __smtx_model_eval M y := by
  simp only [__smtx_model_eval] at h
  unfold __smtx_model_eval_eq at h
  split at h
  · exfalso; apply hy; assumption
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    exact h

theorem trVs_ne_regLanV (D : List Data) :
    ∀ (f : SmtValue) (vs : List Value), (∀ r, f ≠ .RegLan r) → ∀ r, trVs D f vs ≠ .RegLan r
  | _, [], hf => hf
  | _, _ :: vs, _ => trVs_ne_regLanV D _ vs (fun _ h => by cases h)

/-- No value translates to a regular language. -/
theorem trV_ne_regLanV (D : List Data) (v : Value) (r : SmtRegLan) : trV D v ≠ .RegLan r := by
  cases v <;> simp only [trV] <;> (try split) <;>
    first
    | exact trVs_ne_regLanV D _ _ (fun _ h => by cases h) r
    | exact fun h => by cases h

set_option linter.internalConstructors false in
theorem spine_head_args (t : SmtTerm) : spine (smtHead t) (smtArgs t) = t := by
  cases t with
  | Apply f a =>
    simp only [smtHead, smtArgs]
    rw [spine_snoc, spine_head_args f]
  | _ => rfl
termination_by structural t

set_option linter.internalConstructors false in
theorem smtArgs_smtHead (t : SmtTerm) : smtArgs (smtHead t) = [] := by
  cases t with
  | Apply f _ => simp only [smtHead]; exact smtArgs_smtHead f
  | _ => rfl
termination_by structural t

set_option linter.internalConstructors false in
theorem smtHead_smtHead (t : SmtTerm) : smtHead (smtHead t) = smtHead t := by
  cases t with
  | Apply f _ => simp only [smtHead]; exact smtHead_smtHead f
  | _ => rfl
termination_by structural t

/-- A call that the literals `K` make the same as one that gives a value gives a value. -/
theorem called_of_eqAlts {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {c c' : SmtTerm} (hc' : c' ∈ eqAlts K c) (h : Called G O P D S M c') : Called G O P D S M c := by
  unfold eqAlts at hc'
  split at hc'
  · next a us has =>
    obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.mp hc'
    obtain ⟨s, hs, vs0, vs, hcs, hus, hvs, hres⟩ := h
    -- the other side `b` of the equality, which has the value of `a`
    obtain ⟨b, hb, rfl⟩ : ∃ b, ((∀ r, __smtx_model_eval M b ≠ .RegLan r) →
        __smtx_model_eval M a = __smtx_model_eval M b) ∧
        c' = spine (smtHead c) (b :: us) := by
      rcases p with ⟨t, bl⟩
      split at hpc
      · next x y heq =>
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hxy := hK _ hp
        split at hpc
        · next hxa =>
          cases hpc
          exact ⟨y, fun hy => by rw [← hxa]; exact eval_eq_true_eq hxy hy, rfl⟩
        · split at hpc
          · next hya =>
            cases hpc
            refine ⟨x, fun hx => ?_, rfl⟩
            rw [← hya]
            simp only [__smtx_model_eval] at hxy
            unfold __smtx_model_eval_eq at hxy
            split at hxy
            · exfalso; apply hx; assumption
            · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hxy
              exact hxy.symm
          · cases hpc
      · cases hpc
    have hargs : vs0 = b :: us := by
      have := congrArg smtArgs hcs
      rw [smtArgs_spine, smtArgs_smtHead, smtArgs_spine] at this
      simp only [List.nil_append] at this
      have h2 : smtArgs (SmtTerm.UConst (nm s.name) (s.toDef D).ty) = [] := rfl
      rw [h2, List.nil_append] at this
      exact this.symm
    have hhead : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by
      have := congrArg smtHead hcs
      rw [smtHead_spine, smtHead_spine] at this
      rw [smtHead_smtHead] at this
      exact this
    subst hargs
    refine ⟨s, hs, a :: us, vs, ?_, ?_, hvs, hres⟩
    · rw [← hhead, ← has, spine_head_args]
    · have hbv : ∀ r, __smtx_model_eval M b ≠ .RegLan r := by
        intro r hr
        cases vs with
        | nil => simp at hus
        | cons v _ =>
          simp only [List.map_cons, List.cons.injEq] at hus
          exact trV_ne_regLanV D v r (hus.1.symm.trans hr)
      rw [← hus]
      simp only [List.map_cons, hb hbv]
  · simp at hc'

/-- A call that evaluation goes through, from the query or from a call that gives a value, gives
a value. -/
theorem called_of_reachedBy0 (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedBy0 p.eqs p.base p.alls J K c = true) : Called G O P D S M c := by
  simp only [reachedBy0, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (⟨t, ht, h⟩ | ⟨a, ha, u, -, h⟩) | ⟨q, hq, hk, h⟩
  rotate_left
  · obtain ⟨x, T, b, rfl, hT, hB, hb, hasm⟩ := hM.alls a ha
    exact called_of_reachesAll hO hTW hty hS hP hE hM.wf hM.calls hM.vars hK hT hB hb hasm h
  rotate_right
  · obtain ⟨e, he, htr, n, v, hv⟩ := hM.base t ht
    rw [htr] at h
    exact called_of_reaches hO hty hS hP (call_ty' hO hty hS hP n) he hE hv hM.wf (hM.calls n)
      hM.vars hK h
  · exact called_of_reachesBody hO hty hS hP hM.eqs hM.wf hM.calls hK
      (hJ q hq (hK _ (known_mem hk))) h

/-- A call that evaluation goes through, or that the literals make the same as one that it goes
through, gives a value. -/
theorem called_of_reachedBy (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedBy p.eqs p.base p.alls J K c = true) : Called G O P D S M c := by
  simp only [reachedBy, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨c', hc', h⟩
  · exact called_of_reachedBy0 hO hTW hty hS hP hE hM hJ hK h
  · exact called_of_eqAlts hK hc' (called_of_reachedBy0 hO hTW hty hS hP hE hM hJ hK h)

/-- An activation literal that guards a call implies that the call gives a value. -/
theorem inv_guards (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {d c : SmtTerm} (h : p.guards J d c = true) : Inv G O P D S M ((d, c) :: J) := by
  intro q hq hd
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [Paths.guards, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨x, hx, ⟨hxd, hne⟩, hall⟩ := h
    subst hxd
    obtain ⟨b, hb, hbv⟩ := hM.enab x hx (by intro h0; simp [h0] at hne) hd
    exact called_of_reachedBy hO hTW hty hS hP hE hM hJ
      (kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
          (lits_sound b true hbv)) hM.known)) (hall b hb)
  · exact hJ q hq hd

theorem inv_calls (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) (cands : List (SmtTerm × SmtTerm))
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    Inv G O P D S M (p.calls cands J) := by
  have : ∀ (cands : List (SmtTerm × SmtTerm)) (J : List (SmtTerm × SmtTerm)), Inv G O P D S M J →
      Inv G O P D S M (cands.foldl (fun J q => if p.guards J q.1 q.2 then q :: J else J) J) := by
    intro cands
    induction cands with
    | nil => exact fun _ h => h
    | cons q cands ih =>
      intro J hJ
      simp only [List.foldl_cons]
      split
      · next hg => exact ih _ (inv_guards hO hTW hty hS hP hE hM hJ hg)
      · exact ih _ hJ
  exact this cands J hJ

/-- `guardedEq0` gives an equation that holds. -/
theorem guardedEq0_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {g lhs rhs : SmtTerm}
    (h : guardedEq0 p.eqs J g lhs rhs = true) :
    __smtx_model_eval M (.imp g (.eq lhs rhs)) = SmtValue.Boolean true := by
  unfold guardedEq0 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨hg, hmem⟩, e, he, hinst, hhead⟩ := h
  simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
  obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
  obtain ⟨hσ, htyped⟩ := params_of_paramsB hty hM.wf hparams
  have hgood := goodOn_callsV hO hty hS hP hM.eqs hM.wf hM.calls e he _ htyped
  have hs : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
      (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
      (__eo_to_smt e.term) := by
    rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
  show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
  obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
  cases bg
  · obtain ⟨b, hb'⟩ := hgood.1
    rw [hbg, hs, hb']
    cases b <;> rfl
  · rw [hs, hgood.2 ?_]
    · exact eval_imp_true hty hM.wf hg
    · intro s hs hfor
      obtain ⟨s', hs', us, vs, hl, hus, hvs, n, v, hcall⟩ := hJ _ hmem hbg
      obtain ⟨-, body, hbody, _, _, hterm⟩ := hfor
      replace hl : lhs = _ := hl
      rw [hl] at hhead ⊢
      simp only [lhsOf, hterm, smtHead_spine, smtHead, smtArgs_spine, smtArgs,
        List.nil_append] at hhead ⊢
      have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
      subst hss
      exact ⟨vs, hvs, hus, n, v, hcall.call hP hs hbody⟩

/-- An instance of a defining equation whose guard guards its call holds. -/
theorem guardedEq_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {φ : SmtTerm}
    (h : guardedEq p.eqs J φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold guardedEq at h
  split at h
  · exact guardedEq0_sound hO hty hS hP hM hJ h
  · next g k lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 := guardedEq0_sound hO hty hS hP hM hJ h.2
    show __smtx_model_eval_imp (__smtx_model_eval M g)
      (__smtx_model_eval_imp (__smtx_model_eval M k) (__smtx_model_eval M (.eq lhs rhs))) = _
    change __smtx_model_eval_imp (__smtx_model_eval M g)
      (__smtx_model_eval M (.eq lhs rhs)) = _ at h0
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf (decide_eq_true_eq.mp (by
      simp only [guardedEq0, Bool.and_eq_true] at h; exact h.2.1.1))
    obtain ⟨bk, hbk⟩ := eval_bool hty hM.wf h.1
    obtain ⟨be, hbe⟩ : ∃ b, __smtx_model_eval M (.eq lhs rhs) = .Boolean b := by
      show ∃ b, __smtx_model_eval_eq _ _ = _
      unfold __smtx_model_eval_eq
      split <;> exact ⟨_, rfl⟩
    rw [hbg, hbe] at h0
    rw [hbg, hbk, hbe]
    cases bg <;> cases bk <;> cases be <;> first | rfl | exact h0
  · simp at h

/-- The equation `e` is that of the function read from it, with the body read from it, which is
not a predicate. -/
def EqBody (G : Graph) (P : Program) (D : List Data) (S : List Sig) (e : Equation) : Prop :=
  sigOf e ∈ S ∧ HasBody G P (sigOf e) (bodyOf e) ∧
    HasTy D S (sigOf e).params (bodyOf e) (sigOf e).ret ∧ e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e)) ∧ (sigOf e).prop = false

theorem EqBody.prop {G : Graph} {P : Program} {D : List Data} {S : List Sig} {e : Equation}
    (h : EqBody G P D S e) : (sigOf e).prop = false := h.2.2.2.2.2

/-- The equation `e` of the applications of a lambda is that of its dispatch function, read from
it with its body, whose first parameter is the lambda, and where the value of the lambda in `env`
is the first argument, the calls give values, and where a call gives a value and the body gives
one, the body gives that value. -/
def LamBody (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (e : Equation) : Prop :=
  (∃ s ∈ S, s.name = (sigOf e).name ∧ s.params.map Prod.snd = (sigOf e).params.map Prod.snd ∧
    s.ret = (sigOf e).ret ∧ s.prop = false) ∧ ((sigOf e).params.map Prod.fst).Nodup ∧
    (∀ p ∈ (sigOf e).params, ∀ s' ∈ S, p.1 ≠ s'.name) ∧
    HasTy D S (sigOf e).params (bodyOf e) (sigOf e).ret ∧
    e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e)) ∧
    ∀ x A, Γ.lookup x = some A → (nm x, trT D A) ∈ e.params.head? →
      ∃ c, lookup_var (env_vars env) x = .Ok c ∧
        (∀ vs, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
          vs.head?.map (trV D) = some (trV D c) →
          ∃ n v, fcall G O P n (sigOf e).name [] [] vs = .Ok v) ∧
        ∀ n vs v, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
          vs.head?.map (trV D) = some (trV D c) →
          fcall G O P n (sigOf e).name [] [] vs = .Ok v →
          ∀ bs, bind_all ((sigOf e).params.map Prod.fst) vs = .Ok bs →
            (∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v') →
            ∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v' ∧
              trV D v' = trV D v

set_option maxHeartbeats 1000000 in
/-- An expression that `totalB` accepts, of the integers or the Booleans or a variable, gets a
value wherever its variables have values. -/
theorem total_eval {Γ : List (Id × Ty)} {env : Env}
    (hb : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (n : Int) {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    totalB e = true → (T = .IntegerType ∨ T = .BooleanType ∨ ∃ x, e = .Variable x) →
      ∃ v, feval G O P n env e = .Ok v ∧ HasV D v T := by
  induction h
  case var _ x T hx _ =>
    rename_i hb; intro _ _
    obtain ⟨v, hv, hvT⟩ := hb _ _ hx
    exact ⟨v, by rw [fevalA]; exact hv, hvT⟩
  case int _ i => rename_i hb; intro _ _; exact ⟨.IntV i, by rw [fevalA], trivial⟩
  case bool _ b => rename_i hb; intro _ _; exact ⟨.BoolV b, by rw [fevalA], trivial⟩
  case plus _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
      by cases va <;> first | exact ⟨_, rfl⟩ | exact hva.elim
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y :=
      by cases vb <;> first | exact ⟨_, rfl⟩ | exact hvb.elim
    exact ⟨.IntV (x + y), by rw [fevalA, ha, hb2]; rfl, trivial⟩
  case minus _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
      by cases va <;> first | exact ⟨_, rfl⟩ | exact hva.elim
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y :=
      by cases vb <;> first | exact ⟨_, rfl⟩ | exact hvb.elim
    exact ⟨.IntV (x - y), by rw [fevalA, ha, hb2]; rfl, trivial⟩
  case times _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
      by cases va <;> first | exact ⟨_, rfl⟩ | exact hva.elim
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y :=
      by cases vb <;> first | exact ⟨_, rfl⟩ | exact hvb.elim
    exact ⟨.IntV (x * y), by rw [fevalA, ha, hb2]; rfl, trivial⟩
  case uminus _ a _ iha =>
    rename_i hb; intro hb' _
    simp only [totalB] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb' (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
      by cases va <;> first | exact ⟨_, rfl⟩ | exact hva.elim
    exact ⟨.IntV (0 - x), by rw [fevalA, ha]; rfl, trivial⟩
  all_goals
    intro hb' hT
    first
      | (simp only [totalB, Bool.false_eq_true] at hb'; done)
      | (rcases hT with h | h | ⟨x, h⟩ <;> cases h)

/-- An instance of an equation of the applications of a lambda whose body gets a value wherever
its variables have values, at a call that gives a value, holds. -/
theorem lamEq0_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Ls : List Equation} (hNA : Ls ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {φ : SmtTerm}
    (h : p.lamEq0 D Γ J Ls φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamEq0 at h
  split at h
  · next g lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hreach⟩, e, he, ⟨⟨⟨⟨⟨hinst, hhead⟩, hvar⟩, htot⟩, hret⟩, hfirst⟩⟩ := h
    obtain ⟨⟨s0, hs0, hs0n, hs0p, hs0r, hs0pr'⟩, hpnd, hfr, hbty, hpe, hterm, hsem⟩ := hL e he
    simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
    obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
    have hs' : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
        (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
        (__eo_to_smt e.term) := by
      rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · rw [hbg, hs', hterm, eval_eq_term]
      obtain ⟨b, hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
      rw [hb']
      cases b <;> rfl
    rw [hbg]
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
    obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
      called_of_reachedBy hO hTW hty hS hP hE hM hJ hK hreach
    subst hl
    simp only [lhsOf, hterm, smtHead_spine, smtHead] at hhead
    have hss : s0 = s' :=
      sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
    subst hss
    have hvs0 := hvs
    replace hvs : List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
    have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    have hs0pr := hcall.prop_of (hNA (List.ne_nil_of_mem he) _ hs0)
    replace hcall : fcall G O P n (sigOf e).name [] [] vs = .Ok v :=
      hs0n ▸ hcall.call_of (hNA (List.ne_nil_of_mem he) _ hs0)
    rw [hs', hterm, eval_eq_term]
    simp only [smtArgs_spine, smtArgs, List.nil_append] at hfirst hs' ⊢
    rw [hus, hpe]
    -- the lambda is a variable of the query, whose value is the first argument
    unfold lamVarB at hvar
    rw [hpe] at hvar hfirst
    obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs
    have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
      have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
        simp [ptys, List.map_map, Function.comp_def]
      rw [this]
      exact hpnd.map (fun _ _ h => nm_inj h)
    have hlen : (vs.map (trV D)).length = (ptys D (sigOf e).params).length := by
      simpa [ptys] using hvs.length_eq
    have hlc := eval_consts M (ptys D (sigOf e).params) (vs.map (trV D)) [] hnd hlen (by simp)
    rw [List.nil_append] at hlc
    rw [eval_spine _ _ _ rfl, hlc, hhd,
      (hcallsT n (hM.calls n)).1 _ hs0 hs0pr [] vs v hvs0 (hs0n ▸ hcall)]
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    have hEb : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
      intro x T hx w hw
      obtain ⟨u, hu, huT⟩ := bind_lookup (sigOf e).params vs bs hbs hvs x T hx
      rw [lookup_var_det hw hu]; exact huT
    cases hps : (sigOf e).params with
    | nil =>
      simp [hps, ptys] at hvar
    | cons q qs =>
      rw [hps] at hvar hfirst
      simp only [ptys, List.map_cons, List.any_eq_true] at hvar hfirst
      obtain ⟨x, _, hx⟩ := hvar
      split at hx
      case h_2 => simp at hx
      next B hxl =>
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hxn, hxT⟩ := hx
      cases us with
      | nil => simp at hfirst
      | cons u us =>
        simp only at hfirst ⊢
        obtain ⟨c, hc, -, hsem'⟩ := hsem x.1 B hxl (by
          simp only [hpe, hps, ptys, List.map_cons, List.head?, Option.mem_def,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨hxn.symm ▸ rfl, hxT.symm⟩)
        cases vs with
        | nil => simp at hus
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hus
          have hwc : trV D w = trV D c := by
            have hu : u = .UConst (nm x.1) (trT D B) := by
              simp only [decide_eq_true_eq] at hfirst
              rw [hfirst, hxn, hxT]
            rw [← hus.1, hu]
            exact hM.vars x.1 B hxl c hc
          have hval : ∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) =
              .Ok v' := by
            obtain ⟨v0, hv0, _⟩ := total_eval (G := G) (O := O) (P := P)
              (env := .Env (bind_types [] [] []) bs)
              (fun y T hy => bind_lookup _ _ bs hbs hvs y T hy) 0 hbty htot
              (by cases hr : (sigOf e).ret <;> simp_all [intBool])
            exact ⟨0, v0, hv0⟩
          obtain ⟨m, v', hb', hv'⟩ := hsem' n (w :: ws) v (hps ▸ hvs) (by simp [hwc])
            hcall bs (hps ▸ hbs) hval
          obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hEb hb'
          rw [← hps, hvM _ hwf' (hcallsT m (hM.calls m)) (hVgen bs hbs), ← hv',
            eval_eq_self hS.data hvT]
          rfl
  · simp at h


/-- The parameters of the lambda of the variables `xs`. -/
def lamParams (xs : List (Id × Ty)) : List Param := xs.map fun p => .Param p.1 p.2

theorem param_ids_lamParams : ∀ xs : List (Id × Ty), param_ids (lamParams xs) = xs.map Prod.fst
  | [] => rfl
  | (x, T) :: xs => by
    simp only [lamParams, List.map_cons, param_ids]
    exact congrArg _ (param_ids_lamParams xs)

theorem bindValues_triples : ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue),
    bindValues ks ws = triples ks ws
  | [], _ => by simp [bindValues, triples]
  | (_, _) :: _, [] => by simp [bindValues, triples]
  | (s, T) :: ks, w :: ws => by
    have := bindValues_triples ks ws
    simp only [bindValues] at this
    simp [bindValues, triples, this]

/-- The equation `e` of the applications of a lambda is that of the closure of its body, up to
the value of its code: its first parameter is the code `c` of the lambda, of the type of the
function values that a dispatcher `s` of `S` applies, the others are the parameters `xs` of the
lambda, its body is typed with them and the variables of the query, the equation is that of the
dispatcher at `c` and `xs` with the translation of the body, the closure of the body in `env` is
of the type of `c`, and where `c` is a variable of the query, its value in `env` is the same value
of Logos as that closure. -/
def LamCore (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (env : Env) (e : Equation) :
    Prop :=
  ∃ c C xs s, (sigOf e).params = (c, C) :: xs ∧
    s ∈ S ∧ s.app = true ∧ s.name = (sigOf e).name ∧
    s.params.map Prod.snd = (sigOf e).params.map Prod.snd ∧ s.ret = (sigOf e).ret ∧
    ((sigOf e).params.map Prod.fst).Nodup ∧
    (∀ p ∈ (sigOf e).params, ∀ s' ∈ S, p.1 ≠ s'.name) ∧
    HasTy D S (xs ++ Γ) (bodyOf e) (sigOf e).ret ∧
    e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)) ∧
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) ∧
    HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
    ∀ C', Γ.lookup c = some C' → C' = C ∧ ∃ cv, lookup_var (env_vars env) c = .Ok cv ∧
      trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env)

/-- The closure in `env` of the body of the lambda of the equation `e`. -/
def closOf1 (env : Env) (e : Equation) : Value :=
  match (sigOf e).params with
  | _ :: xs => .ClosureV (lamParams xs) (bodyOf e) env
  | [] => .ClosureV [] (bodyOf e) env

/-- The environment `env` with the bindings `acc` after its own. -/
def envAfter : Env → List Binding → Env
  | .Env tys vars, acc => .Env tys (vars ++ acc)

/-- `lamEnvs` from the codes `Λ` of the lambdas before, bound to their closures in `acc`. -/
def lamEnvsFrom (Γ : List (Id × Ty)) (env : Env) : List (Id × Ty) → List Binding →
    List Equation → List (Equation × List (Id × Ty) × Env)
  | _, _, [] => []
  | Λ, acc, e :: es =>
    (e, Γ ++ Λ, envAfter env acc) :: lamEnvsFrom Γ env (Λ ++ (codeOf Γ e).toList)
      (acc ++ (codeOf Γ e).toList.map fun p => .Binding p.1 (closOf1 (envAfter env acc) e)) es

/-- Each lambda of `Lc` with its context (`lamCtxs`) and the environment of its closure: `env`,
where the variables of the query `Γ` are bound, and the codes of the lambdas before it that are not
variables of `Γ`, bound to the closures of their bodies in their own environments. -/
def lamEnvs (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) :
    List (Equation × List (Id × Ty) × Env) :=
  lamEnvsFrom Γ env [] [] Lc

theorem lamEnvsFrom_ctx (Γ : List (Id × Ty)) (env : Env) :
    ∀ (Λ : List (Id × Ty)) (acc : List Binding) (es : List Equation),
      (lamEnvsFrom Γ env Λ acc es).map (fun q => (q.1, q.2.1)) = lamCtxsFrom Γ Λ es
  | _, _, [] => rfl
  | Λ, acc, e :: es => by
    simp only [lamEnvsFrom, lamCtxsFrom, List.map_cons]
    rw [lamEnvsFrom_ctx Γ env]

theorem lamEnvs_ctx (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) :
    (lamEnvs Γ env Lc).map (fun q => (q.1, q.2.1)) = lamCtxs Γ Lc :=
  lamEnvsFrom_ctx Γ env [] [] Lc

theorem mem_lamEnvs_of_ctx {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation}
    {p : Equation × List (Id × Ty)} (h : p ∈ lamCtxs Γ Lc) :
    ∃ enve, (p.1, p.2, enve) ∈ lamEnvs Γ env Lc := by
  rw [← lamEnvs_ctx Γ env Lc] at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q.2.2, hq⟩

theorem mem_lamEnvsFrom (Γ : List (Id × Ty)) (env : Env) :
    ∀ (Λ : List (Id × Ty)) (acc : List Binding) (es : List Equation) (e : Equation), e ∈ es →
      ∃ Γe enve, (e, Γe, enve) ∈ lamEnvsFrom Γ env Λ acc es
  | _, _, [], _, h => by cases h
  | Λ, acc, e0 :: es, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, _, List.mem_cons_self⟩
    · obtain ⟨Γe, enve, hm⟩ := mem_lamEnvsFrom Γ env _ _ es e h
      exact ⟨Γe, enve, List.mem_cons_of_mem _ hm⟩

theorem mem_lamEnvs {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {e : Equation}
    (h : e ∈ Lc) : ∃ Γe enve, (e, Γe, enve) ∈ lamEnvs Γ env Lc :=
  mem_lamEnvsFrom Γ env [] [] Lc e h

/-- The codes of the lambdas of `Lc` that are not variables of `Γ`. -/
def codesOf (Γ : List (Id × Ty)) (Lc : List Equation) : List (Id × Ty) :=
  Lc.filterMap (codeOf Γ)

/-- The bindings `acc` of the codes of the lambdas before, followed by those of the codes of the
lambdas of `es` to the closures of their bodies in their environments, in the order of `lamEnvs`. -/
def codeBindsFrom (Γ : List (Id × Ty)) (env : Env) : List Binding → List Equation → List Binding
  | acc, [] => acc
  | acc, e :: es => codeBindsFrom Γ env
      (acc ++ (codeOf Γ e).toList.map fun p => .Binding p.1 (closOf1 (envAfter env acc) e)) es

/-- The bindings of the codes of `codesOf` to the closures of the bodies of their lambdas in their
environments of `lamEnvs`. -/
def codeBinds (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) : List Binding :=
  codeBindsFrom Γ env [] Lc

/-- In the model `M`, the codes of the lambdas of `Lc` that are not variables of `Γ` are the
closures of their bodies in their environments (`codeBinds`): what the intended model gives these
symbols, which nothing else constrains. -/
def LamCodes (D : List Data) (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation)
    (M : SmtModel) : Prop :=
  VarsOk D (codesOf Γ Lc) (.Env [] (codeBinds Γ env Lc)) M

/-- Where the code of the lambda of `e` has a value in `enve`, as a variable of the query, that
value is the value of the lambda in `enve`: the closure of its body over what it captures. -/
def LamCap (enve : Env) (e : Equation) : Prop :=
  match (sigOf e).params with
  | (c, _) :: xs => ∀ cv, lookup_var (env_vars enve) c = .Ok cv →
      cv = .ClosureV (lamParams xs) (bodyOf e) (capture enve (.Lambda (lamParams xs) (bodyOf e)))
  | [] => True

/-- What holds of the lambda of `e` in its context `Γe` and its environment `enve` of `lamEnvs`,
whatever the model: `LamCore`, the bound values are of their types, the variables of the query
are bound as in `env`, and the other variables of `Γe` are codes, bound as in `codeBinds`, where
the code of the lambda, if it is not a variable of the query, is bound to its closure, and if it
is one, to the value of the lambda (`LamCap`). -/
structure LamEnvOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (env : Env)
    (Lc : List Equation) (Γe : List (Id × Ty)) (enve : Env) (e : Equation) : Prop where
  core : LamCore D S Γe enve e
  ty : EnvTy D Γe enve
  sub : ∀ x T, Γ.lookup x = some T → Γe.lookup x = some T
  agree : ∀ x T, Γ.lookup x = some T → lookup_var (env_vars enve) x = lookup_var (env_vars env) x
  tys : ∃ tys vars vars', env = .Env tys vars ∧ enve = .Env tys vars'
  codes : ∀ x T, Γe.lookup x = some T → Γ.lookup x = none →
    (codesOf Γ Lc).lookup x = some T ∧
    ∀ v, lookup_var (env_vars enve) x = .Ok v → lookup_var (codeBinds Γ env Lc) x = .Ok v
  own : ∀ c C, codeOf Γ e = some (c, C) →
    (codesOf Γ Lc).lookup c = some C ∧ lookup_var (codeBinds Γ env Lc) c = .Ok (closOf1 enve e)
  cap : LamCap enve e

/-- The context `Γe` of a lambda agrees with the model where the variables of the query and the
codes do. -/
theorem varsOk_lamEnv {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation}
    {Γe : List (Id × Ty)} {enve : Env} {e : Equation} {M : SmtModel}
    (h : LamEnvOk D S Γ env Lc Γe enve e) (hV : VarsOk D Γ env M) (hk : LamCodes D Γ env Lc M) :
    VarsOk D Γe enve M := by
  intro x T hx w hw
  cases hΓ : Γ.lookup x with
  | some T' =>
    have h1 := h.sub x T' hΓ
    rw [hx] at h1
    cases h1
    rw [h.agree x T hΓ] at hw
    exact hV x T hΓ w hw
  | none =>
    obtain ⟨h1, h2⟩ := h.codes x T hx hΓ
    exact hk x T h1 w (h2 w hw)

/-- What a lambda of `lamEnvs` has in a model: `LamCore` in its context and environment, where
its code is the closure of its body (`LamClos`). -/
def LamAt (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (env : Env) (M : SmtModel)
    (e : Equation) : Prop :=
  ∃ c C xs s, (sigOf e).params = (c, C) :: xs ∧
    s ∈ S ∧ s.app = true ∧ s.name = (sigOf e).name ∧
    s.params.map Prod.snd = (sigOf e).params.map Prod.snd ∧ s.ret = (sigOf e).ret ∧
    ((sigOf e).params.map Prod.fst).Nodup ∧
    (∀ p ∈ (sigOf e).params, ∀ s' ∈ S, p.1 ≠ s'.name) ∧
    HasTy D S (xs ++ Γ) (bodyOf e) (sigOf e).ret ∧
    e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)) ∧
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) ∧
    HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
    __smtx_model_eval M (.UConst (nm c) (trT D C)) =
      trV D (.ClosureV (lamParams xs) (bodyOf e) env) ∧
    ∀ C', Γ.lookup c = some C' → C' = C ∧ ∃ cv, lookup_var (env_vars env) c = .Ok cv ∧
      trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env)

/-- How the context `Γe` and the environment `enve` of a lambda relate to those of the query, `Γ`
and `env`, in the model `M`. -/
structure LamIn (D : List Data) (Γ : List (Id × Ty)) (env : Env) (Γe : List (Id × Ty))
    (enve : Env) (M : SmtModel) : Prop where
  ty : EnvTy D Γe enve
  vars : VarsOk D Γe enve M
  sub : ∀ x T, Γ.lookup x = some T → Γe.lookup x = some T
  agree : ∀ x T, Γ.lookup x = some T → lookup_var (env_vars enve) x = lookup_var (env_vars env) x
  tys : ∃ tys vars vars', env = .Env tys vars ∧ enve = .Env tys vars'

/-- The lambda of `e`, read in the context `Γe` and closed in the environment `enve`, is the
closure of its body in the model `M` (`LamAt`), where `Γe` and `enve` extend the query `Γ` and its
environment `env` (`LamIn`). -/
def LamClos (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (env : Env) (M : SmtModel)
    (Γe : List (Id × Ty)) (enve : Env) (e : Equation) : Prop :=
  LamAt D S Γe enve M e ∧ LamIn D Γ env Γe enve M

/-- The variables of the query have values in the environment of a lambda where they have values
in its own. -/
theorem LamIn.vals {Γ : List (Id × Ty)} {env : Env} {Γe : List (Id × Ty)} {enve : Env}
    {M : SmtModel} (h : LamIn D Γ env Γe enve M)
    (hvals : ∀ x T, Γe.lookup x = some T → ∃ v, lookup_var (env_vars enve) x = .Ok v) :
    ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v := by
  intro x T hx
  rw [← h.agree x T hx]
  exact hvals x T (h.sub x T hx)

/-- The variables of the query agree with the model in the environment of a lambda where they do
in their own. -/
theorem LamIn.varsQ {Γ : List (Id × Ty)} {env : Env} {Γe : List (Id × Ty)} {enve : Env}
    {M : SmtModel} (h : LamIn D Γ env Γe enve M) (hV : VarsOk D Γ env M) :
    VarsOk D Γ enve M := by
  intro x T hx w hw
  rw [h.agree x T hx] at hw
  exact hV x T hx w hw

/-- The variables of the query are of their types in the environment of a lambda where they are in
their own. -/
theorem LamIn.tyQ {Γ : List (Id × Ty)} {env : Env} {Γe : List (Id × Ty)} {enve : Env}
    {M : SmtModel} (h : LamIn D Γ env Γe enve M) (hE : EnvTy D Γ env) :
    EnvTy D Γ enve := by
  intro x T hx w hw
  rw [h.agree x T hx] at hw
  exact hE x T hx w hw

/-- A lambda of `lamEnvs` is that of `LamClos` in a model where the variables of the query agree
and the codes of the lambdas that are not variables are their closures. -/
theorem lamClos_of {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {Lc : List Equation}
    {q : Equation × List (Id × Ty) × Env} (_hq : q ∈ lamEnvs Γ env Lc)
    (hc : LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) (hV : VarsOk D Γ env M)
    (hk : LamCodes D Γ env Lc M) : LamClos D S Γ env M q.2.1 q.2.2 q.1 := by
  have hVe := varsOk_lamEnv hc hV hk
  refine ⟨?_, ⟨hc.ty, hVe, hc.sub, hc.agree, hc.tys⟩⟩
  obtain ⟨c, C, xs, s, hps, hs, happ, hsn, hsp, hsr, hnd, hfr, hty, hpe, hterm, hvals, hclo,
    hcΓ⟩ := hc.core
  refine ⟨c, C, xs, s, hps, hs, happ, hsn, hsp, hsr, hnd, hfr, hty, hpe, hterm, hvals, hclo,
    ?_, hcΓ⟩
  cases hl : q.2.1.lookup c with
  | none =>
    have hΓ : Γ.lookup c = none := by
      cases hg : Γ.lookup c with
      | none => rfl
      | some T =>
        have := hc.sub c T hg
        rw [hl] at this
        cases this
    have hcode : codeOf Γ q.1 = some (c, C) := by
      unfold codeOf
      rw [hps]
      simp [hΓ]
    obtain ⟨h1, h2⟩ := hc.own c C hcode
    have h := hk c C h1 _ h2
    simp only [closOf1, hps] at h
    exact h
  | some C' =>
    obtain ⟨rfl, cv, hcv, heq⟩ := hcΓ C' hl
    exact (hVe c C' hl cv hcv).trans heq

/-- Function values of the type of the first parameter of the dispatcher `s` that have the same
results at every list of arguments and every fuel are the same value of Logos: the coding gives
one integer to closures that applying them doesn't tell apart. The coding by the closures with the
same values does (`trV_eq_of_fapply_eq` of `Inox/Extensional.lean`); the coding by the classes of
equivalent closures doesn't, as two closures that are written differently are in different
classes. -/
def AppExt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) : Prop :=
  ∀ T f g, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    (∀ n vs, fapply G O P n f vs = fapply G O P n g vs) → trV D f = trV D g

/-- `AppExt` of each dispatcher of `S`. -/
def AppExts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) : Prop :=
  ∀ s ∈ S, s.app = true → AppExt G O P D s

/-- The variables of the parameters of a lambda and of the query agree with the model where the
constants of the parameters are the arguments, in the environment of the application of its
closure, where the first parameter is the variable of the lambda. -/
theorem varsOk_closure {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    {M : SmtModel} (hVars : VarsOk D Γ (.Env tys vars) M) {c : Id} {C : Ty}
    {xs : List (Id × Ty)} (hpnd : c ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup)
    {k w : Value}
    (hcΓ : ∀ C', Γ.lookup c = some C' → C' = C ∧ ∃ cv,
      lookup_var (env_vars (.Env tys vars)) c = .Ok cv ∧ trV D cv = trV D k)
    (hwc : trV D w = trV D k) {ws : List Value}
    (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs) {bs : List Binding}
    (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs) :
    VarsOk D (xs ++ Γ) (.Env tys (append_env bs vars))
      (setConsts M (bindValues (ptys D ((c, C) :: xs)) ((w :: ws).map (trV D)))) := by
  intro y U hy u' hu'
  simp only [env_vars] at hu'
  simp only [__smtx_model_eval]
  rw [lookup_setConsts]
  simp only [ptys, List.map_cons, bindValues, List.zipWith_cons_cons, bindingOf,
    List.find?_cons]
  rcases bound_cases hxs y with ⟨T, u'', h1, _, h3⟩ | ⟨h1, h2⟩
  · rw [lookup_append_some h1] at hy
    cases hy
    rw [lookup_bind_found vars hbs h3] at hu'
    cases hu'
    have hyc : (nm c == nm y) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hcy
      have := nm_inj hcy
      subst this
      exact hpnd.1 (List.mem_map.mpr
        ⟨(c, U), (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩)
    simp only [hyc, Bool.false_and]
    have := bindingOf_bounds_found (D := D) (f := trV D) hpnd.2 h3
    rw [← bindValues_triples] at this
    simp only [ptys, bindValues, bindingOf] at this
    rw [this]
  · rw [lookup_append_none h1] at hy
    rw [lookup_bind_not vars hbs h2] at hu'
    by_cases hyc : y = c
    · subst hyc
      obtain ⟨rfl, cv, hcv, hck⟩ := hcΓ U hy
      simp only [env_vars] at hcv
      rw [hcv] at hu'
      cases hu'
      simp only [beq_self_eq_true, Bool.and_self]
      exact hwc.trans hck.symm
    · have hne : (nm c == nm y) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => hyc (nm_inj h).symm
      simp only [hne, Bool.false_and]
      have hnone := bindingOf_bounds_none (D := D) (ps := xs) (ws := ws.map (trV D))
        (a := nm y) (trT D U) (fun h => h2 (by
          obtain ⟨q, hq, he⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨q, hq, nm_inj he⟩))
      rw [← bindValues_triples] at hnone
      simp only [ptys, bindValues, bindingOf] at hnone
      rw [hnone]
      have := hVars y U hy u' hu'
      simpa only [__smtx_model_eval] using this

set_option maxHeartbeats 1000000 in
/-- An instance of the equation of a lambda that is the closure of its body, at an application
that evaluation goes through, holds: the application is one of a value that is the same value of
Logos as the closure, so the closure has a result at the arguments, the value of its body, which
is the same value of Logos. -/
theorem lamClos0_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Lc : List Equation}
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) {φ : SmtTerm}
    (h : p.lamClos0 J Lc φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamClos0 at h
  split at h
  · next g lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hreach⟩, e, he, ⟨hinst, hhead⟩, hfirst⟩ := h
    obtain ⟨Γe, enve, hqm⟩ := mem_lamEnvs (env := env) (Γ := Γ) he
    obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
      -, hclo, hcM, hcΓ⟩, hI⟩ := hL _ hqm
    simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
    obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
    have hs' : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
        (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
        (__eo_to_smt e.term) := by
      rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · rw [hbg, hs', hterm, eval_eq_term]
      obtain ⟨b, hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
      rw [hb']
      cases b <;> rfl
    rw [hbg]
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
    obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
      called_of_reachedBy hO hTW hty hS hP hE hM hJ hK hreach
    subst hl
    simp only [lhsOf, hterm, smtHead_spine, smtHead] at hhead
    have hss : s0 = s' :=
      sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
    subst hss
    have hvs0 := hvs
    replace hvs : List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
    have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    -- the call is an application of its first argument
    rcases sres_cases hP hs0 hcall with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
    · rw [happ] at hf; cases hf
    rw [hs', hterm, eval_eq_term]
    simp only [smtArgs_spine, smtArgs, List.nil_append] at hfirst hs' ⊢
    rw [hus, hpe]
    obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs
    have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
      have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
        simp [ptys, List.map_map, Function.comp_def]
      rw [this]
      exact hpnd.map (fun _ _ h => nm_inj h)
    have hlen : ((w :: ws).map (trV D)).length = (ptys D (sigOf e).params).length := by
      simpa [ptys] using hvs.length_eq
    have hlc := eval_consts M (ptys D (sigOf e).params) ((w :: ws).map (trV D)) [] hnd hlen
      (by simp)
    rw [List.nil_append] at hlc
    rw [eval_spine _ _ _ rfl, hlc, hhd,
      (hcallsT n (hM.calls n)).2.1 _ hs0 happ w ws v hvs0 hca]
    -- the first argument is the same value of Logos as the closure
    rw [hpe, hps] at hfirst
    cases us with
    | nil => simp at hus
    | cons u us =>
    simp only [ptys, List.map_cons, decide_eq_true_eq] at hfirst
    simp only [List.map_cons, List.cons.injEq] at hus
    have hwc : trV D w = trV D (.ClosureV (lamParams xs) (bodyOf e) enve) := by
      rw [← hus.1, hfirst]
      exact hcM
    rw [hps] at hvs
    simp only [List.map_cons] at hvs
    cases hvs with
    | cons hwC hws =>
    obtain ⟨m, v0, hv0, hvv⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) enve) ws
      hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
      (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc]) hca
    have hEe := hI.ty
    have hVe := hI.vars
    cases enve with
    | Env tys vars =>
    rw [fapplyA] at hv0
    split at hv0
    · cases hv0
    rw [param_ids_lamParams] at hv0
    split at hv0
    case h_2 => cases hv0
    case h_3 => cases hv0
    next bs hbs =>
    have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
      List.forall₂_map_right_iff.mp hws
    have hEb := envTy_bounds hEe hxs hbs
    rw [hps] at hpnd
    simp only [List.map_cons, List.nodup_cons] at hpnd
    have hV1 : VarsOk D (xs ++ Γe) (.Env tys (append_env bs vars))
        (setConsts M (bindValues (ptys D (sigOf e).params) ((w :: ws).map (trV D)))) := by
      intro y U hy u' hu'
      simp only [env_vars] at hu'
      simp only [__smtx_model_eval]
      rw [lookup_setConsts, hps]
      simp only [ptys, List.map_cons, bindValues, List.zipWith_cons_cons, bindingOf,
        List.find?_cons]
      rcases bound_cases hxs y with ⟨T, u'', h1, _, h3⟩ | ⟨h1, h2⟩
      · rw [lookup_append_some h1] at hy
        cases hy
        rw [lookup_bind_found vars hbs h3] at hu'
        cases hu'
        have hyc : (nm c == nm y) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hcy
          have := nm_inj hcy
          subst this
          exact hpnd.1 (List.mem_map.mpr
            ⟨(c, U), (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩)
        simp only [hyc, Bool.false_and]
        have := bindingOf_bounds_found (D := D) (f := trV D) hpnd.2 h3
        rw [← bindValues_triples] at this
        simp only [ptys, bindValues, bindingOf] at this
        rw [this]
      · rw [lookup_append_none h1] at hy
        rw [lookup_bind_not vars hbs h2] at hu'
        by_cases hyc : y = c
        · subst hyc
          obtain ⟨rfl, cv, hcv, hck⟩ := hcΓ U hy
          simp only [env_vars] at hcv
          rw [hcv] at hu'
          cases hu'
          simp only [beq_self_eq_true, Bool.and_self]
          exact hwc.trans hck.symm
        · have hne : (nm c == nm y) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun h => hyc (nm_inj h).symm
          simp only [hne, Bool.false_and]
          have hnone := bindingOf_bounds_none (D := D) (ps := xs) (ws := ws.map (trV D))
            (a := nm y) (trT D U) (fun h => h2 (by
              obtain ⟨q, hq, he⟩ := List.mem_map.mp h
              exact List.mem_map.mpr ⟨q, hq, nm_inj he⟩))
          rw [← bindValues_triples] at hnone
          simp only [ptys, bindValues, bindingOf] at hnone
          rw [hnone]
          have := hVe y U hy u' hu'
          simpa only [__smtx_model_eval] using this
    obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (m - 1)) hbty _ _ hEb hv0
    rw [hvM _ hwf' (hcallsT (m - 1) (hM.calls (m - 1))) hV1, hvv, eval_eq_self hS.data hvT]
    rfl
  · simp at h

/-- `(=> g ψ)` gives `(=> g (=> h ψ))` for a Boolean `h`, where `ψ` is an equation. -/
theorem eval_imp_guard (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {g h x y : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (hh : __smtx_typeof h = .Bool)
    (h0 : __smtx_model_eval M (.imp g (.eq x y)) = .Boolean true) :
    __smtx_model_eval M (.imp g (.imp h (.eq x y))) = .Boolean true := by
  change __smtx_model_eval_imp (__smtx_model_eval M g)
    (__smtx_model_eval M (.eq x y)) = _ at h0
  show __smtx_model_eval_imp (__smtx_model_eval M g)
    (__smtx_model_eval_imp (__smtx_model_eval M h) (__smtx_model_eval M (.eq x y))) = _
  obtain ⟨bg, hbg⟩ := eval_bool hty hw hg
  obtain ⟨bk, hbk⟩ := eval_bool hty hw hh
  obtain ⟨be, hbe⟩ : ∃ b, __smtx_model_eval M (.eq x y) = .Boolean b := by
    show ∃ b, __smtx_model_eval_eq _ _ = _
    unfold __smtx_model_eval_eq
    split <;> exact ⟨_, rfl⟩
  rw [hbg, hbe] at h0
  rw [hbg, hbk, hbe]
  cases bg <;> cases bk <;> cases be <;> first | rfl | exact h0

/-- An instance of an equation of the applications of a lambda at a call that gives a value
holds, guarded or not by whether the application fails. -/
theorem lamEq_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Ls : List Equation} (hNA : Ls ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {φ : SmtTerm}
    (h : p.lamEq D Γ J Ls φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamEq at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact lamEq0_sound hO hTW hty hS hP hNA hE hM hJ hL h
  · split at h
    · next g k ψ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 := lamEq0_sound hO hTW hty hS hP hNA hE hM hJ hL h.2
      unfold Paths.lamEq0 at h
      split at h
      · next g' lhs rhs heq =>
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact eval_imp_guard hty hM.wf h.2.1.1 h.1 h0
      · simp at h
    · simp at h

/-- `lamClos0_sound`, also for the instances that only hold unless the application fails. -/
theorem lamClos_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Lc : List Equation}
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) {φ : SmtTerm}
    (h : p.lamClos J Lc φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamClos at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact lamClos0_sound hO hTW hty hS hP hE hM hJ hL h
  · split at h
    · next g k ψ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 := lamClos0_sound hO hTW hty hS hP hE hM hJ hL h.2
      unfold Paths.lamClos0 at h
      split at h
      · next g' lhs rhs heq =>
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact eval_imp_guard hty hM.wf h.2.1.1 h.1 h0
      · simp at h
    · simp at h

/-- The literal of the failure of an application that evaluation goes through is false: the
application has a value, and the function of the failures of applications is true only where
they have none (`FailSig`). -/
theorem failsAt_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : p.failsAt D S J K c = true) : __smtx_model_eval M c = SmtValue.Boolean false := by
  simp only [Paths.failsAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, ⟨hdc, hsp⟩, sF, hsF, ⟨hfail, hhF⟩, s, hs, ⟨happ, hty'⟩, hreach⟩ := h
  have hps := tysBeq_eq _ _ hty'
  obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
    called_of_reachedBy hO hTW hty hS hP hE hM hJ hK hreach
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs'S (nm_inj (uconst_inj hhead))
  subst hss
  rcases sres_cases hP hs hcall with ⟨hf, -⟩ | ⟨-, f, xs, rfl, hca⟩
  · rw [happ] at hf; cases hf
  have hcF := (hM.calls 1).2.2 sF hsF hfail f xs (hps ▸ hvs)
  rw [decide_eq_false (fun h : Fails G O P f xs => h n v hca)] at hcF
  have hev : __smtx_model_eval M d.2 = SmtValue.Boolean false := by
    rw [← hsp, hhF, eval_spine _ _ _ rfl, hargs, hus, hcF]
  rw [← hdc]
  exact Inox.eval_eq_bool (hM.defs d hd) hev

/-- A fact that `Paths.unreach` accepts holds. -/
theorem unreach_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {φ : SmtTerm}
    (h : p.unreach D S J φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.unreach at h
  split at h
  · next g c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hc⟩, h⟩ := h
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    obtain ⟨bc, hbc⟩ := eval_bool hty hM.wf hc
    cases bg
    · simp only [__smtx_model_eval, hbg, hbc]
      cases bc <;> rfl
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound g true hbg)) hM.known)
    have hf := failsAt_sound hO hTW hty hS hP hE hM hJ hK h
    simp only [__smtx_model_eval, hbg, hf]
    rfl
  · next c =>
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound (M := M) (.Boolean true) true rfl)) hM.known)
    have hf := failsAt_sound hO hTW hty hS hP hE hM hJ hK h
    simp only [__smtx_model_eval, hf]
    rfl
  · cases h

/-- The values of the applications of a function of failures to a lambda: where they are, they
say whether the body of the equation of the lambda gets no value: it gets none where they are
true, and one where they are false at arguments of the types of its parameters. -/
def FailOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (Ls : List Equation) (Fl : List SmtTerm) : Prop :=
  ∀ F ∈ Fl, ∀ s ∈ S, F = .UConst (nm s.name) (s.toDef D).ty → ∀ e ∈ Ls, ∀ x,
    Γ.lookup x = some .IntegerType → e.params.head? = some (nm x, .Int) →
    ∃ c, lookup_var (env_vars env) x = .Ok c ∧ ∀ ws,
      List.Forall₂ (HasV D) (c :: ws) (s.params.map Prod.snd) →
      (∃ n b, fcall G O P n s.name [] [] (c :: ws) = .Ok (.BoolV b)) ∧
      ∀ n b, fcall G O P n s.name [] [] (c :: ws) = .Ok (.BoolV b) →
        ∀ bs, bind_all ((sigOf e).params.map Prod.fst) (c :: ws) = .Ok bs →
          (b = true → ∀ m v, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) ≠ .Ok v) ∧
          (List.Forall₂ (HasV D) (c :: ws) ((sigOf e).params.map Prod.snd) → b = false →
            ∃ m v, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v)

/-- The witnesses hold: where the values of the two lambdas differ, their applications at the
values of the arguments fail differently, or don't fail and the value of whether they differ is
true. -/
def WitOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env)
    (Ws : List Wit) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cs cd n ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
    lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
    fcall G O P n w.1.name [] [] (ca :: cs) = .Ok (.BoolV ba) ∧
    fcall G O P n w.1.name [] [] (cb :: cs) = .Ok (.BoolV bb) ∧
    (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)

/-- An assumption that the body of a call that gives a value goes through holds. -/
theorem assumesBody_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {ψ c' : SmtTerm} (hpar : Called G O P D S M c') (h : assumesBody D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, Bool.and_eq_true, decide_eq_true_eq, smtHead_spine, smtArgs_spine,
    smtHead, smtArgs, List.nil_append] at h
  obtain ⟨⟨⟨hhead, hparams⟩, hr⟩, hnb⟩ := h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨_, _, h | ⟨x, T, q, _, _, rfl, _⟩ | ⟨ps, q, hl, _, _, _, rfl, _⟩⟩ :=
    assumed_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  · exact h.2
  · simp [tr, exs, ptys, paramPairs, substSmt, noBinder] at hnb
  · match ps, hl with
    | _ :: _ :: _, _ => simp [tr, exs, ptys, paramPairs, paramPairs_map, substSmt, noBinder] at hnb

theorem mem_bindParams_snd : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm}
    {e : native_String × SmtType × SmtTerm}, e ∈ bindParams ps us → e.2.2 ∈ us
  | [], _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h
  | _ :: ps, u :: us, e, h => by
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindParams_snd (ps := ps) h)

/-- Where a universal quantifier that a body assumes is true for Inox, its body is true in the
model where the parameters of the function have the values of the call and its variable a value
of its sort. -/
theorem bodyForall_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) {s : Sig} (hs : s ∈ S) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {bs : List Binding}
    (hbs : bind_all (s.params.map Prod.fst) vs = .Ok bs) {x : Id} {T : Ty} {q : Expr}
    (hB : QBinder D S x T) (hRT : smtNoReal (trT D T) = true)
    (hq : HasTy D S ((x, T) :: s.params) q .BooleanType)
    (hF : asmC G O P (Env.Env (bind_types [] [] []) bs) [.Param x T] q = some true)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) {w : SmtValue}
    (hwT : __smtx_typeof_value w = trT D T) {uc : SmtUSortDom}
    (hwc : __smtx_value_canonical uc w = true) :
    __smtx_model_eval (setConsts M (bindValues ((nm x, trT D T) :: ptys D s.params)
      (w :: vs.map (trV D)))) (tr D S ((x, T) :: s.params) q) = SmtValue.Boolean true := by
  obtain ⟨u, rfl, huT, hun⟩ := value_of_typeof hS.data hB hRT hwT hwc
  have hu := (has_type_iff hO hS.data hP.data hpl hB
    (capture (Env.Env (bind_types [] [] []) bs) (.Forall [.Param x T] (.BooleanLiteral true))) u).mpr
    ⟨huT, hun⟩
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro y U hy v hv
    obtain ⟨u', hu', hu'T⟩ := bind_lookup s.params vs bs hbs hvs y U hy
    rw [lookup_var_det hv hu']; exact hu'T
  rcases Inox.FLocal.asmC_inv hO hF with ⟨hF, _⟩ | ⟨_, h3⟩
  · cases hF
  · obtain ⟨k, hi⟩ := h3 [u] fun _ =>
      ((pht_one hO P _ x T [u] (qbinder_wf hS.data hP.data hpl hB)).2 ⟨u, rfl, hu⟩)
    · replace hi := Inox.FMono.ftinstance_bool hi (by
        rw [instance_one]
        exact bool_of_ev (ev hO hty hS hP.data (call_ty' hO hty hS hP k) hq)
          (envTy_bound hE huT))
      rw [instance_one] at hi
      let s' : Sig := { s with params := (x, T) :: s.params }
      have hfr : ∀ p ∈ s'.params, ∀ s'' ∈ S, p.1 ≠ s''.name := by
        intro p hp s'' hs''
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hB.fresh s'' hs''
        · exact hS.fresh s hs p hp s'' hs''
      have hvs' : List.Forall₂ (HasV D) (u :: vs) (s'.params.map Prod.snd) := .cons huT hvs
      obtain ⟨hw', hc', hV'⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
      have hb' : bind_all (s'.params.map Prod.fst) (u :: vs) = .Ok (.Binding x u :: bs) := by
        simp [s', bind_all, hbs]
      obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP k) hq _ _
        (envTy_bound hE huT) hi
      exact hM _ hw' (hc' k (hc k)) (hV' _ hb')

/-- An instance of a universal quantifier that a body assumes, where evaluation goes through the
assumption in a call that gives a value, holds, in a program without refinements. -/
theorem bodyInstB_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {ψ c' : SmtTerm} (hpar : Called G O P D S M c') (h : bodyInstB D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [bodyInstB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnv, e, he, ⟨hhead, hparams⟩, a, _, h⟩ := h
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead, smtArgs,
    List.nil_append] at hhead hparams hnv h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  have hnvσ : ∀ q ∈ bindParams e.params us, noVarB q.2.2 = true :=
    fun q hq => hnv _ (mem_bindParams_snd hq)
  have hWB : BinderFree (substSmt (bindParams e.params us)) :=
    fun t ht => noBinder_substSmt (fun q hq => noBinder_of_noVarB _ (hnvσ q hq)) t ht
  obtain ⟨hr, hm⟩ := h
  split at hm
  · next s T b hφ =>
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨kc, _, ⟨hRT, hpk⟩, rfl⟩ := hm
    obtain ⟨bs, hbs, hA⟩ :=
      assumed_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
    rcases hA with ⟨hnb, _⟩ | ⟨x, T', q, hB, hq, hφ', hF⟩ | ⟨ps, q, hl, _, _, _, hφ', _⟩
    · have := hnb hWB
      rw [hφ] at this
      simp [noBinder] at this
    · rw [hφ, tr_forall] at hφ'
      simp only [substSmt, boundSubst, ptys, List.map, SmtTerm.not.injEq,
        SmtTerm.exists.injEq] at hφ'
      obtain ⟨rfl, rfl, rfl⟩ := hφ'
      obtain ⟨hσk, hk⟩ := params_of_paramsB hty hw hpk
      rw [substVar_subst _ _ _ hnvσ _ (noVarB_tr hq)]
      have hb := List.forall₂_cons.mp hk
      rw [eval_subst (by simpa [bindParams] using hσk) M _ (noBinder_tr hq)]
      have hbv : bindingValues M ((nm x, trT D T', SmtTerm.UConst kc.1 kc.2) ::
          bindParams e.params us) = bindValues ((nm x, trT D T') :: ptys D (sigOf e).params)
            (__smtx_model_eval M (.UConst kc.1 kc.2) :: vs.map (trV D)) := by
        rw [← hpe, ← hus]
        simp only [bindingValues, List.map_cons, bindValues, List.zipWith_cons_cons]
        have := bindingValues_bindParams M e.params us
        simp only [bindingValues, bindValues] at this
        rw [this]
      rw [hbv]
      exact bodyForall_at hO hty hS hP hpl hs hvs hbs hB hRT hq hF hw hcalls hb.1.1 hb.1.2
    · rw [hφ] at hφ'
      match ps, hl with
      | _ :: _ :: _, _ => simp [tr, exs, ptys, paramPairs, paramPairs_map, substSmt] at hφ'
  · simp at hm

/-- A clause that states an instance of a universal quantifier that a body assumes, where the
guard of the call holds, is true, in a program without refinements. -/
theorem bodyInst_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {φ : SmtTerm} (h : p.bodyInst D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.bodyInst at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, q, hq, hk, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      have hpar := hJ q hq (hK _ (known_mem hk))
      have hψv : __smtx_model_eval M ψ = SmtValue.Boolean true := by
        rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · exact bodyInstB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha
        · obtain ⟨h', ψ', rfl⟩ : ∃ h' ψ', ψ = .imp h' ψ' := by
            cases ψ <;> simp_all
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          have hψ' := bodyInstB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha.2
          show __smtx_model_eval_imp (__smtx_model_eval M h') (__smtx_model_eval M ψ') = _
          rw [hψ']
          exact eval_imp_true hty hM.wf ha.1
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

/-- A clause that states an assumption of a call whose guard holds is true. -/
theorem assumed_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {φ : SmtTerm} (h : p.assumed D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.assumed at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, q, hq, hk, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      rw [assumesBody_sound hO hty hS hP hE hM.wf hM.calls hK
        (hJ q hq (hK _ (known_mem hk))) ha]
      exact eval_imp_true hty hM.wf hg
  · simp at h

mutual
/-- The terms of the predicate have the values of their variables. -/
theorem eval_trP {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hσ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ (e : Expr) {v : Value}, pevalE ρ e = some v → __smtx_model_eval M (trP σ e) = trV D v
  | .IntegerLiteral i, v, h => by
    simp only [pevalE, Option.some.injEq] at h; subst h; simp [trP, __smtx_model_eval, trV]
  | .BooleanLiteral b, v, h => by
    simp only [pevalE, Option.some.injEq] at h; subst h; simp [trP, __smtx_model_eval, trV]
  | .Variable x, v, h => by
    obtain ⟨u, hu, hv⟩ := hσ x v h
    simp [trP, hu, hv]
  | .LessThan a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_lt, native_zlt]
    · cases h
  | .GreaterThan a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt]
    · cases h
  | .LessEquals a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_leq, native_zleq, SmtValue.Boolean.injEq]
      rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm
    · cases h
  | .GreaterEquals a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_geq, __smtx_model_eval_leq, native_zleq, SmtValue.Boolean.injEq]
      rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm
    · cases h
  | .Not a, v, h => by
    simp only [pevalE] at h
    split at h
    · next b ha =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, trV, __smtx_model_eval_not,
        native_not]
    · cases h
  | .Plus a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_plus, native_zplus]
    · cases h
  | .Minus a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval__, native_zplus, native_zneg, Int.sub_eq_add_neg]
    · cases h
  | .Times a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_mult, native_zmult]
    · cases h
  | .Equals a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_eq, native_veq]
    · next m k ha hb =>
      cases h
      cases m <;> cases k <;> simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_eq, native_veq]
    · cases h
  | .Implies a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next c d ha hb =>
      cases h
      cases c <;> cases d <;>
        simp [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
          __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
    · cases h
  | .And es, v, h => by
    simp only [pevalE] at h
    simp only [trP]
    exact eval_trPAnd hσ es h
  | .Or es, v, h => by
    simp only [pevalE] at h
    simp only [trP]
    exact eval_trPOr hσ es h
  | .IfExpr c a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next hc =>
      simp [trP, __smtx_model_eval, eval_trP hσ c hc, eval_trP hσ a h, trV, __smtx_model_eval_ite]
    · next hc =>
      simp [trP, __smtx_model_eval, eval_trP hσ c hc, eval_trP hσ b h, trV, __smtx_model_eval_ite]
    · cases h
  | .Assume c a, v, h => by
    simp only [pevalE] at h
    split at h
    · simp only [trP]
      exact eval_trP hσ a h
    · cases h

theorem eval_trPOr {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hσ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ (es : List Expr) {v : Value}, pevalOr ρ es = some v →
      __smtx_model_eval M (trPOr σ es) = trV D v
  | [], v, h => by
    simp only [pevalOr, Option.some.injEq] at h; subst h; simp [trPOr, __smtx_model_eval, trV]
  | e :: es, v, h => by
    simp only [pevalOr] at h
    split at h
    · next c d ha hb =>
      cases h
      simp only [trPOr, __smtx_model_eval, eval_trP hσ e ha, eval_trPOr hσ es hb, trV]
      cases c <;> cases d <;> rfl
    · cases h

theorem eval_trPAnd {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hσ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ (es : List Expr) {v : Value}, pevalAnd ρ es = some v →
      __smtx_model_eval M (trPAnd σ es) = trV D v
  | [], v, h => by
    simp only [pevalAnd, Option.some.injEq] at h; subst h; simp [trPAnd, __smtx_model_eval, trV]
  | e :: es, v, h => by
    simp only [pevalAnd] at h
    split at h
    · next c d ha hb =>
      cases h
      simp only [trPAnd, __smtx_model_eval, eval_trP hσ e ha, eval_trPAnd hσ es hb, trV]
      cases c <;> cases d <;> rfl
    · cases h
end

/-- The values of the parameters, and those of their arguments. -/
theorem lookup_zip_vals {M : SmtModel} {D : List Data} (x : Id) :
    ∀ (xs : List Id) (us : List SmtTerm) (vs : List Value),
      us.map (__smtx_model_eval M) = vs.map (trV D) →
      ((∀ w, (xs.zip vs).lookup x = some w → ∃ u, (xs.zip us).lookup x = some u ∧
          __smtx_model_eval M u = trV D w) ∧
        ∀ u, (xs.zip us).lookup x = some u → ∃ w, (xs.zip vs).lookup x = some w ∧
          __smtx_model_eval M u = trV D w) ∧
        ((xs.zip vs).lookup x = none ↔ (xs.zip us).lookup x = none)
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | z :: xs, u :: us, w :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := lookup_zip_vals x xs us vs h.2
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hx : (x == z) = true
    · simp only [hx, Option.some.injEq]
      exact ⟨⟨fun w' hw => ⟨u, rfl, hw ▸ h.1⟩, fun u' hu => ⟨w, rfl, hu ▸ h.1⟩⟩,
        by simp⟩
    · simp only [Bool.not_eq_true] at hx
      simp only [hx]
      exact ⟨⟨h1, h2⟩, h3⟩

theorem lookup_snoc_vals {M : SmtModel} {D : List Data} {xs : List Id} {us : List SmtTerm}
    {vs : List Value} (h : us.map (__smtx_model_eval M) = vs.map (trV D)) (y : Id) {t : SmtTerm}
    {v : Value} (ht : __smtx_model_eval M t = trV D v) :
    ∀ x w, (xs.zip vs ++ [(y, v)]).lookup x = some w → ∃ u,
      (xs.zip us ++ [(y, t)]).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  obtain ⟨⟨h1, _⟩, h3⟩ := lookup_zip_vals x xs us vs h
  rw [List.lookup_append] at hw ⊢
  cases hl : (xs.zip vs).lookup x with
  | some w' =>
    rw [hl] at hw
    cases hw
    obtain ⟨u, hu, hv⟩ := h1 _ hl
    exact ⟨u, by rw [hu]; rfl, hv⟩
  | none =>
    rw [hl] at hw
    rw [h3.mp hl]
    simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at hw ⊢
    by_cases hx : (x == y) = true
    · simp only [hx, Option.some.injEq] at hw ⊢
      exact ⟨t, rfl, hw ▸ ht⟩
    · simp only [Bool.not_eq_true] at hx
      simp [hx] at hw

/-- The values of the parameters and those of more variables, and their terms. -/
theorem lookup_append_vals {M : SmtModel} {D : List Data} {xs : List Id} {us : List SmtTerm}
    {vs : List Value} (h : us.map (__smtx_model_eval M) = vs.map (trV D))
    {ρ : List (Id × Value)} {σ : List (Id × SmtTerm)}
    (hρ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ x w, (xs.zip vs ++ ρ).lookup x = some w → ∃ u,
      (xs.zip us ++ σ).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  obtain ⟨⟨h1, _⟩, h3⟩ := lookup_zip_vals x xs us vs h
  rw [List.lookup_append] at hw ⊢
  cases hl : (xs.zip vs).lookup x with
  | some w' =>
    rw [hl] at hw
    cases hw
    obtain ⟨u, hu, hv⟩ := h1 _ hl
    exact ⟨u, by rw [hu]; rfl, hv⟩
  | none =>
    rw [hl] at hw
    rw [h3.mp hl]
    simp only [Option.none_or] at hw ⊢
    exact hρ x w hw

theorem lookup_cons_vals {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hρ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) (y : Id) {t : SmtTerm} {v : Value}
    (ht : __smtx_model_eval M t = trV D v) :
    ∀ x w, ((y, v) :: ρ).lookup x = some w → ∃ u,
      ((y, t) :: σ).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  simp only [List.lookup_cons] at hw ⊢
  by_cases hx : (x == y) = true
  · simp only [hx, Option.some.injEq] at hw ⊢
    exact ⟨t, rfl, hw ▸ ht⟩
  · simp only [Bool.not_eq_true] at hx
    simp only [hx] at hw ⊢
    exact hρ x w hw

/-- The values of the variables of the query that the predicates mention, and their constants. -/
theorem lookup_outer_vals {M : SmtModel} {D : List Data} {Γ : List (Id × Ty)} {env : Env}
    (hV : VarsOk D Γ env M) : ∀ {os : List (Id × Id)} {ρo : List (Id × Value)},
    OuterV env os ρo → os.all (fun o => (Γ.lookup o.2).isSome) = true →
    ∀ x w, ρo.lookup x = some w → ∃ u, (outerTerms D Γ os).lookup x = some u ∧
      __smtx_model_eval M u = trV D w
  | [], _, h, _, x, w, hw => by cases h; simp at hw
  | o :: os, _, h, hall, x, w, hw => by
    cases h with
    | @cons _ q _ ρo hq hr =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hall.1
      refine lookup_cons_vals (y := o.1) (v := q.2) (lookup_outer_vals hV hr hall.2) ?_ x w
        (by rw [← hq.1]; exact hw)
      simp only [hT]
      exact hV _ _ hT _ hq.2

/-- What `Paths.refined` accepts holds. -/
theorem refined_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Rr : List ResultRef} (hNA : Rr ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hRr : RrOk G O P D S Rr)
    {φ : SmtTerm} (h : p.refined D S J Rr φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.refined at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, e, he, d, hd, ⟨⟨⟨⟨hhead, hlen⟩, hgd⟩, hpsi⟩, hreach⟩⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨s, hs, us, vs, hc, hus, hvs, n, v, hv⟩ :=
        called_of_reachedBy hO hTW hty hS hP hEnv hM hJ hK hreach
      rw [hc, smtHead_spine] at hhead
      simp only [smtHead, decide_eq_true_eq] at hhead
      have hname : s.name = e.g := nm_inj hhead
      have hargs : smtArgs d.2 = us := by rw [hc, smtArgs_spine]; simp [smtArgs]
      rw [hargs] at hlen hgd hpsi
      have hvlen : vs.length = e.xs.length := by
        rw [← hlen, ← List.length_map (f := trV D), ← hus, List.length_map]
      have hcv : __smtx_model_eval M d.2 = trV D v := by
        rw [hc, eval_spine M _ _ rfl, hus]
        exact (hM.calls n).sres hs hvs hv
      replace hv := hv.call_of (hNA (List.ne_nil_of_mem he) _ hs)
      rw [hname] at hv
      have hp : pevalE (e.xs.zip vs ++ [(e.y, v)]) e.p = some (.BoolV true) := by
        have hr := hRr e he s hs hname n vs v hvs hv hvlen
        unfold guardB at hgd
        split at hgd
        · next hnone => rw [hnone] at hr; exact hr
        · next x h' hsome =>
          rw [hsome] at hr
          obtain ⟨⟨m, w, hw⟩, hall⟩ := hr
          split at hgd
          · next u sh hu hsh =>
            simp only [decide_eq_true_eq] at hgd
            obtain ⟨hpar, hshp, rfl⟩ := hgd
            obtain ⟨hsh', hshn⟩ := findSig_spec hsh
            obtain ⟨⟨_, h2⟩, _⟩ := lookup_zip_vals (M := M) (D := D) x e.xs us vs hus
            obtain ⟨w', hw', hu'⟩ := h2 _ hu
            have hcall := (hM.calls m).1 sh hsh' hshp [] [] w (by rw [hpar]; exact .nil)
              (by rw [hshn]; exact hw)
            simp only [List.map_nil, applyAll, hshn] at hcall
            exact hall m w hw w' hw' (hu'.symm.trans hcall)
          · cases hgd
      have hψt : __smtx_model_eval M ψ = .Boolean true := by
        rcases hpsi with hpsi | ⟨hd1, hd1r, hpsi⟩
        · rw [hpsi]
          exact eval_trP (lookup_snoc_vals hus e.y hcv) e.p hp
        · have hdd := hM.defs d hd
          simp only [__smtx_model_eval] at hdd
          rw [eval_eq_veq (by rw [(hty.1 M d.1 hM.wf hd1).1]; exact hd1r)] at hdd
          simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hdd
          rw [hpsi]
          exact eval_trP (lookup_snoc_vals hus e.y (hdd.trans hcv)) e.p hp
      rw [hbg, hψt]
      rfl
  · simp at h

/-- What `refForm` accepts holds where the refinement holds of the value of the call `d.2` that
`d.1` names. -/
theorem refForm_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {d : SmtTerm × SmtTerm}
    (hd : __smtx_model_eval M (.eq d.1 d.2) = .Boolean true) {D : List Data}
    {pre : List (Id × SmtTerm)} {y : Id} {p : Expr} {σ : List (Id × SmtTerm)}
    {ρ : List (Id × Value)} {v : Value} (hcv : __smtx_model_eval M d.2 = trV D v)
    (hσ : ∀ t, (∀ x w, ρ.lookup x = some w → ∃ u, (pre ++ ((y, t) :: σ)).lookup x = some u ∧
      __smtx_model_eval M u = trV D w) → __smtx_model_eval M t = trV D v →
      __smtx_model_eval M (trP (pre ++ ((y, t) :: σ)) p) = .Boolean true)
    (hρ : ∀ t, __smtx_model_eval M t = trV D v → ∀ x w, ρ.lookup x = some w → ∃ u,
      (pre ++ ((y, t) :: σ)).lookup x = some u ∧ __smtx_model_eval M u = trV D w)
    {ψ : SmtTerm} (h : refForm K d.1 (trP (pre ++ ((y, d.2) :: σ)) p)
      (trP (pre ++ ((y, d.1) :: σ)) p) ψ = true) :
    __smtx_model_eval M ψ = .Boolean true := by
  have hbase : ∀ φ, (decide (φ = trP (pre ++ ((y, d.2) :: σ)) p) ||
      decide (__smtx_typeof d.1 ≠ .None ∧ __smtx_typeof d.1 ≠ .RegLan ∧
        φ = trP (pre ++ ((y, d.1) :: σ)) p)) = true → __smtx_model_eval M φ = .Boolean true := by
    intro φ hφ
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hφ
    rcases hφ with hφ | ⟨hd1, hd1r, hφ⟩
    · rw [hφ]; exact hσ _ (hρ _ hcv) hcv
    · have hdd := hd
      simp only [__smtx_model_eval] at hdd
      rw [eval_eq_veq (by rw [(hty.1 M d.1 hw hd1).1]; exact hd1r)] at hdd
      simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hdd
      rw [hφ]; exact hσ _ (hρ _ (hdd.trans hcv)) (hdd.trans hcv)
  unfold refForm at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hbase ψ (by simpa using h)
  · split at h
    · next b φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hb := hK _ (known_mem h.1)
      have hφ := hbase φ h.2
      simp only [__smtx_model_eval, hb, hφ]
      rfl
    · cases h

/-- A term that `chainB` accepts has a value of its chain. -/
theorem chain_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {z : Id} {w0 : Value}
    (hw0 : lookup_var (env_vars env) z = .Ok w0) :
    ∀ (hs : List Id) (u : SmtTerm), chainB (reachedBy p.eqs p.base p.alls J K) K D Γ z hs u = true →
      ∃ w, __smtx_model_eval M u = trV D w ∧ ChainV G O P D S env z hs w
  | [], u, h => by
    unfold chainB at h
    cases hA : Γ.lookup z with
    | none => rw [hA] at h; simp at h
    | some A =>
      rw [hA] at h
      have hz := hM.vars z A hA w0 hw0
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hu | hu
      · exact ⟨w0, hu ▸ hz, w0, hw0, rfl⟩
      · have he := hK _ (known_mem hu)
        change __smtx_model_eval_eq (__smtx_model_eval M (.UConst (nm z) (trT D A)))
          (__smtx_model_eval M u) = _ at he
        rw [hz, eval_eq_veq (trV_ne_regLan hS.data (hEnv z A hA w0 hw0))] at he
        simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at he
        exact ⟨w0, he.symm, w0, hw0, rfl⟩
  | h' :: hs, u, h => by
    unfold chainB at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hh, hreach⟩, harg⟩ := h
    obtain ⟨sh, hsh, us', vs', hc', hus', hvs', m, w, hw⟩ :=
      called_of_reachedBy hO hTW hty hS hP hEnv hM hJ hK hreach
    rw [hc', smtHead_spine] at hh
    simp only [smtHead] at hh
    have hname' : sh.name = h' := nm_inj (of_decide_eq_true hh)
    have hargs' : smtArgs u = us' := by rw [hc', smtArgs_spine]; simp [smtArgs]
    rw [hargs'] at harg
    cases hus0 : us' with
    | nil => rw [hus0] at harg; simp at harg
    | cons zc rest =>
      rw [hus0] at harg hc' hus'
      obtain ⟨w0', ws, rfl⟩ : ∃ w0' ws, vs' = w0' :: ws := by
        cases vs' with
        | nil => simp at hus'
        | cons a b => exact ⟨a, b, rfl⟩
      obtain ⟨wi, hwi, hci⟩ := chain_sound hO hTW hty hS hP hEnv hM hJ hK hw0 hs zc harg
      simp only [List.map_cons, List.cons.injEq] at hus'
      have hucv : __smtx_model_eval M u = trV D w := by
        rw [hc', eval_spine M _ _ rfl]
        simp only [List.map_cons, hus'.1, hus'.2]
        exact (hM.calls m).sres hsh hvs' hw
      exact ⟨w, hucv, sh, hsh, hname', m, w0', ws, w, hvs', hw, rfl,
        chainV_congr hci (hwi.symm.trans hus'.1)⟩

theorem lookup_zip_val_mem {α : Type} : ∀ {xs : List Id} {vs : List α} {x : Id} {w : α},
    (xs.zip vs).lookup x = some w → w ∈ vs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, v :: vs, x, w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_val_mem h)

/-- The selector of a component of a tuple gives the component. -/
theorem eval_sel_tuple {D : List Data} (hD : DataOk D) {M : SmtModel} {t : SmtTerm}
    {ws : List Value} {Ts : List Ty} (hT : HasV D (.TupleV ws) (.TupleType Ts))
    (ht : __smtx_model_eval M t = trV D (.TupleV ws)) {j : Nat} {w : Value} (hj : ws[j]? = some w)
    {d : Data} (hf : findTuple D (trTs D Ts) = some d) (hs : tupSorts d = some (trTs D Ts)) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl 0 j) t) = trV D w := by
  obtain ⟨vs, hv, hvs⟩ := hasV_tuple hT
  simp only [Value.TupleV.injEq] at hv
  subst hv
  have hlen : ws.length = Ts.length := hvs.length_eq
  simp only [__smtx_model_eval, ht, __smtx_model_eval_dt_sel,
    trV_tuple hD hf hvs, head_applyVs, __smtx_apply_head_value, native_veq, native_ite,
    decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, (tupSorts_spec hs).2]
  simp only [Option.map_some, trTs_eq, List.length_map, Option.getD_some, ← hlen]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl 0) (ws.map (trV D)) j
    (trV D w) (by simp [hj])
  simpa using this

theorem lookup_mem' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next hc => cases h; rw [beq_iff_eq.mp hc]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem selV1_spec {ρx : List (Id × Value)} {n x : Id} {j : Nat} {p : Id × Value}
    (h : selV1 ρx (n, x, j) = some p) :
    p.1 = n ∧ ∃ ws, ρx.lookup x = some (.TupleV ws) ∧ ws[j]? = some p.2 := by
  simp only [selV1] at h
  split at h
  · next ws hx =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, ws, hx, hw⟩
  · cases h

theorem selT1_key {σx : List (Id × SmtTerm)} {n x : Id} {j : Nat} {p : Id × SmtTerm}
    (h : selT1 σx (n, x, j) = some p) : p.1 = n := by
  simp only [selT1] at h
  cases h1 : σx.lookup x with
  | none => simp [h1] at h
  | some u =>
    simp only [h1, Option.bind_some] at h
    split at h
    · cases h; rfl
    · cases h

theorem lookup_filterMap_none {β : Type} {f : Id × Id × Nat → Option (Id × β)} {n : Id} :
    ∀ {l : List (Id × Id × Nat)}, (∀ a p, f a = some p → p.1 = a.1) → n ∉ l.map (·.1) →
      (l.filterMap f).lookup n = none
  | [], _, _ => rfl
  | a :: l, hf, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [List.filterMap_cons]
    cases ha : f a with
    | none => exact lookup_filterMap_none hf hn.2
    | some p =>
      obtain ⟨pn, pw⟩ := p
      have := hf a _ ha
      simp only at this
      subst this
      simp only [List.lookup_cons]
      rw [show (n == a.1) = false from beq_false_of_ne hn.1]
      exact lookup_filterMap_none hf hn.2

theorem lookup_filterMap_cons_ne {β : Type} {f : Id × Id × Nat → Option (Id × β)}
    {a : Id × Id × Nat} {l : List (Id × Id × Nat)} {n : Id}
    (hf : ∀ p, f a = some p → p.1 = a.1) (hn : n ≠ a.1) :
    ((a :: l).filterMap f).lookup n = (l.filterMap f).lookup n := by
  rw [List.filterMap_cons]
  cases ha : f a with
  | none => rfl
  | some p =>
    obtain ⟨pn, pw⟩ := p
    have := hf _ ha
    simp only at this
    subst this
    simp only [List.lookup_cons]
    rw [show (n == a.1) = false from beq_false_of_ne hn]

/-- The components of the arguments that are tuples have the values of the selectors of their
terms. -/
theorem sel_vals (hty : LogosTyping) {D : List Data} (hD : DataOk D) {M : SmtModel}
    (hw : model_wf M) {xs : List Id} {us : List SmtTerm} {vs : List Value} {Ts : List Ty}
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) (hvs : List.Forall₂ (HasV D) vs Ts)
    {avoid : List Id} :
    ∀ {sels : List (Id × Id × Nat)}, selsOk sels (xs.zip us) avoid = true →
    ∀ n w, (selValsA sels (xs.zip vs)).lookup n = some w → ∃ u,
      (selTermsA sels (xs.zip us)).lookup n = some u ∧ __smtx_model_eval M u = trV D w
  | [], _, n, w, h => by simp [selValsA] at h
  | (n0, x, j) :: sels, hok, n, w, h => by
    simp only [selsOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hnd0, ⟨-, hu⟩, hall⟩ := hok
    rw [List.map_cons, List.nodup_cons] at hnd0
    obtain ⟨hn0, hnd⟩ := hnd0
    have hok' : selsOk sels (xs.zip us) avoid = true := by
      simp only [selsOk, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hnd, hall⟩
    have hVk : ∀ a p, selV1 (xs.zip vs) a = some p → p.1 = a.1 := by
      intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
    have hTk : ∀ a p, selT1 (xs.zip us) a = some p → p.1 = a.1 := by
      intro ⟨a1, a2, a3⟩ p hp; exact selT1_key hp
    unfold selValsA at h
    unfold selTermsA
    by_cases hn : n = n0
    · rw [List.filterMap_cons] at h
      rw [List.filterMap_cons]
      subst hn
      cases hf : selV1 (xs.zip vs) (n, x, j) with
      | none =>
        rw [hf] at h
        simp only at h
        rw [lookup_filterMap_none hVk hn0] at h; cases h
      | some p =>
        rw [hf] at h
        obtain ⟨hp1, ws, hxw, hwj⟩ := selV1_spec hf
        obtain ⟨pn, pw⟩ := p
        simp only at hp1 hwj
        subst hp1
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        subst h
        split at hu
        swap
        · cases hu
        next u hxu =>
        obtain ⟨⟨h1, _⟩, _⟩ := lookup_zip_vals (M := M) (D := D) x xs us vs hus
        obtain ⟨u', hu', hev⟩ := h1 _ hxw
        rw [hxu] at hu'
        cases hu'
        obtain ⟨T, hT⟩ : ∃ T, HasV D (.TupleV ws) T := by
          have hmem := lookup_zip_val_mem hxw
          obtain ⟨T, -, hT⟩ := forall₂_left_of_mem hvs _ hmem
          exact ⟨T, hT⟩
        cases T with
        | TupleType Ts' =>
          obtain ⟨-, d, hf', -, hs, hT'⟩ := fragTy_tuple hT.1
          have htyu : __smtx_typeof u = .Datatype (nm d.name) d.decl := by
            rw [← (hty.1 M u hw (of_decide_eq_true hu)).1, hev,
              (agrees_trV hD M.usortDom _ _ hT).1, hT']
          have hst : selT1 (xs.zip us) (pn, x, j) =
              some (pn, .Apply (.DtSel (nm d.name) d.decl 0 j) u) := by
            simp [selT1, hxu, htyu]
          rw [hst]
          exact ⟨_, by simp, eval_sel_tuple hD hT hev hwj hf' hs⟩
        | _ => simp [HasV] at hT
    · rw [lookup_filterMap_cons_ne (fun p hp => hVk _ p hp) hn] at h
      rw [lookup_filterMap_cons_ne (fun p hp => hTk _ p hp) hn]
      exact sel_vals hty hD hw hus hvs hok' n w h

/-- Values of a prefix `A` of variables whose terms are those of `A'`, before values `R` of
variables whose terms are those of `R'`, where the variables of `A'` are not those of `R'`. -/
theorem prefix_vals {M : SmtModel} {D : List Data} {avoid : List Id}
    {A R : List (Id × Value)} {A' R' : List (Id × SmtTerm)}
    (hA : ∀ n w, A.lookup n = some w → ∃ u, A'.lookup n = some u ∧
      __smtx_model_eval M u = trV D w)
    (hA' : ∀ n u, A'.lookup n = some u → n ∉ avoid)
    (hR : ∀ x w, R.lookup x = some w → ∃ u, R'.lookup x = some u ∧
      __smtx_model_eval M u = trV D w)
    (hR' : ∀ x u, R'.lookup x = some u → x ∈ avoid) :
    ∀ x w, (A ++ R).lookup x = some w → ∃ u, (A' ++ R').lookup x = some u ∧
      __smtx_model_eval M u = trV D w := by
  intro x w hw
  rw [List.lookup_append] at hw ⊢
  cases ha : A.lookup x with
  | some w' =>
    rw [ha] at hw
    simp only [Option.some_or, Option.some.injEq] at hw
    subst hw
    obtain ⟨u, hu, hev⟩ := hA x w' ha
    exact ⟨u, by rw [hu]; rfl, hev⟩
  | none =>
    rw [ha] at hw
    simp only [Option.none_or] at hw
    obtain ⟨u, hu, hev⟩ := hR x w hw
    cases ha' : A'.lookup x with
    | some u' => exact absurd (hR' x u hu) (hA' x u' ha')
    | none => exact ⟨u, by simp [hu], hev⟩

theorem selTermsA_avoid {sels : List (Id × Id × Nat)} {σx σ' : List (Id × SmtTerm)}
    {avoid : List Id} (hok : selsOk sels σx avoid = true) :
    ∀ n u, (selTermsA sels σ').lookup n = some u → n ∉ avoid := by
  intro n u hl
  have hm := lookup_mem' hl
  simp only [selTermsA, List.mem_filterMap] at hm
  obtain ⟨⟨n1, x1, j1⟩, hm1, he⟩ := hm
  have hn1 := selT1_key he
  simp only at hn1
  subst hn1
  simp only [selsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact (hok.2 _ hm1).1

theorem outer_keys {xs : List Id} {us : List SmtTerm} {y : Id} {D : List Data}
    {Γ : List (Id × Ty)} {os : List (Id × Id)} :
    (∀ x u, (xs.zip us ++ outerTerms D Γ os).lookup x = some u →
      x ∈ y :: xs ++ os.map (·.1)) ∧
    (∀ t x u, (xs.zip us ++ (y, t) :: outerTerms D Γ os).lookup x = some u →
      x ∈ y :: xs ++ os.map (·.1)) := by
  have hz : ∀ x u, (x, u) ∈ xs.zip us → x ∈ xs := fun x u h => List.of_mem_zip h |>.1
  have ho : ∀ x u, (x, u) ∈ outerTerms D Γ os → x ∈ os.map (·.1) := by
    intro x u h
    simp only [outerTerms, List.mem_map] at h
    obtain ⟨o, ho, he⟩ := h
    exact List.mem_map.mpr ⟨o, ho, (Prod.mk.inj he).1⟩
  constructor
  · intro x u hl
    have hm := lookup_mem' hl
    simp only [List.mem_append] at hm
    rcases hm with hm | hm
    · simp [hz x u hm]
    · simp [ho x u hm]
  · intro t x u hl
    have hm := lookup_mem' hl
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | hm | hm
    · simp [hz x u hm]
    · simp [(Prod.mk.inj hm).1]
    · simp [ho x u hm]

/-- What `Paths.refinedA` accepts holds. -/
theorem refinedA_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Ra : List AppRef} {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) (hRa : RaOk G O P D S env Ra)
    {φ : SmtTerm} (h : p.refinedA D S Γ J Ra φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.refinedA at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, e, he, d, hd, ⟨⟨⟨⟨⟨⟨hhead, hlen⟩, harg⟩, hos⟩, hsel⟩, hform⟩, hreach⟩⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨s, hs, us, vs, hc, hus, hvs, n, v, hv⟩ :=
        called_of_reachedBy hO hTW hty hS hP hEnv hM hJ hK hreach
      rw [hc, smtHead_spine] at hhead
      simp only [smtHead] at hhead
      have hname : s.name = e.g := nm_inj (of_decide_eq_true hhead)
      have hargs : smtArgs d.2 = us := by rw [hc, smtArgs_spine]; simp [smtArgs]
      rw [hargs] at hlen harg hsel hform
      have hvlen : vs.length = e.xs.length := by
        rw [← hlen, ← List.length_map (f := trV D), ← hus, List.length_map]
      have hcv : __smtx_model_eval M d.2 = trV D v := by
        rw [hc, eval_spine M _ _ rfl, hus]
        exact (hM.calls n).sres hs hvs hv
      obtain ⟨⟨w0, hw0⟩, ρo, hρo, hall⟩ := hRa e he
      split at harg
      · next u hu =>
        obtain ⟨w, huw, hch⟩ := chain_sound hO hTW hty hS hP hEnv hM hJ hK hw0 e.hs u harg
        obtain ⟨⟨_, h2⟩, _⟩ := lookup_zip_vals (M := M) (D := D) e.x e.xs us vs hus
        obtain ⟨w', hw', hu'⟩ := h2 _ hu
        obtain ⟨htot, hp⟩ := hall s hs hname n vs v hvs hv hvlen w' hw'
          (chainV_congr hch (huw.symm.trans hu'))
        have hρo' := lookup_outer_vals (D := D) hM.vars hρo hos
        have hsv := sel_vals hty hS.data hM.wf hus hvs hsel
        have hsa := selTermsA_avoid (σ' := e.xs.zip us) hsel
        have hpre : ∀ {R : List (Id × Value)} {R' : List (Id × SmtTerm)},
            (∀ x w, (e.xs.zip vs ++ R).lookup x = some w → ∃ u,
              (e.xs.zip us ++ R').lookup x = some u ∧ __smtx_model_eval M u = trV D w) →
            (∀ x u, (e.xs.zip us ++ R').lookup x = some u →
              x ∈ e.y :: e.xs ++ e.os.map (·.1)) →
            ∀ x w, ((selValsA e.sels (e.xs.zip vs) ++ e.xs.zip vs) ++ R).lookup x = some w →
              ∃ u, ((selTermsA e.sels (e.xs.zip us) ++ e.xs.zip us) ++ R').lookup x = some u ∧
                __smtx_model_eval M u = trV D w := by
          intro R R' h1 h2
          simp only [List.append_assoc]
          exact prefix_vals hsv hsa h1 h2
        have hψt : __smtx_model_eval M ψ = .Boolean true := by
          unfold domForm at hform
          cases hq : e.d with
          | none =>
            rw [hq] at hform
            exact refForm_sound hty hM.wf hK (hM.defs d hd) hcv
              (fun t hl _ => eval_trP hl e.p (hp (fun q h => by rw [hq] at h; cases h)))
              (fun t ht => hpre (lookup_append_vals hus (lookup_cons_vals hρo' e.y ht))
                (outer_keys.2 t)) hform
          | some q =>
            rw [hq] at hform
            simp only [Option.map_some] at hform
            split at hform
            · next δ' φ =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hform
              obtain ⟨⟨hδ, hφ⟩, hform⟩ := hform
              obtain ⟨b, hb⟩ := htot q hq
              have hδv : __smtx_model_eval M δ' = .Boolean b := by
                rw [hδ, eval_trP (hpre (lookup_append_vals hus hρo') outer_keys.1) q hb]
                simp [trV]
              show __smtx_model_eval_or (__smtx_model_eval_not (__smtx_model_eval M δ'))
                (__smtx_model_eval M φ) = _
              cases b
              · obtain ⟨b', hb'⟩ := eval_bool hty hM.wf hφ
                rw [hδv, hb']
                cases b' <;> rfl
              · have hφt := refForm_sound hty hM.wf hK (hM.defs d hd) hcv
                  (fun t hl _ => eval_trP hl e.p
                    (hp (fun q' h => by rw [hq] at h; cases h; exact hb)))
                  (fun t ht => hpre (lookup_append_vals hus (lookup_cons_vals hρo' e.y ht))
                    (outer_keys.2 t)) hform
                rw [hδv, hφt]
                rfl
            · cases hform
        rw [hbg, hψt]
        rfl
      · cases harg
  · simp at h

set_option linter.internalConstructors false in
/-- The instance at a ground term of a quantifier of one variable whose Inox quantifier is true. -/
theorem groundInst_at (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) {R : List Refinement}
    {eqs : List Equation} {extra : List FunDef} (hpw : P = programWithR D R eqs extra fe)
    (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (hp : asmC G O P env [.Param x T] b = some true)
    {s : native_String} {T' F ψ : Term}
    (htr : tr D S Γ (.Forall [.Param x T] b) = __eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {v : Value}
    (hv : groundV D R 64 (__eo_to_smt u) A = some v) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  simp only [tr, paramPairs, ptys, exs, List.map, List.cons_append, List.nil_append,
    __eo_to_smt, __eo_to_smt_exists, SmtTerm.not.injEq, SmtTerm.exists.injEq] at htr
  obtain ⟨rfl, hT, hF⟩ := htr
  rw [← hT] at hA
  cases tyOfD_binder hS.data hB hA
  obtain ⟨u', hu', _, himp⟩ := Inox.Instantiate.instanceOf_eval hw hi
  rw [hu] at hu'
  cases hu'
  obtain ⟨hvM, _⟩ := groundV_spec hS.data M 64 _ _ _ hv
  have hht := groundV_has_type (R := R) (fe := fe) hO hS.data eqs extra 64 _ _ _
    (capture env (.Forall [.Param x T] (.BooleanLiteral true))) hv
  rw [← hpw] at hht
  have hat := forall_at hO hTW hS hPD hB hb (fun m => ev hO hty hS hPD (hct m) hb) hE hp hht hw hc hV
  apply himp
  rw [← hT, hvM, ← hF]
  exact hat

/-- An instance at a ground term of a quantifier of one variable that holds as `QHolds` says. -/
theorem groundInst_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) {Q ψ : Term}
    (h : groundInst D R Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  unfold groundInst at h
  split at h
  · next s T' F =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, hg⟩ := h
    split at hg
    · next u A hu hA =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hg
      rcases hQ with hQ | ⟨p, hp, htr, hpv, _⟩
      · exact Inox.Instantiate.instanceOf_sound hw hi hQ
      cases hp with
      | leaf hb =>
        have := (ev hO hty hS hPD (hct n) hb env _ hE (eval_of_pHolds hb hpv)).2 M hw (hc n) hV
        rw [htr] at this
        exact Inox.Instantiate.instanceOf_sound hw hi this
      | forall_ hB hb =>
        exact groundInst_at hO hTW hty hS hpw hct hE hw hc hV hB hb hpv htr hi hu hA hv
      | foralls hne hB hn hb =>
        rename_i ps b
        match ps, hne, hB, hb, hpv, htr with
        | [(x, T)], _, hB, hb, hpv, htr =>
          exact groundInst_at hO hTW hty hS hpw hct hE hw hc hV (hB _ (.head _)) hb hpv htr hi hu
            hA hv
        | _ :: _ :: _, _, _, _, _, htr =>
          simp [tr, paramPairs, ptys, exs, __eo_to_smt, __eo_to_smt_exists] at htr
    · cases hg
  · cases h

theorem groundInstW_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) {Q ψ : Term}
    (h : groundInstW D R Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold groundInstW at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact groundInst_sound hO hTW hty hS hpw hct hE hw hc hV h hQ
  · cases hi : impOf ψ with
    | none => rw [hi] at h; cases h
    | some q =>
      obtain ⟨τ, φ⟩ := q
      rw [hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [impOf_eq hi]
      show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt τ))
        (__smtx_model_eval M (__eo_to_smt φ)) = _
      rw [groundInst_sound hO hTW hty hS hpw hct hE hw hc hV h.2 hQ]
      exact eval_imp_true hty hw h.1

set_option linter.internalConstructors false in
/-- The instance at a variable of the query, of a value of its type in the program, of a
quantifier of one variable whose Inox quantifier is true. -/
theorem varInst_at (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) {R : List Refinement}
    {eqs : List Equation} {extra : List FunDef} (hpw : P = programWithR D R eqs extra fe)
    (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (hp : asmC G O P env [.Param x T] b = some true)
    {s : native_String} {T' F ψ : Term}
    (htr : tr D S Γ (.Forall [.Param x T] b) = __eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {y : Id}
    (hy : Γ.lookup y = some A) (huy : __eo_to_smt u = .UConst (nm y) (trT D A))
    {w : Value} (hwv : lookup_var (env_vars env) y = .Ok w) (hwt : O.DetC QEquiv.SQ (.has_type P env w A) true) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  simp only [tr, paramPairs, ptys, exs, List.map, List.cons_append, List.nil_append,
    __eo_to_smt, __eo_to_smt_exists, SmtTerm.not.injEq, SmtTerm.exists.injEq] at htr
  obtain ⟨rfl, hT, hF⟩ := htr
  rw [← hT] at hA
  cases tyOfD_binder hS.data hB hA
  obtain ⟨u', hu', _, himp⟩ := Inox.Instantiate.instanceOf_eval hw hi
  rw [hu] at hu'
  cases hu'
  have hvM : __smtx_model_eval M (__eo_to_smt u) = trV D w := by
    rw [huy]; exact hV y T hy w hwv
  have hat := forall_at hO hTW hS hPD hB hb (fun m => ev hO hty hS hPD (hct m) hb) hE hp
    (by
      cases env with
      | Env tys vars =>
        simp only [capture]
        exact hTW.detC _ _ (has_type_vars_det _ vars w (tyOfD_simple hA) hwt))
    hw hc hV
  apply himp
  rw [← hT, hvM, ← hF]
  exact hat

set_option linter.internalConstructors false in
theorem varInst_core (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true)
    {s : native_String} {T' F ψ : Term}
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {y : Id}
    (hy : Γ.lookup y = some A) (huy : __eo_to_smt u = .UConst (nm y) (trT D A))
    (hQ : QHolds G O P D S n Γ env M (__eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  obtain ⟨w, hwv, hwt⟩ := hTy y A (tyOfD_simple hA) hy
  rcases hQ with hQ | ⟨p, hp, htr, hpv, _⟩
  · exact Inox.Instantiate.instanceOf_sound hw hi hQ
  cases hp with
  | leaf hb =>
    have := (ev hO hty hS hPD (hct n) hb env _ hE (eval_of_pHolds hb hpv)).2 M hw (hc n) hV
    rw [htr] at this
    exact Inox.Instantiate.instanceOf_sound hw hi this
  | forall_ hB hb =>
    exact varInst_at hO hTW hty hS hpw hct hE hw hc hV hB hb hpv htr hi hu hA hy huy hwv hwt
  | foralls hne hB hn hb =>
    rename_i ps b
    match ps, hne, hB, hb, hpv, htr with
    | [(x, T)], _, hB, hb, hpv, htr =>
      exact varInst_at hO hTW hty hS hpw hct hE hw hc hV (hB _ (.head _)) hb hpv htr hi hu
        hA hy huy hwv hwt
    | _ :: _ :: _, _, _, _, _, htr =>
      simp [tr, paramPairs, ptys, exs, __eo_to_smt, __eo_to_smt_exists] at htr

set_option linter.internalConstructors false in
/-- An instance at a variable of the query of a quantifier of one variable that holds as
`QHolds` says, where the variables of the query are of their types in the program. -/
theorem varInst_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true) {Q ψ : Term}
    (h : varInst D Γ Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold varInst at h
  split at h
  · next s T' F =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, hg⟩ := h
    split at hg
    · next u A hu hA =>
      obtain ⟨⟨y, Y⟩, _, hyd⟩ := List.any_eq_true.mp hg
      split at hyd
      · next B hyB =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hyd
        obtain ⟨hBA, huy⟩ := hyd
        have hy : Γ.lookup y = some A := by rw [hyB, simpleEq_eq hBA]
        exact varInst_core hO hTW hty hS hpw hct hE hw hc hV hTy hi hu hA hy huy hQ
      · cases hyd
    · cases hg
  · cases h

theorem varInstW_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true) {Q ψ : Term}
    (h : varInstW D Γ Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold varInstW at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact varInst_sound hO hTW hty hS hpw hct hE hw hc hV hTy h hQ
  · cases hi : impOf ψ with
    | none => rw [hi] at h; cases h
    | some q =>
      obtain ⟨τ, φ⟩ := q
      rw [hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [impOf_eq hi]
      show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt τ))
        (__smtx_model_eval M (__eo_to_smt φ)) = _
      rw [varInst_sound hO hTW hty hS hpw hct hE hw hc hV hTy h.2 hQ]
      exact eval_imp_true hty hw h.1

/-- What `QHolds` says, in a program without refinements. -/
theorem qHolds_eval (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {n : Int} (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hV : VarsOk D Γ env M) {φ : SmtTerm} (h : QHolds G O P D S n Γ env M φ)
    (hR : qNoReal φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  rcases h with h | ⟨p, hp, rfl, hp', _⟩
  · exact h
  · exact ev_formula hO hty hS hPD hpl hct hp hR hE hp' hw hc hV

theorem progPlain_programWithR_nil {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {P : Program} (hpw : P = programWithR D R eqs extra fe) (hR : R = []) :
    ProgPlain D P := by
  subst hpw hR
  simp only [programWithR, ProgPlain, ctorsOfDataR_nil]
  exact fun c d i fs h => lookup_ctor_of h

/-- A clause that states an assumption of the query is true, where the query has values. -/
theorem assumedQuery_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {φ : SmtTerm} (h : p.assumedQuery D S Γ qs R.isEmpty φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.assumedQuery at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨⟨hg, hψ⟩, hpq⟩, q, hq, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨⟨q', hqt⟩, n, v, hn⟩ := hqs q hq
      have hct := call_ty' hO hty hS hP n
      have hQ := q_assumes hO hty hS hP.data hct hqt env v hEnv hn M hM.wf (hM.calls n) hM.vars _ hK
        ψ ha
      have hψv : __smtx_model_eval M ψ = SmtValue.Boolean true := by
        rcases id hQ with hQ' | ⟨_, _, _, _, hiq⟩
        · exact hQ'
        · rw [hiq] at hpq
          simp only [Bool.not_true, Bool.or_false, Bool.and_eq_true, List.isEmpty_iff] at hpq
          exact qHolds_eval hO hty hS hP.data (progPlain_programWithR_nil hpw hpq.1)
            (fun m => call_ty' hO hty hS hP m) hEnv hM.wf hM.calls hM.vars hQ hpq.2
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

/-- A clause that states an instance of a quantifier that is an assumption of the query is true,
where the query has values. -/
theorem instQuery_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (hTy : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true)
    {Qs : List Term} {t : Term} (h : p.instQuery D S Γ qs Qs R typed t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold Paths.instQuery at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, Q, _, hi, q, hq, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt g))
      (__smtx_model_eval M (__eo_to_smt ψ)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound _ true hbg)) hM.known)
      obtain ⟨⟨q', hqt⟩, n, v, hn⟩ := hqs q hq
      have hct := call_ty' hO hty hS hP n
      have hQ := q_assumes hO hty hS hP.data hct hqt env v hEnv hn M hM.wf (hM.calls n) hM.vars _ hK
        _ ha
      have hψv : __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases Bool.or_eq_true_iff.mp hi with hi | hi
        · rcases Bool.or_eq_true_iff.mp hi with hi | hi
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hi
            exact instanceOfW_sound hty hM.wf hi.2 (qHolds_eval hO hty hS hP.data
              (progPlain_programWithR_nil hpw hi.1.1) (fun m => call_ty' hO hty hS hP m) hEnv hM.wf
              hM.calls hM.vars hQ hi.1.2)
          · exact groundInstW_sound hO hTW hty hS hpw (fun m => call_ty' hO hty hS hP m) hEnv hM.wf
              hM.calls hM.vars hi hQ
        · simp only [Bool.and_eq_true] at hi
          exact varInstW_sound hO hTW hty hS hpw (fun m => call_ty' hO hty hS hP m) hEnv hM.wf
            hM.calls hM.vars (hTy hi.1) hi.2 hQ
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

end Sound

/-! ## The refinements of the fields of the variables of the query -/

/-- The datatype of a sort is one of `D`, of that sort. -/
theorem dataOfSort_spec {D : List Data} {s : native_String} {dd : SmtDatatypeDecl} {d : Data}
    (h : dataOfSort D s dd = some d) : d ∈ D ∧ nm d.name = s ∧ d.decl = dd := by
  unfold dataOfSort at h
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩

/-- A type of `isData` is a datatype of no parameters. -/
theorem isData_eq {A : Ty} (h : isData A = true) : ∃ s, A = .ADTType s [] := by
  unfold isData at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The value of a selector of a constructor that a tester accepts. -/
theorem eval_sel_of_tester {D : List Data} (hD : DataOk D) {M : SmtModel} {d : Data} (hd : d ∈ D)
    {i j : Nat} {c' : Id} {vs : List Value} {d' : Data} {i' : Nat} {fs' : List (Id × Ty)}
    (hc' : findCtor D c' = some (d', i', fs'))
    (hvs : List.Forall₂ (HasV D) vs (fs'.map Prod.snd))
    (ht : __smtx_model_eval_dt_tester (nm d.name) d.decl i (trV D (.ADTV c' [] vs)) =
      .Boolean true) :
    d' = d ∧ i' = i ∧ ∀ f T, fs'[j]? = some (f, T) → ∃ v, vs[j]? = some v ∧
      __smtx_model_eval_dt_sel M (nm d.name) d.decl i j (trV D (.ADTV c' [] vs)) = trV D v := by
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  simp only [__smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
    __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at ht
  injection ht with hn hdd hii
  have hdd' : d' = d := data_eq_of_name hD.nodup hd' hd (nm_inj hn)
  subst hdd' hii
  refine ⟨rfl, rfl, fun f T hj => ?_⟩
  have hlen : vs.length = fs'.length := by simpa using hvs.length_eq
  obtain ⟨v, hv⟩ : ∃ v, vs[j]? = some v := by
    have : j < fs'.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨vs[j], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨v, hv, ?_⟩
  simp only [__smtx_model_eval_dt_sel, trV, hc', trVs_eq, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d'.decl, ctorFields_data hD hd', hi']
  simp only [Option.map_some, List.length_map, Option.getD_some, ← hlen]
  have := arg_nth_applyVs (.DtCons (nm d'.name) d'.decl i') (vs.map (trV D)) j (trV D v)
    (by simp [hv])
  simpa using this

/-- The fields of a value of a datatype in the program with the refinements `R` are of the types
of their parameters. -/
theorem has_type_fields {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data}
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {E : Env} {c : Id}
    {vs : List Value} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (hc : findCtor D c = some (d, i, fs))
    (h : O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) E (.ADTV c [] vs)
      (.ADTType d.name [])) true) :
    ∃ E', O.DetC QEquiv.SQ (.params_have_types (programWithR D R eqs extra fe) E' vs
      (refineParams R c fs)) true := by
  have hdm := (findCtor_spec hc).1
  have ht : O.has_type (programWithR D R eqs extra fe) E (.ADTV c [] vs) (.ADTType d.name []) =
    true := hTW.detC _ _ h
  have h' := ht
  rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht)] at h'
  simp only [programWithR] at h'
  rw [lookup_ctor_ofR R hc, lookup_sort_of hdm] at h'
  simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all] at h'
  exact ⟨_, hTW.det hO (q := .params_have_types _ _ _ _) h'⟩

theorem detC_params_cons {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {env : Env}
    {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h : O.DetC QEquiv.SQ (.params_have_types P env (v :: rest) (.Param x t :: ps)) true) :
    O.DetC QEquiv.SQ (.has_type P env v t) true ∧
      O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) rest ps) true := by
  have ht : O.params_have_types P env (v :: rest) (.Param x t :: ps) = true := hTW.detC _ _ h
  rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (q := .params_have_types _ _ _ _) ht),
    Bool.and_eq_true] at ht
  exact ⟨hTW.det hO (q := .has_type _ _ _ _) ht.1,
    hTW.det hO (q := .params_have_types _ _ _ _) ht.2⟩

/-- A value of fields of the types of their parameters has the field `j` of the type of the
parameter `j`, in some environment. -/
theorem params_field {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {R : List Refinement}
    {c : Id} : ∀ {E : Env} {vs : List Value} {fs : List (Id × Ty)} {j : Nat} {v : Value} {f : Id}
    {A : Ty}, O.DetC QEquiv.SQ (.params_have_types P E vs (refineParams R c fs)) true →
    vs[j]? = some v → fs[j]? = some (f, A) →
      ∃ E', O.DetC QEquiv.SQ (.has_type P E' v (refineTy R c f A)) true
  | _, [], _, _, _, _, _, _, hv, _ => by cases hv
  | _, _ :: _, [], _, _, _, _, _, _, hf => by cases hf
  | E, w :: vs, g :: fs, 0, v, f, A, h, hv, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hf
    subst hv hf
    simp only [refineParams, List.map_cons] at h
    exact ⟨E, (detC_params_cons hO hTW h).1⟩
  | E, w :: vs, g :: fs, j + 1, v, f, A, h, hv, hf => by
    simp only [List.getElem?_cons_succ] at hv hf
    simp only [refineParams, List.map_cons] at h
    exact params_field hO hTW (detC_params_cons hO hTW h).2 hv hf

/-- A value of the type of a field with its refinement is of the type of the field. -/
theorem has_type_unrefine {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {E : Env}
    {R : List Refinement} {c f : Id} {A : Ty} {v : Value}
    (h : O.DetC QEquiv.SQ (.has_type P E v (refineTy R c f A)) true) :
    O.DetC QEquiv.SQ (.has_type P E v A) true := by
  unfold refineTy at h
  split at h
  · have ht : O.has_type P E v _ = true := hTW.detC _ _ h
    have h' := ht
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht)] at h'
    exact hTW.det hO (q := .has_type _ _ _ _) (Bool.and_eq_true _ _ ▸ h').1
  · exact h

/-- The value of a selector of a term of a datatype that the tester of its constructor accepts
is that of the field of its value, of the type of its parameter. -/
theorem sel_sound {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data} (hD : DataOk D)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {M : SmtModel}
    {t : SmtTerm} {v : Value} {a : Id} {E : Env} (hv : __smtx_model_eval M t = trV D v)
    (hvT : HasV D v (.ADTType a []))
    (hvt : O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) E v (.ADTType a [])) true)
    {s : native_String} {dd : SmtDatatypeDecl} {d : Data} {i j : Nat} {c f : Id}
    {fs : List (Id × Ty)} {A : Ty} (hds : dataOfSort D s dd = some d)
    (hci : d.ctors[i]? = some (c, fs)) (hfj : fs[j]? = some (f, A))
    (htst : __smtx_model_eval M (.Apply (.DtTester s dd i) t) = .Boolean true) :
    ∃ vj E', __smtx_model_eval M (.Apply (.DtSel s dd i j) t) = trV D vj ∧ HasV D vj A ∧
      O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) E' vj (refineTy R c f A)) true := by
  obtain ⟨hd, rfl, rfl⟩ := dataOfSort_spec hds
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hvT
  simp only [__smtx_model_eval, hv] at htst
  obtain ⟨rfl, rfl, hsel⟩ := eval_sel_of_tester (M := M) (j := j) hD hd hc' hvs htst
  have hcf := (findCtor_spec hc').2
  rw [hci] at hcf
  cases hcf
  obtain ⟨vj, hvj, hselv⟩ := hsel f _ hfj
  have hvjT : HasV D vj A := forall₂_getElem? hvs hvj (by simp [hfj])
  subst hname
  obtain ⟨E', hfs⟩ := has_type_fields hO hTW hc' hvt
  obtain ⟨E'', hft⟩ := params_field hO hTW hfs hvj hfj
  refine ⟨vj, E'', ?_, hvjT, hft⟩
  simp only [__smtx_model_eval, hv]
  exact hselv

set_option linter.internalConstructors false in
/-- A term of `pathOf` whose testers hold has the value of a value of a datatype, of its type. -/
theorem pathOf_sound {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data} (hD : DataOk D)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hE : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) env w A) true) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm), pathOf D Γ n t = some gs →
      (∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      ∃ v a E, __smtx_model_eval M t = trV D v ∧ HasV D v (.ADTType a []) ∧
        O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) E v (.ADTType a [])) true
  | 0, _, _, h, _ => by simp [pathOf] at h
  | n + 1, t, gs, h, hg => by
    cases t with
    | UConst s T =>
      simp only [pathOf] at h
      split at h
      · next hany =>
        cases h
        obtain ⟨⟨x, X⟩, _, hx⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨rfl, hx⟩ := hx
        split at hx
        · next a hxa =>
          simp only [decide_eq_true_eq] at hx
          subst hx
          obtain ⟨w, hw, hwt⟩ := hTy x _ (by simp [flatTy]) hxa
          exact ⟨w, a, env, hV x _ hxa w hw, hE x _ hxa w hw, hwt⟩
        · cases hx
      · cases h
    | Apply f t =>
      cases f with
      | DtSel s dd i j =>
        simp only [pathOf] at h
        split at h
        · next gs0 d hp hds =>
          split at h
          · next c fs hci =>
            split at h
            · next f A hfj =>
              split at h
              · next hA =>
                cases h
                obtain ⟨b, rfl⟩ := isData_eq hA
                obtain ⟨v, a, E, hv, hvT, hvt⟩ := pathOf_sound hO hTW hD hE hV hTy n t gs0 hp
                  (fun g hg' => hg g (List.mem_append_left _ hg'))
                obtain ⟨vj, E', h1, h2, h3⟩ := sel_sound hO hTW hD hv hvT hvt hds hci hfj
                  (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
                exact ⟨vj, b, E', h1, h2, has_type_unrefine hO hTW h3⟩
              · cases h
            · cases h
          · cases h
        · cases h
      | _ => simp [pathOf] at h
    | _ => simp [pathOf] at h

/-- `peval` gives a value of its kind to the predicates of `pIntKind` of an integer. -/
theorem peval_of_kind (y : Id) (i : Int) (e : Expr) (k : Bool) (h : pIntKind y e = some k) :
    ∃ v, peval y (.IntV i) e = some v ∧ (k = true → ∃ m, v = .IntV m) ∧
      (k = false → ∃ b, v = .BoolV b) := by
  cases e
  case IntegerLiteral => simp only [pIntKind, Option.some.injEq] at h; subst h; simp [peval]
  case BooleanLiteral => simp only [pIntKind, Option.some.injEq] at h; subst h; simp [peval]
  case Variable x =>
    simp only [pIntKind] at h
    split at h
    · next hx => cases h; simp [peval, hx]
    · cases h
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    simp only [pIntKind] at h
    split at h
    · next hab =>
      cases h
      obtain ⟨va, ha, ha', _⟩ := peval_of_kind y i a true hab.1
      obtain ⟨vb, hb, hb', _⟩ := peval_of_kind y i b true hab.2
      obtain ⟨m, rfl⟩ := ha' rfl
      obtain ⟨n, rfl⟩ := hb' rfl
      simp only [peval, ha, hb]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  case Not a =>
    simp only [pIntKind] at h
    split at h
    · next ha0 =>
      cases h
      obtain ⟨va, ha, _, ha'⟩ := peval_of_kind y i a false ha0
      obtain ⟨b, rfl⟩ := ha' rfl
      simp only [peval, ha]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  case Plus a b | Minus a b | Times a b =>
    simp only [pIntKind] at h
    split at h
    · next hab =>
      cases h
      obtain ⟨va, ha, ha', _⟩ := peval_of_kind y i a true hab.1
      obtain ⟨vb, hb, hb', _⟩ := peval_of_kind y i b true hab.2
      obtain ⟨m, rfl⟩ := ha' rfl
      obtain ⟨n, rfl⟩ := hb' rfl
      simp only [peval, ha, hb]
      exact ⟨_, rfl, fun _ => ⟨_, rfl⟩, by simp⟩
    · cases h
  case Equals a b =>
    simp only [pIntKind] at h
    split at h
    · next hab =>
      cases h
      obtain ⟨va, ha, ha', _⟩ := peval_of_kind y i a true hab.1
      obtain ⟨vb, hb, hb', _⟩ := peval_of_kind y i b true hab.2
      obtain ⟨m, rfl⟩ := ha' rfl
      obtain ⟨n, rfl⟩ := hb' rfl
      simp only [peval, ha, hb]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  case Implies a b =>
    simp only [pIntKind] at h
    split at h
    · next hab =>
      cases h
      obtain ⟨va, ha, _, ha'⟩ := peval_of_kind y i a false hab.1
      obtain ⟨vb, hb, _, hb'⟩ := peval_of_kind y i b false hab.2
      obtain ⟨c, rfl⟩ := ha' rfl
      obtain ⟨d, rfl⟩ := hb' rfl
      simp only [peval, ha, hb]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  all_goals simp [pIntKind] at h
termination_by structural e

mutual
/-- `peval` is `pevalE` of the variable of the refinement alone. -/
theorem peval_eq_pevalE (y : Id) (w : Value) (e : Expr) : peval y w e = pevalE [(y, w)] e := by
  cases e
  case Variable x =>
    by_cases hx : x = y
    · subst hx; simp [peval, pevalE]
    · have hb : (x == y) = false := by simpa using hx
      simp [peval, pevalE, hx, List.lookup, hb]
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    simp only [peval, pevalE, peval_eq_pevalE y w a, peval_eq_pevalE y w b]
  case Not a => simp only [peval, pevalE, peval_eq_pevalE y w a]
  case Plus a b | Minus a b | Times a b | Equals a b | Implies a b =>
    simp only [peval, pevalE, peval_eq_pevalE y w a, peval_eq_pevalE y w b]
  case And es => simp only [peval, pevalE, pevalAnd_eq y w es]
  case Or es => simp only [peval, pevalE, pevalOr_eq y w es]
  case IfExpr c a b =>
    simp only [peval, pevalE, peval_eq_pevalE y w c, peval_eq_pevalE y w a, peval_eq_pevalE y w b]
  case Assume c a => simp only [peval, pevalE, peval_eq_pevalE y w c, peval_eq_pevalE y w a]
  all_goals rfl
termination_by structural e

theorem pevalAnd_eq (y : Id) (w : Value) : ∀ es : List Expr,
    pevalAndV y w es = pevalAnd [(y, w)] es
  | [] => rfl
  | e :: es => by simp only [pevalAndV, pevalAnd, peval_eq_pevalE y w e, pevalAnd_eq y w es]
termination_by structural es => es

theorem pevalOr_eq (y : Id) (w : Value) : ∀ es : List Expr,
    pevalOrV y w es = pevalOr [(y, w)] es
  | [] => rfl
  | e :: es => by simp only [pevalOrV, pevalOr, peval_eq_pevalE y w e, pevalOr_eq y w es]
termination_by structural es => es
end

/-- Where the conjunction of `andAll` is true, so is each conjunct. -/
theorem andAll_true {M : SmtModel} : ∀ {gs : List SmtTerm},
    __smtx_model_eval M (andAll gs) = .Boolean true → ∀ g ∈ gs, __smtx_model_eval M g = .Boolean true
  | [], _, _, hg => by cases hg
  | g :: gs, h, g', hg' => by
    simp only [andAll, __smtx_model_eval] at h
    have hb : __smtx_model_eval M g = .Boolean true ∧ __smtx_model_eval M (andAll gs) = .Boolean true := by
      revert h
      cases __smtx_model_eval M g <;> cases __smtx_model_eval M (andAll gs) <;>
        simp [__smtx_model_eval_and, native_and]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact hb.1
    · exact andAll_true hb.2 g' hg'

/-- The refinement of the field that a selector reads, where the testers hold and the selector
reads the field of the value of its term, as `peval` evaluates it. -/
theorem fieldRef_key {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data} (hD : DataOk D)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hE : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type (programWithR D R eqs extra fe) env w A) true)
    {s : native_String} {dd : SmtDatatypeDecl} {d : Data} {i j : Nat} {t : SmtTerm}
    {gs : List SmtTerm} {c f c0 f0 y : Id} {p : Expr} {fs : List (Id × Ty)}
    (hp : pathOf D Γ 32 t = some gs) (hds : dataOfSort D s dd = some d)
    (hci : d.ctors[i]? = some (c, fs)) (hfj : fs[j]? = some (f, .IntegerType))
    (hR : R.find? (fun r => r.1 == c && r.2.1 == f) = some (c0, f0, y, p))
    (hk : pIntKind y p = some false) :
    __smtx_model_eval M (andAll (gs ++ [SmtTerm.Apply (SmtTerm.DtTester s dd i) t])) =
        SmtValue.Boolean true →
      __smtx_model_eval M (trP [(y, SmtTerm.Apply (SmtTerm.DtSel s dd i j) t)] p) =
        SmtValue.Boolean true := by
  intro hA
  have hg := andAll_true hA
  obtain ⟨v, a, E, hv, hvT, hvt⟩ := pathOf_sound hO hTW hD hE hV hTy 32 t gs hp
    (fun g hg' => hg g (List.mem_append_left _ hg'))
  obtain ⟨vj, E', h1, h2, h3⟩ := sel_sound hO hTW hD hv hvT hvt hds hci hfj
    (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
  obtain ⟨k, rfl⟩ := hasV_int h2
  obtain ⟨pv, hpv, _, hpb⟩ := peval_of_kind y k p false hk
  obtain ⟨pb, rfl⟩ := hpb rfl
  unfold refineTy at h3
  rw [hR] at h3
  simp only at h3
  have h3e : O.has_type _ _ _ _ = true := hTW.detC _ _ h3
  have hwh := hTW.wf_refinement_holds hO h3e
  rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h3e)] at h3e
  simp only [Bool.and_eq_true] at h3e
  have h3h := h3e.2
  rw [(hTW.so hO).holds _ _ _ hwh] at h3h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3h
  obtain ⟨fuel, w, hfuel, hwh⟩ := h3h
  have hpe : eval O (programWithR D R eqs extra fe) true fuel (env_bind E' y (.IntV k)) p =
      .Ok (.BoolV pb) := by
    cases E'
    exact peval_sound hO (by simp [env_bind, env_vars, lookup_var]) p hpv
  rw [hpe] at hfuel
  cases hfuel
  simp only [value_holds] at hwh
  subst hwh
  rw [peval_eq_pevalE] at hpv
  have := eval_trP (M := M) (D := D) (σ := [(y, .Apply (.DtSel s dd i j) t)])
    (fun x w hx => by
      by_cases hxy : x = y
      · subst hxy
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hx ⊢
        exact ⟨_, rfl, hx ▸ h1⟩
      · have hb : (x == y) = false := by simpa using hxy
        simp [List.lookup, hb] at hx) p hpv
  simpa [trV] using this

end Inox.Bridge
