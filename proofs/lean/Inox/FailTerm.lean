/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quant
public import Inox.Unfold
public import Inox.Bridge.Total
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Where an expression has no value

The unrolling of Inox gives each body a literal of its failure, which says that the evaluation of
the body gives no value. `failT` is that condition as a term: the term of an expression of the
fragment that is true exactly where the expression has no value, whatever the fuel
(`failT_spec`), in the models that agree with the calls and the variables. It follows the
evaluation: an operation has no value where an operand has none, a condition where it has none
or the branch that it chooses has none, an assumption where it doesn't hold.
-/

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

/-- The function of `S` that says where the applications of the function values from `As` to `B`
fail. -/
def findFail (S : List Sig) (As : List Ty) (B : Ty) : Option Sig :=
  S.find? fun s => s.fail && tysBeq (s.params.map Prod.snd) (.FunctionType As B :: As)

/-- The variable that the expression `e` is, if it is one. -/
def varOf : Expr → Option Id
  | .Variable x => some x
  | _ => none

theorem varOf_some {e : Expr} {x : Id} (h : varOf e = some x) : e = .Variable x := by
  cases e <;> simp_all [varOf]

/-- The type of the elements of the sets of the type `T`. -/
def elTy : Ty → Ty
  | .SetType A => A
  | _ => .UnitType

mutual
/-- The term of whether the expression `e` has no value, where `call f ts` is the term of whether
the call of the function `f` to the arguments of the terms `ts` has none. -/
def failT (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) : Expr → Option SmtTerm
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _
  | .FractionLiteral _ _ => some (.Boolean false)
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .TupleSelect a _ => failT D S call app Γ a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .StringConcat a b | .MapApply a b =>
    (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y => .or x y
  | .SubString a b c | .MapUpdated a b c =>
    (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).bind fun y =>
      (failT D S call app Γ c).map fun z => .or x (.or y z)
  | .Division a b | .Remainder a b | .Modulo a b => match tyE D S Γ a with
    | .IntegerType => (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y =>
        .or x (.or y (.eq (tr D S Γ b) (.Numeral 0)))
    | .RealType => (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y =>
        .or x (.or y (.eq (tr D S Γ b) (.qdiv (.Numeral 0) (.Numeral 1))))
    | .BVType _ _ => (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y =>
        .or x y
    | _ => none
  | .Equals a b => if eqTyCheck D (tyE D S Γ a) then
      (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y => .or x y
    else none
  | .SetAdd a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b =>
    if eqTyCheck D (elTy (tyE D S Γ a)) then
      (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y => .or x y
    else none
  | .ElementOfSet a b => if eqTyCheck D (tyE D S Γ a) then
      (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y => .or x y
    else none
  | .ADTSelector a s => match findSel D s with
    | some (d, i, _, _) => match d.ctors[i]? with
      | some (c, _) => (failT D S call app Γ a).map fun x =>
          .or x (.not (tr D S Γ (.IsConstructor a c)))
      | none => none
    | none => none
  | .ADT _ _ es | .Tuple es | .FiniteSet es _ => failArgs D S call app Γ es
  | .Let x v b => (failT D S call app Γ v).bind fun fv =>
      (failT D S call (fun _ _ => none) ((x, tyE D S Γ v) :: Γ) b).bind fun fb =>
        if noBinder fb then some (.ite fv (.Boolean true)
          (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] fb))
        else none
  | .IfExpr c a b => (failT D S call app Γ c).bind fun x => (failT D S call app Γ a).bind fun y =>
      (failT D S call app Γ b).map fun z => .or x (.ite (tr D S Γ c) y z)
  | .Implies a b => (failT D S call app Γ a).bind fun x => (failT D S call app Γ b).map fun y =>
      .or x (.and (tr D S Γ a) y)
  | .Assume c a => (failT D S call app Γ c).bind fun x => (failT D S call app Γ a).map fun y =>
      .or x (.or (.not (tr D S Γ c)) y)
  | .And es => failAnd D S call app Γ es
  | .Or es => failOr D S call app Γ es
  | .FunctionInvocation f [] args => (failArgs D S call app Γ args).bind fun y =>
      (call f (trs D S Γ args)).map fun z => .ite y (.Boolean true) z
  | .Application f args => match tyE D S Γ f with
    | .FunctionType As B =>
      match findFail S As B with
      | some sF => (failT D S call app Γ f).bind fun x => (failArgs D S call app Γ args).map fun y =>
          .ite (.or x y) (.Boolean true)
            (spine (.UConst (nm sF.name) (sF.toDef D).ty) (tr D S Γ f :: trs D S Γ args))
      | none => (varOf f).bind fun c => (failArgs D S call app Γ args).bind fun y =>
          (app c (trs D S Γ args)).map fun z => .ite y (.Boolean true) z
    | _ => none
  | _ => none
/-- The term of whether one of the expressions `es` has no value. -/
def failArgs (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) : List Expr → Option SmtTerm
  | [] => some (.Boolean false)
  | e :: es => (failT D S call app Γ e).bind fun x => (failArgs D S call app Γ es).map fun y => .or x y
/-- The term of whether the conjunction of `es` has no value. -/
def failAnd (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) : List Expr → Option SmtTerm
  | [] => some (.Boolean false)
  | e :: es => (failT D S call app Γ e).bind fun x => (failAnd D S call app Γ es).map fun y =>
      .or x (.and (tr D S Γ e) y)
/-- The term of whether the disjunction of `es` has no value. -/
def failOr (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) : List Expr → Option SmtTerm
  | [] => some (.Boolean false)
  | e :: es => (failT D S call app Γ e).bind fun x => (failOr D S call app Γ es).map fun y =>
      .or x (.and (.not (tr D S Γ e)) y)
end

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {call app : Id → List SmtTerm → Option SmtTerm} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}

/-- The expression `e` has a value in `env`, with some fuel. -/
def Val (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v

/-- The term `t` is a Boolean in `M` that is false exactly where `p` holds. -/
def FalseIff (M : SmtModel) (t : SmtTerm) (p : Prop) : Prop :=
  ∃ b, __smtx_model_eval M t = .Boolean b ∧ (b = false ↔ p)

theorem falseIff_congr {t : SmtTerm} {p q : Prop} (h : FalseIff M t p) (hpq : p ↔ q) :
    FalseIff M t q := by
  obtain ⟨b, hb, hp⟩ := h
  exact ⟨b, hb, hp.trans hpq⟩

theorem falseIff_or {x y : SmtTerm} {p q : Prop} (hx : FalseIff M x p) (hy : FalseIff M y q) :
    FalseIff M (.or x y) (p ∧ q) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || b, by simp only [__smtx_model_eval, ha, hb]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> simp

/-- The term of a condition that has a value where its condition has one and the branch that it
chooses does. -/
theorem falseIff_ite {x c y z : SmtTerm} {p q r : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) (hz : FalseIff M z r) :
    FalseIff M (.or x (.ite c y z)) (p ∧ (bc = true → q) ∧ (bc = false → r)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  obtain ⟨d, hd, hr⟩ := hz
  refine ⟨a || (if bc then b else d), ?_, ?_⟩
  · simp only [__smtx_model_eval, ha, hb, hc, hd]
    cases bc <;> rfl
  · rw [← hp, ← hq, ← hr]
    cases a <;> cases b <;> cases d <;> cases bc <;> simp

/-- A disjunction with a guarded part: false where the first part is, and where the guard is
true the second is. -/
theorem falseIff_or_and {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.and c y)) (p ∧ (bc = true → q)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (bc && b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

/-- `falseIff_or_and`, where the guard is false. -/
theorem falseIff_or_and_not {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.and (.not c) y)) (p ∧ (bc = false → q)) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (!bc && b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

/-- The term of an assumption: false where the condition has a value, holds, and the body has a
value. -/
theorem falseIff_assume {x c y : SmtTerm} {p q : Prop} {bc : Bool} (hx : FalseIff M x p)
    (hc : __smtx_model_eval M c = .Boolean bc) (hy : FalseIff M y q) :
    FalseIff M (.or x (.or (.not c) y)) (p ∧ bc = true ∧ q) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (!bc || b), by simp only [__smtx_model_eval, ha, hb, hc]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bc <;> simp

/-- The term of a division: false where the operands have values and the divisor isn't zero. -/
theorem falseIff_or3 {x y z : SmtTerm} {p q : Prop} {bz : Bool} (hx : FalseIff M x p)
    (hy : FalseIff M y q) (hz : __smtx_model_eval M z = .Boolean bz) :
    FalseIff M (.or x (.or y z)) (p ∧ q ∧ bz = false) := by
  obtain ⟨a, ha, hp⟩ := hx
  obtain ⟨b, hb, hq⟩ := hy
  refine ⟨a || (b || bz), by simp only [__smtx_model_eval, ha, hb, hz]; rfl, ?_⟩
  rw [← hp, ← hq]
  cases a <;> cases b <;> cases bz <;> simp

/-- Whether two terms are equal is a Boolean. -/
theorem eq_isBool (t u : SmtTerm) : ∃ b, __smtx_model_eval M (.eq t u) = .Boolean b := by
  rw [eval_eq_term]
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

/-- Whether a term is zero is a Boolean. -/
theorem eq_zero_isBool (t : SmtTerm) :
    ∃ bz, __smtx_model_eval M (.eq t (.Numeral 0)) = .Boolean bz :=
  eq_isBool t _

/-- Whether a real is zero, as the equality of the model says it. -/
theorem eq_zero_real_iff {t : SmtTerm} {q : ℚ} {bz : Bool}
    (ht : __smtx_model_eval M t = trV D (.RealV q.num q.den))
    (h : __smtx_model_eval M (.eq t (.qdiv (.Numeral 0) (.Numeral 1))) = .Boolean bz) :
    bz = false ↔ q ≠ 0 := by
  have hz : __smtx_model_eval M (.qdiv (.Numeral 0) (.Numeral 1)) =
      .Real (native_rat_to_real 0) := by
    simp [__smtx_model_eval, __smtx_to_real_coerce, __smtx_model_eval_qdiv_total,
      native_rdiv_total, native_rat_to_real, native_mk_real, native_int_to_real,
      __smtx_model_eval_ite, __smtx_model_eval_eq, native_veq]
  rw [eval_eq_term, ht, hz] at h
  simp [trV, ratOf_num_den, __smtx_model_eval_eq, native_veq, native_rat_to_real] at h
  subst h
  simp

/-- Whether an integer is zero, as the equality of the model says it. -/
theorem eq_zero_iff {t : SmtTerm} {j : Int} {bz : Bool}
    (ht : __smtx_model_eval M t = .Numeral j)
    (h : __smtx_model_eval M (.eq t (.Numeral 0)) = .Boolean bz) : bz = false ↔ j ≠ 0 := by
  rw [eval_eq_term, ht] at h
  simp [__smtx_model_eval, __smtx_model_eval_eq, native_veq] at h
  subst h
  simp

variable (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
  (hE : EnvTy D Γ env)
  (hV : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
  (hwf : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hVars : VarsOk D Γ env M)

include hO hty hS hP hE hwf hC hVars in
/-- A value of an expression of the fragment is of its type, and is the value of its term. -/
theorem val_ty [G.Reads] {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    HasV D v T ∧ __smtx_model_eval M (tr D S Γ e) = trV D v := by
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) h env v hE hv
  exact ⟨hvT, hvM M hwf (hC n) hVars⟩

include hO hty hS hP hE hwf hC hVars in
theorem val_bool [G.Reads] {e : Expr} (h : HasTy D S Γ e .BooleanType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    ∃ b, v = .BoolV b ∧ __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  obtain ⟨hvT, hvM⟩ := val_ty hO hty hS hP hE hwf hC hVars h hv
  obtain ⟨b, rfl⟩ := hasV_bool hvT
  exact ⟨b, rfl, hvM⟩

include hO hty hS hP hE hwf hC hVars in
theorem val_int [G.Reads] {e : Expr} (h : HasTy D S Γ e .IntegerType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) : ∃ i, v = .IntV i :=
  hasV_int (val_ty hO hty hS hP hE hwf hC hVars h hv).1

include hty hS hwf in
theorem tr_bool {e : Expr} (h : HasTy D S Γ e .BooleanType) :
    ∃ b, __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  eval_bool hty hwf (tr_typeof hS h)

theorem fbool_of {n : Int} {e : Expr} {b : Bool} (h : feval G O P n env e = .Ok (.BoolV b)) :
    feval_bool G O P n env e = .Ok b := by
  rw [Semantics.feval_boolA, h]

include hO in
/-- Two values with some fuel are values with the same fuel. -/
theorem val_both {a b : Expr} (ha : Val G O P env a) (hb : Val G O P env b) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb := by
  obtain ⟨n, va, hva⟩ := ha
  obtain ⟨m, vb, hvb⟩ := hb
  rcases Int.le_total n m with hnm | hnm
  · exact ⟨m, va, vb, (Inox.FMono.feval_mono_all hO hnm a env).ok hva, hvb⟩
  · exact ⟨n, va, vb, hva, (Inox.FMono.feval_mono_all hO hnm b env).ok hvb⟩

include hO in
/-- A value with some fuel is one with more. -/
theorem val_le {n m : Int} (hnm : n ≤ m) {e : Expr} {v : Value}
    (h : feval G O P n env e = .Ok v) : feval G O P m env e = .Ok v :=
  (Inox.FMono.feval_mono_all hO hnm e env).ok h

include hO hty hS hP hE hwf hC hVars in
/-- The value of a Boolean expression is the Boolean of its term. -/
theorem val_tr [G.Reads] {e : Expr} (h : HasTy D S Γ e .BooleanType) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) {bc : Bool}
    (hc : __smtx_model_eval M (tr D S Γ e) = .Boolean bc) : v = .BoolV bc := by
  obtain ⟨b, rfl, hb⟩ := val_bool hO hty hS hP hE hwf hC hVars h hv
  rw [hb] at hc
  cases hc
  rfl

/-- What `call` is to be: the term that it gives a call of a function of `S` to arguments of the
types of its parameters is a Boolean that is false exactly where the call has a value. -/
def CallSpec (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (call : Id → List SmtTerm → Option SmtTerm) : Prop :=
  ∀ s ∈ S, ∀ {M : SmtModel}, model_wf M → (∀ m, CallsOk G O P D S m M) →
    ∀ (vs : List Value) (ts : List SmtTerm), List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ts.map (__smtx_model_eval M) = vs.map (trV D) → ∀ (tenv : List TypeBinding) {t : SmtTerm},
    call s.name ts = some t → FalseIff M t (∃ n v, fcall G O P n s.name [] tenv vs = .Ok v)

/-- What `app` is to be in `env`: the term that it gives an application of a function value of the
variable `c` of `Γ` to arguments of the types of its parameters is a Boolean that is false exactly
where the application has a value. -/
def AppSpec (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) :
    Prop :=
  ∀ (c : Id) (As : List Ty) (B : Ty) (ts : List SmtTerm) (vs : List Value) {t : SmtTerm},
    Γ.lookup c = some (.FunctionType As B) → List.Forall₂ (HasV D) vs As →
    ts.map (__smtx_model_eval M) = vs.map (trV D) → app c ts = some t →
    FalseIff M t (∃ n w a, lookup_var (env_vars env) c = .Ok w ∧ fapply G O P n w vs = .Ok a)

/-- No application has a term of `app` where it gives none. -/
theorem appSpec_none {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} :
    AppSpec G O P D (fun _ _ => none) Γ env M := by
  intro _ _ _ _ _ _ _ _ _ h
  cases h

/-- What `failT_spec` says of `e`. -/
def FailSpec (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (call app : Id → List SmtTerm → Option SmtTerm) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
    ∀ {t : SmtTerm}, failT D S call app Γ e = some t → FalseIff M t (Val G O P env e)

omit [FunTyping] [FunCodes] in
theorem ok_of_int {A : Asm} {n : Int} {e : Expr} {i : Int}
    (h : feval_intA A G O P n env e = .Ok i) : fevalA A G O P n env e = .Ok (.IntV i) := by
  rw [feval_intA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

omit [FunTyping] [FunCodes] in
theorem ok_of_string {A : Asm} {n : Int} {e : Expr} {cs : List Int}
    (h : feval_stringA A G O P n env e = .Ok cs) : fevalA A G O P n env e = .Ok (.StringV cs) := by
  rw [feval_stringA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

omit [FunTyping] [FunCodes] in
theorem ok_of_set {A : Asm} {n : Int} {e : Expr} {v : Value}
    (h : feval_setA A G O P n env e = .Ok v) : fevalA A G O P n env e = .Ok v := by
  rw [feval_setA] at h
  split at h
  · next w hw =>
    split at h
    · cases h; exact hw
    · cases h
  · cases h
  · cases h

set_option hygiene false in
/-- The value of an operand with `n` fuel, from what evaluation gives of it. -/
macro "val_of " h:ident : tactic => `(tactic|
  first
    | exact ⟨n, _, $h⟩
    | exact ⟨n, _, eval_bool_ok $h⟩
    | exact ⟨n, _, ok_of_int $h⟩
    | exact ⟨n, _, ok_of_string $h⟩
    | exact ⟨n, _, ok_of_set $h⟩)

theorem val_iff1 {e a : Expr}
    (h1 : ∀ n va, feval G O P n env a = .Ok va → ∃ v, feval G O P n env e = .Ok v)
    (h2 : ∀ n v, feval G O P n env e = .Ok v → Val G O P env a) :
    Val G O P env a ↔ Val G O P env e :=
  ⟨fun ⟨n, va, h⟩ => ⟨n, h1 n va h⟩, fun ⟨n, v, h⟩ => h2 n v h⟩

include hO in
theorem val_iff2 {e a b : Expr}
    (h1 : ∀ n va vb, feval G O P n env a = .Ok va → feval G O P n env b = .Ok vb →
      ∃ v, feval G O P n env e = .Ok v)
    (h2 : ∀ n v, feval G O P n env e = .Ok v → Val G O P env a ∧ Val G O P env b) :
    (Val G O P env a ∧ Val G O P env b) ↔ Val G O P env e := by
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun ⟨n, v, h⟩ => h2 n v h⟩
  obtain ⟨n, va, vb, h, h'⟩ := val_both hO ha hb
  exact ⟨n, h1 n va vb h h'⟩

include hO in
theorem val_iff3 {e a b c : Expr}
    (h1 : ∀ n va vb vc, feval G O P n env a = .Ok va → feval G O P n env b = .Ok vb →
      feval G O P n env c = .Ok vc → ∃ v, feval G O P n env e = .Ok v)
    (h2 : ∀ n v, feval G O P n env e = .Ok v →
      Val G O P env a ∧ Val G O P env b ∧ Val G O P env c) :
    (Val G O P env a ∧ Val G O P env b ∧ Val G O P env c) ↔ Val G O P env e := by
  refine ⟨fun ⟨ha, hb, hc⟩ => ?_, fun ⟨n, v, h⟩ => h2 n v h⟩
  obtain ⟨n, va, vb, h, h'⟩ := val_both hO ha hb
  obtain ⟨m, vc, h''⟩ := hc
  exact ⟨max n m, h1 _ va vb vc (val_le hO (Int.le_max_left n m) h)
    (val_le hO (Int.le_max_left n m) h') (val_le hO (Int.le_max_right n m) h'')⟩

omit [FunTyping] [FunCodes] in
theorem same_bv_self (s : Bool) (w : Int) : same_bv s w s w = true := by simp [same_bv]

omit [FunTyping] [FunCodes] in
theorem real_ok (n : Int) {d : Int} (h : d ≠ 0) : ∃ v, real n d = .Ok v :=
  ⟨_, by rw [real, dite_eq_right h]⟩

omit [FunCodes] in
theorem hasV_string {v : Value} (h : HasV D v .StringType) : ∃ cs, v = .StringV cs := by
  cases v <;> first | exact ⟨_, rfl⟩ | no_hasV h

-- Destructure a value of a type of numbers, Booleans, bit vectors or strings.
local macro "vds " h:ident : tactic => `(tactic| first
  | vd $h
  | (obtain ⟨_, hv⟩ := hasV_string $h; subst hv))

-- An operation on values of its types has a value, after its evaluation is unfolded.
local macro "op_ok" : tactic => `(tactic| first
  | exact ⟨_, rfl⟩
  | exact real_ok _ (Rat.den_nz _)
  | exact real_ok _ (by simp)
  | (simp only [arith_plus, arith_minus, arith_times, arith_neg, arith_lt, arith_le, arith_div,
       arith_rem, arith_mod, bv_binary, bv_cast, same_bv_self, dite_true]
     first
      | exact ⟨_, rfl⟩
      | exact real_ok _ (by simp)
      | (split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))))

-- An operation of one operand has a value where the operand has one.
set_option hygiene false in
local macro "unop " ha:ident iha:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hAp t ht
   simp only [failT] at ht
   refine falseIff_congr ($iha hE hV hwf hC hVars hAp ht) (val_iff1 ?_ ?_)
   · intro n va h1
     have hT := (val_ty hO hty hS hP hE hwf hC hVars $ha h1).1
     vds hT
     rw [fevalA]
     simp only [feval_boolA, feval_intA, feval_stringA, h1]
     op_ok
   · intro n v hv
     rw [fevalA] at hv
     ok_split hv
     rename_i va h1
     val_of h1))

-- An operation of two operands has a value where both operands have one.
set_option hygiene false in
local macro "binop " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hAp t ht
   simp only [failT, tyE_eq $ha, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
   obtain ⟨x, hx, y, hy, rfl⟩ := ht
   refine falseIff_congr (falseIff_or ($iha hE hV hwf hC hVars hAp hx)
     ($ihb hE hV hwf hC hVars hAp hy)) (val_iff2 hO ?_ ?_)
   · intro n va vb h1 h2
     have hT := (val_ty hO hty hS hP hE hwf hC hVars $ha h1).1
     have hT' := (val_ty hO hty hS hP hE hwf hC hVars $hb h2).1
     vds hT
     vds hT'
     rw [fevalA]
     simp only [feval_stringA, h1, h2]
     op_ok
   · intro n v hv
     rw [fevalA] at hv
     ok_split hv
     rename_i va h1
     ok_split hv
     rename_i vb h2
     exact ⟨by val_of h1, by val_of h2⟩))

-- An operation of two operands that compares their elements, of a type that the semantics
-- compares.
set_option hygiene false in
local macro "eqop " ha:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hAp t ht
   simp only [failT, tyE_eq $ha, elTy] at ht
   split at ht
   swap
   · cases ht
   rename_i hE0
   have hEq := eqTy_of_check hS.data hE0
   simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
   obtain ⟨x, hx, y, hy, rfl⟩ := ht
   refine falseIff_congr (falseIff_or ($iha hE hV hwf hC hVars hAp hx)
     ($ihb hE hV hwf hC hVars hAp hy)) (val_iff2 hO ?_ ?_)
   swap
   · intro n v hv
     rw [fevalA] at hv
     ok_split hv
     rename_i va h1
     ok_split hv
     rename_i vb h2
     exact ⟨by val_of h1, by val_of h2⟩
   intro n va vb h1 h2))

-- A division of two integers has a value where both operands have one and the divisor isn't zero.
set_option hygiene false in
local macro "int_divop " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hAp t ht
   simp only [failT, tyE_eq $ha, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
   obtain ⟨x, hx, y, hy, rfl⟩ := ht
   obtain ⟨bz, hbz⟩ := eq_zero_isBool (M := M) (tr D S _ _)
   refine falseIff_congr (falseIff_or3 ($iha hE hV hwf hC hVars hAp hx) ($ihb hE hV hwf hC hVars hAp hy)
     hbz) ⟨?_, ?_⟩
   · rintro ⟨hva, hvb, hz⟩
     obtain ⟨n, va, vb, h1, h2⟩ := val_both hO hva hvb
     obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $ha h1
     obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $hb h2
     have hj : j ≠ 0 := (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars $hb h2).2 hbz).mp hz
     exact ⟨n, _, by
       rw [fevalA, h1, h2]
       simp only [arith_div, arith_rem, arith_mod, hj, ↓reduceDIte]
       rfl⟩
   · rintro ⟨n, v, hv⟩
     rw [fevalA] at hv
     ok_split hv
     rename_i va h1
     ok_split hv
     rename_i vb h2
     obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $ha h1
     obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars $hb h2
     simp only [arith_div, arith_rem, arith_mod] at hv
     split at hv
     · cases hv
     rename_i hj
     exact ⟨⟨n, _, h1⟩, ⟨n, _, h2⟩,
       (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars $hb h2).2 hbz).mpr hj⟩))

include hO hty hS hP in
/-- `failT_spec`, of a conjunction. -/
theorem failAnd_spec [G.Reads] : ∀ (es : List Expr), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
    (∀ e ∈ es, FailSpec G O P D S call app Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
    ∀ {t : SmtTerm}, failAnd D S call app Γ es = some t → FalseIff M t (Val G O P env (.And es))
  | [], _, _, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failAnd, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [fevalA, feval_andA]⟩, fun _ => rfl⟩
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failAnd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have he := hes e List.mem_cons_self
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) he
    refine falseIff_congr (falseIff_or_and (ih e List.mem_cons_self hE hV hwf hC hVars hAp hx) hbc
      (failAnd_spec es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
        (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars hAp hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      subst this
      cases bc
      · exact ⟨n, _, by rw [fevalA, feval_andA, fbool_of h1]; dsimp only
                        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]⟩
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        have h2' := val_le hO (Int.le_max_right n m) h2
        rw [fevalA] at h2'
        rw [fevalA, feval_andA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact h2'
    · rintro ⟨n, v, hv⟩
      rw [fevalA, feval_andA] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_⟩
      subst hbt
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      exact ⟨n, v, by rw [fevalA]; exact hv⟩

include hO hty hS hP in
/-- `failT_spec`, of a disjunction. -/
theorem failOr_spec [G.Reads] : ∀ (es : List Expr), (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
    (∀ e ∈ es, FailSpec G O P D S call app Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
    ∀ {t : SmtTerm}, failOr D S call app Γ es = some t → FalseIff M t (Val G O P env (.Or es))
  | [], _, _, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failOr, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [fevalA, feval_orA]⟩, fun _ => rfl⟩
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failOr, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have he := hes e List.mem_cons_self
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) he
    refine falseIff_congr (falseIff_or_and_not (ih e List.mem_cons_self hE hV hwf hC hVars hAp hx) hbc
      (failOr_spec es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
        (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars hAp hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      subst this
      cases bc
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        have h2' := val_le hO (Int.le_max_right n m) h2
        rw [fevalA] at h2'
        rw [fevalA, feval_orA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
        exact h2'
      · exact ⟨n, _, by rw [fevalA, feval_orA, fbool_of h1]; dsimp only
                        rw [dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA, feval_orA] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars he h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbf => ?_⟩
      subst hbf
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      exact ⟨n, v, by rw [fevalA]; exact hv⟩

include hO in
/-- The values of expressions with some fuel are their values with more. -/
theorem list_le {n m : Int} (hnm : n ≤ m) {es : List Expr} {vs : List Value}
    (h : feval_list G O P n env es = .Ok vs) : feval_list G O P m env es = .Ok vs :=
  (Inox.FMono.le_eval_list fun a _ => Inox.FMono.feval_mono_all hO hnm a env).ok h

include hO in
/-- `failT_spec`, of the arguments of a call. -/
theorem failArgs_spec : ∀ (es : List Expr) (Ts : List Ty), es.length = Ts.length →
    (∀ p ∈ es.zip Ts, FailSpec G O P D S call app Γ p.1) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
    ∀ {t : SmtTerm}, failArgs D S call app Γ es = some t →
      FalseIff M t (∃ n vs, feval_list G O P n env es = .Ok vs)
  | [], _, _, _, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failArgs, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, [], by rw [feval_listA]⟩, fun _ => rfl⟩
  | _ :: _, [], hl, _, _, _, _, _, _, _, _, _, _, _ => by simp at hl
  | e :: es, T :: Ts, hl, ih, env, M, hE, hV, hwf, hC, hVars, hAp, t, ht => by
    simp only [failArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    refine falseIff_congr (falseIff_or (ih (e, T) (.head _) hE hV hwf hC hVars hAp hx)
      (failArgs_spec es Ts (by simpa using hl) (fun p hp => ih p (.tail _ hp))
        hE hV hwf hC hVars hAp hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, v, h1⟩, m, vs, h2⟩
      refine ⟨max n m, v :: vs, ?_⟩
      rw [feval_listA, val_le hO (Int.le_max_left n m) h1]
      dsimp only
      rw [list_le hO (Int.le_max_right n m) h2]
    · rintro ⟨n, vs, hv⟩
      rw [feval_listA] at hv
      ok_split hv
      rename_i v h1
      ok_split hv
      rename_i ws h2
      exact ⟨⟨n, v, h1⟩, n, ws, h2⟩

set_option maxHeartbeats 4000000 in
include hO hty hS hP in
/-- The term of the failure of an expression of the fragment is a Boolean of the models that
agree with the calls and the variables, false exactly where the expression has a value. -/
theorem failT_spec [G.Reads] (hcall : CallSpec G O P D S call) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) :
    FailSpec G O P D S call app Γ e := by
  induction h generalizing app with
  | var hx _ =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    obtain ⟨v, hv⟩ := hV _ _ hx
    exact ⟨false, rfl, fun _ => ⟨0, v, by rw [fevalA]; exact hv⟩, fun _ => rfl⟩
  | int i =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [fevalA]⟩, fun _ => rfl⟩
  | bvLit _ _ _ | strLit _ =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [fevalA]⟩,
      fun _ => rfl⟩
  | bool b =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, _, by rw [fevalA]⟩, fun _ => rfl⟩
  | not ha iha =>
    intro env M hE hV hwf hC hVars hAp t ht
    rw [failT] at ht
    refine falseIff_congr (iha hE hV hwf hC hVars hAp ht) ⟨?_, ?_⟩
    · rintro ⟨n, v, hv⟩
      obtain ⟨b, rfl, -⟩ := val_bool hO hty hS hP hE hwf hC hVars ha hv
      exact ⟨n, _, by rw [fevalA, fbool_of hv]⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i b hb
      exact ⟨n, _, eval_bool_ok hb⟩
  | uminus ha iha => unop ha iha
  | rNeg ha iha => unop ha iha
  | bvNeg ha iha => unop ha iha
  | bvNot ha iha => unop ha iha
  | u2s ha iha => unop ha iha
  | s2u ha iha => unop ha iha
  | narrow ha _ _ iha => unop ha iha
  | widen ha _ iha => unop ha iha
  | bv2int ha iha => unop ha iha
  | int2bv ha _ iha => unop ha iha
  | strLen ha iha => unop ha iha
  | plus ha hb iha ihb => binop ha hb iha ihb
  | minus ha hb iha ihb => binop ha hb iha ihb
  | times ha hb iha ihb => binop ha hb iha ihb
  | lt ha hb iha ihb => binop ha hb iha ihb
  | le ha hb iha ihb => binop ha hb iha ihb
  | gt ha hb iha ihb => binop ha hb iha ihb
  | ge ha hb iha ihb => binop ha hb iha ihb
  | rPlus ha hb iha ihb => binop ha hb iha ihb
  | rMinus ha hb iha ihb => binop ha hb iha ihb
  | rTimes ha hb iha ihb => binop ha hb iha ihb
  | rLt ha hb iha ihb => binop ha hb iha ihb
  | rGt ha hb iha ihb => binop ha hb iha ihb
  | rLe ha hb iha ihb => binop ha hb iha ihb
  | rGe ha hb iha ihb => binop ha hb iha ihb
  | bvPlus ha hb iha ihb => binop ha hb iha ihb
  | bvMinus ha hb iha ihb => binop ha hb iha ihb
  | bvTimes ha hb iha ihb => binop ha hb iha ihb
  | bvDiv ha hb iha ihb => binop ha hb iha ihb
  | bvRem ha hb iha ihb => binop ha hb iha ihb
  | bvMod ha hb iha ihb => binop ha hb iha ihb
  | sDiv ha hb iha ihb => binop ha hb iha ihb
  | sRem ha hb iha ihb => binop ha hb iha ihb
  | sMod ha hb iha ihb => binop ha hb iha ihb
  | bvLt ha hb iha ihb => binop ha hb iha ihb
  | bvGt ha hb iha ihb => binop ha hb iha ihb
  | bvLe ha hb iha ihb => binop ha hb iha ihb
  | bvGe ha hb iha ihb => binop ha hb iha ihb
  | sLt ha hb iha ihb => binop ha hb iha ihb
  | sGt ha hb iha ihb => binop ha hb iha ihb
  | sLe ha hb iha ihb => binop ha hb iha ihb
  | sGe ha hb iha ihb => binop ha hb iha ihb
  | bvAnd ha hb iha ihb => binop ha hb iha ihb
  | bvOr ha hb iha ihb => binop ha hb iha ihb
  | bvXor ha hb iha ihb => binop ha hb iha ihb
  | bvShl ha hb iha ihb => binop ha hb iha ihb
  | bvAShr ha hb iha ihb => binop ha hb iha ihb
  | bvLShr ha hb iha ihb => binop ha hb iha ihb
  | strConcat ha hb iha ihb => binop ha hb iha ihb
  | div ha hb iha ihb => int_divop ha hb iha ihb
  | rem ha hb iha ihb => int_divop ha hb iha ihb
  | mod ha hb iha ihb => int_divop ha hb iha ihb
  | equals ha hb _ iha ihb =>
    eqop ha iha ihb
    rw [fevalA, h1, h2]
    dsimp only
    rw [value_eq_hasV hS.data hO P hP.data hEq (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      (val_ty hO hty hS hP hE hwf hC hVars hb h2).1]
    exact ⟨_, rfl⟩
  | setAdd ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨ys, hys, -⟩ := insert_total (n := n) hO (cmpOk_of_eqTy hS.data hO hP.data hEq) hxs
      (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hys]
    exact ⟨_, rfl⟩
  | elementOf ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    obtain ⟨ys, hys⟩ := contains_ok (n := n) hO (cmpOk_of_eqTy hS.data hO hP.data hEq) hxs
      (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hys]
    exact ⟨_, rfl⟩
  | subsetOf ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨B', ys, rfl, -, -, hys⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    obtain ⟨zs, hzs⟩ := subset_total (n := n) hO (cmpOk_of_eqTy hS.data hO hP.data hEq) hxs hys
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hzs]
    exact ⟨_, rfl⟩
  | setUnion ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨B', ys, rfl, -, -, hys⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    obtain ⟨zs, hzs⟩ := insert_all_total (n := n) hO (cmpOk_of_eqTy hS.data hO hP.data hEq)
      hxs hys
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hzs]
    exact ⟨_, rfl⟩
  | setInter ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨B', ys, rfl, -, -, hys⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    obtain ⟨zs, hzs⟩ := filter_total (n := n) (keep := true) hO (cmpOk_of_eqTy hS.data hO hP.data hEq)
      hys hxs
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hzs]
    exact ⟨_, rfl⟩
  | setDiff ha hb _ iha ihb =>
    eqop ha iha ihb
    obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨B', ys, rfl, -, -, hys⟩ := hasV_set (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    obtain ⟨zs, hzs⟩ := filter_total (n := n) (keep := false) hO (cmpOk_of_eqTy hS.data hO hP.data hEq)
      hys hxs
    rw [fevalA]
    simp only [feval_setA, h1, h2, set_elems, hzs]
    exact ⟨_, rfl⟩
  | mapApply ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    refine falseIff_congr (falseIff_or (iha hE hV hwf hC hVars hAp hx)
      (ihb hE hV hwf hC hVars hAp hy)) (val_iff2 hO ?_ ?_)
    · intro n va vb h1 h2
      have hT := (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨A', B', xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hT
      rw [fevalA, h1, h2]
      exact ⟨_, (map_get_hasV hS.data hO P hP.data (hasV_fragTy hT).2.2.2.1 hxs hd
        (val_ty hO hty hS hP hE hwf hC hVars hb h2).1).1⟩
    · intro n v hv
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      ok_split hv
      rename_i vb h2
      exact ⟨⟨n, va, h1⟩, ⟨n, vb, h2⟩⟩
  | mapUpdated ha hb hc iha ihb ihc =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ht
    refine falseIff_congr (falseIff_or (iha hE hV hwf hC hVars hAp hx)
      (falseIff_or (ihb hE hV hwf hC hVars hAp hy) (ihc hE hV hwf hC hVars hAp hz)))
      (val_iff3 hO ?_ ?_)
    · intro n va vb vc h1 h2 h3
      have hT := (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨A', B', xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hT
      obtain ⟨ys, hys⟩ := map_put_total (fuel := n) (v := vc) hS.data hO P hP.data
        (hasV_fragTy hT).2.2.2.1 (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
        fun e he => (hxs e he).1
      rw [fevalA, h1, h2, h3]
      dsimp only
      rw [hys]
      exact ⟨_, rfl⟩
    · intro n v hv
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      ok_split hv
      rename_i vb h2
      ok_split hv
      rename_i vc h3
      exact ⟨⟨n, va, h1⟩, ⟨n, vb, h2⟩, ⟨n, vc, h3⟩⟩
  | substr ha hb hc iha ihb ihc =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ht
    refine falseIff_congr (falseIff_or (iha hE hV hwf hC hVars hAp hx)
      (falseIff_or (ihb hE hV hwf hC hVars hAp hy) (ihc hE hV hwf hC hVars hAp hz)))
      (val_iff3 hO ?_ ?_)
    · intro n va vb vc h1 h2 h3
      obtain ⟨cs, rfl⟩ := hasV_string (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars hb h2
      obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars hc h3
      rw [fevalA]
      simp only [feval_stringA, feval_intA, h1, h2, h3]
      split <;> exact ⟨_, rfl⟩
    · intro n v hv
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      ok_split hv
      rename_i vb h2
      ok_split hv
      rename_i vc h3
      exact ⟨by val_of h1, by val_of h2, by val_of h3⟩
  | rDiv ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, tyE_eq ha, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨bz, hbz⟩ := eq_isBool (M := M) (tr D S _ _) (.qdiv (.Numeral 0) (.Numeral 1))
    refine falseIff_congr (falseIff_or3 (iha hE hV hwf hC hVars hAp hx)
      (ihb hE hV hwf hC hVars hAp hy) hbz) ⟨?_, ?_⟩
    · rintro ⟨hva, hvb, hz⟩
      obtain ⟨n, va, vb, h1, h2⟩ := val_both hO hva hvb
      obtain ⟨p, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨q, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
      have hq := (eq_zero_real_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mp hz
      refine ⟨n, ?_⟩
      rw [fevalA, h1, h2]
      simp only [arith_div, Rat.num_eq_zero, hq, dite_false]
      exact real_ok _ (Int.mul_ne_zero (by simp) (by simp [hq]))
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      ok_split hv
      rename_i vb h2
      obtain ⟨p, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      obtain ⟨q, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
      have hq : q ≠ 0 := by
        rintro rfl
        simp [arith_div] at hv
      exact ⟨⟨n, _, h1⟩, ⟨n, _, h2⟩,
        (eq_zero_real_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mpr hq⟩
  | isCons hc ha iha =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT] at ht
    refine falseIff_congr (iha hE hV hwf hC hVars hAp ht) (val_iff1 ?_ ?_)
    · intro n va h1
      obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
      rw [fevalA, h1]
      exact ⟨_, rfl⟩
    · intro n v hv
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      exact ⟨n, va, h1⟩
  | tupSel ha h1 hT iha =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT] at ht
    refine falseIff_congr (iha hE hV hwf hC hVars hAp ht) (val_iff1 ?_ ?_)
    · intro n va hva
      obtain ⟨vs, rfl, hvs⟩ := hasV_tuple (val_ty hO hty hS hP hE hwf hC hVars ha hva).1
      rw [fevalA, hva]
      exact nth_ok h1 (by rw [hvs.length_eq]; exact (List.getElem?_eq_some_iff.mp hT).1)
    · intro n v hv
      rw [fevalA] at hv
      ok_split hv
      rename_i va h1
      exact ⟨n, va, h1⟩
  | @sel Γ a s d i j T hs ha iha =>
    intro env M hE hV hwf hC hVars hAp t ht
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hs
    have hc := findCtor_of hS.data hd hi
    simp only [failT, hs, hi, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    have hcons : HasTy D S Γ (.IsConstructor a c) .BooleanType := .isCons hc ha
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) hcons
    obtain ⟨bx, hbx, hxp⟩ := iha hE hV hwf hC hVars hAp hx
    refine ⟨bx || !bc, by simp only [__smtx_model_eval, hbx, hbc]; rfl, ?_⟩
    -- the test of the constructor, where the value has one
    have htest : ∀ {n : Int} {c' : Id} {tps : List Ty} {vs : List Value},
        feval G O P n env a = .Ok (.ADTV c' tps vs) → bc = decide (c = c') := by
      intro n c' tps vs hv
      have := val_tr hO hty hS hP hE hwf hC hVars hcons (n := n)
        (v := .BoolV (decide (c = c'))) (by rw [fevalA, hv]) hbc
      cases this
      rfl
    constructor
    · intro h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, va, hva⟩ := hxp.mp rfl
      obtain ⟨c', vs, d', i', fs', rfl, hc', -, hvs⟩ :=
        hasV_data (val_ty hO hty hS hP hE hwf hC hVars ha hva).1
      obtain rfl : c = c' := by simpa using htest hva
      rw [hc] at hc'
      cases hc'
      obtain ⟨v, hv⟩ := select_field_ok (by simpa using hvs.length_eq) hj
      refine ⟨n, v, ?_⟩
      rw [fevalA, hva]
      have hPD := hP.data
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c d i fs hc
      simp only [hlc, Graph.Reads.sel]
      rw [select_field_params hps]
      exact hv
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i va hva
      obtain ⟨c', vs, d', i', fs', rfl, hc', -, hvs⟩ :=
        hasV_data (val_ty hO hty hS hP hE hwf hC hVars ha hva).1
      have hbx0 := hxp.mpr ⟨n, _, hva⟩
      have hPD := hP.data
      have hsel : select_field (fs'.map fun f => Param.Param f.1 f.2) vs s = .Ok v := by
        cases P with
        | Program fns cs ss is eq _ =>
        obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c' d' i' fs' hc'
        simp only [hlc, Graph.Reads.sel] at hv
        rw [← select_field_params hps]
        exact hv
      obtain ⟨j', T', hj', -⟩ := select_field_spec fs' vs hsel
      obtain ⟨hd', hi'⟩ := findCtor_spec hc'
      have hfs := findSel_of hS.data hd' hi' hj'
      rw [hs] at hfs
      cases hfs
      rw [hi] at hi'
      cases hi'
      rw [hbx0, htest hva]
      simp
  | frac hd =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, by rw [fevalA]; exact real_ok _ hd⟩, fun _ => rfl⟩
  | @adt Γ c d i fs args hc hl _ ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT] at ht
    refine falseIff_congr (failArgs_spec hO args (fs.map Prod.snd) (by simpa using hl)
      (fun p hp => ih p hp) hE hV hwf hC hVars hAp ht) ⟨?_, ?_⟩
    · rintro ⟨n, vs, hvs⟩
      refine ⟨n, ?_⟩
      rw [fevalA, hvs]
      have hPD := hP.data
      cases P with
      | Program _ _ _ _ _ _ =>
      obtain ⟨⟨_, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
      dsimp only
      rw [fconstructA]
      simp only [hlc, hls]
      exact ⟨_, rfl⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i vs hvs
      exact ⟨n, vs, hvs⟩
  | @tuple Γ es Ts _ hl _ ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT] at ht
    refine falseIff_congr (failArgs_spec hO es Ts hl (fun p hp => ih p hp)
      hE hV hwf hC hVars hAp ht) ⟨?_, ?_⟩
    · rintro ⟨n, vs, hvs⟩
      exact ⟨n, _, by rw [fevalA, hvs]⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i vs hvs
      exact ⟨n, vs, hvs⟩
  | setEmpty _ =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, failArgs, Option.some.injEq] at ht
    subst ht
    exact ⟨false, rfl, fun _ => ⟨0, by
      rw [fevalA, feval_listA]; simp only [set_insert_all]; exact ⟨_, rfl⟩⟩, fun _ => rfl⟩
  | @setOne Γ a A _ _ ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT] at ht
    refine falseIff_congr (failArgs_spec hO [a] [A] rfl
      (by intro p hp; simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
          subst hp; exact ih) hE hV hwf hC hVars hAp ht) ⟨?_, ?_⟩
    · rintro ⟨n, vs, hvs⟩
      have hvs' := hvs
      rw [feval_listA] at hvs
      ok_split hvs
      rename_i w hw
      ok_split hvs
      rename_i ws hws
      rw [feval_listA] at hws
      cases hws
      cases hvs
      refine ⟨n, ?_⟩
      rw [fevalA, hvs']
      dsimp only
      rw [set_insert_all_one hO]
      exact ⟨_, rfl⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i vs hvs
      exact ⟨n, vs, hvs⟩
  | @letIn Γ x a b T U hx hu ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, tyE_eq ha, Option.bind_eq_some_iff] at ht
    obtain ⟨fv, hfv, fb, hfb, ht⟩ := ht
    split at ht
    swap
    · cases ht
    rename_i hnb
    cases ht
    obtain ⟨bv, hbv, hvp⟩ := iha hE hV hwf hC hVars hAp hfv
    cases bv
    swap
    · refine ⟨true, by simp only [__smtx_model_eval, hbv]; rfl, ⟨fun h => Bool.noConfusion h, ?_⟩⟩
      rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i w hw
      exact absurd (hvp.mpr ⟨n, w, hw⟩) (by simp)
    obtain ⟨n, w, hw⟩ := hvp.mp rfl
    obtain ⟨hwT, hwM⟩ := val_ty hO hty hS hP hE hwf hC hVars ha hw
    have hM' := fun m => letIn_model (G := G) (O := O) (P := P) (n := m) hS hx hwT hwf (hC m)
      hVars hwM
    obtain ⟨bb, hbb, hbp⟩ := ihb (envTy_bind hE hwT) (by
      intro y Y hy
      rw [lookup_env_bind]
      split
      · exact ⟨w, rfl⟩
      · rename_i hyx
        simp only [List.lookup_cons] at hy
        split at hy
        · rename_i h
          exact absurd (by simpa using h) hyx
        · exact hV y Y hy) (hM' 0).1 (fun m => (hM' m).2.1) (hM' 0).2.2 appSpec_none hfb
    refine ⟨bb, ?_, hbp.trans ⟨?_, ?_⟩⟩
    · simp only [__smtx_model_eval, hbv]
      rw [eval_subst (fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hu, plainHead_tr ha⟩) M _ hnb, hbb]
      rfl
    · rintro ⟨m, v, hv⟩
      refine ⟨max n m, v, ?_⟩
      rw [fevalA, val_le hO (Int.le_max_left n m) hw]
      exact val_le hO (Int.le_max_right n m) hv
    · rintro ⟨m, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i w' hw'
      have h1 := val_le hO (Int.le_max_left n m) hw
      have h2 := val_le hO (Int.le_max_right n m) hw'
      rw [h1] at h2
      cases h2
      exact ⟨m, v, hv⟩
  | ite hc ha hb ihc iha ihb =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) hc
    refine falseIff_congr (falseIff_ite (ihc hE hV hwf hC hVars hAp hx) hbc
      (iha hE hV hwf hC hVars hAp hy) (ihb hE hV hwf hC hVars hAp hz)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, vc, h1⟩, hq, hr⟩
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      subst this
      cases bc
      · obtain ⟨m, v, h2⟩ := hr rfl
        refine ⟨max n m, v, ?_⟩
        rw [fevalA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
        exact val_le hO (Int.le_max_right n m) h2
      · obtain ⟨m, v, h2⟩ := hq rfl
        refine ⟨max n m, v, ?_⟩
        rw [fevalA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact val_le hO (Int.le_max_right n m) h2
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_, fun hbf => ?_⟩
      · subst hbt
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
        exact ⟨n, v, hv⟩
      · subst hbf
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
        exact ⟨n, v, hv⟩
  | implies ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) ha
    refine falseIff_congr (falseIff_or_and (iha hE hV hwf hC hVars hAp hx) hbc
      (ihb hE hV hwf hC hVars hAp hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, va, h1⟩, hq⟩
      have := val_tr hO hty hS hP hE hwf hC hVars ha h1 hbc
      subst this
      cases bc
      · exact ⟨n, _, by rw [fevalA, fbool_of h1]; dsimp only
                        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]⟩
      · obtain ⟨m, v, h2⟩ := hq rfl
        obtain ⟨b', rfl, -⟩ := val_bool hO hty hS hP hE hwf hC hVars hb h2
        exact ⟨max n m, _, by
          rw [fevalA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
          dsimp only
          rw [dite_eq_left_of_eq_true (eq_true rfl),
            fbool_of (val_le hO (Int.le_max_right n m) h2)]⟩
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars ha h1 hbc
      cases this
      refine ⟨⟨n, _, h1⟩, fun hbt => ?_⟩
      subst hbt
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      ok_split hv
      rename_i b'' hb''
      exact ⟨n, _, eval_bool_ok hb''⟩
  | assume hc ha ihc iha =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    obtain ⟨bc, hbc⟩ := tr_bool hty hS hwf (M := M) hc
    refine falseIff_congr (falseIff_assume (ihc hE hV hwf hC hVars hAp hx) hbc
      (iha hE hV hwf hC hVars hAp hy)) ⟨?_, ?_⟩
    · rintro ⟨⟨n, vc, h1⟩, rfl, m, v, h2⟩
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      subst this
      refine ⟨max n m, v, ?_⟩
      rw [fevalA, fbool_of (val_le hO (Int.le_max_left n m) h1)]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      exact val_le hO (Int.le_max_right n m) h2
    · rintro ⟨n, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i b' hb'
      have h1 := eval_bool_ok hb'
      have := val_tr hO hty hS hP hE hwf hC hVars hc h1 hbc
      cases this
      cases bc
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
        cases hv
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
        exact ⟨⟨n, _, h1⟩, rfl, n, v, hv⟩
  | and hes ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    rw [failT] at ht
    exact failAnd_spec hO hty hS hP _ hes (fun e he => ih e he) hE hV hwf hC hVars hAp ht
  | or hes ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    rw [failT] at ht
    exact failOr_spec hO hty hS hP _ hes (fun e he => ih e he) hE hV hwf hC hVars hAp ht
  | @invoke Γ s args hs hl hargs _ ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    obtain ⟨hmem, -⟩ := findSig_spec hs
    simp only [failT, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨y, hy, z, hz, rfl⟩ := ht
    obtain ⟨b, hb, hbp⟩ := failArgs_spec hO args (s.params.map Prod.snd) (by simpa using hl)
      (fun p hp => ih p hp)
      hE hV hwf hC hVars hAp hy
    cases b
    · obtain ⟨n, vs, hvs⟩ := hbp.mp rfl
      obtain ⟨hvT, hvM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
        (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n) (hargs p hp)) hvs
      have hts : (trs D S Γ args).map (__smtx_model_eval M) = vs.map (trV D) := by
        rw [trs_eq]
        exact hvM M hwf (hC n) hVars
      obtain ⟨bz, hbz, hzp⟩ := hcall s hmem hwf hC vs _ hvT hts (env_types env) hz
      refine ⟨bz, by simp only [__smtx_model_eval, hb, hbz]; rfl, hzp.trans ⟨?_, ?_⟩⟩
      · rintro ⟨m, v, hv⟩
        refine ⟨max n m, v, ?_⟩
        rw [fevalA, list_le hO (Int.le_max_left n m) hvs]
        exact (Inox.FMono.fcall_mono_all hO (Int.le_max_right n m) _ _ _ _).ok hv
      · rintro ⟨m, v, hv⟩
        rw [fevalA] at hv
        ok_split hv
        rename_i vs' hvs'
        have : vs' = vs := by
          have h1 := list_le hO (Int.le_max_left n m) hvs
          have h2 := list_le hO (Int.le_max_right n m) hvs'
          rw [h1] at h2
          cases h2
          rfl
        subst this
        exact ⟨m, v, hv⟩
    · refine ⟨true, by simp only [__smtx_model_eval, hb]; rfl, ⟨fun h => Bool.noConfusion h, ?_⟩⟩
      rintro ⟨m, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i vs' hvs'
      exact absurd (hbp.mpr ⟨m, vs', hvs'⟩) (by simp)
  | @app Γ f args As B s hs hf hl hargs ihf ih =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, tyE_eq hf] at ht
    split at ht
    swap
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
      obtain ⟨c, hcf, y, hy, z, hz, rfl⟩ := ht
      obtain rfl := varOf_some hcf
      have hc : Γ.lookup c = some (.FunctionType As B) := by
        cases hf
        assumption
      obtain ⟨by', hby, hyp⟩ := failArgs_spec hO args As hl (fun p hp => ih p hp)
        hE hV hwf hC hVars hAp hy
      cases by'
      swap
      · refine ⟨true, by simp only [__smtx_model_eval, hby]; rfl,
          ⟨fun h => Bool.noConfusion h, ?_⟩⟩
        rintro ⟨m, v, hv⟩
        rw [fevalA] at hv
        ok_split hv
        rename_i fv hfv
        ok_split hv
        rename_i vs' hvs'
        exact absurd (hyp.mpr ⟨m, vs', hvs'⟩) (by simp)
      obtain ⟨n2, vs, hvs⟩ := hyp.mp rfl
      obtain ⟨hvT, hvM⟩ := ev_list hE args As vs hl
        (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n2) (hargs p hp)) hvs
      have hts : (trs D S Γ args).map (__smtx_model_eval M) = vs.map (trV D) := by
        rw [trs_eq]
        exact hvM M hwf (hC n2) hVars
      obtain ⟨bz, hbz, hzp⟩ := hAp c As B _ vs hc hvT hts hz
      refine ⟨bz, by simp only [__smtx_model_eval, hby, hbz]; rfl, hzp.trans ⟨?_, ?_⟩⟩
      · rintro ⟨n3, w, a, hw, ha⟩
        have hfv : feval G O P 0 env (.Variable c) = .Ok w := by
          rw [fevalA]
          exact hw
        refine ⟨max (max 0 n2) n3, a, ?_⟩
        rw [fevalA, val_le hO (by omega) hfv]
        dsimp only
        rw [list_le hO (by omega) hvs]
        exact (Inox.FMono.fapply_mono_all hO (by omega) w vs).ok ha
      · rintro ⟨m, v, hv⟩
        rw [fevalA] at hv
        ok_split hv
        rename_i fv' hfv'
        ok_split hv
        rename_i vs' hvs'
        have h1 : lookup_var (env_vars env) c = .Ok fv' := by
          rw [fevalA] at hfv'; exact hfv'
        have h2 : vs' = vs := by
          have h1 := list_le hO (Int.le_max_left n2 m) hvs
          have h2 := list_le hO (Int.le_max_right n2 m) hvs'
          rw [h1] at h2
          cases h2
          rfl
        subst h2
        exact ⟨m, fv', v, h1, hv⟩
    next sF hsF =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    have hFm : sF ∈ S := List.mem_of_find?_eq_some hsF
    have hFp := List.find?_some hsF
    simp only [Bool.and_eq_true] at hFp
    have hFps := tysBeq_eq _ _ hFp.2
    obtain ⟨bx, hbx, hxp⟩ := ihf hE hV hwf hC hVars hAp hx
    obtain ⟨by', hby, hyp⟩ := failArgs_spec hO args As hl (fun p hp => ih p hp)
        hE hV hwf hC hVars hAp hy
    cases bx
    swap
    · refine ⟨true, by simp only [__smtx_model_eval, hbx, hby]; rfl, ⟨fun h => Bool.noConfusion h, ?_⟩⟩
      rintro ⟨m, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i fv hfv
      exact absurd (hxp.mpr ⟨m, fv, hfv⟩) (by simp)
    cases by'
    swap
    · refine ⟨true, by simp only [__smtx_model_eval, hbx, hby]; rfl, ⟨fun h => Bool.noConfusion h, ?_⟩⟩
      rintro ⟨m, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i fv hfv
      ok_split hv
      rename_i vs' hvs'
      exact absurd (hyp.mpr ⟨m, vs', hvs'⟩) (by simp)
    obtain ⟨n1, fv, hfv⟩ := hxp.mp rfl
    obtain ⟨n2, vs, hvs⟩ := hyp.mp rfl
    obtain ⟨hfT, hfM⟩ := val_ty hO hty hS hP hE hwf hC hVars hf hfv
    obtain ⟨hvT, hvM⟩ := ev_list hE args As vs hl
      (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n2) (hargs p hp)) hvs
    obtain ⟨b, hb⟩ : ∃ b, decide (Fails G O P fv vs) = b := ⟨_, rfl⟩
    have hbt : b = true ↔ ∀ n a, fapply G O P n fv vs ≠ .Ok a := hb ▸ decide_eq_true_iff
    have hcF := (hC 1).2.2.1 sF hFm hFp.1 fv vs (by rw [hFps]; exact .cons hfT hvT)
    rw [hb] at hcF
    have hev : __smtx_model_eval M (spine (.UConst (nm sF.name) (sF.toDef D).ty)
        (tr D S Γ f :: trs D S Γ args)) = .Boolean b := by
      rw [eval_spine _ _ _ rfl]
      simp only [List.map_cons]
      rw [hfM, trs_eq, hvM M hwf (hC n2) hVars]
      exact hcF
    refine ⟨b, by simp only [__smtx_model_eval, hbx, hby, hev]; rfl, ?_, ?_⟩
    · intro hbF
      have hex : ∃ n a, fapply G O P n fv vs = .Ok a := by
        apply Classical.byContradiction
        intro hne
        have := hbt.mpr (fun n a h => hne ⟨n, a, h⟩)
        rw [hbF] at this
        cases this
      obtain ⟨n3, a, ha⟩ := hex
      refine ⟨max (max n1 n2) n3, a, ?_⟩
      rw [fevalA, val_le hO (by omega) hfv]
      dsimp only
      rw [list_le hO (by omega) hvs]
      exact (Inox.FMono.fapply_mono_all hO (by omega) fv vs).ok ha
    · rintro ⟨m, v, hv⟩
      rw [fevalA] at hv
      ok_split hv
      rename_i fv' hfv'
      ok_split hv
      rename_i vs' hvs'
      have h1 : fv' = fv := by
        have h1 := val_le hO (Int.le_max_left n1 m) hfv
        have h2 := val_le hO (Int.le_max_right n1 m) hfv'
        rw [h1] at h2
        cases h2
        rfl
      have h2 : vs' = vs := by
        have h1 := list_le hO (Int.le_max_left n2 m) hvs
        have h2 := list_le hO (Int.le_max_right n2 m) hvs'
        rw [h1] at h2
        cases h2
        rfl
      subst h1 h2
      cases b
      · rfl
      · exact absurd hv (hbt.mp rfl m v)
  | _ =>
    intro env M hE hV hwf hC hVars hAp t ht
    simp only [failT, reduceCtorEq] at ht

/-- The term of whether the call of the function `f`, with a body among `B`, to the arguments of
the terms `ts` has no value: the failure term of the body at the arguments, with the calls of the
body `k` deep at most, and `base` for the calls of the functions without a body in `B`. -/
def failKW (D : List Data) (S : List Sig) (base : Id → List SmtTerm → Option SmtTerm)
    (B : List (Sig × Expr)) : Nat → Id → List SmtTerm → Option SmtTerm
  | 0, f, ts => base f ts
  | k + 1, f, ts =>
    match B.find? (·.1.name == f) with
    | some (s, body) =>
      (failT D S (failKW D S base B k) (fun _ _ => none) s.params body).bind fun ft =>
        if (noBinder ft && paramsB (ptys D s.params) ts) = true then
          some (substSmt (bindParams (ptys D s.params) ts) ft)
        else none
    | none => base f ts

/-- `failKW` where the calls of the functions without a body have no term. -/
abbrev failK (D : List Data) (S : List Sig) (B : List (Sig × Expr)) :
    Nat → Id → List SmtTerm → Option SmtTerm :=
  failKW D S (fun _ _ => none) B

include hO hty hS hP in
/-- The terms of `failKW` are those of the failures of the calls, where those of `base` are. -/
theorem failKW_spec [G.Reads] {base : Id → List SmtTerm → Option SmtTerm}
    (hbase : CallSpec G O P D S base) {B : List (Sig × Expr)}
    (hB : ∀ p ∈ B, p.1 ∈ S ∧ HasBody G P p.1 p.2 ∧ HasTy D S p.1.params p.2 p.1.ret) :
    ∀ k : Nat, CallSpec G O P D S (failKW D S base B k)
  | 0 => hbase
  | k + 1 => by
    intro s hs M hwf hC vs ts hvs hts tenv t ht
    rw [failKW] at ht
    split at ht
    swap
    · exact hbase s hs hwf hC vs ts hvs hts tenv ht
    next s' body hfind =>
    obtain ⟨hs', hbody, hbty⟩ := hB _ (List.mem_of_find?_eq_some hfind)
    have hname := List.find?_some hfind
    simp only [beq_iff_eq] at hname
    have hss : s' = s := sig_eq_of_name hS.nodup hs' hs hname
    subst hss
    simp only [Option.bind_eq_some_iff] at ht
    obtain ⟨ft, hft, ht⟩ := ht
    split at ht
    swap
    · cases ht
    next hc =>
    cases ht
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hwf hc.2
    obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS (hS.fresh s' hs)
      hwf hvs
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s'.params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    have hE : EnvTy D s'.params (Env.Env (bind_types [] [] tenv) bs) := by
      intro x T hx w hw
      obtain ⟨u, hu, huT⟩ := bind_lookup s'.params vs bs hbs hvs x T hx
      rw [lookup_var_det hw hu]
      exact huT
    have htot : ∀ x T, s'.params.lookup x = some T →
        ∃ v, lookup_var (env_vars (Env.Env (bind_types [] [] tenv) bs)) x = .Ok v := by
      intro x T hx
      obtain ⟨u, hu, -⟩ := bind_lookup s'.params vs bs hbs hvs x T hx
      exact ⟨u, hu⟩
    have hV : VarsOk D s'.params (Env.Env (bind_types [] [] tenv) bs)
        (setConsts M (bindValues (ptys D s'.params) (vs.map (trV D)))) :=
      fun x T hx v hv => hVgen bs hbs x T hx v hv
    obtain ⟨b, hb, hbp⟩ := failT_spec (app := fun _ _ => none) hO hty hS hP (failKW_spec hbase hB k) hbty
      hE htot hwf' (fun m => hcallsT m (hC m)) hV appSpec_none hft
    refine ⟨b, ?_, hbp.trans ⟨?_, ?_⟩⟩
    · rw [eval_subst hσ M _ hc.1, bindingValues_bindParams, hts]
      exact hb
    · rintro ⟨n, v, hv⟩
      refine ⟨max n 0 + 1, v, ?_⟩
      rw [fcall_body hbody (by omega), hbs]
      exact val_le hO (by omega) hv
    · rintro ⟨n, v, hv⟩
      by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hv
        cases hv
      · rw [fcall_body hbody hn, hbs] at hv
        exact ⟨_, _, hv⟩

include hO hty hS hP in
/-- The terms of `failK` are those of the failures of the calls. -/
theorem failK_spec [G.Reads] {B : List (Sig × Expr)}
    (hB : ∀ p ∈ B, p.1 ∈ S ∧ HasBody G P p.1 p.2 ∧ HasTy D S p.1.params p.2 p.1.ret) (k : Nat) :
    CallSpec G O P D S (failK D S B k) :=
  failKW_spec hO hty hS hP (fun _ _ _ _ _ _ _ _ _ _ _ ht => by cases ht) hB k

end Spec

end Inox.Bridge
