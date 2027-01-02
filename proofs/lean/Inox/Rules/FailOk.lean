/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FailTerm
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
# A term that is false wherever an expression has a value

`failT_spec` says that the failure term `failT` of an expression is false exactly where the
expression has a value, given terms of its calls that are false exactly where the calls have
values (`CallSpec`). A recursive function has no such terms of the calls of its own body: they
would unroll it without end (`failK` stops), and `failT` has terms only for part of the fragment.

Half of it needs less. `failO` is a term of every expression of the fragment that is false wherever
the expression has a value (`failO_ok`), given terms of the calls that are false where the calls
have values (`CallOk`), such as `false` for every call (`callOk_false`). It states where the
expression fails as `failT` does, an assumption that doesn't hold, a division by zero, a field of
another constructor, a call or an application of a function value that fails, and otherwise where an operand fails. A condition, a
conjunction or a disjunction looks at its operands only where evaluation does (`ite`), so the term
needs no value of the operands that evaluation doesn't reach.

The failure term of the body of a function, with `false` for its calls, is then false wherever a
call of the function gives a value: the failure literal of an unfolding of a call that gives a
value is false where those of the calls of its body are.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

variable [FunTyping] [FunCodes]

mutual
/-- A term that is false wherever the expression has a value, given terms `call` of the calls that
are false where the calls have values. -/
def failO (D : List Data) (S : List Sig) (call : Id → List SmtTerm → SmtTerm)
    (Γ : List (Id × Ty)) : Expr → SmtTerm
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .TupleSelect a _ => failO D S call Γ a
  | .ADTSelector a s => match (findSel D s).bind fun q => q.1.ctors[q.2.1]? with
    | some (c, _) => .or (failO D S call Γ a) (.not (tr D S Γ (.IsConstructor a c)))
    | none => failO D S call Γ a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b | .Equals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .StringConcat a b | .SetAdd a b | .ElementOfSet a b
  | .SubsetOf a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .MapApply a b =>
    .or (failO D S call Γ a) (failO D S call Γ b)
  | .Division a b | .Remainder a b | .Modulo a b => match tyE D S Γ a with
    | .IntegerType =>
      .or (failO D S call Γ a) (.or (failO D S call Γ b) (.eq (tr D S Γ b) (.Numeral 0)))
    | .RealType =>
      .or (failO D S call Γ a) (.or (failO D S call Γ b) (.eq (tr D S Γ b) (.qdiv (.Numeral 0) (.Numeral 1))))
    | _ => .or (failO D S call Γ a) (failO D S call Γ b)
  | .SubString a b c | .MapUpdated a b c =>
    .or (failO D S call Γ a) (.or (failO D S call Γ b) (failO D S call Γ c))
  | .IfExpr c a b =>
    .or (failO D S call Γ c) (.ite (tr D S Γ c) (failO D S call Γ a) (failO D S call Γ b))
  | .Implies a b =>
    .or (failO D S call Γ a) (.ite (tr D S Γ a) (failO D S call Γ b) (.Boolean false))
  | .Assume c a =>
    .or (failO D S call Γ c) (.or (.not (tr D S Γ c)) (failO D S call Γ a))
  | .PropAssume _ a => failO D S call Γ a
  | .And es => failAndO D S call Γ es
  | .Or es => failOrO D S call Γ es
  | .ADT _ _ es | .Tuple es | .FiniteSet es _ => failArgsO D S call Γ es
  | .FunctionInvocation f _ args => .or (failArgsO D S call Γ args) (call f (trs D S Γ args))
  | .Application f args => match tyE D S Γ f with
    | .FunctionType As B =>
      match findFail S As B with
      | some sF => .or (.or (failO D S call Γ f) (failArgsO D S call Γ args))
          (spine (.UConst (nm sF.name) (sF.toDef D).ty) (tr D S Γ f :: trs D S Γ args))
      | none => .or (failO D S call Γ f) (failArgsO D S call Γ args)
    | _ => .Boolean false
  | .Let x v b =>
    let fv := failO D S call Γ v
    let fb := failO D S call ((x, tyE D S Γ v) :: Γ) b
    if noBinder fb then .or fv (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] fb) else fv
  | _ => .Boolean false
/-- `failO` of the arguments of a call: false where they all have values. -/
def failArgsO (D : List Data) (S : List Sig) (call : Id → List SmtTerm → SmtTerm)
    (Γ : List (Id × Ty)) : List Expr → SmtTerm
  | [] => .Boolean false
  | e :: es => .or (failO D S call Γ e) (failArgsO D S call Γ es)
/-- `failO` of a conjunction: each conjunct is looked at where those before it hold. -/
def failAndO (D : List Data) (S : List Sig) (call : Id → List SmtTerm → SmtTerm)
    (Γ : List (Id × Ty)) : List Expr → SmtTerm
  | [] => .Boolean false
  | e :: es => .or (failO D S call Γ e) (.ite (tr D S Γ e) (failAndO D S call Γ es) (.Boolean false))
/-- `failO` of a disjunction: each disjunct is looked at where those before it don't hold. -/
def failOrO (D : List Data) (S : List Sig) (call : Id → List SmtTerm → SmtTerm)
    (Γ : List (Id × Ty)) : List Expr → SmtTerm
  | [] => .Boolean false
  | e :: es => .or (failO D S call Γ e) (.ite (tr D S Γ e) (.Boolean false) (failOrO D S call Γ es))
end

section Ok
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {call : Id → List SmtTerm → SmtTerm} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}

omit [FunTyping] [FunCodes] in
theorem eval_or_ff {x y : SmtTerm} (hx : __smtx_model_eval M x = .Boolean false)
    (hy : __smtx_model_eval M y = .Boolean false) :
    __smtx_model_eval M (.or x y) = .Boolean false := by
  simp only [__smtx_model_eval, hx, hy]
  rfl

omit [FunTyping] [FunCodes] in
theorem eval_ite_tf {c x y : SmtTerm} (hc : __smtx_model_eval M c = .Boolean true)
    (hx : __smtx_model_eval M x = .Boolean false) :
    __smtx_model_eval M (.ite c x y) = .Boolean false := by
  simp only [__smtx_model_eval, hc, hx]
  rfl

omit [FunTyping] [FunCodes] in
theorem eval_ite_ff {c x y : SmtTerm} (hc : __smtx_model_eval M c = .Boolean false)
    (hy : __smtx_model_eval M y = .Boolean false) :
    __smtx_model_eval M (.ite c x y) = .Boolean false := by
  simp only [__smtx_model_eval, hc, hy]
  rfl

/-- What `call` is to be for `failO_ok`: its term of a call of a function of `S` is false where
the call has a value. -/
def CallOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (call : Id → List SmtTerm → SmtTerm) : Prop :=
  ∀ s ∈ S, ∀ {M : SmtModel}, model_wf M → (∀ m, CallsOk G O P D S m M) →
    ∀ (ts : List SmtTerm) (vs : List Value) (tenv : List TypeBinding),
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ts.map (__smtx_model_eval M) = vs.map (trV D) →
    (∃ n v, fcall G O P n s.name [] tenv vs = .Ok v) →
    __smtx_model_eval M (call s.name ts) = .Boolean false

/-- The term `false` of every call is false where the call has a value. -/
theorem callOk_false : CallOk G O P D S (fun _ _ => .Boolean false) :=
  fun _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- What `failO_ok` says of `e`. -/
def FailO (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (call : Id → List SmtTerm → SmtTerm) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    Val G O P env e → __smtx_model_eval M (failO D S call Γ e) = .Boolean false

-- An operation of one operand has a value where the operand has one.
set_option hygiene false in
local macro "unop_ok " iha:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hval
   obtain ⟨n, v, hv⟩ := hval
   simp only [failO]
   refine $iha hE hV hwf hC hVars ?_
   rw [fevalA] at hv
   ok_split hv
   rename_i va h1
   val_of h1))

-- An operation of two operands has a value where both have one.
set_option hygiene false in
local macro "binop_ok " ha:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hval
   obtain ⟨n, v, hv⟩ := hval
   simp only [failO, tyE_eq $ha]
   rw [fevalA] at hv
   ok_split hv
   rename_i va h1
   ok_split hv
   rename_i vb h2
   exact eval_or_ff ($iha hE hV hwf hC hVars (by val_of h1)) ($ihb hE hV hwf hC hVars (by val_of h2))))

-- A division of two integers has a value where both operands have one and the divisor isn't zero.
set_option hygiene false in
local macro "int_divop_ok " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic|
  (intro env M hE hV hwf hC hVars hval
   obtain ⟨n, v, hv⟩ := hval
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
   obtain ⟨bz, hbz⟩ := eq_zero_isBool (M := M) (tr D S _ _)
   have hz := (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars $hb h2).2 hbz).mpr hj
   subst hz
   simp only [failO, tyE_eq $ha]
   exact eval_or_ff ($iha hE hV hwf hC hVars ⟨n, _, h1⟩)
     (eval_or_ff ($ihb hE hV hwf hC hVars ⟨n, _, h2⟩) hbz)))

variable (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)

include hO hty hS hP in
/-- `failO_ok`, of a conjunction. -/
theorem failAndO_ok [G.Reads] : ∀ (es : List Expr), (∀ e ∈ es, ∃ e', QTy D S Γ e e') →
    (∀ e ∈ es, FailO G O P D S call Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    Val G O P env (.And es) → __smtx_model_eval M (failAndO D S call Γ es) = .Boolean false
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, ⟨n, v, hv⟩ => by
    obtain ⟨e', he⟩ := hes e List.mem_cons_self
    rw [fevalA, feval_andA] at hv
    ok_split hv
    rename_i b' hb'
    have h1 := eval_bool_ok hb'
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars (hasTy_of_q he)
      (eval_of_q he _ _ h1)
    rw [← tr_of_q he] at hbc
    cases hbv
    have hf := ih e List.mem_cons_self hE hV hwf hC hVars ⟨n, _, h1⟩
    rw [failAndO]
    cases b'
    · exact eval_or_ff hf (eval_ite_ff hbc rfl)
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      exact eval_or_ff hf (eval_ite_tf hbc
        (failAndO_ok es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
          (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars
          ⟨n, v, by rw [fevalA]; exact hv⟩))

include hO hty hS hP in
/-- `failO_ok`, of a disjunction. -/
theorem failOrO_ok [G.Reads] : ∀ (es : List Expr), (∀ e ∈ es, ∃ e', QTy D S Γ e e') →
    (∀ e ∈ es, FailO G O P D S call Γ e) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    Val G O P env (.Or es) → __smtx_model_eval M (failOrO D S call Γ es) = .Boolean false
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | e :: es, hes, ih, env, M, hE, hV, hwf, hC, hVars, ⟨n, v, hv⟩ => by
    obtain ⟨e', he⟩ := hes e List.mem_cons_self
    rw [fevalA, feval_orA] at hv
    ok_split hv
    rename_i b' hb'
    have h1 := eval_bool_ok hb'
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars (hasTy_of_q he)
      (eval_of_q he _ _ h1)
    rw [← tr_of_q he] at hbc
    cases hbv
    have hf := ih e List.mem_cons_self hE hV hwf hC hVars ⟨n, _, h1⟩
    rw [failOrO]
    cases b'
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      exact eval_or_ff hf (eval_ite_ff hbc
        (failOrO_ok es (fun e' h' => hes e' (List.mem_cons_of_mem _ h'))
          (fun e' h' => ih e' (List.mem_cons_of_mem _ h')) hE hV hwf hC hVars
          ⟨n, v, by rw [fevalA]; exact hv⟩))
    · exact eval_or_ff hf (eval_ite_tf hbc rfl)

/-- `failO_ok`, of the arguments of a call. -/
theorem failArgsO_ok : ∀ (es : List Expr) (Ts : List Ty), es.length = Ts.length →
    (∀ p ∈ es.zip Ts, FailO G O P D S call Γ p.1) →
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
    model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
    (∃ n vs, feval_list G O P n env es = .Ok vs) →
    __smtx_model_eval M (failArgsO D S call Γ es) = .Boolean false
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _ :: _, [], hl, _, _, _, _, _, _, _, _, _ => by simp at hl
  | e :: es, T :: Ts, hl, ih, env, M, hE, hV, hwf, hC, hVars, ⟨n, vs, hv⟩ => by
    rw [feval_listA] at hv
    ok_split hv
    rename_i v h1
    ok_split hv
    rename_i ws h2
    rw [failArgsO]
    exact eval_or_ff (ih (e, T) (.head _) hE hV hwf hC hVars ⟨n, v, h1⟩)
      (failArgsO_ok es Ts (by simpa using hl) (fun p hp => ih p (.tail _ hp))
        hE hV hwf hC hVars ⟨n, ws, h2⟩)

set_option maxHeartbeats 3000000 in
include hO hty hS hP in
/-- The term `failO` of an expression of the fragment is false, in the models that agree with the
calls and the variables, wherever the expression has a value, given terms of the calls that are
(`CallOk`). -/
theorem failO_ok [G.Reads] (hcall : CallOk G O P D S call) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : FailO G O P D S call Γ e := by
  induction h with
  | not _ iha => unop_ok iha
  | uminus _ iha => unop_ok iha
  | rNeg _ iha => unop_ok iha
  | bvNeg _ iha => unop_ok iha
  | bvNot _ iha => unop_ok iha
  | u2s _ iha => unop_ok iha
  | s2u _ iha => unop_ok iha
  | narrow _ _ _ iha => unop_ok iha
  | widen _ _ iha => unop_ok iha
  | bv2int _ iha => unop_ok iha
  | int2bv _ _ iha => unop_ok iha
  | strLen _ iha => unop_ok iha
  | isCons _ _ iha => unop_ok iha
  | @sel Γ a s d i j T hs ha iha =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hs
    have hcons : HasTy D S Γ (.IsConstructor a c) .BooleanType := .isCons (findCtor_of hS.data hd hi) ha
    simp only [failO, hs, Option.bind_some, hi]
    rw [fevalA] at hv
    ok_split hv
    rename_i va hva
    refine eval_or_ff (iha hE hV hwf hC hVars ⟨n, _, hva⟩) ?_
    obtain ⟨c', vs, d', i', fs', rfl, hc', -, hvs⟩ :=
      hasV_data (val_ty hO hty hS hP hE hwf hC hVars ha hva).1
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
    have ht := (val_ty hO hty hS hP hE hwf hC hVars hcons (n := n) (v := .BoolV true)
      (by rw [fevalA, hva]; simp)).2
    simp only [__smtx_model_eval, ht, trV]
    rfl
  | tupSel _ _ _ iha => unop_ok iha
  | plus ha _ iha ihb => binop_ok ha iha ihb
  | minus ha _ iha ihb => binop_ok ha iha ihb
  | times ha _ iha ihb => binop_ok ha iha ihb
  | lt ha _ iha ihb => binop_ok ha iha ihb
  | le ha _ iha ihb => binop_ok ha iha ihb
  | gt ha _ iha ihb => binop_ok ha iha ihb
  | ge ha _ iha ihb => binop_ok ha iha ihb
  | rPlus ha _ iha ihb => binop_ok ha iha ihb
  | rMinus ha _ iha ihb => binop_ok ha iha ihb
  | rTimes ha _ iha ihb => binop_ok ha iha ihb
  | rDiv ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i va h1
    ok_split hv
    rename_i vb h2
    obtain ⟨p, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
    obtain ⟨q, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
    have hq : q ≠ 0 := by
      intro h0
      subst h0
      simp [arith_div] at hv
    have hbM := (val_ty hO hty hS hP hE hwf hC hVars hb h2).2
    simp only [failO, tyE_eq ha]
    refine eval_or_ff (iha hE hV hwf hC hVars ⟨n, _, h1⟩)
      (eval_or_ff (ihb hE hV hwf hC hVars ⟨n, _, h2⟩) ?_)
    have hz : __smtx_model_eval M (.qdiv (.Numeral 0) (.Numeral 1)) =
        .Real (native_rat_to_real 0) := by
      simp [__smtx_model_eval, __smtx_to_real_coerce, __smtx_model_eval_qdiv_total,
        native_rdiv_total, native_rat_to_real, native_mk_real, native_int_to_real,
        __smtx_model_eval_ite, __smtx_model_eval_eq, native_veq]
    rw [eval_eq_term, hbM, hz]
    simp only [trV, ratOf_num_den, __smtx_model_eval_eq, native_veq, native_rat_to_real]
    simp [hq]
  | rLt ha _ iha ihb => binop_ok ha iha ihb
  | rGt ha _ iha ihb => binop_ok ha iha ihb
  | rLe ha _ iha ihb => binop_ok ha iha ihb
  | rGe ha _ iha ihb => binop_ok ha iha ihb
  | bvPlus ha _ iha ihb => binop_ok ha iha ihb
  | bvMinus ha _ iha ihb => binop_ok ha iha ihb
  | bvTimes ha _ iha ihb => binop_ok ha iha ihb
  | bvDiv ha _ iha ihb => binop_ok ha iha ihb
  | bvRem ha _ iha ihb => binop_ok ha iha ihb
  | bvMod ha _ iha ihb => binop_ok ha iha ihb
  | sDiv ha _ iha ihb => binop_ok ha iha ihb
  | sRem ha _ iha ihb => binop_ok ha iha ihb
  | sMod ha _ iha ihb => binop_ok ha iha ihb
  | bvLt ha _ iha ihb => binop_ok ha iha ihb
  | bvGt ha _ iha ihb => binop_ok ha iha ihb
  | bvLe ha _ iha ihb => binop_ok ha iha ihb
  | bvGe ha _ iha ihb => binop_ok ha iha ihb
  | sLt ha _ iha ihb => binop_ok ha iha ihb
  | sGt ha _ iha ihb => binop_ok ha iha ihb
  | sLe ha _ iha ihb => binop_ok ha iha ihb
  | sGe ha _ iha ihb => binop_ok ha iha ihb
  | bvAnd ha _ iha ihb => binop_ok ha iha ihb
  | bvOr ha _ iha ihb => binop_ok ha iha ihb
  | bvXor ha _ iha ihb => binop_ok ha iha ihb
  | bvShl ha _ iha ihb => binop_ok ha iha ihb
  | bvAShr ha _ iha ihb => binop_ok ha iha ihb
  | bvLShr ha _ iha ihb => binop_ok ha iha ihb
  | strConcat ha _ iha ihb => binop_ok ha iha ihb
  | equals ha _ _ iha ihb => binop_ok ha iha ihb
  | setAdd ha _ _ iha ihb => binop_ok ha iha ihb
  | elementOf ha _ _ iha ihb => binop_ok ha iha ihb
  | subsetOf ha _ _ iha ihb => binop_ok ha iha ihb
  | setUnion ha _ _ iha ihb => binop_ok ha iha ihb
  | setInter ha _ _ iha ihb => binop_ok ha iha ihb
  | setDiff ha _ _ iha ihb => binop_ok ha iha ihb
  | mapApply ha _ iha ihb => binop_ok ha iha ihb
  | div ha hb iha ihb => int_divop_ok ha hb iha ihb
  | rem ha hb iha ihb => int_divop_ok ha hb iha ihb
  | mod ha hb iha ihb => int_divop_ok ha hb iha ihb
  | substr _ _ _ iha ihb ihc =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    rw [fevalA] at hv
    ok_split hv
    rename_i va h1
    ok_split hv
    rename_i vb h2
    ok_split hv
    rename_i vc h3
    exact eval_or_ff (iha hE hV hwf hC hVars (by val_of h1))
      (eval_or_ff (ihb hE hV hwf hC hVars (by val_of h2)) (ihc hE hV hwf hC hVars (by val_of h3)))
  | mapUpdated _ _ _ iha ihb ihc =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    rw [fevalA] at hv
    ok_split hv
    rename_i va h1
    ok_split hv
    rename_i vb h2
    ok_split hv
    rename_i vc h3
    exact eval_or_ff (iha hE hV hwf hC hVars (by val_of h1))
      (eval_or_ff (ihb hE hV hwf hC hVars (by val_of h2)) (ihc hE hV hwf hC hVars (by val_of h3)))
  | ite hc _ _ ihc iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i b' hb'
    have h1 := eval_bool_ok hb'
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars hc h1
    cases hbv
    have hf := ihc hE hV hwf hC hVars ⟨n, _, h1⟩
    simp only [failO]
    cases b'
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      exact eval_or_ff hf (eval_ite_ff hbc (ihb hE hV hwf hC hVars ⟨n, v, hv⟩))
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      exact eval_or_ff hf (eval_ite_tf hbc (iha hE hV hwf hC hVars ⟨n, v, hv⟩))
  | implies ha _ iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i b' hb'
    have h1 := eval_bool_ok hb'
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars ha h1
    cases hbv
    have hf := iha hE hV hwf hC hVars ⟨n, _, h1⟩
    simp only [failO]
    cases b'
    · exact eval_or_ff hf (eval_ite_ff hbc rfl)
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      ok_split hv
      rename_i b'' hb''
      exact eval_or_ff hf (eval_ite_tf hbc (ihb hE hV hwf hC hVars ⟨n, _, eval_bool_ok hb''⟩))
  | assume hc _ ihc iha =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i b' hb'
    have h1 := eval_bool_ok hb'
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars hc h1
    cases hbv
    cases b'
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      cases hv
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      simp only [failO]
      refine eval_or_ff (ihc hE hV hwf hC hVars ⟨n, _, h1⟩)
        (eval_or_ff ?_ (iha hE hV hwf hC hVars ⟨n, v, hv⟩))
      simp only [__smtx_model_eval, hbc]
      rfl
  | assumeAll _ _ _ _ _ ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    exact ihb hE hV hwf hC hVars ⟨n, v, (Inox.FMono.feval_propAssume_inv hO hv).2⟩
  | assumeAlls _ _ _ _ _ _ _ ihb | assumeP _ _ ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    exact ihb hE hV hwf hC hVars ⟨n, v, (Inox.FMono.feval_propAssume_inv hO hv).2⟩
  | and hes ih =>
    intro env M hE hV hwf hC hVars hval
    rw [failO]
    exact failAndO_ok hO hty hS hP _ (fun e he => ⟨e, .leaf (hes e he)⟩) ih hE hV hwf hC hVars hval
  | or hes ih =>
    intro env M hE hV hwf hC hVars hval
    rw [failO]
    exact failOrO_ok hO hty hS hP _ (fun e he => ⟨e, .leaf (hes e he)⟩) ih hE hV hwf hC hVars hval
  | @letIn Γ x a b T U hx hu ha hb iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i w hw
    have hfa := iha hE hV hwf hC hVars ⟨n, w, hw⟩
    obtain ⟨hwT, hwM⟩ := val_ty hO hty hS hP hE hwf hC hVars ha hw
    simp only [failO, tyE_eq ha]
    split
    · rename_i hnb
      refine eval_or_ff hfa ?_
      rw [eval_subst (fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hu, plainHead_tr ha⟩) M _ hnb]
      have hM' := fun m => letIn_model (G := G) (O := O) (P := P) (n := m) hS hx hwT hwf (hC m)
        hVars hwM
      refine ihb (envTy_bind hE hwT) ?_ (hM' 0).1 (fun m => (hM' m).2.1) (hM' 0).2.2 ⟨n, v, hv⟩
      intro y Y hy
      rw [lookup_env_bind]
      split
      · exact ⟨w, rfl⟩
      · rename_i hyx
        simp only [List.lookup_cons] at hy
        split at hy
        · rename_i h
          exact absurd (by simpa using h) hyx
        · exact hV y Y hy
    · exact hfa
  | @adt Γ c d i fs args hc hl _ ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    rw [fevalA] at hv
    ok_split hv
    rename_i vs hvs
    exact failArgsO_ok args (fs.map Prod.snd) (by simpa using hl) ih hE hV hwf hC hVars
      ⟨n, vs, hvs⟩
  | @tuple Γ es Ts hT hl hes ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    rw [fevalA] at hv
    ok_split hv
    rename_i vs hvs
    exact failArgsO_ok es Ts hl ih hE hV hwf hC hVars ⟨n, vs, hvs⟩
  | @setOne Γ a A _ hEA ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO, failArgsO]
    rw [fevalA] at hv
    ok_split hv
    rename_i vs hvs
    rw [feval_listA] at hvs
    ok_split hvs
    rename_i w hw
    exact eval_or_ff (ih hE hV hwf hC hVars ⟨n, w, hw⟩) rfl
  | @invoke Γ s args hs hl hargs _ ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨m, v, hv⟩ := hval
    obtain ⟨hmem, -⟩ := findSig_spec hs
    rw [fevalA] at hv
    ok_split hv
    rename_i vs hvs
    obtain ⟨hvT, hvM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
      (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP m) (hargs p hp)) hvs
    have hts : (trs D S Γ args).map (__smtx_model_eval M) = vs.map (trV D) := by
      rw [trs_eq]
      exact hvM M hwf (hC m) hVars
    simp only [failO]
    exact eval_or_ff (failArgsO_ok args (s.params.map Prod.snd) (by simpa using hl) ih
      hE hV hwf hC hVars ⟨m, vs, hvs⟩) (hcall s hmem hwf hC _ vs _ hvT hts ⟨m, v, hv⟩)
  | @app Γ f args As B s hs hf hl hargs ihf ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨m, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i fv hfv
    ok_split hv
    rename_i vs hvs
    have hff := ihf hE hV hwf hC hVars ⟨m, fv, hfv⟩
    have hfa := failArgsO_ok args As hl ih hE hV hwf hC hVars ⟨m, vs, hvs⟩
    simp only [failO, tyE_eq hf]
    split
    · rename_i sF hsF
      have hFm : sF ∈ S := List.mem_of_find?_eq_some hsF
      have hFp := List.find?_some hsF
      simp only [Bool.and_eq_true] at hFp
      have hFps := tysBeq_eq _ _ hFp.2
      obtain ⟨hfT, hfM⟩ := val_ty hO hty hS hP hE hwf hC hVars hf hfv
      obtain ⟨hvT, hvM⟩ := ev_list hE args As vs hl
        (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP m) (hargs p hp)) hvs
      have hcF := (hC 1).2.2.1 sF hFm hFp.1 fv vs (by rw [hFps]; exact .cons hfT hvT)
      have hnf : decide (Fails G O P fv vs) = false :=
        decide_eq_false fun hF => hF m v hv
      rw [hnf] at hcF
      refine eval_or_ff (eval_or_ff hff hfa) ?_
      rw [eval_spine _ _ _ rfl]
      simp only [List.map_cons]
      rw [hfM, trs_eq, hvM M hwf (hC m) hVars]
      exact hcF
    · exact eval_or_ff hff hfa
  | _ =>
    intro env M hE hV hwf hC hVars hval
    rfl

omit [FunTyping] [FunCodes] in
theorem mem_zip_left_ex {α β : Type} :
    ∀ {l : List α} {m : List β}, l.length = m.length → ∀ {a : α}, a ∈ l → ∃ b, (a, b) ∈ l.zip m
  | [], [], _, _, ha => by simp at ha
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | a' :: l, b :: m, hl, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, by simp⟩
    · obtain ⟨b', hb'⟩ := mem_zip_left_ex (l := l) (m := m) (by simpa using hl) ha
      exact ⟨b', by simp [hb']⟩

include hO hty hS hP in
/-- `failO_ok`, of an expression of the query: a Boolean of the fragment under assumptions, some
of them quantified (`QTy`). -/
theorem failO_q [G.Reads] (hcall : CallOk G O P D S call) {Γ : List (Id × Ty)} {e e' : Expr}
    (h : QTy D S Γ e e') : FailO G O P D S call Γ e := by
  induction h with
  | leaf h => exact failO_ok hO hty hS hP hcall h
  | @assume p b b' hp _ ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i b0 hb0
    have h1 := eval_bool_ok hb0
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars hp h1
    cases hbv
    cases b0
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      cases hv
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      simp only [failO]
      refine eval_or_ff (failO_ok hO hty hS hP hcall hp hE hV hwf hC hVars ⟨n, _, h1⟩)
        (eval_or_ff ?_ (ih hE hV hwf hC hVars ⟨n, v, hv⟩))
      simp only [__smtx_model_eval, hbc]
      rfl
  | assumeQ _ _ ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    exact ih hE hV hwf hC hVars ⟨n, v, (Inox.FMono.feval_propAssume_inv hO hv).2⟩
  | @ite c a a' b b' hc _ _ iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i b0 hb0
    have h1 := eval_bool_ok hb0
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars hc h1
    cases hbv
    have hf := failO_ok hO hty hS hP hcall hc hE hV hwf hC hVars ⟨n, _, h1⟩
    simp only [failO]
    cases b0
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hv
      exact eval_or_ff hf (eval_ite_ff hbc (ihb hE hV hwf hC hVars ⟨n, v, hv⟩))
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      exact eval_or_ff hf (eval_ite_tf hbc (iha hE hV hwf hC hVars ⟨n, v, hv⟩))
  | @and es es' hl hq ih =>
    intro env M hE hV hwf hC hVars hval
    rw [failO]
    refine failAndO_ok hO hty hS hP es ?_ ?_ hE hV hwf hC hVars hval
    · intro e he
      obtain ⟨e', he'⟩ := mem_zip_left_ex hl he
      exact ⟨e', hq _ he'⟩
    · intro e he
      obtain ⟨e', he'⟩ := mem_zip_left_ex hl he
      exact ih _ he'
  | @or es es' hl hq ih =>
    intro env M hE hV hwf hC hVars hval
    rw [failO]
    refine failOrO_ok hO hty hS hP es ?_ ?_ hE hV hwf hC hVars hval
    · intro e he
      obtain ⟨e', he'⟩ := mem_zip_left_ex hl he
      exact ⟨e', hq _ he'⟩
    · intro e he
      obtain ⟨e', he'⟩ := mem_zip_left_ex hl he
      exact ih _ he'
  | not _ ih =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    simp only [failO]
    refine ih hE hV hwf hC hVars ?_
    rw [fevalA] at hv
    ok_split hv
    rename_i b0 hb0
    exact ⟨n, _, eval_bool_ok hb0⟩
  | implies hqa _ iha ihb =>
    intro env M hE hV hwf hC hVars hval
    obtain ⟨n, v, hv⟩ := hval
    rw [fevalA] at hv
    ok_split hv
    rename_i x hx
    have h1 := eval_bool_ok hx
    obtain ⟨bc, hbv, hbc⟩ := val_bool hO hty hS hP hE hwf hC hVars (hasTy_of_q hqa)
      (eval_of_q hqa _ _ h1)
    rw [← tr_of_q hqa] at hbc
    cases hbv
    have hf := iha hE hV hwf hC hVars ⟨n, _, h1⟩
    simp only [failO]
    cases x
    · exact eval_or_ff hf (eval_ite_ff hbc rfl)
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hv
      ok_split hv
      rename_i y hy
      exact eval_or_ff hf (eval_ite_tf hbc (ihb hE hV hwf hC hVars ⟨n, _, eval_bool_ok hy⟩))

end Ok

end Inox.Bridge
