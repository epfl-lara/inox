/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpFalse
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Questions that two programs that differ in their interpretations answer alike

Two programs `P` and `P'` with the same functions, constructors, sorts, equality and totality,
which differ only in the interpretations of their uninterpreted functions, answer alike the
questions about values of type-checked closures (`TCVA`) at the types that the questions give,
where evaluation agrees in both. The questions of this class (`Asks`) are the typings at types
whose predicates evaluate alike (`TyC`), the truth of propositions and expressions that evaluate
alike (`HoldC`, `PropC`), and the typings of function values whose arguments are of types of `tcvTy`:
these are typed where they are typings (`tcv_of_typed`), and the others are determined `false` in
both programs (`BothFalse`).

What evaluation must agree on is said of the evaluation itself (`EvAlike`), for every answers, as
it reads no answers where it assumes nothing, so that the proofs about evaluation, such as
`eval_interps_iff`, give it.

The definition of each question of the class reads answers that agree through the map to `P'`
alike (`Asks.readsAlike`), so the determination of a question of the class is that of the same
question about `P'` (`Oracle.DetC.transfer`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- First-order types and bags of first-order elements. -/
def cgTy (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .BagType T => foTy ss E T
  | T => foTy ss E T

/-- `cgTy` of each type. -/
def cgTys (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => cgTy ss E T && cgTys ss E Ts

section
variable (O : Oracle) (P P' : Program) (A : Ask)

/-- `e` evaluates in `env` to the same results in `P` and `P'`, but running out of fuel, maybe with
different fuels, with any answers. -/
def EvAlike (env : Env) (e : Expr) : Prop :=
  ∀ (qa qa' : Question → Bool) (r : Result Value), r ≠ .OutOfFuel →
    ((∃ n, eval_with O qa P true n env e = r) ↔ ∃ n, eval_with O qa' P' true n env e = r)

/-- The invariant `f` at `args` evaluates at `v` to the same values in `P` and `P'`, with any
answers, and to Booleans. -/
def InvAlike (f : Id) (args : List Ty) (tenv : List TypeBinding) (v : Value) : Prop :=
  (∀ (qa qa' : Question → Bool) (r : Value),
    (∃ n, call_with O qa P true n f args tenv [v] = .Ok r) ↔
      ∃ n, call_with O qa' P' true n f args tenv [v] = .Ok r) ∧
  ∀ (qa : Question → Bool) n r, call_with O qa P true n f args tenv [v] = .Ok r → ∃ b, r = .BoolV b

/-- The types whose typings don't read the program. -/
def primTyC : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

/-- The function types from `E` to `U` whose values the class compares: of first-order arguments,
or bags of first-order elements, and first-order results, which the semantics compares without
answers or applications. -/
def CongTy (E : List Ty) (U : Ty) : Prop :=
  cgTys (pSs P) (foSorts (pCs P) (pSs P)) E = true ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) U = true

mutual
/-- The expressions whose truth in `env` the class asks: they evaluate alike, to Booleans or to
propositions of `PropC`. -/
inductive HoldC : Env → Expr → Prop where
  | mk {env : Env} {e : Expr} (hev : EvAlike O P P' env e)
      (hres : ∀ (qa : Question → Bool) n v, eval_with O qa P true n env e = .Ok v → ResC v) :
      HoldC env e
/-- The results whose truth the class asks: Booleans, and propositions of `PropC`. -/
inductive ResC : Value → Prop where
  | bool (b : Bool) : ResC (.BoolV b)
  | prop {t : Expr} {env' : Env} (h : PropC env' t) : ResC (.PropV t env')
/-- The propositions whose truth in `env` the class asks: quantifiers over values of types of
`tcvTy` at types of `ParamsC`, with bodies of `HoldC`, and the connectives of such. -/
inductive PropC : Env → Expr → Prop where
  | forall_ {env : Env} {ps : List Param} {body : Expr}
      (hps : ParamsC (capture env (.Forall ps (.BooleanLiteral true))) ps)
      (hT : tcbTys (pCs P) (pSs P) (erase_params (Intended.resolveP (env_types env) ps)) = true)
      (hb : ∀ vs bs, TCVLA A P (erase_params (Intended.resolveP (env_types env) ps)) vs →
        bind_all (param_ids ps) vs = .Ok bs →
        HoldC (.Env (env_types env) (append_env bs (env_vars (capture env (.Forall ps body))))) body) :
      PropC env (.Forall ps body)
  | and_ {env : Env} {es : List Expr} (h : ∀ e ∈ es, HoldC (capture env (.PropAnd es)) e) :
      PropC env (.PropAnd es)
  | or_ {env : Env} {es : List Expr} (h : ∀ e ∈ es, HoldC (capture env (.PropOr es)) e) :
      PropC env (.PropOr es)
  | implies {env : Env} {l r : Expr} (hl : HoldC (capture env (.PropImplies l r)) l)
      (hr : HoldC (capture env (.PropImplies l r)) r) : PropC env (.PropImplies l r)
  | not_ {env : Env} {a : Expr} (h : HoldC (capture env (.PropNot a)) a) : PropC env (.PropNot a)
  | equals {env : Env} {l r : Expr} (hl : HoldC (capture env (.PropEquals l r)) l)
      (hr : HoldC (capture env (.PropEquals l r)) r) : PropC env (.PropEquals l r)
  | if_ {env : Env} {c a b : Expr} (hc : HoldC (capture env (.PropIf c a b)) c)
      (ha : HoldC (capture env (.PropIf c a b)) a) (hb : HoldC (capture env (.PropIf c a b)) b) :
      PropC env (.PropIf c a b)
/-- The types whose typings in `env` the class asks: those whose predicates hold alike, whose
function types are from types of `tcvTy`, and whose data types are of `tcvTy`. -/
inductive TyC : Env → Ty → Prop where
  | prim {env : Env} {t : Ty} (h : primTyC t = true) : TyC env t
  | tp_none {env : Env} {x : Id} (h : lookup_type (env_types env) x = none) :
      TyC env (.TypeParameter x)
  | tp_some {env : Env} {x y : Id} {u : Ty} {uenv : List TypeBinding}
      (h : lookup_type (env_types env) x = some (.TypeBinding y u uenv)) (hu : TyC (.Env uenv []) u) :
      TyC env (.TypeParameter x)
  | tuple {env : Env} {ts : List Ty} (h : TyCs env ts) : TyC env (.TupleType ts)
  | prop {env : Env} : TyC env .PropType
  | refine {env : Env} {x : Id} {u : Ty} {p : Expr} (hu : TyC env u)
      (hp : ∀ v, TCVA A P (erase (Intended.resolveT (env_types env) u)) v → HoldC (env_bind env x v) p) :
      TyC env (.RefinementType x u p)
  | fn {env : Env} {ts : List Ty} {t : Ty} (h : FnC env ts t)
      (hc : CongTy P (erase_all (Intended.resolveA (env_types env) ts))
        (erase (Intended.resolveT (env_types env) t)))
      (hcs : TyCs (.Env [] []) (erase_all (Intended.resolveA (env_types env) ts))) :
      TyC env (.FunctionType ts t)
  | bag {env : Env} {u : Ty} (hu : TyC env u)
      (hT : tcbTy (pCs P) (pSs P) (erase (Intended.resolveT (env_types env) (.BagType u))) = true) :
      TyC env (.BagType u)
  | pi {env : Env} {ps : List Param} {t : Ty} (h : PiC env ps t)
      (hc : CongTy P (erase_params (Intended.resolveP (env_types env) ps))
        (erase (Intended.resolveT (env_types env) t)))
      (hcs : TyCs (.Env [] []) (erase_params (Intended.resolveP (env_types env) ps))) :
      TyC env (.PiType ps t)
  | adt {env : Env} {s : Id} {args : List Ty}
      (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P))
        (erase (Intended.resolveT (env_types env) (.ADTType s args))) = true)
      (hargs : TyCs (.Env (env_types env) []) args)
      (hinv : ∀ s3 tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort s3 tparams (some f) eqf) →
        ∀ v, TCVA A P (erase (Intended.resolveT (env_types env) (.ADTType s args))) v →
          InvAlike O P P' f args (env_types env) v) :
      TyC env (.ADTType s args)
/-- `TyC` of each type. -/
inductive TyCs : Env → List Ty → Prop where
  | nil {env : Env} : TyCs env []
  | cons {env : Env} {t : Ty} {ts : List Ty} (h : TyC env t) (hs : TyCs env ts) : TyCs env (t :: ts)
/-- `TyC` of the types of parameters, each in the environments that bind the values before it. -/
inductive ParamsC : Env → List Param → Prop where
  | nil {env : Env} : ParamsC env []
  | cons {env : Env} {x : Id} {t : Ty} {ps : List Param} (h : TyC env t)
      (hs : ∀ v, TCVA A P (erase (Intended.resolveT (env_types env) t)) v → ParamsC (env_bind env x v) ps) :
      ParamsC env (.Param x t :: ps)
/-- What the class asks of the function types from `ts` to `t` in `env`: arguments of types of
`tcvTy`, and typings of arguments and results, and at the erased types, in the class. -/
inductive FnC : Env → List Ty → Ty → Prop where
  | mk {env : Env} {ts : List Ty} {t : Ty} (hts : TyCs env ts) (ht : TyC env t)
      (hE : tcbTys (pCs P) (pSs P) (erase_all (Intended.resolveA (env_types env) ts)) = true)
      (hts0 : TyCs (.Env [] (env_vars env)) (erase_all (Intended.resolveA (env_types env) ts)))
      (ht0 : TyC (.Env [] (env_vars env)) (erase (Intended.resolveT (env_types env) t))) :
      FnC env ts t
/-- What the class asks of the dependent function types from the parameters `ps` to `t` in `env`:
parameters of types of `tcbTy`, typings of the parameters in the class, of the results in the
environments that bind the arguments, and at the erased types. -/
inductive PiC : Env → List Param → Ty → Prop where
  | mk {env : Env} {ps : List Param} {t : Ty} (hps : ParamsC env ps)
      (ht : ∀ vs bs, TCVLA A P (erase_params (Intended.resolveP (env_types env) ps)) vs →
        bind_all (param_ids ps) vs = .Ok bs →
        TyC (.Env (env_types env) (append_env bs (env_vars env))) t)
      (hE : tcbTys (pCs P) (pSs P) (erase_params (Intended.resolveP (env_types env) ps)) = true)
      (hts0 : TyCs (.Env [] (env_vars env)) (erase_params (Intended.resolveP (env_types env) ps)))
      (ht0 : TyC (.Env [] (env_vars env)) (erase (Intended.resolveT (env_types env) t))) :
      PiC env ps t
end

/-- **The class of questions.** The questions about `P` that `P` and `P'` answer alike: typings of
values of type-checked closures at their erased types, at types of `TyC`, and the truth of
expressions of `HoldC` and propositions of `PropC`, with the questions that their definitions
ask. -/
def Asks : Question → Prop
  | .has_type Q env v t => Q = P ∧ TyC O P P' A env t ∧
      TCVA A P (erase (Intended.resolveT (env_types env) t)) v
  | .have_types Q env vs ts => Q = P ∧ TyCs O P P' A env ts ∧
      TCVLA A P (erase_all (Intended.resolveA (env_types env) ts)) vs
  | .params_have_types Q env vs ps => Q = P ∧ ParamsC O P P' A env ps ∧
      TCVLA A P (erase_params (Intended.resolveP (env_types env) ps)) vs
  | .bag_has_type Q env xs u => Q = P ∧ TyC O P P' A env u ∧
      TCVBA A P (erase (Intended.resolveT (env_types env) u)) xs
  | .holds Q env e => Q = P ∧ HoldC O P P' A env e
  | .fails Q env e => Q = P ∧ HoldC O P P' A env e
  | .prop_holds Q env t => Q = P ∧ PropC O P P' A env t
  | .prop_fails Q env t => Q = P ∧ PropC O P P' A env t
  | .invariant_holds Q f args tenv v => Q = P ∧ InvAlike O P P' f args tenv v
  | .function_has_type Q env f ts t => Q = P ∧ FnC O P P' A env ts t ∧
      TCVA A P (erase (Intended.resolveT (env_types env) (.FunctionType ts t))) f
  | .pi_has_type Q env f ps t => Q = P ∧ PiC O P P' A env ps t ∧
      TCVA A P (erase (Intended.resolveT (env_types env) (.PiType ps t))) f
  | .pi_terminates Q env f ps => Q = P ∧ ParamsC O P P' A env ps ∧
      tcbTys (pCs P) (pSs P) (erase_params (Intended.resolveP (env_types env) ps)) = true ∧
      ∃ U, TCVA A P (.FunctionType (erase_params (Intended.resolveP (env_types env) ps)) U) f
  | .function_terminates Q env f ts => Q = P ∧ TyCs O P P' A env ts ∧
      tcbTys (pCs P) (pSs P) (erase_all (Intended.resolveA (env_types env) ts)) = true ∧
      ∃ U, TCVA A P (.FunctionType (erase_all (Intended.resolveA (env_types env) ts)) U) f
  | .congruent Q f => Q = P ∧ ∃ ps b cenv U, f = .ClosureV ps b cenv ∧
      CongTy P (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) U ∧
      TyCs O P P' A (.Env [] []) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) ∧
      tcbTys (pCs P) (pSs P) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) = true ∧
      TCVA A P (.FunctionType (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) U) f
  | _ => False

end

end Inox.Joined
