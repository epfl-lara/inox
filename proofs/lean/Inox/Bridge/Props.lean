/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Calls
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
# The query, where it compares functions by their values

Since the semantics compares closures by the proposition `ext_equal`, and not by `Equals`, which
is stuck on them (`Inox.Bridge.value_eq_closure`), an equality of two function values of the
query can't evaluate. `QH` says that a Boolean constraint of the query holds where its equalities
of function values compare the integers that the model gives them (`trV`), and `QF` that it
doesn't; the other Boolean expressions are evaluated. A constraint that holds in that reading is
true in the models where the calls and the variables agree (`qh_sound`), and one that doesn't is
false (`qf_sound`). Where the input compares functions by their values, the lowering relates its
extensional equalities to these equalities of integers, as the integers of the function values
of the link are those of their classes of extensionally equal closures
(`Inox.Joined.chainCodeT`).

A call of a function that says where the applications of function values fail (`Sig.fail`), which
evaluation never answers, holds in that reading where the application has no value (`Fails`), and
doesn't where it has one, as the model interprets it.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics
open Inox.Extend

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Props
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Whether `T` is a type of functions. -/
def arrowTyB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The expressions whose equality to themselves the reading `QH` takes as true whatever their
values: all but equalities, whose terms the reading reads, and applications at Boolean literals, whose
values the query names. -/
def selfEqOk : Expr → Bool
  | .Equals _ _ => false
  | .Application _ es => !es.all (· matches .BooleanLiteral _)
  | _ => true

variable (G O P D S) in
mutual
/-- The Boolean constraint `e` of the query holds in the environment `env`, at the fuel `n`,
where equalities of function values compare them by their values. -/
inductive QH (n : Int) (Γ : List (Id × Ty)) (env : Env) : Expr → Prop where
  | fnEq {a b : Expr} {x y : Value} (hT : arrowTyB (tyE D S Γ a) = true)
      (ha : feval G O P n env a = .Ok x) (hb : feval G O P n env b = .Ok y)
      (h : trV D x = trV D y) : QH n Γ env (.Equals a b)
  | not {a : Expr} (h : QF n Γ env a) : QH n Γ env (.Not a)
  | and {es : List Expr} (h : ∀ e ∈ es, QH n Γ env e) : QH n Γ env (.And es)
  | or {es : List Expr} {e : Expr} (he : e ∈ es) (h : QH n Γ env e) : QH n Γ env (.Or es)
  | impL {a b : Expr} (h : QF n Γ env a) : QH n Γ env (.Implies a b)
  | impR {a b : Expr} (h : QH n Γ env b) : QH n Γ env (.Implies a b)
  | assume {p b : Expr} (hp : feval G O P n env p = .Ok (.BoolV true)) (h : QH n Γ env b) :
      QH n Γ env (.Assume p b)
  /-- under the assumption of a proposition that holds -/
  | assumeP {p b : Expr}
      (hp : feval G O P n env (.PropAssume p (.BooleanLiteral true)) = .Ok (.BoolV true))
      (h : QH n Γ env b) : QH n Γ env (.PropAssume p b)
  /-- a conditional whose condition holds, and whose first branch does -/
  | iteT {c a b : Expr} (hc : QH n Γ env c) (h : QH n Γ env a) : QH n Γ env (.IfExpr c a b)
  /-- a conditional whose condition doesn't hold, and whose second branch does -/
  | iteF {c a b : Expr} (hc : QF n Γ env c) (h : QH n Γ env b) : QH n Γ env (.IfExpr c a b)
  /-- an equality of two Booleans that both hold -/
  | eqT {a b : Expr} (hT : tyE D S Γ a = .BooleanType) (ha : QH n Γ env a)
      (hb : QH n Γ env b) : QH n Γ env (.Equals a b)
  /-- an equality of two Booleans neither of which holds -/
  | eqF {a b : Expr} (hT : tyE D S Γ a = .BooleanType) (ha : QF n Γ env a)
      (hb : QF n Γ env b) : QH n Γ env (.Equals a b)
  /-- the failure of an application that has no value -/
  | fails {f : Id} {args : List Expr} {s : Sig} {v : Value} {vs : List Value}
      (hs : findSig S f = some s) (hf : s.fail = true)
      (ha : feval_list G O P n env args = .Ok (v :: vs)) (h : Fails G O P v vs) :
      QH n Γ env (.FunctionInvocation f [] args)
  /-- an expression equal to itself, which holds of the terms of the solver whether or not the
  expression has a value, but for equalities and applications at Boolean literals (`selfEqOk`) -/
  | refl {a : Expr} (ha : selfEqOk a = true) : QH n Γ env (.Equals a a)
  | bool {e : Expr} (h : feval G O P n env e = .Ok (.BoolV true)) : QH n Γ env e
/-- The Boolean constraint `e` of the query doesn't hold, as `QH`. -/
inductive QF (n : Int) (Γ : List (Id × Ty)) (env : Env) : Expr → Prop where
  | fnEq {a b : Expr} {x y : Value} (hT : arrowTyB (tyE D S Γ a) = true)
      (ha : feval G O P n env a = .Ok x) (hb : feval G O P n env b = .Ok y)
      (h : trV D x ≠ trV D y) : QF n Γ env (.Equals a b)
  | not {a : Expr} (h : QH n Γ env a) : QF n Γ env (.Not a)
  | and {es : List Expr} {e : Expr} (he : e ∈ es) (h : QF n Γ env e) : QF n Γ env (.And es)
  | or {es : List Expr} (h : ∀ e ∈ es, QF n Γ env e) : QF n Γ env (.Or es)
  | imp {a b : Expr} (ha : QH n Γ env a) (hb : QF n Γ env b) : QF n Γ env (.Implies a b)
  | assume {p b : Expr} (hp : feval G O P n env p = .Ok (.BoolV true)) (h : QF n Γ env b) :
      QF n Γ env (.Assume p b)
  /-- under the assumption of a proposition that holds -/
  | assumeP {p b : Expr}
      (hp : feval G O P n env (.PropAssume p (.BooleanLiteral true)) = .Ok (.BoolV true))
      (h : QF n Γ env b) : QF n Γ env (.PropAssume p b)
  /-- a conditional whose condition holds, and whose first branch doesn't -/
  | iteT {c a b : Expr} (hc : QH n Γ env c) (h : QF n Γ env a) : QF n Γ env (.IfExpr c a b)
  /-- a conditional whose condition doesn't hold, nor its second branch -/
  | iteF {c a b : Expr} (hc : QF n Γ env c) (h : QF n Γ env b) : QF n Γ env (.IfExpr c a b)
  /-- an equality of two Booleans of which the first holds and the second doesn't -/
  | neTF {a b : Expr} (hT : tyE D S Γ a = .BooleanType) (ha : QH n Γ env a)
      (hb : QF n Γ env b) : QF n Γ env (.Equals a b)
  /-- an equality of two Booleans of which the first doesn't hold and the second does -/
  | neFT {a b : Expr} (hT : tyE D S Γ a = .BooleanType) (ha : QF n Γ env a)
      (hb : QH n Γ env b) : QF n Γ env (.Equals a b)
  /-- the failure of an application that has a value -/
  | called {f : Id} {args : List Expr} {s : Sig} {v : Value} {vs : List Value}
      (hs : findSig S f = some s) (hf : s.fail = true)
      (ha : feval_list G O P n env args = .Ok (v :: vs)) (h : ¬ Fails G O P v vs) :
      QF n Γ env (.FunctionInvocation f [] args)
  | bool {e : Expr} (h : feval G O P n env e = .Ok (.BoolV false)) : QF n Γ env e
end

theorem andT_true (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, __smtx_model_eval M t = .Boolean true) → __smtx_model_eval M (andT ts) = .Boolean true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, __smtx_model_eval, h t (.head _), andT_true M ts fun u hu => h u (.tail _ hu)]
    rfl

theorem andT_bool (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    ∃ b, __smtx_model_eval M (andT ts) = .Boolean b
  | [], _ => ⟨true, rfl⟩
  | t :: ts, h => by
    obtain ⟨c, hc⟩ := h t (.head _)
    obtain ⟨d, hd⟩ := andT_bool M ts fun u hu => h u (.tail _ hu)
    exact ⟨c && d, by simp only [andT, __smtx_model_eval, hc, hd]; cases c <;> cases d <;> rfl⟩

theorem andT_false (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    (∃ t ∈ ts, __smtx_model_eval M t = .Boolean false) →
    __smtx_model_eval M (andT ts) = .Boolean false
  | [], _, ⟨_, h, _⟩ => by cases h
  | t :: ts, hb, ⟨u, hu, hf⟩ => by
    obtain ⟨c, hc⟩ := hb t (.head _)
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨d, hd⟩ := andT_bool M ts fun w hw => hb w (.tail _ hw)
      simp only [andT, __smtx_model_eval, hf, hd]
      cases d <;> rfl
    · simp only [andT, __smtx_model_eval, hc,
        andT_false M ts (fun w hw => hb w (.tail _ hw)) ⟨u, hu, hf⟩]
      cases c <;> rfl

theorem orT_bool (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    ∃ b, __smtx_model_eval M (orT ts) = .Boolean b
  | [], _ => ⟨false, rfl⟩
  | t :: ts, h => by
    obtain ⟨c, hc⟩ := h t (.head _)
    obtain ⟨d, hd⟩ := orT_bool M ts fun u hu => h u (.tail _ hu)
    exact ⟨c || d, by simp only [orT, __smtx_model_eval, hc, hd]; cases c <;> cases d <;> rfl⟩

theorem orT_false (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, __smtx_model_eval M t = .Boolean false) →
    __smtx_model_eval M (orT ts) = .Boolean false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, __smtx_model_eval, h t (.head _), orT_false M ts fun u hu => h u (.tail _ hu)]
    rfl

theorem orT_true (M : SmtModel) : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    (∃ t ∈ ts, __smtx_model_eval M t = .Boolean true) →
    __smtx_model_eval M (orT ts) = .Boolean true
  | [], _, ⟨_, h, _⟩ => by cases h
  | t :: ts, hb, ⟨u, hu, hf⟩ => by
    obtain ⟨c, hc⟩ := hb t (.head _)
    rcases List.mem_cons.mp hu with rfl | hu
    · obtain ⟨d, hd⟩ := orT_bool M ts fun w hw => hb w (.tail _ hw)
      simp only [orT, __smtx_model_eval, hf, hd]
      cases d <;> rfl
    · simp only [orT, __smtx_model_eval, hc,
        orT_true M ts (fun w hw => hb w (.tail _ hw)) ⟨u, hu, hf⟩]
      cases c <;> rfl

section Sound
variable (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
  (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {env : Env}
  (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M)
  (hV : VarsOk D Γ env M)
include hO hty hS hPD hct hE hw hc hV

theorem bool_sound [G.Reads] {e : Expr} (ht : HasTy D S Γ e .BooleanType) {b : Bool}
    (h : feval G O P n env e = .Ok (.BoolV b)) :
    __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  (ev hO hty hS hPD hct ht env _ hE h).2 M hw hc hV

theorem bool_is {e : Expr} (ht : HasTy D S Γ e .BooleanType) :
    ∃ b, __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  Inox.Extend.eval_bool hty hw (tr_typeof hS ht)

theorem fnEq_sound [G.Reads] {a b : Expr} (ht : HasTy D S Γ (.Equals a b) .BooleanType)
    (hT : arrowTyB (tyE D S Γ a) = true) {x y : Value} (ha : feval G O P n env a = .Ok x)
    (hb : feval G O P n env b = .Ok y) :
    __smtx_model_eval M (tr D S Γ (.Equals a b)) = .Boolean (decide (trV D x = trV D y)) := by
  cases ht with
  | @equals _ _ _ T hta htb _ =>
    rw [tyE_eq hta] at hT
    obtain ⟨As, B, rfl⟩ : ∃ As B, T = .FunctionType As B := by
      cases T <;> simp [arrowTyB] at hT; exact ⟨_, _, rfl⟩
    obtain ⟨hxT, haM⟩ := ev hO hty hS hPD hct hta env _ hE ha
    obtain ⟨hyT, hbM⟩ := ev hO hty hS hPD hct htb env _ hE hb
    simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV]
    rw [eval_eq_trV hS.data hxT]
    rfl

/-- The term of the failure of an application is whether the application has no value. -/
theorem fails_sound [G.Reads] {f : Id} {args : List Expr} (ht : HasTy D S Γ (.FunctionInvocation f [] args) .BooleanType)
    {s : Sig} {v : Value} {vs : List Value} (hs : findSig S f = some s) (hf : s.fail = true)
    (ha : feval_list G O P n env args = .Ok (v :: vs)) :
    __smtx_model_eval M (tr D S Γ (.FunctionInvocation f [] args)) =
      .Boolean (decide (Fails G O P v vs)) := by
  generalize hU : Ty.BooleanType = U at ht
  generalize he : Expr.FunctionInvocation f [] args = e at ht
  cases ht with
  | @invoke _ s' args' hs' hl hargs hp =>
    cases he
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s'.params.map Prod.snd) _ (by simpa using hl)
      (fun p hp => ev hO hty hS hPD hct (hargs p hp)) ha
    simp only [tr, hs', trs_eq]
    rw [eval_spine M _ _ rfl, hvsM M hw hc hV]
    exact hc.2.2.1 s' (findSig_spec hs').1 hf v vs hvsT
  | _ => cases he

/-- Each value of the solver is equal to itself. -/
theorem smt_eq_self (v : SmtValue) : __smtx_model_eval_eq v v = .Boolean true := by
  cases v <;> simp [__smtx_model_eval_eq, native_veq]

mutual
theorem qh_sound [G.Reads] : ∀ {e : Expr}, QH G O P D S n Γ env e → HasTy D S Γ e .BooleanType →
    __smtx_model_eval M (tr D S Γ e) = .Boolean true
  | _, .fnEq hT ha hb h, ht => by rw [fnEq_sound hO hty hS hPD hct hE hw hc hV ht hT ha hb]; simp [h]
  | _, .not h, ht => by
    cases ht with
    | not ht' =>
      simp only [tr, __smtx_model_eval, qf_sound h ht']
      rfl
  | _, .and h, ht => by
    cases ht with
    | and hes =>
      simp only [tr, trs_eq]
      apply andT_true
      intro t htm
      simp only [List.mem_map] at htm
      obtain ⟨e', he', rfl⟩ := htm
      exact qh_sound (h e' he') (hes e' he')
  | _, .or he h, ht => by
    cases ht with
    | or hes =>
      simp only [tr, trs_eq]
      apply orT_true
      · intro t htm
        simp only [List.mem_map] at htm
        obtain ⟨e', he', rfl⟩ := htm
        exact bool_is hO hty hS hPD hct hE hw hc hV (hes e' he')
      · exact ⟨_, List.mem_map_of_mem he, qh_sound h (hes _ he)⟩
  | _, .impL h, ht => by
    cases ht with
    | implies hta htb =>
      obtain ⟨d, hd⟩ := bool_is hO hty hS hPD hct hE hw hc hV htb
      simp only [tr, __smtx_model_eval, qf_sound h hta, hd]
      rfl
  | _, .impR h, ht => by
    cases ht with
    | implies hta htb =>
      obtain ⟨d, hd⟩ := bool_is hO hty hS hPD hct hE hw hc hV hta
      simp only [tr, __smtx_model_eval, qh_sound h htb, hd]
      cases d <;> rfl
  | _, .assume _ h, ht => by
    cases ht with
    | assume _ htb => simp only [tr]; exact qh_sound h htb
  | _, .assumeP _ h, ht => by
    cases ht with
    | assumeAll _ _ _ htb => simp only [tr]; exact qh_sound h htb
    | assumeAlls _ _ _ _ _ htb => simp only [tr]; exact qh_sound h htb
    | assumeP _ htb => simp only [tr]; exact qh_sound h htb
  | _, .iteT hc' h, ht => by
    cases ht with
    | ite htc hta _ =>
      simp only [tr, __smtx_model_eval, qh_sound hc' htc, qh_sound h hta]
      rfl
  | _, .iteF hc' h, ht => by
    cases ht with
    | ite htc _ htb =>
      simp only [tr, __smtx_model_eval, qf_sound hc' htc, qh_sound h htb]
      rfl
  | _, .eqT hT ha hb, ht => by
    cases ht with
    | equals hta htb _ =>
      rw [tyE_eq hta] at hT
      subst hT
      simp only [tr, __smtx_model_eval, qh_sound ha hta, qh_sound hb htb]
      rfl
  | _, .eqF hT ha hb, ht => by
    cases ht with
    | equals hta htb _ =>
      rw [tyE_eq hta] at hT
      subst hT
      simp only [tr, __smtx_model_eval, qf_sound ha hta, qf_sound hb htb]
      rfl
  | _, .fails hs hf ha h, ht => by
    rw [fails_sound hO hty hS hPD hct hE hw hc hV ht hs hf ha]; simp [h]
  | _, .refl _, _ => by simp only [tr, __smtx_model_eval]; exact smt_eq_self hO hty hS hPD hct hE hw hc hV _
  | _, .bool h, ht => bool_sound hO hty hS hPD hct hE hw hc hV ht h
theorem qf_sound [G.Reads] : ∀ {e : Expr}, QF G O P D S n Γ env e → HasTy D S Γ e .BooleanType →
    __smtx_model_eval M (tr D S Γ e) = .Boolean false
  | _, .fnEq hT ha hb h, ht => by rw [fnEq_sound hO hty hS hPD hct hE hw hc hV ht hT ha hb]; simp [h]
  | _, .not h, ht => by
    cases ht with
    | not ht' =>
      simp only [tr, __smtx_model_eval, qh_sound h ht']
      rfl
  | _, .and he h, ht => by
    cases ht with
    | and hes =>
      simp only [tr, trs_eq]
      apply andT_false
      · intro t htm
        simp only [List.mem_map] at htm
        obtain ⟨e', he', rfl⟩ := htm
        exact bool_is hO hty hS hPD hct hE hw hc hV (hes e' he')
      · exact ⟨_, List.mem_map_of_mem he, qf_sound h (hes _ he)⟩
  | _, .or h, ht => by
    cases ht with
    | or hes =>
      simp only [tr, trs_eq]
      apply orT_false
      intro t htm
      simp only [List.mem_map] at htm
      obtain ⟨e', he', rfl⟩ := htm
      exact qf_sound (h e' he') (hes e' he')
  | _, .imp ha hb, ht => by
    cases ht with
    | implies hta htb =>
      simp only [tr, __smtx_model_eval, qh_sound ha hta, qf_sound hb htb]
      rfl
  | _, .assume _ h, ht => by
    cases ht with
    | assume _ htb => simp only [tr]; exact qf_sound h htb
  | _, .assumeP _ h, ht => by
    cases ht with
    | assumeAll _ _ _ htb => simp only [tr]; exact qf_sound h htb
    | assumeAlls _ _ _ _ _ htb => simp only [tr]; exact qf_sound h htb
    | assumeP _ htb => simp only [tr]; exact qf_sound h htb
  | _, .iteT hc' h, ht => by
    cases ht with
    | ite htc hta _ =>
      simp only [tr, __smtx_model_eval, qh_sound hc' htc, qf_sound h hta]
      rfl
  | _, .iteF hc' h, ht => by
    cases ht with
    | ite htc _ htb =>
      simp only [tr, __smtx_model_eval, qf_sound hc' htc, qf_sound h htb]
      rfl
  | _, .neTF hT ha hb, ht => by
    cases ht with
    | equals hta htb _ =>
      rw [tyE_eq hta] at hT
      subst hT
      simp only [tr, __smtx_model_eval, qh_sound ha hta, qf_sound hb htb]
      rfl
  | _, .neFT hT ha hb, ht => by
    cases ht with
    | equals hta htb _ =>
      rw [tyE_eq hta] at hT
      subst hT
      simp only [tr, __smtx_model_eval, qf_sound ha hta, qh_sound hb htb]
      rfl
  | _, .called hs hf ha h, ht => by
    rw [fails_sound hO hty hS hPD hct hE hw hc hV ht hs hf ha]; simp [h]
  | _, .bool h, ht => bool_sound hO hty hS hPD hct hE hw hc hV ht h
end

end Sound

end Props

end Inox.Bridge
