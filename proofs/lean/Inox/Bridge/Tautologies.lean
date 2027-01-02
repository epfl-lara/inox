/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.NoStuck
public import Inox.Halts
public import Inox.Source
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
# Expressions of the query that hold whatever the values of its variables

Inox names the values that a lambda captures: under partial functions it defines a variable as the field
`l.hd` where `l` is a `cons`. Where the definition is read into the query, what is left of it is
`if (l is cons) l.hd == l.hd else true`, which says nothing of the input. Such an expression is no lowering of
a constraint. It holds since it has a value, wherever its variables have values of their types, and since
its conclusions compare expressions with themselves (`tautOk`, `tautOk_eval`).
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

/-- The value of the expression, where it has one, is `true`: its conclusions are `true`, or compare an
expression with itself, at a type whose values the semantics compares. -/
def tautB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .BooleanLiteral b => b
    | .Equals a b => exprBeq a b && eqTyCheck D (tyE D S Γ a)
    | .IfExpr _ a b => tautB D S Γ n a && tautB D S Γ n b
    | .Implies _ b | .Assume _ b => tautB D S Γ n b
    | .And es => es.all (tautB D S Γ n)
    | _ => false

/-- The expression of the query is a Boolean that has a value, which is `true`, wherever the variables of
`Γ` have values of their types: it doesn't get stuck (`safeB`), it calls and applies nothing (`haltB`), and
its conclusions hold (`tautB`). -/
def tautOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  tautB D S Γ 100 e && Inox.Halts.haltB (programWithR D [] [] []) 100 e && safeB D S Γ e &&
    (infer D S Γ e).isSome

theorem noEqB_programWithR (D : List Data) (R : List Refinement) (eqs : List Equation) (extra : List FunDef)
    (fe : FunctionEquality) : Inox.Halts.noEqB (programWithR D R eqs extra fe) = true := by
  simp [Inox.Halts.noEqB, programWithR]

theorem noInvB_programWithR (D : List Data) (R : List Refinement) (eqs : List Equation) (extra : List FunDef)
    (fe : FunctionEquality) (c : Id) : Inox.Halts.noInvB (programWithR D R eqs extra fe) c = true := by
  simp only [Inox.Halts.noInvB, programWithR]
  split
  · split
    · next hs =>
      obtain ⟨d, -, hd⟩ := List.mem_map.mp (Inox.Halts.lookup_sort_mem hs)
      cases hd
      rfl
    · rfl
  · rfl

/-- Whether an expression halts doesn't depend on the functions of the program, nor on its refinements: no
sort of the query has an equality of its own or an invariant. -/
theorem haltB_programWithR {D : List Data} (R : List Refinement) (eqs : List Equation) (extra : List FunDef)
    (fe : FunctionEquality) {P : Program} : ∀ {m : Nat} {e : Expr}, Inox.Halts.haltB P m e = true →
      Inox.Halts.haltB (programWithR D R eqs extra fe) m e = true
  | 0, _, h => by simp [Inox.Halts.haltB] at h
  | m + 1, e, h => by
    unfold Inox.Halts.haltB at h ⊢
    split
    · cases ‹_ = Nat.zero›
    · next he =>
      cases he
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨haltB_programWithR R eqs extra fe h.1, haltB_programWithR R eqs extra fe h.2⟩
    · next hm hne =>
      cases hm
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨?_, ?_⟩
      · simp only [Inox.Halts.opHaltB, noEqB_programWithR, Bool.or_true, Bool.true_and]
        split
        · exact noInvB_programWithR ..
        · rfl
      · have h2 := h.2
        split at h2
        · next es _ =>
          simp only [List.all_eq_true] at h2 ⊢
          exact fun a ha => haltB_programWithR R eqs extra fe (h2 a ha)
        · cases h2

section
variable {G : Graph} {O : Oracle} {P : Program} [FunTyping] [FunCodes] {D : List Data}

omit [FunTyping] [FunCodes] in
private theorem val_of_bool {A : Asm} {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_boolA A G O P n env e = .Ok b) : fevalA A G O P n env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · next hv => split at h <;> cases h; exact hv
  · cases h
  · cases h

omit [FunTyping] [FunCodes] in
/-- A conjunction of what is `true` where it has a value is so. -/
theorem tautAnd_true {A : Asm} {n : Int} {env : Env} : ∀ {es : List Expr} {v : Value},
    (∀ e ∈ es, ∀ v, fevalA A G O P n env e = .Ok v → v = .BoolV true) →
      feval_andA A G O P n env es = .Ok v → v = .BoolV true
  | [], v, _, h => by rw [feval_andA] at h; cases h; rfl
  | e :: es, v, H, h => by
    rw [feval_andA] at h
    split at h
    · next c hc =>
      cases H e List.mem_cons_self _ (val_of_bool hc)
      exact tautAnd_true (fun e he => H e (List.mem_cons_of_mem _ he)) (by simpa using h)
    · cases h
    · cases h

/-- What `tautB` accepts is `true` where it has a value. -/
theorem tautB_true [G.Reads] {S : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) : ∀ {m : Nat} {e : Expr} {T : Ty} {v : Value}, HasTy D S Γ e T →
      tautB D S Γ m e = true → feval G O P n env e = .Ok v → v = .BoolV true
  | 0, _, _, _, _, h, _ => by simp [tautB] at h
  | m + 1, e, T, v, ht, h, hv => by
    unfold tautB at h
    split at h
    · subst h
      rw [fevalA] at hv
      cases hv; rfl
    · next a b =>
      simp only [Bool.and_eq_true] at h
      obtain rfl := exprBeq_eq _ _ h.1
      cases ht with
      | equals ha hb _ =>
      have hT := eqTy_of_check hS.data (T := ‹Ty›) (by have h2 := h.2; rwa [tyE_eq ha] at h2)
      rw [fevalA] at hv
      split at hv
      · next x hx =>
        have hxT := ((ev hO hty hS hPD hct ha) env _ hE hx).1
        simp only [value_eq_hasV hS.data hO P hPD hT hxT hxT] at hv
        simpa using hv.symm
      · cases hv
      · cases hv
    · next c a b =>
      simp only [Bool.and_eq_true] at h
      cases ht with
      | ite hc ha hb =>
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact tautB_true hO hty hS hPD hct hE ha h.1 hv
        · exact tautB_true hO hty hS hPD hct hE hb h.2 hv
      · cases hv
      · cases hv
    · next a b =>
      cases ht with
      | implies ha hb =>
      rw [fevalA] at hv
      split at hv
      · split at hv
        · split at hv
          · next b' hb' =>
            cases hv
            cases tautB_true hO hty hS hPD hct hE hb h (val_of_bool hb'); rfl
          · cases hv
          · cases hv
        · cases hv; rfl
      · cases hv
      · cases hv
    · next a b =>
      cases ht with
      | assume ha hb =>
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact tautB_true hO hty hS hPD hct hE hb h hv
        · cases hv
      · cases hv
      · cases hv
    · next es =>
      cases ht with
      | and hes =>
      rw [fevalA] at hv
      refine tautAnd_true (fun e he v hv => ?_) hv
      exact tautB_true hO hty hS hPD hct hE (hes e he) (List.all_eq_true.mp h e he) hv
    · cases h

/-- What `tautOk` accepts is `true` wherever the variables have values of their types. -/
theorem tautOk_eval [G.Reads] {S : List Sig} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} (hO : O.Sound) (hty : Inox.Extend.LogosTyping)
    (hF : FoData D) (hS : SigOk D S) {n : Int} (hct : CallTy G O (programWithR D R eqs extra fe) D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) (hB : EnvBd Γ env) {e : Expr}
    (h : tautOk D S Γ e = true) : feval G O (programWithR D R eqs extra fe) n env e = .Ok (.BoolV true) := by
  simp only [tautOk, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, k, hk⟩ := h
  have ht := infer_sound hS.data hF S Γ _ _ hk
  have hPD := progData_programWithR D R eqs extra fe
  have hns := noStuck hO hty hS hPD hct ht h3 env hE hB
  have hdn := Inox.Halts.haltB_sound (A := asmC G O (programWithR D R eqs extra fe)) (G := G) hO
    (haltB_programWithR (D := D) R eqs extra fe h2) n env
  cases hv : feval G O (programWithR D R eqs extra fe) n env e with
  | Ok v => rw [tautB_true hO hty hS hPD hct hE ht h1 hv]
  | Stuck => exact absurd hv hns
  | OutOfFuel => exact absurd hv hdn

end

end Inox.Bridge
