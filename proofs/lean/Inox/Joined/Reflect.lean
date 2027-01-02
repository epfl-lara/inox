/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Abstracted
public import Inox.Closures
public import Inox.Joined.LamRuns
public import Inox.Joined.CtorInv
public import Inox.Joined.StepCtx
public import Inox.Joined.BodySteps
public import Inox.Lowered.CheckSound
public import Inox.Lowered.Total
public import Inox.ExprEq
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
# Where a lowered expression has a value only if the input has one

An expression of the input that has a value is lowered to one that has it too (`LinkSim.low`).
The converse is false: the lowering drops the value of an unused let, so `let x = 1 / 0 in y` is
lowered to `y`, and it lowers an error to any expression. So the lowered body of a function or of
a lambda may have a value where the body of the input has none.

`reflB` accepts pairs of an expression and one that it is lowered to for which the converse holds
(`reflB_sound`): each operand that the evaluation of the input reads can't get stuck (`totalB`),
or has its lowering read as well (`readAll`), with `reflB` again. It follows calls into the bodies
of the functions, and takes that applications of function values reflect (`AppRefl`), which the
graph of the link gives. The weakest premise about a let is that its value has one wherever the
lowered expression does, and this is what `reflB` asks of it.
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Encoded Inox.FMono

set_option linter.unusedSectionVars false

/-! ## The operations of two operands -/

/-- An operation that evaluates both of its operands, by a number that says which. -/
def binOp : Expr → Option (Nat × Expr × Expr)
  | .Plus a b => some (0, a, b)
  | .Minus a b => some (1, a, b)
  | .Times a b => some (2, a, b)
  | .LessThan a b => some (3, a, b)
  | .GreaterThan a b => some (4, a, b)
  | .LessEquals a b => some (5, a, b)
  | .GreaterEquals a b => some (6, a, b)
  | .Division a b => some (7, a, b)
  | .Remainder a b => some (8, a, b)
  | .Modulo a b => some (9, a, b)
  | _ => none

/-- The Boolean value of a comparison. -/
def cmpV : Result Bool → Result Value
  | .Ok r => .Ok (.BoolV r)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The operation of the number `i` of `binOp`. -/
def opOf : Nat → Value → Value → Result Value
  | 0, a, b => arith_plus a b
  | 1, a, b => arith_minus a b
  | 2, a, b => arith_times a b
  | 3, a, b => cmpV (arith_lt a b)
  | 4, a, b => cmpV (arith_lt b a)
  | 5, a, b => cmpV (arith_le a b)
  | 6, a, b => cmpV (arith_le b a)
  | 7, a, b => arith_div a b
  | 8, a, b => arith_rem a b
  | _, a, b => arith_mod a b

theorem binOp_eval {e a b : Expr} {i : Nat} (h : binOp e = some (i, a, b)) (A : Asm) (G : Graph)
    (O : Oracle) (P : Program) (n : Int) (env : Env) :
    fevalA A G O P n env e = match fevalA A G O P n env a with
      | .Ok va => match fevalA A G O P n env b with
        | .Ok vb => opOf i va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases e <;> simp only [binOp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> rw [fevalA] <;> rfl

/-- The operations of integers other than divisions have values. -/
theorem opOf_int {i : Nat} (hi : i < 7) (x y : Int) : ∃ v, opOf i (.IntV x) (.IntV y) = .Ok v := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals first
    | exact ⟨_, rfl⟩
    | omega

/-- The operand that the lowering completes with the unit of its operation, as Logos reads it. -/
def dropUnit : Expr → Expr
  | .Plus a (.IntegerLiteral _) | .Times a (.IntegerLiteral _) => a
  | e => e

/-- The conclusion of an implication of `true`. -/
def ofTrue : Expr → Option Expr
  | .Implies (.BooleanLiteral true) x => some x
  | _ => none

theorem ofTrue_eq {e x : Expr} (h : ofTrue e = some x) : e = .Implies (.BooleanLiteral true) x := by
  unfold ofTrue at h
  split at h
  · cases h; rfl
  · cases h

/-- The operand of a negation. -/
def ofNot : Expr → Option Expr
  | .Not x => some x
  | _ => none

theorem ofNot_eq {e x : Expr} (h : ofNot e = some x) : e = .Not x := by
  cases e <;> simp_all [ofNot]

section Val
variable {G : Graph} {O : Oracle} {P : Program} {env : Env}

/-- The expression `e` has a value in `env`, with some fuel. -/
def HasVal (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v

/-- The expression `e` has a value in `env`, with the fuel `n`. -/
def HasValAt (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (e : Expr) : Prop :=
  ∃ v, feval G O P n env e = .Ok v

theorem binOp_vals {e a b : Expr} {i : Nat} (h : binOp e = some (i, a, b)) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    ∃ va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb ∧
      opOf i va vb = .Ok v := by
  rw [binOp_eval h] at hv
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => exact ⟨va, vb, ha, hb, hv⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem bool_val {n : Int} {e : Expr} {b : Bool} (h : feval_bool G O P n env e = .Ok b) :
    feval G O P n env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · split at h
    · next hv => cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem val_bool' {n : Int} {e : Expr} {b : Bool} (h : feval G O P n env e = .Ok (.BoolV b)) :
    feval_bool G O P n env e = .Ok b := by
  rw [feval_boolA, h]

theorem equals_vals {a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Equals a b) = .Ok v) :
    ∃ va vb r, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb ∧
      O.value_eq P n va vb = .Ok r := by
  rw [fevalA] at hv
  split at hv
  · next va ha =>
    split at hv
    · next vb hb =>
      split at hv
      · next r hr => exact ⟨va, vb, r, ha, hb, hr⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem not_val {a : Expr} {n : Int} {v : Value} (hv : feval G O P n env (.Not a) = .Ok v) :
    ∃ b, feval G O P n env a = .Ok (.BoolV b) := by
  rw [fevalA] at hv
  split at hv
  · next b hb => exact ⟨b, bool_val hb⟩
  · cases hv
  · cases hv

theorem uminus_val {a : Expr} {n : Int} {v : Value} (hv : feval G O P n env (.UMinus a) = .Ok v) :
    ∃ w, feval G O P n env a = .Ok w := by
  rw [fevalA] at hv
  split at hv
  · next w hw => exact ⟨w, hw⟩
  · cases hv
  · cases hv

theorem ite_val {c a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.IfExpr c a b) = .Ok v) :
    ∃ x, feval G O P n env c = .Ok (.BoolV x) ∧
      feval G O P n env (if x then a else b) = .Ok v := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, ?_⟩
    cases x <;> simpa using hv
  · cases hv
  · cases hv

theorem assume_val {c a : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Assume c a) = .Ok v) :
    feval G O P n env c = .Ok (.BoolV true) ∧ feval G O P n env a = .Ok v := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    split at hv
    · next hb => subst hb; exact ⟨bool_val hx, hv⟩
    · cases hv
  · cases hv
  · cases hv

theorem implies_val {a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Implies a b) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = true → ∃ y, feval G O P n env b = .Ok (.BoolV y)) := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    simp only [↓reduceDIte] at hv
    split at hv
    · next y hy => exact ⟨y, bool_val hy⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem and_val {a : Expr} {es : List Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.And (a :: es)) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = true → feval G O P n env (.And es) = .Ok v) := by
  rw [fevalA, feval_andA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    rw [fevalA]
    simpa using hv
  · cases hv
  · cases hv

theorem or_val {a : Expr} {es : List Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Or (a :: es)) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = false → feval G O P n env (.Or es) = .Ok v) := by
  rw [fevalA, feval_orA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    rw [fevalA]
    simpa using hv
  · cases hv
  · cases hv

/-- The functions that `F` gives, with their parameters and bodies, are those of `P`, which the
graph `G` doesn't answer. -/
def Defines (G : Graph) (P : Program) (F : Id → Option (List Id × Expr)) : Prop :=
  ∀ f ps b, F f = some (ps, b) → G f = none ∧ match P with
    | .Program fs _ _ _ _ _ => ∃ f0 Ts U, lookup_fun fs f = .Ok (.FunDef f0 [] ps Ts U b)

theorem call_body {F : Id → Option (List Id × Expr)} (hF : Defines G P F) {f : Id} {ps : List Id}
    {b : Expr} (hf : F f = some (ps, b)) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {v : Value} (h : fcall G O P n f tps tenv vs = .Ok v) :
    ∃ bs, bind_all ps vs = .Ok bs ∧ 0 < n ∧ HasValAt G O P (n - 1) (.Env [] bs) b := by
  obtain ⟨hG, hl⟩ := hF f ps b hf
  cases P with
  | Program fs _ _ _ _ _ =>
  obtain ⟨f0, Ts, U, hl⟩ := hl
  rw [fcallA] at h
  split at h
  · cases h
  next hn =>
  simp only [hG, hl] at h
  split at h
  · next bs hbs => exact ⟨bs, hbs, by omega, _, by simpa only [bind_types] using h⟩
  · cases h
  · cases h

/-- The type parameters, the parameters and the body of the function `f` of `Q`. -/
def srcOf (Q : Program) (f : Id) : Option (List Id × List Id × Expr) :=
  match Q with
  | .Program fs _ _ _ _ _ => match lookup_fun fs f with
    | .Ok (.FunDef _ tparams ps _ _ b) => some (tparams, ps, b)
    | _ => none

theorem call_of_val (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : Defines G P F)
    {f : Id} {ps : List Id} {b : Expr} (hf : F f = some (ps, b)) {vs : List Value}
    {bs : List Binding} (hbs : bind_all ps vs = .Ok bs) {k : Int} {v : Value}
    (hv : feval G O P k (.Env [] bs) b = .Ok v) (n : Int) (tps : List Ty)
    (tenv : List TypeBinding) : ∃ m, n ≤ m ∧ fcall G O P m f tps tenv vs = .Ok v := by
  obtain ⟨hG, hl⟩ := hF f ps b hf
  cases P with
  | Program fs _ _ _ _ _ =>
  obtain ⟨f0, Ts, U, hl⟩ := hl
  refine ⟨max (max k n) 0 + 1, by omega, ?_⟩
  rw [fcallA, dite_eq_right (by omega)]
  simp only [hG, hl, hbs, bind_types]
  exact (feval_mono_all hO (by omega) b _).ok hv

/-- A call of a function of the input has a value where its body does, in the type environment of the
call. -/
theorem call_of_body (hO : O.Sound) {f : Id} {tparams ps : List Id} {b : Expr}
    (hf : srcOf P f = some (tparams, ps, b)) {vs : List Value} {bs : List Binding}
    (hbs : bind_all ps vs = .Ok bs) {tps : List Ty} {tenv : List TypeBinding}
    (h : HasVal noGraph O P (.Env (bind_types tparams tps tenv) bs) b) (n : Int) :
    ∃ m v, n ≤ m ∧ fcall noGraph O P m f tps tenv vs = .Ok v := by
  obtain ⟨k, v, hv⟩ := h
  cases P with
  | Program fs _ _ _ _ _ =>
  unfold srcOf at hf
  dsimp only at hf
  split at hf
  · next f0 tp ps0 Ts U b0 hl =>
    cases hf
    refine ⟨max (max k n) 0 + 1, v, by omega, ?_⟩
    rw [fcallA, dite_eq_right (by omega)]
    simp only [hl, hbs]
    exact (feval_mono_all hO (by omega) b _).ok hv
  · cases hf

end Val

/-! ## The check -/

/-! ## Operations -/

/-- The kinds at which the check tries the subexpression `a`. -/
def slotKinds (S : LSig) (Γ : Id → Option (Expr × LK)) (a : Expr) : List LK :=
  (kindOf S Γ a).toList ++ [.int, .real, .bool, .prim, .any]

/-- The subexpressions of `a` that operations don't build, or that are ones of `stop`, each with what `ok` gives for it. -/
def findSlots (stop : Expr → Bool) (ok : Expr → Option (Expr × LK)) : Nat → Expr → Inox.Halts.Slots
  | 0, _ => []
  | n + 1, a =>
    match (if Inox.Halts.readsEnv a || stop a then none else Inox.Halts.operands a) with
    | some es => es.flatMap (findSlots stop ok n)
    | none => match ok a with
      | some p => [(a, p)]
      | none => []

/-- Whether the operation `e` has a value wherever `e'`, that it is lowered to, has one: each
subexpression of it that operations don't build, or that constructs a value of a sort with an invariant, is related by `re` to one that `e'` reads, and, on
the values of these subexpressions, the operations of `e` don't run out of fuel in `Q` and are
lowered to `e'` by the rules under which nothing gets stuck on one side only (`LSig.vals`). -/
def opB (Q : Program) (S : LSig) (Γ : Id → Option (Expr × LK))
    (re : (Id → Option (Expr × LK)) → Expr → Expr → Bool) (e e' : Expr) : Bool :=
  if Inox.Halts.readsEnv e then false else match Inox.Halts.operands e with
  | none => false
  | some es =>
    let rs := Inox.Halts.readAll 1000 e'
    let M := es.flatMap (findSlots (!Inox.Halts.ctorNoInvB Q ·) (fun a => rs.findSome? fun a' =>
      (slotKinds S Γ a).findSome? fun k =>
        if lowersCheck S 1000 Γ a a' k && re Γ a a' then some (a', k) else none) 1000)
    match Inox.Halts.absE Q M 1000 e with
    | none => false
    | some e1 => Inox.Halts.haltB Q 1000 e1 && ctorsNoInvB Q S &&
        (slotKinds S Γ e).any
          (lowersCheck S.vals 1000 (Inox.Halts.slotCtx 0 M) e1 e')

theorem findSlots_mem {stop : Expr → Bool} {ok : Expr → Option (Expr × LK)} : ∀ {n : Nat} {a : Expr}
    {p : Expr × Expr × LK}, p ∈ findSlots stop ok n a → ok p.1 = some p.2
  | 0, _, _, h => by cases h
  | n + 1, a, p, h => by
    rw [findSlots] at h
    split at h
    · obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
      exact findSlots_mem h
    · split at h
      · next hp => cases List.mem_singleton.mp h; exact hp
      · cases h

/-- The instance of the function `f` at the type arguments `tps`: none where the function is lowered
to the same one whatever they are. -/
def LSig.instAt (S : LSig) (f : Id) (tps : List Ty) : Option (List Ty) :=
  match S.funs f none with
  | some _ => none
  | none => some (tps.map (tyAt S.tenv))

/-- `LSig.UnintAt` of the calls of `f` at the type arguments `tps`, where `c'` is a call of the
constant of the function value, as a check. -/
def LSig.unintAtB (S : LSig) (f : Id) (tps : List Ty) (c' : Expr) (g : Id) : Bool :=
  match nullaryOf c' with
  | some c => (tps.isEmpty && S.unints f == some (c, g)) || S.unintAt f tps == some (c, g)
  | none => false

theorem unintAtB_spec {O : Oracle} (hO : O.Sound) {S : LSig} {env : Env}
    (ht : TyOk O S.tenv env) {f g : Id} {tps : List Ty} {c' : Expr}
    (h : S.unintAtB f tps c' g = true) :
    ∃ θ c tpc, c' = .FunctionInvocation c tpc [] ∧ S.UnintAt f θ c g ∧
      erase_all (O.resolve_all (env_types env) tps) = θ := by
  unfold LSig.unintAtB at h
  split at h
  · next c hc =>
    obtain ⟨tpc, rfl⟩ := nullaryOf_spec hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    rcases h with ⟨rfl, h⟩ | h
    · exact ⟨[], c, tpc, rfl, .inl ⟨rfl, h⟩, by rw [hO.resolve_all]; rfl⟩
    · obtain ⟨θ, h1, h2, h3⟩ := unintAt_spec h
      exact ⟨θ, c, tpc, rfl, .inr h1, by rw [tysAt_resolve hO ht h2]; exact h3⟩
  · cases h

/-- Functions of the input at instances, each with the function of the query that its calls are
lowered to calls of. -/
abbrev FunInsts := List (Id × Option (List Ty) × Id)

/-- The same instance. -/
def instEq : Option (List Ty) → Option (List Ty) → Bool
  | none, none => true
  | some θ, some θ' => tysEqB θ θ'
  | _, _ => false

theorem instEq_eq {o o' : Option (List Ty)} (h : instEq o o' = true) : o = o' := by
  unfold instEq at h
  split at h
  · rfl
  · rw [tysEqB_eq h]
  · cases h

/-- Whether `T` has the function `f` at the instance `o`, lowered to `g`. -/
def FunInsts.has (T : FunInsts) (f : Id) (o : Option (List Ty)) (g : Id) : Bool :=
  T.any fun p => p.1 == f && instEq p.2.1 o && p.2.2 == g

theorem FunInsts.mem_of_has {T : FunInsts} {f g : Id} {o : Option (List Ty)}
    (h : T.has f o g = true) : (f, o, g) ∈ T := by
  obtain ⟨⟨f', o', g'⟩, hp, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, h2⟩, rfl⟩ := h
  cases instEq_eq h2
  exact hp

/-- The application of the lambda of the parameters `ps` and the body `b` to the arguments `es` as
lets of the parameters, where these are distinct and free in none of the arguments. -/
def letsOf (ps : List Param) (es : List Expr) (b : Expr) : Option Expr :=
  if decide (param_ids ps).Nodup && es.all (fun a => (param_ids ps).all fun x => !occurs_free x a)
  then Inox.Closures.betaLets ps es b else none

/-- The arguments of lets that have a value have values. -/
theorem lets_args {O : Oracle} {P : Program} {fuel : Int} {tys : List TypeBinding}
    {vars : List Binding} :
    ∀ (ps : List Param) (args : List Expr) {b e : Expr} (acc : List Binding) {v : Value},
      Inox.Closures.betaLets ps args b = some e →
      (∀ a ∈ args, ∀ z, occurs_free z a = true →
        z ∉ param_ids ps ∧ ∀ c ∈ acc, Inox.Canon.key c ≠ z) →
      feval noGraph O P fuel (.Env tys (acc ++ vars)) e = .Ok v →
      ∃ vs, feval_list noGraph O P fuel (.Env tys vars) args = .Ok vs
  | [], [], _, _, _, _, _, _, _ => ⟨[], by rw [feval_listA]⟩
  | .Param x T :: ps, a :: as, b, e, acc, v, h, hfree, hv => by
    simp only [Inox.Closures.betaLets] at h
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfa := hfree a List.mem_cons_self
    have ha' : feval noGraph O P fuel (.Env tys (acc ++ vars)) a =
        feval noGraph O P fuel (.Env tys vars) a :=
      Inox.FLocal.feval_local (fun z hz => Inox.Closures.lookup_skip vars (hfa z hz).2) fuel
    simp only [fevalA] at hv
    split at hv
    · next va hva =>
      rw [ha'] at hva
      obtain ⟨vs, hvs⟩ := lets_args ps as (.Binding x va :: acc) h1
        (fun a' ha'' z hz => by
          have := hfree a' (List.mem_cons_of_mem _ ha'') z hz
          simp only [param_ids, List.mem_cons, not_or] at this
          refine ⟨this.1.2, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact fun e => this.1.1 (by simpa [Inox.Canon.key] using e.symm)
          · exact this.2 c hc) hv
      exact ⟨va :: vs, by rw [feval_listA, hva, hvs]⟩
    · cases hv
    · cases hv
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [Inox.Closures.betaLets] at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [Inox.Closures.betaLets] at h

/-- The application of a lambda has a value where the lets of its parameters have one. -/
theorem letsOf_val {O : Oracle} {P : Program} (hO : O.Sound) {env : Env} {ps : List Param}
    {es : List Expr} {b e : Expr} (h : letsOf ps es b = some e) (hv : HasVal noGraph O P env e) :
    HasVal noGraph O P env (.Application (.Lambda ps b) es) := by
  unfold letsOf at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hnd, hfr⟩ := hc
    obtain ⟨m, v, hv⟩ := hv
    cases env with
    | Env tys vars =>
    have hf : ∀ a ∈ es, ∀ z, occurs_free z a = true →
        z ∉ param_ids ps ∧ ∀ c ∈ ([] : List Binding), Inox.Canon.key c ≠ z :=
      fun a ha z hz => ⟨fun hm => by simp [hfr a ha z hm] at hz, by simp⟩
    obtain ⟨vs, hvs⟩ := lets_args ps es [] h hf hv
    obtain ⟨bs, hbs, hl⟩ := Inox.Closures.lets_eval ps es b e [] vs h hf hvs
    simp only [List.nil_append] at hl
    rw [hl] at hv
    refine ⟨max m 0 + 1, v, ?_⟩
    simp only [fevalA, (Inox.FMono.le_eval_list fun a _ =>
      feval_mono_all hO (show m ≤ max m 0 + 1 by omega) a _).ok hvs,
      Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA]
    rw [dite_eq_right (by omega), hbs]
    refine (feval_mono_all hO (show m ≤ _ by omega) b _).ok ?_
    rw [← hv, Inox.FLocal.append_env_eq]
    refine Inox.FLocal.feval_local (fun z _ => ?_) m
    rw [List.append_nil]
    exact (Inox.Closures.lookup_reverse vars
      (by rw [Inox.Closures.bind_all_keys_eq hbs]; exact hnd)).symm
  · cases h

/-- **Whether `e` has a value wherever `e'`, which it is lowered to, has one**, in at most `n`
steps, where `F'` gives the parameters and the bodies of the functions of the lowered program (`reflB_sound`). -/
def reflIn (T : FunInsts) (R : Inox.Joined.InputRead) (S : LSig) (F' : Id → Option (List Id × Expr)) :
    Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, e' =>
    let lc := lowersCheck S 1000
    let re := reflIn T R S F' n
    let args (Γ : Id → Option (Expr × LK)) (es es' : List Expr) (ks : List LK) : Bool :=
      decide (es.length = es'.length) && (es.zip es').all (fun p => re Γ p.1 p.2) &&
        lc Γ (.Tuple es) (.Tuple es') (.tuple ks)
    let int2 (a b a' b' : Expr) : Bool :=
      re Γ a a' && lc Γ a a' .int && re Γ b b' && lc Γ b b' .int
    totalB 1000 Γ e .any || opB R.program S Γ re e e' ||
    (match e, e' with
      | .ADT c _ es, .ADT _ _ es' => decide (es.length = es'.length) &&
          (es.zip es').all (fun p => re Γ p.1 p.2) && Inox.Joined.ctorInvB R.funs R.ctors R.sorts c es
      | _, _ => false) ||
    (match ofTrue e' with
      | some x => re Γ e x
      | none => false) ||
    (match binOp e, binOp e' with
      | some (i, a, b), some (j, a', b') =>
        (decide (i < 7) && (int2 a b a' b' || int2 a b a' (dropUnit b'))) ||
        (decide (i = j) && re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim)
      | _, _ => false) ||
    (match e' with
      | .Assume _ e0 => re Γ e e0
      | _ => false) ||
    (match e with
      | .Application (.Lambda ps b) es => (decide (ps.length = es.length) &&
          es.all (totalB 1000 Γ · .any) && re (betaCtx Γ (param_ids ps) es (.Lambda ps b)) b e') ||
        (letsOf ps es b).any (re Γ · e')
      | _ => false) ||
    match e, e' with
    | .Variable x, _ => (Γ x).isSome
    | .Lambda _ _, _ => true
    | .Let x a b, e' =>
      (match findVar x 1000 b e' with
        | some a' => (totalB 1000 Γ a .any ||
            ((Inox.Halts.readAll 1000 e').any (Inox.exprBeq a') && re Γ a a')) &&
          (slotKinds S Γ a).any fun k =>
            lc Γ a a' k && re (bindCtx Γ x (some (a', k))) b e'
        | none => false) ||
      (totalB 1000 Γ a .any && re (bindCtx Γ x none) b e')
    | .Not a, e' =>
      (match ofNot e' with
        | some a' => re Γ a a' && lc Γ a a' .prim
        | none => false) ||
      match binOp a, binOp e' with
      | some (i, x, y), some (_, x', y') => decide (3 ≤ i) && decide (i < 7) && int2 x y x' y'
      | _, _ => false
    | .UMinus a, .UMinus a' => re Γ a a' && lc Γ a a' .int
    | .Equals a b, .Equals a' b' =>
      re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim
    | .IfExpr c a b, .IfExpr c' a' b' => re Γ c c' && lc Γ c c' .prim && re Γ a a' && re Γ b b'
    | .Assume c a, .Assume c' a' => re Γ c c' && lc Γ c c' .prim && re Γ a a'
    | .Implies a b, .Implies a' b' =>
      re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim
    | .Implies a b, .Or [na, b'] =>
      re Γ (.Not a) na && lc Γ (.Not a) na .prim && re Γ b b' && lc Γ b b' .prim
    | .And [], _ | .Or [], _ => true
    | .And (a :: es), .And (a' :: es') =>
      re Γ a a' && lc Γ a a' .prim && re Γ (.And es) (.And es')
    | .Or (a :: es), .Or (a' :: es') =>
      re Γ a a' && lc Γ a a' .prim && re Γ (.Or es) (.Or es')
    | .FunctionInvocation f tps es, .FunctionInvocation g _ es' =>
      match S.funs f (S.instAt f tps) with
      | some (_, ks, _) =>
        args Γ es es' ks && T.has f (S.instAt f tps) g &&
          ((S.instAt f tps).isNone || tysAtB S.tenv tps (tps.map (tyAt S.tenv)))
      | none => false
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (c' :: es') =>
      match S.apps g with
      | some (ks, _) => S.unintAtB f tps c' g && args Γ es es' ks
      | none => false
    | .Application f es, .FunctionInvocation g _ (f' :: es') =>
      match S.apps g with
      | some (ks, _) => re Γ f f' && lc Γ f f' (.code g) && args Γ es es' ks
      | none => false
    | .Application (.Variable x) es, .Application f' es' =>
      match Γ x with
      | some (_, .fn h m) => match S.apps h with
        | some (ks, _) => re Γ (.Variable x) f' && lc Γ (.Variable x) f' (.fn h m) &&
            args Γ es es' ks && decide (ks.length = m)
        | none => false
      | _ => false
    | _, _ => false

/-- The bodies that stand for the body `b` of a function of the parameters `ps` of the kinds `ks`,
where the type parameters have the types `Θ`: it and what the steps of its simplification that keep its failures make of it, without and with the
guards of its lambdas. -/
def fnBodies (R : Inox.Joined.InputRead) (S : LSig) (Θ : List (Id × Ty)) (ps : List Id) (ks : List LK) (b : Expr) : List Expr :=
  [b, Inox.Joined.bodySimp R.funs R.ctors R.sorts R.total true S.tab Θ R.simps ps ks b,
    Inox.Joined.bodySimpG R.funs R.ctors R.sorts R.total true S.tab Θ R.simps ps ks b]

/-- The body of a function has a value where one that stands for it has. -/
theorem fnBodies_ok {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {R : Inox.Joined.InputRead} {S : LSig}
    (hK : ∀ c s tps ks, S.kinds c tps = some (s, ks) →
      S.dtargs s = tps ∧ ∃ fs, CtorIn c fs R.program)
    {Θ : List (Id × Ty)} {ps : List Id} {ks : List LK} {b b1 : Expr} (h : b1 ∈ fnBodies R S Θ ps ks b)
    {Cd : Vals} (hPr : Inox.Simplified.Results S.tab Cd noGraph O R.program) {vs : List Value} (hH : Has S.kinds Cd (.tuple ks) (.TupleV vs))
    {bs : List Binding} (hbs : bind_all ps vs = .Ok bs) {tys : List TypeBinding}
    (hT : TyOk O Θ (.Env tys bs)) (hv : HasVal noGraph O R.program (.Env tys bs) b1) :
    HasVal noGraph O R.program (.Env tys bs) b := by
  have hF : ∀ n, ∀ f ∈ Inox.Joined.bodyFacts R.funs S.tab Θ ps ks,
      f.Holds O R.program n (.Env tys bs) := fun n =>
    Inox.Joined.bodyFacts_hold (K := S.tab) hK hPr hH hbs hT n
  rcases List.mem_cons.mp h with rfl | h
  · exact hv
  rcases List.mem_cons.mp h with rfl | h
  all_goals
    obtain ⟨n, v, hv⟩ := hv
    have hL := Inox.FMono.Lv.asmC (G := noGraph) (P := R.program) hO
  · unfold Inox.Joined.bodySimp at hv
    split at hv
    · next steps _ =>
      obtain ⟨-, m, -, hm⟩ := ((Inox.Joined.bodySteps_keeps (tot := R.total) (part := true) hO hRsp hTW hL
        ⟨_, _, _, rfl, fun h => by rw [h]; rfl⟩ steps b).trans hO
          (Inox.Joined.splitAll_keeps hO hL _)).2 rfl n _ (hF n)
      exact ⟨m, v, hm.ok hv⟩
    · obtain ⟨-, m, -, hm⟩ := (Inox.Joined.splitAll_keeps hO hL _).2 rfl n _ (hF n)
      exact ⟨m, v, hm.ok hv⟩
  · cases List.mem_singleton.mp h
    unfold Inox.Joined.bodySimpG at hv
    split at hv
    · next steps _ =>
      obtain ⟨-, m, -, hm⟩ := ((Inox.Joined.bodyStepsG_keeps (tot := R.total) (part := true) hO hRsp hTW hL
        ⟨_, _, _, rfl, fun h => by rw [h]; rfl⟩ steps b).trans hO
          (Inox.Joined.splitAll_keeps hO hL _)).2 rfl n _ (hF n)
      exact ⟨m, v, hm.ok hv⟩
    · obtain ⟨-, m, -, hm⟩ := (Inox.Joined.splitAll_keeps hO hL _).2 rfl n _ (hF n)
      exact ⟨m, v, hm.ok hv⟩

/-- Whether the function `p.2.2` of the query has a value only where the function `p.1` of the input
has one at the instance `p.2.1`, as far as those of `T` do. -/
def funReflB (T : FunInsts) (R : Inox.Joined.InputRead) (S : LSig) (F' : Id → Option (List Id × Expr))
    (p : Id × Option (List Ty) × Id) : Bool :=
  match S.funs p.1 p.2.1, srcOf R.program p.1, F' p.2.2 with
  | some (_, ks, _), some (tparams, ps, b), some (ys, b') =>
    decide ys.Nodup && decide (ps.length = ks.length) &&
      (fnBodies R S (S.scope p.2.1 tparams).tenv ps ks b).any fun b => reflIn T R (S.scope p.2.1 tparams) F' 1000
        (Inox.Joined.lamBodyCtx (fun _ => none) ps ys ks) b b'
  | _, _, _ => false

/-- The functions of `T` of which `funReflB` holds together. -/
def reflFix (R : Inox.Joined.InputRead) (S : LSig) (F' : Id → Option (List Id × Expr)) :
    Nat → FunInsts → FunInsts
  | 0, _ => []
  | n + 1, T =>
    let T' := T.filter (funReflB T R S F')
    if T'.length = T.length then T else reflFix R S F' n T'

/-- The functions that `e` calls at instances, to the depth `n`. -/
def callsIn (S : LSig) : Nat → Expr → List (Id × Option (List Ty))
  | 0, _ => []
  | n + 1, .FunctionInvocation f tps es => (f, S.instAt f tps) :: es.flatMap (callsIn S n)
  | n + 1, .UninterpretedCall _ _ es => es.flatMap (callsIn S n)
  | n + 1, .Application (.Lambda _ b) es => (b :: es).flatMap (callsIn S n)
  | n + 1, .Application f es => (f :: es).flatMap (callsIn S n)
  | n + 1, .Let _ a b => callsIn S n a ++ callsIn S n b
  | n + 1, e => ((Inox.Halts.subs e).getD []).flatMap (callsIn S n)

/-- The functions of `fs`, and those that their bodies call, each with the function that its calls
are lowered to calls of. -/
def reflFuns (R : Inox.Joined.InputRead) (S : LSig) : Nat → FunInsts → List (Id × Option (List Ty)) → FunInsts
  | 0, T, _ => T
  | _ + 1, T, [] => T
  | n + 1, T, (f, o) :: fs =>
    if T.any fun p => p.1 == f && instEq p.2.1 o then reflFuns R S n T fs
    else match S.funs f o, srcOf R.program f with
      | some (g, ks, _), some (tparams, ps, b) =>
        reflFuns R S n ((f, o, g) :: T) 
          ((fnBodies R S (S.scope o tparams).tenv ps ks b).flatMap (callsIn (S.scope o tparams) 1000) ++ fs)
      | _, _ => reflFuns R S n T fs

/-- Whether the expression `e` of the input has a value wherever `e'`, that it is lowered to, has
one: `reflIn`, with the functions that `e` calls of which this holds too, recursive ones
included. -/
def reflB (R : Inox.Joined.InputRead) (S : LSig) (F' : Id → Option (List Id × Expr)) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) : Bool :=
  reflIn (reflFix R S F' 1000 (reflFuns R S 1000 [] (callsIn S 1000 e))) R S F'
    n Γ e e'

/-! The check doesn't read the interpretations of the uninterpreted functions. -/

theorem absE_congr {Q Q' : Program} (h : ∀ c, Inox.Halts.noInvB Q c = Inox.Halts.noInvB Q' c)
    (M : Inox.Halts.Slots) : ∀ n, Inox.Halts.absE Q M n = Inox.Halts.absE Q' M n
  | 0 => rfl
  | n + 1 => by
    have hc : Inox.Halts.ctorNoInvB Q = Inox.Halts.ctorNoInvB Q' := by
      funext e; cases e <;> simp only [Inox.Halts.ctorNoInvB, h]
    funext e
    unfold Inox.Halts.absE
    rw [absE_congr h M n, hc]

theorem haltB_congr {Q Q' : Program} (h : ∀ c, Inox.Halts.noInvB Q c = Inox.Halts.noInvB Q' c)
    (hE : Inox.Halts.noEqB Q = Inox.Halts.noEqB Q') : ∀ n, Inox.Halts.haltB Q n = Inox.Halts.haltB Q' n
  | 0 => rfl
  | n + 1 => by
    have hc : Inox.Halts.opHaltB Q = Inox.Halts.opHaltB Q' := by
      funext e; cases e <;> simp only [Inox.Halts.opHaltB, h, hE]
    have ih := haltB_congr h hE n
    funext e
    cases e <;> simp only [Inox.Halts.haltB, ih, hc]

theorem opB_interps (R : Inox.Joined.InputRead) (is : List Interpretation) :
    opB { R with interps := is }.program = opB R.program := by
  funext S Γ re e e'
  have key : ∀ {Q Q' : Program}, (∀ c, Inox.Halts.noInvB Q c = Inox.Halts.noInvB Q' c) →
      Inox.Halts.noEqB Q = Inox.Halts.noEqB Q' → ctorsNoInvB Q S = ctorsNoInvB Q' S →
      opB Q S Γ re e e' = opB Q' S Γ re e e' := by
    intro Q Q' h hE hC
    have hc : Inox.Halts.ctorNoInvB Q = Inox.Halts.ctorNoInvB Q' := by
      funext e; cases e <;> simp only [Inox.Halts.ctorNoInvB, h]
    unfold opB
    simp only [absE_congr h, haltB_congr h hE, hC, hc]
  exact key (fun _ => rfl) rfl rfl

theorem reflIn_interps (T : FunInsts) (R : Inox.Joined.InputRead) (is : List Interpretation)
    (S : LSig) (F' : Id → Option (List Id × Expr)) : ∀ n,
    reflIn T { R with interps := is } S F' n = reflIn T R S F' n
  | 0 => rfl
  | n + 1 => by
    funext Γ e e'
    unfold reflIn
    rw [reflIn_interps T R is S F' n, opB_interps]

theorem funReflB_interps (T : FunInsts) (R : Inox.Joined.InputRead) (is : List Interpretation)
    (S : LSig) (F' : Id → Option (List Id × Expr)) :
    funReflB T { R with interps := is } S F' = funReflB T R S F' := by
  funext p
  unfold funReflB
  simp only [reflIn_interps]
  rfl

theorem reflFix_interps (R : Inox.Joined.InputRead) (is : List Interpretation)
    (S : LSig) (F' : Id → Option (List Id × Expr)) : ∀ (n : Nat) (T : FunInsts),
    reflFix { R with interps := is } S F' n T = reflFix R S F' n T
  | 0, _ => rfl
  | n + 1, T => by
    unfold reflFix
    simp only [funReflB_interps, reflFix_interps R is S F' n]

theorem reflFuns_interps (R : Inox.Joined.InputRead) (is : List Interpretation) (S : LSig) :
    ∀ (n : Nat) (T : FunInsts) (fs : List (Id × Option (List Ty))),
    reflFuns { R with interps := is } S n T fs = reflFuns R S n T fs
  | 0, _, _ | _ + 1, _, [] => rfl
  | n + 1, T, (f, o) :: fs => by
    unfold reflFuns
    simp only [reflFuns_interps R is S n]
    rfl

theorem reflB_interps (R : Inox.Joined.InputRead) (is : List Interpretation) (S : LSig)
    (F' : Id → Option (List Id × Expr)) :
    reflB { R with interps := is } S F' = reflB R S F' := by
  funext n Γ e e'
  unfold reflB
  rw [reflFuns_interps, reflFix_interps, reflIn_interps]

theorem reflFix_ok {R : Inox.Joined.InputRead} {S : LSig} {F' : Id → Option (List Id × Expr)} :
    ∀ {n : Nat} {T : FunInsts}, ∀ p ∈ reflFix R S F' n T,
      funReflB (reflFix R S F' n T) R S F' p = true
  | 0, _, _, h => by cases h
  | n + 1, T, p, h => by
    unfold reflFix at h ⊢
    dsimp only at h ⊢
    split at h
    · next hl =>
      rw [ite_eq_left hl]
      exact List.all_eq_true.mp ((List.length_filter_eq_length_iff.trans
        List.all_eq_true.symm).mp hl) p h
    · next hl => rw [ite_eq_right hl]; exact reflFix_ok p h

section Sound
variable {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {F' : Id → Option (List Id × Expr)}

theorem feval_list_cons {n : Int} {env : Env} {e : Expr} {es : List Expr} {vs : List Value}
    (h : feval_list G O P n env (e :: es) = .Ok vs) :
    ∃ w ws, vs = w :: ws ∧ feval G O P n env e = .Ok w ∧ feval_list G O P n env es = .Ok ws := by
  rw [feval_listA] at h
  split at h
  · next w hw =>
    split at h
    · next ws hws => cases h; exact ⟨w, ws, rfl, hw, hws⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- The value of a call of an uninterpreted function stays with more fuel. -/
theorem unintEvalAt_mono (hO : O.Sound) {n m : Int} (h : n ≤ m) {f : Id} {θ : List Ty}
    {vs : List Value} {v : Value} (hv : unintEvalAt Gs O Ps n f θ vs = .Ok v) :
    unintEvalAt Gs O Ps m f θ vs = .Ok v := by
  unfold unintEvalAt at hv ⊢
  split at hv
  · cases hv
  rw [ite_eq_right (by omega)]
  revert hv
  repeat' split
  all_goals first | exact (feval_mono_all hO (by omega) _ _).ok | exact id

/-- Two values with some fuel are values with the same fuel. -/
theorem hasVal_both (hO : O.Sound) {env : Env} {a b : Expr} (ha : HasVal G O P env a)
    (hb : HasVal G O P env b) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb := by
  obtain ⟨n, va, hva⟩ := ha
  obtain ⟨m, vb, hvb⟩ := hb
  exact ⟨max n m, va, vb, (feval_mono_all hO (by omega) a env).ok hva,
    (feval_mono_all hO (by omega) b env).ok hvb⟩

/-- An expression has one value, whatever the fuel. -/
theorem val_uniq (hO : O.Sound) {env : Env} {a : Expr} {n m : Int} {v w : Value}
    (h : feval G O P n env a = .Ok v) (h' : feval G O P m env a = .Ok w) : v = w := by
  have h1 := (feval_mono_all hO (Int.le_max_left n m) a env).ok h
  have h2 := (feval_mono_all hO (Int.le_max_right n m) a env).ok h'
  rw [h1] at h2
  cases h2
  rfl

variable (hO : O.Sound) (hsim : OpSim Gs G O P Ps S C Cd CT)

include hO hsim in
/-- An expression and its lowering, where both have values, have values that relate. -/
theorem low_rel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hl : lowersCheck S 1000 Γ e e' k = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : TyOk O S.tenv env)
    {n m : Int} {v v' : Value} (h : feval Gs O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : Has S.kinds Cd k v ∧ VK S.cmap C k v v' CT := by
  obtain ⟨hk, w, hw, B', hB'⟩ := hsim.low (Θ := S.tenv) ((lowers_sound _ _).1 _ _ _ _ hl) hE ht n v h
  cases val_uniq hO (hB' B' le_rfl) h'
  exact ⟨hk, hw⟩

include hO hsim in
/-- `low_rel` at the kind of primitive values: they are the same. -/
theorem low_prim {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (hl : lowersCheck S 1000 Γ e e' .prim = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : TyOk O S.tenv env)
    {n m : Int} {v v' : Value} (h : feval Gs O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : v' = v ∧ IsPrim v = true := by
  obtain ⟨hk, hw⟩ := low_rel hO hsim hl hE ht h h'
  have hp := has_primLike rfl hk
  exact ⟨vk_primLike_eq rfl hw, hp⟩

include hO hsim in
/-- An expression of integers has one. -/
theorem low_int {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (hl : lowersCheck S 1000 Γ e e' .int = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : TyOk O S.tenv env)
    {n m : Int} {v v' : Value} (h : feval Gs O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : ∃ i, v = .IntV i := by
  obtain ⟨hk, -⟩ := low_rel hO hsim hl hE ht h h'
  cases hk
  exact ⟨_, rfl⟩

theorem dropUnit_val {n : Int} {env : Env} {b : Expr} (h : HasValAt G O P n env b) :
    HasValAt G O P n env (dropUnit b) := by
  obtain ⟨v, h⟩ := h
  unfold dropUnit
  split
  · obtain ⟨_, _, h1, -⟩ := binOp_vals rfl h; exact ⟨_, h1⟩
  · obtain ⟨_, _, h1, -⟩ := binOp_vals rfl h; exact ⟨_, h1⟩
  · exact ⟨v, h⟩

theorem list_vals (hO : O.Sound) {n : Int} {env env' : Env} : ∀ {es es' : List Expr},
    es.length = es'.length →
    (∀ p ∈ es.zip es', HasValAt G O P n env' p.2 → HasVal Gs O Ps env p.1) →
    ∀ {vs' : List Value}, feval_list G O P n env' es' = .Ok vs' →
    ∃ m vs, feval_list Gs O Ps m env es = .Ok vs ∧ vs.length = es.length
  | [], [], _, _, _, _ => ⟨0, [], by rw [feval_listA], rfl⟩
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | e :: es, e' :: es', hl, hp, vs', h => by
    rw [feval_listA] at h
    split at h
    · next v' hv' =>
      split at h
      · next ws' hws' =>
        obtain ⟨m, vs, hvs, hlen⟩ := list_vals hO (by simpa using hl)
          (fun p hq => hp p (List.mem_cons_of_mem _ hq)) hws'
        obtain ⟨k, v, hv⟩ := hp (e, e') List.mem_cons_self ⟨v', hv'⟩
        refine ⟨max m k, v :: vs, ?_, by simp [hlen]⟩
        rw [feval_listA, (feval_mono_all hO (by omega) e env).ok hv,
          (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO (Int.le_max_left m k) a env).ok hvs]
      · cases h
      · cases h
    · cases h
    · cases h

/-- The arguments of a construction that has a value have values. -/
theorem ctor_args {n : Int} {env : Env} {c : Id} {tps : List Ty} {es : List Expr} {v : Value}
    (h : feval G O P n env (.ADT c tps es) = .Ok v) : ∃ vs, feval_list G O P n env es = .Ok vs := by
  rw [fevalA] at h
  split at h
  · next vs hvs => exact ⟨vs, hvs⟩
  · cases h
  · cases h

/-- A construction whose arguments have values has one, where its constructor and the literals among its
arguments tell that the invariant holds (`ctorInvB`). -/
theorem ctorInv_val (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is q ft)
    {n : Int} {env : Env} {c : Id} {tps : List Ty} {es : List Expr} {vs : List Value}
    (h : Inox.Joined.ctorInvB fns cs ss c es = true) (hv : feval_list noGraph O P n env es = .Ok vs) :
    HasVal noGraph O P env (.ADT c tps es) := by
  have hv := (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO (Int.le_max_left n 1) a env).ok hv
  have tup := Inox.Joined.feval_mix (O := O) (P := P) (max n 1) env (.Tuple es)
  rw [fevalA, hv, eval] at tup
  have hv' : eval_list (O.withAnswers (Inox.Joined.mixAns O P)) P true (max n 1) env es = .Ok vs := by
    revert tup
    cases eval_list (O.withAnswers (Inox.Joined.mixAns O P)) P true (max n 1) env es <;> simp
    exact fun h => h.symm
  have hc := Inox.Joined.construct_inv hP h hv' tps (j := max n 1) (by omega) env
  exact ⟨max n 1, _, by rw [Inox.Joined.feval_mix, eval, hv']; exact hc⟩

/-- Expressions that each have a value have values together. -/
theorem list_total (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, HasVal G O P env e) → ∃ m vs, feval_list G O P m env es = .Ok vs
  | [], _ => ⟨0, [], by rw [feval_listA]⟩
  | e :: es, h => by
    obtain ⟨k, v, hv⟩ := h e List.mem_cons_self
    obtain ⟨m, vs, hvs⟩ := list_total hO fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨max m k, v :: vs, ?_⟩
    rw [feval_listA, (feval_mono_all hO (by omega) e env).ok hv,
      (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO (Int.le_max_left m k) a env).ok hvs]

theorem tuple_val {env : Env} {es : List Expr} {n : Int} {vs : List Value}
    (h : feval_list G O P n env es = .Ok vs) :
    feval G O P n env (.Tuple es) = .Ok (.TupleV vs) := by
  rw [fevalA, h]

include hO hsim in
/-- **An operation that `opB` accepts has a value wherever what it is lowered to does.** -/
theorem opB_sound [Gs.Reads] {Γ : Id → Option (Expr × LK)}
    {re : (Id → Option (Expr × LK)) → Expr → Expr → Bool} {e e' : Expr}
    (h : opB Ps S Γ re e e' = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : TyOk O S.tenv env)
    {m : Int} (hre : ∀ a a', re Γ a a' = true → HasValAt G O P m env' a' → HasVal Gs O Ps env a)
    (hv : HasValAt G O P m env' e') : HasVal Gs O Ps env e := by
  obtain ⟨v, hv⟩ := hv
  unfold opB at h
  split at h
  · cases h
  split at h
  · cases h
  next es _ =>
  dsimp only at h
  generalize hMd : es.flatMap _ = M at h
  split at h
  · cases h
  next e1 he1 =>
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hh, hN⟩, k, -, hl⟩ := h
  -- the subexpressions of the operands have values that relate to those of what they are lowered to
  have hM : ∀ p ∈ M, ∃ n w, feval Gs O Ps n env p.1 = .Ok w ∧ Has S.kinds Cd p.2.2 w ∧
      ∃ w', VK S.cmap C p.2.2 w w' CT ∧ ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' p.2.1 = .Ok w' := by
    intro p hp
    subst hMd
    obtain ⟨b, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨a', ha', hk⟩ := List.exists_of_findSome?_eq_some (findSlots_mem hp)
    obtain ⟨k, -, hk⟩ := List.exists_of_findSome?_eq_some hk
    split at hk
    swap
    · cases hk
    next hc =>
    simp only [Option.some.injEq] at hk
    rw [Bool.and_eq_true] at hc
    obtain ⟨w', hw'⟩ := Inox.Halts.readAll_ok hv ha'
    obtain ⟨n, w, hw⟩ := hre _ _ hc.2 ⟨w', hw'⟩
    rw [← hk]
    exact ⟨n, w, hw, hsim.low (Θ := S.tenv) ((lowers_sound _ _).1 _ _ _ _ hc.1) hE ht n w hw⟩
  -- with one bound of the fuel
  obtain ⟨N, vs, hvs, hvs'⟩ : ∃ (N : Int) (vs : List Value),
      List.Forall₂ (fun p w => ∀ n, N ≤ n → feval Gs O Ps n env p.1 = .Ok w) M vs ∧
      List.Forall₂ (fun p w => Has S.kinds Cd p.2.2 w ∧ ∃ w', VK S.cmap C p.2.2 w w' CT ∧
        ∀ f, N ≤ f → feval G O P f env' p.2.1 = .Ok w') M vs := by
    clear he1 hl hMd
    induction M with
    | nil => exact ⟨0, [], .nil, .nil⟩
    | cons p M ih =>
      obtain ⟨N, vs, h1, h2⟩ := ih fun q hq => hM q (List.mem_cons_of_mem _ hq)
      obtain ⟨n, w, hw, hk, w', hr, B', hB'⟩ := hM p List.mem_cons_self
      refine ⟨max N (max n B'), w :: vs,
        .cons (fun i hi => (feval_mono_all hO (show n ≤ i by omega) _ env).ok hw)
          (h1.imp fun _ _ h i hi => h i (by omega)),
        .cons ⟨hk, w', hr, fun f hf => hB' f (by omega)⟩
          (h2.imp fun _ _ ⟨h, w', hr, h'⟩ => ⟨h, w', hr, fun f hf => h' f (by omega)⟩)⟩
  have hE1 : EnvOk G O P S.cmap C S.kinds Cd N (Inox.Halts.slotCtx 0 M)
      (.Env (env_types env) (Inox.Halts.slotVals 0 vs)) env' CT := fun x y k hx =>
    let ⟨w, hw, hk, w', hr, hf⟩ := Inox.Halts.slotCtx_val
      (Q := fun p w => Has S.kinds Cd p.2 w ∧ ∃ w', VK S.cmap C p.2 w w' CT ∧
        ∀ f, N ≤ f → feval G O P f env' p.1 = .Ok w') hvs' hx
    ⟨w, hw, hk, w', hr, hf⟩
  have ha : feval Gs O Ps N env e = fevalA noAsm Gs O Ps N _ e1 :=
    Inox.Halts.absE_alike (A' := noAsm) (hvs.imp fun _ _ h => h N (Int.le_refl _)) _ he1
  cases hr : fevalA noAsm Gs O Ps N (.Env (env_types env) (Inox.Halts.slotVals 0 vs)) e1 with
  | Ok w => exact ⟨N, w, by rw [ha, hr]⟩
  | OutOfFuel => exact absurd hr (Inox.Halts.haltB_sound hO hh _ _)
  | Stuck =>
    obtain ⟨m', hs⟩ := hsim.stuck (ctorsNoInvB_sound hN) (Θ := S.tenv)
      ((lowers_sound _ _).1 _ _ _ _ hl) hE1 (tyOk_types ht rfl) hr
    have h1 := (feval_mono_all hO (Int.le_max_left m m') e' env').ok hv
    have h2 := (feval_mono_all hO (Int.le_max_right m m') e' env').stuck hs
    rw [h1] at h2; cases h2

end Sound

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {R : Inox.Joined.InputRead} {S : LSig} {C : Codes}
  {Cd : Vals} {CT : DCodes} {F' : Id → Option (List Id × Expr)}
variable (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hsim : OpSim noGraph G O P R.program S C Cd CT)
  (hPr : Inox.Simplified.Results S.tab Cd noGraph O R.program)
  (hKd : ∀ c s tps ks, S.kinds c tps = some (s, ks) →
    S.dtargs s = tps ∧ ∃ fs, CtorIn c fs R.program)
  (hF' : Defines G P F') (hA : AppRefl noGraph G O R.program S C Cd CT)

include hO hRsp hTW hsim hPr hKd hF' hA in
/-- **An expression that `reflIn` accepts has a value wherever the one it is lowered to does.** -/
theorem reflIn_sound {T : FunInsts} [G.Unfolds] (hT : ∀ p ∈ T, funReflB T R S F' p = true) :
    ∀ (N : Nat) (m : Int), m.toNat ≤ N → ∀ {S' : LSig}, (∃ Θ, S' = S.at Θ) → ∀ (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr},
    reflIn T R S' F' n Γ e e' = true → ∀ {B : Int} {env env' : Env},
    EnvOk G O P S'.cmap C S'.kinds Cd B Γ env env' CT → TyOk O S'.tenv env →
    HasValAt G O P m env' e' → HasVal noGraph O R.program env e := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
  intro m hm S' hS' n
  have hsim : OpSim noGraph G O P R.program S' C Cd CT := by obtain ⟨Θ, rfl⟩ := hS'; exact hsim.at Θ
  have hPr : Inox.Simplified.Results S'.tab Cd noGraph O R.program := by obtain ⟨Θ, rfl⟩ := hS'; exact hPr
  have hKd : ∀ c s tps ks, S'.kinds c tps = some (s, ks) →
      S'.dtargs s = tps ∧ ∃ fs, CtorIn c fs R.program := by obtain ⟨Θ, rfl⟩ := hS'; exact hKd
  have hA : AppRefl noGraph G O R.program S' C Cd CT := by obtain ⟨Θ, rfl⟩ := hS'; exact hA
  have hT : ∀ p ∈ T, funReflB T R S' F' p = true := by obtain ⟨Θ, rfl⟩ := hS'; exact hT
  induction n with
  | zero => intro _ _ _ h; exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
  intro Γ e e' h B env env' hE ht hv
  have tot : ∀ {a : Expr}, totalB 1000 Γ a .any = true → HasVal noGraph O R.program env a := fun ha =>
    let ⟨v, hv, _⟩ := total_ok hO (envOk_all hE).has (totalB_sound ha) 0
    ⟨0, v, hv⟩
  -- two integer operands
  have ints : ∀ {a b a' b' : Expr}, reflIn T R S' F' n Γ a a' = true →
      lowersCheck S' 1000 Γ a a' .int = true → reflIn T R S' F' n Γ b b' = true →
      lowersCheck S' 1000 Γ b b' .int = true → HasValAt G O P m env' a' → HasValAt G O P m env' b' →
      ∃ m x y, feval noGraph O R.program m env a = .Ok (.IntV x) ∧
        feval noGraph O R.program m env b = .Ok (.IntV y) := by
    intro a b a' b' h1 h2 h3 h4 ⟨_, ha'⟩ ⟨_, hb'⟩
    obtain ⟨m, va, vb, hva, hvb⟩ := hasVal_both hO (ih h1 hE ht ⟨_, ha'⟩) (ih h3 hE ht ⟨_, hb'⟩)
    obtain ⟨x, rfl⟩ := low_int hO hsim h2 hE ht hva ha'
    obtain ⟨y, rfl⟩ := low_int hO hsim h4 hE ht hvb hb'
    exact ⟨m, x, y, hva, hvb⟩
  -- a primitive operand
  have prims : ∀ {a a' : Expr} {v : Value}, reflIn T R S' F' n Γ a a' = true →
      lowersCheck S' 1000 Γ a a' .prim = true → feval G O P m env' a' = .Ok v →
      ∃ m, feval noGraph O R.program m env a = .Ok v ∧ IsPrim v = true := by
    intro a a' v h1 h2 ha'
    obtain ⟨m', w, hw⟩ := ih h1 hE ht ⟨_, ha'⟩
    obtain ⟨rfl, hp⟩ := low_prim hO hsim h2 hE ht hw ha'
    exact ⟨m', hw, hp⟩
  have two : ∀ {a b : Expr} {m m' : Int} {va vb : Value}, feval noGraph O R.program m env a = .Ok va →
      feval noGraph O R.program m' env b = .Ok vb → feval noGraph O R.program (max m m') env a = .Ok va ∧
        feval noGraph O R.program (max m m') env b = .Ok vb := fun ha hb =>
    ⟨(feval_mono_all hO (Int.le_max_left _ _) _ env).ok ha,
      (feval_mono_all hO (Int.le_max_right _ _) _ env).ok hb⟩
  -- the arguments of a call
  have argsV : ∀ {es es' : List Expr} {ks : List LK} {vs' : List Value},
      (decide (es.length = es'.length) && (es.zip es').all (fun p => reflIn T R S' F' n Γ p.1 p.2) &&
        lowersCheck S' 1000 Γ (.Tuple es) (.Tuple es') (.tuple ks)) = true →
      feval_list G O P m env' es' = .Ok vs' → ∃ m vs, feval_list noGraph O R.program m env es = .Ok vs ∧
        vs.length = es.length ∧ Has S'.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S'.cmap C ks vs vs' CT := by
    intro es es' ks vs' h hvs'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k, vs, hvs, hlen⟩ := list_vals hO h1 (fun p hp => ih (h2 p hp) hE ht) hvs'
    obtain ⟨hH, hK⟩ := low_rel hO hsim h3 hE ht (tuple_val hvs) (tuple_val hvs')
    exact ⟨k, vs, hvs, hlen, hH, by simpa only [VK] using hK⟩
  unfold reflIn at h
  dsimp only at h
  simp only [Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact tot h
  · exact opB_sound hO hsim h hE ht (fun a a' hr => ih hr hE ht) hv
  · split at h
    swap
    · cases h
    next c tps es _ _ es' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨_, hv⟩ := hv
    obtain ⟨vs', hvs'⟩ := ctor_args hv
    obtain ⟨k, vs, hvs, -⟩ := list_vals hO h.1.1 (fun p hp => ih (h.1.2 p hp) hE ht) hvs'
    exact ctorInv_val hO rfl h.2 hvs
  · split at h
    · next x hx =>
      cases ofTrue_eq hx
      obtain ⟨v, hv⟩ := hv
      obtain ⟨b, hb, hx⟩ := implies_val hv
      rw [fevalA] at hb
      cases hb
      obtain ⟨y, hy⟩ := hx rfl
      exact ih h hE ht ⟨_, hy⟩
    · cases h
  · split at h
    swap
    · cases h
    next i a b j a' b' hb hb' =>
    obtain ⟨v, hv⟩ := hv
    obtain ⟨va, vb, hva, hvb, hop⟩ := binOp_vals hb' hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have fin : ∀ {b1 : Expr}, i < 7 → HasValAt G O P m env' b1 →
        (((reflIn T R S' F' n Γ a a' = true ∧ lowersCheck S' 1000 Γ a a' .int = true) ∧
          reflIn T R S' F' n Γ b b1 = true) ∧ lowersCheck S' 1000 Γ b b1 .int = true) →
        HasVal noGraph O R.program env e := by
      intro b1 hi hv1 ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      obtain ⟨k, x, y, hx, hy⟩ := ints h1 h2 h3 h4 ⟨_, hva⟩ hv1
      obtain ⟨w, hw⟩ := opOf_int hi x y
      exact ⟨k, w, by rw [binOp_eval hb, hx, hy]; exact hw⟩
    rcases h with ⟨hi, h | h⟩ | ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩
    · exact fin hi ⟨_, hvb⟩ h
    · exact fin hi (dropUnit_val ⟨_, hvb⟩) h
    · obtain ⟨m1, hx, -⟩ := prims h1 h2 hva
      obtain ⟨m2, hy, -⟩ := prims h3 h4 hvb
      obtain ⟨hx, hy⟩ := two hx hy
      exact ⟨_, v, by rw [binOp_eval hb, hx, hy]; exact hop⟩
  · -- under an assumption of the query
    split at h
    swap
    · cases h
    next p e0 =>
    obtain ⟨v, hv⟩ := hv
    refine ih h hE ht ⟨v, ?_⟩
    rw [fevalA] at hv
    repeat' split at hv
    all_goals first | exact hv | cases hv
  · -- the application of a lambda
    split at h
    swap
    · cases h
    next ps b es =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    swap
    · obtain ⟨e1, he, h1⟩ := (Option.any_eq_true ..).mp h
      exact letsOf_val hO he (ih h1 hE ht hv)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hl, htot⟩, hb⟩ := h
    obtain ⟨m1, vs, hvs⟩ := list_total hO fun a ha => tot (htot a ha)
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
      (by rw [list_length hvs, pids_length, hl])
    cases env with
    | Env tys vars =>
    obtain ⟨m2, v, hv⟩ := ih hb (envOk_beta (b := b) hE hvs hbs) (tyOk_types ht rfl) hv
    refine ⟨max m1 (max m2 0) + 1, v, ?_⟩
    rw [fevalA, (Inox.FMono.le_eval_list fun a _ =>
      feval_mono_all hO (show m1 ≤ _ by omega) a _).ok hvs]
    simp only [fevalA, capture, fapplyA]
    rw [dite_eq_right (by omega), hbs]
    exact (feval_mono_all hO (by omega) b _).ok hv
  · split at h
    · -- a variable
      next x =>
      obtain ⟨⟨y, k⟩, hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, -⟩ := hE x y k hx
      exact ⟨0, v, by rw [fevalA]; exact hv⟩
    · -- a lambda, whose value is a closure
      exact ⟨0, _, by rw [fevalA]⟩
    · -- a let
      next x a b =>
      have fin : ∀ {va : Value} {m : Int}, feval noGraph O R.program m env a = .Ok va →
          HasVal noGraph O R.program (env_bind env x va) b → HasVal noGraph O R.program env (.Let x a b) := by
        intro va m hva ⟨m', v, hv⟩
        refine ⟨max m m', v, ?_⟩
        rw [fevalA, (feval_mono_all hO (Int.le_max_left m m') a env).ok hva]
        exact (feval_mono_all hO (Int.le_max_right m m') b _).ok hv
      have htb : ∀ va, TyOk O S'.tenv (env_bind env x va) := fun va =>
        tyOk_types ht (by cases env; rfl)
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · split at h
        swap
        · cases h
        next a' _ =>
        rw [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨h1, k, -, h23⟩ := h
        rw [Bool.and_eq_true] at h23
        obtain ⟨h2, h3⟩ := h23
        rw [Bool.or_eq_true, Bool.and_eq_true] at h1
        obtain ⟨m, va, hva⟩ : HasVal noGraph O R.program env a := by
          rcases h1 with h1 | ⟨h1, h4⟩
          · exact tot h1
          · obtain ⟨a1, ha1, h1⟩ := List.any_eq_true.mp h1
            cases Inox.exprBeq_eq _ _ h1
            obtain ⟨v, hv⟩ := hv
            obtain ⟨w, hw⟩ := Inox.Halts.readAll_ok hv ha1
            exact ih h4 hE ht ⟨w, hw⟩
        obtain ⟨hk, va', hvk, B', hB'⟩ :=
          hsim.low (Θ := S'.tenv) ((lowers_sound _ _).1 _ _ _ _ h2) hE ht m va hva
        exact fin hva (ih h3 (envOk_letIn (envOk_mono hE (Int.le_max_left B B')) hk hvk
          fun f hf => hB' f (by omega)) (htb va) hv)
      · obtain ⟨m, va, hva⟩ := tot h1
        exact fin hva (ih h2 (envOk_letDrop hE) (htb va) hv)
    · -- a negation
      next a =>
      have fin : ∀ {m : Int} {x : Bool}, feval noGraph O R.program m env a = .Ok (.BoolV x) →
          HasVal noGraph O R.program env (.Not a) := fun ha =>
        ⟨_, _, by rw [fevalA, val_bool' ha]⟩
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        swap
        · cases h
        next a' ha' =>
        cases ofNot_eq ha'
        simp only [Bool.and_eq_true] at h
        obtain ⟨v, hv⟩ := hv
        obtain ⟨x, hx⟩ := not_val hv
        obtain ⟨m', hx, -⟩ := prims h.1 h.2 hx
        exact fin hx
      · split at h
        swap
        · cases h
        next i x y j x' y' hb hb' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h3, h7⟩, ⟨⟨h1, h2⟩, h4⟩, h5⟩ := h
        obtain ⟨v, hv⟩ := hv
        obtain ⟨va, vb, hva, hvb, -⟩ := binOp_vals hb' hv
        obtain ⟨k, i1, i2, hx, hy⟩ := ints h1 h2 h4 h5 ⟨_, hva⟩ ⟨_, hvb⟩
        obtain ⟨r, hr⟩ : ∃ r, opOf i (.IntV i1) (.IntV i2) = .Ok (.BoolV r) := by
          rcases i with _ | _ | _ | _ | _ | _ | _ | i
          all_goals first
            | omega
            | exact ⟨_, rfl⟩
        exact fin (m := k) (x := r) (by rw [binOp_eval hb, hx, hy]; exact hr)
    · -- a negated number
      next a a' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨w, hw⟩ := uminus_val hv
      obtain ⟨m', u, hu⟩ := ih h.1 hE ht ⟨_, hw⟩
      obtain ⟨i, rfl⟩ := low_int hO hsim h.2 hE ht hu hw
      exact ⟨m', _, by rw [fevalA, hu]; rfl⟩
    · -- an equality
      next a b a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨va, vb, r, hva, hvb, hr⟩ := equals_vals hv
      obtain ⟨m1, hx, hp⟩ := prims h1 h2 hva
      obtain ⟨m2, hy, hq⟩ := prims h3 h4 hvb
      have hx := (feval_mono_all hO (show m1 ≤ max m (max m1 m2) by omega) a env).ok hx
      have hy := (feval_mono_all hO (show m2 ≤ max m (max m1 m2) by omega) b env).ok hy
      refine ⟨max m (max m1 m2), .BoolV r, ?_⟩
      have hr' := (Inox.Bridge.value_eq_mono_all hO (P := P) (show m ≤ max m (max m1 m2) by omega) va vb).ok hr
      rw [fevalA, hx, hy]
      simp only [value_eq_prims hO (Ps := R.program) (P := P) hp, hr']
    · -- a conditional
      next c a b c' a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨x, hx, hv⟩ := ite_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨m2, w, hw⟩ : HasVal noGraph O R.program env (if x then a else b) := by
        cases x
        · simpa using ih h4 hE ht ⟨_, hv⟩
        · simpa using ih h3 hE ht ⟨_, hv⟩
      obtain ⟨hx, hw⟩ := two hx hw
      refine ⟨max m1 m2, w, ?_⟩
      rw [fevalA, val_bool' hx]
      cases x <;> simpa using hw
    · -- an assumption
      next c a c' a' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨hx, hv⟩ := assume_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, hv⟩
      obtain ⟨hx, hw⟩ := two hx hw
      exact ⟨_, w, by rw [fevalA, val_bool' hx]; simpa using hw⟩
    · -- an implication
      next a b a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨x, hx, hy⟩ := implies_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | false => exact ⟨_, .BoolV true, by rw [fevalA, val_bool' hx]; simp⟩
      | true =>
        obtain ⟨y, hy⟩ := hy rfl
        obtain ⟨m2, hy, -⟩ := prims h3 h4 hy
        obtain ⟨hx, hy⟩ := two hx hy
        exact ⟨_, .BoolV y, by rw [fevalA, val_bool' hx]; simp [val_bool' hy]⟩
    · -- an implication, as a disjunction
      next a b na b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨x, hx, hy⟩ := or_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨z, hz⟩ := not_val hx
      rw [fevalA, val_bool' hz] at hx
      cases hx
      cases z with
      | false => exact ⟨_, .BoolV true, by rw [fevalA, val_bool' hz]; simp⟩
      | true =>
        obtain ⟨y, hy, -⟩ := or_val (hy rfl)
        obtain ⟨m2, hy, -⟩ := prims h3 h4 hy
        obtain ⟨hz, hy⟩ := two hz hy
        exact ⟨_, .BoolV y, by rw [fevalA, val_bool' hz]; simp [val_bool' hy]⟩
    · exact ⟨0, _, by rw [fevalA, feval_andA]⟩
    · exact ⟨0, _, by rw [fevalA, feval_orA]⟩
    · -- a conjunction
      next a es a' es' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨x, hx, hr⟩ := and_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | false => exact ⟨_, .BoolV false, by rw [fevalA, feval_andA, val_bool' hx]; simp⟩
      | true =>
        obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, hr rfl⟩
        obtain ⟨hx, hw⟩ := two hx hw
        rw [fevalA] at hw
        exact ⟨_, w, by rw [fevalA, feval_andA, val_bool' hx]; simpa using hw⟩
    · -- a disjunction
      next a es a' es' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨v, hv⟩ := hv
      obtain ⟨x, hx, hr⟩ := or_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | true => exact ⟨_, .BoolV true, by rw [fevalA, feval_orA, val_bool' hx]; simp⟩
      | false =>
        obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, hr rfl⟩
        obtain ⟨hx, hw⟩ := two hx hw
        rw [fevalA] at hw
        exact ⟨_, w, by rw [fevalA, feval_orA, val_bool' hx]; simpa using hw⟩
    · -- a call
      next f tps es g tps' es' =>
      split at h
      swap
      · cases h
      next g0 ks k0 hS =>
      rw [Bool.and_eq_true] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hi⟩ := h
      have hb := hT _ (FunInsts.mem_of_has hb)
      unfold funReflB at hb
      simp only [hS] at hb
      split at hb
      swap
      · cases hb
      next g1 ks1 k1 tparams ps b ys b' he hf hg =>
      cases he
      rw [Bool.and_eq_true, Bool.and_eq_true] at hb
      obtain ⟨⟨hnd, hlen⟩, hb⟩ := hb
      obtain ⟨b1, hb1, hb⟩ := List.any_eq_true.mp hb
      simp only [decide_eq_true_eq] at hnd hlen
      obtain ⟨v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs' hvs' =>
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨bs', hbs', hm0, hv'⟩ := call_body hF' hg hv
      obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs)
        (by rw [hlen, (vks_length hK).2])
      have hE' : EnvOk G O P S'.cmap C S'.kinds Cd B
          (Inox.Joined.lamBodyCtx (fun _ => none) ps ys ks)
          (.Env (bind_types tparams tps (env_types env)) (append_env bs []))
          (.Env [] (append_env bs' [])) CT :=
        Inox.Joined.envOk_lamBody (tys' := []) (vars1 := []) (vars2 := [])
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hnd hH hK hbs hbs'
      rw [Inox.Joined.append_env_nil, Inox.Joined.append_env_nil] at hE'
      have hTy := tyOk_scope (tparams := tparams) (bs := bs) (o := S'.instAt f tps) hO ht
        fun θ hθ => by
          rw [hθ] at hi
          unfold LSig.instAt at hθ
          split at hθ
          · cases hθ
          · cases hθ; exact tysAt_of (by simpa using hi)
      obtain ⟨m2, w, hle, hw⟩ := call_of_body hO hf hbs
        (fnBodies_ok hO hRsp hTW hKd hb1 hPr hH hbs hTy (ihN (m - 1).toNat (by omega) (m - 1) (Nat.le_refl _)
          (by obtain ⟨Θ, rfl⟩ := hS'; exact ⟨_, rfl⟩) _ hb hE' hTy hv')) m1
      refine ⟨m2, w, ?_⟩
      rw [fevalA, (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO hle a env).ok hvs]
      exact hw
    · -- a call of an uninterpreted function
      next f tps es g tps' c' es' =>
      split at h
      swap
      · cases h
      next ks k0 hg =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hu, ha⟩ := h
      obtain ⟨θ, c, tpc, rfl, hu, hθ⟩ := unintAtB_spec hO ht hu
      obtain ⟨gc, j, hgc, hgcv, hU⟩ := hsim.unints hA f θ c g hu
      obtain ⟨v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs0 hvs0 =>
      obtain ⟨w', vs', rfl, hw', hvs'⟩ := feval_list_cons hvs0
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain rfl : w' = .IntV j := by
        rw [fevalA] at hw'
        simp only [feval_listA] at hw'
        rw [fcallA] at hw'
        split at hw'
        · cases hw'
        simp only [hgc, hgcv] at hw'
        cases hw'
        rfl
      obtain ⟨gg, hgg, hU⟩ := hU ks k0 hg vs vs' hH hK
      rw [fcallA] at hv
      split at hv
      · cases hv
      simp only [hgg] at hv
      obtain ⟨m3, r, hr⟩ := hU v hv
      have hs := (Inox.FMono.le_eval_list fun a _ =>
        feval_mono_all hO (Int.le_max_right m3 m1) a env).ok hvs
      refine ⟨max m3 m1, r, ?_⟩
      rw [feval_unintAt hθ hs]
      exact unintEvalAt_mono hO (Int.le_max_left _ _) hr
    · -- an application
      next f es g tps' f' es' =>
      split at h
      swap
      · cases h
      next ks k0 hg =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, ha⟩ := h
      obtain ⟨v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs0 hvs0 =>
      obtain ⟨w', vs', rfl, hw', hvs'⟩ := feval_list_cons hvs0
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨m2, w, hw⟩ := ih h1 hE ht ⟨_, hw'⟩
      obtain ⟨hHw, hKw⟩ := low_rel hO hsim h2 hE ht hw hw'
      cases hHw with
      | code hc =>
      obtain ⟨gg, hgg, hA⟩ := hA g ks k0 hg w hc w' (fun ps b e hw => by
        subst hw
        obtain ⟨_, _, _, j, B, he, hw', hj, hB⟩ := vk_code_clo hKw
        cases he
        exact ⟨j, B, hw', hj, hB⟩) vs vs' hH hK
      rw [fcallA] at hv
      split at hv
      · cases hv
      simp only [hgg] at hv
      obtain ⟨m3, r, hr⟩ := hA v hv
      refine ⟨max m3 (max m1 m2), r, ?_⟩
      rw [fevalA, (feval_mono_all hO (show m2 ≤ max m3 (max m1 m2) by omega) f env).ok hw]
      simp only [(Inox.FMono.le_eval_list fun a _ =>
        feval_mono_all hO (show m1 ≤ max m3 (max m1 m2) by omega) a env).ok hvs]
      exact (fapply_mono_all hO (Int.le_max_left _ _) w vs).ok hr
    · -- an application of a function value that is lowered to a closure
      next x es f' es' _ =>
      split at h
      swap
      · cases h
      next h0 m0 _ =>
      split at h
      swap
      · cases h
      next ks k0 hg =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, ha⟩, hm0⟩ := h
      have hm0 := of_decide_eq_true hm0
      obtain ⟨v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next w' hw' =>
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs' hvs' =>
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨m2, w, hw⟩ := ih h1 hE ht ⟨_, hw'⟩
      obtain ⟨hHw, hKw⟩ := low_rel hO hsim h2 hE ht hw hw'
      cases hHw with
      | fn hc =>
      simp only [VK] at hKw
      obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hKw
      obtain ⟨gg, hgg, hA⟩ := hA h0 ks k0 hg w hc _ (fun ps b e hw => by
        subst hw
        cases hr with
        | mk hj hB => exact ⟨_, _, rfl, hj, hB⟩) vs vs' hH hK
      rw [fapply_mkClo hgg hnd j (by have := vks_length hK; omega) (fapply_mkClo_fuel hv)] at hv
      obtain ⟨m3, r, hr⟩ := hA v hv
      refine ⟨max m3 (max m1 m2), r, ?_⟩
      rw [fevalA, (feval_mono_all hO (show m2 ≤ max m3 (max m1 m2) by omega) _ env).ok hw]
      simp only [(Inox.FMono.le_eval_list fun a _ =>
        feval_mono_all hO (show m1 ≤ max m3 (max m1 m2) by omega) a env).ok hvs]
      exact (fapply_mono_all hO (Int.le_max_left _ _) w vs).ok hr
    · cases h

include hO hRsp hTW hsim hPr hKd hF' hA in
/-- **An expression that `reflB` accepts has a value wherever the one it is lowered to does.** -/
theorem reflB_sound [G.Unfolds] (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (h : reflB R S F' n Γ e e' = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : TyOk O S.tenv env)
    (hv : HasVal G O P env' e') : HasVal noGraph O R.program env e :=
  let ⟨m, v, hv⟩ := hv
  reflIn_sound hO hRsp hTW hsim hPr hKd hF' hA reflFix_ok _ m (Nat.le_refl _) ⟨S.tenv, rfl⟩ n h hE ht ⟨v, hv⟩

end Sound

end Inox.Lowered

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

/-- **The graph of the link answers the codes of function values only where their applications have
values**, whatever the types of the arguments and of the captured values (`AppsBoth`). -/
theorem appRefl_of_apps {O : Oracle} (hO : O.Sound) {G : Graph} {Ps : Program} (hD : Decides O Ps)
    {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
    (hclo : ∀ g w, Cd g w → ∃ ps b e, w = .ClosureV ps b e)
    (hA : ∀ h ks k, S.apps h = some (ks, k) → AppsBoth G O Ps S.cmap S.kinds C Cd CT h ks k) :
    AppRefl noGraph G O Ps S C Cd CT := by
  intro g ks k hg w hw w' hww vs vs' hH hV
  obtain ⟨ps, b, e, rfl⟩ := hclo g w hw
  obtain ⟨j, B, rfl, hj, hB⟩ := hww ps b e rfl
  obtain ⟨gg, hgg, hr, -⟩ := hA g ks k hg _ hw j B hj hB vs vs' hH hV
  exact ⟨gg, hgg, fun r h => (hr r h).imp fun n ⟨a, ha⟩ => ⟨a, fapply_of_apply hO hD ha⟩⟩

end Inox.Joined
