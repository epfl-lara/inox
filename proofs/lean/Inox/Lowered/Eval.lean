/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Values
public import Inox.Lowered.CollOps
public import Inox.FLocal
public import Inox.TypingClass
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

/-! ## Evaluation -/

/-- The value of a call of the uninterpreted function `f` without type arguments with the
arguments `vs`, as the semantics evaluates it: its interpretation in `Ps`, where its parameters
are the arguments, unless the graph `Gs` answers it. -/
noncomputable def unintEval (Gs : Graph) (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Gs.unint f [] with
  | some g => g vs
  | none =>
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params _ _ body) => match bind_all params vs with
      | .Ok bs => feval Gs O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- `unintEval` where the graph answers no uninterpreted functions. -/
theorem unintEval_unfolds [h : Gs.Unfolds] (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    unintEval Gs O Ps fuel f vs = if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params _ _ body) => match bind_all params vs with
      | .Ok bs => feval Gs O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel := by
  simp only [unintEval, h.unint]

theorem feval_unint {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : feval_list Gs O Ps fuel env es = .Ok vs) :
    feval Gs O Ps fuel env (.UninterpretedCall f [] es) = unintEval Gs O Ps fuel f vs := by
  rw [fevalA, h]
  simp only [hO.resolve_all, unintEval, erase_all]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Gs.unint f [] with
    | some g => rfl
    | none =>
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f [] with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The value of a call of the uninterpreted function `f` with the arguments `vs`, where its type
arguments resolve to `θ`, as the semantics evaluates it: its interpretation at `θ` in `Ps`, where
its parameters are the arguments, unless the graph `Gs` answers it. -/
noncomputable def unintEvalAt (Gs : Graph) (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (θ : List Ty)
    (vs : List Value) : Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Gs.unint f θ with
  | some g => g vs
  | none =>
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f θ with
    | .Ok (.Interpretation _ _ params _ _ body) => match bind_all params vs with
      | .Ok bs => feval Gs O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- `unintEvalAt` where the graph answers no uninterpreted functions. -/
theorem unintEvalAt_unfolds [h : Gs.Unfolds] (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (θ : List Ty) (vs : List Value) :
    unintEvalAt Gs O Ps fuel f θ vs = if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f θ with
    | .Ok (.Interpretation _ _ params _ _ body) => match bind_all params vs with
      | .Ok bs => feval Gs O Ps (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel := by
  simp only [unintEvalAt, h.unint]

theorem unintEval_at (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    unintEvalAt Gs O Ps fuel f [] vs = unintEval Gs O Ps fuel f vs := rfl

theorem feval_unintAt {O : Oracle} {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {tps θ : List Ty} {es : List Expr} {vs : List Value}
    (ht : erase_all (O.resolve_all (env_types env) tps) = θ)
    (h : feval_list Gs O Ps fuel env es = .Ok vs) :
    feval Gs O Ps fuel env (.UninterpretedCall f tps es) = unintEvalAt Gs O Ps fuel f θ vs := by
  rw [fevalA, h]
  simp only [ht, unintEvalAt]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Gs.unint f θ with
    | some g => rfl
    | none =>
    cases Ps with
    | Program _ _ _ is _ _ =>
    simp only
    cases lookup_interpretation is f θ with
    | Ok i => cases i; rfl
    | Stuck => rfl
    | OutOfFuel => rfl

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

theorem fpick_eval {Am : Asm} {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → feval_listA Am G O P fuel env args = .Ok vs →
      pick fields args sel = some a → fevalA Am G O P fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [feval_listA] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false] at hs
          exact fpick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp

theorem pick_eval {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {v : Value}
      {a : Expr}, select_field fields vs sel = .Ok v → eval_list O P true fuel env args = .Ok vs →
      pick fields args sel = some a → eval O P true fuel env a = .Ok v
  | .Param f _ :: fs, b :: bs, vs, sel, v, a, hs, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field] at hs
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          simp only [hf, dite_true, Result.Ok.injEq] at hs
          subst hp; subst hs; exact hb
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false] at hs
          exact pick_eval fs bs ws sel hs hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, _, _, hp => by simp [pick] at hp


theorem construct_ok {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : construct O P true fuel env c tps vs = .Ok w) : ∃ tps', w = .ADTV c tps' vs := by
  rw [construct] at h
  repeat' (split at h)
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h


theorem pick_eq {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      eval_list O P true fuel env args = .Ok vs → pick fields args sel = some a →
      eval O P true fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [eval_list] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false]
          exact pick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp


theorem fconstruct_ok {Am : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {w : Value} (h : fconstructA Am G O P fuel env c tps vs = .Ok w) :
    w = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs := by
  rw [fconstructA] at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | cases h

theorem fpick_eq {Am : Asm} {fuel : Int} {env : Env} :
    ∀ (fields : List Param) (args : List Expr) (vs : List Value) (sel : Id) {a : Expr},
      feval_listA Am G O P fuel env args = .Ok vs → pick fields args sel = some a →
      fevalA Am G O P fuel env a = select_field fields vs sel
  | .Param f _ :: fs, b :: bs, vs, sel, a, hl, hp => by
    rw [feval_listA] at hl
    split at hl
    · next vb hb =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [pick] at hp
        simp only [select_field]
        by_cases hf : f = sel
        · simp only [hf, ite_true, Option.some.injEq] at hp
          subst hp; simp [hf, hb]
        · simp only [hf, ite_false] at hp
          simp only [hf, dite_false]
          exact fpick_eq fs bs ws sel hws hp
      · cases hl
      · cases hl
    · cases hl
    · cases hl
  | [], _, _, _, _, _, hp => by simp [pick] at hp
  | .Param _ _ :: _, [], _, _, _, _, hp => by simp [pick] at hp

/-- A call without type arguments doesn't read the types of its environment. -/
theorem fcall_nil_tenv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} (f : Id)
    (tenv : List TypeBinding) (vs : List Value) :
    fcallA A G O P n f [] tenv vs = fcallA A G O P n f [] [] vs := by
  rw [fcallA, fcallA]
  have : ∀ ids : List Id, bind_types ids [] tenv = bind_types ids [] [] := fun ids => by
    cases ids <;> rfl
  simp only [this]

theorem eval_lists_eq {Am : Asm} {f1 f2 : Int} {env1 env2 : Env} {r : Expr → Option Expr}
    (ih : ∀ e e', r e = some e' → fevalA Am G O P f1 env1 e = fevalA Am G O P f2 env2 e') :
    ∀ (es es' : List Expr), es.mapM r = some es' →
      feval_andA Am G O P f1 env1 es = feval_andA Am G O P f2 env2 es' ∧
      feval_orA Am G O P f1 env1 es = feval_orA Am G O P f2 env2 es' ∧
      feval_listA Am G O P f1 env1 es = feval_listA Am G O P f2 env2 es'
  | [], es', h => by
    simp at h; subst h
    exact ⟨by rw [feval_andA, feval_andA], by rw [feval_orA, feval_orA], by rw [feval_listA, feval_listA]⟩
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h2, h3, h4⟩ := eval_lists_eq ih as as' has
    have hae := ih a a' ha
    exact ⟨by rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hae, h2],
      by rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hae, h3],
      by rw [feval_listA, feval_listA, hae, h4]⟩

theorem feval_testShaped {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {x : Expr} {v : Value} (hx : testShaped x = true) (h : fevalA Am G O P f env x = .Ok v) :
    ∃ b, v = .BoolV b := by
  cases x <;> simp only [testShaped, Bool.false_eq_true] at hx <;> simp only [fevalA] at h <;>
    (repeat' (first | (split at h <;> try cases h) | cases h)) <;> exact ⟨_, rfl⟩

theorem feval_or_false {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {x : Expr}
    (hx : testShaped x = true) :
    fevalA Am G O P f env (.Or [.BooleanLiteral false, x]) = fevalA Am G O P f env x := by
  simp only [fevalA, feval_orA, feval_boolA, Bool.false_eq_true, ↓reduceDIte]
  cases h : fevalA Am G O P f env x with
  | Ok v =>
    obtain ⟨b, rfl⟩ := feval_testShaped hx h
    cases b <;> simp
  | Stuck => rfl
  | OutOfFuel => rfl

theorem feval_andA_filter {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ es : List Expr, feval_andA Am G O P f env (es.filter fun e => !isTrueLit e) =
      feval_andA Am G O P f env es
  | [] => rfl
  | e :: es => by
    have ih := feval_andA_filter (Am := Am) (G := G) (O := O) (P := P) (f := f) (env := env) es
    rcases hb : isTrueLit e with _ | _
    · simp only [List.filter_cons, hb, Bool.not_false, ite_true, feval_andA, ih]
    · have he := isTrueLit_eq hb
      subst he
      simp only [List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ite_false, ih]
      conv => rhs; simp only [feval_andA, feval_boolA, fevalA, dite_true]

/-- A conjunction has the value of its conjuncts without `true` (`conjOf`). -/
theorem feval_conjOf {Am : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    (es : List Expr) : fevalA Am G O P f env (conjOf es) = feval_andA Am G O P f env es := by
  rw [← feval_andA_filter es]
  unfold conjOf
  generalize es.filter (fun e => !isTrueLit e) = l
  match l with
  | [] => simp only [fevalA]
  | [x] =>
    simp only
    split
    · next hx =>
      simp only [feval_andA, feval_boolA]
      cases h : fevalA Am G O P f env x with
      | Ok v =>
        obtain ⟨b, rfl⟩ := feval_testShaped hx h
        cases b <;> simp
      | Stuck => rfl
      | OutOfFuel => rfl
    · simp only [fevalA]
  | x :: y :: t => simp only [fevalA]

/-- Where `p` is a construction of `c` of the values `vs` of the arguments `args`, the body of
an invariant has the value of what `instInv` makes of it, whatever the types. -/
theorem instInv_eval {Am : Asm} {p : Id} {fields : List Param} {args : List Expr} {f1 f2 : Int}
    {env1 env2 : Env} {c s : Id} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env1) p = .Ok (.ADTV c tps vs))
    (hc : ∃ fns cs ss is eqm ft c0, P = .Program fns cs ss is eqm ft ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (ha : feval_listA Am G O P f2 env2 args = .Ok vs) (hf : f1 = f2)
    (hs : ∀ f a, pick fields args f = some a → G.sel f = none) :
    ∀ n e e', instInv c p fields args n e = some e' → fevalA Am G O P f1 env1 e = fevalA Am G O P f2 env2 e'
  | 0, _, _, h => by simp [instInv] at h
  | n + 1, e, e', h => by
    subst hf
    have ih := instInv_eval (f1 := f1) hp hc ha rfl hs n
    cases e
    case IsConstructor a d =>
      simp only [instInv] at h
      split at h
      · next q =>
        by_cases hq : q = p
        · subst hq
          simp only [ite_true, Option.some.injEq] at h
          subst h
          simp [fevalA, hp]
        · simp [hq] at h
      · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA, ih _ _ h1]
    case Not a =>
      simp only [instInv] at h
      split at h
      · next b hb =>
        cases h
        simp only [fevalA, feval_boolA, ih _ _ hb]
      · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA, feval_boolA, ih _ _ h1]
    case Or es =>
      simp only [instInv] at h
      split at h
      · next x hes =>
        have heq := (eval_lists_eq ih _ _ hes).2.1
        split at h
        · next hx =>
          cases h
          have h2 := feval_or_false (Am := Am) (G := G) (O := O) (P := P) (f := f1) (env := env2) hx
          simp only [fevalA] at h2 ⊢
          rw [heq, h2]
        · cases h
          simp only [fevalA]; exact heq
      · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA]
        exact (eval_lists_eq ih _ _ hes).2.1
    case IfExpr d a b =>
      simp only [instInv] at h
      split at h
      · next hd =>
        simp only [fevalA, feval_boolA, ih _ _ hd]
        simp only [dite_true]
        exact ih _ _ h
      · next hd =>
        simp only [fevalA, feval_boolA, ih _ _ hd]
        simp only [Bool.false_eq_true, ↓reduceDIte]
        exact ih _ _ h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨d', h1, a', h2, b', h3, rfl⟩ := h
        simp only [fevalA, feval_boolA, ih _ _ h1, ih _ _ h2, ih _ _ h3]
    case FunctionInvocation f tps es =>
      cases tps with
      | cons => simp [instInv] at h
      | nil =>
        simp only [instInv, Option.map_eq_some_iff] at h
        obtain ⟨es', hes, rfl⟩ := h
        simp only [fevalA, (eval_lists_eq ih _ _ hes).2.2, fcall_nil_tenv f (env_types env1),
          fcall_nil_tenv f (env_types env2)]
    case And es =>
      simp only [instInv, Option.map_eq_some_iff] at h
      obtain ⟨es', hes, rfl⟩ := h
      rw [feval_conjOf]
      simp only [fevalA]
      exact (eval_lists_eq ih _ _ hes).1
    case TupleSelect a i =>
      simp only [instInv] at h
      split at h
      · cases h
      · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fevalA, ih _ _ h1]
    case Application g es =>
      simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨g', hg, es', hes, rfl⟩ := h
      simp only [fevalA, ih _ _ hg, (eval_lists_eq ih _ _ hes).2.2]
    all_goals simp only [instInv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    all_goals try first
      | (obtain ⟨a', h1, b', h2, d', h3, rfl⟩ := h
         simp only [fevalA, ih _ _ h1, ih _ _ h2, ih _ _ h3])
      | (obtain ⟨a', h1, b', h2, rfl⟩ := h
         simp only [fevalA, feval_boolA, feval_setA, ih _ _ h1, ih _ _ h2])
      | (obtain ⟨a', h1, rfl⟩ := h; simp only [fevalA, ih _ _ h1])
      | (cases h; done)
      | (cases h; simp only [fevalA])
    split at h
    · next q =>
      by_cases hq : q = p
      · subst hq
        simp only [ite_true] at h
        obtain ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ := hc
        simp only [fevalA, hp, hcs, hs _ _ h]
        exact (fpick_eq fields args vs _ ha h).symm
      · simp [hq] at h
    · obtain ⟨a', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, ih _ _ h1]

/-- The value `w` of the variable `x` that the lambda of the constant `c` of `lams` captures, and
the argument `v` of the call of `c` that stands for it: a value of the kind `lamKind` of `x`, and its
lowering at this kind, with codes that `CT` accepts. -/
def LamArgV (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (c x : Id) (w v : Value) :
    Prop :=
  Has S.kinds Cd (S.lamKind c x) w ∧ VK S.cmap C (S.lamKind c x) w v CT

/-- The lambdas that `S` names by constants (`LSig.NamesLam`): in any environment, of any type
environment, the closure that a lambda gives with the lets around it (`LSig.lamDefs`) in the program
`Ps` is of its kind, and the graph `G` of its constant gives the lowering of the closure at this
kind from the arguments that stand for the values of the captured variables. -/
def LamOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs G : Graph) (O : Oracle)
    (Ps : Program) : Prop :=
  ∀ Θ c e k, (S.at Θ).NamesLam c e k → ∀ env, TyOk O Θ env →
    ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV CT S C Cd c p.1 w v) (S.lamArgs c) vs →
    ∀ fuel v, feval Gs O Ps fuel env e = .Ok v →
    Has S.kinds Cd k v ∧
      ∃ v', VK S.cmap C k v v' CT ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok v'

/-- The integer of `intVal` is the value of the expression. -/
theorem intVal_eval {Am : Asm} {p : Id} {fields : List Param} {args : List Expr} {f : Int}
    {env1 env2 : Env} {c s : Id} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env1) p = .Ok (.ADTV c tps vs))
    (hc : ∃ fns cs ss is eqm ft c0, P = .Program fns cs ss is eqm ft ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (ha : feval_listA Am G O P f env2 args = .Ok vs)
    (hs : ∀ f a, pick fields args f = some a → G.sel f = none) {e : Expr} {i : Int}
    (h : intVal p fields args e = some i) : fevalA Am G O P f env1 e = .Ok (.IntV i) := by
  unfold intVal at h
  split at h
  · cases h; simp only [fevalA]
  · next q g =>
    split at h
    · next hq =>
      subst hq
      split at h
      · next j hj =>
        cases h
        rw [instInv_eval hp hc ha rfl hs 1 (.ADTSelector (.Variable q) g) (.IntegerLiteral i)
          (by simpa only [instInv, ite_true] using hj)]
        simp only [fevalA]
      · cases h
    · cases h
  · cases h

theorem andVal_eval {Am : Asm} {f : Int} {env : Env} {r : Expr → Option Bool}
    (hr : ∀ e b, r e = some b → fevalA Am G O P f env e = .Ok (.BoolV b)) : ∀ {es : List Expr} {b : Bool},
    andVal r es = some b → fevalA Am G O P f env (.And es) = .Ok (.BoolV b)
  | [], b, h => by cases h; simp only [fevalA, feval_andA]
  | e :: es, b, h => by
    simp only [andVal] at h
    split at h
    · next he =>
      have ih := andVal_eval hr h
      simp only [fevalA] at ih ⊢
      simp only [feval_andA, feval_boolA, hr _ _ he, dite_true, ih]
    · next he => cases h; simp [fevalA, feval_andA, feval_boolA, hr _ _ he]
    · cases h

theorem orVal_eval {Am : Asm} {f : Int} {env : Env} {r : Expr → Option Bool}
    (hr : ∀ e b, r e = some b → fevalA Am G O P f env e = .Ok (.BoolV b)) : ∀ {es : List Expr} {b : Bool},
    orVal r es = some b → fevalA Am G O P f env (.Or es) = .Ok (.BoolV b)
  | [], b, h => by cases h; simp only [fevalA, feval_orA]
  | e :: es, b, h => by
    simp only [orVal] at h
    split at h
    · next he => cases h; simp [fevalA, feval_orA, feval_boolA, hr _ _ he]
    · next he =>
      have ih := orVal_eval hr h
      simp only [fevalA] at ih ⊢
      simp only [feval_orA, feval_boolA, hr _ _ he, Bool.false_eq_true, ↓reduceDIte, ih]
    · cases h

/-- Where `p` is a construction of `c` of the values of the arguments `args`, the body of an invariant has
the value that `invVal` gives it. -/
theorem invVal_eval {Am : Asm} {p : Id} {fields : List Param} {args : List Expr} {f : Int}
    {env1 env2 : Env} {c s : Id} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env1) p = .Ok (.ADTV c tps vs))
    (hc : ∃ fns cs ss is eqm ft c0, P = .Program fns cs ss is eqm ft ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (ha : feval_listA Am G O P f env2 args = .Ok vs)
    (hs : ∀ f a, pick fields args f = some a → G.sel f = none) :
    ∀ n e b, invVal c p fields args n e = some b → fevalA Am G O P f env1 e = .Ok (.BoolV b)
  | 0, _, _, h => by simp [invVal] at h
  | n + 1, e, b, h => by
    have ih := invVal_eval hp hc ha hs n
    have ii := fun {e i} => intVal_eval (e := e) (i := i) hp hc ha hs
    unfold invVal at h
    simp only at h
    split at h
    · cases h; simp only [fevalA]
    · obtain ⟨b', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ h1]
    · split at h
      · next hq => subst hq; cases h; simp [fevalA, hp]
      · cases h
    iterate 4
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        simp only [fevalA, ii hx, ii hy, arith_le, arith_lt]
        first | done | (congr 2; simp only [← decide_not, decide_eq_decide]; omega)
    · exact andVal_eval ih h
    · exact orVal_eval ih h
    · split at h
      · next h1 => simp [fevalA, feval_boolA, ih _ _ h1, ih _ _ h]
      · next h1 => cases h; simp [fevalA, feval_boolA, ih _ _ h1]
      · cases h
    · split at h
      · next h1 => simp [fevalA, feval_boolA, ih _ _ h1, ih _ _ h]
      · next h1 => simp [fevalA, feval_boolA, ih _ _ h1, ih _ _ h]
      · cases h
    · cases h

/-- The typing symbols of `S.valKinds` hold of what the values of their kinds are lowered to. -/
def ValTypOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (G : Graph) : Prop :=
  ∀ t, ∀ k ∈ S.valKinds t, ∃ gt, G t = some gt ∧ ∀ v v', Has S.kinds Cd k v →
    VK S.cmap C k v v' CT → gt [v'] = .Ok (.BoolV true)

/-- The typing symbols of `S.apptyp` hold of what the results of the applications of function values are
lowered to: those of a code of `g`, at arguments of the kinds that `g` takes. -/
def AppTypOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs G : Graph) (O : Oracle) (Ps : Program) : Prop :=
  ∀ g t, S.apptyp g t = true → ∀ ks k, S.apps g = some (ks, k) → ∃ gt, G t = some gt ∧
    ∀ (w : Value) vs fuel v v', Cd g w → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      fapply Gs O Ps fuel w vs = .Ok v → VK S.cmap C k v v' CT → gt [v'] = .Ok (.BoolV true)

/-- The calls of the typing symbols `S.typs` have a Boolean value at every value. -/
def TypBoolOk (S : LSig) (G : Graph) : Prop :=
  ∀ t, S.typs t = true → ∃ gt, G t = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b)

/-- What the graph gives of the values that the expressions of the query build: the lowerings of
the closures of the lambdas that the query names, and the typings of values, and the function values
of Boolean results. -/
structure ValuesOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs G : Graph)
    (O : Oracle) (Ps : Program) : Prop where
  lam : LamOk CT S C Cd Gs G O Ps
  typ : ValTypOk CT S C Cd G
  app : AppTypOk CT S C Cd Gs G O Ps
  bool : TypBoolOk S G
  pred : Inox.Simplified.Results S.tab Cd Gs O Ps

/-- The variables of `Γ` have values in `env` and `env'` that relate, of their kinds. -/
def EnvOk (G : Graph) (O : Oracle) (P : Program) (K : CMap)
    (C : Codes) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
        (B : Int)
    (Γ : Id → Option (Expr × LK)) (env env' : Env) (CT : DCodes := DCodes.all) :
    Prop :=
  ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v ∧
    ∃ v' : Value, VK K C k v v' CT ∧ ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' y = .Ok v'

/-- `EnvOk` at some codes of the dispatchers is `EnvOk` without checking the codes. -/
theorem envOk_all {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {env env' : Env} {CT : DCodes} (h : EnvOk G O P K C T Cd B Γ env env' CT) :
    EnvOk G O P K C T Cd B Γ env env' := by
  intro x y k hx
  obtain ⟨v, h1, h2, v', h3, h4⟩ := h x y k hx
  exact ⟨v, h1, h2, v', vk_all h3, h4⟩

theorem envOk_mono {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B B' : Int} {Γ : Id → Option (Expr × LK)} {env
        env' : Env}
    (h : EnvOk G O P K C T Cd B Γ env env' CT) (hB : B ≤ B') : EnvOk G O P K C T Cd B' Γ env env' CT := by
  intro x y k hx
  obtain ⟨v, h1, h2, v', h3, h4⟩ := h x y k hx
  exact ⟨v, h1, h2, v', h3, fun f hf => h4 f (by omega)⟩

theorem envOk_params {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)}
    {params params' : List Id} {ks : List LK} {tys tys' : List TypeBinding} {bs bs' : List Binding}
    (h : ∀ x y k, (params.zip (params'.zip ks)).lookup x = some (y, k) →
      ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' y = .Ok v' ∧ VK K C k v v' CT ∧ Has T Cd k v)
    (B : Int) :
    EnvOk G O P K C T Cd B (paramsCtx params params' ks) (.Env tys bs) (.Env tys' bs') CT := by
  intro x y k hx
  simp only [paramsCtx, Option.map_eq_some_iff] at hx
  obtain ⟨⟨y0, k0⟩, hl, he⟩ := hx
  obtain ⟨v, v', h1, h2, h3, h4⟩ := h x y0 k0 hl
  cases k0
  case sbv w =>
    simp only [paramEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨x', rfl, rfl, -⟩ := h3
    cases h4 with
    | sbv hb =>
      exact ⟨_, h1, .bv hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, fun _ _ => by simp only [fevalA, env_vars, h2]⟩
  all_goals
    simp only [paramEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨v, h1, h4, v', h3, fun _ _ => by simp only [fevalA, env_vars, h2]⟩

theorem envOk_letIn {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {x : Id} {a' : Expr} {ka : LK} {va va' : Value}
    {B : Int} (h : EnvOk G O P K C T Cd B Γ env env' CT) (hk : Has T Cd ka va) (hr : VK K C ka va va' CT)
    (he : ∀ fuel : Int, B ≤ fuel → feval G O P fuel env' a' = .Ok va') :
    EnvOk G O P K C T Cd B (bindCtx Γ x (some (a', ka))) (env_bind env x va) env' CT := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp only [bindCtx, ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨va, by simp [env_bind, env_vars, lookup_var], hk, va', hr, he⟩
  · simp only [bindCtx, hzx, ite_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

theorem envOk_letDrop {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {Γ : Id → Option (Expr × LK)} {env env' : Env} {x :
        Id}
    {va : Value} {B : Int} (h : EnvOk G O P K C T Cd B Γ env env' CT) :
    EnvOk G O P K C T Cd B (bindCtx Γ x none) (env_bind env x va) env' CT := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  by_cases hzx : z = x
  · subst hzx
    simp [bindCtx] at hz
  · simp only [bindCtx, hzx, ite_false] at hz
    obtain ⟨v, h1, h2, h3⟩ := h z y k hz
    exact ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, h3⟩

/-- A let of the input lowered to a let of the program: the variable of the input stands for that
of the program, where the context's other variables stand for other variables of the program. -/
theorem envOk_letLet {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {x x' : Id} {ka : LK} {va va' : Value}
    {B : Int} {CT : DCodes} (h : EnvOk G O P K C T Cd B Γ env env' CT)
    (hfr : ∀ z e kz, Γ z = some (e, kz) → ∃ w, e = .Variable w ∧ w ≠ x')
    (hk : Has T Cd ka va) (hr : VK K C ka va va' CT) :
    EnvOk G O P K C T Cd B (bindCtx Γ x (some (.Variable x', ka))) (env_bind env x va)
      (env_bind env' x' va') CT := by
  intro z y k hz
  cases env with
  | Env tys bs =>
  cases env' with
  | Env tys' bs' =>
  by_cases hzx : z = x
  · subst hzx
    simp only [bindCtx, ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨va, by simp [env_bind, env_vars, lookup_var], hk, va', hr,
      fun _ _ => by simp [fevalA, env_bind, env_vars, lookup_var]⟩
  · simp only [bindCtx, hzx, ite_false] at hz
    obtain ⟨w, rfl, hw⟩ := hfr z y k hz
    obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ k hz
    refine ⟨v, by simpa [env_bind, env_vars, lookup_var, hzx] using h1, h2, v', h3,
      fun f hf => ?_⟩
    have := h4 f hf
    simp only [fevalA, env_vars] at this
    simpa [fevalA, env_bind, env_vars, lookup_var, hw] using this

theorem toSigned_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.BVUnsignedToSigned a) = .Ok v) :
    ∃ w x, v = .BVV true w x ∧ fevalA Am G O Q fuel env a = .Ok (.BVV false w x) := by
  simp only [fevalA] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

theorem toUnsigned_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.BVSignedToUnsigned a) = .Ok v) :
    ∃ w x, v = .BVV false w x ∧ fevalA Am G O Q fuel env a = .Ok (.BVV true w x) := by
  simp only [fevalA] at h
  split at h
  · next va ha =>
    split at h
    · cases h; exact ⟨_, _, rfl, ha⟩
    · cases h
  · cases h
  · cases h

/-- What is lowered to the signed view of `a'` is a signed bit-vector, whose unsigned view is the
value of `a'`. -/
theorem unsigned_of {Am : Asm} {Q : Program} {env : Env} {a' : Expr} {w x : Int} {m : Int}
    (h : ∀ f : Int, m ≤ f → fevalA Am G O Q f env (.BVUnsignedToSigned a') = .Ok (.BVV true w x)) :
    ∀ f : Int, m ≤ f → fevalA Am G O Q f env a' = .Ok (.BVV false w x) := by
  intro f hf
  obtain ⟨w', x', he, h'⟩ := toSigned_inv (h f hf)
  cases he
  exact h'

/-! ### Bit-vectors -/

theorem toSigned_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : fevalA Am G O Q fuel env a = .Ok (.BVV false w x)) :
    fevalA Am G O Q fuel env (.BVUnsignedToSigned a) = .Ok (.BVV true w x) := by
  simp only [fevalA, h]

theorem toUnsigned_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr} {w x : Int}
    (h : fevalA Am G O Q fuel env a = .Ok (.BVV true w x)) :
    fevalA Am G O Q fuel env (.BVSignedToUnsigned a) = .Ok (.BVV false w x) := by
  simp only [fevalA, h]

theorem feval_bin {Am : Asm} {Q : Program} {fuel : Int} {env : Env} (o : BvBin) (a b : Expr) :
    fevalA Am G O Q fuel env (o.e a b) =
      match fevalA Am G O Q fuel env a with
      | .Ok va =>
        (match fevalA Am G O Q fuel env b with
        | .Ok vb => o.f va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvBin.e, BvBin.f, fevalA] <;>
    (generalize fevalA Am G O Q fuel env a = ra
     generalize fevalA Am G O Q fuel env b = rb
     cases ra <;> cases rb <;> rfl)

theorem feval_un {Am : Asm} {Q : Program} {fuel : Int} {env : Env} (o : BvUn) (a : Expr) :
    fevalA Am G O Q fuel env (o.e a) =
      match fevalA Am G O Q fuel env a with
      | .Ok va => o.f va
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases o <;> simp only [BvUn.e, BvUn.f, fevalA] <;>
    (generalize fevalA Am G O Q fuel env a = ra
     cases ra with
     | Ok va => cases va <;> rfl
     | _ => rfl)

theorem bin_args {o : BvBin} {a b v : Value} (h : o.f a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true ∧ IsPrim v = true := by
  cases o
  all_goals
    simp only [BvBin.f] at h
    first
    | exact ⟨(plus_args h).1, (plus_args h).2, plus_prim h⟩
    | exact ⟨(minus_args h).1, (minus_args h).2, minus_prim h⟩
    | exact ⟨(times_args h).1, (times_args h).2, times_prim h⟩
    | (unfold bv_binary at h
       split at h
       · split at h
         · split at h
           · cases h
             exact ⟨rfl, rfl, rfl⟩
           · cases h
         · cases h
       · cases h)

theorem un_args {o : BvUn} {a v : Value} (h : o.f a = .Ok v) : IsPrim a = true ∧ IsPrim v = true := by
  cases o
  all_goals simp only [BvUn.f] at h
  · unfold bvNotV at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · exact ⟨neg_args h, neg_prim h⟩
  all_goals
    unfold bv_cast at h; split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- The bits of a binary operation don't depend on the signedness of its operands. -/
theorem bin_signed {o : BvBin} {w x w' y : Int} {v : Value}
    (h : o.f (.BVV true w x) (.BVV true w' y) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) (.BVV false w' y) = .Ok (.BVV false w r) := by
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, decide_eq_true_eq] at h ⊢
    split at h
    · next hw =>
      subst hw
      cases h
      refine ⟨_, rfl, ?_⟩
      simp [bit_op, bv]
    · cases h

theorem un_signed {o : BvUn} (ho : o.flips = true) {w x : Int} {v : Value}
    (h : o.f (.BVV true w x) = .Ok v) :
    ∃ r, v = .BVV true w r ∧ o.f (.BVV false w x) = .Ok (.BVV false w r) := by
  cases o
  · simp only [BvUn.f, bvNotV] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · simp only [BvUn.f, arith_neg, bv] at h ⊢
    cases h; exact ⟨_, rfl, rfl⟩
  · cases ho
  · cases ho

/-! ### Bit-vectors of a width -/

theorem pow2_pow : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hn), pow2_pow k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

/-- The power of two of the semantics, at a width, is that of the integers. -/
theorem pow2_pow_eq {w : Int} (hw : 0 ≤ w) : pow2 w = 2 ^ w.toNat := pow2_pow _ w rfl hw

theorem two_pow_pos' (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem pow2_pos' (n : Int) : 0 < pow2 n := by
  by_cases h : 0 ≤ n
  · rw [pow2_pow_eq h]; exact two_pow_pos' _
  · unfold pow2; simp [show n ≤ 0 by omega]

theorem bit_and_le : ∀ (k : Nat) (a b : Int), a.toNat = k → 0 ≤ a →
    0 ≤ bit_and a b ∧ bit_and a b ≤ a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a b hk ha
    unfold bit_and
    split
    · exact ⟨Int.le_refl 0, ha⟩
    · next h =>
      have ⟨h1, h2⟩ := ih (a / 2).toNat (by omega) (a / 2) (b / 2) rfl (by omega)
      simp only [bit]
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hb with hb | hb <;> rw [hb] <;> omega

theorem bit_or_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_or a b ∧ bit_or a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_or; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_or
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_or_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with h3 | h3 <;> rcases hb2 with h4 | h4 <;> rw [h3, h4] <;> omega

theorem bit_xor_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_xor a b ∧ bit_xor a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_xor; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_xor
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_xor_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        omega

theorem bit_and_ones : ∀ (n : Nat) (y : Int), 0 ≤ y → y < 2 ^ n → bit_and y (2 ^ n - 1) = y
  | 0, y, hy, hy' => by
    have : y = 0 := by simp at hy'; omega
    subst this
    unfold bit_and; simp
  | n + 1, y, hy, hy' => by
    have hP := two_pow_pos' n
    rw [Int.pow_succ] at hy' ⊢
    unfold bit_and
    split
    · omega
    · have h1 : (2 ^ n * 2 - 1) / 2 = (2 : Int) ^ n - 1 := by omega
      rw [h1, bit_and_ones n (y / 2) (by omega) (by omega)]
      simp only [bit]
      have h2 : (2 ^ n * 2 - 1) % 2 = (1 : Int) := by omega
      rw [h2]; omega

theorem bit_or_zero (y : Int) (hy : 0 ≤ y) : bit_or y 0 = y := by
  unfold bit_or; split
  · omega
  · simp

theorem bit_xor_zero (y : Int) (hy : 0 ≤ y) : bit_xor y 0 = y := by
  unfold bit_xor; split
  · omega
  · simp


/-- The bits of a result of `bv` at a positive width are below `2 ^ w`. -/
theorem bv_bits (s : Bool) {w : Int} (hw : 0 < w) (z : Int) :
    ∃ r, bv s w z = .BVV s w r ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  have hpos : (0 : Int) < 2 ^ w.toNat := by rw [← hp]; exact pow2_pos' w
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [hp]; exact Int.emod_nonneg _ (Int.ne_of_gt hpos)
  · rw [hp]; exact Int.emod_lt_of_pos _ hpos

/-- A binary operation on bit-vectors of the width `w` whose bits are below `2 ^ w` gives one. -/
theorem bin_bits {o : BvBin} {s : Bool} {w x w' y : Int} {v : Value}
    (hx : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) (hy : 0 ≤ y ∧ y < 2 ^ w'.toNat)
    (h : o.f (.BVV s w x) (.BVV s w' y) = .Ok v) :
    ∃ r, v = .BVV s w r ∧ 0 < w ∧ 0 ≤ r ∧ r < 2 ^ w.toNat := by
  obtain ⟨hw, hx0, hx1⟩ := hx
  cases o
  all_goals
    simp only [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv,
      decide_true, Bool.true_and, decide_eq_true_eq] at h
    split at h
    · next he =>
      subst he
      cases h
      first
      | (obtain ⟨r, hr, h0, h1⟩ := bv_bits s hw _; exact ⟨r, hr, hw, h0, h1⟩)
      | (simp only [bit_op]
         refine ⟨_, rfl, hw, ?_⟩
         first
         | (have := bit_and_le _ x y rfl hx0; exact ⟨this.1, Int.lt_of_le_of_lt this.2 hx1⟩)
         | exact bit_or_lt _ x y hx0 hy.1 hx1 hy.2
         | exact bit_xor_lt _ x y hx0 hy.1 hx1 hy.2
         | exact ⟨Int.ediv_nonneg hx0 (Int.le_of_lt (pow2_pos' _)),
             Int.lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1⟩)
    · cases h

/-- The operation `o` on an unsigned bit-vector of the width `w` and the neutral element of `o`
at `w` gives the bit-vector. -/
theorem unit_bits {o : BvBin} {w y n : Int} (hn : o.unit w = some n)
    (hy : 0 < w ∧ 0 ≤ y ∧ y < 2 ^ w.toNat) :
    o.f (.BVV false w y) (.BVV false w n) = .Ok (.BVV false w y) := by
  obtain ⟨hw, hy0, hy1⟩ := hy
  have hp : pow2 w = 2 ^ w.toNat := pow2_pow_eq (Int.le_of_lt hw)
  cases o <;> simp only [BvBin.unit, Option.some.injEq, reduceCtorEq] at hn <;> subst hn <;>
    simp only [BvBin.f, bv_binary, arith_plus, arith_times, same_bv, decide_true,
      Bool.and_self, dite_true, bit_op, bv, hp, Int.add_zero, Int.mul_one,
      Int.emod_eq_of_lt hy0 hy1]
  · rw [bit_and_ones _ y hy0 hy1]; simp
  · rw [bit_or_zero y hy0]; simp
  · rw [bit_xor_zero y hy0]; simp

/-- The remainders of `pow2 w` at a positive width are bits of the width. -/
theorem bits_emod {w : Int} (hw : 0 < w) (z : Int) : 0 ≤ z % pow2 w ∧ z % pow2 w < 2 ^ w.toNat := by
  obtain ⟨r, hr, h⟩ := bv_bits false hw z
  simp only [bv, Value.BVV.injEq, true_and] at hr
  rw [hr]; exact h

theorem BvUn.width_flips {o : BvUn} (ho : o.flips = true) (u : Int) : o.width u = some u := by
  cases o <;> simp_all [BvUn.flips, BvUn.width]

/-- A unary operation on a bit-vector of the width `u` whose bits are below `2 ^ u` gives one of
the width `o.width u`. -/
theorem un_bits {o : BvUn} {s : Bool} {u v x : Int} {r : Value} (hw : o.width u = some v)
    (hx : 0 < u ∧ 0 ≤ x ∧ x < 2 ^ u.toNat) (h : o.f (.BVV s u x) = .Ok r) :
    ∃ r', r = .BVV s v r' ∧ 0 < v ∧ 0 ≤ r' ∧ r' < 2 ^ v.toNat := by
  obtain ⟨hu, hx0, hx1⟩ := hx
  cases o with
  | not =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, bvNotV] at h
    cases h
    have hp : pow2 u = 2 ^ u.toNat := pow2_pow_eq (Int.le_of_lt hu)
    exact ⟨_, rfl, hu, by rw [hp]; omega, by rw [hp]; omega⟩
  | neg =>
    simp only [BvUn.width, Option.some.injEq] at hw
    subst hw
    simp only [BvUn.f, arith_neg] at h
    cases h
    obtain ⟨r', hr, h0, h1⟩ := bv_bits s hu (0 - x)
    exact ⟨r', hr, hu, h0, h1⟩
  | wide w | narrow w =>
    simp only [BvUn.width] at hw
    split at hw
    · next hw0 =>
      simp only [Option.some.injEq] at hw
      subst hw
      simp only [BvUn.f, bv_cast] at h
      cases h
      obtain ⟨r', hr, h0, h1⟩ := bv_bits s hw0 (bv_int s u x)
      exact ⟨r', hr, hw0, h0, h1⟩
    · cases hw

theorem eval_bin_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {F : Expr → Expr → Expr} {g : Value → Value → Result Value}
    (hF : ∀ a b, fevalA Am G O Q fuel env (F a b) =
      match fevalA Am G O Q fuel env a with
      | .Ok va =>
        (match fevalA Am G O Q fuel env b with
        | .Ok vb => g va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
    (h : fevalA Am G O Q fuel env (F a b) = .Ok v) :
    ∃ va vb, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Ok vb ∧ g va vb = .Ok v := by
  rw [hF] at h
  split at h
  · split at h
    · exact ⟨_, _, ‹_›, ‹_›, h⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- A value is a bit-vector of the signedness and the width `t`. -/
def BvIs (t : Bool × Int) (v : Value) : Prop :=
  ∃ x, v = .BVV t.1 t.2 x ∧ 0 < t.2 ∧ 0 ≤ x ∧ x < 2 ^ t.2.toNat

theorem bvIs_bv (s : Bool) {w : Int} (hw : 0 < w) (z : Int) : BvIs (s, w) (bv s w z) := by
  obtain ⟨r, h, h'⟩ := bv_bits s hw z
  exact ⟨r, h, hw, h'⟩

theorem bvIs_div {t : Bool × Int} {a b v : Value} (ha : BvIs t a)
    (h : arith_div a b = .Ok v ∨ arith_rem a b = .Ok v ∨ arith_mod a b = .Ok v) : BvIs t v := by
  have ha0 := ha
  obtain ⟨x, rfl, hw, hx⟩ := ha
  rcases h with h | h | h
  · simp only [arith_div] at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; exact bvIs_bv _ hw _)
  · simp only [arith_rem] at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; first | exact bvIs_bv _ hw _ | exact ha0)
  · simp only [arith_mod] at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; first | exact bvIs_bv _ hw _ | exact ha0)

section
variable {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
  {Γ : Id → Option (Expr × LK)}

/-- `bvTy` tells what the values of `e` are. -/
def BvSound (Am : Asm) (G : Graph) (O : Oracle) (Q : Program) (fuel : Int) (env : Env)
    (Γ : Id → Option (Expr × LK)) (e : Expr) : Prop :=
  ∀ t, bvTy Γ e = some t → ∀ v, fevalA Am G O Q fuel env e = .Ok v → BvIs t v

theorem bvSound_bin (o : BvBin) {a b : Expr} (iha : BvSound Am G O Q fuel env Γ a)
    (ihb : BvSound Am G O Q fuel env Γ b)
    (h : bvTy Γ (o.e a b) = if bvTy Γ a = bvTy Γ b then bvTy Γ a else none) :
    BvSound Am G O Q fuel env Γ (o.e a b) := by
  intro t ht v hv
  rw [h] at ht
  split at ht
  · next he =>
    obtain ⟨va, vb, ha, hb, hv⟩ := eval_bin_inv (feval_bin o) hv
    obtain ⟨x, rfl, hx⟩ := iha t ht va ha
    obtain ⟨y, rfl, hy⟩ := ihb t (he ▸ ht) vb hb
    obtain ⟨r, rfl, hr⟩ := bin_bits hx hy.2 hv
    exact ⟨r, rfl, hr⟩
  · cases ht

theorem bvSound_un (o : BvUn) {a : Expr} (iha : BvSound Am G O Q fuel env Γ a)
    (h : bvTy Γ (o.e a) = (bvTy Γ a).bind fun (s, u) => (o.width u).map fun w => (s, w)) :
    BvSound Am G O Q fuel env Γ (o.e a) := by
  intro t ht v hv
  rw [h] at ht
  cases hu : bvTy Γ a with
  | none => rw [hu] at ht; cases ht
  | some u =>
    rw [hu] at ht
    simp only [Option.bind_some, Option.map_eq_some_iff] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    rw [feval_un] at hv
    split at hv
    · next va ha =>
      obtain ⟨x, rfl, hx⟩ := iha u hu va ha
      obtain ⟨r, rfl, hr⟩ := un_bits hw hx hv
      exact ⟨r, rfl, hr⟩
    · cases hv
    · cases hv

/-- What `bvTy` tells of an expression is so of its values. -/
theorem bvTy_sound {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hΓ : ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v)
    (e : Expr) : BvSound Am G O Q fuel env Γ e := by
  cases e with
  | Variable x =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next y s w hx =>
      cases ht
      obtain ⟨v', h1, hk⟩ := hΓ _ _ _ hx
      simp only [fevalA, h1] at hv
      cases hv
      cases hk with
      | bv h => exact ⟨_, rfl, h⟩
    · next y w hx =>
      cases ht
      obtain ⟨v', h1, hk⟩ := hΓ _ _ _ hx
      simp only [fevalA, h1] at hv
      cases hv
      cases hk with
      | sbv h => exact ⟨_, rfl, h⟩
    · cases ht
  | BVLiteral s w x =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next h =>
      cases ht
      simp only [fevalA] at hv
      cases hv
      exact ⟨x, rfl, bitsOk_spec h⟩
    · cases ht
  | IntToBV w s a =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next h =>
      cases ht
      simp only [fevalA] at hv
      split at hv
      · cases hv; exact bvIs_bv _ h _
      · cases hv
      · cases hv
    · cases ht
  | BVNarrowingCast a w => exact bvSound_un (.narrow w) (bvTy_sound hΓ a) (by
      simp only [BvUn.e, bvTy, BvUn.width]; cases bvTy Γ a <;> split <;> rfl)
  | BVWideningCast a w => exact bvSound_un (.wide w) (bvTy_sound hΓ a) (by
      simp only [BvUn.e, bvTy, BvUn.width]; cases bvTy Γ a <;> split <;> rfl)
  | BVNot a => exact bvSound_un .not (bvTy_sound hΓ a) (by
      simp only [BvUn.e, bvTy, BvUn.width]; cases bvTy Γ a <;> rfl)
  | UMinus a => exact bvSound_un .neg (bvTy_sound hΓ a) (by
      simp only [BvUn.e, bvTy, BvUn.width]; cases bvTy Γ a <;> rfl)
  | BVAnd a b => exact bvSound_bin .and (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | BVOr a b => exact bvSound_bin .or (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | BVXor a b => exact bvSound_bin .xor (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | BVShiftLeft a b =>
    exact bvSound_bin .shl (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | BVAShiftRight a b =>
    exact bvSound_bin .ashr (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | BVLShiftRight a b =>
    exact bvSound_bin .lshr (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | Plus a b => exact bvSound_bin .plus (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | Minus a b =>
    exact bvSound_bin .minus (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | Times a b =>
    exact bvSound_bin .times (bvTy_sound hΓ a) (bvTy_sound hΓ b) (by simp only [BvBin.e, bvTy])
  | Division a b =>
    intro t ht v hv
    obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Division) (g := arith_div) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) hv
    exact bvIs_div (bvTy_sound hΓ a t (by simpa only [bvTy] using ht) va ha) (.inl hv)
  | Remainder a b =>
    intro t ht v hv
    obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Remainder) (g := arith_rem) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) hv
    exact bvIs_div (bvTy_sound hΓ a t (by simpa only [bvTy] using ht) va ha) (.inr (.inl hv))
  | Modulo a b =>
    intro t ht v hv
    obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Modulo) (g := arith_mod) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) hv
    exact bvIs_div (bvTy_sound hΓ a t (by simpa only [bvTy] using ht) va ha) (.inr (.inr hv))
  | BVSignedToUnsigned a =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next w hw =>
      cases ht
      simp only [fevalA] at hv
      split at hv
      · next va ha =>
        obtain ⟨x, rfl, hx⟩ := bvTy_sound hΓ a _ hw va ha
        cases hv
        exact ⟨x, rfl, hx⟩
      · cases hv
      · cases hv
    · cases ht
  | BVUnsignedToSigned a =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next w hw =>
      cases ht
      simp only [fevalA] at hv
      split at hv
      · next va ha =>
        obtain ⟨x, rfl, hx⟩ := bvTy_sound hΓ a _ hw va ha
        cases hv
        exact ⟨x, rfl, hx⟩
      · cases hv
      · cases hv
    · cases ht
  | IfExpr c a b =>
    intro t ht v hv
    simp only [bvTy] at ht
    split at ht
    · next he =>
      simp only [fevalA] at hv
      repeat' split at hv
      all_goals first
        | cases hv
        | exact bvTy_sound hΓ a t ht v hv
        | exact bvTy_sound hΓ b t (he ▸ ht) v hv
    · cases ht
  | Assume c a =>
    intro t ht v hv
    simp only [bvTy] at ht
    simp only [fevalA] at hv
    repeat' split at hv
    all_goals first
      | cases hv
      | exact bvTy_sound hΓ a t ht v hv
  | _ => intro t ht; cases ht
end

local macro "signed_res" h:ident : tactic => `(tactic| (
  repeat' (first | split at $h:ident | (dsimp only at $h:ident))
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; exact ⟨_, _, rfl⟩)
    | skip))

/-- A conditional of signed views is the signed view of the conditional. -/
theorem ite_signed {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {c a b : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.IfExpr c (.BVUnsignedToSigned a) (.BVUnsignedToSigned b)) =
      .Ok v) :
    fevalA Am G O Q fuel env (.BVUnsignedToSigned (.IfExpr c a b)) = .Ok v := by
  simp only [fevalA] at h ⊢
  generalize feval_boolA Am G O Q fuel env c = rc at h ⊢
  cases rc with
  | Ok bc =>
    cases bc
    · simp only [Bool.false_eq_true, dite_false] at h ⊢
      exact h
    · simp only [dite_true] at h ⊢
      exact h
  | Stuck => cases h
  | OutOfFuel => cases h

/-- What `signedOut` says of an expression: its values are signed bit-vectors. -/
theorem signedOut_val {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hs : signedOut e = true) (h : fevalA Am G O Q fuel env e = .Ok v) : ∃ w x, v = .BVV true w x := by
  unfold signedOut at hs
  split at hs
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Division) (g := arith_div) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_div] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Remainder) (g := arith_rem) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_rem] at hv; signed_res hv
  · obtain ⟨va, vb, ha, _, hv⟩ := eval_bin_inv (F := .Modulo) (g := arith_mod) (fun a b => by
      simp only [fevalA]
      generalize fevalA Am G O Q fuel env a = ra
      generalize fevalA Am G O Q fuel env b = rb
      cases ra <;> cases rb <;> rfl) h
    obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
    simp only [arith_mod] at hv; signed_res hv
  · rename_i a u
    have h' := h
    rw [show Expr.BVWideningCast (.BVUnsignedToSigned a) u = (BvUn.wide u).e (.BVUnsignedToSigned a)
      from rfl, feval_un] at h'
    split at h'
    · next va ha =>
      obtain ⟨w, x, rfl, _⟩ := toSigned_inv ha
      simp only [BvUn.f, bv_cast, bv] at h'
      cases h'
      exact ⟨_, _, rfl⟩
    · cases h'
    · cases h'
  · cases hs

/-- What `widthE` says of an expression: the width of its values. -/
theorem widthE_val {Am : Asm} {Q : Program} : ∀ {fuel : Int} {env : Env} {e : Expr} {u : Int} {s : Bool}
    {w x : Int}, widthE e = some u → fevalA Am G O Q fuel env e = .Ok (.BVV s w x) → w = u
  | fuel, env, .BVLiteral _ _ _, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    simp only [fevalA] at h
    cases h; exact hw
  | fuel, env, .BVWideningCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVWideningCast a v = (BvUn.wide v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVNarrowingCast a v, u, s, w, x, hw, h => by
    simp only [widthE, Option.some.injEq] at hw
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at h
    split at h
    · simp only [BvUn.f, bv_cast, bv] at h
      split at h
      · cases h; exact hw
      · cases h
    · cases h
    · cases h
  | fuel, env, .BVSignedToUnsigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toUnsigned_inv h
    cases he
    exact widthE_val hw ha
  | fuel, env, .BVUnsignedToSigned a, u, s, w, x, hw, h => by
    simp only [widthE] at hw
    obtain ⟨_, _, he, ha⟩ := toSigned_inv h
    cases he
    exact widthE_val hw ha

theorem pow2_dvd : ∀ (k : Nat) (v w : Int), (w - v).toNat = k → v ≤ w → pow2 v ∣ pow2 w
  | 0, v, w, hk, hvw => by
    have : w = v := by omega
    subst this; exact Int.dvd_refl _
  | k + 1, v, w, hk, hvw => by
    by_cases hw : w ≤ 0
    · have h1 : pow2 w = 1 := by rw [pow2]; simp [hw]
      have h2 : pow2 v = 1 := by rw [pow2]; simp [show v ≤ 0 by omega]
      exact h1 ▸ h2 ▸ Int.dvd_refl 1
    · have h1 : pow2 w = 2 * pow2 (w - 1) := by rw [pow2]; simp [hw]
      rw [h1]
      exact Int.dvd_trans (pow2_dvd k v (w - 1) (by omega) (by omega)) (Int.dvd_mul_left _ _)

/-- The low bits of a signed bit-vector are those of its unsigned view. -/
theorem twos_low {w v x : Int} (hvw : v ≤ w) : twos w x % pow2 v = x % pow2 v := by
  unfold twos
  split
  · obtain ⟨c, hc⟩ := pow2_dvd _ v w rfl hvw
    rw [hc, Int.sub_mul_emod_self_left]
  · rfl

/-- A value of a kind of primitive values is lowered to itself. -/
theorem vk_self {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {k : LK} {w : Value}
    (hk : Sub k .prim = true) (h : Has T Cd k w) : VK K C k w w CT := by
  cases h <;> simp only [Sub, Bool.false_eq_true] at hk
  case prim h => exact ⟨h, rfl⟩
  case real h => exact ⟨⟨_, _, rfl, h⟩, rfl⟩
  case bv h | str h => exact ⟨⟨_, rfl, h⟩, rfl⟩
  all_goals exact ⟨⟨_, rfl⟩, rfl⟩

/-- A variable that isn't free in an expression doesn't change its value. -/
theorem fevalA_bind_off {A : Asm} (hA : Inox.FLocal.ALocal A) {z : Id} {e : Expr}
    (h : occurs_free z e = false) (tys : List TypeBinding) (l : List Binding) (w : Value) (n : Int) :
    fevalA A G O P n (.Env tys (.Binding z w :: l)) e = fevalA A G O P n (.Env tys l) e := by
  refine (Inox.FLocal.flocal_all hA _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq]
  simp only [Inox.Local.tr, h, Bool.false_eq_true, false_and, ite_false]
  refine Inox.Local.tr_seen l fun y hy => ?_
  have hne : y ≠ z := by intro e; subst e; rw [h] at hy; cases hy
  simp [hne, mem_id]

theorem feval_bind_off {z : Id} {e : Expr} (h : occurs_free z e = false) (tys : List TypeBinding)
    (l : List Binding) (w : Value) (n : Int) :
    feval G O P n (.Env tys (.Binding z w :: l)) e = feval G O P n (.Env tys l) e :=
  fevalA_bind_off Inox.FLocal.asmC_local h tys l w n

/-- Binding a parameter of the input to a value of its kind and the parameter of the query to
the value it is lowered to keeps the variables of `Γ` related. -/
theorem envOk_forallV {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {u u' : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) (hk : Has T Cd k u)
    (hv : VK K C k u u' CT) :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x u :: vars))
      (.Env tys' (.Binding x' u' :: vars')) CT := by
  intro z y k' hz
  unfold forallCtx at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨u, by simp [env_vars, lookup_var], hk, u', hv,
      fun _ _ => by simp [fevalA, env_vars, lookup_var]⟩
  · simp only [hzx, ite_false] at hz
    split at hz
    · next a k0 hΓz =>
      split at hz
      · cases hz
      · next hf =>
        cases hz
        obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
        exact ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf' => by
          rw [feval_bind_off (Bool.eq_false_iff.mpr hf)]; exact h4 f hf'⟩
    · cases hz

/-- The variables of `Γ` in the body of a quantifier, where its parameter is the value `w` of
its kind. -/
theorem envOk_forall {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {w : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) (hk : Has T Cd k w)
    (hpl : Sub k .prim = true) :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x w :: vars))
      (.Env tys' (.Binding x' w :: vars')) CT :=
  envOk_forallV h hk (vk_self hpl hk)

theorem instance_one {Am : Asm} {Q : Program} {fuel : Int} {tys : List TypeBinding} {vars : List Binding}
    {x : Id} {T : Ty} {w : Value} {b : Expr} :
    finstanceA Am G O Q fuel (.Env tys vars) [.Param x T] [w] b =
      fevalA Am G O Q fuel (.Env tys (.Binding x w :: vars)) b := by
  simp [finstanceA, param_ids, bind_all, append_env]

theorem pow2_eq_pow (w : Int) : pow2 w = 2 ^ w.toNat := by
  by_cases hw : 0 ≤ w
  · exact pow2_pow_eq hw
  · rw [pow2, dite_eq_left (by omega), Int.toNat_of_nonpos (by omega)]; rfl

theorem valid_chars_mem : ∀ {cs : List Int}, valid_chars cs = true →
    ∀ c ∈ cs, 0 ≤ c ∧ c < 196608
  | c :: cs, h, d, hd => by
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · exact valid_chars_mem h.2 d hd

/-- The value `w` is of the type `T`, of `keptTy`. -/
def primOf (T : Ty) (w : Value) : Bool := keptTy T && prim_has_type w T

theorem primOf_iff {T : Ty} {w : Value} :
    primOf T w = true ↔ keptTy T = true ∧ prim_has_type w T = true := by
  simp [primOf]

/-- The typing of a value at a type of `keptTy` asks nothing, and is `prim_has_type`. -/
theorem rhs_kept (qa : Question → Bool) {O : Oracle} {Q : Program} {E : Env} {v : Value} {T : Ty}
    (h : keptTy T = true) : O.rhsWith qa (.has_type Q E v T) = prim_has_type v T := by
  cases T <;> simp [keptTy] at h <;> simp only [Oracle.rhsWith]

theorem kept_wf {Q : Program} {E : Env} {v : Value} {T : Ty} (h : keptTy T = true) :
    O.WF (.has_type Q E v T) :=
  Oracle.WF.intro fun qa _ => by rw [rhs_kept qa h, rhs_kept _ h]

theorem has_type_kept (hO : O.Sound) {Q : Program} {E : Env} {v : Value} {T : Ty}
    (h : keptTy T = true) : O.has_type Q E v T = primOf T v := by
  rw [primOf, h, Bool.true_and]
  exact hO.det (Oracle.Det.leaf (O := O) (q := .has_type Q E v T) fun qa _ => rhs_kept qa h)

theorem has_primOf {K : Id → List Ty → Option (Id × List LK)} {T : Ty} {k : LK} {w : Value}
    (hT : keptTy T = true ∧ k = primK T)
    (h : primOf T w = true) : Has K Cd k w ∧ IsPrim w = true := by
  obtain ⟨hT, rfl⟩ := hT
  have h := (primOf_iff.mp h).2
  cases T <;> simp [keptTy] at hT <;> cases w <;> simp [prim_has_type] at h
  case IntegerType => exact ⟨.int _, rfl⟩
  case BooleanType => exact ⟨.bool _, rfl⟩
  case RealType => exact ⟨.real h, rfl⟩
  case StringType => exact ⟨.str (valid_chars_mem h), rfl⟩
  case BVType =>
    obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := h
    split at hT <;> simp_all
    exact ⟨.bv ⟨hT, h0, by rwa [← pow2_eq_pow]⟩, rfl⟩

/-- The values of the parameters of a quantifier over the integers or the Booleans, which don't
depend on the program or the types. -/
theorem pht_one (hO : O.Sound) {Q : Program} {env : Env} {x : Id} {T : Ty} {k : LK}
    (hT : keptTy T = true ∧ k = primK T) (vs : List Value) :
    O.params_have_types Q env vs [.Param x T] = true ↔ ∃ w, vs = [w] ∧ primOf T w = true := by
  have hw : ∀ w, O.WF (.has_type Q env w T) := by
    intro w; exact kept_wf hT.1
  match vs with
  | [] => rw [hO.params_have_types _ _ _ _ (by wf_leaf)]; simp
  | w :: rest =>
    have hw' : O.WF (.params_have_types Q env (w :: rest) [.Param x T]) :=
      wf_params_cons (hO.det_answer (hw w)) fun _ => by cases rest <;> wf_leaf
    rw [hO.params_have_types _ _ _ _ hw']
    cases rest with
    | cons _ _ => simp (disch := wf_leaf) [hO.params_have_types]
    | nil =>
      simp (disch := wf_leaf) only [hO.params_have_types, Bool.and_true, List.cons.injEq,
        and_true, exists_eq_left']
      rw [has_type_kept hO hT.1]

/-- The values `vs` of the parameters `ps`, of types of `keptTy`. -/
def PrimVs : List Param → List Value → Prop
  | [], [] => True
  | .Param _ T :: ps, w :: vs => primOf T w = true ∧ PrimVs ps vs
  | _, _ => False

theorem PrimPs.right {Θ Θ' : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    PrimPs Θ ps ps' ks → PrimPs Θ' ps' ps' ks
  | [], [], [], _ => trivial
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, ⟨_, hT, h⟩ => ⟨.inl rfl, hT, PrimPs.right h⟩

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {a y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv a = some (.TypeBinding y u uenv) →
    sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding y0 u0 e0 :: rest, a, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size h
      simp only [List.cons.sizeOf_spec]
      omega

/-- A value is of a type that is one of `keptTy` where the type environment `tenv` resolves it, as
it is of that type. -/
theorem has_type_resolve (hO : O.Sound) {Q : Program} {T' : Ty}
    (hT' : keptTy T' = true) (tenv : List TypeBinding) (u : Ty)
    (vars : List Binding) (w : Value) (h : O.resolve tenv u = T') :
    O.WF (.has_type Q (.Env tenv vars) w u) ∧
      O.has_type Q (.Env tenv vars) w u = primOf T' w := by
  rw [hO.resolve] at h
  cases u with
  | IntegerType | BooleanType | RealType | StringType | BVType =>
    subst h
    exact ⟨kept_wf hT', has_type_kept hO hT'⟩
  | TypeParameter a =>
    simp only at h
    split at h
    · next y u' uenv hl =>
      have hsz := lookup_type_size hl
      have ih := has_type_resolve (Q := Q) hO hT' uenv u' [] w h
      have hw : O.WF (.has_type Q (.Env tenv vars) w (.TypeParameter a)) :=
        let ⟨β, d⟩ := ih.1
        ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa (env := .Env tenv vars) hl⟩
      refine ⟨hw, ?_⟩
      rw [hO.has_type _ _ _ _ hw]
      simp only [env_types, hl]
      exact ih.2
    · subst h; simp [keptTy] at hT'
  | _ => subst h; simp [keptTy] at hT'
termination_by sizeOf tenv
decreasing_by assumption

/-- A value is of the type of a parameter of a quantifier of the input as it is of the type of
the parameter of the quantifier of the query. -/
theorem has_type_param (hO : O.Sound) {Q : Program} {Θ : List (Id × Ty)} {env : Env}
    (hty : TyOk O Θ env) {T T' : Ty}
    (hT : T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T')
    (hT' : keptTy T' = true) (w : Value) :
    O.WF (.has_type Q env w T) ∧ O.has_type Q env w T = primOf T' w := by
  cases env with
  | Env tenv vars =>
  rcases hT with rfl | ⟨a, rfl, ha⟩
  · exact has_type_resolve hO hT' tenv T' vars w (by
      rw [hO.resolve]; cases T' <;> simp [keptTy] at hT' <;> rfl)
  · exact has_type_resolve hO hT' tenv _ vars w (hty a T' ha)

/-- The typing of the values of the parameters of a quantifier over the integers and the
Booleans has an answer, and they are of the types of the parameters of the quantifier of the
query. -/
theorem pht_prims (hO : O.Sound) {Q : Program} {Θ : List (Id × Ty)} :
    ∀ {ps ps' : List Param} {ks : List LK}, PrimPs Θ ps ps' ks → ∀ (env : Env),
      TyOk O Θ env → ∀ (vs : List Value),
      O.WF (.params_have_types Q env vs ps) ∧
        (O.params_have_types Q env vs ps = true ↔ PrimVs ps' vs)
  | [], [], [], _, env, _, vs => by
    have hw : O.WF (.params_have_types Q env vs []) := by cases vs <;> wf_leaf
    refine ⟨hw, ?_⟩
    rw [hO.params_have_types _ _ _ _ hw]
    cases vs <;> simp [PrimVs]
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, ⟨hT, hk, h⟩, env, hty, vs => by
    have hT' := hk.1
    match vs with
    | [] =>
      have hw : O.WF (.params_have_types Q env [] (.Param x T :: ps)) := by wf_leaf
      refine ⟨hw, ?_⟩
      rw [hO.params_have_types _ _ _ _ hw]
      simp [PrimVs]
    | w :: rest =>
      obtain ⟨hwt, het⟩ := has_type_param hO (Q := Q) hty hT hT' w
      have ih := pht_prims (Q := Q) hO h (env_bind env x w)
        (tyOk_types hty (by cases env; rfl)) rest
      have hw : O.WF (.params_have_types Q env (w :: rest) (.Param x T :: ps)) :=
        wf_params_cons (hO.det_answer hwt) fun _ => ih.1
      refine ⟨hw, ?_⟩
      rw [hO.params_have_types _ _ _ _ hw]
      simp only [PrimVs]
      rw [Bool.and_eq_true, ih.2]
      rw [het]

theorem bind_all_prims {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    PrimPs Θ ps ps' ks → ∀ {vs : List Value}, PrimVs ps' vs →
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs
  | [], [], [], _, [], _ => ⟨[], rfl⟩
  | .Param x _ :: ps, .Param _ _ :: _, _ :: _, ⟨_, _, hp⟩, w :: vs, ⟨_, h⟩ => by
    obtain ⟨bs, hbs⟩ := bind_all_prims hp h
    refine ⟨.Binding x w :: bs, ?_⟩
    simp only [param_ids, bind_all, hbs]

/-- The variables of `Γ` in the body of a quantifier over the integers and the Booleans, where
its parameters are the values `vs`. -/
theorem envOk_foralls {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) :
    ∀ {Θ : List (Id × Ty)} {ps ps' : List Param} {ks : List LK}, PrimPs Θ ps ps' ks →
      ∀ {vs : List Value} {bs bs' : List Binding}, PrimVs ps' vs →
      bind_all (param_ids ps) vs = .Ok bs →
      bind_all (param_ids ps') vs = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) CT
  | _, [], [], [], _, [], bs, bs', _, h1, h2 => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact h
  | _, .Param x Tx :: ps, .Param x' _ :: ps', k :: ks, ⟨_, hT, hp⟩, w :: vs, bs, bs', ⟨hw, hv⟩,
      h1, h2 => by
    simp only [param_ids, bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact envOk_forall (envOk_foralls h hp hv hb0 hb0')
          (has_primOf (K := T) (Cd := Cd) hT hw).1
          (hT.2 ▸ primK_sub _)
      · cases h2
      · cases h2
    · cases h1
    · cases h1

/-- The values `us` of the parameters of a quantifier of the input and those, `us'`, of the
parameters of the quantifier of the query, of the kinds `ks`: each is of its kind and related to
the other. -/
def DataVs (K : CMap) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (C : Codes) (CT : DCodes) : List LK → List Value → List Value → Prop
  | [], [], [] => True
  | k :: ks, u :: us, u' :: us' => Has T Cd k u ∧ VK K C k u u' CT ∧ DataVs K T Cd C CT ks us us'
  | _, _, _ => False

/-- The variables of `Γ` in the body of a quantifier, where its parameters are the values `us` in
the input and `us'` in the query. -/
theorem envOk_forallsV {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) :
    ∀ {xs xs' : List Id} {ks : List LK} {us us' : List Value} {bs bs' : List Binding},
      DataVs K T Cd C CT ks us us' → bind_all xs us = .Ok bs → bind_all xs' us' = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ xs xs' ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) CT
  | [], [], [], [], [], bs, bs', _, h1, h2 => by
    simp only [bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact h
  | x :: xs, x' :: xs', k :: ks, u :: us, u' :: us', bs, bs', ⟨hk, hv, hvs⟩, h1, h2 => by
    simp only [bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact envOk_forallV (envOk_forallsV h hvs hb0 hb0') hk hv
      · cases h2
      · cases h2
    · cases h1
    · cases h1
  | [], _ :: _, _, [], _ :: _, _, _, hv, _, _ | _ :: _, [], _, _ :: _, [], _, _, hv, _, _ => by
    cases ‹List LK› <;> exact hv.elim
  | [], _, _, _ :: _, _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _ :: _, _, _, [], _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _, [], _, _, _ :: _, _, _, _, _, h2 => by simp [bind_all] at h2
  | _, _ :: _, _, _, [], _, _, _, _, h2 => by simp [bind_all] at h2

/-- The guard `g` of a parameter, if any, has the value `bb` at the value `w` of the parameter. -/
def GuardVal (G : Graph) (O : Oracle) (P : Program) (g : Option Id) (w : Value) (bb : Bool) : Prop :=
  match g with
  | none => bb = true
  | some g => ∃ N : Int, ∀ m, N ≤ m → ∀ tenv, fcall G O P m g [] tenv [w] = .Ok (.BoolV bb)

/-- A guard that the graph answers has the value that it gives. -/
theorem guardVal_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {gg : List Value → Result Value}
    {w : Value} {bb : Bool} (hG : G g = some gg) (h : gg [w] = .Ok (.BoolV bb)) :
    GuardVal G O P (some g) w bb :=
  ⟨1, fun m hm tenv => by rw [fcallA]; simp only [show ¬ m ≤ 0 by omega, dite_false, hG, h]⟩

/-- `GuardVal` of each parameter. -/
def GuardValsP (G : Graph) (O : Oracle) (P : Program) : List (Option Id) → List Value → List Bool → Prop
  | [], [], [] => True
  | g :: gs, w :: ws, bb :: bbs => GuardVal G O P g w bb ∧ GuardValsP G O P gs ws bbs
  | _, _, _ => False


theorem guardVal_det {G : Graph} {O : Oracle} {P : Program} {g : Option Id} {w : Value} {b b' : Bool} (h : GuardVal G O P g w b)
    (h' : GuardVal G O P g w b') : b = b' := by
  cases g with
  | none => exact Eq.trans h (Eq.symm h')
  | some g =>
    obtain ⟨N, h⟩ := h
    obtain ⟨N', h'⟩ := h'
    simpa using (h (max N N') (le_max_left _ _) []).symm.trans (h' _ (le_max_right _ _) [])

theorem guardVals_det {G : Graph} {O : Oracle} {P : Program} : ∀ {gs : List (Option Id)} {ws : List Value} {bs bs' : List Bool},
    GuardValsP G O P gs ws bs → GuardValsP G O P gs ws bs' → bs = bs'
  | [], [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, ⟨h', hs'⟩ => by
    rw [guardVal_det h h', guardVals_det hs hs']

/-- Where no parameter has a guard, each holds. -/
theorem guards_none {G : Graph} {O : Oracle} {P : Program} : ∀ {xs : List Id} {gs : List (Option Id)} {ws : List Value}
    {bs : List Bool}, guardsE xs gs = [] → xs.length = ws.length → GuardValsP G O P gs ws bs → bs.all id = true
  | _, [], [], [], _, _, _ => rfl
  | [], _ :: _, _ :: _, _, _, hl, _ | _ :: _, _, [], _, _, hl, _ => by simp at hl
  | _ :: xs, none :: gs, _ :: ws, b :: bs, h, hl, ⟨hb, hs⟩ => by
    cases (hb : b = true)
    simpa using guards_none (by simpa only [guardsE] using h) (by simpa using hl) hs
  | _ :: _, some _ :: _, _, _, h, _, _ => by simp [guardsE] at h

theorem bind_all_length : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ids.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ids, _ :: vs, _, h => by
    simp only [bind_all] at h
    split at h
    · next h0 => simp only [List.length_cons, bind_all_length h0]
    · cases h
    · cases h

/-- Parameters of different names are bound to their values. -/
theorem lookup_bind_all : ∀ {ids : List Id} {ws : List Value} {bs : List Binding}
    (vars : List Binding), ids.Nodup → bind_all ids ws = .Ok bs →
      List.Forall₂ (fun x w => lookup_var (append_env bs vars) x = .Ok w) ids ws
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | y :: ids, w :: ws, bs, vars, hn, h => by
    simp only [bind_all] at h
    split at h
    · next bs0 hb0 =>
      cases h
      obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
      refine .cons (by simp [append_env, lookup_var]) ?_
      have ih := lookup_bind_all vars hn' hb0
      have hm : ∀ x ∈ ids, y ≠ x := fun x hx e => hy (e ▸ hx)
      clear hb0 hy hn hn'
      induction ih with
      | nil => exact .nil
      | cons h1 _ ih =>
        exact .cons (by simp [append_env, lookup_var, (hm _ List.mem_cons_self).symm, h1])
          (ih fun x hx => hm x (List.mem_cons_of_mem _ hx))
    · cases h
    · cases h


/-- The value of the call of a symbol of the graph at a variable. -/
theorem call_var_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {sym w : Id} {gs : List Value → Result Value} {v : Value} (hG : G sym = some gs) (hm : 0 < m)
    (hw : lookup_var (env_vars env) w = .Ok v) :
    fevalA A G O P m env (.FunctionInvocation sym [] [.Variable w]) = gs [v] := by
  rw [fevalA]
  simp only [feval_listA, fevalA, hw]
  rw [fcallA]
  simp only [show ¬ m ≤ 0 by omega, dite_false, hG]


/-- The conjunction of guards, as the query has it, has the value of their conjunction. -/
theorem andOfE_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {gs : List Expr} {c : Bool} (hne : gs ≠ [])
    (h : feval_andA A G O P f env gs = .Ok (.BoolV c)) :
    feval_boolA A G O P f env (andOfE gs) = .Ok c := by
  match gs, hne with
  | [g], _ =>
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        simp [feval_andA] at h
        simp only [andOfE, hb, h]
      · next hbt =>
        simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
        subst h
        simp only [Bool.not_eq_true] at hbt
        simp only [andOfE, hb, hbt]
    · cases h
    · cases h
  | g1 :: g2 :: gs, _ =>
    simp only [andOfE, feval_boolA, fevalA, h]


/-- The conjunction of the guards of the parameters is `true` where each of them is. -/
theorem guardsE_eval {G : Graph} {O : Oracle} {P : Program} :
    ∀ {xs : List Id} {gs : List (Option Id)} {ws : List Value} {bbs : List Bool},
      GuardValsP G O P gs ws bbs → ∃ N : Int, 0 < N ∧ ∀ m, N ≤ m → ∀ env : Env,
        List.Forall₂ (fun x w => lookup_var (env_vars env) x = .Ok w) xs ws →
        feval_andA (asmC G O P) G O P m env (guardsE xs gs) = .Ok (.BoolV (bbs.all id))
  | [], [], [], [], _ => ⟨1, by omega, fun _ _ _ _ => by simp [guardsE, feval_andA]⟩
  | x :: xs, g :: gs, w :: ws, bb :: bbs, ⟨hg, hgs⟩ => by
    obtain ⟨N, hN, ih⟩ := guardsE_eval (xs := xs) hgs
    cases g with
    | none =>
      cases (hg : bb = true)
      refine ⟨N, hN, fun m hm env hl => ?_⟩
      cases hl with
      | cons _ hl => simp only [guardsE, ih m hm env hl, List.all_cons, id_eq, Bool.true_and]
    | some g =>
      obtain ⟨M, hg⟩ := hg
      refine ⟨max N M, by omega, fun m hm env hl => ?_⟩
      cases hl with
      | cons hx hl =>
        have hc : fevalA (asmC G O P) G O P m env (.FunctionInvocation g [] [.Variable x]) =
            .Ok (.BoolV bb) := by
          rw [fevalA]
          simpa only [feval_listA, fevalA, hx] using hg m (by omega) _
        rw [guardsE, feval_andA]
        cases bb <;> simp [feval_boolA, hc, ih m (by omega) env hl]
  | [], _ :: _, _, bbs, h => by
    exact ⟨1, by omega, fun _ _ _ hl => by cases hl; cases bbs <;> exact h.elim⟩
  | _ :: _, [], _, bbs, h => by
    exact ⟨1, by omega, fun _ _ _ hl => by cases hl; cases bbs <;> exact h.elim⟩

/-- The body of a quantifier under guards that aren't all `true` is `true`. -/
theorem underGuards_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV false)) :
    fevalA A G O P m env (underGuards gs b) = .Ok (.BoolV true) := by
  unfold underGuards
  split
  · next hg => rw [List.isEmpty_iff.mp hg] at h; simp [feval_andA] at h
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; rfl

/-- The body of a quantifier under guards that are `true` gets stuck where the body alone does. -/
theorem underGuards_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hb : fevalA A G O P m env b = .Stuck) : fevalA A G O P m env (underGuards gs b) = .Stuck := by
  unfold underGuards
  split
  · exact hb
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; simp [feval_boolA, hb]

/-- The body of a quantifier under guards that are `true` is `true` where the body alone is. -/
theorem underGuards_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hb : fevalA A G O P m env b = .Ok (.BoolV true)) :
    fevalA A G O P m env (underGuards gs b) = .Ok (.BoolV true) := by
  unfold underGuards
  split
  · exact hb
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; simp [feval_boolA, hb]


/-- What the guards `gs` guard has its truth where they hold: that of a proposition, or of a Boolean. -/
theorem quantBody_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {p c : Bool}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hp : p = true → ftruthA A G O P m env b = .Ok c)
    (hb : p = false → fevalA A G O P m env b = .Ok (.BoolV c)) :
    ftruthA A G O P m env (quantBody p gs b) = .Ok c := by
  unfold quantBody
  split
  · cases p
    · exact Inox.FMono.ftruth_of_bool (hb rfl)
    · exact hp rfl
  next hg =>
  have ha := andOfE_eval (by simpa using hg) h
  split
  · next hq =>
    rw [ftruthA, Inox.FMono.ftruth_of_bool (eval_bool_ok ha)]
    simp [hp hq]
  · next hq =>
    refine Inox.FMono.ftruth_of_bool ?_
    rw [fevalA, ha]
    simp [feval_boolA, hb (by simpa using hq)]

/-- What the guards `gs` guard is true where one of them fails. -/
theorem quantBody_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {p : Bool}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV false)) :
    ftruthA A G O P m env (quantBody p gs b) = .Ok true := by
  unfold quantBody
  split
  · next hg => rw [List.isEmpty_iff.mp hg] at h; simp [feval_andA] at h
  next hg =>
  have ha := andOfE_eval (by simpa using hg) h
  split
  · rw [ftruthA, Inox.FMono.ftruth_of_bool (eval_bool_ok ha)]
    simp
  · refine Inox.FMono.ftruth_of_bool ?_
    rw [fevalA, ha]
    simp

/-- What the guards `gs` guard gets stuck where it does and they hold, unless it is a proposition. -/
theorem quantBody_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hb : fevalA A G O P m env b = .Stuck) :
    fevalA A G O P m env (quantBody false gs b) = .Stuck := by
  unfold quantBody
  split
  · exact hb
  next hg =>
  rw [ite_eq_right Bool.false_ne_true, fevalA, andOfE_eval (by simpa using hg) h]
  simp [feval_boolA, hb]

/-- The types that `LSig.qtys` pairs, `T` of the input and `T'` of the query, have the same values, up to
the lowering at the kind of the pair, among those that the guard `g` of the pair holds of: it says of each
value of `T'` whether it is lowered from one of `T`, and each value of `T`
is lowered to one of `T'` that it holds of. A quantifier over the one then says what one over the other,
whose body the guard guards, does. -/
def QTysOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) :
    Prop :=
  ∀ T T' k g, S.qtys T = some (T', k, g) →
    (∀ E' w, O.WFC (.has_type P E' w T')) ∧
    ∀ E T0, O.resolve (env_types E) T0 = T →
      (∀ E' w, O.has_type P E' w T' = true → ∃ bb, GuardVal G O P g w bb ∧
        (bb = true → ∃ u, O.has_type Ps E u T0 = true ∧ Has S.kinds Cd k u ∧ VK S.cmap C k u w CT)) ∧
      ∀ u, O.has_type Ps E u T0 = true → ∃ w, (∀ E', O.has_type P E' w T' = true) ∧
        GuardVal G O P g w true ∧ Has S.kinds Cd k u ∧ VK S.cmap C k u w CT

theorem qtysOk_none {S : LSig} (h : ∀ T, S.qtys T = none) : QTysOk G O Ps P S C Cd CT :=
  fun T _ _ _ hq => by rw [h T] at hq; cases hq

/-- The first value of the parameters is of the type of the first parameter, and the others of theirs. -/
theorem params_cons_inv (hO : O.Sound) (hA : O.Answered) {Q : Program} {env : Env} {v : Value}
    {rest : List Value} {x : Id} {T : Ty} {ps : List Param}
    (h : O.params_have_types Q env (v :: rest) (.Param x T :: ps) = true) :
    O.has_type Q env v T = true ∧ O.params_have_types Q (env_bind env x v) rest ps = true := by
  rw [(hA.so hO).params_have_types _ _ _ _
    (hA.wf (q := .params_have_types Q env (v :: rest) (.Param x T :: ps)) h)] at h
  simpa using h

/-- The typing of the value of a parameter of a quantifier of the query is determined. -/
theorem wfc_quantPs {S : LSig} (hO : O.Sound) (hA : O.Answered) (hQ : QTysOk G O Ps P S C Cd CT)
    {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      QuantPs S.qtys Θ ps ps' ks gs →
      ∀ (E' : Env) (ws : List Value), O.WFC (.params_have_types P E' ws ps')
  | [], [], [], [], _, E', ws => hA.wfc (show O.WF (.params_have_types P E' ws []) by cases ws <;> wf_leaf)
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _, E', [] =>
    hA.wfc (show O.WF (.params_have_types P E' [] _) by wf_leaf)
  | .Param _ T :: ps, .Param x' T' :: ps', k :: ks, g :: gs, ⟨hT, h⟩, E', w :: ws => by
    refine hA.wfc_params_cons ?_ (wfc_quantPs hO hA hQ h _ ws)
    rcases hT with ⟨-, hk, -⟩ | ⟨-, hq⟩
    · exact hA.wfc (kept_wf hk)
    · exact (hQ _ _ _ _ hq).1 E' w

/-- The guards of the parameters of a quantifier of the query say of values of these whether they are what
values of the parameters of that of the input are lowered to. -/
theorem quantPs_up {S : LSig} (hO : O.Sound) (hA : O.Answered) (hQ : QTysOk G O Ps P S C Cd CT)
    {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      QuantPs S.qtys Θ ps ps' ks gs →
      ∀ (E E' : Env) (ws : List Value), TyOk O Θ E → O.params_have_types P E' ws ps' = true →
        ∃ bbs, GuardValsP G O P gs ws bbs ∧ (bbs.all id = true →
          ∃ us, O.params_have_types Ps E us ps = true ∧ DataVs S.cmap S.kinds Cd C CT ks us ws)
  | [], [], [], [], _, E, E', ws, _, h => by
    rw [hO.params_have_types _ _ _ _ (by cases ws <;> wf_leaf)] at h
    cases ws with
    | cons _ _ => simp at h
    | nil => exact ⟨[], trivial, fun _ => ⟨[], by rw [hO.params_have_types _ _ _ _ (by wf_leaf)], trivial⟩⟩
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _, E, E', [], _, h => by
    rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h; simp at h
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, g :: gs, ⟨hT, hr⟩, E, E', w :: ws, hty, h => by
    obtain ⟨h1, h2⟩ := params_cons_inv hO hA h
    obtain ⟨bb, hg, hu⟩ : ∃ bb, GuardVal G O P g w bb ∧ (bb = true →
        ∃ u, O.has_type Ps E u T = true ∧ Has S.kinds Cd k u ∧ VK S.cmap C k u w CT) := by
      rcases hT with ⟨hT, hk, rfl, rfl⟩ | ⟨hb, hq⟩
      · rw [has_type_kept hO hk] at h1
        exact ⟨true, rfl, fun _ => ⟨w, (has_type_param hO hty hT hk w).2.trans h1,
          (has_primOf ⟨hk, rfl⟩ h1).1,
          vk_self (primK_sub _) (has_primOf (K := S.kinds) (Cd := Cd) ⟨hk, rfl⟩ h1).1⟩⟩
      · exact ((hQ _ _ _ _ hq).2 E T (resolve_tyAt hO hty hb)).1 E' w h1
    obtain ⟨bbs, hgs, hus⟩ := quantPs_up hO hA hQ hr (env_bind E x (.IntV 0)) (env_bind E' x' w) ws
      (tyOk_types hty (by cases E; rfl)) h2
    refine ⟨bb :: bbs, ⟨hg, hgs⟩, fun hall => ?_⟩
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    obtain ⟨u, hu, hk, hv⟩ := hu hall.1
    obtain ⟨bbs', hgs', hus⟩ := quantPs_up hO hA hQ hr (env_bind E x u) (env_bind E' x' w) ws
      (tyOk_types hty (by cases E; rfl)) h2
    obtain ⟨us, hus, hvs⟩ := hus (guardVals_det hgs' hgs ▸ hall.2)
    exact ⟨u :: us, hA.params_cons_up hO hu hus, hk, hv, hvs⟩

/-- Values of the parameters of a quantifier of the input are lowered to values of the parameters of that of
the query, which the guards of these hold of. -/
theorem quantPs_down {S : LSig} (hO : O.Sound) (hA : O.Answered) (hQ : QTysOk G O Ps P S C Cd CT)
    {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      QuantPs S.qtys Θ ps ps' ks gs →
      ∀ (E : Env) (us : List Value), TyOk O Θ E → O.params_have_types Ps E us ps = true →
        ∃ ws bbs, (∀ E', O.params_have_types P E' ws ps' = true) ∧
          GuardValsP G O P gs ws bbs ∧ bbs.all id = true ∧ DataVs S.cmap S.kinds Cd C CT ks us ws
  | [], [], [], [], _, E, us, _, h => by
    rw [hO.params_have_types _ _ _ _ (by cases us <;> wf_leaf)] at h
    cases us with
    | cons _ _ => simp at h
    | nil =>
      exact ⟨[], [], fun E' => by rw [hO.params_have_types _ _ _ _ (by wf_leaf)], trivial, rfl, trivial⟩
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _, E, [], _, h => by
    rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h; simp at h
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, g :: gs, ⟨hT, hr⟩, E, u :: us, hty, h => by
    obtain ⟨h1, h2⟩ := params_cons_inv hO hA h
    obtain ⟨w, hw, hg, hk, hv⟩ : ∃ w, (∀ E', O.has_type P E' w T' = true) ∧ GuardVal G O P g w true ∧
        Has S.kinds Cd k u ∧ VK S.cmap C k u w CT := by
      rcases hT with ⟨hT, hk, rfl, rfl⟩ | ⟨hb, hq⟩
      · rw [(has_type_param hO hty hT hk u).2] at h1
        exact ⟨u, fun E' => (has_type_kept hO hk).trans h1, rfl, (has_primOf ⟨hk, rfl⟩ h1).1,
          vk_self (primK_sub _) (has_primOf (K := S.kinds) (Cd := Cd) ⟨hk, rfl⟩ h1).1⟩
      · exact ((hQ _ _ _ _ hq).2 E T (resolve_tyAt hO hty hb)).2 u h1
    obtain ⟨ws, bbs, hws, hgs, hall, hvs⟩ := quantPs_down hO hA hQ hr (env_bind E x u) us
      (tyOk_types hty (by cases E; rfl)) h2
    exact ⟨w :: ws, true :: bbs, fun E' => hA.params_cons_up hO (hw E') (hws _), ⟨hg, hgs⟩,
      by simpa using hall, hk, hv, hvs⟩

/-- Values of the parameters of a quantifier can be bound to their names. -/
theorem bind_quantPs {Θ : List (Id × Ty)} {qt : Ty → Option (Ty × LK × Option Id)} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} : ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      QuantPs qt Θ ps ps' ks gs → ∀ {us ws : List Value}, DataVs K T Cd C CT ks us ws →
        (∃ bs, bind_all (param_ids ps) us = .Ok bs) ∧ ∃ bs, bind_all (param_ids ps') ws = .Ok bs
  | [], [], [], [], _, [], [], _ => ⟨⟨[], rfl⟩, [], rfl⟩
  | .Param x _ :: ps, .Param x' _ :: ps', _ :: _, _ :: _, ⟨_, h⟩, u :: us, w :: ws, ⟨_, _, hv⟩ => by
    obtain ⟨⟨bs, h1⟩, bs', h2⟩ := bind_quantPs h hv
    exact ⟨⟨.Binding x u :: bs, by simp only [param_ids, bind_all, h1]⟩,
      .Binding x' w :: bs', by simp only [param_ids, bind_all, h2]⟩

/-- The guards of the parameters of a quantifier are `true` where each holds of its value, once these are
bound. -/
theorem guards_bound {ps : List Param} {gs : List (Option Id)} {ws : List Value} {bbs : List Bool}
    (hn : guardsE (param_ids ps) gs = [] ∨ (param_ids ps).Nodup) (hg : GuardValsP G O P gs ws bbs) :
    ∃ N : Int, 0 < N ∧ ∀ m, N ≤ m → ∀ (tys : List TypeBinding) (vars bs : List Binding),
      bind_all (param_ids ps) ws = .Ok bs →
      feval_andA (asmC G O P) G O P m (.Env tys (append_env bs vars)) (guardsE (param_ids ps) gs) =
        .Ok (.BoolV (bbs.all id)) := by
  rcases hn with hn | hn
  · refine ⟨1, by omega, fun m _ tys vars bs hbs => ?_⟩
    rw [hn]
    have : bbs.all id = true := guards_none hn (bind_all_length hbs) hg
    rw [this, feval_andA]
  · obtain ⟨N, h0, h⟩ := guardsE_eval (xs := param_ids ps) hg
    exact ⟨N, h0, fun m hm tys vars bs hbs => h m hm _ (lookup_bind_all vars hn hbs)⟩

theorem feval_list_cons_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a : Expr}
    {es : List Expr} {v : Value} {vs : List Value}
    (h : feval_listA Am G O Q fuel env (a :: es) = .Ok (v :: vs)) :
    fevalA Am G O Q fuel env a = .Ok v ∧ feval_listA Am G O Q fuel env es = .Ok vs := by
  rw [feval_listA] at h
  split at h
  · next w hw =>
    split at h
    · next ws hws => cases h; exact ⟨hw, hws⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- Binding the arguments of a call to the parameters of a refinement of its result gives these
parameters the values of the lowered arguments. -/
theorem bind_ref {Am : Asm} {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {env' : Env} :
    ∀ {xs : List Id} {es' : List Expr} {ks : List LK} {vs vs' : List Value} {bs : List Binding},
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
    (∀ f, B ≤ f → feval_listA Am G O P f env' es' = .Ok vs') → bind_all xs vs = .Ok bs →
    ∀ x e k, (xs.zip (es'.zip ks)).lookup x = some (e, k) → ∃ u u', lookup_var bs x = .Ok u ∧
      (∀ f, B ≤ f → fevalA Am G O P f env' e = .Ok u') ∧ VK K C k u u' CT ∧ Has T Cd k u
  | [], _, _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, x, e, k, h => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hHas, _, _, _, _, _, _, _ => by cases hHas
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, hvr, _, _, _, _, _, _ => by simp [VKs] at hvr
  | p :: ps, a :: es, k0 :: ks, v :: vs, v' :: vs', bs, hHas, hvr, hes, hb, x, e, k, h => by
    cases hHas with
    | tupleCons hv hr =>
      obtain ⟨hvv, hvrs⟩ : VK K C k0 v v' CT ∧ VKs K C ks vs vs' CT := hvr
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        by_cases hxp : x = p
        · subst hxp
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨v, v', by simp [lookup_var], fun f hf => (feval_list_cons_ok (hes f hf)).1,
            hvv, hv⟩
        · have hb : (x == p) = false := by simpa using hxp
          have hx' : (ps.zip (es.zip ks)).lookup x = some (e, k) := by
            simpa only [List.zip_cons_cons, List.lookup, hb] using h
          obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hr hvrs
            (fun f hf => (feval_list_cons_ok (hes f hf)).2) hbs1 x e k hx'
          exact ⟨u, u', by simp [lookup_var, hxp, h1], h2, h3, h4⟩
      · cases hb
      · cases hb

theorem envOk_ref {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {env' : Env} {xs : List Id} {ks : List LK} {es' : List Expr} {r : Id} {k : LK}
    {call : Expr} {vs vs' : List Value} {bs : List Binding} {v v' : Value}
    {tys : List TypeBinding}
    (hHas : Has T Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs K C ks vs vs' CT)
    (hes : ∀ f, B ≤ f → feval_list G O P f env' es' = .Ok vs') (hbs : bind_all xs vs = .Ok bs)
    (hk : Has T Cd k v) (hr : VK K C k v v' CT)
    (hc : ∀ f, B ≤ f → feval G O P f env' call = .Ok v') :
    EnvOk G O P K C T Cd B (refCtx xs ks es' r k call) (.Env tys (.Binding r v :: bs)) env' CT := by
  intro z y k' hz
  unfold refCtx at hz
  split at hz
  · next hzr =>
    subst hzr
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨v, by simp [env_vars, lookup_var], hk, v', hr, hc⟩
  · next hzr =>
    obtain ⟨u, u', h1, h2, h3, h4⟩ := bind_ref hHas hvrs hes hbs z y k' hz
    exact ⟨u, by simp [env_vars, lookup_var, hzr, h1], h4, u', h3, h2⟩

/-! ### Sets and maps -/

/-- The merge of the set `ks` of keys and of the maps `m1` and `m2`, as the semantics merges
them: the keys of `ks` take their values in `m1`, the others in `m2`. -/
def mergeRes (O : Oracle) (P : Program) (fuel : Int) (ks m1 m2 : Value) : Result Value :=
  match m1, m2 with
  | .MapV _ _ xs d1, .MapV kt vt ys d2 =>
    match map_without O P fuel ys (set_elems ks) with
    | .Ok rest => match map_take O P fuel rest (set_elems ks) xs d1 with
      | .Ok zs => .Ok (.MapV kt vt zs d2)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | _, _ => .Stuck

/-- The value `ks` of the lowered program is a set of elements that values of the kind `e` of
the input are lowered to. -/
def SetLow (e : LK) (ks : Value) : Prop :=
  ∃ K C v, VK K C (.mset none e) v ks

/-- The value `m` of the lowered program is a map that a map of the input of keys of the kind `kk`
and values of the kind `w` is lowered to. -/
def MapLow (kk w : LK) (m : Value) : Prop :=
  ∃ K C v, VK K C (.mmap none none kk w) v m

/-- The function `g` of the lowered program evaluates to the merge of its arguments, a set and
two maps of keys of the kind `kk` and values that values of the input are lowered to, with the
fuel `2` or more. -/
def MergeOk (G : Graph) (O : Oracle) (P : Program) (g : Id) (kk : LK) : Prop :=
  ∀ w ks m1 m2 r, kk.key = true → w.key = true → SetLow kk ks → MapLow kk w m1 →
    MapLow kk w m2 →
    ∀ f0, mergeRes O P f0 ks m1 m2 = .Ok r → ∀ fuel, 2 ≤ fuel → ∀ tps tenv,
      fcall G O P fuel g tps tenv [ks, m1, m2] = .Ok r

/-- The function `g` of the lowered program evaluates to the constant map of its argument, with
the fuel `2` or more, whose keys are of the type `A0` where that is known. -/
def ConstOk (G : Graph) (O : Oracle) (P : Program) (g : Id) (A0 : Option Ty := none) : Prop :=
  ∀ v tps tenv, ∃ A B, (∀ K, A0 = some K → A = K) ∧
    ∀ fuel, 2 ≤ fuel → fcall G O P fuel g tps tenv [v] = .Ok (.MapV A B [] v)

/-- The function `g` of the lowered program evaluates to the operation `o` on floating-point
numbers of the bits of its arguments, with the fuel `2` or more. -/
def FpOk (G : Graph) (O : Oracle) (P : Program) (g : Id) (o : FpFn) : Prop :=
  ∀ vs tps tenv fuel, 2 ≤ fuel → fcall G O P fuel g tps tenv vs = o.graph vs

/-- The functions of `S` that merges of maps, constant maps and operations on floating-point
numbers are lowered to calls of evaluate to these. -/
def MapsOk (G : Graph) (O : Oracle) (P : Program) (S : LSig) : Prop :=
  (∀ g kk, S.merges g kk = true → MergeOk G O P g kk) ∧ (∀ g, S.consts g = true → ConstOk G O P g (S.constKey g)) ∧
    (∀ g o, S.fps g = some o → FpOk G O P g o)

/-- A function whose graph is that of an operation on floating-point numbers evaluates to it. -/
theorem fpOk_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {o : FpFn}
    (h : G g = some o.graph) : FpOk G O P g o := by
  intro vs tps tenv fuel hf
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h]

/-- The graph of a function to the constant maps of keys of the type `K` and values of the type
`V`: the constant map of its argument. -/
def constG (K V : Ty) : List Value → Result Value
  | [v] => .Ok (.MapV K V [] v)
  | _ => .Stuck

/-- A function whose graph is `constG` evaluates to the constant map of its argument. -/
theorem constOk_graph {G : Graph} {O : Oracle} {P : Program} {g : Id} {K V : Ty}
    (h : G g = some (constG K V)) {A0 : Option Ty} (hA : ∀ K', A0 = some K' → K = K') :
    ConstOk G O P g A0 := by
  intro v tps tenv
  refine ⟨K, V, hA, fun fuel hf => ?_⟩
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h]
  rfl

/-- A set that is built of elements is a set of the values of these. -/
theorem flat_eval {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env} :
    ∀ (t : Expr) {es : List Expr} {v : Value}, flat t = some es →
      fevalA Am G O Q fuel env t = .Ok v →
      ∃ vs A xs, feval_listA Am G O Q fuel env es = .Ok vs ∧ v = .SetV A xs ∧ SetOf O Q fuel xs vs
  | .FiniteSet es T, es0, v, hf, hv => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    simp only [fevalA] at hv
    split at hv
    · next vs hvs =>
      split at hv
      · next xs hxs =>
        cases hv
        exact ⟨vs, _, xs, hvs, rfl, by simpa using (insert_all_setOf hO hxs).2⟩
      all_goals cases hv
    all_goals cases hv
  | .SetAdd t a, es0, v, hf, hv => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    simp only [fevalA] at hv
    split at hv
    · next sv hsv =>
      split at hv
      · next va ha =>
        split at hv
        · next ys hys =>
          cases hv
          simp only [feval_setA] at hsv
          split at hsv
          · next w hw =>
            split at hsv
            · next A xs =>
              cases hsv
              obtain ⟨vs, A', xs', hl, hw', hm⟩ := flat_eval hO t hes hw
              cases hw'
              simp only [set_elems] at hys
              have h1 : set_insert_all O Q fuel xs [va] = .Ok ys := by
                simp only [set_insert_all, hys]
              obtain ⟨hsub, h2⟩ := insert_all_setOf hO h1
              exact ⟨va :: vs, A, ys, by rw [feval_listA]; simp only [ha, hl], rfl,
                setOf_extend hm hsub h2 (M := [va])⟩
            · cases hsv
          all_goals cases hsv
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- A set that is built of elements whose values the equality compares has, with any fuel that
these evaluate with, a value that is a set of them. -/
theorem flat_low {Am : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    (hne : ∀ c, sort_equality P c = none) :
    ∀ (t' : Expr) {es' : List Expr} {ws : List Value}, flat t' = some es' →
      (∀ a ∈ ws, ∀ b ∈ ws, ∃ r, O.value_eq P fuel a b = .Ok r) →
      ∃ A zs, SetOf O P fuel zs ws ∧
        ∀ f, feval_listA Am G O P f env es' = .Ok ws → fevalA Am G O P f env t' = .Ok (.SetV A zs)
  | .FiniteSet es T, es0, ws, hf, hw => by
    simp only [flat, Option.some.injEq] at hf
    subst hf
    obtain ⟨zs, hzs⟩ := insert_all_ok hO hw (xs := []) (vs := ws) (fun _ h => h)
      (fun _ h => by cases h)
    refine ⟨O.resolve (env_types env) T, zs, by simpa using (insert_all_setOf hO hzs).2,
      fun f h => ?_⟩
    have hzs' : set_insert_all O P f [] ws = .Ok zs := by
      rw [← hzs]
      exact Inox.Bridge.Le.antisymm
        (Inox.Bridge.le_set_insert_all hO (Inox.Bridge.veLe_fuel hO hne _ _))
        (Inox.Bridge.le_set_insert_all hO (Inox.Bridge.veLe_fuel hO hne _ _))
    simp only [fevalA, h, hzs']
  | .SetAdd t a, es0, ws, hf, hw => by
    simp only [flat, Option.map_eq_some_iff] at hf
    obtain ⟨es, hes, rfl⟩ := hf
    cases ws with
    | nil =>
      obtain ⟨A, zs, h1, -⟩ := flat_low hO hne (Am := Am) (G := G) (env := env) t hes hw
      refine ⟨A, zs, h1, fun f h => ?_⟩
      rw [feval_listA] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons w ws =>
      obtain ⟨A, zs, h1, h3⟩ := flat_low hO hne (Am := Am) (G := G) (env := env) t hes
        (fun x hx y hy => hw x (.tail _ hx) y (.tail _ hy))
      obtain ⟨ys, hys⟩ := insert_all_ok hO hw (xs := zs) (vs := [w]) (fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact .head _)
        (fun x hx => .tail _ (h1.1 x hx))
      obtain ⟨hsub, h2⟩ := insert_all_setOf hO hys
      refine ⟨A, ys, setOf_extend h1 hsub h2 (M := [w]), fun f h => ?_⟩
      obtain ⟨e1, e2⟩ := feval_list_cons_ok h
      have hys' : set_insert O P f zs w = .Ok ys := by
        rw [Inox.Bridge.Le.antisymm
          (Inox.Bridge.le_set_insert hO (Inox.Bridge.veLe_fuel hO hne f fuel))
          (Inox.Bridge.le_set_insert hO (Inox.Bridge.veLe_fuel hO hne fuel f))]
        simp only [set_insert_all] at hys
        split at hys
        · next ys' hy => cases hys; exact hy
        all_goals cases hys
      simp only [fevalA, feval_setA, h3 f e2, e1, set_elems, hys', set_with]

theorem list_pick {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA Am G O Q f0 env es = .Ok vs →
      ∀ x ∈ es, ∃ w ∈ vs, ∀ f, feval_listA Am G O Q f env es = .Ok vs → fevalA Am G O Q f env x = .Ok w
  | [], _, _, x, hx => by cases hx
  | a :: es, vs, h, x, hx => by
    cases vs with
    | nil =>
      rw [feval_listA] at h
      split at h
      · split at h <;> cases h
      all_goals cases h
    | cons v vs =>
      obtain ⟨-, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨v, .head _, fun f hf => (feval_list_cons_ok hf).1⟩
      · obtain ⟨w, hw, hf⟩ := list_pick h2 x hx
        exact ⟨w, .tail _ hw, fun f hf' => hf f (feval_list_cons_ok hf').2⟩

/-- Each value of a list that evaluates is that of an expression of the list. -/
theorem list_unpick {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA Am G O Q f0 env es = .Ok vs →
      ∀ w ∈ vs, ∃ x ∈ es, fevalA Am G O Q f0 env x = .Ok w
  | [], vs, h, w, hw => by
    rw [feval_listA] at h
    cases h
    cases hw
  | a :: es, vs, h, w, hw => by
    cases vs with
    | nil => cases hw
    | cons v vs =>
      obtain ⟨h1, h2⟩ := feval_list_cons_ok h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨a, .head _, h1⟩
      · obtain ⟨x, hx, hf⟩ := list_unpick h2 w hw
        exact ⟨x, .tail _ hx, hf⟩

/-- A list of expressions of a list that evaluates evaluates to values of the list, with any
fuel that the list evaluates with, and to all of them where it has all the expressions. -/
theorem list_sub {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {f0 : Int}
    {es1 : List Expr} {vs1 : List Value} (h0 : feval_listA Am G O Q f0 env es1 = .Ok vs1) :
    ∀ (es : List Expr), (∀ x ∈ es, x ∈ es1) →
      ∃ ws, (∀ w ∈ ws, w ∈ vs1) ∧
        (∀ f, feval_listA Am G O Q f env es1 = .Ok vs1 → feval_listA Am G O Q f env es = .Ok ws) ∧
        ∀ x ∈ es, ∃ w ∈ ws, fevalA Am G O Q f0 env x = .Ok w
  | [], _ => ⟨[], fun _ h => (by cases h), fun f _ => (by rw [feval_listA]), fun _ h => (by cases h)⟩
  | x :: es, h => by
    obtain ⟨w, hw, hf⟩ := list_pick h0 x (h x (.head _))
    obtain ⟨ws, h1, h2, h3⟩ := list_sub h0 es (fun y hy => h y (.tail _ hy))
    refine ⟨w :: ws, fun u hu => ?_, fun f hf' => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact h1 u hu
    · rw [feval_listA]; simp only [hf f hf', h2 f hf']
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨w, .head _, hf f0 h0⟩
      · obtain ⟨u, hu, he⟩ := h3 y hy
        exact ⟨u, .tail _ hu, he⟩

/-- The lowering of `S.base` is sound: what it lowers an expression to has the value of the
expression, with enough fuel, and what it lowers a proposition to holds and fails as it does. -/
def BaseSound (Gs : Graph) (G : Graph) (O : Oracle) (Ps P : Program) (C : Codes)
    (Cd : Vals) (S : LSig) (CT : DCodes := DCodes.all) : Prop :=
  (∀ n Γ e e' k, lowersCheck S.base n Γ e e' k = true → ∀ B env env',
    EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → ∀ fuel v,
      feval Gs O Ps fuel env e = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧
        ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v') ∧
  ∀ n Γ e e', Inox.FMono.propForm e = true → lowersCheck S.base n Γ e e' .any = true →
    ∀ B env env', EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → ∀ fuel r,
      ftruth Gs O Ps fuel env e = .Ok r → ∃ B' : Int, ∀ f, B' ≤ f → ftruth G O P f env' e' = .Ok r

/-- The refinement `p` holds in `env`: with some fuel it is true, and has the value `true` where
it is no proposition. -/
def RefHolds (Gs : Graph) (O : Oracle) (Ps : Program) (env : Env) (p : Expr) : Prop :=
  ∃ fuel, (Inox.FMono.propForm p = false → feval Gs O Ps fuel env p = .Ok (.BoolV true)) ∧
    (Inox.FMono.propForm p = true → ftruth Gs O Ps fuel env p = .Ok true)

/-- The graph gives the values `bs` of the typing symbols `ts` of the parameters at the lowered
arguments `vs`. -/
def GuardVals (G : Graph) (ts : List (Option Id)) (vs : List Value) (bs : List Bool) : Prop :=
  match ts, vs, bs with
  | [], [], [] => True
  | none :: ts, _ :: vs, bs => GuardVals G ts vs bs
  | some t :: ts, v :: vs, b :: bs =>
    (∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV b)) ∧ GuardVals G ts vs bs
  | _, _, _ => False

/-- `GuardVals` is deterministic because graph lookups and evaluations are functions. -/
theorem GuardVals.unique {G : Graph} : ∀ {ts : List (Option Id)} {vs : List Value}
    {bs cs : List Bool}, GuardVals G ts vs bs → GuardVals G ts vs cs → bs = cs
  | [], [], [], [], _, _ => rfl
  | none :: ts, _ :: vs, bs, cs, h1, h2 => GuardVals.unique (ts := ts) (vs := vs) h1 h2
  | some _ :: ts, _ :: vs, _ :: bs, _ :: cs, ⟨⟨_, hg1, hv1⟩, h1⟩, ⟨⟨_, hg2, hv2⟩, h2⟩ => by
    rw [hg1] at hg2; cases hg2
    rw [hv1] at hv2; cases hv2
    rw [GuardVals.unique (ts := ts) (vs := vs) h1 h2]
  | [], [], [], _ :: _, _, h2 => by cases h2
  | [], [], _ :: _, _, h1, _ => by cases h1
  | [], _ :: _, _, _, h1, _ => by cases h1
  | none :: _, [], _, _, h1, _ => by cases h1
  | some _ :: _, [], _, _, h1, _ => by cases h1
  | some _ :: _, _ :: _, [], _, h1, _ => by cases h1
  | some _ :: _, _ :: _, _ :: _, [], _, h2 => by cases h2

/-- `GuardVals` implies the guard list and value list have the same length. -/
theorem GuardVals.length_eq {G : Graph} : ∀ {ts : List (Option Id)} {vs : List Value}
    {bs : List Bool}, GuardVals G ts vs bs → ts.length = vs.length
  | [], [], [], _ => rfl
  | none :: ts, _ :: vs, bs, h => congrArg Nat.succ (GuardVals.length_eq (ts := ts) (vs := vs) h)
  | some _ :: ts, _ :: vs, _ :: bs, ⟨_, h⟩ =>
    congrArg Nat.succ (GuardVals.length_eq (ts := ts) (vs := vs) h)
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | none :: _, [], _, h => by cases h
  | some _ :: _, [], _, h => by cases h
  | some _ :: _, _ :: _, [], h => by cases h

/-- Total typing symbols yield `GuardVals` on any value list of the same length. -/
theorem guardVals_of_len {G : Graph} : ∀ {ts : List (Option Id)} {vs : List Value},
    ts.length = vs.length →
    (∀ u, some u ∈ ts → ∃ gt, G u = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b)) →
    ∃ gs, GuardVals G ts vs gs
  | [], [], _, _ => ⟨[], trivial⟩
  | _ :: _, [], hl, _ => by simp at hl
  | [], _ :: _, hl, _ => by simp at hl
  | t :: ts, v :: vs, hl, hT => by
    obtain ⟨gs, hgs⟩ := guardVals_of_len (Nat.succ.inj hl) fun u hu =>
      hT u (List.mem_cons_of_mem _ hu)
    cases t with
    | none => exact ⟨gs, by simpa only [GuardVals] using hgs⟩
    | some u =>
      obtain ⟨gt, hgt, hgv⟩ := hT u List.mem_cons_self
      obtain ⟨b, hb⟩ := hgv v
      exact ⟨b :: gs, ⟨⟨gt, hgt, hb⟩, hgs⟩⟩

/-- Guarded result typing for an uninterpreted function call at `(f, θ)`:
- when `S.uguard f θ = none`, the typing symbol `t` holds of `v'` unconditionally;
- when `S.uguard f θ = some ts` with matching argument length, `t` holds of `v'` whenever the
  domain guards `ts` evaluate to `true` on the lowered arguments `vs'`;
- when `ts.length ≠ vs'.length` (vacuous for every valid `Link`), `t` holds of `v'`. -/
def RestypOk (G : Graph) (C : Codes) (Cd : Vals) (S : LSig) (CT : DCodes)
    (f : Id) (θ : List Ty) (g : Id) (vs : List Value) (r : Value) : Prop :=
  ∀ t, S.restyp f θ t = true → ∀ ks k, S.apps g = some (ks, k) →
    Has S.kinds Cd (.tuple ks) (.TupleV vs) →
    ∀ v', VK S.cmap C k r v' CT →
    (S.uguard f θ = none → ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true)) ∧
    ∀ ts, S.uguard f θ = some ts → ∀ vs', VKs S.cmap C ks vs vs' CT →
      (ts.length = vs'.length → ∀ gs, GuardVals G ts vs' gs → gs.all id = true →
        ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true)) ∧
      (ts.length ≠ vs'.length → ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))

/-- The interpretation assumption for uninterpreted functions without type arguments (`S.unints`),
sharing the guarded result-typing shape `RestypOk` with `TypsOkT` (#827). -/
def UnintsOk (Gs G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Vals) (S : LSig)
    (CT : DCodes := DCodes.all) : Prop :=
  ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
    ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
      ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      (∀ t, S.utyp f [] = some t →
        ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
      RestypOk G C Cd S CT f [] g vs r

/-- The typing symbols that the lowering guards the calls of the uninterpreted functions at type
arguments by hold: that of the function (`S.utyp`) of the code of its interpretation, and those of
its results (`S.restyp`) of what these are lowered to, guarded via `RestypOk` (#827). -/
def TypsOkT (Gs G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Vals) (S : LSig)
    (CT : DCodes := DCodes.all) : Prop :=
  ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
    unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
    (∀ t, S.utyp f θ = some t → ∀ gc j, G c = some gc → gc [] = .Ok (.IntV j) →
      ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
    RestypOk G C Cd S CT f θ g vs r

/-- The refinements of `S.urefs` hold of the results of the uninterpreted functions, with some
fuel: at all arguments of the kinds of the parameters, or, for a function of `S.uguard`, at those
at whose lowerings the typing symbols of the parameters are all `true`. These symbols are `true`
or `false` of every value, and the typing symbol of the result (`S.rtyp`) holds of what it is
lowered to. The other typing symbols that calls are guarded by hold too (`TypsOkT`). -/
def RefsOk (Gs G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Vals) (S : LSig)
    (CT : DCodes := DCodes.all) : Prop :=
  (∀ f θ xs r pred, S.uref f θ = some (xs, r, pred) → ∀ c g ks k,
    S.UnintAt f θ c g → S.apps g = some (ks, k) →
    (∀ ts, S.uguard f θ = some ts → ∀ t, some t ∈ ts → ∃ gt, G t = some gt ∧
      ∀ v, ∃ b, gt [v] = .Ok (.BoolV b)) ∧
    ∀ fuel vs v,
    Has S.kinds Cd (.tuple ks) (.TupleV vs) →
    unintEvalAt Gs O Ps fuel f θ vs = .Ok v → ∃ bs, bind_all xs vs = .Ok bs ∧
      (S.uguard f θ = none → RefHolds Gs O Ps (.Env [] (.Binding r v :: bs)) pred) ∧
      (∀ t, S.rtyp f θ = some t → ∃ gt, G t = some gt ∧
        ∀ v', VK S.cmap C k v v' CT → gt [v'] = .Ok (.BoolV true)) ∧
      ∀ ts, S.uguard f θ = some ts → ∀ vs', VKs S.cmap C ks vs vs' CT → ∃ gs,
        GuardVals G ts vs' gs ∧
          (gs.all id = true → RefHolds Gs O Ps (.Env [] (.Binding r v :: bs)) pred)) ∧
  TypsOkT Gs G O Ps C Cd S CT

/-- The calls of the typing symbols of the parameters at expressions of the values `vs` have the
values that the graph gives. -/
theorem guardCalls_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (hf : ¬ fuel ≤ 0) : ∀ {ts : List (Option Id)} {es : List Expr} {vs : List Value}
      {bs : List Bool}, feval_list G O P fuel env es = .Ok vs → GuardVals G ts vs bs →
      List.Forall₂ (fun e b => feval G O P fuel env e = .Ok (.BoolV b)) (guardCalls ts es) bs
  | [], es, vs, bs, _, h => by
    cases vs <;> cases bs <;> simp only [GuardVals] at h
    simp only [guardCalls]; exact .nil
  | t :: ts, [], vs, bs, he, h => by
    simp only [feval_listA, Result.Ok.injEq] at he
    subst he
    cases t <;> simp only [GuardVals] at h
  | t :: ts, e :: es, vs, bs, he, h => by
    simp only [feval_listA] at he
    split at he
    · next v hv =>
      split at he
      · next ws hws =>
        cases he
        cases t with
        | none =>
          simp only [GuardVals] at h
          simp only [guardCalls]
          exact guardCalls_eval hf hws h
        | some t =>
          cases bs with
          | nil => simp only [GuardVals] at h
          | cons b bs =>
            simp only [GuardVals] at h
            obtain ⟨⟨gt, hgt, hgv⟩, h⟩ := h
            refine .cons ?_ (guardCalls_eval hf hws h)
            simp only [fevalA, feval_listA, hv]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false hf), hgt]
            exact hgv
      · cases he
      · cases he
    · cases he
    · cases he

theorem and_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {bs : List Bool},
      List.Forall₂ (fun e b => feval G O P fuel env e = .Ok (.BoolV b)) es bs →
      feval_and G O P fuel env es = .Ok (.BoolV (bs.all id))
  | [], [], .nil => by simp [feval_andA]
  | e :: es, b :: bs, .cons h hs => by
    rw [feval_andA]
    simp only [feval_boolA, h]
    cases b
    · simp
    · simp [and_eval hs]

/-- The conjunction of expressions of Boolean values has the value of their conjunction. -/
theorem andE_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {es : List Expr} {bs : List Bool}
    (h : List.Forall₂ (fun e b => feval G O P fuel env e = .Ok (.BoolV b)) es bs) :
    feval G O P fuel env (andE es) = .Ok (.BoolV (bs.all id)) := by
  unfold andE
  split
  · cases h with
    | cons h hs => cases hs; simpa using h
  · simp only [fevalA]; exact and_eval h

/-- An implication has the value `true` where its hypothesis is false, or where its conclusion is
`true`. -/
theorem implies_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {c : Bool} (ha : feval G O P fuel env a = .Ok (.BoolV c))
    (hb : c = true → feval G O P fuel env b = .Ok (.BoolV true)) :
    feval G O P fuel env (.Implies a b) = .Ok (.BoolV true) := by
  cases c
  · simp [fevalA, feval_boolA, ha]
  · simp [fevalA, feval_boolA, ha, hb rfl]

/-- An assumption of a proposition that holds with some fuel has the value of its body. -/
theorem propAssume_eval (hO : O.Sound) {G : Graph} {P : Program} {m fuel : Int} {env : Env}
    {p e : Expr} (h : ftruth G O P m env p = .Ok true) :
    feval G O P fuel env (.PropAssume p e) = feval G O P fuel env e := by
  have h1 : (asmC G O P).as env p = some true := (Inox.FMono.asmC_as_iff hO).2 ⟨m, h⟩
  rw [fevalA, h1]

/-- What the refinement `pred`, a proposition, is lowered to holds, under the guard `g` of the
call's arguments. -/
theorem refProp_truth {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}
    {C : Codes} {Cd : Vals} {CT : DCodes}
    (hBase : BaseSound Gs G O Ps P C Cd S CT) {m : Nat} {Γ : Id → Option (Expr × LK)}
    {pred p' : Expr} (hq : Inox.FMono.propForm pred = true)
    (hp : lowersCheck S.base m Γ pred p' .any = true) {B B0 : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) {es : List Expr} {vs : List Value}
    (hes : ∀ f, B0 ≤ f → feval_list G O P f env' es = .Ok vs)
    {g : Option (List (Option Id))} (hpl : g = none → RefHolds Gs O Ps env pred)
    (hgd : ∀ ts, g = some ts → ∃ gs, GuardVals G ts vs gs ∧
      (gs.all id = true → RefHolds Gs O Ps env pred)) :
    ∃ Bp : Int, ∀ f, Bp ≤ f → ftruth G O P f env' (guardedProp g es p') = .Ok true := by
  have key : RefHolds Gs O Ps env pred →
      ∃ Bp : Int, ∀ f, Bp ≤ f → ftruth G O P f env' p' = .Ok true := fun ⟨fuel0, _, h⟩ =>
    hBase.2 m _ _ _ hq hp _ _ _ hE fuel0 _ (h hq)
  cases g with
  | none => exact key (hpl rfl)
  | some ts =>
    obtain ⟨gs, hgs, h⟩ := hgd ts rfl
    have hc : ∀ f, max B0 1 ≤ f → ftruth G O P f env' (andE (guardCalls ts es)) =
        .Ok (gs.all id) := fun f hf =>
      Inox.FMono.ftruth_of_bool (andE_eval (guardCalls_eval (by omega) (hes f (by omega)) hgs))
    by_cases hall : gs.all id = true
    · obtain ⟨Bp, h1⟩ := key (h hall)
      refine ⟨max (max B0 1) Bp, fun f hf => ?_⟩
      rw [guardedProp, ftruthA, hc f (by omega), hall]
      simpa using h1 f (by omega)
    · refine ⟨max B0 1, fun f hf => ?_⟩
      rw [guardedProp, ftruthA, hc f hf]
      simp [hall]

/-- A Boolean read of `e` has a value or gets stuck: it doesn't run out of fuel. -/
def Settles (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Prop :=
  (∃ b, feval_bool G O P fuel env e = .Ok b) ∨ feval_bool G O P fuel env e = .Stuck

/-- The conjunction of the calls of the typing symbols of the parameters doesn't run out of fuel
where the arguments `es` have values or one gets stuck, as the arguments that the calls pass over
have values. -/
theorem guard_and_settles {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (hf : ¬ fuel ≤ 0) : ∀ {ts : List (Option Id)} {es0 es : List Expr},
      (∀ t, some t ∈ ts → ∃ gt, G t = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b)) →
      es0.length = es.length →
      (∀ p ∈ guardFree ts es0 es, ∃ v, feval G O P fuel env p.2 = .Ok v) →
      feval_list G O P fuel env es ≠ .OutOfFuel →
      (∃ b, feval_and G O P fuel env (guardCalls ts es) = .Ok (.BoolV b)) ∨
        feval_and G O P fuel env (guardCalls ts es) = .Stuck
  | [], _, _, _, _, _, _ => .inl ⟨true, by simp only [guardCalls]; rw [feval_andA]⟩
  | none :: _, _, [], _, _, _, _ => .inl ⟨true, by simp only [guardCalls]; rw [feval_andA]⟩
  | some _ :: _, _, [], _, _, _, _ => .inl ⟨true, by simp only [guardCalls]; rw [feval_andA]⟩
  | _ :: _, [], _ :: _, _, hl, _, _ => by simp at hl
  | none :: ts, e0 :: es0, e :: es, hT, hl, hfr, hs => by
    simp only [guardCalls]
    by_cases ha : ts.any (·.isSome) = true
    · simp only [guardFree, ha, ite_true, List.mem_cons, forall_eq_or_imp] at hfr
      obtain ⟨⟨v, hv⟩, hfr⟩ := hfr
      refine guard_and_settles hf (fun t ht => hT t (List.mem_cons_of_mem _ ht))
        (by simpa using hl) hfr fun h => hs ?_
      simp only [feval_listA, hv, h]
    · have : ∀ (ts : List (Option Id)) (es : List Expr), ¬ ts.any (·.isSome) = true →
          guardCalls ts es = [] := by
        intro ts
        induction ts with
        | nil => intro es _; simp only [guardCalls]
        | cons t ts ih =>
          intro es h
          cases t with
          | some t => simp at h
          | none =>
            cases es with
            | nil => simp only [guardCalls]
            | cons e es => simp only [guardCalls]; exact ih es (by simpa using h)
      rw [this ts es ha]
      exact .inl ⟨true, by rw [feval_andA]⟩
  | some t :: ts, e0 :: es0, e :: es, hT, hl, hfr, hs => by
    simp only [guardCalls]
    simp only [guardFree] at hfr
    rw [feval_andA]
    cases hv : feval G O P fuel env e with
    | Ok v =>
      obtain ⟨gt, hgt, hgv⟩ := hT t List.mem_cons_self
      obtain ⟨b, hb⟩ := hgv v
      have hc : feval G O P fuel env (.FunctionInvocation t [] [e]) = .Ok (.BoolV b) := by
        simp only [fevalA, feval_listA, hv]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false hf), hgt]
        exact hb
      simp only [feval_boolA, hc]
      cases b
      · exact .inl ⟨false, by simp⟩
      · simp only [dite_true]
        exact guard_and_settles hf (fun t ht => hT t (List.mem_cons_of_mem _ ht))
          (by simpa using hl) hfr fun h => hs (by simp only [feval_listA, hv, h])
    | Stuck =>
      refine .inr ?_
      simp only [feval_boolA, fevalA, feval_listA, hv]
    | OutOfFuel => exact absurd (by simp only [feval_listA, hv]) hs

/-- The conjunction of the calls of the typing symbols at expressions that have values has a Boolean
value. -/
theorem guard_ok {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (hf : ¬ fuel ≤ 0) {ts : List (Option Id)} {es : List Expr} {vs : List Value}
    (hT : ∀ t, some t ∈ ts → ∃ gt, G t = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b))
    (he : feval_list G O P fuel env es = .Ok vs) :
    ∃ b, feval G O P fuel env (andE (guardCalls ts es)) = .Ok (.BoolV b) := by
  suffices h : ∃ bs, List.Forall₂ (fun e b => feval G O P fuel env e = .Ok (.BoolV b))
      (guardCalls ts es) bs from h.elim fun _ h => ⟨_, andE_eval h⟩
  induction ts generalizing es vs with
  | nil => exact ⟨[], by simp only [guardCalls]; exact .nil⟩
  | cons t ts ih =>
    cases es with
    | nil => exact ⟨[], by cases t <;> simp only [guardCalls] <;> exact .nil⟩
    | cons e es =>
      simp only [feval_listA] at he
      split at he
      · next v hv =>
        split at he
        · next ws hws =>
          obtain ⟨bs, h⟩ := ih (fun t ht => hT t (List.mem_cons_of_mem _ ht)) hws
          cases t with
          | none => exact ⟨bs, by simpa only [guardCalls] using h⟩
          | some t =>
            obtain ⟨gt, hgt, hgv⟩ := hT t List.mem_cons_self
            obtain ⟨b, hb⟩ := hgv v
            refine ⟨b :: bs, ?_⟩
            simp only [guardCalls]
            refine .cons ?_ h
            simp only [fevalA, feval_listA, hv]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false hf), hgt]
            exact hb
        · cases he
        · cases he
      · cases he
      · cases he

/-- `guard_and_settles` for the conjunction `andE` of these calls. -/
theorem guard_settles {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (hf : ¬ fuel ≤ 0) {ts : List (Option Id)} {es0 es : List Expr}
    (hT : ∀ t, some t ∈ ts → ∃ gt, G t = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b))
    (hl : es0.length = es.length)
    (hfr : ∀ p ∈ guardFree ts es0 es, ∃ v, feval G O P fuel env p.2 = .Ok v)
    (hs : feval_list G O P fuel env es ≠ .OutOfFuel) :
    Settles G O P fuel env (andE (guardCalls ts es)) := by
  have h := guard_and_settles hf hT hl hfr hs
  revert h
  generalize guardCalls ts es = cs
  intro h
  unfold andE
  split
  · next e =>
    rw [feval_andA] at h
    unfold Settles
    cases hb : feval_bool G O P fuel env e with
    | Ok b => exact .inl ⟨b, rfl⟩
    | Stuck => exact .inr rfl
    | OutOfFuel => simp [hb] at h
  · unfold Settles
    rcases h with ⟨b, h⟩ | h
    · exact .inl ⟨b, by rw [feval_boolA]; simp only [fevalA, h]⟩
    · exact .inr (by rw [feval_boolA]; simp only [fevalA, h])

/-- An expression that gets stuck still does under the assumption `guardedRef` of a predicate that
gets stuck, where the hypothesis of the assumption doesn't run out of fuel. -/
theorem assume_guarded_stuck {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {g : Option (List (Option Id))} {es : List Expr} {p e : Expr}
    (hg : ∀ ts, g = some ts → Settles G O P fuel env (andE (guardCalls ts es)))
    (hp : feval_bool G O P fuel env p = .Stuck) (he : feval G O P fuel env e = .Stuck) :
    feval G O P fuel env (.Assume (guardedRef g es p) e) = .Stuck := by
  cases g with
  | none => simp only [guardedRef, fevalA, hp]
  | some ts =>
    have hi : feval_bool G O P fuel env (guardedRef (some ts) es p) = .Ok true ∨
        feval_bool G O P fuel env (guardedRef (some ts) es p) = .Stuck := by
      rw [feval_boolA]
      rcases hg ts rfl with ⟨b, hb⟩ | hb
      · cases b
        · simp only [guardedRef, fevalA, hb]; simp
        · simp only [guardedRef, fevalA, hb, hp]; simp
      · simp only [guardedRef, fevalA, hb]; simp
    rcases hi with hi | hi
    · rw [fevalA, hi]; simpa using he
    · rw [fevalA, hi]

theorem append_nil : ∀ xs : List Int, append_chars xs [] = xs
  | [] => by unfold append_chars; rfl
  | x :: xs => by unfold append_chars; simp [append_nil xs]

theorem fstr_of {Am : Asm} {G : Graph} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} {a : Expr} {cs : List Int}
    (h : feval_stringA Am G O P fuel env a = .Ok cs) : fevalA Am G O P fuel env a = .Ok (.StringV cs) := by
  rw [feval_stringA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem fint_of {Am : Asm} {G : Graph} {O : Oracle} {P : Program}
    {fuel : Int} {env : Env} {a : Expr} {i : Int}
    (h : feval_intA Am G O P fuel env a = .Ok i) : fevalA Am G O P fuel env a = .Ok (.IntV i) := by
  rw [feval_intA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

end Evaluation

end Inox.Lowered
