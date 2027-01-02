/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.ClassOk
public import Inox.Quotient.Equal
public import Inox.Quotient.Judge
public import Inox.ClosedTyping
public import Inox.FEval
public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-!
# Invariants as conditions on the fields of constructions

The invariant of a sort often only reads the constructor and some fields of its argument, through literals, the
Boolean connectives, comparisons and the arithmetic of integers: `case Elem(_, n) => n >= 0`. `toCond` reads such a
body as a condition on the fields (`Inox.Certify.ICond`), which evaluates as the body does where the argument is
the construction (`fevalA_toCond`), without a graph that answers selections. So the invariant holds of a
construction where its condition holds of the fields (`invHolds_of_cond`), and its condition holds of the fields of
the constructions that satisfy it (`cond_of_call`). The condition only reads the fields that it selects
(`eval_congr`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Certify Inox.Lowered

mutual
/-- The condition that the expression `e` is, of the fields of the value of the variable `x`, if it is one. -/
def toCond (x : Id) : Expr → Option ICond
  | .BooleanLiteral b => some (.bool b)
  | .IntegerLiteral i => some (.int i)
  | .IsConstructor (.Variable y) d => if y = x then some (.isC d) else none
  | .ADTSelector (.Variable y) f => if y = x then some (.sel f) else none
  | .IfExpr a b e => match toCond x a, toCond x b, toCond x e with
    | some a, some b, some e => some (.ite a b e)
    | _, _, _ => none
  | .Not a => (toCond x a).map .not
  | .Implies a b => match toCond x a, toCond x b with
    | some a, some b => some (.imp a b)
    | _, _ => none
  | .And es => toCondAnd x es
  | .Or es => toCondOr x es
  | .LessThan a b => match toCond x a, toCond x b with
    | some a, some b => some (.lt a b)
    | _, _ => none
  | .GreaterThan a b => match toCond x a, toCond x b with
    | some a, some b => some (.gt a b)
    | _, _ => none
  | .LessEquals a b => match toCond x a, toCond x b with
    | some a, some b => some (.le a b)
    | _, _ => none
  | .GreaterEquals a b => match toCond x a, toCond x b with
    | some a, some b => some (.ge a b)
    | _, _ => none
  | .Plus a b => match toCond x a, toCond x b with
    | some a, some b => some (.plus a b)
    | _, _ => none
  | .Minus a b => match toCond x a, toCond x b with
    | some a, some b => some (.minus a b)
    | _, _ => none
  | .Times a b => match toCond x a, toCond x b with
    | some a, some b => some (.times a b)
    | _, _ => none
  | .UMinus a => (toCond x a).map .neg
  | _ => none
/-- `toCond` of a conjunction, as nested conjunctions that end in `true`. -/
def toCondAnd (x : Id) : List Expr → Option ICond
  | [] => some (.bool true)
  | e :: es => match toCond x e, toCondAnd x es with
    | some a, some b => some (.and a b)
    | _, _ => none
/-- `toCond` of a disjunction, as nested disjunctions that end in `false`. -/
def toCondOr (x : Id) : List Expr → Option ICond
  | [] => some (.bool false)
  | e :: es => match toCond x e, toCondOr x es with
    | some a, some b => some (.or a b)
    | _, _ => none
end

/-- The names of the fields. -/
def invFields (ps : List Param) : List Id := ps.map fun | .Param f _ => f

theorem field_select : ∀ (ps : List Param) (xs : List Value) (f : Id),
    ICond.field (invFields ps) xs f = select_field ps xs f
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param g _ :: ps, v :: xs, f => by
    simp only [invFields, List.map_cons, ICond.field, select_field]
    split
    · rfl
    · exact field_select ps xs f

theorem ICond.toB_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} {e : Expr} {r : Result Value}
    (h : fevalA A G O P n env e = r) : feval_boolA A G O P n env e = ICond.toB r := by
  rw [feval_boolA, h]
  rcases r with v | _ | _
  · cases v <;> rfl
  · rfl
  · rfl

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} {x c : Id} {θ : List Ty}
  {xs : List Value} {ps : List Param}

mutual
/-- **A body that `toCond` reads evaluates as its condition**, where the variable is a construction and no graph
answers selections. -/
theorem fevalA_toCond (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (e : Expr) {i : ICond}, toCond x e = some i → fevalA A G O P n env e = i.eval c (invFields ps) xs := by
  intro e i he
  cases e <;> (try simp only [toCond, reduceCtorEq] at he)
  case BooleanLiteral b => cases he; rw [fevalA]; rfl
  case IntegerLiteral k => cases he; rw [fevalA]; rfl
  case IsConstructor a d =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      rw [fevalA, fevalA, hx]; rfl
    · cases he
  case ADTSelector a f =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      obtain ⟨k, s, hk⟩ := hc
      rw [fevalA_select, fevalA, hx]
      obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
      simp only [Quotient.ctors] at hk
      simp only [Graph.select, hG, selectField, hk, ICond.eval, field_select]
    · cases he
  case IfExpr a b e =>
    split at he
    · next a' b' e' ha hb he' =>
      cases he
      rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha), fevalA_toCond hG hx hc b hb, fevalA_toCond hG hx hc e he']
      rfl
    · cases he
  case Not a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha)]
    rfl
  case Implies a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha), ICond.toB_eq (fevalA_toCond hG hx hc b hb)]
      rfl
    · cases he
  case And es => rw [fevalA]; exact fevalA_toCondAnd hG hx hc es he
  case Or es => rw [fevalA]; exact fevalA_toCondOr hG hx hc es he
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, fevalA_toCond hG hx hc a ha, fevalA_toCond hG hx hc b hb]
      rfl
    · cases he
  case Plus a b | Minus a b | Times a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, fevalA_toCond hG hx hc a ha, fevalA_toCond hG hx hc b hb]
      rfl
    · cases he
  case UMinus a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [fevalA, fevalA_toCond hG hx hc a ha]
    rfl
/-- `fevalA_toCond` of a conjunction. -/
theorem fevalA_toCondAnd (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondAnd x es = some i →
      feval_andA A G O P n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [feval_andA]; rfl
  | e :: es, _, he => by
    simp only [toCondAnd] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [feval_andA, ICond.toB_eq (fevalA_toCond hG hx hc e ha), fevalA_toCondAnd hG hx hc es hb]
      rfl
    · cases he
/-- `fevalA_toCond` of a disjunction. -/
theorem fevalA_toCondOr (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondOr x es = some i →
      feval_orA A G O P n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [feval_orA]; rfl
  | e :: es, _, he => by
    simp only [toCondOr] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [feval_orA, ICond.toB_eq (fevalA_toCond hG hx hc e ha), fevalA_toCondOr hG hx hc es hb]
      rfl
    · cases he
end

end

/-! ## Invariants that are conditions -/

section
variable {O : Oracle} {P : Program} {c k s i : Id} {ps : List Param} {f : Id} {ftps : List Id} {x : Id}
  {Us : List Ty} {U : Ty} {b : Expr} {ic : ICond}

/-- **The invariant holds of a construction where its condition holds of the fields.** -/
theorem invHolds_of_cond (hO : O.Sound) (hk : lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps))
    {n0 : Id} {tps0 : List Id} {eq0 : Option Id}
    (hs : lookup_sort (Quotient.sorts P) s = .Ok (.Sort n0 tps0 (some i) eq0))
    (hi : lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b)) (hb : toCond x b = some ic)
    {θ : List Ty} (hθ : erase_all θ = θ) {xs : List Value}
    (hv : ic.eval c (invFields ps) xs = .Ok (.BoolV true)) : Quotient.InvHolds O P c θ xs := by
  intro k' s' fs n tparams inv eq hk' hs'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  refine ⟨θ, [], 1, .BoolV true, by rw [Quotient.tag, resolve_all_empty hO, hθ], ?_, .inl rfl⟩
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [Quotient.funs] at hi
  have h0 : noGraph i = none := rfl
  rw [fcallA, h0]
  simp only [hi, bind_all, Int.reduceLE, dite_false]
  rw [fevalA_toCond (c := c) (θ := θ) (xs := xs) (fun _ => rfl) (by simp [env_vars, lookup_var]) ⟨k, s, hk⟩ b hb]
  exact hv

/-- **The condition of an invariant gives what its call gives**, on a construction. -/
theorem cond_of_call (hk : lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps))
    (hi : lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b)) (hb : toCond x b = some ic)
    {θ tps : List Ty} {tys : List TypeBinding} {xs : List Value} {m : Int} {r : Value}
    (h : fcall noGraph O P m i tps tys [.ADTV c θ xs] = .Ok r) : ic.eval c (invFields ps) xs = .Ok r := by
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [Quotient.funs] at hi
  have h0 : noGraph i = none := rfl
  rw [fcallA, h0] at h
  split at h
  · cases h
  · simp only [hi, bind_all] at h
    rw [fevalA_toCond (c := c) (θ := θ) (xs := xs) (fun _ => rfl) (by simp [env_vars, lookup_var]) ⟨k, s, hk⟩ b hb] at h
    exact h

end

/-! ## Invariants that are conditions, in the semantics -/

theorem ICond.toB_eval {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {e : Expr} {r : Result Value}
    (h : eval O P g n env e = r) : eval_bool O P g n env e = ICond.toB r := by
  rw [eval_bool, h]
  rcases r with v | _ | _
  · cases v <;> rfl
  · rfl
  · rfl

section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {x c : Id} {θ : List Ty}
  {xs : List Value} {ps : List Param}

mutual
/-- **A body that `toCond` reads evaluates as its condition in the semantics**, where the variable is a
construction. -/
theorem eval_toCond (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (e : Expr) {i : ICond}, toCond x e = some i → eval O P g n env e = i.eval c (invFields ps) xs := by
  intro e i he
  cases e <;> (try simp only [toCond, reduceCtorEq] at he)
  case BooleanLiteral b => cases he; rw [eval]; rfl
  case IntegerLiteral k => cases he; rw [eval]; rfl
  case IsConstructor a d =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      rw [eval, eval, hx]; rfl
    · cases he
  case ADTSelector a f =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      obtain ⟨k, s, hk⟩ := hc
      rw [eval, eval, hx]
      obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
      simp only [Quotient.ctors] at hk
      simp only [hk, ICond.eval, field_select]
    · cases he
  case IfExpr a b e =>
    split at he
    · next a' b' e' ha hb he' =>
      cases he
      rw [eval, ICond.toB_eval (eval_toCond hx hc a ha), eval_toCond hx hc b hb, eval_toCond hx hc e he']
      rfl
    · cases he
  case Not a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [eval, ICond.toB_eval (eval_toCond hx hc a ha)]
    rfl
  case Implies a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [eval, ICond.toB_eval (eval_toCond hx hc a ha), ICond.toB_eval (eval_toCond hx hc b hb)]
      rfl
    · cases he
  case And es => rw [eval]; exact eval_toCondAnd hx hc es he
  case Or es => rw [eval]; exact eval_toCondOr hx hc es he
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [eval, eval_toCond hx hc a ha, eval_toCond hx hc b hb]
      rfl
    · cases he
  case Plus a b | Minus a b | Times a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [eval, eval_toCond hx hc a ha, eval_toCond hx hc b hb]
      rfl
    · cases he
  case UMinus a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [eval, eval_toCond hx hc a ha]
    rfl
/-- `eval_toCond` of a conjunction. -/
theorem eval_toCondAnd (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondAnd x es = some i →
      eval_and O P g n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [eval_and]; rfl
  | e :: es, _, he => by
    simp only [toCondAnd] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [eval_and, ICond.toB_eval (eval_toCond hx hc e ha), eval_toCondAnd hx hc es hb]
      rfl
    · cases he
/-- `eval_toCond` of a disjunction. -/
theorem eval_toCondOr (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondOr x es = some i →
      eval_or O P g n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [eval_or]; rfl
  | e :: es, _, he => by
    simp only [toCondOr] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [eval_or, ICond.toB_eval (eval_toCond hx hc e ha), eval_toCondOr hx hc es hb]
      rfl
    · cases he
end

end

/-! ## What the conditions read -/

/-- **A condition gives the same of fields that it selects alike.** -/
theorem eval_congr {c : Id} {fs : List Id} {xs ys : List Value} :
    ∀ (i : ICond), (∀ f ∈ i.sels, ICond.field fs xs f = ICond.field fs ys f) → i.eval c fs xs = i.eval c fs ys := by
  intro i h
  induction i with
  | bool _ | int _ | isC _ => rfl
  | sel f => exact h f (by simp [ICond.sels])
  | ite a b e iha ihb ihe =>
    simp only [ICond.sels, List.mem_append] at h
    simp only [ICond.eval, iha fun f hf => h f (.inl (.inl hf)), ihb fun f hf => h f (.inl (.inr hf)),
      ihe fun f hf => h f (.inr hf)]
  | not a iha | neg a iha =>
    simp only [ICond.sels] at h
    simp only [ICond.eval, iha h]
  | imp a b iha ihb | and a b iha ihb | or a b iha ihb | lt a b iha ihb | gt a b iha ihb | le a b iha ihb
  | ge a b iha ihb | plus a b iha ihb | minus a b iha ihb | times a b iha ihb =>
    simp only [ICond.sels, List.mem_append] at h
    simp only [ICond.eval, iha fun f hf => h f (.inl hf), ihb fun f hf => h f (.inr hf)]

/-- The first position of the field `f` among the fields `fs`. -/
def fieldPos : List Id → Id → Option Nat
  | [], _ => none
  | g :: fs, f => if g = f then some 0 else (fieldPos fs f).map (· + 1)

/-- The selection of the field `f` is the field at its first position, of fields as many as `fs`. -/
theorem field_pos : ∀ {fs : List Id} {xs : List Value} {f : Id}, xs.length = fs.length →
    ICond.field fs xs f = match fieldPos fs f with
      | some j => match xs[j]? with
        | some v => .Ok v
        | none => .Stuck
      | none => .Stuck
  | [], [], _, _ => rfl
  | g :: fs, v :: xs, f, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [ICond.field, fieldPos]
    split
    · rfl
    · rw [field_pos hl]
      cases fieldPos fs f <;> simp

/-- Fields as many as `fs` that are the same at the first position of `f` give the same selection of `f`. -/
theorem field_congr {fs : List Id} {xs ys : List Value} {f : Id} (hx : xs.length = fs.length)
    (hy : ys.length = fs.length) (h : ∀ j, fieldPos fs f = some j → xs[j]? = ys[j]?) :
    ICond.field fs xs f = ICond.field fs ys f := by
  rw [field_pos hx, field_pos hy]
  cases hj : fieldPos fs f with
  | none => rfl
  | some j => simp only [h j hj]

theorem fieldPos_lt : ∀ {fs : List Id} {f : Id} {j : Nat}, fieldPos fs f = some j → j < fs.length
  | [], _, _, h => by simp [fieldPos] at h
  | g :: fs, f, j, h => by
    simp only [fieldPos] at h
    split at h
    · cases h; simp
    · obtain ⟨j', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have := fieldPos_lt h'
      simp only [List.length_cons]
      omega

/-! ## Boolean conditions -/

/-- A Boolean condition gives a Boolean where it has a value. -/
theorem eval_isBool {c : Id} {fs : List Id} {xs : List Value} :
    ∀ {i : ICond} {v : Value}, i.isBool = true → i.eval c fs xs = .Ok v → ∃ b, v = .BoolV b
  | .bool _, _, _, h | .isC _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | .not a, v, _, h => by
    simp only [ICond.eval] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | .imp a b, v, _, h => by
    simp only [ICond.eval] at h
    split at h
    · split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | .lt a b, v, _, h | .gt a b, v, _, h | .le a b, v, _, h | .ge a b, v, _, h => by
    simp only [ICond.eval, ICond.cmp] at h
    split at h
    · split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  | .ite a b e, v, hb, h => by
    simp only [ICond.isBool, Bool.and_eq_true] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · exact eval_isBool hb.1 h
      · exact eval_isBool hb.2 h
    · cases h
    · cases h
  | .and a b, v, hb, h => by
    simp only [ICond.isBool] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · exact eval_isBool hb h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | .or a b, v, hb, h => by
    simp only [ICond.isBool] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact eval_isBool hb h
    · cases h
    · cases h
  | .int _, _, h, _ | .sel _, _, h, _ | .plus _ _, _, h, _ | .minus _ _, _, h, _ | .times _ _, _, h, _
  | .neg _, _, h, _ => by simp [ICond.isBool] at h


/-! ## The invariants of constructors -/

/-- The invariant of the sort of the constructor `c`, where it is a Boolean condition (`toCond`): the names of the
fields of `c`, and the condition. -/
def invCondOf (P : Program) (c : Id) : Option (List Id × ICond) :=
  match lookup_ctor (Quotient.ctors P) c with
  | .Ok (.Constructor _ s ps) => match lookup_sort (Quotient.sorts P) s with
    | .Ok (.Sort _ _ (some i) _) => match lookup_fun (Quotient.funs P) i with
      | .Ok (.FunDef _ _ [x] _ _ b) => match toCond x b with
        | some ic => if ic.isBool then some (invFields ps, ic) else none
        | none => none
      | _ => none
    | _ => none
  | _ => none

theorem invCondOf_spec {P : Program} {c : Id} {fs : List Id} {ic : ICond} (h : invCondOf P c = some (fs, ic)) :
    ∃ k s ps n tps i eq f ftps x Us U b, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps) ∧
      lookup_sort (Quotient.sorts P) s = .Ok (.Sort n tps (some i) eq) ∧
      lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b) ∧ toCond x b = some ic ∧
      ic.isBool = true ∧ fs = invFields ps := by
  unfold invCondOf at h
  split at h
  · next k s ps hk =>
    split at h
    · next n tps i eq hs =>
      split at h
      · next f ftps x Us U b hf =>
        split at h
        · next ic' hb =>
          split at h
          · next hib =>
            cases h
            exact ⟨k, s, ps, n, tps, i, eq, f, ftps, x, Us, U, b, hk, hs, hf, hb, hib, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The condition `ic` on the fields `fs` of kinds `ks` selects only fields of integers and Booleans. -/
def readsOkB (ks : List LK) (fs : List Id) (ic : ICond) : Bool :=
  ic.sels.all fun f => match fieldPos fs f with
    | some j => match ks[j]? with
      | some .int | some .bool => true
      | _ => false
    | none => true

section
variable {K : CMap} {C : Codes} {CT : DCodes}

/-- The integers and Booleans are their own lowerings. -/
theorem ownVKs_prims : ∀ {ks : List LK} {vs vs' : List Value}, Own.VKs K C ks vs vs' CT →
    vs.length = ks.length ∧ vs'.length = ks.length ∧
      ∀ j : Nat, (ks[j]? = some LK.int ∨ ks[j]? = some LK.bool) → vs'[j]? = vs[j]?
  | [], [], [], _ => ⟨rfl, rfl, fun j h => by simp at h⟩
  | k :: ks, v :: vs, v' :: vs', h => by
    simp only [Own.VKs] at h
    obtain ⟨l1, l2, h3⟩ := ownVKs_prims h.2
    refine ⟨by simp [l1], by simp [l2], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
      rcases hj with rfl | rfl <;> simp only [Own.VK] at h <;> exact h.1.2
    | succ j => simpa using h3 j (by simpa using hj)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [Own.VKs] at h

/-- **A condition that reads only integers and Booleans gives the same of the fields and of their lowerings.** -/
theorem eval_lowered {ks : List LK} {fs : List Id} {ic : ICond} (hr : readsOkB ks fs ic = true)
    (hl : fs.length = ks.length) {vs vs' : List Value} (h : Own.VKs K C ks vs vs' CT) (c : Id) :
    ic.eval c fs vs' = ic.eval c fs vs := by
  obtain ⟨l1, l2, h3⟩ := ownVKs_prims h
  refine eval_congr ic fun f hf => field_congr (l2.trans hl.symm) (l1.trans hl.symm) fun j hj => ?_
  have := List.all_eq_true.mp hr f hf
  simp only [hj] at this
  refine h3 j ?_
  split at this <;> simp_all

end


/-- **The condition of the invariant of a sort holds of the fields of the constructions that have a type of the
sort.** -/
theorem cond_of_typed {O : Oracle} {P : Program} {c k s i : Id} {ps : List Param} {f : Id} {ftps : List Id} {x : Id}
    {Us : List Ty} {U : Ty} {b : Expr} {ic : ICond} (hO : O.Sound) (hT : O.Answered)
    (hk : lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps))
    {n0 : Id} {tps0 : List Id} {eq0 : Option Id}
    (hs : lookup_sort (Quotient.sorts P) s = .Ok (.Sort n0 tps0 (some i) eq0))
    (hi : lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b)) (hb : toCond x b = some ic)
    (hB : ic.isBool = true) {env : Env} {θ args : List Ty} {s' : Id} {xs : List Value}
    (h : O.has_type P env (.ADTV c θ xs) (.ADTType s' args) = true) :
    ic.eval c (invFields ps) xs = .Ok (.BoolV true) := by
  have h' := h
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h'
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [Quotient.ctors, Quotient.sorts, Quotient.funs] at hk hs hi
  simp only [hk] at h'
  split at h'
  · next n1 tps1 inv1 eq1 hs' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨rfl, -⟩, -, hinv⟩ := h'
    rw [hs] at hs'
    cases hs'
    simp only at hinv
    rw [(hT.so hO).invariant_holds _ _ _ _ _ (hT.wf (q := .invariant_holds _ _ _ _ _) hinv)] at hinv
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hinv
    obtain ⟨fuel, r, hr, hv⟩ := hinv
    rw [call] at hr
    split at hr
    · cases hr
    · simp only [hi, bind_all] at hr
      rw [eval_toCond (P := .Program funs ctors sorts is fe ft) (env := .Env (bind_types ftps args (env_types env)) [.Binding x (.ADTV c θ xs)]) (c := c) (θ := θ) (xs := xs) (by simp [env_vars, lookup_var]) ⟨k, _, hk⟩ b hb] at hr
      obtain ⟨bb, rfl⟩ := eval_isBool hB hr
      simp only [value_holds] at hv
      rw [hr, hv]
  · cases h'

/-! ## Parts -/

theorem _root_.Inox.Certify.PartIn.trans {D : List Data} {v w u : Value} {T U V : Ty} (h : PartIn D v T w U) :
    PartIn D w U u V → PartIn D v T u V := by
  intro h'
  induction h' with
  | self => exact h
  | field _ hc hw hf ih => exact .field ih hc hw hf
  | comp _ hw hU ih => exact .comp ih hw hU

/-- The conditions that hold of all parts of a value hold of all parts of its parts. -/
theorem _root_.Inox.Certify.InvDeep.sub {D : List Data} {is : List InvSig} {v w : Value} {T U : Ty} (h : InvDeep D is v T)
    (hp : PartIn D v T w U) : InvDeep D is w U :=
  fun i hi tps ws V h' => h i hi tps ws V (hp.trans h')


theorem forall₂_get_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {j : Nat} {x : α}, List.Forall₂ R xs ys → xs[j]? = some x →
      ∃ y, ys[j]? = some y ∧ R x y
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hr _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hr⟩
  | _ :: _, _ :: _, j + 1, _, .cons _ hs, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_get_left hs h

theorem forall₂_get_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {j : Nat} {y : β}, List.Forall₂ R xs ys → ys[j]? = some y →
      ∃ x, xs[j]? = some x ∧ R x y
  | _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons hr _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hr⟩
  | _ :: _, _ :: _, j + 1, _, .cons _ hs, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_get_right hs h

section
variable [FunTyping] [FunCodes]

omit [FunCodes] in
/-- A value of a datatype is a construction of one of its constructors, of fields of their types. -/
theorem hasV_adt_ty {D : List Data} {u : Value} {n : Id} (h : HasV D u (.ADTType n [])) :
    ∃ c vs d j fs, u = .ADTV c [] vs ∧ findCtor D c = some (d, j, fs) ∧ d.name = n ∧
      HasVs D vs (fs.map Prod.snd) := by
  cases u <;> simp only [HasV] at h
  obtain ⟨rfl, d, j, fs, h1, h2, h3⟩ := h
  exact ⟨_, _, d, j, fs, rfl, h1, h2, h3⟩

omit [FunCodes] in
/-- The type of a construction is the datatype of its constructor. -/
theorem hasV_adt_val {D : List Data} {c : Id} {tps : List Ty} {vs : List Value} {U : Ty}
    (h : HasV D (.ADTV c tps vs) U) :
    ∃ d j fs, U = .ADTType d.name [] ∧ tps = [] ∧ findCtor D c = some (d, j, fs) ∧ HasVs D vs (fs.map Prod.snd) := by
  cases U with
  | ADTType n args =>
    cases args with
    | nil =>
      simp only [HasV] at h
      obtain ⟨rfl, d, j, fs, h1, rfl, h3⟩ := h
      exact ⟨d, j, fs, rfl, rfl, h1, h3⟩
    | cons _ _ => simp only [HasV] at h
  | _ => simp only [HasV] at h


/-- **The parts of values of a type that are the same SMT value are the same SMT values**, along the same
fields and components. -/
theorem partIn_trV {D : List Data} (hD : DataOk D) {v v' : Value} {T : Ty} (hv : HasV D v T) (hv' : HasV D v' T)
    (he : trV D v = trV D v') {u : Value} {U : Ty} (h : PartIn D v' T u U) :
    ∃ u0, PartIn D v T u0 U ∧ HasV D u0 U ∧ HasV D u U ∧ trV D u0 = trV D u := by
  induction h with
  | self => exact ⟨v, .self, hv, hv', he⟩
  | @field c us d i j fs w f _ hc hw hf ih =>
    obtain ⟨u0, p0, h0, h1, e⟩ := ih
    obtain ⟨d1, i1, fs1, -, -, hc1, hvs⟩ := hasV_adt_val h1
    rw [hc] at hc1
    cases hc1
    obtain ⟨c0, us0, d0, i0, fs0, rfl, hc0, -, hvs0⟩ := hasV_adt_ty h0
    have l0 := (hasVs_iff.mp hvs0).length_eq
    have l1 := (hasVs_iff.mp hvs).length_eq
    simp only [List.length_map] at l0 l1
    obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc0 hc l0 l1).mp e
    rw [hc] at hc0
    cases hc0
    have hf' : (fs.map Prod.snd)[j]? = some f.2 := by simp [hf]
    obtain ⟨w0, hw0, hh0⟩ := forall₂_get_right (hasVs_iff.mp hvs0) hf'
    obtain ⟨T1, hT1, hh⟩ := forall₂_get_left (hasVs_iff.mp hvs) hw
    rw [hf'] at hT1
    cases hT1
    refine ⟨w0, .field p0 hc hw0 hf, hh0, hh, ?_⟩
    have := congrArg (·[j]?) hm
    simp only [List.getElem?_map, hw0, hw, Option.map_some, Option.some.injEq] at this
    exact this
  | @comp us Ts j w U _ hw hU ih =>
    obtain ⟨u0, p0, h0, h1, e⟩ := ih
    cases u0 <;> simp only [HasV] at h0
    rename_i us0
    simp only [HasV] at h1
    have hm := (trV_tuple_eq hD h0.1 (hasVs_iff.mp h0.2) (hasVs_iff.mp h1.2)).mp e
    obtain ⟨w0, hw0, hh0⟩ := forall₂_get_right (hasVs_iff.mp h0.2) hU
    obtain ⟨T1, hT1, hh⟩ := forall₂_get_left (hasVs_iff.mp h1.2) hw
    rw [hU] at hT1
    cases hT1
    refine ⟨w0, .comp p0 hw0 hU, hh0, hh, ?_⟩
    have := congrArg (·[j]?) hm
    simp only [List.getElem?_map, hw0, hw, Option.map_some, Option.some.injEq] at this
    exact this

/-- The conditions `is` select fields of integers and Booleans of the constructors of `D`. -/
def SigTys (D : List Data) (is : List InvSig) : Prop :=
  ∀ i ∈ is, ∀ d j fs, findCtor D i.ctor = some (d, j, fs) → i.fields.length = fs.length ∧
    ∀ f ∈ i.cond.sels, ∀ p, fieldPos i.fields f = some p →
      ∃ g T, fs[p]? = some (g, T) ∧ (T = .IntegerType ∨ T = .BooleanType)

/-- Integers and Booleans that are the same SMT value are the same. -/
theorem prim_trV {D : List Data} {w w0 : Value} {T : Ty} (hT : T = .IntegerType ∨ T = .BooleanType)
    (h : HasV D w T) (h0 : HasV D w0 T) (e : trV D w0 = trV D w) : w0 = w := by
  rcases hT with rfl | rfl <;>
    cases w <;> simp only [HasV] at h <;> cases w0 <;> simp only [HasV] at h0 <;> simp only [trV] at e <;> simp_all

/-- **The conditions hold of the parts of a value where they hold of those of one of the same type that is the
same SMT value**, as they select integers and Booleans only. -/
theorem _root_.Inox.Certify.InvDeep.of_trV {D : List Data} {is : List InvSig} (hD : DataOk D) (hs : SigTys D is)
    {v v' : Value} {T : Ty} (hv : HasV D v T) (hv' : HasV D v' T) (he : trV D v = trV D v')
    (hi : InvDeep D is v T) : InvDeep D is v' T := by
  intro i hi' tps ws U hp
  obtain ⟨u0, p0, h0, h1, e⟩ := partIn_trV hD hv hv' he hp
  obtain ⟨d, j, fs, rfl, rfl, hc, hvs⟩ := hasV_adt_val h1
  obtain ⟨c0, ws0, d0, j0, fs0, rfl, hc0, -, hvs0⟩ := hasV_adt_ty h0
  have l0 := (hasVs_iff.mp hvs0).length_eq
  have l1 := (hasVs_iff.mp hvs).length_eq
  simp only [List.length_map] at l0 l1
  obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc0 hc l0 l1).mp e
  rw [hc] at hc0
  cases hc0
  have h2 := hi i hi' [] ws0 _ p0
  obtain ⟨hl, hsel⟩ := hs i hi' d j fs hc
  rw [← h2]
  refine eval_congr _ fun f hf => field_congr (l1.trans hl.symm) (l0.trans hl.symm) fun p hp => ?_
  obtain ⟨g, T, hfp, hT⟩ := hsel f hf p hp
  have hf' : (fs.map Prod.snd)[p]? = some T := by simp [hfp]
  obtain ⟨w0, hw0, hh0⟩ := forall₂_get_right (hasVs_iff.mp hvs0) hf'
  obtain ⟨w, hw, hh⟩ := forall₂_get_right (hasVs_iff.mp hvs) hf'
  have := congrArg (·[p]?) hm
  simp only [List.getElem?_map, hw0, hw, Option.map_some, Option.some.injEq] at this
  rw [hw, hw0, prim_trV hT hh hh0 this]

end

section
variable {K : CMap} {C : Codes} {CT : DCodes}

theorem vks_lengthI : ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT →
    vs.length = ks.length ∧ vs'.length = ks.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_lengthI h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [VKs] at h

theorem vks_getI : ∀ {ks : List LK} {vs vs' : List Value} {p : Nat} {k : LK} {v' : Value}, VKs K C ks vs vs' CT →
    ks[p]? = some k → vs'[p]? = some v' → ∃ v, vs[p]? = some v ∧ VK K C k v v' CT
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, 0, _, _, h, h1, h2 => by
    simp only [VKs] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact ⟨_, rfl, h.1⟩
  | _ :: _, _ :: _, _ :: _, p + 1, _, _, h, h1, h2 => by
    simp only [VKs] at h
    simp only [List.getElem?_cons_succ] at h1 h2 ⊢
    exact vks_getI h.2 h1 h2
  | _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [VKs] at h

/-- The integers and Booleans are their own lowerings. -/
theorem vks_primsI : ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT →
    ∀ j : Nat, (ks[j]? = some LK.int ∨ ks[j]? = some LK.bool) → vs'[j]? = vs[j]?
  | [], [], [], _ => fun j h => by simp at h
  | k :: ks, v :: vs, v' :: vs', h => by
    simp only [VKs] at h
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
      rcases hj with rfl | rfl <;> simp only [VK] at h <;> exact h.1.2
    | succ j => simpa using vks_primsI h.2 j (by simpa using hj)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- **A condition that reads only integers and Booleans gives the same of the fields and of their lowerings**
(`VKs`). -/
theorem eval_lowered_vks {ks : List LK} {fs : List Id} {ic : ICond} (hr : readsOkB ks fs ic = true)
    (hl : fs.length = ks.length) {vs vs' : List Value} (h : VKs K C ks vs vs' CT) (c : Id) :
    ic.eval c fs vs' = ic.eval c fs vs := by
  obtain ⟨l1, l2⟩ := vks_lengthI h
  refine eval_congr ic fun f hf => field_congr (l2.trans hl.symm) (l1.trans hl.symm) fun j hj => ?_
  have := List.all_eq_true.mp hr f hf
  simp only [hj] at this
  refine vks_primsI h j ?_
  split at this <;> simp_all

end

/-- The first step to a part of a value: it is the value, or a part of one of its fields or components. -/
theorem _root_.Inox.Certify.PartIn.first {D : List Data} {v u : Value} {T U : Ty} (h : PartIn D v T u U) :
    (u = v ∧ U = T) ∨
    (∃ (c : Id) (vs : List Value) (d : Data) (j : Nat) (fs : List (Id × Ty)) (p : Nat) (w : Value) (f : Id × Ty),
      v = .ADTV c [] vs ∧ T = .ADTType d.name [] ∧ findCtor D c = some (d, j, fs) ∧
      vs[p]? = some w ∧ fs[p]? = some f ∧ PartIn D w f.2 u U) ∨
    (∃ (vs : List Value) (Ts : List Ty) (p : Nat) (w : Value) (W : Ty), v = .TupleV vs ∧ T = .TupleType Ts ∧ vs[p]? = some w ∧ Ts[p]? = some W ∧ PartIn D w W u U) := by
  induction h with
  | self => exact .inl ⟨rfl, rfl⟩
  | @field c us d i j fs w f _ hc hw hf ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨c', vs', d', j', fs', p', w', f', e1, e2, hc', hw', hf', hp'⟩ |
      ⟨vs', Ts', p', w', W', e1, e2, hw', hW', hp'⟩
    · exact .inr (.inl ⟨c, us, d, i, fs, j, w, f, rfl, rfl, hc, hw, hf, .self⟩)
    · exact .inr (.inl ⟨c', vs', d', j', fs', p', w', f', e1, e2, hc', hw', hf', .field hp' hc hw hf⟩)
    · exact .inr (.inr ⟨vs', Ts', p', w', W', e1, e2, hw', hW', .field hp' hc hw hf⟩)
  | @comp us Ts j w U _ hw hU ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨c', vs', d', j', fs', p', w', f', e1, e2, hc', hw', hf', hp'⟩ |
      ⟨vs', Ts', p', w', W', e1, e2, hw', hW', hp'⟩
    · exact .inr (.inr ⟨us, Ts, j, w, U, rfl, rfl, hw, hU, .self⟩)
    · exact .inr (.inl ⟨c', vs', d', j', fs', p', w', f', e1, e2, hc', hw', hf', .comp hp' hw hU⟩)
    · exact .inr (.inr ⟨vs', Ts', p', w', W', e1, e2, hw', hW', .comp hp' hw hU⟩)

/-- The conditions hold of the parts of a construction where they hold of it and of the parts of its fields. -/
theorem _root_.Inox.Certify.InvDeep.adt {D : List Data} {is : List InvSig} {c : Id} {vs : List Value} {d : Data}
    {j : Nat} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, j, fs))
    (hself : ∀ i ∈ is, i.ctor = c → i.cond.eval i.src i.fields vs = .Ok (.BoolV true))
    (hfs : ∀ (p : Nat) (w : Value) (f : Id × Ty), vs[p]? = some w → fs[p]? = some f → InvDeep D is w f.2) :
    InvDeep D is (.ADTV c [] vs) (.ADTType d.name []) := by
  intro i hi tps ws U hp
  rcases hp.first with ⟨e, -⟩ | ⟨c', vs', d', j', fs', p, w, f, e1, -, hc', hw, hf, hp'⟩ | ⟨_, _, _, _, _, e1, -⟩
  · cases e
    exact hself i hi rfl
  · cases e1
    rw [hc] at hc'
    cases hc'
    exact hfs p w f hw hf i hi tps ws U hp'
  · cases e1

/-- The conditions hold of the parts of a tuple where they hold of the parts of its components. -/
theorem _root_.Inox.Certify.InvDeep.tuple {D : List Data} {is : List InvSig} {vs : List Value} {Ts : List Ty}
    (hfs : ∀ (p : Nat) (w : Value) (W : Ty), vs[p]? = some w → Ts[p]? = some W → InvDeep D is w W) :
    InvDeep D is (.TupleV vs) (.TupleType Ts) := by
  intro i hi tps ws U hp
  rcases hp.first with ⟨e, -⟩ | ⟨_, _, _, _, _, _, _, _, e1, -⟩ | ⟨vs', Ts', p, w, W, e1, e2, hw, hW, hp'⟩
  · cases e
  · cases e1
  · cases e1
    cases e2
    exact hfs p w W hw hW i hi tps ws U hp'

/-- The conditions hold of the parts of a value that is neither a construction nor a tuple. -/
theorem _root_.Inox.Certify.InvDeep.leaf {D : List Data} {is : List InvSig} {v : Value} {T : Ty}
    (h1 : ∀ c tps vs, v ≠ .ADTV c tps vs) (h2 : ∀ vs, v ≠ .TupleV vs) : InvDeep D is v T := by
  intro i hi tps ws U hp
  rcases hp.first with ⟨e, -⟩ | ⟨_, _, _, _, _, _, _, _, e1, -⟩ | ⟨_, _, _, _, _, e1, -⟩
  · exact absurd e.symm (h1 _ _ _)
  · exact absurd e1 (h1 _ _ _)
  · exact absurd e1 (h2 _)

theorem has_tuple_getI {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value} {p : Nat} {k : LK} {v : Value}, Has T Cd (.tuple ks) (.TupleV vs) →
      ks[p]? = some k → vs[p]? = some v → Has T Cd k v
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _, .tupleCons h _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact h
  | _ :: _, _ :: _, p + 1, _, _, .tupleCons _ hr, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    exact has_tuple_getI hr h1 h2

theorem mem_zip_get {α β : Type} {xs : List α} {ys : List β} {p : α × β} (hp : p ∈ xs.zip ys) :
    ∃ j : Nat, xs[j]? = some p.1 ∧ ys[j]? = some p.2 := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hp
  simp only [List.length_zip] at hj
  refine ⟨j, ?_, ?_⟩ <;> rw [← e, List.getElem_zip]
  · exact List.getElem?_eq_getElem (by omega)
  · exact List.getElem?_eq_getElem (by omega)

end Inox.Joined
