/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.Lowered.Kinds
public import Inox.FEq
import all Inox.Semantics

@[expose] public section


/-!
# An evaluator of constants

Inox evaluates the ground terms of an input before it solves it, such as `(= (abs (pair 1 2))
(abs (pair 2 1)))` for a quotient of pairs by their order. `cev` computes such a term, and calls the
equivalence of a quotient where it compares two values of one (`ceq`). It needs no assumption of the
equivalence, as it runs it as the semantics does: `cev_ok` proves that a term that has a value in the
semantics, with any fuel, has the one that `cev` computes.

`constCheck` is the check of a step of `evaluate` by this evaluator, and `constCheck_refines` its proof.
-/

namespace Inox.Constants

open Inox.Semantics Inox.Bridge Inox.FMono Inox.Simplified

set_option linter.unusedSectionVars false

/-- The value of a result, if it is one. -/
def okOf {α : Type} : Result α → Option α
  | .Ok v => some v
  | _ => none

theorem okOf_some {α : Type} {r : Result α} {v : α} (h : okOf r = some v) : r = .Ok v := by
  cases r <;> simp_all [okOf]

/-- The conjunction of the values of `f`, up to the first that is `false`. -/
def candBy (f : Expr → Option Value) : List Expr → Option Value
  | [] => some (.BoolV true)
  | e :: es => match f e with
    | some (.BoolV true) => candBy f es
    | some (.BoolV false) => some (.BoolV false)
    | _ => none

/-- The disjunction of the values of `f`, up to the first that is `true`. -/
def corBy (f : Expr → Option Value) : List Expr → Option Value
  | [] => some (.BoolV false)
  | e :: es => match f e with
    | some (.BoolV false) => corBy f es
    | some (.BoolV true) => some (.BoolV true)
    | _ => none

/-- The values of `f` of each expression. -/
def clistBy (f : Expr → Option Value) : List Expr → Option (List Value)
  | [] => some []
  | e :: es => match f e, clistBy f es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Whether the values are equal in pairs. -/
def ceqsBy (eq : Value → Value → Option Bool) : List Value → List Value → Option Bool
  | [], [] => some true
  | [], _ :: _ => some false
  | _ :: _, [] => some false
  | x :: xs, y :: ys => match eq x y with
    | some true => ceqsBy eq xs ys
    | some false => some false
    | none => none

/-- Whether one of the values is equal to `v`. -/
def cmemBy (eq : Value → Value → Option Bool) : List Value → Value → Option Bool
  | [], _ => some false
  | x :: xs, v => match eq x v with
    | some true => some true
    | some false => cmemBy eq xs v
    | none => none

/-- Whether each of the values is equal to one of `ys`. -/
def csubBy (eq : Value → Value → Option Bool) : List Value → List Value → Option Bool
  | [], _ => some true
  | x :: xs, ys => match cmemBy eq ys x with
    | some true => csubBy eq xs ys
    | some false => some false
    | none => none

/-- The value of the first entry whose key is equal to `k`, and `d` where there is none. -/
def cgetBy (eq : Value → Value → Option Bool) : List MapEntry → Value → Value → Option Value
  | [], _, d => some d
  | .MapEntry x v :: xs, k, d => match eq x k with
    | some true => some v
    | some false => cgetBy eq xs k d
    | none => none

/-- The entries without the first one whose key is equal to `k`. -/
def cremBy (eq : Value → Value → Option Bool) : List MapEntry → Value → Option (List MapEntry)
  | [], _ => some []
  | .MapEntry x v :: xs, k => match eq x k with
    | some true => cremBy eq xs k
    | some false => (cremBy eq xs k).map (.MapEntry x v :: ·)
    | none => none

/-- Two values of a primitive kind, compared. -/
def primEqV : Value → Value → Option Bool
  | .IntV i, .IntV j => some (decide (i = j))
  | .BoolV i, .BoolV j => some (decide (i = j))
  | .UnitV, .UnitV => some true
  | .CharV i, .CharV j => some (decide (i = j))
  | .StringV i, .StringV j => some (decide (i = j))
  | _, _ => none

mutual
/-- The value of the expression `e` of the program `P` where its variables have the values `bs`, within
`n` nested expressions and calls, if it is computed. -/
def cev (P : Program) : Nat → List Binding → Expr → Option Value
  | 0, _, _ => none
  | n + 1, bs, e => match e with
    | .Variable x => okOf (lookup_var bs x)
    | .IntegerLiteral i => some (.IntV i)
    | .BooleanLiteral b => some (.BoolV b)
    | .UnitLiteral => some .UnitV
    | .CharLiteral c => some (.CharV c)
    | .StringLiteral s => some (.StringV s)
    | .Assume _ b => cev P n bs b
    | .Let x a b => match cev P n bs a with
      | some v => cev P n (.Binding x v :: bs) b
      | none => none
    | .IfExpr c a b => match cev P n bs c with
      | some (.BoolV true) => cev P n bs a
      | some (.BoolV false) => cev P n bs b
      | _ => none
    | .Not a => match cev P n bs a with
      | some (.BoolV b) => some (.BoolV (!b))
      | _ => none
    | .Implies a b => match cev P n bs a with
      | some (.BoolV false) => some (.BoolV true)
      | some (.BoolV true) => match cev P n bs b with
        | some (.BoolV b) => some (.BoolV b)
        | _ => none
      | _ => none
    | .And es => candBy (cev P n bs) es
    | .Or es => corBy (cev P n bs) es
    | .Equals a b => match cev P n bs a, cev P n bs b with
      | some v, some w => (ceq P n v w).map .BoolV
      | _, _ => none
    | .Plus a b => match cev P n bs a, cev P n bs b with
      | some v, some w => okOf (arith_plus v w)
      | _, _ => none
    | .Minus a b => match cev P n bs a, cev P n bs b with
      | some v, some w => okOf (arith_minus v w)
      | _, _ => none
    | .Times a b => match cev P n bs a, cev P n bs b with
      | some v, some w => okOf (arith_times v w)
      | _, _ => none
    | .LessThan a b => match cev P n bs a, cev P n bs b with
      | some v, some w => (okOf (arith_lt v w)).map .BoolV
      | _, _ => none
    | .GreaterThan a b => match cev P n bs a, cev P n bs b with
      | some v, some w => (okOf (arith_lt w v)).map .BoolV
      | _, _ => none
    | .LessEquals a b => match cev P n bs a, cev P n bs b with
      | some v, some w => (okOf (arith_le v w)).map .BoolV
      | _, _ => none
    | .GreaterEquals a b => match cev P n bs a, cev P n bs b with
      | some v, some w => (okOf (arith_le w v)).map .BoolV
      | _, _ => none
    | .Tuple es => (clistBy (cev P n bs) es).map .TupleV
    | .TupleSelect a i => match cev P n bs a with
      | some (.TupleV vs) => okOf (nth vs i)
      | _ => none
    | .ADT c tps es => if Inox.Lowered.closedTys tps then
        (clistBy (cev P n bs) es).map (.ADTV c (erase_all tps)) else none
    | .IsConstructor a c => match cev P n bs a with
      | some (.ADTV d _ _) => some (.BoolV (decide (c = d)))
      | _ => none
    | .ADTSelector a sel => match cev P n bs a with
      | some (.ADTV c _ vs) => match P with
        | .Program _ cs _ _ _ _ => match lookup_ctor cs c with
          | .Ok (.Constructor _ _ fs) => okOf (select_field fs vs sel)
          | _ => none
      | _ => none
    | .FunctionInvocation f _ es => match clistBy (cev P n bs) es with
      | some vs => ccall P n f vs
      | none => none
    | .FiniteSet [] T => if Inox.Lowered.closedTy T then some (.SetV T []) else none
    | .SetAdd s a => match cev P n bs s, cev P n bs a with
      | some (.SetV T xs), some v => if contains_function v then none else
          match cmemBy (ceq P n) (without_functions xs) v with
          | some true => some (.SetV T xs)
          | some false => some (.SetV T (v :: xs))
          | none => none
      | _, _ => none
    | .ElementOfSet a s => match cev P n bs a, cev P n bs s with
      | some v, some (.SetV _ xs) => (cmemBy (ceq P n) xs v).map .BoolV
      | _, _ => none
    | .FiniteMap [] d K V => if Inox.Lowered.closedTy K && Inox.Lowered.closedTy V then
        (cev P n bs d).map (.MapV K V []) else none
    | .MapApply m k => match cev P n bs m, cev P n bs k with
      | some (.MapV _ _ xs d), some k => cgetBy (ceq P n) xs k d
      | _, _ => none
    | .MapUpdated m k v => match cev P n bs m, cev P n bs k, cev P n bs v with
      | some (.MapV K V xs d), some k, some v =>
        (cremBy (ceq P n) xs k).map fun ys => .MapV K V (.MapEntry k v :: ys) d
      | _, _, _ => none
    | _ => none
/-- The value of the call of the function `f` at the values `vs`. -/
def ccall (P : Program) : Nat → Id → List Value → Option Value
  | 0, _, _ => none
  | n + 1, f, vs => match P with
    | .Program fs _ _ _ _ _ => match lookup_fun fs f with
      | .Ok (.FunDef _ _ ps _ _ b) => match bind_all ps vs with
        | .Ok bs => cev P n bs b
        | _ => none
      | _ => none
/-- Whether the semantics finds the two values equal: those of a quotient by its equivalence. -/
def ceq (P : Program) : Nat → Value → Value → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => match a, b with
    | .TupleV xs, .TupleV ys => ceqsBy (ceq P n) xs ys
    | .SetV _ xs, .SetV _ ys => match csubBy (ceq P n) xs ys with
      | some true => csubBy (ceq P n) ys xs
      | some false => some false
      | none => none
    | .ADTV c _ xs, .ADTV d _ ys => match sort_equality P c with
      | none => if c = d then ceqsBy (ceq P n) xs ys else some false
      | some f => match xs, ys with
        | [x], [y] => match ccall P n f [x, y] with
          | some (.BoolV r) => some r
          | _ => none
        | _, _ => none
    | a, b => primEqV a b
end

section
variable {O : Oracle} {P : Program} {n : Nat}

/-- The variables of `bs` have their values in `env`. -/
def Fits (bs : List Binding) (env : Env) : Prop :=
  ∀ x v, lookup_var bs x = .Ok v → lookup_var (env_vars env) x = .Ok v

theorem Fits.bind {bs : List Binding} {env : Env} (h : Fits bs env) (x : Id) (v : Value) :
    Fits (.Binding x v :: bs) (env_bind env x v) := by
  cases env with
  | Env tys vs =>
  intro y w hy
  simp only [env_bind, env_vars, lookup_var] at hy ⊢
  split at hy
  · next hc => rw [dite_eq_left hc]; exact hy
  · next hc => rw [dite_eq_right hc]; exact h y w hy

/-- The comparison `eq` gives the results of the semantics. -/
def EqOk (O : Oracle) (P : Program) (eq : Value → Value → Option Bool) : Prop :=
  ∀ {a b r fuel r'}, eq a b = some r → O.value_eq P fuel a b = .Ok r' → r' = r

theorem ceqsBy_ok (hO : O.Sound) {eq : Value → Value → Option Bool} (h : EqOk O P eq) {fuel : Int} :
    ∀ {xs ys : List Value} {r r' : Bool}, ceqsBy eq xs ys = some r → O.values_eq P fuel xs ys = .Ok r' →
      r' = r
  | [], [], _, _, h1, h2 => by rw [hO.values_eq] at h2; cases h1; cases h2; rfl
  | [], _ :: _, _, _, h1, h2 => by rw [hO.values_eq] at h2; cases h1; cases h2; rfl
  | _ :: _, [], _, _, h1, h2 => by rw [hO.values_eq] at h2; cases h1; cases h2; rfl
  | x :: xs, y :: ys, r, r', h1, h2 => by
    rw [hO.values_eq] at h2
    dsimp only at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    simp only [ceqsBy] at h1
    split at h1
    · next he =>
      cases h he hs
      exact ceqsBy_ok hO h h1 (by simpa using h2)
    · next he =>
      cases h he hs
      cases h1
      simpa using h2.symm
    · cases h1

theorem cmemBy_ok (hO : O.Sound) {eq : Value → Value → Option Bool} (h : EqOk O P eq) {fuel : Int}
    {v : Value} : ∀ {xs : List Value} {r r' : Bool}, cmemBy eq xs v = some r →
      O.set_contains P fuel xs v = .Ok r' → r' = r
  | [], _, _, h1, h2 => by rw [hO.set_contains] at h2; cases h1; cases h2; rfl
  | x :: xs, r, r', h1, h2 => by
    rw [hO.set_contains] at h2
    dsimp only at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    simp only [cmemBy] at h1
    split at h1
    · next he =>
      cases h he hs
      cases h1
      simpa using h2.symm
    · next he =>
      cases h he hs
      exact cmemBy_ok hO h h1 (by simpa using h2)
    · cases h1

theorem csubBy_ok (hO : O.Sound) {eq : Value → Value → Option Bool} (h : EqOk O P eq) {fuel : Int}
    {ys : List Value} : ∀ {xs : List Value} {r r' : Bool}, csubBy eq xs ys = some r →
      O.subset P fuel xs ys = .Ok r' → r' = r
  | [], _, _, h1, h2 => by rw [hO.subset] at h2; cases h1; cases h2; rfl
  | x :: xs, r, r', h1, h2 => by
    rw [hO.subset] at h2
    dsimp only at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    simp only [csubBy] at h1
    split at h1
    · next he =>
      cases cmemBy_ok hO h he hs
      exact csubBy_ok hO h h1 (by simpa using h2)
    · next he =>
      cases cmemBy_ok hO h he hs
      cases h1
      simpa using h2.symm
    · cases h1

theorem cgetBy_ok (hO : O.Sound) {eq : Value → Value → Option Bool} (h : EqOk O P eq) {fuel : Int}
    {k d : Value} : ∀ {xs : List MapEntry} {r r' : Value}, cgetBy eq xs k d = some r →
      O.map_get P fuel xs k d = .Ok r' → r' = r
  | [], _, _, h1, h2 => by rw [hO.map_get] at h2; cases h1; cases h2; rfl
  | .MapEntry x v :: xs, r, r', h1, h2 => by
    rw [hO.map_get] at h2
    dsimp only at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    simp only [cgetBy] at h1
    split at h1
    · next he =>
      cases h he hs
      cases h1
      simpa using h2.symm
    · next he =>
      cases h he hs
      exact cgetBy_ok hO h h1 (by simpa using h2)
    · cases h1

theorem cremBy_ok {eq : Value → Value → Option Bool} (h : EqOk O P eq) {fuel : Int} {k : Value} :
    ∀ {xs : List MapEntry} {r r' : List MapEntry}, cremBy eq xs k = some r →
      map_remove O P fuel xs k = .Ok r' → r' = r
  | [], _, _, h1, h2 => by rw [map_remove] at h2; cases h1; cases h2; rfl
  | .MapEntry x v :: xs, r, r', h1, h2 => by
    rw [map_remove] at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    simp only [cremBy] at h1
    split at h1
    · next he =>
      cases h he hs
      exact cremBy_ok h h1 (by simpa using h2)
    · next he =>
      cases h he hs
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [Bool.false_eq_true, dite_false] at h2
      (split at h2 <;> try contradiction)
      next zs hz =>
      cases h2
      rw [cremBy_ok h hy hz]
    · cases h1

section
variable {qa : Question → Bool} {g : Bool} {fuel : Int} {env : Env} {f : Expr → Option Value}
  (h : ∀ {e w v}, f e = some w → eval_with O qa P g fuel env e = .Ok v → v = w)
include h

theorem clistBy_ok : ∀ {es : List Expr} {ws vs : List Value}, clistBy f es = some ws →
    eval_list_with O qa P g fuel env es = .Ok vs → vs = ws
  | [], _, _, h1, h2 => by rw [eval_list_with] at h2; cases h1; cases h2; rfl
  | e :: es, ws, vs, h1, h2 => by
    rw [eval_list_with] at h2
    (split at h2 <;> try contradiction)
    next v hv =>
    (split at h2 <;> try contradiction)
    next vs' hvs =>
    cases h2
    simp only [clistBy] at h1
    split at h1
    · next w ws' hw hws =>
      cases h1
      rw [h hw hv, clistBy_ok hws hvs]
    · cases h1

theorem candBy_ok : ∀ {es : List Expr} {w v : Value}, candBy f es = some w →
    eval_and_with O qa P g fuel env es = .Ok v → v = w
  | [], _, _, h1, h2 => by rw [eval_and_with] at h2; cases h1; cases h2; rfl
  | e :: es, w, v, h1, h2 => by
    rw [eval_and_with, eval_bool_with] at h2
    cases hv : eval_with O qa P g fuel env e with
    | Stuck | OutOfFuel => rw [hv] at h2; cases h2
    | Ok u =>
      rw [hv] at h2
      simp only [candBy] at h1
      split at h1
      · next hw =>
        cases h hw hv
        exact candBy_ok h1 (by simpa using h2)
      · next hw =>
        cases h hw hv
        cases h1
        simpa using h2.symm
      · cases h1

theorem corBy_ok : ∀ {es : List Expr} {w v : Value}, corBy f es = some w →
    eval_or_with O qa P g fuel env es = .Ok v → v = w
  | [], _, _, h1, h2 => by rw [eval_or_with] at h2; cases h1; cases h2; rfl
  | e :: es, w, v, h1, h2 => by
    rw [eval_or_with, eval_bool_with] at h2
    cases hv : eval_with O qa P g fuel env e with
    | Stuck | OutOfFuel => rw [hv] at h2; cases h2
    | Ok u =>
      rw [hv] at h2
      simp only [corBy] at h1
      split at h1
      · next hw =>
        cases h hw hv
        exact corBy_ok h1 (by simpa using h2)
      · next hw =>
        cases h hw hv
        cases h1
        simpa using h2.symm
      · cases h1

end


/-- The functions, constructors and sorts of a program, which are what `cev` reads of it. -/
def core : Program → Program
  | .Program fs cs ss _ _ _ => .Program fs cs ss [] .NoFunctionEquality .PartialFunctions

theorem sort_equality_core (c : Id) : sort_equality (core P) c = sort_equality P c := by
  cases P; rfl

/-- What `cev`, `ccall` and `ceq` compute within `n` nested calls is what the semantics gives. -/
structure EvOk (O : Oracle) (P : Program) (n : Nat) : Prop where
  ev : ∀ {qa g fuel env bs e w v}, Fits bs env → cev (core P) n bs e = some w →
    eval_with O qa P g fuel env e = .Ok v → v = w
  call : ∀ {qa g fuel f tps tys vs w v}, ccall (core P) n f vs = some w →
    call_with O qa P g fuel f tps tys vs = .Ok v → v = w
  eq : EqOk O P (ceq (core P) n)

theorem call_step (hE : ∀ {qa g fuel env bs e w v}, Fits bs env → cev (core P) n bs e = some w →
      eval_with O qa P g fuel env e = .Ok v → v = w)
    {qa : Question → Bool} {g : Bool} {fuel : Int} {f : Id} {tps : List Ty} {tys : List TypeBinding}
    {vs : List Value} {w v : Value} (h1 : ccall (core P) (n + 1) f vs = some w)
    (h2 : call_with O qa P g fuel f tps tys vs = .Ok v) : v = w := by
  rw [call_with] at h2
  split at h2
  · cases h2
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [core, ccall] at h1
  dsimp only at h2
  split at h1
  · next hl =>
    rw [hl] at h2
    dsimp only at h2
    split at h1
    · next bs hb =>
      rw [hb] at h2
      exact hE (bs := bs) (fun _ _ h => by simpa only [env_vars] using h) h1 h2
    · cases h1
  · cases h1

theorem eq_step (hO : O.Sound) (hI : EvOk O P n) : EqOk O P (ceq (core P) (n + 1)) := by
  intro a b r fuel r' h1 h2
  rw [hO.value_eq] at h2
  unfold ceq at h1
  simp only [sort_equality_core] at h1
  split at h1
  · exact ceqsBy_ok hO hI.eq h1 h2
  · dsimp only at h2
    (split at h2 <;> try contradiction)
    next same hs =>
    split at h1
    · next he =>
      cases csubBy_ok hO hI.eq he hs
      exact csubBy_ok hO hI.eq h1 (by simpa using h2)
    · next he =>
      cases csubBy_ok hO hI.eq he hs
      cases h1
      simpa using h2.symm
    · cases h1
  · dsimp only at h2
    split at h1
    · next hq =>
      rw [hq] at h2
      dsimp only at h2
      split at h1
      · next hc => exact ceqsBy_ok hO hI.eq h1 (by simpa [hc] using h2)
      · next hc =>
        cases h1
        simpa [hc] using h2.symm
    · next f hq =>
      rw [hq] at h2
      split at h1
      · next x y =>
        dsimp only at h2
        split at h1
        · next b hb =>
          cases h1
          (split at h2 <;> try contradiction)
          next v hv =>
          rw [← call_with_answer_eq] at hv
          cases hI.call hb hv
          simpa using h2.symm
        · cases h1
      · cases h1
  · unfold primEqV at h1
    split at h1 <;> cases h1 <;> simp_all

theorem bool_ok {qa : Question → Bool} {g : Bool} {fuel : Int} {env : Env} {e : Expr} {r : Bool}
    (h : eval_bool_with O qa P g fuel env e = .Ok r) : eval_with O qa P g fuel env e = .Ok (.BoolV r) := by
  rw [eval_bool_with] at h
  (split at h <;> try contradiction)
  next v hv =>
  (split at h <;> try contradiction)
  cases h; exact hv

theorem set_ok {qa : Question → Bool} {g : Bool} {fuel : Int} {env : Env} {e : Expr} {s : Value}
    (h : eval_set_with O qa P g fuel env e = .Ok s) : eval_with O qa P g fuel env e = .Ok s := by
  rw [eval_set_with] at h
  (split at h <;> try contradiction)
  next v hv =>
  (split at h <;> try contradiction)
  cases h; exact hv

theorem ev_step (hO : O.Sound) (hI : EvOk O P n) {qa : Question → Bool} {g : Bool} {fuel : Int}
    {env : Env} {bs : List Binding} {e : Expr} {w v : Value} (hF : Fits bs env)
    (h1 : cev (core P) (n + 1) bs e = some w) (h2 : eval_with O qa P g fuel env e = .Ok v) : v = w := by
  have ih : ∀ {e w v}, cev (core P) n bs e = some w → eval_with O qa P g fuel env e = .Ok v → v = w :=
    fun h h' => hI.ev hF h h'
  unfold cev at h1
  split at h1
  all_goals (rw [eval_with.eq_def] at h2; dsimp only at h2)
  case h_1 x =>
    have := hF x w (okOf_some h1)
    rw [h2] at this; cases this; rfl
  case h_2 | h_3 | h_4 | h_5 | h_6 => cases h1; cases h2; rfl
  case h_7 =>
    (split at h2 <;> try contradiction)
    split at h2
    · exact ih h1 h2
    · cases h2
  case h_8 x a b =>
    split at h1
    · next a ha =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      cases ih ha ha'
      exact hI.ev (hF.bind x a) h1 h2
    · cases h1
  case h_9 =>
    (split at h2 <;> try contradiction)
    next r hr =>
    split at h1
    · next hc => cases ih hc (bool_ok hr); exact ih h1 (by simpa using h2)
    · next hc => cases ih hc (bool_ok hr); exact ih h1 (by simpa using h2)
    · cases h1
  case h_10 =>
    (split at h2 <;> try contradiction)
    next r hr =>
    split at h1
    · next hc => cases ih hc (bool_ok hr); cases h1; cases h2; rfl
    · cases h1
  case h_11 =>
    (split at h2 <;> try contradiction)
    next r hr =>
    split at h1
    · next hc => cases ih hc (bool_ok hr); cases h1; simpa using h2.symm
    · next hc =>
      cases ih hc (bool_ok hr)
      simp only [dite_true] at h2
      (split at h2 <;> try contradiction)
      next r' hr' =>
      cases h2
      split at h1
      · next hd => cases ih hd (bool_ok hr'); cases h1; rfl
      · cases h1
    · cases h1
  case h_12 => exact candBy_ok ih h1 h2
  case h_13 => exact corBy_ok ih h1 h2
  case h_14 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h1
      (split at h2 <;> try contradiction)
      next r' hr' =>
      cases h2
      rw [hI.eq hr hr']
    · cases h1
  case h_15 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      have := okOf_some h1
      rw [h2] at this; cases this; rfl
    · cases h1
  case h_16 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      have := okOf_some h1
      rw [h2] at this; cases this; rfl
    · cases h1
  case h_17 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      have := okOf_some h1
      rw [h2] at this; cases this; rfl
    · cases h1
  case h_18 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [okOf_some hr] at h2
      cases h2; rfl
    · cases h1
  case h_19 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [okOf_some hr] at h2
      cases h2; rfl
    · cases h1
  case h_20 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [okOf_some hr] at h2
      cases h2; rfl
    · cases h1
  case h_21 =>
    split at h1
    · next a b ha hb =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      (split at h2 <;> try contradiction)
      next b' hb' =>
      cases ih ha ha'
      cases ih hb hb'
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [okOf_some hr] at h2
      cases h2; rfl
    · cases h1
  case h_22 =>
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h1
    (split at h2 <;> try contradiction)
    next vs hv =>
    cases h2
    rw [clistBy_ok ih hw hv]
  case h_23 =>
    split at h1
    · next vs ha =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      cases ih ha ha'
      have := okOf_some h1
      dsimp only at h2
      rw [h2] at this; cases this; rfl
    · cases h1
  case h_24 c tps es =>
    split at h1
    · next hc =>
      obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h1
      (split at h2 <;> try contradiction)
      next vs hv =>
      cases clistBy_ok ih hw hv
      rw [construct_with] at h2
      rw [Inox.Lowered.resolve_all_closed hO _ hc] at h2
      repeat' split at h2
      all_goals first | contradiction | (cases h2; rfl)
    · cases h1
  case h_25 =>
    split at h1
    · next ha =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      cases ih ha ha'
      cases h1; cases h2; rfl
    · cases h1
  case h_26 =>
    split at h1
    · next ha =>
      (split at h2 <;> try contradiction)
      next a' ha' =>
      cases ih ha ha'
      obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
      dsimp only [core] at h1 h2
      split at h1
      · next hc =>
        rw [hc] at h2
        have := okOf_some h1
        dsimp only at h2
        rw [h2] at this; cases this; rfl
      · cases h1
    · cases h1
  case h_27 =>
    split at h1
    · next ws hw =>
      (split at h2 <;> try contradiction)
      next vs hv =>
      cases clistBy_ok ih hw hv
      exact hI.call h1 h2
    · cases h1
  case h_28 T =>
    split at h1
    · next hc =>
      cases h1
      rw [eval_list_with] at h2
      simp only [set_insert_all, Inox.Lowered.resolve_closed hO _ hc] at h2
      cases h2; rfl
    · cases h1
  case h_29 =>
    split at h1
    · next T xs v0 hs ha =>
      (split at h2 <;> try contradiction)
      next s hs' =>
      (split at h2 <;> try contradiction)
      next v' hv' =>
      cases ih hs (set_ok hs')
      cases ih ha hv'
      (split at h2 <;> try contradiction)
      next ys hy =>
      cases h2
      split at h1
      · cases h1
      next hcf =>
      rw [set_insert, dite_eq_right hcf] at hy
      (split at hy <;> try contradiction)
      next r hr =>
      simp only [set_elems] at hr hy
      split at h1
      · next hm =>
        cases cmemBy_ok hO hI.eq hm hr
        cases h1; cases hy; rfl
      · next hm =>
        cases cmemBy_ok hO hI.eq hm hr
        cases h1; cases hy; rfl
      · cases h1
    · cases h1
  case h_30 =>
    split at h1
    · next v0 T xs ha hs =>
      (split at h2 <;> try contradiction)
      next v' hv' =>
      (split at h2 <;> try contradiction)
      next s hs' =>
      cases ih hs (set_ok hs')
      cases ih ha hv'
      (split at h2 <;> try contradiction)
      next r hr =>
      cases h2
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h1
      rw [cmemBy_ok hO hI.eq hr' hr]
    · cases h1
  case h_31 =>
    split at h1
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [eval_map_entries_with, Inox.Lowered.resolve_closed hO _ hc.1,
        Inox.Lowered.resolve_closed hO _ hc.2] at h2
      (split at h2 <;> try contradiction)
      next d' hd' =>
      cases h2
      rw [ih hd hd']
    · cases h1
  case h_32 =>
    split at h1
    · next K V xs d k hm hk =>
      (split at h2 <;> try contradiction)
      next m' hm' =>
      (split at h2 <;> try contradiction)
      next k' hk' =>
      cases ih hm hm'
      cases ih hk hk'
      exact cgetBy_ok hO hI.eq h1 h2
    · cases h1
  case h_33 =>
    split at h1
    · next K V xs d k v0 hm hk hv0 =>
      (split at h2 <;> try contradiction)
      next m' hm' =>
      (split at h2 <;> try contradiction)
      next k' hk' =>
      (split at h2 <;> try contradiction)
      next v' hv' =>
      cases ih hm hm'
      cases ih hk hk'
      cases ih hv0 hv'
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h1
      dsimp only at h2
      (split at h2 <;> try contradiction)
      next zs hz =>
      cases h2
      rw [map_put] at hz
      (split at hz <;> try contradiction)
      next ys' hy' =>
      cases hz
      rw [cremBy_ok hI.eq hy hy']
    · cases h1
  case h_34 => cases h1

/-- What the evaluator of constants computes is what the semantics gives. -/
theorem evOk (hO : O.Sound) : ∀ n, EvOk O P n
  | 0 => ⟨fun _ h => (by simp [cev] at h), fun h => (by simp [ccall] at h), fun h => (by simp [ceq] at h)⟩
  | n + 1 => ⟨ev_step hO (evOk hO n), call_step (evOk hO n).ev, eq_step hO (evOk hO n)⟩

/-! ## Steps that evaluate constants -/

/-- The constructor `c` is one of a sort without an invariant. -/
def freeCtor : Program → Id → Bool
  | .Program _ cs ss _ _ _, c => match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => match lookup_sort ss s with
      | .Ok (.Sort _ _ none _) => true
      | _ => false
    | _ => false

/-- The value of an expression that is one: a literal, or a construction or a tuple of such. -/
def formOf (P : Program) : Nat → Expr → Option Value
  | 0, _ => none
  | n + 1, e => match e with
    | .IntegerLiteral i => some (.IntV i)
    | .BooleanLiteral b => some (.BoolV b)
    | .UnitLiteral => some .UnitV
    | .CharLiteral c => some (.CharV c)
    | .StringLiteral s => some (.StringV s)
    | .Tuple es => (clistBy (formOf P n) es).map .TupleV
    | .ADT c tps es => if freeCtor P c && Inox.Lowered.closedTys tps then
        (clistBy (formOf P n) es).map (.ADTV c (erase_all tps)) else none
    | _ => none

theorem formOf_list {f : Expr → Option Value} {qa : Question → Bool} {g : Bool} {fuel : Int} {env : Env}
    (h : ∀ {e w}, f e = some w → eval_with O qa P g fuel env e = .Ok w) :
    ∀ {es : List Expr} {ws : List Value}, clistBy f es = some ws →
      eval_list_with O qa P g fuel env es = .Ok ws
  | [], _, h1 => by cases h1; rw [eval_list_with]
  | e :: es, _, h1 => by
    simp only [clistBy] at h1
    split at h1
    · next w ws hw hws =>
      cases h1
      rw [eval_list_with, h hw]
      simp only [formOf_list h hws]
    · cases h1

/-- An expression that is a value evaluates to it, with any fuel. -/
theorem formOf_ok (hO : O.Sound) {qa : Question → Bool} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {n : Nat} {e : Expr} {w : Value}, formOf (core P) n e = some w → eval_with O qa P g fuel env e = .Ok w
  | 0, _, _, h => by simp [formOf] at h
  | n + 1, e, w, h => by
    have ih : ∀ {e w}, formOf (core P) n e = some w → eval_with O qa P g fuel env e = .Ok w :=
      fun h => formOf_ok hO h
    unfold formOf at h
    split at h
    all_goals (rw [eval_with.eq_def])
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [formOf_list ih hw]
    · split at h
      · next hc =>
        obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hf, hc⟩ := hc
        simp only [formOf_list ih hw]
        rw [construct_with, Inox.Lowered.resolve_all_closed hO _ hc]
        obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
        simp only [core, freeCtor] at hf
        repeat' split at hf
        all_goals first | (cases hf; done) | simp_all
      · cases h
    · cases h

/-- Whether the values are the same one, for the values of `formOf`. -/
def sameV : Nat → Value → Value → Bool
  | 0, _, _ => false
  | n + 1, v, w => match v, w with
    | .IntV i, .IntV j => i == j
    | .BoolV i, .BoolV j => i == j
    | .UnitV, .UnitV => true
    | .CharV i, .CharV j => i == j
    | .StringV i, .StringV j => i == j
    | .TupleV vs, .TupleV ws => vs.length == ws.length && (vs.zip ws).all fun p => sameV n p.1 p.2
    | .ADTV c Ts vs, .ADTV d Us ws => c == d && Inox.Lowered.tysEqB Ts Us && vs.length == ws.length &&
        (vs.zip ws).all fun p => sameV n p.1 p.2
    | _, _ => false

theorem sameVs_eq {f : Value → Value → Bool} (h : ∀ v w, f v w = true → v = w) :
    ∀ {vs ws : List Value}, vs.length = ws.length → (vs.zip ws).all (fun p => f p.1 p.2) = true → vs = ws
  | [], [], _, _ => rfl
  | v :: vs, w :: ws, hl, ha => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha
    rw [h v w ha.1, sameVs_eq h (by simpa using hl) ha.2]

theorem sameV_eq : ∀ (n : Nat) (v w : Value), sameV n v w = true → v = w
  | 0, _, _, h => by simp [sameV] at h
  | n + 1, v, w, h => by
    unfold sameV at h
    split at h
    all_goals (try simp only [Bool.and_eq_true, beq_iff_eq] at h)
    · rw [h]
    · rw [h]
    · rfl
    · rw [h]
    · rw [h]
    · rw [sameVs_eq (sameV_eq n) h.1 h.2]
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      rw [h1, Inox.Lowered.tysEqB_eq h2, sameVs_eq (sameV_eq n) h3 h4]
    · cases h

/-- Whether `t` is computed to be the value `t'`. -/
def constCheck (P : Program) (t t' : Expr) : Bool :=
  match formOf P 100 t' with
  | some w => match cev P 1000 [] t with
    | some v => sameV 100 v w
    | none => false
  | none => false

/-- A step that replaces a constant by the value that it is computed to be keeps the value. -/
theorem constCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : constCheck (core P) t t' = true) :
    Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold constCheck at h
  split at h
  · next w hw =>
    split at h
    · next u hu =>
      rw [feval_eq_asmC] at hv ⊢
      have := (evOk hO 1000).ev (fun _ _ h => (by simp [lookup_var] at h)) hu hv
      rw [this, sameV_eq _ _ _ h]; exact formOf_ok hO hw
    · cases h
  · cases h

end

end Inox.Constants
