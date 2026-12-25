/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TotalOps
public import Inox.Lowered.Values
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Expressions over datatypes that have a value

`dkind` extends `pkind` to expressions that read datatypes: the fields of a value are read where
the constructors that it may be of all have the field, tests of its constructor narrow these in the
branches that they guard, and calls of functions that the lowering inlines have the value of their
bodies. An expression of a kind has a value of it wherever its variables have values of theirs, at
each fuel from some on (`dkind_eval`), so that an invariant such as `p => isPositive(p.v)` holds or
fails at every value whose fields are of their types.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.Encoded (FunIn)

/-- The kind of `pkind` of the values of a kind of the lowering. -/
def toValK : LK → ValK
  | .int => .int
  | .bool => .bool
  | .real => .real
  | .str => .str
  | .char => .char
  | .bv s w => .bv s w
  | .sbv w => .bv true w
  | _ => .other

/-- A kind of the lowering of the values of a kind of `pkind`. -/
def ofValK : ValK → LK
  | .int => .int
  | .bool => .bool
  | .other => .any
  | _ => .prim

theorem toValK_has {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK}
    {v : Value} (h : Has T Cd k v) : (toValK k).has v := by
  cases h <;> first
    | trivial
    | exact ⟨_, rfl⟩
    | exact ⟨_, _, rfl, by omega⟩

theorem ofValK_has {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {κ : ValK}
    {v : Value} (h : κ.has v) : Has T Cd (ofValK κ) v := by
  cases κ <;> simp only [ValK.has] at h
  case int => obtain ⟨i, rfl⟩ := h; exact .int i
  case bool => obtain ⟨b, rfl⟩ := h; exact .bool b
  case other => exact .any v
  case real => obtain ⟨n, d, rfl, -⟩ := h; exact .prim rfl
  all_goals obtain ⟨x, rfl⟩ := h; exact .prim rfl

/-- The constructors that a value may be of, with the names of their fields. -/
abbrev Shapes := List (Id × List Id)

/-- The constructors that the variables may be of where the condition `e` is `b`: a test of the
constructor of a variable narrows them, and so do the connectives of tests. -/
def narrow : Nat → Bool → (Id → Option Shapes) → Expr → Id → Option Shapes
  | 0, _, cx, _ => cx
  | n + 1, b, cx, e => match e with
    | .IsConstructor (.Variable x) c => fun z =>
      if z = x then (cx z).map (·.filter fun q => decide (c = q.1) == b) else cx z
    | .Not a => narrow n (!b) cx a
    | .And es => if b then es.foldl (narrow n true) cx else cx
    | .Or es => if b then cx else es.foldl (narrow n false) cx
    | _ => cx

/-- The operands of an operation on one or two values, with the operation: a division is by a
literal other than zero, which it keeps. -/
def primArgs : Expr → Option (Expr × Expr × (Expr → Expr → Expr))
  | .Plus a b => some (a, b, .Plus)
  | .Minus a b => some (a, b, .Minus)
  | .Times a b => some (a, b, .Times)
  | .Division a b => if nzLit b then some (a, .BooleanLiteral true, fun a _ => .Division a b) else none
  | .Remainder a b => if nzLit b then some (a, .BooleanLiteral true, fun a _ => .Remainder a b) else none
  | .Modulo a b => if nzLit b then some (a, .BooleanLiteral true, fun a _ => .Modulo a b) else none
  | .LessThan a b => some (a, b, .LessThan)
  | .GreaterThan a b => some (a, b, .GreaterThan)
  | .LessEquals a b => some (a, b, .LessEquals)
  | .GreaterEquals a b => some (a, b, .GreaterEquals)
  | .Equals a b => some (a, b, .Equals)
  | .StringConcat a b => some (a, b, .StringConcat)
  | .BVAnd a b => some (a, b, .BVAnd)
  | .BVOr a b => some (a, b, .BVOr)
  | .BVXor a b => some (a, b, .BVXor)
  | .BVShiftLeft a b => some (a, b, .BVShiftLeft)
  | .BVAShiftRight a b => some (a, b, .BVAShiftRight)
  | .BVLShiftRight a b => some (a, b, .BVLShiftRight)
  | .UMinus a => some (a, .BooleanLiteral true, fun a _ => .UMinus a)
  | .StringLength a => some (a, .BooleanLiteral true, fun a _ => .StringLength a)
  | .BVNot a => some (a, .BooleanLiteral true, fun a _ => .BVNot a)
  | .BVToInt a => some (a, .BooleanLiteral true, fun a _ => .BVToInt a)
  | _ => none

theorem nzLit_indep {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env env' : Env}
    {b : Expr} (h : nzLit b = true) : fevalA A G O P fuel env b = fevalA A G O P fuel env' b := by
  cases b <;> simp [nzLit] at h <;> simp only [fevalA]

/-- The operation is on the values of its operands. -/
theorem primArgs_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env env' : Env}
    {e a b : Expr} {op : Expr → Expr → Expr} (h : primArgs e = some (a, b, op)) {a' b' : Expr}
    (ha : fevalA A G O P fuel env a = fevalA A G O P fuel env' a')
    (hb : fevalA A G O P fuel env b = fevalA A G O P fuel env' b') :
    fevalA A G O P fuel env e = fevalA A G O P fuel env' (op a' b') := by
  cases e <;> simp only [primArgs, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  case Division | Remainder | Modulo =>
    split at h
    · next hz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [fevalA, ha, nzLit_indep (env' := env') hz]
    · cases h
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [fevalA, feval_stringA, ha, hb]

/-- The variables that stand for the operands of an operation (`primArgs`). -/
def opKinds (ka kb : LK) : Id → Option ValK := fun z =>
  if z = "a" then some (toValK ka) else if z = "b" then some (toValK kb) else none

/-- The constructors that the value of `a`, of the kind `k`, may be of: those of the variable that `a`
is, or all those of its datatype. -/
def shapesOf (X : Id → Option Shapes) (cx : Id → Option Shapes) (a : Expr) (k : LK) :
    Option Shapes :=
  match a with
  | .Variable x => cx x
  | _ => match k with
    | .data i => X i
    | _ => none

/-- The kind is that of the Booleans. -/
def isBoolK : Option LK → Bool
  | some .bool => true
  | _ => false

theorem isBoolK_eq {k : Option LK} (h : isBoolK k = true) : k = some .bool := by
  unfold isBoolK at h; split at h <;> simp_all

/-- Whether each of `es` is a Boolean, by `f`, where those before it are `b`. -/
def allBool (nr : (Id → Option Shapes) → Expr → Id → Option Shapes)
    (f : (Id → Option Shapes) → Expr → Option LK) : (Id → Option Shapes) → List Expr → Bool
  | _, [] => true
  | cx, e :: es => isBoolK (f cx e) && allBool nr f (nr cx e) es

/-- The kind of the value of an expression whose variables have values of the kinds `kd`, of
constructors of `cx`, where `X` has all the constructors of each datatype: that of `pkind`, or that of
an expression that reads fields, tests constructors or calls functions that the lowering inlines. -/
def dkind (S : LSig) (X : Id → Option Shapes) :
    Nat → (Id → Option LK) → (Id → Option Shapes) → Expr → Option LK
  | 0, _, _, _ => none
  | n + 1, kd, cx, e =>
    let prim := (pkind (fun z => (kd z).map toValK) e).map ofValK
    match e with
    | .Variable x => kd x
    | .ADTSelector a f => if S.quotf f then none else match dkind S X n kd cx a with
      | some (.data i) => match shapesOf X cx a (.data i) with
        | some cs => if cs.all (·.2.contains f) then S.fieldKinds i f else none
        | none => none
      | _ => none
    | .IsConstructor a _ => match dkind S X n kd cx a with
      | some (.data _) => some .bool
      | _ => none
    | .Not a => if isBoolK (dkind S X n kd cx a) then some .bool else none
    | .Implies a b =>
      if isBoolK (dkind S X n kd cx a) && isBoolK (dkind S X n kd (narrow n true cx a) b) then
        some .bool
      else none
    | .And es => if allBool (narrow n true) (dkind S X n kd) cx es then some .bool else none
    | .Or es => if allBool (narrow n false) (dkind S X n kd) cx es then some .bool else none
    | .IfExpr c a b =>
      if isBoolK (dkind S X n kd cx c) then
        match dkind S X n kd (narrow n true cx c) a, dkind S X n kd (narrow n false cx c) b with
        | some k, some k' => if LK.eqB k k' then some k else none
        | _, _ => none
      else none
    | .Let z v b => match dkind S X n kd cx v with
      | some k => dkind S X n (fun y => if y = z then some k else kd y)
          (fun y => if y = z then shapesOf X cx v k else cx y) b
      | none => none
    | .FunctionInvocation f _ es => match S.inl f with
      | some (ps, body) =>
        if ps.length == es.length && es.all (fun e => (dkind S X n kd cx e).isSome) then
          dkind S X n (fun p => ((ps.zip es).lookup p).bind (dkind S X n kd cx))
            (fun p => ((ps.zip es).lookup p).bind fun e =>
              (dkind S X n kd cx e).bind (shapesOf X cx e)) body
        else none
      | none => none
    | e => match primArgs e with
      | some (a, b, op) => match dkind S X n kd cx a, dkind S X n kd cx b with
        | some ka, some kb =>
          (pkind (opKinds ka kb) (op (.Variable "a") (.Variable "b"))).map ofValK
        | _, _ => none
      | none => prim

/-- The value is of one of the constructors, with their fields. -/
def ShapeOk (Ps : Program) (cs : Shapes) (v : Value) : Prop :=
  ∃ c tps vs, v = .ADTV c tps vs ∧ ∀ fs, CtorIn c fs Ps → (c, fieldNames fs) ∈ cs

/-- The variables of `cx` have values of their constructors. -/
def ShapesOk (Ps : Program) (cx : Id → Option Shapes) (env : Env) : Prop :=
  ∀ z cs, cx z = some cs → ∃ v, lookup_var (env_vars env) z = .Ok v ∧ ShapeOk Ps cs v

/-- `X` has all the constructors of the values of each datatype. -/
def ShapesAll (S : LSig) (Ps : Program) (X : Id → Option Shapes) : Prop :=
  ∀ i cs, X i = some cs → ∀ c tps ks, S.kinds c tps = some (i, ks) →
    ∀ fs, CtorIn c fs Ps → (c, fieldNames fs) ∈ cs

theorem ctorIn_fn {Ps : Program} {c : Id} {fs fs' : List Param} (h : CtorIn c fs Ps)
    (h' : CtorIn c fs' Ps) : fs = fs' := by
  cases Ps
  obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'
  rw [h] at h'
  cases h'; rfl

section
variable {Gs : Graph} {O : Oracle} {Ps : Program} {env : Env}

/-- The constructors that a condition narrows to are those of the values of the variables. -/
theorem narrow_ok (hO : O.Sound) : ∀ (n : Nat) (b : Bool) (cx : Id → Option Shapes) (e : Expr),
    ShapesOk Ps cx env → (∃ f, feval Gs O Ps f env e = .Ok (.BoolV b)) →
    ShapesOk Ps (narrow n b cx e) env
  | 0, _, _, _, h, _ => h
  | n + 1, b, cx, e, h, ⟨f, he⟩ => by
    cases e
    case IsConstructor a c =>
      cases a
      case Variable x =>
        intro z cs hz
        simp only [narrow] at hz
        split at hz
        · next hzx =>
          subst hzx
          obtain ⟨cs0, h0, rfl⟩ := Option.map_eq_some_iff.mp hz
          obtain ⟨v, hl, c0, tps, vs, rfl, hc⟩ := h z cs0 h0
          simp only [fevalA, hl, Result.Ok.injEq, Value.BoolV.injEq] at he
          exact ⟨_, hl, c0, tps, vs, rfl, fun fs hfs =>
            List.mem_filter.mpr ⟨hc fs hfs, by simp [he]⟩⟩
        · exact h z cs hz
      all_goals exact h
    case Not a =>
      simp only [narrow]
      refine narrow_ok hO n (!b) cx a h ⟨f, ?_⟩
      simp only [fevalA] at he
      split at he
      · next c hc =>
        cases he
        rw [Lowered.eval_bool_ok hc]; simp
      · cases he
      · cases he
    case And es =>
      simp only [narrow]
      split
      · next hb =>
        subst hb
        simp only [fevalA] at he
        induction es generalizing cx with
        | nil => exact h
        | cons e es ih =>
          rw [feval_andA] at he
          split at he
          · next c hc =>
            cases c with
            | false => simp at he
            | true =>
              exact ih _ (narrow_ok hO n true cx e h ⟨f, Lowered.eval_bool_ok hc⟩) (by simpa using he)
          · cases he
          · cases he
      · exact h
    case Or es =>
      simp only [narrow]
      split
      · exact h
      · next hb =>
        simp only [Bool.not_eq_true] at hb
        subst hb
        simp only [fevalA] at he
        induction es generalizing cx with
        | nil => exact h
        | cons e es ih =>
          rw [feval_orA] at he
          split at he
          · next c hc =>
            cases c with
            | true => simp at he
            | false =>
              exact ih _ (narrow_ok hO n false cx e h ⟨f, Lowered.eval_bool_ok hc⟩) (by simpa using he)
          · cases he
          · cases he
    all_goals exact h

/-- A field that all the constructors that a value may be of have is read from it, of its kind. -/
theorem select_some {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {F : Id → Option LK} {f : Id} {k : LK} (hf : F f = some k) :
    ∀ {fs : List Param} {ks : List LK} {vs : List Value}, FieldKinds F fs ks →
      Has T Cd (.tuple ks) (.TupleV vs) → f ∈ fieldNames fs →
      ∃ v, select_field fs vs f = .Ok v ∧ Has T Cd k v
  | [], _, _, _, _, h => by simp [fieldNames] at h
  | .Param _ _ :: _, [], _, h, _, _ => by simp [FieldKinds] at h
  | .Param g U :: fs, k0 :: ks, vs, h, hv, hm => by
    cases hv with
    | tupleCons h0 hr =>
    simp only [select_field]
    by_cases hg : g = f
    · subst hg
      rw [h.1] at hf; cases hf
      exact ⟨_, by simp, h0⟩
    · simp only [hg, dite_false]
      simp only [fieldNames, List.mem_cons] at hm
      exact select_some hf h.2 hr (hm.resolve_left (Ne.symm hg))

variable {S : LSig} {X : Id → Option Shapes} {Cd : Vals}

/-- The value of `a` is of the constructors that `shapesOf` gives. -/
theorem shapesOf_ok (hX : ShapesAll S Ps X) {cx : Id → Option Shapes} (hx : ShapesOk Ps cx env)
    {a : Expr} {k : LK} {cs : Shapes} (h : shapesOf X cx a k = some cs) {v : Value} {f : Int}
    (hv : feval Gs O Ps f env a = .Ok v) (hk : Has S.kinds Cd k v) : ShapeOk Ps cs v := by
  have hd : ∀ i, k = .data i → X i = some cs → ShapeOk Ps cs v := by
    rintro i rfl hi
    cases hk with
    | data hc hr => exact ⟨_, _, _, rfl, hX _ _ hi _ _ _ hc⟩
  cases a
  case Variable x =>
    obtain ⟨w, hl, hs⟩ := hx _ _ h
    simp only [fevalA] at hv
    rw [hl] at hv; cases hv; exact hs
  all_goals
    simp only [shapesOf] at h
    split at h
    · exact hd _ rfl h
    · cases h

/-- Each of a list of expressions of `allBool` has a Boolean value where those before it are `b`, so
their conjunction, or their disjunction, has a value. -/
theorem allBool_eval (hO : O.Sound) {n : Nat} {g : (Id → Option Shapes) → Expr → Option LK}
    (hg : ∀ cx e, ShapesOk Ps cx env → g cx e = some .bool →
      ∃ fu c, ∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok (.BoolV c)) :
    ∀ (es : List Expr) (cx : Id → Option Shapes), ShapesOk Ps cx env →
      (allBool (narrow n true) g cx es = true →
        ∃ fu c, ∀ f, fu ≤ f → feval_andA (asmC Gs O Ps) Gs O Ps f env es = .Ok (.BoolV c)) ∧
      (allBool (narrow n false) g cx es = true →
        ∃ fu c, ∀ f, fu ≤ f → feval_orA (asmC Gs O Ps) Gs O Ps f env es = .Ok (.BoolV c))
  | [], _, _ => ⟨fun _ => ⟨0, true, fun f _ => by simp [feval_andA]⟩,
      fun _ => ⟨0, false, fun f _ => by simp [feval_orA]⟩⟩
  | e :: es, cx, hx => by
    constructor <;> intro h <;> simp only [allBool, Bool.and_eq_true] at h <;> obtain ⟨h1, h2⟩ := h
    · have h1 := isBoolK_eq h1
      obtain ⟨fu, c, hc⟩ := hg cx e hx h1
      cases c with
      | false => exact ⟨fu, false, fun f hf => by simp [feval_andA, feval_boolA, hc f hf]⟩
      | true =>
        obtain ⟨fu', c', hc'⟩ := (allBool_eval hO hg es _
          (narrow_ok hO n true cx e hx ⟨fu, hc fu (Int.le_refl _)⟩)).1 h2
        exact ⟨max fu fu', c', fun f hf => by
          simp [feval_andA, feval_boolA, hc f (by omega), hc' f (by omega)]⟩
    · have h1 := isBoolK_eq h1
      obtain ⟨fu, c, hc⟩ := hg cx e hx h1
      cases c with
      | true => exact ⟨fu, true, fun f hf => by simp [feval_orA, feval_boolA, hc f hf]⟩
      | false =>
        obtain ⟨fu', c', hc'⟩ := (allBool_eval hO hg es _
          (narrow_ok hO n false cx e hx ⟨fu, hc fu (Int.le_refl _)⟩)).2 h2
        exact ⟨max fu fu', c', fun f hf => by
          simp [feval_orA, feval_boolA, hc f (by omega), hc' f (by omega)]⟩

/-- Expressions that have values at each fuel from some on have a list of them. -/
theorem list_vals (R : Expr → Value → Prop) : ∀ (es : List Expr),
    (∀ e ∈ es, ∃ fu w, (∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok w) ∧ R e w) →
    ∃ fu vs, vs.length = es.length ∧
      (∀ f, fu ≤ f → feval_list Gs O Ps f env es = .Ok vs) ∧
      ∀ (ps : List Id) (bs : List Binding), bind_all ps vs = .Ok bs → ps.length = es.length →
        ∀ p e, (ps.zip es).lookup p = some e → ∃ w, lookup_var bs p = .Ok w ∧ R e w ∧
          ∃ f, feval Gs O Ps f env e = .Ok w
  | [], _ => ⟨0, [], rfl, fun f _ => by simp [feval_listA], fun ps bs _ _ p e h => by simp at h⟩
  | e :: es, h => by
    obtain ⟨fu, w, hw, hr⟩ := h e List.mem_cons_self
    obtain ⟨fu', vs, hl, hvs, hb⟩ := list_vals R es fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨max fu fu', w :: vs, by simp [hl], fun f hf => by
      simp [feval_listA, hw f (by omega), hvs f (by omega)], fun ps bs hbs hlen p a hp => ?_⟩
    cases ps with
    | nil => simp at hp
    | cons q ps =>
      simp only [bind_all] at hbs
      split at hbs
      · next bs' hbs' =>
        cases hbs
        simp only [List.zip_cons_cons, List.lookup_cons] at hp
        split at hp
        · next hpq =>
          simp only [beq_iff_eq] at hpq
          cases hp
          exact ⟨w, by simp [lookup_var, hpq], hr, fu, hw fu (Int.le_refl _)⟩
        · next hpq =>
          simp only [beq_eq_false_iff_ne, ne_eq] at hpq
          obtain ⟨w', h1, h2, h3⟩ := hb ps bs' hbs' (by simpa using hlen) p a hp
          exact ⟨w', by simp only [lookup_var, hpq, dite_false]; exact h1, h2, h3⟩
      · cases hbs
      · cases hbs

/-- An expression of a kind (`dkind`) has a value of its kind, at each fuel from some on, where its
variables have values of their kinds and constructors. -/
theorem dkind_eval [S.Selects Gs] (hO : O.Sound) (hNi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
    (hK : ∀ c s tps ks, S.kinds c tps = some (s, ks) →
      ∃ fs, CtorIn c fs Ps ∧ FieldKinds (S.fieldKinds s) fs ks)
    (hX : ShapesAll S Ps X)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps) :
    ∀ (n : Nat) (kd : Id → Option LK) (cx : Id → Option Shapes) (env : Env) (e : Expr) (k : LK),
      dkind S X n kd cx e = some k →
      (∀ z k, kd z = some k → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ Has S.kinds Cd k w) →
      ShapesOk Ps cx env →
      ∃ fu w, (∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok w) ∧ Has S.kinds Cd k w
  | 0, _, _, _, _, _, h, _, _ => by simp [dkind] at h
  | n + 1, kd, cx, env, e, k, h, hy, hx => by
    have ih := fun cx' e' k' (h' : dkind S X n kd cx' e' = some k') (hx' : ShapesOk Ps cx' env) =>
      dkind_eval hO hNi hK hX hInl n kd cx' env e' k' h' hy hx'
    have ihb : ∀ cx' e', ShapesOk Ps cx' env → dkind S X n kd cx' e' = some .bool →
        ∃ fu c, ∀ f, fu ≤ f → feval Gs O Ps f env e' = .Ok (.BoolV c) := by
      intro cx' e' hx' h'
      obtain ⟨fu, w, hw, hk⟩ := ih cx' e' _ h' hx'
      cases hk with
      | bool c => exact ⟨fu, c, hw⟩
    have hprim : ∀ k', (pkind (fun z => (kd z).map toValK) e).map ofValK = some k' →
        ∃ fu w, (∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok w) ∧ Has S.kinds Cd k' w := by
      intro k' h'
      obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp h'
      refine ⟨0, ?_⟩
      obtain ⟨w, hw, hk⟩ := pkind_eval (A := asmC Gs O Ps) (G := Gs) (P := Ps)
        (fuel := 0) hO.toSoundRest e env _ _ (fun z κ hz => by
          obtain ⟨k0, h0, rfl⟩ := Option.map_eq_some_iff.mp hz
          obtain ⟨w, hl, hw⟩ := hy z k0 h0
          exact ⟨w, hl, toValK_has hw⟩) hκ
      exact ⟨w, fun f hf => (Inox.FMono.feval_mono_all hO hf _ _).ok hw, ofValK_has hk⟩
    have hop : (match primArgs e with
        | some (a, b, op) => match dkind S X n kd cx a, dkind S X n kd cx b with
          | some ka, some kb =>
            (pkind (opKinds ka kb) (op (.Variable "a") (.Variable "b"))).map ofValK
          | _, _ => none
        | none => (pkind (fun z => (kd z).map toValK) e).map ofValK) = some k →
        ∃ fu w, (∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok w) ∧ Has S.kinds Cd k w := by
      intro h
      split at h
      · next a b op hop =>
        split at h
        · next ka kb ha hb =>
          obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨fa, va, hva, hka⟩ := ih cx a _ ha hx
          obtain ⟨fb, vb, hvb, hkb⟩ := ih cx b _ hb hx
          let env' : Env := .Env [] [.Binding "a" va, .Binding "b" vb]
          have la : lookup_var (env_vars env') "a" = .Ok va := by simp [env', env_vars, lookup_var]
          have lb : lookup_var (env_vars env') "b" = .Ok vb := by simp [env', env_vars, lookup_var]
          obtain ⟨w, hw, hk⟩ := pkind_eval (A := asmC Gs O Ps) (G := Gs) (P := Ps)
            (fuel := max fa fb) hO.toSoundRest _ env' _ _ (fun z κ hz => by
              simp only [opKinds] at hz
              split at hz
              · next h1 => subst h1; cases hz; exact ⟨va, la, toValK_has hka⟩
              · split at hz
                · next h1 => subst h1; cases hz; exact ⟨vb, lb, toValK_has hkb⟩
                · cases hz) hκ
          refine ⟨max fa fb, w, fun f hf => ?_, ofValK_has hk⟩
          rw [← primArgs_eval hop (env := env) (fuel := max fa fb)
            (by rw [hva _ (le_max_left _ _), fevalA]; exact la.symm)
            (by rw [hvb _ (le_max_right _ _), fevalA]; exact lb.symm)] at hw
          exact (Inox.FMono.feval_mono_all hO hf _ _).ok hw
        · cases h
      · exact hprim k h
    unfold dkind at h
    cases e
    case Variable x =>
      obtain ⟨w, hl, hw⟩ := hy x k h
      exact ⟨0, w, fun f _ => by rw [fevalA]; exact hl, hw⟩
    case ADTSelector a f =>
      simp only at h
      split at h
      · cases h
      next hq =>
      split at h
      · next i ha =>
        split at h
        · next cs hcs =>
          split at h
          · next hall =>
            obtain ⟨fu, w, hw, hk⟩ := ih cx a _ ha hx
            obtain ⟨c, tps, vs, rfl, hc⟩ :=
              shapesOf_ok (Cd := Cd) hX hx hcs (hw fu (Int.le_refl _)) hk
            cases hk with
            | data hT hr =>
            obtain ⟨fs, hfs, hfk⟩ := hK _ _ _ _ hT
            have hm := List.all_eq_true.mp hall _ (hc fs hfs)
            obtain ⟨v, hv, hkv⟩ := select_some h hfk hr (by simpa using hm)
            refine ⟨fu, v, fun f' hf => ?_, hkv⟩
            cases Ps with
            | Program _ ctors _ _ _ _ =>
            obtain ⟨s, hl⟩ := hfs
            simp only [fevalA, hw f' hf, hl, hv, LSig.Selects.none f (by simpa using hq)]
          · cases h
        · cases h
      · cases h
    case IsConstructor a c =>
      simp only at h
      split at h
      · next i ha =>
        cases h
        obtain ⟨fu, w, hw, hk⟩ := ih cx a _ ha hx
        cases hk with
        | @data _ d _ _ _ hT hr =>
        exact ⟨fu, .BoolV (decide (c = d)), fun f hf => by simp only [fevalA, hw f hf], .bool _⟩
      · cases h
    case Not a =>
      simp only at h
      split at h
      · next ha =>
        cases h
        obtain ⟨fu, c, hc⟩ := ihb cx a hx (isBoolK_eq ha)
        exact ⟨fu, .BoolV (!c), fun f hf => by
          simp only [fevalA, feval_boolA, hc f hf], .bool _⟩
      · cases h
    case Implies a b =>
      simp only at h
      split at h
      · next hab =>
        cases h
        simp only [Bool.and_eq_true] at hab
        obtain ⟨ha, hb⟩ := hab
        obtain ⟨fu, c, hc⟩ := ihb cx a hx (isBoolK_eq ha)
        cases c with
        | false => exact ⟨fu, .BoolV true, fun f hf => by simp [fevalA, feval_boolA, hc f hf], .bool _⟩
        | true =>
          obtain ⟨fu', c', hc'⟩ := ihb _ b
            (narrow_ok hO n true cx a hx ⟨fu, hc fu (Int.le_refl _)⟩) (isBoolK_eq hb)
          exact ⟨max fu fu', .BoolV c', fun f hf => by
            simp [fevalA, feval_boolA, hc f (by omega), hc' f (by omega)], .bool _⟩
      · cases h
    case And es =>
      simp only at h
      split at h
      · next ha =>
        cases h
        obtain ⟨fu, c, hc⟩ := (allBool_eval hO ihb es cx hx).1 ha
        exact ⟨fu, .BoolV c, fun f hf => by simp only [fevalA, hc f hf], .bool _⟩
      · cases h
    case Or es =>
      simp only at h
      split at h
      · next ha =>
        cases h
        obtain ⟨fu, c, hc⟩ := (allBool_eval hO ihb es cx hx).2 ha
        exact ⟨fu, .BoolV c, fun f hf => by simp only [fevalA, hc f hf], .bool _⟩
      · cases h
    case IfExpr c a b =>
      simp only at h
      split at h
      · next hc0 =>
        split at h
        · next ka kb ha hb =>
          split at h
          · next hkk =>
            cases h
            obtain rfl := LK.eqB_eq _ _ hkk
            obtain ⟨fu, c', hc⟩ := ihb cx c hx (isBoolK_eq hc0)
            cases c' with
            | true =>
              obtain ⟨fu', w, hw, hk⟩ := ih _ a _ ha
                (narrow_ok hO n true cx c hx ⟨fu, hc fu (Int.le_refl _)⟩)
              exact ⟨max fu fu', w, fun f hf => by
                simp [fevalA, feval_boolA, hc f (by omega), hw f (by omega)], hk⟩
            | false =>
              obtain ⟨fu', w, hw, hk⟩ := ih _ b _ hb
                (narrow_ok hO n false cx c hx ⟨fu, hc fu (Int.le_refl _)⟩)
              exact ⟨max fu fu', w, fun f hf => by
                simp [fevalA, feval_boolA, hc f (by omega), hw f (by omega)], hk⟩
          · cases h
        · cases h
      · cases h
    case Let z v b =>
      simp only at h
      split at h
      · next kv hv =>
        obtain ⟨fu, w, hw, hk⟩ := ih cx v _ hv hx
        obtain ⟨tys, vars⟩ := env
        obtain ⟨fu', w', hw', hk'⟩ := dkind_eval hO hNi hK hX hInl n _ _
          (env_bind (.Env tys vars) z w) b k h (fun y k' hy' => by
            simp only [env_bind, env_vars, lookup_var]
            by_cases hyz : y = z
            · subst hyz
              simp only [ite_true, Option.some.injEq] at hy'
              subst hy'
              exact ⟨w, by simp, hk⟩
            · rw [ite_eq_right hyz] at hy'
              simpa [hyz, env_vars] using hy y k' hy') (fun y cs hy' => by
            simp only [env_bind, env_vars, lookup_var]
            by_cases hyz : y = z
            · subst hyz
              simp only [ite_true] at hy'
              exact ⟨w, by simp, shapesOf_ok (Cd := Cd) hX hx hy' (hw fu (Int.le_refl _)) hk⟩
            · rw [ite_eq_right hyz] at hy'
              simpa [hyz, env_vars] using hx y cs hy')
        exact ⟨max fu fu', w', fun f hf => by
          simp only [fevalA, hw f (by omega), hw' f (by omega)], hk'⟩
      · cases h
    case FunctionInvocation f tps es =>
      simp only at h
      split at h
      · next ps body hinl =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
          obtain ⟨hlen, hes⟩ := hc
          obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
          obtain ⟨fu, vs, hl, hvs, hb⟩ := list_vals (O := O) (Ps := Ps) (env := env)
            (fun e w => ∀ k, dkind S X n kd cx e = some k → Has S.kinds Cd k w) es
            (fun e he => by
              obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp (hes e he)
              obtain ⟨fu, w, hw, hk⟩ := ih cx e _ hk0 hx
              exact ⟨fu, w, hw, fun k hk' => by rw [hk0] at hk'; cases hk'; exact hk⟩)
          obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by omega)
          obtain ⟨fu', w, hw, hk⟩ := dkind_eval hO hNi hK hX hInl n _ _
            (.Env (bind_types tparams tps (env_types env)) bs) body k h (fun p k' hp => by
              obtain ⟨e, he, hke⟩ := Option.bind_eq_some_iff.mp hp
              obtain ⟨w, h1, h2, -⟩ := hb ps bs hbs hlen p e he
              exact ⟨w, h1, h2 _ hke⟩) (fun p cs hp => by
              obtain ⟨e, he, hp⟩ := Option.bind_eq_some_iff.mp hp
              obtain ⟨k0, hk0, hs⟩ := Option.bind_eq_some_iff.mp hp
              obtain ⟨w, h1, h2, f0, h3⟩ := hb ps bs hbs hlen p e he
              exact ⟨w, h1, shapesOf_ok (Cd := Cd) hX hx hs h3 (h2 _ hk0)⟩)
          refine ⟨max (max fu fu') 0 + 1, w, fun f' hf => ?_, hk⟩
          simp only [fevalA, hvs f' (by omega)]
          rw [fcall_fun (hNi _ _ _ hinl) hFS (by omega) tps (env_types env) hbs]
          exact hw _ (by omega)
        · cases h
      · cases h
    all_goals exact hop h
end

end Inox.Joined
