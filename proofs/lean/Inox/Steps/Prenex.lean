/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Quant
public import Inox.Steps.RenameLam
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `prenex`

Quantifiers come out of the body of a quantifier: Inox's simplifier makes the quantifier over
`ps` of a conjunction, a disjunction or an implication into the quantifier over `ps` and the
parameters of quantifiers among its operands, renamed, of the connective of their bodies. It
lifts the quantifiers among the operands of a conjunction whose types have values, the last
operand of a disjunction, and the conclusion of an implication. `prenexCheck` lifts them one at a
time, from the first, with the names of the step (`lift1`), and then may make the connective of
propositions the one of Booleans of the same operands (`toBool`).

A lift is `Quant.qext`, where the connective holds as it does for all values of the lifted
parameters, and fails as it does for some (`and_lift`, `or_lift`, `imp_lift`): its other operands
don't read the new names, and the body of the lifted quantifier holds or fails as it does where
its parameters are renamed (`Quant.inst_rename`, or, for a proposition with lambdas that capture
them, `RenameLam.inst_renamesP`). The conjunction is evaluated in order, so where an operand before
the quantifier fails, so does the conjunction for some values of the lifted parameters, since
their types have values; where the quantifier holds, the conjunction is that of the operands
after it. The parameters of the lambdas of such a body get new names (`RenameLam.rsubsts`), so the
lifted body is the one of the step up to the names of those parameters (`RenameLam.renP`).
-/

namespace Inox.Steps.Prenex

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant
open Inox.Steps.RenameLam

/-- The first quantifier among `es`, with the operands before and after it. -/
def splitForall : List Expr → Option (List Expr × List Param × Expr × List Expr)
  | [] => none
  | e :: es =>
    match e with
    | .Forall zs b => some ([], zs, b, es)
    | _ => (splitForall es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)

theorem splitForall_eq : ∀ {es pre : List Expr} {zs : List Param} {b : Expr} {post : List Expr},
    splitForall es = some (pre, zs, b, post) → es = pre ++ .Forall zs b :: post
  | [], _, _, _, _, h => by simp [splitForall] at h
  | e :: es, pre, zs, b, post, h => by
    unfold splitForall at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · cases hs : splitForall es with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', zs', b', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [splitForall_eq hs]
        rfl

/-- The first quantifier among `es` whose parameter types have values (`inhab`), with the operands
before and after it. -/
def splitInhabForall : List Expr → Option (List Expr × List Param × Expr × List Expr)
  | [] => none
  | e :: es =>
    match e with
    | .Forall zs b =>
      if inhab zs then some ([], zs, b, es)
      else (splitInhabForall es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)
    | _ => (splitInhabForall es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)

theorem splitInhabForall_eq :
    ∀ {es pre : List Expr} {zs : List Param} {b : Expr} {post : List Expr},
    splitInhabForall es = some (pre, zs, b, post) →
      es = pre ++ .Forall zs b :: post ∧ inhab zs = true
  | [], _, _, _, _, h => by simp [splitInhabForall] at h
  | e :: es, pre, zs, b, post, h => by
    unfold splitInhabForall at h
    split at h
    · next zs0 b0 =>
      split at h
      · next hin =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hin⟩
      · cases hs : splitInhabForall es with
        | none => simp [hs] at h
        | some r =>
          obtain ⟨pre', zs', b', post'⟩ := r
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨heq, hin⟩ := splitInhabForall_eq hs
          exact ⟨by rw [heq]; rfl, hin⟩
    · cases hs : splitInhabForall es with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', zs', b', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨heq, hin⟩ := splitInhabForall_eq hs
        exact ⟨by rw [heq]; rfl, hin⟩

/-- Either keeping the original parameter names (with equal bodies) or renaming apart by `renOK`. -/
def renStep (zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
  (ys == param_ids zs && exprEq 1000 b b') || renOK zs ys b b'

/-- Substitute `zs` by `ys` in `b`, keeping `b` unchanged when the names match identically. -/
def substBody (zs : List Param) (ys : List Id) (b : Expr) : Option Expr :=
  if ys == param_ids zs then some b
  else substs ((param_ids zs).zip ys) b <|> rsubsts ((param_ids zs).zip ys) 1000 b

theorem rn_self : ∀ (zs : List Param), rn zs (param_ids zs) = zs
  | [] => rfl
  | .Param _ _ :: zs => by simp [rn, param_ids, rn_self zs]

/-- The renaming of `zs` into `ys` keeps their typing: the names are the same, or the types read
neither the names nor the new ones. -/
def rnTys (zs : List Param) (ys : List Id) : Bool :=
  ys == param_ids zs || avoidsTys (param_ids zs ++ ys) zs

theorem renStep_len {zs : List Param} {ys : List Id} {b b' : Expr}
    (h : renStep zs ys b b' = true) : ys.length = zs.length := by
  unfold renStep at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, param_ids_length]
  · exact renOK_len h

/-- The conditions of `Quant.qext` and `Quant.inst_rename` to lift the quantifier over `zs` of
`b` into the quantifier over `x :: xr`, where `zs` are named `ys` and `b` is `b'`. -/
def liftOK (x : Id) (T : Ty) (xr zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
  sep (.Param x T :: xr) (rn zs ys) && rnTys zs ys &&
    (param_ids (.Param x T :: xr)).all (fun y => !ys.contains y) && renStep zs ys b b'

theorem liftOK_spec {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id} {b b' : Expr}
    (h : liftOK x T xr zs ys b b' = true) :
    sep (.Param x T :: xr) (rn zs ys) = true ∧ rnTys zs ys = true ∧
      (∀ y ∈ param_ids (.Param x T :: xr), y ∉ ys) ∧ renStep zs ys b b' = true := by
  unfold liftOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, all_not_contains h3, h4⟩

/-- Lift the first quantifier with inhabited parameter types out of a conjunction `es`, skipping
any earlier quantifiers that stay. -/
def liftAndInhab (x : Id) (T : Ty) (xr : List Param) (es : List Expr) (names : List Id) :
    Option (List Param × Expr) :=
  match splitInhabForall es with
  | some (pre, zs, b, post) =>
    match substBody zs (names.take zs.length) b with
    | some b' =>
      if liftOK x T xr zs (names.take zs.length) b b' && inhab zs &&
          (pre ++ post).all (tav (names.take zs.length)) then
        some (.Param x T :: (xr ++ rn zs (names.take zs.length)), .PropAnd (pre ++ b' :: post))
      else none
    | none => none
  | none => none

/-- The quantifier over `ps` of `body` where the first quantifier that comes out of `body` has
come out, with the first of the names `names`. -/
def lift1 (ps : List Param) (body : Expr) (names : List Id) : Option (List Param × Expr) :=
  match ps with
  | [] => none
  | .Param x T :: xr =>
    match body with
    | .PropAnd es =>
      match splitForall es with
      | some (pre, zs, b, post) =>
        match substBody zs (names.take zs.length) b with
        | some b' =>
          if liftOK x T xr zs (names.take zs.length) b b' && inhab zs &&
              (pre ++ post).all (tav (names.take zs.length)) then
            some (.Param x T :: (xr ++ rn zs (names.take zs.length)), .PropAnd (pre ++ b' :: post))
          else liftAndInhab x T xr es names
        | none => liftAndInhab x T xr es names
      | none => none
    | .PropOr es =>
      match es.reverse with
      | .Forall zs b :: rpre =>
        match substBody zs (names.take zs.length) b with
        | some b' =>
          if liftOK x T xr zs (names.take zs.length) b b' &&
              rpre.all (tav (names.take zs.length)) then
            some (.Param x T :: (xr ++ rn zs (names.take zs.length)), .PropOr (rpre.reverse ++ [b']))
          else none
        | none => none
      | _ => none
    | .PropImplies a (.Forall zs b) =>
      match substBody zs (names.take zs.length) b with
      | some b' =>
        if liftOK x T xr zs (names.take zs.length) b b' && tav (names.take zs.length) a then
          some (.Param x T :: (xr ++ rn zs (names.take zs.length)), .PropImplies a b')
        else none
      | none => none
    | _ => none

/-- Lift the first quantifier with inhabited parameter types out of a bare conjunction `es`,
skipping any earlier quantifiers that stay. -/
def liftBareAndInhab (es : List Expr) (names : List Id) : Option (List Param × Expr) :=
  match splitInhabForall es with
  | some (pre, zs, b, post) =>
    let ys := names.take zs.length
    match substBody zs ys b with
    | some b' =>
      if !zs.isEmpty && rnTys zs ys && renStep zs ys b b' && inhab zs &&
          (pre ++ post).all (tav ys) then
        some (rn zs ys, .PropAnd (pre ++ b' :: post))
      else none
    | none => none
  | none => none

/-- Lift the first quantifier out of a bare propositional connective `body` using the first of the
names `names`. -/
def liftBare1 (body : Expr) (names : List Id) : Option (List Param × Expr) :=
  match body with
  | .PropAnd es =>
    match splitForall es with
    | some (pre, zs, b, post) =>
      let ys := names.take zs.length
      match substBody zs ys b with
      | some b' =>
        if !zs.isEmpty && rnTys zs ys && renStep zs ys b b' && inhab zs &&
            (pre ++ post).all (tav ys) then
          some (rn zs ys, .PropAnd (pre ++ b' :: post))
        else liftBareAndInhab es names
      | none => liftBareAndInhab es names
    | none => none
  | .PropOr es =>
    match es.reverse with
    | .Forall zs b :: rpre =>
      let ys := names.take zs.length
      match substBody zs ys b with
      | some b' =>
        if !zs.isEmpty && rnTys zs ys && renStep zs ys b b' && rpre.all (tav ys) then
          some (rn zs ys, .PropOr (rpre.reverse ++ [b']))
        else none
      | none => none
    | _ => none
  | .PropImplies a (.Forall zs b) =>
    let ys := names.take zs.length
    match substBody zs ys b with
    | some b' =>
      if !zs.isEmpty && rnTys zs ys && renStep zs ys b b' && tav ys a then
        some (rn zs ys, .PropImplies a b')
      else none
    | none => none
  | _ => none

/-- The variables that the facts say have primitive values. -/
def primVars (Fs : List Fact) : List Id :=
  Fs.filterMap fun
    | .prim x | .typed x .BooleanType | .typed x .IntegerType => some x
    | _ => none

/-- The functions that the facts say return Booleans whenever their calls have values. -/
def boolFns (Fs : List Fact) : List Id :=
  Fs.filterMap fun
    | .boolFn f => some f
    | _ => none

/-- Extended Boolean-shape check: `boolShaped`, variables in `V`, calls to functions in `F`,
floating-point predicates, and conditionals/assumptions/lets whose result branches pass. -/
def bshX : Nat → List Id → List Id → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, V, F, e =>
    boolShaped 1000 e ||
    match e with
    | .Variable x => V.contains x
    | .FunctionInvocation f _ _ => F.contains f
    | .IfExpr _ a b => bshX n V F a && bshX n V F b
    | .Assume _ a => bshX n V F a
    | .Let x _ b => bshX n (V.filter (· != x)) F b
    | .FPEquals _ _ | .FPLessThan _ _ | .FPGreaterThan _ _ | .FPLessEquals _ _
    | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _ | .FPIsNaN _
    | .FPIsNegative _ | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ => true
    | _ => false

/-- An operand whose values are Booleans where it holds or fails: of Boolean shape, or passing
`bshX` with variables of `V` (whose values are primitive) and functions of `F` (whose calls return
Booleans). -/
def bshF (V F : List Id) (e : Expr) : Bool :=
  boolShaped 1000 e || bshX 100 V F e

/-- An operand whose values are Booleans where it holds or fails: of Boolean shape, or a variable
of `V`, whose value is primitive (the facts say so, or that it is a Boolean or an integer), or a
conditional/assumption/let or floating-point predicate of such operands. -/
def bsh (V : List Id) (e : Expr) : Bool :=
  boolShaped 1000 e || bshX 100 V [] e

/-- The connective of propositions of operands of `bsh V` as the connective of Booleans. -/
def toBool (V : List Id) : Expr → Option Expr
  | .PropAnd es => if es.all (bsh V) then some (.And es) else none
  | .PropOr es => if es.all (bsh V) then some (.Or es) else none
  | .PropImplies a b => if bsh V a && bsh V b then some (.Implies a b) else none
  | _ => none

/-- The connective of propositions of operands of `bshF V F` as the connective of Booleans. -/
def toBoolF (V F : List Id) : Expr → Option Expr
  | .PropAnd es => if es.all (bshF V F) then some (.And es) else none
  | .PropOr es => if es.all (bshF V F) then some (.Or es) else none
  | .PropImplies a b => if bshF V F a && bshF V F b then some (.Implies a b) else none
  | _ => none

/-- The quantifier over `ps` of `body` where at most `n` quantifiers have come out of `body`. -/
def prenexGo : Nat → List Param → Expr → List Id → List Param × Expr
  | 0, ps, body, _ => (ps, body)
  | n + 1, ps, body, names =>
    match lift1 ps body names with
    | some (ps2, body2) => prenexGo n ps2 body2 (names.drop (ps2.length - ps.length))
    | none => (ps, body)

/-- Check the final lifted quantifier `r` against `t'`. -/
def prenexFinish (Fs : List Fact) (r : List Param × Expr) (t' : Expr) : Bool :=
  match t' with
  | .Forall ps' B' =>
    exprEq 1000 (.Forall r.1 r.2) t' ||
      (toBool ((primVars Fs).filter fun x => !(param_ids r.1).contains x) r.2).any
        (fun b => exprEq 1000 (.Forall r.1 b) t') ||
      (toBoolF ((primVars Fs).filter fun x => !(param_ids r.1).contains x) (boolFns Fs) r.2).any
        (fun b => exprEq 1000 (.Forall r.1 b) t') ||
      (paramsEq 1000 r.1 ps' && renP [] 1000 r.2 B')
  | _ => false

/-- `prenex`: the quantifiers of the operands of the body of the quantifier `t` come out of it, with
the names of the parameters of `t'`, and the connective may become the one of Booleans. -/
def prenexCheck (Fs : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps body, .Forall ps' _ =>
    let r := prenexGo 64 ps body ((param_ids ps').drop ps.length)
    prenexFinish Fs r t'
  | _, _ => false

/-- `prenex` from a bare propositional connective `t` whose first lifted quantifier forms the head
of `t'`. -/
def prenexBare (Fs : List Fact) (t t' : Expr) : Bool :=
  match t' with
  | .Forall ps' _ =>
    match liftBare1 t (param_ids ps') with
    | some (ps1, body1) =>
      let r := prenexGo 64 ps1 body1 ((param_ids ps').drop ps1.length)
      prenexFinish Fs r t'
    | none => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The renaming of `zs` into `ys` keeps their typing. -/
theorem pht_rnT (hO : O.Sound) (hTW : O.Answered) {zs : List Param}
    {ys : List Id} (h : rnTys zs ys = true) (hly : ys.length = zs.length) (E : Env)
    (vs : List Value) :
    O.params_have_types P E vs (rn zs ys) = O.params_have_types P E vs zs ∧
      (Open O P E vs (rn zs ys) ↔ Open O P E vs zs) := by
  unfold rnTys at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq.mp h, rn_self]; exact ⟨rfl, Iff.rfl⟩
  · cases E; exact pht_rnG hO hTW zs ys h hly _ _ vs

/-- The instances of `b` and of `b'`, where `zs` are named `ys`, have the same truth. -/
theorem inst_renStep_eq (hO : O.Sound) (hTW : O.Answered) {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renStep zs ys b b' = true) {E : Env} {ws : List Value} (hl : ws.length = zs.length)
    {m : Int} : ftinstance noGraph O P m E zs ws b = ftinstance noGraph O P m E (rn zs ys) ws b' := by
  unfold renStep at hn
  rcases Bool.or_eq_true_iff.mp hn with h1 | h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rw [h1.1, rn_self, ← exprEq_eq _ _ _ h1.2]
  · exact inst_renOK hO hTW h2 hl

theorem inst_renStep (hO : O.Sound) (hTW : O.Answered) {zs : List Param}
    {ys : List Id} {b b' : Expr} (hn : renStep zs ys b b' = true) {E : Env} {ws : List Value}
    (hl : ws.length = zs.length) {m : Int} {c : Bool}
    (h : ftinstance noGraph O P m E zs ws b = .Ok c) :
    ftinstance noGraph O P m E (rn zs ys) ws b' = .Ok c :=
  (inst_renStep_eq hO hTW hn hl).symm.trans h

theorem and_lift (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {pre post : List Expr} {zs : List Param} {ys : List Id}
    {b b' : Expr} (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true)
    (hin : inhab zs = true) (hpp : ∀ a ∈ pre ++ post, tav ys a = true) :
    (∀ m E, ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok true → ∀ ws,
      Open O P E ws (rn zs ys) →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok true) ∧
    (∀ m E, ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok false) := by
  have hly := renStep_len hn
  constructor
  · intro m E h ws hws
    have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
    have hl := open_length hTW hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    rw [ftruthA] at h
    have hq := allA_true_mem h (.Forall zs b) (by simp)
    have hq' := hq
    rw [Inox.FMono.ftruth_forall] at hq'
    obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
      ((open_iff hTW).2 hws0)
    have hb' := inst_renStep hO hTW hn hl hm1
    rw [hE] at hb'
    refine ⟨max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        rw [hq] at hc
        cases hc
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h
  · intro m E h
    rw [ftruthA] at h
    -- the values of the lifted parameters: where the quantifier fails, those where its body
    -- fails, and any otherwise
    have key : ∃ ws, O.params_have_types P E ws zs = true ∧ ∃ m1, ∀ c,
        ftruth noGraph O P m E (.Forall zs b) = .Ok c →
          ftinstance noGraph O P m1 E zs ws b = .Ok c := by
      cases hq : ftruth noGraph O P m E (.Forall zs b) with
      | Ok d =>
        have hq' := hq
        rw [Inox.FMono.ftruth_forall] at hq'
        cases d with
        | true =>
          obtain ⟨ws, hws⟩ := inhab_vals hO zs hin E
          obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws (fun _ => (pht_capture hO hTW).trans hws)
          exact ⟨ws, hws, m1, fun c hc => by cases hc; exact hm1⟩
        | false =>
          obtain ⟨ws, -, hws, m1, hm1⟩ := (Inox.FLocal.asmC_false_iff hO).1 hq'
          exact ⟨ws, (pht_capture hO hTW).symm.trans hws, m1, fun c hc => by cases hc; exact hm1⟩
      | Stuck =>
        obtain ⟨ws, hws⟩ := inhab_vals hO zs hin E
        exact ⟨ws, hws, 0, fun c hc => by cases hc⟩
      | OutOfFuel =>
        obtain ⟨ws, hws⟩ := inhab_vals hO zs hin E
        exact ⟨ws, hws, 0, fun c hc => by cases hc⟩
    obtain ⟨ws, hws0, m1, hrel⟩ := key
    have hl := params_length hO hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    refine ⟨ws, by rw [(pht_rnT hO hTW hrt hly E ws).1]; exact hws0, max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        have hb' := inst_renStep hO hTW hn hl (hrel c hc)
        rw [hE] at hb'
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h

/-- The part of `or_lift` where the connective fails, which doesn't need total functions. -/
theorem or_lift_false (hO : O.Sound) (hTW : O.Answered) {pre : List Expr} {zs : List Param} {ys : List Id}
    {b b' : Expr} (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true)
    (hpp : ∀ a ∈ pre, tav ys a = true) :
    ∀ m E, ftruth noGraph O P m E (.PropOr (pre ++ [.Forall zs b])) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropOr (pre ++ [b'])) = .Ok false := by
  have hly := renStep_len hn
  have hpp' : ∀ a ∈ pre ++ [], tav ys a = true := fun a ha => hpp a (by simpa using ha)
  intro m E h
  rw [ftruthA] at h
  have hq := anyA_false_mem h (.Forall zs b) (by simp)
  have hq' := hq
  rw [Inox.FMono.ftruth_forall] at hq'
  obtain ⟨ws, -, hws0, m1, hm1⟩ := (Inox.FLocal.asmC_false_iff hO).1 hq'
  have hws0 : O.params_have_types P E ws zs = true := (pht_capture hO hTW).symm.trans hws0
  have hl := params_length hO hws0
  obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
  have hb' := inst_renStep hO hTW hn hl hm1
  rw [hE] at hb'
  refine ⟨ws, by rw [(pht_rnT hO hTW hrt hly E ws).1]; exact hws0, max m m1, ?_⟩
  rw [hE, ftruthA]
  exact anyA_rel (f2_mid (post := []) (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
      (htr a m c (hpp' a ha) hc))
    (fun c hc => by
      rw [hq] at hc
      cases hc
      exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h

theorem or_lift (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {pre : List Expr} {zs : List Param} {ys : List Id}
    {b b' : Expr} (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true)
    (hpp : ∀ a ∈ pre, tav ys a = true) :
    (∀ m E, ftruth noGraph O P m E (.PropOr (pre ++ [.Forall zs b])) = .Ok true → ∀ ws,
      Open O P E ws (rn zs ys) →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropOr (pre ++ [b'])) = .Ok true) ∧
    (∀ m E, ftruth noGraph O P m E (.PropOr (pre ++ [.Forall zs b])) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropOr (pre ++ [b'])) = .Ok false) := by
  have hly := renStep_len hn
  have hpp' : ∀ a ∈ pre ++ [], tav ys a = true := fun a ha => hpp a (by simpa using ha)
  refine ⟨?_, or_lift_false hO hTW hn hrt hpp⟩
  intro m E h ws hws
  have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
  have hl := open_length hTW hws0
  obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
  rw [ftruthA] at h
  by_cases hq : ftruth noGraph O P m E (.Forall zs b) = .Ok true
  · have hq' := hq
    rw [Inox.FMono.ftruth_forall] at hq'
    obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
      ((open_iff hTW).2 hws0)
    have hb' := inst_renStep hO hTW hn hl hm1
    rw [hE] at hb'
    refine ⟨max m m1, ?_⟩
    rw [hE, ftruthA]
    exact anyA_rel (f2_mid (post := []) (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp' a ha) hc))
      (fun c hc => by
        rw [hq] at hc
        cases hc
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h
  · refine ⟨m, ?_⟩
    rw [hE, ftruthA]
    exact anyA_append_true _
      (anyA_rel (forall2_self fun a ha c hc => htr a m c (hpp a ha) hc) (anyA_init h hq))

/-- The part of `imp_lift` where the connective fails, which doesn't need total functions. -/
theorem imp_lift_false (hO : O.Sound) (hTW : O.Answered) {a : Expr} {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true) (ha : tav ys a = true) :
    ∀ m E, ftruth noGraph O P m E (.PropImplies a (.Forall zs b)) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropImplies a b') = .Ok false := by
  have hly := renStep_len hn
  intro m E h
  rw [ftruthA] at h
  cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
  | Ok d =>
    cases d with
    | true =>
      simp only [hv, ↓reduceDIte] at h
      rw [Inox.FMono.ftruth_forall] at h
      obtain ⟨ws, -, hws0, m1, hm1⟩ := (Inox.FLocal.asmC_false_iff hO).1 h
      have hws0 : O.params_have_types P E ws zs = true := (pht_capture hO hTW).symm.trans hws0
      have hl := params_length hO hws0
      obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
      have hd := htr a m true ha hv
      have hb' := inst_renStep hO hTW hn hl hm1
      rw [hE] at hb'
      refine ⟨ws, by rw [(pht_rnT hO hTW hrt hly E ws).1]; exact hws0, max m m1, ?_⟩
      rw [hE, ftruthA, tmono hO (show m ≤ max m m1 by omega) hd]
      simp only [↓reduceDIte]
      exact tmono hO (show m1 ≤ max m m1 by omega) hb'
    | false => simp [hv] at h
  | Stuck => simp [hv] at h
  | OutOfFuel => simp [hv] at h

theorem imp_lift (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {a : Expr} {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true) (ha : tav ys a = true) :
    (∀ m E, ftruth noGraph O P m E (.PropImplies a (.Forall zs b)) = .Ok true → ∀ ws,
      Open O P E ws (rn zs ys) →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropImplies a b') = .Ok true) ∧
    (∀ m E, ftruth noGraph O P m E (.PropImplies a (.Forall zs b)) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropImplies a b') = .Ok false) := by
  have hly := renStep_len hn
  refine ⟨?_, imp_lift_false hO hTW hn hrt ha⟩
  intro m E h ws hws
  have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
  have hl := open_length hTW hws0
  obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
  rw [ftruthA] at h
  cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
  | Ok d =>
    have hd := htr a m d ha hv
    cases d with
    | true =>
      simp only [hv, ↓reduceDIte] at h
      rw [Inox.FMono.ftruth_forall] at h
      obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 h ws
        ((open_iff hTW).2 hws0)
      have hb' := inst_renStep hO hTW hn hl hm1
      rw [hE] at hb'
      refine ⟨max m m1, ?_⟩
      rw [hE, ftruthA, tmono hO (show m ≤ max m m1 by omega) hd]
      simp only [↓reduceDIte]
      exact tmono hO (show m1 ≤ max m m1 by omega) hb'
    | false =>
      refine ⟨m, ?_⟩
      rw [hE, ftruthA, hd]
      simp
  | Stuck => simp [hv] at h
  | OutOfFuel => simp [hv] at h

theorem liftAndInhab_sound (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered)
    {x : Id} {T : Ty} {xr : List Param} {es : List Expr} {names : List Id}
    {ps' : List Param} {body' : Expr} (h : liftAndInhab x T xr es names = some (ps', body')) :
    ∀ fuel env r, ftruth noGraph O P fuel env (.Forall (.Param x T :: xr) (.PropAnd es)) = .Ok r →
      ∃ m, ftruth noGraph O P m env (.Forall ps' body') = .Ok r := by
  intro fuel env r ht
  unfold liftAndInhab at h
  split at h
  · next pre zs b post hsp =>
    split at h
    · next b' _ =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hok, hin⟩, hpp⟩ := hc
        obtain ⟨hsep, hrt, hd, hn⟩ := liftOK_spec hok
        have hly := renStep_len hn
        rw [(splitInhabForall_eq hsp).1] at ht
        obtain ⟨hT, hF⟩ := and_lift hO hpf hTW hn hrt hin (fun a ha => List.all_eq_true.mp hpp a ha)
        exact qext hO hTW hsep (by rw [rn_ids zs _ hly]; exact hd)
          (envInv _) (fun m E h ws hws _ => hT m E h ws hws)
          (fun hp => by rw [hpf] at hp; cases hp) hF ht
      · cases h
    · cases h
  · cases h

theorem lift1_sound (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {ps : List Param} {body : Expr} {names : List Id}
    {ps' : List Param} {body' : Expr} (h : lift1 ps body names = some (ps', body')) :
    ∀ fuel env r, ftruth noGraph O P fuel env (.Forall ps body) = .Ok r →
      ∃ m, ftruth noGraph O P m env (.Forall ps' body') = .Ok r := by
  intro fuel env r ht
  unfold lift1 at h
  split at h
  · cases h
  · next x T xr =>
    split at h
    · next es =>
      split at h
      · next pre zs b post hsp =>
        split at h
        · next b' _ =>
          split at h
          · next hc =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hok, hin⟩, hpp⟩ := hc
            obtain ⟨hsep, hrt, hd, hn⟩ := liftOK_spec hok
            have hly := renStep_len hn
            rw [splitForall_eq hsp] at ht
            obtain ⟨hT, hF⟩ := and_lift hO hpf hTW hn hrt hin (fun a ha => List.all_eq_true.mp hpp a ha)
            exact qext hO hTW hsep (by rw [rn_ids zs _ hly]; exact hd)
              (envInv _) (fun m E h ws hws _ => hT m E h ws hws)
              (fun hp => by rw [hpf] at hp; cases hp) hF ht
          · exact liftAndInhab_sound hO hpf hTW h fuel env r ht
        · exact liftAndInhab_sound hO hpf hTW h fuel env r ht
      · cases h
    · next es =>
      split at h
      · next zs b rpre hrev =>
        split at h
        · next b' _ =>
          split at h
          · next hc =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hc
            obtain ⟨hok, hpp⟩ := hc
            obtain ⟨hsep, hrt, hd, hn⟩ := liftOK_spec hok
            have hly := renStep_len hn
            have hes : es = rpre.reverse ++ [.Forall zs b] := by
              rw [← List.reverse_reverse es, hrev, List.reverse_cons]
            rw [hes] at ht
            obtain ⟨hT, hF⟩ := or_lift hO hpf hTW hn hrt
              (fun a ha => List.all_eq_true.mp hpp a (List.mem_reverse.mp ha))
            exact qext hO hTW hsep (by rw [rn_ids zs _ hly]; exact hd)
              (envInv _) (fun m E h ws hws _ => hT m E h ws hws)
              (fun hp => by rw [hpf] at hp; cases hp) hF ht
          · cases h
        · cases h
      · cases h
    · next a zs b =>
      split at h
      · next b' _ =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hok, ha⟩ := hc
          obtain ⟨hsep, hrt, hd, hn⟩ := liftOK_spec hok
          have hly := renStep_len hn
          obtain ⟨hT, hF⟩ := imp_lift hO hpf hTW hn hrt ha
          exact qext hO hTW hsep (by rw [rn_ids zs _ hly]; exact hd)
            (envInv _) (fun m E h ws hws _ => hT m E h ws hws)
              (fun hp => by rw [hpf] at hp; cases hp) hF ht
        · cases h
      · cases h
    · cases h

/-- Lifting a quantifier out of a bare connective `S` into `Forall ps1 R` holds and fails
with `S` when every instance of `ps1` satisfies `R` where `S` holds and some instance fails where
`S` fails. -/
theorem bare_lift (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {ps1 : List Param}
    {S R : Expr}
    (hT : ∀ m E, ftruth noGraph O P m E S = .Ok true → ∀ ws,
      Open O P E ws ps1 → ∃ m', ftinstance noGraph O P m' E ps1 ws R = .Ok true)
    (hF : ∀ m E, ftruth noGraph O P m E S = .Ok false → ∃ ws,
      O.params_have_types P E ws ps1 = true ∧ ∃ m', ftinstance noGraph O P m' E ps1 ws R = .Ok false) :
    ∀ fuel env r, ftruth noGraph O P fuel env S = .Ok r →
      ∃ m, ftruth noGraph O P m env (.Forall ps1 R) = .Ok r := by
  intro fuel env r ht
  refine ⟨fuel, ?_⟩
  rw [Inox.FMono.ftruth_forall]
  cases r with
  | false =>
    obtain ⟨ws, hws, m, hm⟩ := hF fuel env ht
    rw [← pht_capture (E := env) hO hTW] at hws
    exact (Inox.FLocal.asmC_false_iff hO).2 ⟨ws, hTW.wf (q := .params_have_types _ _ _ _) hws, hws,
      m, hm⟩
  | true =>
    exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun ws hws =>
      hT fuel env ht ws ((open_iff hTW).1 hws)

theorem liftBareAndInhab_sound (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered)
    {es : List Expr} {names : List Id} {ps' : List Param} {body' : Expr}
    (h : liftBareAndInhab es names = some (ps', body')) :
    ∀ fuel env r, ftruth noGraph O P fuel env (.PropAnd es) = .Ok r →
      ∃ m, ftruth noGraph O P m env (.Forall ps' body') = .Ok r := by
  intro fuel env r ht
  unfold liftBareAndInhab at h
  split at h
  · next pre zs b post hsp =>
    dsimp only at h
    split at h
    · next b' _ =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨_, hrt⟩, hn⟩, hin⟩, hpp⟩ := hc
        rw [(splitInhabForall_eq hsp).1] at ht
        obtain ⟨hT, hF⟩ := and_lift hO hpf hTW hn hrt hin (fun a ha => List.all_eq_true.mp hpp a ha)
        exact bare_lift hO hpf hTW hT hF fuel env r ht
      · cases h
    · cases h
  · cases h

theorem liftBare1_sound (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {body : Expr}
    {names : List Id} {ps' : List Param} {body' : Expr}
    (h : liftBare1 body names = some (ps', body')) :
    ∀ fuel env r, ftruth noGraph O P fuel env body = .Ok r →
      ∃ m, ftruth noGraph O P m env (.Forall ps' body') = .Ok r := by
  intro fuel env r ht
  unfold liftBare1 at h
  split at h
  · next es =>
    split at h
    · next pre zs b post hsp =>
      dsimp only at h
      split at h
      · next b' _ =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨⟨_, hrt⟩, hn⟩, hin⟩, hpp⟩ := hc
          rw [splitForall_eq hsp] at ht
          obtain ⟨hT, hF⟩ := and_lift hO hpf hTW hn hrt hin (fun a ha => List.all_eq_true.mp hpp a ha)
          exact bare_lift hO hpf hTW hT hF fuel env r ht
        · exact liftBareAndInhab_sound hO hpf hTW h fuel env r ht
      · exact liftBareAndInhab_sound hO hpf hTW h fuel env r ht
    · cases h
  · next es =>
    split at h
    · next zs b rpre hrev =>
      dsimp only at h
      split at h
      · next b' _ =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨_, hrt⟩, hn⟩, hpp⟩ := hc
          have hes : es = rpre.reverse ++ [.Forall zs b] := by
            rw [← List.reverse_reverse es, hrev, List.reverse_cons]
          rw [hes] at ht
          obtain ⟨hT, hF⟩ := or_lift hO hpf hTW hn hrt
            (fun a ha => List.all_eq_true.mp hpp a (List.mem_reverse.mp ha))
          exact bare_lift hO hpf hTW hT hF fuel env r ht
        · cases h
      · cases h
    · cases h
  · next a zs b =>
    dsimp only at h
    split at h
    · next b' _ =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨_, hrt⟩, hn⟩, ha⟩ := hc
        obtain ⟨hT, hF⟩ := imp_lift hO hpf hTW hn hrt ha
        exact bare_lift hO hpf hTW hT hF fuel env r ht
      · cases h
    · cases h
  · cases h

theorem prenexGo_sound (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) : ∀ (n : Nat) (ps : List Param) (body : Expr)
    (names : List Id) (fuel : Int) (env : Env) (r : Bool),
    ftruth noGraph O P fuel env (.Forall ps body) = .Ok r →
      ∃ m, ftruth noGraph O P m env
        (.Forall (prenexGo n ps body names).1 (prenexGo n ps body names).2) = .Ok r
  | 0, _, _, _, fuel, _, _, ht => ⟨fuel, ht⟩
  | n + 1, ps, body, names, fuel, env, r, ht => by
    unfold prenexGo
    split
    · next ps2 body2 h =>
      obtain ⟨m, hm⟩ := lift1_sound hO hpf hTW h fuel env r ht
      exact prenexGo_sound hO hpf hTW n ps2 body2 _ m env r hm
    · exact ⟨fuel, ht⟩

/-- The functions of `F` return Booleans whenever their calls have values. -/
def BoolFns (O : Oracle) (P : Program) (F : List Id) : Prop :=
  ∀ f ∈ F, ∀ n tps tenv vs v,
    fcallA (asmC noGraph O P) noGraph O P n f tps tenv vs = .Ok v → ∃ b, v = .BoolV b

theorem fp_rel_not_propV {rel : FPRel} {a b v : Value} (h : fp_rel rel a b = .Ok v) :
    ∀ p e', v ≠ .PropV p e' := by
  unfold fp_rel at h
  repeat' (split at h)
  all_goals first | (cases h; intro _ _ hc; cases hc) | cases h

theorem fp_class_not_propV {k : FPClass} {a v : Value} (h : fp_class k a = .Ok v) :
    ∀ p e', v ≠ .PropV p e' := by
  unfold fp_class at h
  repeat' (split at h)
  all_goals first | (cases h; intro _ _ hc; cases hc) | cases h

theorem bshX_leaf : ∀ {n : Nat} {V F : List Id} {e : Expr}, bshX n V F e = true →
    Inox.FMono.propForm e = false
  | 0, _, _, _, h => by simp [bshX] at h
  | n + 1, V, F, e, h => by
    unfold bshX at h
    rcases Bool.or_eq_true_iff.mp h with hs | hv
    · exact boolShaped_leaf hs
    · cases e <;> first | rfl | simp at hv

theorem bshF_leaf {V F : List Id} {e : Expr} (h : bshF V F e = true) :
    Inox.FMono.propForm e = false := by
  unfold bshF at h
  rcases Bool.or_eq_true_iff.mp h with hs | hx
  · exact boolShaped_leaf hs
  · exact bshX_leaf hx

theorem bsh_leaf {V : List Id} {e : Expr} (h : bsh V e = true) :
    Inox.FMono.propForm e = false := bshF_leaf h

theorem bshX_val {F : List Id} {m : Int} (hF : BoolFns O P F) :
    ∀ {n : Nat} {V : List Id} {E : Env},
    (∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true) →
    ∀ {e : Expr}, bshX n V F e = true → ∀ {v : Value}, feval noGraph O P m E e = .Ok v →
    ∀ p e', v ≠ .PropV p e'
  | 0, _, _, _, _, h, _, _ => by simp [bshX] at h
  | n + 1, V, E, hV, e, he, v, hf => by
    unfold bshX at he
    rcases Bool.or_eq_true_iff.mp he with hs | hv
    · obtain ⟨b, rfl⟩ := boolShaped_bool m E 1000 e hs hf
      intro _ _ hc; cases hc
    · cases e with
      | Variable x =>
        obtain ⟨w, hl, hp⟩ := hV x (by simpa using hv)
        simp only [fevalA, hl, Result.Ok.injEq] at hf
        subst hf
        cases w <;> simp [primValue] at hp <;> intro _ _ hc <;> cases hc
      | FunctionInvocation f tps args =>
        simp only [fevalA] at hf
        cases hl : feval_list noGraph O P m E args with
        | Ok vs =>
          rw [hl] at hf
          obtain ⟨b, rfl⟩ := hF f (by simpa using hv) m tps (env_types E) vs v hf
          intro _ _ hc; cases hc
        | Stuck => rw [hl] at hf; cases hf
        | OutOfFuel => rw [hl] at hf; cases hf
      | IfExpr c a b =>
        simp only [Bool.and_eq_true] at hv
        simp only [fevalA] at hf
        cases hc : feval_boolA (asmC noGraph O P) noGraph O P m E c with
        | Ok bc =>
          rw [hc] at hf
          cases bc with
          | true => exact bshX_val hF hV hv.1 (by simpa using hf)
          | false => exact bshX_val hF hV hv.2 (by simpa using hf)
        | Stuck => rw [hc] at hf; cases hf
        | OutOfFuel => rw [hc] at hf; cases hf
      | Assume p a =>
        simp only [fevalA] at hf
        cases hc : feval_boolA (asmC noGraph O P) noGraph O P m E p with
        | Ok bc =>
          rw [hc] at hf
          cases bc with
          | true => exact bshX_val hF hV hv (by simpa using hf)
          | false => simp at hf
        | Stuck => rw [hc] at hf; cases hf
        | OutOfFuel => rw [hc] at hf; cases hf
      | Let x a b =>
        simp only [fevalA] at hf
        cases ha : feval noGraph O P m E a with
        | Ok va =>
          rw [ha] at hf
          refine bshX_val hF (fun y hy => ?_) hv hf
          obtain ⟨hym, hne⟩ := List.mem_filter.mp hy
          have hne' : y ≠ x := by simpa using hne
          obtain ⟨w, hw, hp⟩ := hV y hym
          exact ⟨w, by cases E; simp only [env_bind, env_vars, lookup_var, hne', dite_false] at hw ⊢; exact hw, hp⟩
        | Stuck => rw [ha] at hf; cases hf
        | OutOfFuel => rw [ha] at hf; cases hf
      | FPEquals a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b =>
        simp only [fevalA] at hf
        cases ha : feval noGraph O P m E a with
        | Ok va =>
          rw [ha] at hf
          cases hb : feval noGraph O P m E b with
          | Ok vb => rw [hb] at hf; exact fp_rel_not_propV hf
          | Stuck => rw [hb] at hf; cases hf
          | OutOfFuel => rw [hb] at hf; cases hf
        | Stuck => rw [ha] at hf; cases hf
        | OutOfFuel => rw [ha] at hf; cases hf
      | FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a
      | FPIsNormal a | FPIsSubnormal a =>
        simp only [fevalA] at hf
        cases ha : feval noGraph O P m E a with
        | Ok va => rw [ha] at hf; exact fp_class_not_propV hf
        | Stuck => rw [ha] at hf; cases hf
        | OutOfFuel => rw [ha] at hf; cases hf
      | _ => simp at hv

theorem bshF_val {V F : List Id} {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true)
    (hF : BoolFns O P F) {e : Expr} (he : bshF V F e = true) {v : Value}
    (hf : feval noGraph O P m E e = .Ok v) : ∀ p e', v ≠ .PropV p e' := by
  unfold bshF at he
  rcases Bool.or_eq_true_iff.mp he with hs | hx
  · obtain ⟨b, rfl⟩ := boolShaped_bool m E 1000 e hs hf
    intro _ _ hc; cases hc
  · exact bshX_val hF hV hx hf

theorem bsh_val {V : List Id} {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true)
    {e : Expr} (he : bsh V e = true) {v : Value}
    (hf : feval noGraph O P m E e = .Ok v) : ∀ p e', v ≠ .PropV p e' :=
  bshF_val hV (fun _ h => by simp at h) he hf

/-- Where the variables of `V` have primitive values and the functions of `F` return Booleans,
an operand of `bshF V F` that holds or fails has the Boolean value that says so. -/
theorem bshF_bool {V F : List Id} {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true)
    (hF : BoolFns O P F) {e : Expr} (he : bshF V F e = true) {d : Bool}
    (h : ftruth noGraph O P m E e = .Ok d) :
    feval noGraph O P m E e = .Ok (.BoolV d) := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (bshF_leaf he)] at h
  cases hf : feval noGraph O P m E e with
  | Ok v =>
    have hnp := bshF_val hV hF he hf
    rw [hf] at h
    cases v <;> simp [Inox.FMono.leafT] at h
    · subst h; rfl
    · exact absurd rfl (hnp _ _)
  | Stuck => rw [hf] at h; cases h
  | OutOfFuel => rw [hf] at h; cases h

/-- Where the variables of `V` have primitive values, an operand of `bsh V` that holds or fails
has the Boolean value that says so. -/
theorem bsh_bool {V : List Id} {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true) {e : Expr}
    (he : bsh V e = true) {d : Bool} (h : ftruth noGraph O P m E e = .Ok d) :
    feval noGraph O P m E e = .Ok (.BoolV d) :=
  bshF_bool hV (fun _ h => by simp at h) he h

theorem allA_and {m : Int} {E : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ∀ d, ftruth noGraph O P m E a = .Ok d → feval noGraph O P m E a = .Ok (.BoolV d)) →
    ∀ {c : Bool}, ftruth_all noGraph O P m E es = .Ok c →
      feval noGraph O P m E (.And es) = .Ok (.BoolV c)
  | [], _, c, h => by
    rw [ftruth_allA] at h
    cases h
    simp [fevalA, feval_andA]
  | a :: es, hs, c, h => by
    rw [ftruth_allA] at h
    have ih := @allA_and m E es (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [fevalA] at ih ⊢
    rw [feval_andA]
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
    | Ok d =>
      have hb := hs a List.mem_cons_self d hv
      cases d with
      | true =>
        simp only [hv, ↓reduceDIte] at h
        simp [feval_boolA, hb, ih h]
      | false =>
        simp only [hv, Bool.false_eq_true, ↓reduceDIte] at h
        cases h
        simp [feval_boolA, hb]
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_or {m : Int} {E : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ∀ d, ftruth noGraph O P m E a = .Ok d → feval noGraph O P m E a = .Ok (.BoolV d)) →
    ∀ {c : Bool}, ftruth_any noGraph O P m E es = .Ok c →
      feval noGraph O P m E (.Or es) = .Ok (.BoolV c)
  | [], _, c, h => by
    rw [ftruth_anyA] at h
    cases h
    simp [fevalA, feval_orA]
  | a :: es, hs, c, h => by
    rw [ftruth_anyA] at h
    have ih := @anyA_or m E es (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [fevalA] at ih ⊢
    rw [feval_orA]
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
    | Ok d =>
      have hb := hs a List.mem_cons_self d hv
      cases d with
      | true =>
        simp only [hv, ↓reduceDIte] at h
        cases h
        simp [feval_boolA, hb]
      | false =>
        simp only [hv, Bool.false_eq_true, ↓reduceDIte] at h
        simp [feval_boolA, hb, ih h]
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem toBool_truth {V : List Id} {e e' : Expr} (h : toBool V e = some e') {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true) {c : Bool}
    (ht : ftruth noGraph O P m E e = .Ok c) : ftruth noGraph O P m E e' = .Ok c := by
  unfold toBool at h
  split at h
  · next es =>
    split at h
    · next hs =>
      cases h
      rw [ftruthA] at ht
      exact Inox.FMono.ftruth_of_bool
        (allA_and (fun a ha _ hd => bsh_bool hV (List.all_eq_true.mp hs a ha) hd) ht)
    · cases h
  · next es =>
    split at h
    · next hs =>
      cases h
      rw [ftruthA] at ht
      exact Inox.FMono.ftruth_of_bool
        (anyA_or (fun a ha _ hd => bsh_bool hV (List.all_eq_true.mp hs a ha) hd) ht)
    · cases h
  · next a b =>
    split at h
    · next hs =>
      cases h
      simp only [Bool.and_eq_true] at hs
      apply Inox.FMono.ftruth_of_bool
      rw [ftruthA] at ht
      simp only [fevalA]
      cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
      | Ok d =>
        have ha := bsh_bool hV hs.1 hv
        cases d with
        | true =>
          simp only [hv, ↓reduceDIte] at ht
          have hb := bsh_bool hV hs.2 ht
          simp [feval_boolA, ha, hb]
        | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceDIte] at ht
          cases ht
          simp [feval_boolA, ha]
      | Stuck => simp [hv] at ht
      | OutOfFuel => simp [hv] at ht
    · cases h
  · cases h

theorem toBoolF_truth {V F : List Id} {e e' : Expr} (h : toBoolF V F e = some e') {m : Int} {E : Env}
    (hV : ∀ x ∈ V, ∃ w, lookup_var (env_vars E) x = .Ok w ∧ primValue w = true)
    (hF : BoolFns O P F) {c : Bool}
    (ht : ftruth noGraph O P m E e = .Ok c) : ftruth noGraph O P m E e' = .Ok c := by
  unfold toBoolF at h
  split at h
  · next es =>
    split at h
    · next hs =>
      cases h
      rw [ftruthA] at ht
      exact Inox.FMono.ftruth_of_bool
        (allA_and (fun a ha _ hd => bshF_bool hV hF (List.all_eq_true.mp hs a ha) hd) ht)
    · cases h
  · next es =>
    split at h
    · next hs =>
      cases h
      rw [ftruthA] at ht
      exact Inox.FMono.ftruth_of_bool
        (anyA_or (fun a ha _ hd => bshF_bool hV hF (List.all_eq_true.mp hs a ha) hd) ht)
    · cases h
  · next a b =>
    split at h
    · next hs =>
      cases h
      simp only [Bool.and_eq_true] at hs
      apply Inox.FMono.ftruth_of_bool
      rw [ftruthA] at ht
      simp only [fevalA]
      cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
      | Ok d =>
        have ha := bshF_bool hV hF hs.1 hv
        cases d with
        | true =>
          simp only [hv, ↓reduceDIte] at ht
          have hb := bshF_bool hV hF hs.2 ht
          simp [feval_boolA, ha, hb]
        | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceDIte] at ht
          cases ht
          simp [feval_boolA, ha]
      | Stuck => simp [hv] at ht
      | OutOfFuel => simp [hv] at ht
    · cases h
  · cases h

theorem boolFns_holds {Fs : List Fact} {fuel0 : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel0 env) : BoolFns O P (boolFns Fs) := by
  intro f hf
  obtain ⟨fact, hfact, heq⟩ := List.mem_filterMap.mp hf
  cases fact with
  | boolFn g =>
    simp only [Option.some.injEq] at heq
    subst heq
    exact hFs _ hfact
  | _ => simp at heq

/-- A quantifier holds or fails as another of the same parameters whose body holds or fails
wherever its own does in the instances. -/
theorem forall_body (hO : O.Sound) (hpf : partialFns P = false) {ps : List Param} {B B' : Expr} {tys : List TypeBinding}
    {vars : List Binding}
    (h : ∀ bs m c, Inox.Scoped.bkeys bs = param_ids ps →
      ftruth noGraph O P m (.Env tys (append_env bs vars)) B = .Ok c →
        ftruth noGraph O P m (.Env tys (append_env bs vars)) B' = .Ok c)
    {fuel : Int} {r : Bool}
    (ht : ftruth noGraph O P fuel (.Env tys vars) (.Forall ps B) = .Ok r) :
    ftruth noGraph O P fuel (.Env tys vars) (.Forall ps B') = .Ok r := by
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  have hi : ∀ vs m c, ftinstance noGraph O P m (.Env tys vars) ps vs B = .Ok c →
      ftinstance noGraph O P m (.Env tys vars) ps vs B' = .Ok c := by
    intro vs m c hm
    cases hb : bind_all (param_ids ps) vs with
    | Ok bs =>
      simp only [ftinstanceA, hb] at hm ⊢
      exact h bs m c (Inox.Scoped.bind_all_keys hb) hm
    | Stuck => simp [ftinstanceA, hb] at hm
    | OutOfFuel => simp [ftinstanceA, hb] at hm
  rcases Inox.FLocal.asmC_inv_total hO hpf ht with ⟨rfl, vs, hw, hvs, m, hm⟩ | ⟨rfl, hall⟩
  · exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hw, hvs, m, hi vs m _ hm⟩
  · refine (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun vs hvs => ?_
    obtain ⟨m, hm⟩ := hall vs hvs
    exact ⟨m, hi vs m _ hm⟩

end

theorem primVars_append {O : Oracle} {P : Program} {Fs : List Fact} {fuel0 : Int}
    {tys : List TypeBinding} {vars bs : List Binding} {ps : List Param}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel0 (.Env tys vars))
    (hk : Inox.Scoped.bkeys bs = param_ids ps) :
    ∀ x ∈ (primVars Fs).filter (fun x => !(param_ids ps).contains x),
      ∃ w, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok w ∧ primValue w = true := by
  intro x hx
  obtain ⟨hx, hxn⟩ := List.mem_filter.mp hx
  have hxn : x ∉ Inox.Scoped.bkeys bs := by rw [hk]; simpa using hxn
  obtain ⟨f, hf, hfx⟩ := List.mem_filterMap.mp hx
  cases f with
  | prim y =>
    simp only [Option.some.injEq] at hfx
    subst hfx
    obtain ⟨w, hl, hp⟩ := hFs _ hf
    exact ⟨w, by simp only [env_vars] at hl ⊢; rw [lookup_append_out bs vars _ hxn]; exact hl, hp⟩
  | typed y T =>
    obtain ⟨w, hl, ht⟩ := hFs _ hf
    have hp : primValue w = true := by
      cases T <;> simp at hfx <;> cases ht <;> rfl
    have hyx : y = x := by cases T <;> simp at hfx <;> exact hfx
    subst hyx
    exact ⟨w, by simp only [env_vars] at hl ⊢; rw [lookup_append_out bs vars _ hxn]; exact hl, hp⟩
  | _ => simp at hfx

theorem prenexFinish_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact}
    {r0 : List Param × Expr} {t' : Expr} (h : prenexFinish Fs r0 t' = true)
    {fuel0 : Int} {env : Env} (hFs : ∀ f ∈ Fs, f.Holds O P fuel0 env) :
    ∀ (m : Int) (r : Bool),
      ftruth noGraph O P m env (.Forall r0.1 r0.2) = .Ok r →
      ∃ m', ftruth noGraph O P m' env t' = .Ok r := by
  intro m r hm
  unfold prenexFinish at h
  split at h
  · next ps' B' =>
    rcases Bool.or_eq_true_iff.mp h with h | he
    · rcases Bool.or_eq_true_iff.mp h with h | he
      · rcases Bool.or_eq_true_iff.mp h with he | he
        · exact ⟨m, by rw [← exprEq_eq _ _ _ he]; exact hm⟩
        · obtain ⟨b, hb, he⟩ := any_some he
          refine ⟨m, ?_⟩
          rw [← exprEq_eq _ _ _ he]
          cases env with
          | Env tys vars =>
          exact forall_body hO hpf
            (fun bs m' c hk hB => toBool_truth hb (primVars_append hFs hk) hB) hm
      · obtain ⟨b, hb, he⟩ := any_some he
        refine ⟨m, ?_⟩
        rw [← exprEq_eq _ _ _ he]
        cases env with
        | Env tys vars =>
        exact forall_body hO hpf
          (fun bs m' c hk hB => toBoolF_truth hb (primVars_append hFs hk) (boolFns_holds hFs) hB) hm
    · -- the lifted body is the body of `t'` up to the names of the parameters of its lambdas
      simp only [Bool.and_eq_true] at he
      rw [← paramsEq_eq he.1]
      cases env with
      | Env tys vars =>
      exact ⟨m, forall_body hO hpf (fun bs m' c _ hB => by
        rw [← renP_truth hO hTW (fun _ h => by simp at h) 1000 _ _ he.2 m']; exact hB) hm⟩
  · cases h

theorem prenexCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact}
    {t t' : Expr} (h : prenexCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r hFs ht
  unfold prenexCheck at h
  split at h
  · next ps body ps' _ =>
    obtain ⟨m, hm⟩ := prenexGo_sound hO hpf hTW 64 ps body ((param_ids ps').drop ps.length) fuel env r ht
    exact prenexFinish_sound hO hpf hTW h hFs m r hm
  · cases h

theorem prenexBare_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact}
    {t t' : Expr} (h : prenexBare Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r hFs ht
  unfold prenexBare at h
  split at h
  · next ps' _ =>
    split at h
    · next ps1 body1 h1 =>
      obtain ⟨m1, hm1⟩ := liftBare1_sound hO hpf hTW h1 fuel env r ht
      obtain ⟨m2, hm2⟩ := prenexGo_sound hO hpf hTW 64 ps1 body1 ((param_ids ps').drop ps1.length) m1 env r hm1
      exact prenexFinish_sound hO hpf hTW h hFs m2 r hm2
    · cases h
  · cases h

end Inox.Steps.Prenex
