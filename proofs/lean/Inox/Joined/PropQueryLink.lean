/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PolLink
public import Inox.Joined.LemmaLink
public import Inox.Lowered.Eval
public import Inox.Lowered.Lower
public import Inox.Lowered.Values
public import Inox.Typing
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The propositions of the input lowered to propositions of the query

An expression of the query may be a proposition that calls predicates, such as the negation of a
call of a predicate of the query on what the input calls its predicate on. `qLow` is the lowering
by polarity (`PolLow`) whose contexts (`QCtx`) say whether they are at the top of the query and how
the variables in scope are lowered. Its leaves are left to `leaf`, the conditions of the assumptions
of the query that hold to `Gq`, and the calls of the predicates of the input are lowered to calls of
the predicates of the query that they are linked with (`prs`), whose arguments are lowered at the
kinds of the parameters (`predCallLow`). `predPairOk` checks that the body of the predicate of the
query is the lowering, at both polarities, of that of the predicate of the input, in the context of
its parameters. `qLow_ok`: where the leaves and the conditions are sound, and the arguments are
lowered soundly (`lowersCheck`), the lowering is sound (`PolLow.Ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-- The contexts of `qLow`: whether at the top of the query, and the lowering of the variables in
scope. -/
abbrev QCtx := Bool × (Id → Option (Expr × LK))

/-- A call of a predicate of the input lowered to a call of the predicate of the query that it is
linked with (`prs`: the predicate of the input, that of the query and the kinds of the parameters),
whose arguments are lowered at the kinds of the parameters. -/
def predCallLow (S : LSig) (prs : List (Id × Id × List LK)) (γ : QCtx) (e e' : Expr) : Bool :=
  match e, e' with
  | .FunctionInvocation f _ args, .FunctionInvocation g [] args' =>
    prs.any fun p => p.1 == f && p.2.1 == g &&
      lowersCheck S 1000 γ.2 (.Tuple args) (.Tuple args') (.tuple p.2.2)
  | _, _ => false

/-- The lowering of the propositions of the input with the leaves `leaf`, the conditions `Gq` and
the calls of `predCallLow`, in the contexts that `Inv` relates environments by. -/
def qLow (S : LSig) (prs : List (Id × Id × List LK)) (leaf : QCtx → Bool → Expr → Expr → Bool)
    (Gq : QCtx → Expr → Bool) (Inv : QCtx → Env → Env → Prop)
    (U : QCtx → Expr → Option (QCtx × Expr) := fun _ _ => none)
    (Di : QCtx → Expr → Bool := fun _ _ => true) : PolLow QCtx where
  Inv := Inv
  L := leaf
  Lc := fun γ _ => predCallLow S prs γ
  Gq := Gq
  extI := fun _ _ _ => none
  extQ := fun _ _ _ => none
  extB := fun _ _ _ _ _ => none
  U := U
  Di := Di

/-- `qLow` with no relation of environments, for the checks. -/
abbrev qLowB (S : LSig) (prs : List (Id × Id × List LK)) (leaf : QCtx → Bool → Expr → Expr → Bool)
    (Gq : QCtx → Expr → Bool) (U : QCtx → Expr → Option (QCtx × Expr) := fun _ _ => none)
    (Di : QCtx → Expr → Bool := fun _ _ => true) : PolLow QCtx :=
  qLow S prs leaf Gq (fun _ _ _ => True) U Di

/-- The lowerings of propositions and of bodies don't read the relation of environments. -/
theorem low_blow_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n, (∀ γ b e e', ({ K with Inv := I } : PolLow C).low n γ b e e' = K.low n γ b e e') ∧
      (∀ γ b e e', ({ K with Inv := I } : PolLow C).blow n γ b e e' = K.blow n γ b e e') := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun γ b e e' => by simp only [PolLow.low.eq_1],
      fun γ b e e' => by simp only [PolLow.blow.eq_1]⟩
  | succ n ih =>
    have hl : ∀ γ b es es', ({ K with Inv := I } : PolLow C).lows n γ b es es' = K.lows n γ b es es' := by
      intro γ b es
      induction es with
      | nil => intro es'; cases es' <;> simp only [PolLow.lows]
      | cons e es ihs => intro es'; cases es' <;> simp only [PolLow.lows, ih.1, ihs]
    refine ⟨fun γ b e e' => ?_, fun γ b e e' => ?_⟩
    · rw [PolLow.low.eq_def, PolLow.low.eq_def]
      simp only [ih.1, ih.2, hl]
    · rw [PolLow.blow.eq_def, PolLow.blow.eq_def]
      simp only [ih.1, ih.2]

/-- The lowering doesn't read the relation of environments. -/
theorem low_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n γ b e e', ({ K with Inv := I } : PolLow C).low n γ b e e' = K.low n γ b e e' :=
  fun n => (low_blow_inv_eq K I n).1

/-- The lowering of bodies doesn't read the relation of environments. -/
theorem blow_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n γ b e e', ({ K with Inv := I } : PolLow C).blow n γ b e e' = K.blow n γ b e e' :=
  fun n => (low_blow_inv_eq K I n).2

/-- The predicate `p.1` of the input is linked to the predicate `p.2.1` of the query, of no type
parameters, of distinct parameters and of as many parameters as kinds `p.2.2` as it: the body of
the input is lowered by `K` as a body (`blow`: a proposition under assumptions, a conditional, a
call...), at both polarities, to that of the query, in the context of the parameters. Or it is
what `sb` makes of the body, which keeps its truth (`TruthTo`). -/
def predPairOk (K : PolLow QCtx) (sb : List Id → List LK → Expr → Expr) (Ps Pqs : List FunDef) (p : Id × Id × List LK) : Bool :=
  match lookup_fun Ps p.1, lookup_fun Pqs p.2.1 with
  | .Ok (.FunDef f0 _ ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ b') =>
    f0 == p.1 && g0 == p.2.1 && tp'.isEmpty && decide ps'.Nodup && ps.length == p.2.2.length &&
      ps'.length == p.2.2.length &&
      (let low := fun b => K.blow 1001 (false, paramsCtx ps ps' p.2.2) true b b' &&
        K.blow 1001 (false, paramsCtx ps ps' p.2.2) false b b'
      low b || low (sb ps p.2.2 b))
  | _, _ => false

/-- The lemma `p.1` of the input is linked to the function `p.2.1` of the query, of no type
parameters, of distinct parameters and of as many parameters as kinds `p.2.2` as it, whose body
assumes a proposition `q'` and gives `true`: the body of the input, not a proposition of its own
form, is lowered by `K` to `q'`, at both polarities, in the context of the parameters. -/
def lemmaPairOk (K : PolLow QCtx) (Ps Pqs : List FunDef) (p : Id × Id × List LK) : Bool :=
  match lookup_fun Ps p.1, lookup_fun Pqs p.2.1 with
  | .Ok (.FunDef f0 _ ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ (.PropAssume q' (.BooleanLiteral true))) =>
    f0 == p.1 && g0 == p.2.1 && tp'.isEmpty && decide ps'.Nodup && ps.length == p.2.2.length &&
      ps'.length == p.2.2.length && !propForm b &&
      K.low 1001 (false, paramsCtx ps ps' p.2.2) true b q' &&
      K.low 1001 (false, paramsCtx ps ps' p.2.2) false b q'
  | _, _ => false

set_option linter.unusedTactic false in
theorem lemmaPairOk_sound {K : PolLow QCtx} {Ps Pqs : List FunDef} {p : Id × Id × List LK}
    (h : lemmaPairOk K Ps Pqs p = true) :
    ∃ tparams ps pts rt b ps' pts' rt' q',
      lookup_fun Ps p.1 = .Ok (.FunDef p.1 tparams ps pts rt b) ∧
      lookup_fun Pqs p.2.1 = .Ok (.FunDef p.2.1 [] ps' pts' rt'
        (.PropAssume q' (.BooleanLiteral true))) ∧ ps'.Nodup ∧
      ps.length = p.2.2.length ∧ ps'.length = p.2.2.length ∧ propForm b = false ∧
      ∀ c : Bool, K.low 1001 (false, paramsCtx ps ps' p.2.2) c b q' = true := by
  unfold lemmaPairOk at h
  split at h
  · next f0 tp ps pts rt b g0 tp' ps' pts' rt' q' hf hg =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hpf⟩, hT⟩, hF⟩ := h
      refine ⟨tp, ps, pts, rt, b, ps', pts', rt', q', hf, hg, hnd, hl1, hl2, hpf, fun c => ?_⟩
      cases c
      · exact hF
      · exact hT
  · cases h

theorem predPairOk_sound {K : PolLow QCtx} {sb : List Id → List LK → Expr → Expr} {Ps Pqs : List FunDef}
    {p : Id × Id × List LK} (h : predPairOk K sb Ps Pqs p = true) :
    ∃ tparams ps pts rt b ps' pts' rt' b' b1,
      lookup_fun Ps p.1 = .Ok (.FunDef p.1 tparams ps pts rt b) ∧
      lookup_fun Pqs p.2.1 = .Ok (.FunDef p.2.1 [] ps' pts' rt' b') ∧ ps'.Nodup ∧
      ps.length = p.2.2.length ∧ ps'.length = p.2.2.length ∧ (b1 = b ∨ b1 = sb ps p.2.2 b) ∧
      ∀ c : Bool, K.blow 1001 (false, paramsCtx ps ps' p.2.2) c b1 b' = true := by
  unfold predPairOk at h
  split at h
  · next f0 tp ps pts rt b g0 tp' ps' pts' rt' b' hf hg =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, h⟩ := h
    rcases h with ⟨hT, hF⟩ | ⟨hT, hF⟩
    · exact ⟨tp, ps, pts, rt, b, ps', pts', rt', b', _, hf, hg, hnd, hl1, hl2, .inl rfl, fun c => by
        cases c; exacts [hF, hT]⟩
    · exact ⟨tp, ps, pts, rt, b, ps', pts', rt', b', _, hf, hg, hnd, hl1, hl2, .inr rfl, fun c => by
        cases c; exacts [hF, hT]⟩
  · cases h

/-- An expression lowered (`lower`), where `lowersCheck` accepts its lowering: the expression of
the query and its kind. -/
def lowChk (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK))
    (e : Expr) : Option (Expr × LK) :=
  match lower S lc 1000 Γ e with
  | some (e', k) => if lowersCheck S 1000 Γ e e' k then some (e', k) else none
  | none => none

/-- The expression without the assumptions in its operands of arithmetic and in the branches of
its conditionals: where the expression has a value, it has the same (`fevalA_stripAsm`). -/
def stripAsm : Expr → Expr
  | .Assume _ x => stripAsm x
  | .Plus a b => .Plus (stripAsm a) (stripAsm b)
  | .Minus a b => .Minus (stripAsm a) (stripAsm b)
  | .Times a b => .Times (stripAsm a) (stripAsm b)
  | .Division a b => .Division (stripAsm a) (stripAsm b)
  | .Remainder a b => .Remainder (stripAsm a) (stripAsm b)
  | .Modulo a b => .Modulo (stripAsm a) (stripAsm b)
  | .UMinus a => .UMinus (stripAsm a)
  | .IfExpr c a b => .IfExpr c (stripAsm a) (stripAsm b)
  | e => e

/-- An expression that has a value has it without its assumptions (`stripAsm`). -/
theorem fevalA_stripAsm {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    (e : Expr) {v : Value} (h : fevalA A G O P f env e = .Ok v) :
    fevalA A G O P f env (stripAsm e) = .Ok v := by
  have bin : ∀ (mk : Expr → Expr → Expr) (op : Value → Value → Result Value) (a b : Expr),
      (∀ A G O P f env x y, fevalA A G O P f env (mk x y) = (match fevalA A G O P f env x with
        | .Ok a => (match fevalA A G O P f env y with
          | .Ok b => op a b | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) →
      fevalA A G O P f env (mk a b) = .Ok v →
      (∀ w, fevalA A G O P f env a = .Ok w → fevalA A G O P f env (stripAsm a) = .Ok w) →
      (∀ w, fevalA A G O P f env b = .Ok w → fevalA A G O P f env (stripAsm b) = .Ok w) →
      fevalA A G O P f env (mk (stripAsm a) (stripAsm b)) = .Ok v := by
    intro mk op a b hmk h ha hb
    rw [hmk] at h ⊢
    split at h
    · next x hx =>
      split at h
      · next y hy => rw [ha _ hx, hb _ hy]; exact h
      · cases h
      · cases h
    · cases h
    · cases h
  cases e with
  | Assume p x =>
    rw [fevalA] at h
    split at h
    · split at h
      · simp only [stripAsm]; exact fevalA_stripAsm x h
      · cases h
    · cases h
    · cases h
  | Plus a b =>
    simp only [stripAsm]
    exact bin .Plus arith_plus a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | Minus a b =>
    simp only [stripAsm]
    exact bin .Minus arith_minus a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | Times a b =>
    simp only [stripAsm]
    exact bin .Times arith_times a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | Division a b =>
    simp only [stripAsm]
    exact bin .Division arith_div a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | Remainder a b =>
    simp only [stripAsm]
    exact bin .Remainder arith_rem a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | Modulo a b =>
    simp only [stripAsm]
    exact bin .Modulo arith_mod a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
        (fun _ h => fevalA_stripAsm a h) (fun _ h => fevalA_stripAsm b h)
  | UMinus a =>
    rw [fevalA] at h
    split at h
    · next x hx => simp only [stripAsm]; rw [fevalA, fevalA_stripAsm a hx]; exact h
    · cases h
    · cases h
  | IfExpr c a b =>
    rw [fevalA] at h
    split at h
    · next d hd =>
      simp only [stripAsm]
      rw [fevalA, hd]
      split at h
      · next hdt => simp only [hdt, dite_true]; exact fevalA_stripAsm a h
      · next hdt => simp only [hdt]; exact fevalA_stripAsm b h
    · cases h
    · cases h
  | _ => simpa only [stripAsm] using h
termination_by sizeOf e

/-- The values of expressions that have them are those of the expressions without their
assumptions (`stripAsm`). -/
theorem feval_listA_stripAsm {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P f env es = .Ok vs →
      feval_listA A G O P f env (es.map stripAsm) = .Ok vs
  | [], _, h => h
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        rw [List.map_cons, feval_listA, fevalA_stripAsm e hv, feval_listA_stripAsm hws]
      · cases h
      · cases h
    · cases h
    · cases h

/-- The conditions of the assumptions of the expression in its operands of arithmetic, which
hold where it has a value (`argConds_true`). -/
def argConds : Expr → List Expr
  | .Assume c x => c :: argConds x
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    argConds a ++ argConds b
  | .UMinus a => argConds a
  | _ => []

theorem argConds_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    (e : Expr) {v : Value} (h : fevalA A G O P f env e = .Ok v) :
    ∀ c ∈ argConds e, feval_boolA A G O P f env c = .Ok true := by
  have bin : ∀ (mk : Expr → Expr → Expr) (op : Value → Value → Result Value) (a b : Expr),
      (∀ A G O P f env x y, fevalA A G O P f env (mk x y) = (match fevalA A G O P f env x with
        | .Ok a => (match fevalA A G O P f env y with
          | .Ok b => op a b | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) →
      fevalA A G O P f env (mk a b) = .Ok v →
      (∀ w, fevalA A G O P f env a = .Ok w → ∀ c ∈ argConds a, feval_boolA A G O P f env c = .Ok true) →
      (∀ w, fevalA A G O P f env b = .Ok w → ∀ c ∈ argConds b, feval_boolA A G O P f env c = .Ok true) →
      ∀ c ∈ argConds a ++ argConds b, feval_boolA A G O P f env c = .Ok true := by
    intro mk op a b hmk h ha hb c hc
    rw [hmk] at h
    split at h
    · next x hx =>
      split at h
      · next y hy =>
        rcases List.mem_append.mp hc with hc | hc
        · exact ha _ hx c hc
        · exact hb _ hy c hc
      · cases h
      · cases h
    · cases h
    · cases h
  cases e with
  | Assume p x =>
    rw [fevalA] at h
    split at h
    · next d hd =>
      split at h
      · next hdt =>
        subst hdt
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hd
        · exact argConds_true x h c hc
      · cases h
    · cases h
    · cases h
  | Plus a b =>
    exact bin .Plus arith_plus a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | Minus a b =>
    exact bin .Minus arith_minus a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | Times a b =>
    exact bin .Times arith_times a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | Division a b =>
    exact bin .Division arith_div a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | Remainder a b =>
    exact bin .Remainder arith_rem a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | Modulo a b =>
    exact bin .Modulo arith_mod a b (fun _ _ _ _ _ _ _ _ => by rw [fevalA]; rfl) h
      (fun _ h => argConds_true a h) (fun _ h => argConds_true b h)
  | UMinus a =>
    rw [fevalA] at h
    split at h
    · next x hx => exact argConds_true a hx
    · cases h
    · cases h
  | _ => simp [argConds]
termination_by sizeOf e

/-- The conditions of the assumptions in the arguments of a call (`argConds`). -/
def callConds : Expr → List Expr
  | .FunctionInvocation _ _ args => args.flatMap argConds
  | _ => []

/-- The call with its arguments without their assumptions (`stripAsm`). -/
def stripCall : Expr → Expr
  | .FunctionInvocation f tps args => .FunctionInvocation f tps (args.map stripAsm)
  | e => e

theorem feval_listA_ok_mem {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int}
    {env : Env} : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P f env es = .Ok vs →
      ∀ e ∈ es, ∃ v, fevalA A G O P f env e = .Ok v
  | [], _, _, _, he => by cases he
  | e :: es, vs, h, a, ha => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨v, hv⟩
        · exact feval_listA_ok_mem hws a ha
      · cases h
      · cases h
    · cases h
    · cases h

/-- A call that holds or fails does so without the assumptions of its arguments (`stripCall`),
whose conditions hold (`callConds`). -/
theorem ftruthA_stripCall {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {e : Expr} {b : Bool} (h : ftruthA A G O P f env e = .Ok b) :
    ftruthA A G O P f env (stripCall e) = .Ok b ∧
      ∀ c ∈ callConds e, feval_boolA A G O P f env c = .Ok true := by
  cases e with
  | FunctionInvocation g tps args =>
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
    cases hv : fevalA A G O P f env (.FunctionInvocation g tps args) with
    | Ok v =>
      have hv' := hv
      rw [fevalA] at hv'
      split at hv'
      · next vs hvs =>
        refine ⟨?_, fun c hc => ?_⟩
        · simp only [stripCall]
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm]), fevalA,
            feval_listA_stripAsm hvs]
          dsimp only
          rw [hv']
          rw [hv] at h
          exact h
        · simp only [callConds, List.mem_flatMap] at hc
          obtain ⟨a, ha, hc⟩ := hc
          obtain ⟨w, hw⟩ := feval_listA_ok_mem hvs a ha
          exact argConds_true a hw c hc
      · cases hv'
      · cases hv'
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  | _ => exact ⟨h, fun c hc => by simp [callConds] at hc⟩

/-- An argument of a call lowered (`lowChk`): as the expression without its assumptions
(`stripAsm`), whose value it has where it has one, or else as it is. -/
def lowArg (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK))
    (a : Expr) : Option (Expr × LK) :=
  (lowChk S lc Γ (stripAsm a)).or (lowChk S lc Γ a)

/-- The arguments of a call lowered (`lowArg`): the expressions of the query and their kinds. -/
def lowArgs (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK)) :
    List Expr → Option (List (Expr × LK))
  | [] => some []
  | a :: as => match lowArg S lc Γ a, lowArgs S lc Γ as with
    | some p, some ls => some (p :: ls)
    | _, _ => none

theorem lowChk_ok {S : LSig} {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : lowChk S lc Γ e = some (e', k)) :
    lowersCheck S 1000 Γ e e' k = true := by
  unfold lowChk at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- An assumption that has a value has that of the expression that it assumes the condition of. -/
theorem fevalA_assume_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {p x : Expr} {v : Value} (h : fevalA A G O P f env (.Assume p x) = .Ok v) :
    fevalA A G O P f env x = .Ok v := by
  rw [fevalA] at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h
  · cases h

/-- An argument that `lowArg` lowers has the value of an expression that `lowersCheck` lowers to
its lowering. -/
theorem lowArg_ok {S : LSig} {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)}
    {a a' : Expr} {k : LK} (h : lowArg S lc Γ a = some (a', k)) :
    ∃ e, lowersCheck S 1000 Γ e a' k = true ∧ ∀ (A : Asm) (G : Graph) (O : Oracle) (P : Program)
      (f : Int) (env : Env) (v : Value), fevalA A G O P f env a = .Ok v →
        fevalA A G O P f env e = .Ok v := by
  unfold lowArg at h
  cases hx : lowChk S lc Γ (stripAsm a) with
  | some r =>
    rw [hx] at h
    change some r = some (a', k) at h
    cases h
    exact ⟨_, lowChk_ok hx, fun _ _ _ _ _ _ _ hv => fevalA_stripAsm _ hv⟩
  | none =>
    rw [hx] at h
    change lowChk S lc Γ a = some (a', k) at h
    exact ⟨_, lowChk_ok h, fun _ _ _ _ _ _ _ hv => hv⟩

/-- The calls of the functions `ufs` of the input that the query unfolds into their bodies: the
body of the function, in the context that lowers each of its parameters as the argument of the call
is lowered (`lowArgs`). The body is then lowered as a body (`PolLow.blow`), with less fuel than the
call. -/
def unfoldQ (S : LSig) (lc : List Param → Expr → Option Id) (Ps : List FunDef) (ufs : List Id)
    (γ : QCtx) : Expr → Option (QCtx × Expr)
  | .FunctionInvocation f _ args =>
    if f ∈ ufs then
      match lookup_fun Ps f, lowArgs S lc γ.2 args with
      | .Ok (.FunDef f0 _ ps _ _ b), some ls =>
        if f0 = f ∧ ps.length = ls.length then some ((false, fun x => (ps.zip ls).lookup x), b)
        else none
      | _, _ => none
    else none
  | _ => none

section Sound
variable {Gs G : Graph} {O : Oracle} {Ps Pqs : List FunDef} {cs cs' : List Constructor}
  {ss ss' : List ADTSort} {is is' : List Interpretation} {eqm eqm' : FunctionEquality}
  {ft ft' : FunctionTypes} {S : LSig} {prs : List (Id × Id × List LK)}
  {leaf : QCtx → Bool → Expr → Expr → Bool} {Gq : QCtx → Expr → Bool}
  {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {CT : DCodes}
  {Itop : Env → Env → Prop}

/-- The relation of environments of `qLow`: at the top, that of `Itop`, and in any context, that
the variables in scope have values that relate (`EnvOk`). -/
def qInv (G : Graph) (O : Oracle) (Pq : Program) (K : CMap) (C : Codes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (CT : DCodes)
    (Itop : Env → Env → Prop) (γ : QCtx) (env env' : Env) : Prop :=
  (γ.1 = true → Itop env env') ∧ ∃ B, EnvOk G O Pq K C T Cd B γ.2 env env' CT

/-- The lowering of the propositions of the input is sound where its leaves and the conditions
that it says hold are, and the expressions are lowered soundly (`lowersCheck`), with the
predicates of the input and of the query that it links (`predPairOk`) answered by none of the
graphs, their bodies keep their truth where `sb` changes them (`hsb`), and the calls that `U` unfolds (`hU`) are of functions of the input, whose bodies it gives,
in contexts that relate the environments of the bodies to that of the call. -/
theorem qLow_okU {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    {sb : List Id → List LK → Expr → Expr} (hO : O.Sound)
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq U Di) sb Ps Pqs p = true)
    (hsb : ∀ ps ks b vs bs, Has T Cd (.tuple ks) (.TupleV vs) → bind_all ps vs = .Ok bs →
      ∀ tys, TruthTo Gs O (.Program Ps cs ss is eqm ft) (.Env tys bs) b (sb ps ks b))
    (hGs : ∀ p ∈ prs, Gs p.1 = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hleaf : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ b e e', leaf γ b e e' = true → ∀ f,
      ftruth Gs O (.Program Ps cs ss is eqm ft) f env e = .Ok b →
      EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' e') b)
    (hGq : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ p', Gq γ p' = true → EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' p') true)
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v')
    (hU : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ e γb body, U γ e = some (γb, body) →
      ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
        ∃ tparams params, FunIn f tparams params body (.Program Ps cs ss is eqm ft) ∧
        ∀ fuel vs, feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
          ∀ tys bs, bind_all params vs = .Ok bs →
            qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γb (.Env tys bs) env') :
    (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') := by
  have hblowEq : ∀ n γ c e e', (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).blow n γ c e e' =
      (qLowB S prs leaf Gq U Di).blow n γ c e e' := blow_inv_eq (qLowB S prs leaf Gq U Di) _
  refine ⟨hleaf, hGq, fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ _ _ _ _ h => (by cases h), ?_, hU⟩
  intro γ env env' hI b e e' hLc
  simp only [qLow] at hLc
  unfold predCallLow at hLc
  split at hLc
  swap
  · cases hLc
  next f tps args g args' =>
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hLc
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨⟨rfl, rfl⟩, hla⟩ := hpe
  obtain ⟨tparams, ps, pts, rt, body, ps', pts', rt', body', body1, hf, hg, hnd, hl1, hl2, hb1, hlow⟩ :=
    predPairOk_sound (hpairs p hp)
  refine ⟨p.1, tps, args, rfl, hGs p hp, tparams, ps, body, ⟨pts, rt, hf⟩, ?_⟩
  intro fuel vs hvs
  obtain ⟨B, hEo⟩ := hI.2
  have htup : feval Gs O (.Program Ps cs ss is eqm ft) fuel env (.Tuple args) = .Ok (.TupleV vs) := by
    simp only [fevalA, hvs]
  obtain ⟨hHas, t', rt1, B', hB'⟩ := hVal env' B γ.2 env _ _ _ fuel _ hEo hla htup
  obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt1
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  refine ⟨(false, paramsCtx ps ps' p.2.2), 1001, body1, body', .Env (bind_types [] [] (env_types env')) bs',
    fun tys bs hbs => ?_, by rw [hblowEq]; exact hlow b, fun h => ?_⟩
  · rw [hbs0] at hbs
    cases hbs
    refine ⟨⟨fun h => (by cases h), 0, envOk_params hl 0⟩, ?_⟩
    rcases hb1 with rfl | rfl
    · exact .refl _
    · exact hsb _ _ _ _ _ hHas hbs0 tys
  · exact call_of_body (tparams := []) (tps := []) hO (hG p hp) ⟨pts', rt', hg⟩
      ⟨B', fun m hm => eval_tuple_inv (hB' m hm)⟩ hbs' h

/-- Where the lowering of the propositions of the input is sound (`PolLow.Ok`), the calls of a
predicate of the input that it links (`prs`, `predPairOk`), at values that relate to those of the
arguments of a call of the predicate of the query, hold and fail as that call does. -/
theorem pair_truth {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    {sb : List Id → List LK → Expr → Expr} (hO : O.Sound)
    (hK : (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq U Di) sb Ps Pqs p = true)
    (hsb : ∀ ps ks b vs bs, Has T Cd (.tuple ks) (.TupleV vs) → bind_all ps vs = .Ok bs →
      ∀ tys, TruthTo Gs O (.Program Ps cs ss is eqm ft) (.Env tys bs) b (sb ps ks b))
    (hGs : ∀ p ∈ prs, Gs p.1 = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    {p : Id × Id × List LK} (hp : p ∈ prs) {vs vs' : List Value}
    (hHas : Has T Cd (.tuple p.2.2) (.TupleV vs)) (hvks : VKs K C p.2.2 vs vs' CT)
    {env' : Env} {args' : List Expr}
    (hargs : ∃ N : Int, ∀ m, N ≤ m → feval_list G O (.Program Pqs cs' ss' is' eqm' ft') m env' args' = .Ok vs')
    {n : Int} {tps : List Ty} {tenv : List TypeBinding} {r : Bool}
    (h : ctruthA (asmC Gs O (.Program Ps cs ss is eqm ft)) Gs O (.Program Ps cs ss is eqm ft) n p.1 tps
      tenv vs = .Ok r) :
    EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env'
      (.FunctionInvocation p.2.1 [] args')) r := by
  have hblowEq : ∀ n γ c e e', (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).blow n γ c e e' =
      (qLowB S prs leaf Gq U Di).blow n γ c e e' := blow_inv_eq (qLowB S prs leaf Gq U Di) _
  obtain ⟨tparams, ps, pts, rt, body, ps', pts', rt', body', body1, hf, hg, hnd, hl1, hl2, hb1, hlow⟩ :=
    predPairOk_sound (hpairs p hp)
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvks).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvks hbs0
  refine call_of_body (tparams := []) (tps := []) hO (hG p hp) ⟨pts', rt', hg⟩ hargs hbs' ?_
  refine PolLow.ctruth_soundT hO hK (hGs p hp) ⟨pts, rt, hf⟩ (fun tys bs hbs => ?_)
    (by rw [hblowEq]; exact hlow r) h
  rw [hbs0] at hbs
  cases hbs
  refine ⟨⟨fun h => (by cases h), 0, envOk_params hl 0⟩, ?_⟩
  rcases hb1 with rfl | rfl
  · exact .refl _
  · exact hsb _ _ _ _ _ hHas hbs0 tys

/-- A call of a predicate of the input that `predCallLow` lowers with any signature `S'` that lowers
its arguments soundly (`hVal'`), such as one that lowers more than the signature of the lowering
`qLow`, holds and fails as the call of the query that it is lowered to, where `qLow` is sound. -/
theorem invPredCall_truth {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    {sb : List Id → List LK → Expr → Expr} {S' : LSig} (hO : O.Sound)
    (hK : (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq U Di) sb Ps Pqs p = true)
    (hsb : ∀ ps ks b vs bs, Has T Cd (.tuple ks) (.TupleV vs) → bind_all ps vs = .Ok bs →
      ∀ tys, TruthTo Gs O (.Program Ps cs ss is eqm ft) (.Env tys bs) b (sb ps ks b))
    (hGs : ∀ p ∈ prs, Gs p.1 = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hVal' : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S' 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v')
    {γ : QCtx} {B : Int} {env env' : Env}
    (hE : EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B γ.2 env env' CT) {e e' : Expr}
    (hl : predCallLow S' prs γ e e' = true) {f : Int} {b : Bool}
    (hf : ftruth Gs O (.Program Ps cs ss is eqm ft) f env e = .Ok b) :
    EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' e') b := by
  unfold predCallLow at hl
  split at hl
  swap
  · cases hl
  next fn tps args g args' =>
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨⟨rfl, rfl⟩, hla⟩ := hpe
  rw [ftruthA_call] at hf
  split at hf
  · next vs hvs =>
    have htup : feval Gs O (.Program Ps cs ss is eqm ft) f env (.Tuple args) = .Ok (.TupleV vs) := by
      simp only [fevalA, hvs]
    obtain ⟨hHas, t', rt1, B', hB'⟩ := hVal' env' B γ.2 env _ _ _ f _ hE hla htup
    obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt1
    exact pair_truth hO hK hpairs hsb hGs hG hp hHas hvrs ⟨B', fun m hm => eval_tuple_inv (hB' m hm)⟩ hf
  · cases hf
  · cases hf

/-- `qLow_okU` with no calls unfolded. -/
theorem qLow_ok (hO : O.Sound)
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq) (fun _ _ b => b) Ps Pqs p = true)
    (hGs : ∀ p ∈ prs, Gs p.1 = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hleaf : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ b e e', leaf γ b e e' = true → ∀ f,
      ftruth Gs O (.Program Ps cs ss is eqm ft) f env e = .Ok b →
      EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' e') b)
    (hGq : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ p', Gq γ p' = true → EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' p') true)
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v') :
    (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop)).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') :=
  qLow_okU hO hpairs (fun _ _ _ _ _ _ _ _ => .refl _) hGs hG hleaf hGq hVal (fun _ _ _ _ _ _ _ h => by cases h)

/-- The parameters of a function bound to the values of the arguments of a call, whose lowerings
`lowArgs` accepts, relate to the lowered arguments. -/
theorem lowArgs_envOk
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v')
    {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)} {B : Int} {env E' : Env}
    (hE : EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT) {fuel : Int} :
    ∀ (args : List Expr) (ls : List (Expr × LK)), lowArgs S lc Γ args = some ls →
      ∀ (ps : List Id) (vs : List Value) (bs : List Binding) (tys : List TypeBinding),
      feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
      bind_all ps vs = .Ok bs →
      ∃ B', EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B'
        (fun x => (ps.zip ls).lookup x) (.Env tys bs) E' CT
  | [], ls, h, ps, vs, bs, tys, _, _ => by
    simp only [lowArgs, Option.some.injEq] at h
    subst h
    exact ⟨0, fun x y k hx => by simp at hx⟩
  | a :: as, ls, h, ps, vs, bs, tys, hvs, hbs => by
    simp only [lowArgs] at h
    split at h
    · next ak ls' ha hls =>
        obtain ⟨a', k⟩ := ak
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨e0, hck, hev⟩ := lowArg_ok ha
        rw [feval_listA] at hvs
        split at hvs
        · next v hv =>
          split at hvs
          · next vs' hvs' =>
            simp only [Result.Ok.injEq] at hvs
            subst hvs
            cases ps with
            | nil => simp [bind_all] at hbs
            | cons p ps' =>
              rw [bind_all] at hbs
              split at hbs
              · next bs' hbs' =>
                simp only [Result.Ok.injEq] at hbs
                subst hbs
                obtain ⟨hHas, v', hvk, B1, hB1⟩ := hVal E' B Γ env e0 a' k fuel v hE hck
                  (hev _ _ _ _ _ _ _ hv)
                obtain ⟨B2, hB2⟩ := lowArgs_envOk hVal hE as ls' hls ps' vs' bs' tys hvs' hbs'
                refine ⟨max B1 B2, fun x y k2 hx => ?_⟩
                by_cases hxp : x = p
                · subst hxp
                  simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true,
                    Option.some.injEq, Prod.mk.injEq] at hx
                  obtain ⟨rfl, rfl⟩ := hx
                  exact ⟨v, by simp [env_vars, lookup_var], hHas, v', hvk,
                    fun m hm => hB1 m (le_trans (le_max_left _ _) hm)⟩
                · have hb : (x == p) = false := by simpa using hxp
                  have hx' : (ps'.zip ls').lookup x = some (y, k2) := by
                    simpa only [List.zip_cons_cons, List.lookup, hb] using hx
                  obtain ⟨u, hu, hHu, u', hvu, hu'⟩ := hB2 x y k2 hx'
                  refine ⟨u, ?_, hHu, u', hvu, fun m hm => hu' m (le_trans (le_max_right _ _) hm)⟩
                  simp only [env_vars] at hu ⊢
                  simp [lookup_var, hxp, hu]
              · cases hbs
              · cases hbs
          · cases hvs
          · cases hvs
        · cases hvs
        · cases hvs
    · cases h

/-- The calls that `unfoldQ` unfolds are of functions of the input, answered by none of the graphs,
whose bodies it gives, in contexts that relate the parameters to the lowered arguments. -/
theorem unfoldQ_ok {lc : List Param → Expr → Option Id} {ufs : List Id}
    (hGu : ∀ f ∈ ufs, Gs f = none)
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v') :
    ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ e γb body, unfoldQ S lc Ps ufs γ e = some (γb, body) →
      ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
        ∃ tparams params, FunIn f tparams params body (.Program Ps cs ss is eqm ft) ∧
        ∀ fuel vs, feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
          ∀ tys bs, bind_all params vs = .Ok bs →
            qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γb (.Env tys bs) env' := by
  intro γ env env' hI e γb body h
  cases e
  case FunctionInvocation f tps args =>
    simp only [unfoldQ] at h
    split at h
    · next hf =>
      split at h
      · next f0 tp ps pts rt b ls hl hls =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, -⟩ := hc
          refine ⟨f0, tps, args, rfl, hGu f0 hf, tp, ps, ⟨pts, rt, hl⟩, fun fuel vs hvs tys bs hbs => ?_⟩
          obtain ⟨B, hE⟩ := hI.2
          exact ⟨fun h => (by cases h), lowArgs_envOk hVal hE args ls hls ps vs bs tys hvs hbs⟩
        · cases h
      · cases h
    · cases h
  all_goals simp [unfoldQ] at h

/-- The lemmas `lps` of the input that `lemmaPairOk` links to functions of the query, answered by
none of the graphs: a call of one that holds or fails (`r`, read as a proposition from its
result), at arguments that relate to those of the query, is one of the query that gives `true` or
is stuck at any fuel from `1` on (`Source.lem`). -/
theorem lemmaPairs_sound {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    (hO : O.Sound)
    (hK : (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok
      Gs G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    {lps : List (Id × Id × List LK)}
    (hpairs : ∀ p ∈ lps, lemmaPairOk (qLowB S prs leaf Gq U Di) Ps Pqs p = true)
    (hGs : ∀ p ∈ lps, Gs p.1 = none) (hG : ∀ p ∈ lps, G p.2.1 = none)
    {f g : Id} {ks : List LK} (hf : (f, g, ks) ∈ lps) {vs vs' : List Value}
    (hHas : Has T Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs K C ks vs vs' CT)
    (tps tps' : List Ty) (tenv tenv' : List TypeBinding) {n : Int} {r : Bool}
    (h : leafT (fcall Gs O (.Program Ps cs ss is eqm ft) n f tps tenv vs) (fun t penv =>
      if n ≤ 0 then .OutOfFuel else if propForm t then
        ftruth Gs O (.Program Ps cs ss is eqm ft) (n - 1) penv t else .Stuck) = .Ok r)
    {m : Int} (hm : 0 < m) :
    fcall G O (.Program Pqs cs' ss' is' eqm' ft') m g tps' tenv' vs' =
      if r then .Ok (.BoolV true) else .Stuck := by
  obtain ⟨tparams, ps, pts, rt, b, ps', pts', rt', q', hfl, hgl, hnd, hl1, hl2, hpf, hlow⟩ :=
    lemmaPairOk_sound (hpairs _ hf)
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  have hlow' := (low_inv_eq (qLowB S prs leaf Gq U Di)
    (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) 1001
    (false, paramsCtx ps ps' ks) r b q').trans (hlow r)
  exact PolLow.lemma_call hO hK (hGs _ hf) ⟨pts, rt, hfl⟩ hpf (hG _ hf) ⟨pts', rt', hgl⟩ hbs'
    (fun bs hbs => by
      rw [hbs0] at hbs
      cases hbs
      exact ⟨fun h => (by cases h), 0, envOk_params hl 0⟩) hlow' h hm

end Sound

end Inox.Joined
