/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.GtOf
public import Inox.Joined.TcvOfTyped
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
# Expressions that never get stuck

`noStuck fs cs ss GT ok lf n K Γ e` checks that the evaluation of the expression `e`, with any
fuel, never gets stuck, wherever its free variables have values of their types in `Γ`, and those of
`K` values of the constructors that `K` gives (`noStuck_sound`). It may run out of fuel: unlike
`valued`, which finds that `e` has a value, it accepts calls of recursive functions. It accepts the
operators whose operands are of the types that they take, as `tcE` finds them, divisions by
literals other than `0`, selections of fields that every constructor of the sort has or that the
constructor of the variable has where an earlier conjunct, the premise of an implication or the
condition of a conditional tests it, and calls of the functions of `ok` without type parameters,
at arguments of the types of their parameters, whose bodies are themselves so (`OkBodies`). The
expressions of `lf`, which never get stuck (`NsLeafOk`), are accepted too, so that other forms, such
as the applications of known function values, can be added without redoing the induction.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The constructor `c` has the field `f`. -/
def ctorField (cs : List Constructor) (c f : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ fs) => fs.any fun | .Param g _ => g == f
  | _ => false

/-- What `e` says of the constructor of a variable where it is true. -/
def ctorFact : Expr → List (Id × Id)
  | .IsConstructor (.Variable x) c => [(x, c)]
  | _ => []

/-- The conjuncts `es` are Booleans that never get stuck, each where those before it are true. -/
def andNS (N : List (Id × Id) → Expr → Bool) (ty : Expr → Option Ty) :
    List (Id × Id) → List Expr → Bool
  | _, [] => true
  | K, a :: es => isTy .BooleanType (ty a) && N K a && andNS N ty (ctorFact a ++ K) es

/-- `f` is a function of `ok` without type parameters, whose parameters have the types `As`. -/
def callSig (fs : List FunDef) (ok : Id → Bool) (f : Id) (As : List Ty) : Bool :=
  ok f && match lookup_fun fs f with
    | .Ok (.FunDef _ [] ids pts _ _) => ids.length == As.length && ebeqs As (erase_all pts)
    | _ => false

/-- The expression never gets stuck, as found within `n` of its nested expressions. -/
def noStuck (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (ok : Id → Bool) (lf : List (Id × Ty) → Expr → Bool) :
    Nat → List (Id × Id) → List (Id × Ty) → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, K, Γ, e =>
    let ty := tcE cs ss GT [] Γ
    let N := noStuck fs cs ss GT ok lf n K Γ
    lf Γ e || match e with
    | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral | .Lambda _ _ => true
    | .Variable x => (ibVarTy Γ x).isSome
    | .Let y v b => N v && match ty v with
      | some T => noStuck fs cs ss GT ok lf n (K.filter (·.1 != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c t f => isTy .BooleanType (ty c) && N c &&
      noStuck fs cs ss GT ok lf n (ctorFact c ++ K) Γ t && N f
    | .And es => andNS (fun K' => noStuck fs cs ss GT ok lf n K' Γ) ty K es
    | .Or es => es.all fun a => isTy .BooleanType (ty a) && N a
    | .Implies a b => isTy .BooleanType (ty a) && isTy .BooleanType (ty b) && N a &&
      noStuck fs cs ss GT ok lf n (ctorFact a ++ K) Γ b
    | .Not a => isTy .BooleanType (ty a) && N a
    | .Equals a b => bothTy (foTy ss (foSorts cs ss)) (ty a) (ty b) && N a && N b
    | .Plus a b | .Minus a b | .Times a b => bothTy numTy (ty a) (ty b) && N a && N b
    | .UMinus a => bothTy numTy (ty a) (ty a) && N a
    | .Division a (.IntegerLiteral d) | .Remainder a (.IntegerLiteral d)
    | .Modulo a (.IntegerLiteral d) => d != 0 && isTy .IntegerType (ty a) && N a
    | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
      bothTy ordTy (ty a) (ty b) && N a && N b
    | .IsConstructor a _ => (ty e).isSome && N a
    | .ADTSelector a f => N a && match ty a with
      | some (.ADTType s _) => everyField cs s f (fun _ => false) || match a with
        | .Variable x => match K.lookup x with
          | some c => ctorField cs c f
          | none => false
        | _ => false
      | _ => false
    | .FunctionInvocation f [] es => es.all N && match tcL cs ss GT [] Γ es with
      | some As => callSig fs ok f As
      | none => false
    | _ => false

variable {O : Oracle} {P : Program}

/-- The variables of `K` have values of the constructors that `K` gives. -/
def KOk (K : List (Id × Id)) (vs : List Binding) : Prop :=
  ∀ x c, K.lookup x = some c → ∃ t xs, lookup_var vs x = .Ok (.ADTV c t xs)

/-- The expressions of `lf` never get stuck. -/
def NsLeafOk (O : Oracle) (P : Program) (lf : List (Id × Ty) → Expr → Bool) : Prop :=
  ∀ n Γ e vs, lf Γ e = true → CtxW O P Γ vs → CtxBound Γ vs e →
    eval O P true n (.Env [] vs) e ≠ .Stuck

theorem nsLeafOk_false : NsLeafOk O P fun _ _ => false := fun _ _ _ _ h => by cases h

/-- The bodies of the functions of `ok` without type parameters never get stuck, in the context
of the types of their parameters. -/
def OkBodies (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (ok : Id → Bool)
    (lf : List (Id × Ty) → Expr → Bool) : Prop :=
  ∀ f nm ids pts r b, ok f = true → lookup_fun (pFs P) f = .Ok (.FunDef nm [] ids pts r b) →
    ∃ D, noStuck (pFs P) (pCs P) (pSs P) GT ok lf D [] (ids.zip (erase_all pts)) b = true

theorem kOk_nil {vs : List Binding} : KOk [] vs := fun _ _ h => by simp at h

theorem kOk_filter {K : List (Id × Id)} {vs : List Binding} (h : KOk K vs) (y : Id) (w : Value) :
    KOk (K.filter (·.1 != y)) (.Binding y w :: vs) := by
  intro x c hx
  by_cases hxy : x = y
  · subst hxy
    exfalso
    have := (lookup_filter_some (q := fun z => z != x) hx).1
    simp at this
  · have := (lookup_filter_some (q := fun z => z != y) hx).2
    obtain ⟨t, xs, h1⟩ := h x c this
    exact ⟨t, xs, by simp only [lookup_var, hxy, dite_false]; exact h1⟩

theorem ne_stuck_of_ok {α : Type} {r : Result α} {v : α} (h : r = .Ok v) : r ≠ .Stuck := by
  subst h; exact nofun

theorem oof_ne_stuck {α : Type} : (Result.OutOfFuel : Result α) ≠ .Stuck := nofun

section
variable {GT : List (Callee × List Ty × List Ty × Ty)} {ok : Id → Bool}
  {lf : List (Id × Ty) → Expr → Bool}

/-- A fact of `ctorFact` holds where its expression is true. -/
theorem kOk_fact {n : Int} {K : List (Id × Id)} {vs : List Binding} {a : Expr} (hK : KOk K vs)
    (h : eval O P true n (.Env [] vs) a = .Ok (.BoolV true)) : KOk (ctorFact a ++ K) vs := by
  unfold ctorFact
  split
  · next x c =>
    intro z d hz
    simp only [List.cons_append, List.nil_append, List.lookup_cons] at hz
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, Option.some.injEq] at hz
      subst hz
      rw [eval] at h
      simp only [eval, env_vars] at h
      split at h
      · next w hw =>
        split at h
        · next d' t xs =>
          simp only [Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq] at h
          subst h
          exact ⟨t, xs, hw⟩
        · cases h
      · cases h
      · cases h
    · have : (z == x) = false := by simpa using hzx
      rw [this] at hz
      exact hK z d hz
  · simpa using hK

theorem bool_of_tcv {T : Ty} {v : Value} (hT : T = .BooleanType) (h : TCW O P (erase T) v) :
    ∃ b, v = .BoolV b := by
  subst hT
  cases h with
  | base h => cases v <;> simp [baseV] at h; exact ⟨_, rfl⟩

end

theorem bool_of_tcv' {T : Ty} {v : Value} (hT : T = .BooleanType) (h : TCW O P (erase T) v) :
    ∃ b, v = .BoolV b := bool_of_tcv hT h

theorem int_of_tcv {T : Ty} {v : Value} (hT : T = .IntegerType) (h : TCW O P (erase T) v) :
    ∃ i, v = .IntV i := by
  subst hT
  cases h with
  | base h => cases v <;> simp [baseV] at h; exact ⟨_, rfl⟩

/-- The values of a list of expressions that never get stuck. -/
theorem list_ns {n : Int} {env : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, eval O P true n env a ≠ .Stuck) → eval_list O P true n env es ≠ .Stuck
  | [], _ => by rw [eval_list]; exact nofun
  | a :: es, h => by
    rw [eval_list]
    cases ha : eval O P true n env a with
    | Ok v =>
      dsimp only
      cases hs : eval_list O P true n env es with
      | Ok xs => exact nofun
      | Stuck => exact absurd hs (list_ns fun b hb => h b (.tail _ hb))
      | OutOfFuel => exact nofun
    | Stuck => exact absurd ha (h a (.head _))
    | OutOfFuel => exact nofun

/-- The values of a list of typed expressions are of their types. -/
theorem list_tcv {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {Γ : List (Id × Ty)} {n : Int} {env : Env} : ∀ {es : List Expr} {As : List Ty} {xs : List Value},
    (∀ a ∈ es, ∀ T v, tcE cs ss GT [] Γ a = some T → eval O P true n env a = .Ok v →
      TCW O P (erase T) v) →
    tcL cs ss GT [] Γ es = some As → eval_list O P true n env es = .Ok xs → TCWL O P As xs
  | [], As, xs, _, hA, hx => by
    simp only [tcL, Option.some.injEq] at hA
    rw [eval_list] at hx
    cases hA; cases hx; exact .nil
  | a :: es, As, xs, h, hA, hx => by
    simp only [tcL] at hA
    split at hA
    · next T Ts hT hTs =>
      cases hA
      rw [eval_list] at hx
      cases ha : eval O P true n env a with
      | Ok v =>
        rw [ha] at hx
        dsimp only at hx
        cases hs : eval_list O P true n env es with
        | Ok ys =>
          rw [hs] at hx
          cases hx
          have := h a (.head _) T v hT ha
          rw [tcE_erased' hT] at this
          exact .cons this (list_tcv (fun b hb => h b (.tail _ hb)) hTs hs)
        | Stuck => rw [hs] at hx; cases hx
        | OutOfFuel => rw [hs] at hx; cases hx
      | Stuck => rw [ha] at hx; cases hx
      | OutOfFuel => rw [ha] at hx; cases hx
    · cases hA

section
variable {GT : List (Callee × List Ty × List Ty × Ty)} {ok : Id → Bool}
  {lf : List (Id × Ty) → Expr → Bool}

/-- `noStuck` at fuel at most `k`. -/
def NSAt (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (ok : Id → Bool)
    (lf : List (Id × Ty) → Expr → Bool) (k : Nat) : Prop :=
  ∀ (d : Nat) (n : Int) (K : List (Id × Id)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding),
    n.toNat ≤ k → noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K Γ e = true → CtxW O P Γ vs →
    CtxBound Γ vs e → KOk K vs → eval O P true n (.Env [] vs) e ≠ .Stuck

theorem noStuck_step (hO : O.SoundRest) (hM : CallMono O P) (hGT : GTOk P GT)
    (hL : NsLeafOk O P lf) (hOk : OkBodies P GT ok lf) (k : Nat)
    (IHk : ∀ k' < k, NSAt O P GT ok lf k') : NSAt O P GT ok lf k := by
  intro d
  induction d with
  | zero => intro n K Γ e vs _ h; simp [noStuck] at h
  | succ d IH =>
  intro n K Γ e vs hn h hV hB hK
  have ty : ∀ {a : Expr} {T : Ty} {v : Value}, tcE (pCs P) (pSs P) GT [] Γ a = some T →
      (∀ x, occurs_free x a = true → occurs_free x e = true) →
      eval O P true n (.Env [] vs) a = .Ok v → TCW O P (erase T) v :=
    fun hT hs hv => tcv_eval hO hM n GT hGT [] Γ _ _ [] vs hT hV (fun x hx => hB x (hs x hx))
      tyAgree_nil _ hv
  have IH' : ∀ {K' : List (Id × Id)} {a : Expr},
      noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K' Γ a = true →
      (∀ x, occurs_free x a = true → occurs_free x e = true) → KOk K' vs →
      eval O P true n (.Env [] vs) a ≠ .Stuck :=
    fun h hs hk => IH n _ Γ _ vs hn h hV (fun x hx => hB x (hs x hx)) hk
  have hbool : ∀ {a : Expr}, isTy .BooleanType (tcE (pCs P) (pSs P) GT [] Γ a) = true →
      (∀ x, occurs_free x a = true → occurs_free x e = true) →
      eval O P true n (.Env [] vs) a ≠ .Stuck →
      eval_bool O P true n (.Env [] vs) a ≠ .Stuck ∧
        ∀ b, eval_bool O P true n (.Env [] vs) a = .Ok b →
          eval O P true n (.Env [] vs) a = .Ok (.BoolV b) := by
    intro a hT hs hne
    rw [eval_bool]
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      obtain ⟨b, rfl⟩ := bool_of_tcv rfl (ty (isTy_inv hT) hs hv)
      exact ⟨nofun, fun c hc => by cases hc; rfl⟩
    | Stuck => exact absurd hv hne
    | OutOfFuel => exact ⟨nofun, fun c hc => by cases hc⟩
  have two : ∀ {f : Ty → Bool} {a b : Expr} {v w : Value},
      bothTy f (tcE (pCs P) (pSs P) GT [] Γ a) (tcE (pCs P) (pSs P) GT [] Γ b) = true →
      (∀ x, occurs_free x a = true ∨ occurs_free x b = true → occurs_free x e = true) →
      eval O P true n (.Env [] vs) a = .Ok v → eval O P true n (.Env [] vs) b = .Ok w →
      ∃ T, f T = true ∧ TCW O P T v ∧ TCW O P T w := by
    intro f a b v w hT hs hv hw
    unfold bothTy at hT
    split at hT
    · next T U hTa hTb =>
      simp only [Bool.and_eq_true] at hT
      obtain rfl := ebeq_sound hT.1
      have h1 := ty hTa (fun x hx => hs x (.inl hx)) hv
      have h2 := ty hTb (fun x hx => hs x (.inr hx)) hw
      rw [tcE_erased' hTa] at h1 h2
      exact ⟨_, hT.2, h1, h2⟩
    · cases hT
  -- two operands that never get stuck, and an operation of their values that doesn't either
  have twoNS : ∀ {f : Ty → Bool} {a b : Expr} {op : Value → Value → Result Value},
      bothTy f (tcE (pCs P) (pSs P) GT [] Γ a) (tcE (pCs P) (pSs P) GT [] Γ b) = true →
      (∀ x, occurs_free x a = true ∨ occurs_free x b = true → occurs_free x e = true) →
      noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K Γ a = true →
      noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K Γ b = true →
      (∀ T v w, f T = true → TCW O P T v → TCW O P T w → op v w ≠ .Stuck) →
      (match eval O P true n (.Env [] vs) a with
        | .Ok v => match eval O P true n (.Env [] vs) b with
          | .Ok w => op v w
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel) ≠ .Stuck := by
    intro f a b op hT hs ha hb hop
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      dsimp only
      cases hw : eval O P true n (.Env [] vs) b with
      | Ok w =>
        obtain ⟨T, hf, h1, h2⟩ := two hT hs hv hw
        exact hop T v w hf h1 h2
      | Stuck => exact absurd hw (IH' hb (fun x hx => hs x (.inr hx)) hK)
      | OutOfFuel => exact nofun
    | Stuck => exact absurd hv (IH' ha (fun x hx => hs x (.inl hx)) hK)
    | OutOfFuel => exact nofun
  -- the result of a match on a value
  have okNS : ∀ {α : Type} {r : Result α} {v : α}, r = .Ok v → r ≠ .Stuck := fun h => by
    subst h; exact nofun
  have hand : ∀ (L : List Expr) (K' : List (Id × Id)),
      (∀ a ∈ L, ∀ x, occurs_free x a = true → occurs_free x e = true) → KOk K' vs →
      andNS (fun K'' => noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K'' Γ)
        (tcE (pCs P) (pSs P) GT [] Γ) K' L = true →
      eval_and O P true n (.Env [] vs) L ≠ .Stuck := by
    intro L
    induction L with
    | nil => intro _ _ _ _; rw [eval_and]; exact nofun
    | cons a L ih =>
      intro K' hs hK' h
      simp only [andNS, Bool.and_eq_true] at h
      obtain ⟨⟨hT, ha⟩, hr⟩ := h
      have hsa := hs a (.head _)
      obtain ⟨hb1, hb2⟩ := hbool hT hsa (IH' ha hsa hK')
      rw [eval_and]
      cases hb : eval_bool O P true n (.Env [] vs) a with
      | Ok b =>
        dsimp only
        split
        · next hbt =>
          subst hbt
          exact ih _ (fun a' ha' => hs a' (.tail _ ha')) (kOk_fact hK' (hb2 _ hb)) hr
        · exact nofun
      | Stuck => exact absurd hb hb1
      | OutOfFuel => exact nofun
  have hor : ∀ (L : List Expr),
      (∀ a ∈ L, ∀ x, occurs_free x a = true → occurs_free x e = true) →
      (L.all fun a => isTy .BooleanType (tcE (pCs P) (pSs P) GT [] Γ a) &&
        noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K Γ a) = true →
      eval_or O P true n (.Env [] vs) L ≠ .Stuck := by
    intro L
    induction L with
    | nil => intro _ _; rw [eval_or]; exact nofun
    | cons a L ih =>
      intro hs h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨⟨hT, ha⟩, hr⟩ := h
      have hsa := hs a (.head _)
      obtain ⟨hb1, -⟩ := hbool hT hsa (IH' ha hsa hK)
      rw [eval_or]
      cases hb : eval_bool O P true n (.Env [] vs) a with
      | Ok b =>
        dsimp only
        split
        · exact nofun
        · exact ih (fun a' ha' => hs a' (.tail _ ha')) hr
      | Stuck => exact absurd hb hb1
      | OutOfFuel => exact nofun
  by_cases hlf : lf Γ e = true
  · exact hL n Γ e vs hlf hV hB
  have hlf' : lf Γ e = false := by simpa using hlf
  clear hlf
  cases e <;> simp only [noStuck, hlf', Bool.false_or, Bool.false_eq_true] at h
  case Variable x =>
    obtain ⟨a, ha⟩ := (hB x (by simp [occurs_free])).1 h
    rw [eval]; exact okNS (by simpa [env_vars] using ha)
  case IntegerLiteral | BooleanLiteral | UnitLiteral | Lambda => rw [eval]; exact nofun
  case Let y v b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, h⟩ := h
    split at h
    rotate_left
    · cases h
    next T hT =>
    rw [eval]
    cases hw : eval O P true n (.Env [] vs) v with
    | Ok w =>
      dsimp only
      simp only [env_bind]
      exact IH n _ _ b _ hn h
        (ctxV_cons hV y (ty hT (fun x hx => by simp [occurs_free, hx]) hw))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (kOk_filter hK y w)
    | Stuck => exact absurd hw (IH' hv (fun x hx => by simp [occurs_free, hx]) hK)
    | OutOfFuel => exact nofun
  case IfExpr c t f =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
    have hs : ∀ x, occurs_free x c = true → occurs_free x (.IfExpr c t f) = true := fun x hx => by
      simp [occurs_free, hx]
    obtain ⟨hb1, hb2⟩ := hbool hc hs (IH' h1 hs hK)
    rw [eval]
    cases hb : eval_bool O P true n (.Env [] vs) c with
    | Ok b =>
      dsimp only
      split
      · next hbt =>
        subst hbt
        exact IH' h2 (fun x hx => by simp [occurs_free, hx]) (kOk_fact hK (hb2 _ hb))
      · exact IH' h3 (fun x hx => by simp [occurs_free, hx]) hK
    | Stuck => exact absurd hb hb1
    | OutOfFuel => exact nofun
  case And es =>
    rw [eval]
    exact hand es K (fun a ha x hx => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
      hK h
  case Or es =>
    rw [eval]
    exact hor es (fun a ha x hx => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha) h
  case Implies a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
    have hs1 : ∀ x, occurs_free x a = true → occurs_free x (.Implies a b) = true := fun x hx => by
      simp [occurs_free, hx]
    have hs2 : ∀ x, occurs_free x b = true → occurs_free x (.Implies a b) = true := fun x hx => by
      simp [occurs_free, hx]
    obtain ⟨hb1, hb2⟩ := hbool ha hs1 (IH' h1 hs1 hK)
    rw [eval]
    cases hc : eval_bool O P true n (.Env [] vs) a with
    | Ok c =>
      dsimp only
      split
      · next hct =>
        subst hct
        have hK' := kOk_fact hK (hb2 _ hc)
        obtain ⟨hd1, -⟩ := hbool hb hs2 (IH' h2 hs2 hK')
        cases hd : eval_bool O P true n (.Env [] vs) b with
        | Ok _ => exact nofun
        | Stuck => exact absurd hd hd1
        | OutOfFuel => exact nofun
      · exact nofun
    | Stuck => exact absurd hc hb1
    | OutOfFuel => exact nofun
  case Not a =>
    simp only [Bool.and_eq_true] at h
    have hs : ∀ x, occurs_free x a = true → occurs_free x (.Not a) = true := fun x hx => by
      simp [occurs_free, hx]
    obtain ⟨hb1, -⟩ := hbool h.1 hs (IH' h.2 hs hK)
    rw [eval]
    cases hc : eval_bool O P true n (.Env [] vs) a with
    | Ok _ => exact nofun
    | Stuck => exact absurd hc hb1
    | OutOfFuel => exact nofun
  case Equals a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hT, ha⟩, hb⟩ := h
    rw [eval]
    refine twoNS hT (fun x hx => by rcases hx with hx | hx <;> simp [occurs_free, hx]) ha hb ?_
    intro T v w hf hv hw
    obtain ⟨r, hr⟩ := value_eq_ok_fo (n := n) hO hf (tr_valTy (tcv_tr (Ws := (· = O)) (l := none) hv))
      (tr_valTy (tcv_tr (Ws := (· = O)) (l := none) hw))
    rw [hr]
    exact nofun
  case Plus a b | Minus a b | Times a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hT, ha⟩, hb⟩ := h
    rw [eval]
    refine twoNS hT (fun x hx => by rcases hx with hx | hx <;> simp [occurs_free, hx]) ha hb ?_
    intro T v w hf hv hw
    first
      | obtain ⟨r, hr⟩ := (num_ops hf hv hw).1; rw [hr]; exact nofun
      | obtain ⟨r, hr⟩ := (num_ops hf hv hw).2.1; rw [hr]; exact nofun
      | obtain ⟨r, hr⟩ := (num_ops hf hv hw).2.2.1; rw [hr]; exact nofun
  case UMinus a =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hT, ha⟩ := h
    have hs : ∀ x, occurs_free x a = true → occurs_free x (.UMinus a) = true := fun x hx => by
      simp [occurs_free, hx]
    rw [eval]
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      dsimp only
      obtain ⟨T, hf, h1, -⟩ := two hT (fun x hx => by rcases hx with hx | hx <;> exact hs x hx) hv hv
      obtain ⟨r, hr⟩ := (num_ops hf h1 h1).2.2.2
      rw [hr]; exact nofun
    | Stuck => exact absurd hv (IH' ha hs hK)
    | OutOfFuel => exact nofun
  case Division a b | Remainder a b | Modulo a b =>
    cases b <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    case IntegerLiteral d =>
    obtain ⟨⟨hd, hT⟩, ha⟩ := h
    have hd : d ≠ 0 := by simpa using hd
    have hlit : eval O P true n (.Env [] vs) (.IntegerLiteral d) = .Ok (.IntV d) := by rw [eval]
    rw [eval, hlit]
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      dsimp only
      obtain ⟨i, rfl⟩ := int_of_tcv rfl (ty (isTy_inv hT) (fun x hx => by simp [occurs_free, hx]) hv)
      first
        | (simp only [arith_div, hd, dite_false]; exact nofun)
        | (simp only [arith_rem, hd, dite_false]; exact nofun)
        | (simp only [arith_mod, hd, dite_false]; exact nofun)
    | Stuck => exact absurd hv (IH' ha (fun x hx => by simp [occurs_free, hx]) hK)
    | OutOfFuel => exact nofun
  case LessThan a b | LessEquals a b | GreaterThan a b | GreaterEquals a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hT, ha⟩, hb⟩ := h
    rw [eval]
    refine twoNS hT (fun x hx => by rcases hx with hx | hx <;> simp [occurs_free, hx]) ha hb ?_
    intro T v w hf hv hw
    first
      | (obtain ⟨r, hr⟩ := (ord_ops hf hv hw).1; simp only [hr]; exact nofun)
      | (obtain ⟨r, hr⟩ := (ord_ops hf hv hw).2; simp only [hr]; exact nofun)
      | (obtain ⟨r, hr⟩ := (ord_ops hf hw hv).1; simp only [hr]; exact nofun)
      | (obtain ⟨r, hr⟩ := (ord_ops hf hw hv).2; simp only [hr]; exact nofun)
  case IsConstructor a c =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨T, hT⟩, ha⟩ := h
    have hs : ∀ x, occurs_free x a = true → occurs_free x (.IsConstructor a c) = true :=
      fun x hx => by simpa [occurs_free] using hx
    simp only [tcE] at hT
    split at hT
    rotate_left
    · cases hT
    next s tps hTa =>
    rw [eval]
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      dsimp only
      obtain ⟨c', xs, Fs, rfl, -, -⟩ := tcv_adt (ty hTa hs hv)
      exact nofun
    | Stuck => exact absurd hv (IH' ha hs hK)
    | OutOfFuel => exact nofun
  case ADTSelector a f =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    have hs : ∀ x, occurs_free x a = true → occurs_free x (.ADTSelector a f) = true :=
      fun x hx => by simpa [occurs_free] using hx
    split at h
    rotate_left
    · cases h
    next s tps hTa =>
    rw [eval]
    cases hv : eval O P true n (.Env [] vs) a with
    | Ok v =>
      dsimp only
      obtain ⟨c, xs, Fs, rfl, hFs, hx⟩ := tcv_adt (ty hTa hs hv)
      dsimp only
      unfold ctorTys at hFs
      split at hFs
      rotate_left
      · cases hFs
      next k s' fs _ tparams _ _ hk _ =>
      split at hFs
      rotate_left
      · cases hFs
      next hss =>
      cases hFs
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      have hany : (fs.any fun | .Param g _ => g == f) = true := by
        simp only [Bool.or_eq_true] at h
        rcases h with hf | hf
        · have := List.all_eq_true.mp hf _ (lookup_ctor_mem' hk)
          simp only [hss.1, bne_self_eq_false, Bool.false_or, List.any_eq_true] at this ⊢
          obtain ⟨p, hp, hpf⟩ := this
          exact ⟨p, hp, by cases p; simpa using hpf⟩
        · split at hf
          rotate_left
          · cases hf
          next x =>
          split at hf
          rotate_left
          · cases hf
          next c' hc' =>
          obtain ⟨t', ys, hy⟩ := hK x c' hc'
          rw [eval] at hv
          simp only [env_vars, hy, Result.Ok.injEq, Value.ADTV.injEq] at hv
          obtain ⟨rfl, -, -⟩ := hv
          simp only [ctorField, hk, List.any_eq_true] at hf ⊢
          obtain ⟨p, hp, hpf⟩ := hf
          exact ⟨p, hp, by cases p; simpa using hpf⟩
      obtain ⟨r, hr⟩ := select_field_any (xs := xs) (by
        rw [← tcvl_length hx, erase_all_len, List.length_map]) hany
      obtain ⟨fs', cs, ss, is, eqs, ft⟩ := P
      simp only [pCs] at hk
      simp only [hk, hr]
      exact nofun
    | Stuck => exact absurd hv (IH' ha hs hK)
    | OutOfFuel => exact nofun
  case FunctionInvocation f tps es =>
    cases tps with
    | cons => simp at h
    | nil =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    split at h
    rotate_left
    · cases h
    next As hAs =>
    have hs : ∀ a ∈ es, ∀ x, occurs_free x a = true →
        occurs_free x (.FunctionInvocation f [] es) = true :=
      fun a ha x hx => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha
    have h1 := List.all_eq_true.mp h1
    rw [eval]
    cases hxs : eval_list O P true n (.Env [] vs) es with
    | Ok xs =>
      dsimp only
      have hx : TCWL O P As xs := list_tcv (fun a ha T v hT hv => ty hT (hs a ha) hv) hAs hxs
      simp only [callSig, Bool.and_eq_true] at h
      obtain ⟨hok, h⟩ := h
      split at h
      rotate_left
      · cases h
      next nm ids pts r b hg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, hpt⟩ := h
      obtain rfl := ebeqs_sound hpt
      obtain ⟨D, hD⟩ := hOk f nm ids pts r b hok hg
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_eq, List.append_nil]
      rw [call]
      split
      · exact nofun
      next hn0 =>
      have hV' : CtxW O P (ids.zip (erase_all pts)) bs := by
        have := ctxV_bind (A := .none O) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := erase_all pts)
          (by rw [erase_all_erase_all]; exact hx) hbs
        rwa [List.append_nil, hap] at this
      have hB' : CtxBound (ids.zip (erase_all pts)) bs b := by
        have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs
          fun x _ _ => by simp [ibVarTy, lookup_var]
        rwa [List.append_nil, hap] at this
      have hk1 : k - 1 < k := by omega
      have := IHk (k - 1) hk1 D (n - 1) [] _ b bs (by omega) hD hV' hB' kOk_nil
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hg
      simp only [hg, hbs, bind_types]
      exact this
    | Stuck => exact absurd hxs (list_ns fun a ha => IH' (h1 a ha) (hs a ha) hK)
    | OutOfFuel => exact nofun

/-- An expression of `noStuck` never gets stuck. -/
theorem noStuck_sound (hO : O.SoundRest) (hM : CallMono O P) (hGT : GTOk P GT)
    (hL : NsLeafOk O P lf) (hOk : OkBodies P GT ok lf) {d : Nat} {K : List (Id × Id)}
    {Γ : List (Id × Ty)} {e : Expr} {vs : List Binding}
    (h : noStuck (pFs P) (pCs P) (pSs P) GT ok lf d K Γ e = true) (hV : CtxW O P Γ vs)
    (hB : CtxBound Γ vs e) (hK : KOk K vs) (n : Int) :
    eval O P true n (.Env [] vs) e ≠ .Stuck := by
  have : ∀ k, NSAt O P GT ok lf k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IHk => exact noStuck_step hO hM hGT hL hOk k IHk
  exact this n.toNat d n K Γ e vs (Nat.le_refl _) h hV hB hK


end

/-! ## Expressions whose calls are of functions that never get stuck -/

/-- The functions that `GT` has an instance of. -/
def gtFns (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) : Bool := GT.any (·.1 == .DefinedFun f)

/-- The body of the defined function, if it has no type parameters, never gets stuck. -/
def okBody (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Callee → Bool
  | .DefinedFun f => match lookup_fun fs f with
    | .Ok (.FunDef _ [] ids pts _ b) =>
      noStuck fs cs ss GT (gtFns GT) (fun _ _ => false) 1000 [] (ids.zip (erase_all pts)) b
    | _ => true
  | .UninterpretedFun _ | .Assumption .. => true

theorem okBodies_of {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : (GT.all fun q => okBody (pFs P) (pCs P) (pSs P) GT q.1) = true) : OkBodies P GT (gtFns GT) (fun _ _ => false) := by
  intro f nm ids pts r b hf hl
  obtain ⟨q, hq, hqf⟩ := List.any_eq_true.mp hf
  have := List.all_eq_true.mp h q hq
  simp only [beq_iff_eq] at hqf
  rw [hqf] at this
  simp only [okBody, hl] at this
  exact ⟨_, this⟩

/-- `e` never gets stuck where its variables have values of their types in `Γ`: it is of `noStuck`, and so are
the bodies of the functions that it calls, which may be recursive. -/
def callsRun (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (Γ : List (Id × Ty))
    (e : Expr) : Bool :=
  let GT := gtOf fs cs ss e
  noStuck fs cs ss GT (gtFns GT) (fun _ _ => false) 1000 [] Γ e && GT.all fun q => okBody fs cs ss GT q.1

theorem callsRun_sound (hO : O.Sound) {Γ : List (Id × Ty)} {e : Expr} {vs : List Binding}
    (h : callsRun (pFs P) (pCs P) (pSs P) Γ e = true) (hV : CtxW O P Γ vs) (hB : CtxBound Γ vs e)
    (n : Int) : feval noGraph O P n (.Env [] vs) e ≠ .Stuck := by
  simp only [callsRun, Bool.and_eq_true] at h
  rw [Inox.FMono.feval_eq_asmC, Inox.QEquiv.eval_with_eq]
  let qa := Inox.FMono.qaOf (asmC noGraph O P)
  exact noStuck_sound (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa)
    (by have := gtOf_ok P e; rwa [show progFuns P = pFs P by cases P; rfl] at this) nsLeafOk_false
    (okBodies_of h.2) h.1 (fun x T a hx ha => (hV x T a hx ha).weak) hB kOk_nil n

end Inox.Joined
