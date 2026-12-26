/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamLets
public import Inox.Joined.LamCut
public import Inox.Joined.ClassClo
public import Inox.Joined.OneType
public import Inox.Joined.PureTerms
public import Inox.QuantSubst
public import Inox.Rules.EqLawsCheck
public import Inox.Rules.Units
import all Inox.FEval
import all Inox.Rules.LamCheck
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
# Lambdas that compute with the variables that they capture

A lambda whose body has a term of the variables that it captures alone, such as `2 * c` in
`fun x => 2 * c + x`, has the code of the lambda that captures the value of this term instead
(`LamSrc.lift_coded`). Two lambdas are then equal where the terms of their bodies are, although they capture
other variables, or the terms are of another form.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

/-! ## Evaluation with the oracle's answers -/

/-- `cut_eval_all`, with the oracle's answers. -/
theorem cut_eval {W : Oracle} {P : Program} {σ : List (Id × Expr × Expr)} {e : Expr} {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}
    (hnb : noBind (fun x => decide (x ∈ cutKeys σ)) e = true)
    (hag : ∀ z, occurs_free z e = true → z ∉ cutHs σ → lookup_var v1 z = lookup_var v2 z)
    (hH : ∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) e) = false)
    (hfill : ∀ p ∈ σ, eval W P true n (.Env tys v1) p.2.1 = eval W P true n (.Env tys v2) p.2.2) :
    eval W P true n (.Env tys v1) (cutE (cut1 σ) e) =
      eval W P true n (.Env tys v2) (cutE (cut2 σ) e) := by
  rw [← eval_with_answer, ← eval_with_answer]
  exact cut_eval_all _ e (Nat.lt_succ_self _) n tys v1 v2 hnb hag hH
    (fun p hp => by rw [eval_with_answer, eval_with_answer]; exact hfill p hp)

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

section
variable [ByResults] {O : Oracle}

/-- **The function values of two lambdas, one of whose bodies the steps make another that matches a term**
(`m1`) that evaluates in `V1` as the body of the other in `V2`, are of one class (`ResOk`). -/
theorem csame_of_evals (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) {Ts : List Ty} {U : Ty} (hU : ResOk O R.program Ts U)
    {Γ : List (Id × Ty)} {F : List Inox.Simplified.Fact} {ps : List Param}
    {b c m1 m2 : Expr} (hc : c ∈ sameBodies R Γ F ps b) {xs : List IdPair}
    (hp : pair_expr [] [] [] (.Lambda ps c) (.Lambda ps m1) = some xs) {vs V1 V2 : List Binding}
    (f1 : SelfT O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)))
    (f2 : TCV O R.program (.FunctionType Ts U) (.ClosureV ps m2 (.Env [] V2)))
    (hC : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps) xs = .Ok bx →
      CtxH O R.program Γ (.Env [] (append_env bx vs)))
    (hE : ∀ xs, TCVL O R.program Ts xs → ∀ bx, bind_all (param_ids ps) xs = .Ok bx →
      ∀ (As : Asm) (m : Int), ∀ f ∈ F, f.Holds (A := As) O R.program m (.Env [] (append_env bx vs)))
    (hv : ∀ x y, IdPair.IdPair x y ∈ xs →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs x) (lookup_var V1 y))
    (hap : ∀ W, World O R.program W → ∀ xs bx, bind_all (param_ids ps) xs = .Ok bx → ∀ n,
      eval W R.program true n (.Env [] (append_env bx V1)) m1 =
        eval W R.program true n (.Env [] (append_env bx V2)) m2) :
    CSame O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) (.ClosureV ps m2 (.Env [] V2)) := by
  have hev := clo_ev_pairs hp hv
  have app : ∀ {W : Oracle}, World O R.program W → ∀ (n : Int) (xs : List Value),
      apply W R.program true n (.ClosureV ps m1 (.Env [] V1)) xs =
        apply W R.program true n (.ClosureV ps m2 (.Env [] V2)) xs := by
    intro W w n xs
    rw [apply, apply]
    split
    · rfl
    · cases hb : bind_all (param_ids ps) xs with
      | Ok bx => exact hap W w xs bx hb _
      | _ => rfl
  refine csame_of_ev_results hO hTW hU f1 f2 (fun {_} w {n xs r} hx hr => ?_) fun {_} w {n xs r} hx hr => ?_
  · obtain ⟨n, hr⟩ := (apply_sameBodies hO hG hc (hC xs hx) (hE xs hx) w r).1 ⟨n, hr⟩
    refine ⟨n, ?_⟩
    rw [← app w n xs]
    exact apply_equiv hO hTW w hev hr
  · rw [← app w n xs] at hr
    obtain ⟨r', hr', he⟩ := apply_equiv hO hTW w (Inox.Equivalent.eqv_symm hev) hr
    obtain ⟨m, hm⟩ := (apply_sameBodies hO hG hc (hC xs hx) (hE xs hx) w r').2 ⟨n, hr'⟩
    exact ⟨m, r', hm, he⟩

end

/-! ## Scalars -/

section
variable [inst : Inox.Bridge.FunTyping]

/-- The kind of the values of the scalar type `T` that both Inox and Logos have. -/
def scalarK : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .BVType s w => if s then none else some (.bv s w)
  | _ => none

/-- The kinds of scalars that are lowered to themselves. -/
def selfK : LK → Bool
  | .int | .prim | .bool | .real | .str | .bv _ _ => true
  | _ => false

theorem vk_self {K : CMap} {C : Inox.Lowered.Codes} {CT : DCodes} {k : LK} {v v' : Value} (hk : selfK k = true)
    (h : VK K C k v v' CT) : v' = v := by
  cases k <;> simp only [selfK, Bool.false_eq_true] at hk <;> simp only [VK] at h <;> exact h.2

/-- A value of a scalar type in Logos is of its kind, is lowered to itself, and is the value that any
datatypes give. -/
theorem scalar_val {T : Ty} {k : LK} (hk : scalarK T = some k) {D : List Data} {v : Value} (h : HasV D v T) :
    (∀ (S : LSig) (C : Inox.Lowered.Codes) (Cd : Vals) (CT : DCodes), Inox.Lowered.Has S.kinds Cd k v ∧ VK S.cmap C k v v CT) ∧
      (valKOf T).has v ∧ (∀ D', HasV D' v T ∧ trV D' v = trV D v) := by
  cases T <;> simp only [scalarK, reduceCtorEq] at hk
  all_goals try split at hk
  all_goals cases hk
  all_goals cases v <;> simp only [HasV] at h
  · exact ⟨fun _ _ _ _ => ⟨.int _, ⟨_, rfl⟩, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨trivial, rfl⟩⟩
  · exact ⟨fun _ _ _ _ => ⟨.bool _, ⟨_, rfl⟩, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨trivial, rfl⟩⟩
  · obtain ⟨q, rfl, rfl⟩ := id h
    have hq : (0 : Int) < (q.den : Int) := by exact_mod_cast q.pos
    have hr : RealOk q.num q.den := by
      refine ⟨hq, ?_⟩
      have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
        unfold Inox.Semantics.abs; split <;> omega
      rw [ha, Inox.Bridge.gcd_nat]
      exact_mod_cast q.reduced
    exact ⟨fun _ _ _ _ => ⟨.real hr, ⟨_, _, rfl, hr⟩, rfl⟩, ⟨_, _, rfl, by omega⟩,
      fun _ => ⟨⟨q, rfl, rfl⟩, rfl⟩⟩
  · exact ⟨fun _ _ _ _ => ⟨.str h, ⟨_, rfl, h⟩, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨h, rfl⟩⟩
  · obtain ⟨rfl, rfl, h⟩ := id h
    exact ⟨fun _ _ _ _ => ⟨.bv h, ⟨_, rfl, h⟩, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨⟨rfl, rfl, h⟩, rfl⟩⟩

theorem scalar_trT {T : Ty} {k : LK} (hk : scalarK T = some k) (D D' : List Data) : trT D T = trT D' T := by
  cases T <;> simp only [scalarK, reduceCtorEq] at hk <;> rfl

theorem scalar_inj {T : Ty} {k : LK} (hk : scalarK T = some k) {D : List Data} (hD : DataOk D) {v v' : Value}
    (h : HasV D v T) (h' : HasV D v' T) (he : trV D v = trV D v') : v = v' := by
  cases T with
  | BVType s w =>
    cases v <;> cases v' <;> simp only [HasV] at h h'
    simp only [trV] at he
    injection he with _ hx
    obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨rfl, rfl, -⟩ := h'
    rw [hx]
  | IntegerType | BooleanType | RealType | StringType =>
    exact trV_inj_plain hD (S := []) (by simp) v v' _ rfl h h' he
  | _ => simp only [scalarK, reduceCtorEq] at hk

/-! ## The terms of the holes -/

/-- The types of the copies `cp` of captured variables. -/
def cpCtx (cp : List (Id × LiftCap)) : List (Id × Ty) := cp.map fun p => (p.1, p.2.ty)

/-- The kinds of the values of the copies. -/
def cpKd (cp : List (Id × LiftCap)) (x : Id) : Option ValK := (cp.lookup x).map fun p => valKOf p.ty

/-- The terms of the copies in the query. -/
def cpSub (cp : List (Id × LiftCap)) : List (native_String × SmtType × SmtTerm) :=
  cp.map fun p => (nm p.1, trT [] p.2.ty, p.2.tm)

/-- The term of the query that has the value of the expression `t` of the copies. -/
def cpTerm (cp : List (Id × LiftCap)) (t : Expr) : SmtTerm := 
  substSmt (cpSub cp) (Inox.Rules.unitT (tr [] [] (cpCtx cp) t))

/-- The environment where the copies have the values `v`. -/
def cpEnv (cp : List (Id × LiftCap)) (v : LiftCap → Value) : List Binding :=
  cp.map fun p => .Binding p.1 (v p.2)

/-- The copies are of scalars, of names and terms that the substitution allows. -/
def cpOk (cp : List (Id × LiftCap)) : Bool :=
  cp.all fun p => (scalarK p.2.ty).isSome && decide (Unreserved (nm p.1)) && plainHead p.2.tm && noVarB p.2.tm

/-- The expression `t` of the copies is a scalar of the type `T` that has one value. -/
def termOk (cp : List (Id × LiftCap)) (t : Expr) (T : Ty) : Bool :=
  (scalarK T).isSome && (pkind (cpKd cp) t).isSome &&
    (match infer [] [] (cpCtx cp) t with
      | some k => tyBeq k.ty T
      | none => false) &&
    quantOnly (Inox.Rules.unitT (tr [] [] (cpCtx cp) t)) && (fvE t).all fun x => (cp.lookup x).isSome

theorem cpEnv_lookup {v : LiftCap → Value} {V : List Binding} {x : Id} : ∀ cp : List (Id × LiftCap),
    lookup_var (cpEnv cp v ++ V) x = match cp.lookup x with
      | some p => .Ok (v p)
      | none => lookup_var V x
  | [] => rfl
  | (y, p) :: cp => by
    have ih := cpEnv_lookup (v := v) (V := V) (x := x) cp
    simp only [cpEnv, List.map_cons, List.cons_append, lookup_var, List.lookup_cons] at ih ⊢
    by_cases h : x = y
    · subst h; simp
    · rw [beq_eq_false_iff_ne.mpr h, ← ih]
      simp [h]

theorem cpCtx_lookup {x : Id} : ∀ cp : List (Id × LiftCap),
    (cpCtx cp).lookup x = (cp.lookup x).map LiftCap.ty
  | [] => rfl
  | (y, p) :: cp => by
    have ih := cpCtx_lookup (x := x) cp
    simp only [cpCtx, List.map_cons, List.lookup_cons] at ih ⊢
    split <;> simp_all

theorem cpSub_lookup {x : Id} {p : LiftCap} : ∀ {cp : List (Id × LiftCap)}, cp.lookup x = some p →
    bindingOf (cpSub cp) (nm x) (trT [] p.ty) = some (nm x, trT [] p.ty, p.tm)
  | [], h => by cases h
  | (y, q) :: cp, h => by
    simp only [List.lookup_cons] at h
    simp only [cpSub, List.map_cons, bindingOf, List.find?_cons]
    split at h
    · next hy =>
      cases h
      simp [beq_iff_eq.mp hy]
    · next hy =>
      have hn : (nm y == nm x) = false := by
        rw [beq_eq_false_iff_ne] at hy ⊢
        exact fun h => hy (nm_inj h).symm
      simp only [hn, Bool.false_and]
      exact cpSub_lookup h

theorem lookup_memP {x : Id} {p : LiftCap} : ∀ {cp : List (Id × LiftCap)}, cp.lookup x = some p → (x, p) ∈ cp
  | [], h => by cases h
  | (y, q) :: cp, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next hy => cases h; rw [beq_iff_eq.mp hy]; exact .head _
    · exact .tail _ (lookup_memP h)

/-- **The term of an expression of the copies has its value**, which is the same with every sound oracle,
in every program and with any fuel. -/
theorem cpTerm_val {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {D : List Data} (hD : DataOk D) {cp : List (Id × LiftCap)} (hcp : cpOk cp = true) {v : LiftCap → Value}
    (hv : ∀ q ∈ cp, HasV D (v q.2) q.2.ty ∧ __smtx_model_eval M q.2.tm = trV D (v q.2))
    {t : Expr} {T : Ty} (ht : termOk cp t T = true) :
    ∃ u, HasV D u T ∧ __smtx_model_eval M (cpTerm cp t) = trV D u ∧
      ∀ (W : Oracle), W.SoundRest → ∀ P n V, (∀ x, occurs_free x t = true →
        lookup_var V x = lookup_var (cpEnv cp v) x) → eval W P true n (.Env [] V) t = .Ok u := by
  simp only [cpOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcp
  simp only [termOk, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hT, hpk⟩, hin⟩, hq⟩, -⟩ := ht
  obtain ⟨kT, hT⟩ := Option.isSome_iff_exists.mp hT
  obtain ⟨κ, hpk⟩ := Option.isSome_iff_exists.mp hpk
  split at hin
  swap
  · cases hin
  next K hK =>
  obtain rfl := tyBeq_eq _ _ hin
  have hsc : ∀ q ∈ cp, ∃ k, scalarK q.2.ty = some k := fun q h =>
    Option.isSome_iff_exists.mp (hcp q h).1.1.1
  have hlk : ∀ x, lookup_var (cpEnv cp v) x = match cp.lookup x with
      | some p => .Ok (v p)
      | none => .Stuck := fun x => by
    have := cpEnv_lookup (v := v) (V := []) (x := x) cp
    rwa [List.append_nil] at this
  obtain ⟨u, -, hu, hu'⟩ := pkind_value (e := t) (kd := cpKd cp) (env := .Env [] (cpEnv cp v)) (fun z k hz => by
    simp only [cpKd, Option.map_eq_some_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    have hm := lookup_memP hp
    obtain ⟨k, hk⟩ := hsc _ hm
    refine ⟨v p, ?_, (scalar_val hk (hv _ hm).1).2.1⟩
    simp only [env_vars, hlk, hp]) hpk hO.toSoundRest
  let P0 : Program := .Program [] [] [] [] .NoFunctionEquality .TotalFunctions
  have hD0 : DataOk [] := dataOk_of_check (by rfl)
  have hS0 : SigOk [] [] := by constructor <;> first | exact hD0 | simp
  have hty0 := infer_sound hD0 (foData_of_check (by rfl)) [] (cpCtx cp) t K hK
  have hev := ev (G := noGraph) (P := P0) hO hty hS0 (n := 0) (by
      refine ⟨fun c d i fs h => ?_, fun c k h => ?_⟩
      · simp [findCtor] at h
      · simp [lookup_ctor] at h) (by simp [CallTy]) hty0 (.Env [] (cpEnv cp v)) u
    (fun x T hx w hw => by
      rw [cpCtx_lookup] at hx
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
      simp only [env_vars, hlk, hp] at hw
      cases hw
      have hm := lookup_memP hp
      obtain ⟨k, hk⟩ := hsc _ hm
      exact ((scalar_val hk (hv _ hm).1).2.2 []).1) (hu' O hO.toSoundRest _ _ _ _)
  obtain ⟨hut, hM⟩ := hev
  have hu2 := (scalar_val hT hut).2.2 D
  refine ⟨u, hu2.1, ?_, fun W hW P n V hV => ?_⟩
  · rw [cpTerm, eval_substQ (fun e he => ?_) _ _ hq, hu2.2]
    · have hwf := wf_setConsts hw (σ := bindingValues M (cpSub cp)) fun e he => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        obtain ⟨q, hm, rfl⟩ := List.mem_map.mp he'
        obtain ⟨k, hk⟩ := hsc _ hm
        have := typed_trV hD M [] (hv _ hm).1
        dsimp only
        rw [(hv _ hm).2, scalar_trT hk [] D]
        exact this
      rw [Inox.Rules.eval_unitT hty hwf]
      refine hM _ hwf (by simp [CallsOk]) fun x T hx w hw => ?_
      · rw [cpCtx_lookup] at hx
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
        simp only [env_vars, hlk, hp] at hw
        cases hw
        have hm := lookup_memP hp
        obtain ⟨k, hk⟩ := hsc _ hm
        simp only [__smtx_model_eval, lookup_setConsts, bindingOf_bindingValues, cpSub_lookup hp, Option.map_some]
        rw [(hv _ hm).2, ((scalar_val hk (hv _ hm).1).2.2 []).2]
    · obtain ⟨q, hm, rfl⟩ := List.mem_map.mp he
      exact ⟨(hcp q hm).1.1.2, (hcp q hm).1.2, (hcp q hm).2⟩
  · rw [← hu W hW P true n]
    exact Inox.Local.eval_local hV n

end

/-! ## The lambda that captures the values of the terms -/

/-- A term `t` of the body of a lambda, of the type `T`, the variable `h` that stands for it in the
template of the body, and the variable `c` that has its value in the lambda that captures it. -/
structure Hole where
  h : Id
  t : Expr
  c : Id
  T : Ty

/-- The template `e0` of the body of a lambda with the holes `hs`, whose terms are of the copies `cp` of
variables that the lambda captures: a pair is a copy with the name of the variable. `body` is `e0` with the
variables that have the values of the terms in the holes. -/
structure Template where
  e0 : Expr
  body : Expr
  hs : List Hole
  cp : List (Id × Id)

section
variable [ByResults]

namespace Template

/-- The holes with their terms and with the variables that have their values. -/
def cut (t : Template) : List (Id × Expr × Expr) := t.hs.map fun h => (h.h, h.t, .Variable h.c)

/-- The copies, with the variables of `s` that they are of. -/
def cps (t : Template) (s : LamSrc) : List (Id × LiftCap) :=
  t.cp.filterMap fun p => (s.caps.find? (·.src == p.2)).map (p.1, ·)

/-- The hole whose value the variable `x` has. -/
def hole (t : Template) (x : Id) : Option Hole := t.hs.find? (·.c == x)

/-- The lambda that captures the values of the terms of the template `t`, and the other variables of the
lambda `s` that `t` reads. -/
def lift (t : Template) (s : LamSrc) : LamSrc where
  clo := s.clo
  ps := s.ps
  b := t.body
  h := s.h
  kd x := match t.hole x with
    | some h => (scalarK h.T).getD .any
    | none => s.kd x
  caps := (t.hs.map fun h => ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩) ++
    s.caps.filter fun p => (t.hole p.src).isNone && occurs_free p.src (.Lambda s.ps t.body)
  qry x := (t.hole x).isNone && s.qry x

/-- The variables `xs` that the match of a body of `s` with the first side of the template pairs are the same,
or one is a copy of the other. -/
def pairsOk (t : Template) (s : LamSrc) (xs : List IdPair) : Bool :=
  xs.all fun | .IdPair x y => match (t.cps s).lookup y with
    | some p => p.src == x
    | none => y == x

/-- The template `t` is of the body `c` of the lambda `s`, whose arguments are of the types `Ts` and whose
results are of the type `U`. -/
def ok (t : Template) (R : InputRead) (L : Link) (s : LamSrc) (Ts : List Ty) (U : Ty) (c : Expr) : Bool :=
  s.okB && (t.lift s).okB && cpOk (t.cps s) && (t.hs.all fun h => termOk (t.cps s) h.t h.T) &&
  ((t.cps s).all fun p => selfK (s.kd p.2.src)) &&
  noBind (fun x => decide (x ∈ cutKeys t.cut)) t.e0 &&
  ((param_ids s.ps).all fun x => !decide (x ∈ cutKeys t.cut)) &&
  ((cutHs t.cut).all fun x => !occurs_free x (cutE (cut1 t.cut) t.e0)) &&
  ((fvE (.Lambda s.ps t.e0)).all fun z => decide (z ∈ cutHs t.cut) ||
    (t.hole z).isNone && ((t.cps s).lookup z).isNone && (s.caps.any fun p => p.src == z) &&
      occurs_free z (.Lambda s.ps t.body)) &&
  (match lamPairsOf (.Lambda s.ps c) (.Lambda s.ps (cutE (cut1 t.cut) t.e0)) with
    | some xs => t.pairsOk s xs
    | none => false) &&
  (t.lift s).typedB R L Ts U && exprEq 1000 t.body (cutE (cut2 t.cut) t.e0)

end Template

theorem hole_of_mem {l : List Hole} (hn : (l.map Hole.c).Nodup) {h : Hole} (hh : h ∈ l) :
    l.find? (·.c == h.c) = some h := by
  cases hf : l.find? (·.c == h.c) with
  | none => exact absurd (List.find?_eq_none.mp hf h hh) (by simp)
  | some h' =>
    have h1 := List.find?_some hf
    exact congrArg _ (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) hh (by simpa using h1))

theorem rr_refl (r : Result Value) : Inox.Equivalent.RR Inox.Equivalent.EV r r := by
  cases r
  · exact Inox.Equivalent.eqv_refl _
  all_goals trivial

variable [inst : Inox.Bridge.FunTyping]

/-- What the checks of a template `t` of the lambda `s` say of the values `ws` of the variables that `s`
captures and of those of the lambda that captures the values of the terms, `w'`: the terms have the values
that `w'` gives their variables where the copies have the values of `v`, those of `ws`, and `w'` gives the
other variables the values of `ws`. -/
structure Template.Vals (t : Template) (s : LamSrc) (D : List Data) (v ws w' : LiftCap → Value) : Prop where
  term : ∀ h ∈ t.hs, HasV D (w' ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩) h.T ∧
    ∀ (W : Oracle), W.SoundRest → ∀ P n V, (∀ x, occurs_free x h.t = true →
      lookup_var V x = lookup_var (cpEnv (t.cps s) v) x) →
      eval W P true n (.Env [] V) h.t = .Ok (w' ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩)
  copy : ∀ q ∈ t.cps s, ws q.2 = v q.2
  other : ∀ p ∈ s.caps, t.hole p.src = none → occurs_free p.src (.Lambda s.ps t.body) = true → w' p = ws p
  capT : ∀ h ∈ t.hs, (⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩ : LiftCap) ∈ (t.lift s).caps
  capO : ∀ p ∈ s.caps, t.hole p.src = none → occurs_free p.src (.Lambda s.ps t.body) = true →
    p ∈ (t.lift s).caps

/-- The lambda that captures the values of the terms of a template has the code of the lambda whose body
the template is of, where the closures of the two are of one class. -/
theorem LamSrc.Coded.liftBy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    {L : Link}
    {D : List Data} (hD : DataOk D) (hty : LogosTyping) {bs : List Binding} {M : SmtModel} (hw : model_wf M)
    {s : LamSrc} {u : SmtTerm} (h : s.Coded R L O D bs M u) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U)) {t : Template}
    (ok2 : (t.lift s).okB = true) (hcp : cpOk (t.cps s) = true)
    (hts : (t.hs.all fun h => termOk (t.cps s) h.t h.T) = true)
    (hsk : ((t.cps s).all fun p => selfK (s.kd p.2.src)) = true) (htc : (t.lift s).typedB R L Ts U = true)
    (hkey : ∀ v ws w' : LiftCap → Value, (∀ p ∈ s.caps, Has (L.sig R).kinds (CodeTy O R L) (s.kd p.src) (ws p)) →
      t.Vals s D v ws w' → (∀ q ∈ t.cps s, HasV D (v q.2) q.2.ty) →
      SelfT O R.program (.FunctionType (erase_all Ts) (erase U)) (s.closure ws) →
      TCV O R.program (.FunctionType (erase_all Ts) (erase U)) ((t.lift s).closure w') →
      CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s.closure ws) ((t.lift s).closure w')) :
    (t.lift s).Coded R L O D bs M u := by
  obtain ⟨w, v, j, hv, he, hB⟩ := h
  rw [List.all_eq_true] at hts hsk
  have hcpm : ∀ q ∈ t.cps s, q.2 ∈ s.caps := fun q hq => by
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp hq
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
    exact List.mem_of_find?_eq_some hp'
  have hcpT : ∀ q ∈ t.cps s, ∃ k, scalarK q.2.ty = some k := fun q hq => by
    simp only [cpOk, List.all_eq_true, Bool.and_eq_true] at hcp
    exact Option.isSome_iff_exists.mp (hcp q hq).1.1.1
  -- the values of the terms of the holes
  have hval : ∀ h ∈ t.hs, ∃ u, HasV D u h.T ∧ __smtx_model_eval M (cpTerm (t.cps s) h.t) = trV D u ∧
      ∀ (W : Oracle), W.SoundRest → ∀ P n V, (∀ x, occurs_free x h.t = true →
        lookup_var V x = lookup_var (cpEnv (t.cps s) v) x) → eval W P true n (.Env [] V) h.t = .Ok u :=
    fun h hh => cpTerm_val hO hty hw hD hcp
      (fun q hq => ⟨(hv _ (hcpm q hq)).2.1, (hv _ (hcpm q hq)).2.2.1⟩) (hts h hh)
  have : Nonempty Value := ⟨.UnitV⟩
  choose! uh hut huM hue using hval
  have hnd : (t.hs.map Hole.c).Nodup := by
    simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at ok2
    have := ok2.1.2
    simp only [Template.lift, List.map_append, List.map_map] at this
    exact (List.nodup_append.mp this).1
  have hhole : ∀ h ∈ t.hs, t.hole h.c = some h := fun h hh => hole_of_mem hnd hh
  have hsT : ∀ h ∈ t.hs, ∃ k, scalarK h.T = some k := fun h hh => by
    have := hts h hh
    simp only [termOk, Bool.and_eq_true] at this
    exact Option.isSome_iff_exists.mp this.1.1.1.1
  -- the captured variables of the lambda of the template
  have hcaps : ∀ p ∈ (t.lift s).caps, (∃ h ∈ t.hs, p = ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩) ∨
      p ∈ s.caps ∧ t.hole p.src = none ∧ occurs_free p.src (.Lambda s.ps t.body) = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
      exact .inl ⟨h, hh, rfl⟩
    · obtain ⟨hp, hq⟩ := List.mem_filter.mp hp
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hq
      exact .inr ⟨hp, hq⟩
  have hhm : ∀ h ∈ t.hs, (⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩ : LiftCap) ∈ (t.lift s).caps := fun h hh =>
    List.mem_append_left _ (List.mem_map_of_mem hh)
  have hkeep : ∀ p ∈ s.caps, t.hole p.src = none → occurs_free p.src (.Lambda s.ps t.body) = true →
      p ∈ (t.lift s).caps := fun p hp h1 h2 =>
    List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simp [h1, h2]⟩)
  have hkd1 : ∀ h ∈ t.hs, ∀ k, scalarK h.T = some k → (t.lift s).kd h.c = k := fun h hh k hk => by
    simp only [Template.lift, hhole h hh, hk, Option.getD_some]
  have hkd2 : ∀ x, t.hole x = none → (t.lift s).kd x = s.kd x := fun x hx => by
    simp only [Template.lift, hx]
  let ext (f : LiftCap → Value) (p : LiftCap) : Value := match t.hole p.src with
    | some h => uh h
    | none => f p
  have hext1 : ∀ f, ∀ h ∈ t.hs, ext f ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩ = uh h := fun f h hh => by
    simp only [ext, hhole h hh]
  have hext2 : ∀ f p, t.hole p.src = none → ext f p = f p := fun f p hp => by simp only [ext, hp]
  refine ⟨ext w, ext v, j, fun p hp => ?_, he, fun w' v' hw' => ?_⟩
  · rcases hcaps p hp with ⟨h, hh, rfl⟩ | ⟨hp, hn, -⟩
    · obtain ⟨k, hk⟩ := hsT h hh
      rw [hext1 _ h hh, hext1 _ h hh]
      dsimp only
      refine ⟨?_, hut h hh, huM h hh, fun hq => ?_⟩
      · rw [CapVal, hkd1 h hh k hk]
        exact (scalar_val hk (hut h hh)).1 _ _ _ _
      · simp [Template.lift, hhole h hh] at hq
    · rw [hext2 _ p hn, hext2 _ p hn]
      obtain ⟨h1, h2, h3, h4⟩ := hv p hp
      refine ⟨?_, h2, h3, fun hq => h4 ?_⟩
      · rw [CapVal, hkd2 _ hn]
        exact h1
      · simp only [Template.lift, Bool.and_eq_true] at hq
        exact hq.2
  classical
  -- the values of the captured variables of `s`: those of the lambda of the template, where it captures them
  let K (p : LiftCap) : Prop := t.hole p.src = none ∧ occurs_free p.src (.Lambda s.ps t.body) = true
  let ws (p : LiftCap) : Value := if K p then w' p else w p
  let us (p : LiftCap) : Value := if K p then v' p else v p
  have hws : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) s.kd p.src (ws p) (us p) ∧
      (us p = v p ∨ EqTy D p.ty ∧ HasV D (us p) p.ty ∧ trV D (us p) = trV D (v p)) := by
    intro p hp
    by_cases hK : K p
    · have := hw' p (hkeep p hp hK.1 hK.2)
      rw [CapVal, hkd2 _ hK.1, hext2 _ p hK.1] at this
      simp only [ws, us, ite_eq_left hK]
      exact this
    · simp only [ws, us, ite_eq_right hK]
      exact ⟨(hv p hp).1, .inl trivial⟩
  obtain ⟨hs1, hj⟩ := hB ws us hws
  -- the variables of the holes have the values of the terms
  have hwh : ∀ h ∈ t.hs, w' ⟨h.c, h.c, h.T, cpTerm (t.cps s) h.t⟩ = uh h := by
    intro h hh
    obtain ⟨k, hk⟩ := hsT h hh
    obtain ⟨h1, h2⟩ := hw' _ (hhm h hh)
    rw [hext1 _ h hh] at h2
    rw [CapVal] at h1
    dsimp only at h1
    rw [hkd1 h hh k hk] at h1
    have hself : selfK k = true := by
      revert hk
      cases h.T <;> simp only [scalarK, reduceCtorEq, false_implies]
      all_goals try split
      all_goals intro hk
      all_goals cases hk
      all_goals rfl
    rw [← vk_self hself h1.2]
    rcases h2 with h2 | ⟨-, h2, h3⟩
    · exact h2
    · exact scalar_inj hk hD h2 (hut h hh) h3
  -- the copies have the values of the variables that they are of
  have hwc : ∀ q ∈ t.cps s, ws q.2 = v q.2 := by
    intro q hq
    obtain ⟨k, hk⟩ := hcpT q hq
    obtain ⟨h1, h2⟩ := hws _ (hcpm q hq)
    rw [← vk_self (hsk q hq) h1.2]
    rcases h2 with h2 | ⟨-, h2, h3⟩
    · exact h2
    · exact scalar_inj hk hD h2 (hv _ (hcpm q hq)).2.1 h3
  have hdT : erase (L.dTy R s.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  have hself : TCV O R.program (erase (L.dTy R s.h)) ((t.lift s).closure w') :=
    (t.lift s).tcv_of_typed hO hTW ok2 hT htc fun p hp => (hw' p hp).1
  rw [← hj]
  have hcs := hkey v ws w' (fun p hp => (hws p hp).1.1) ⟨fun h hh => by
      rw [hwh h hh]; exact ⟨hut h hh, hue h hh⟩, hwc, fun p hp h1 h2 => by
      simp only [ws, ite_eq_left (show K p from ⟨h1, h2⟩)], hhm, hkeep⟩
    (fun q hq => (hv _ (hcpm q hq)).2.1) (hdT ▸ hs1) (hdT ▸ hself)
  change SelfT O R.program (erase (L.dTy R s.h)) _ ∧ chainCodeT O R.program (erase (L.dTy R s.h)) _ = _
  rw [hdT]
  exact ⟨(csame_self hcs).2, (chainCodeT_eq hcs).symm⟩


/-- **The lambda that captures the values of the terms of a template has the code of the lambda whose body
the template is of.** -/
theorem LamSrc.Coded.lift {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) {L : Link}
    {D : List Data} (hD : DataOk D) (hty : LogosTyping) {bs : List Binding} {M : SmtModel} (hw : model_wf M)
    {s : LamSrc} {u : SmtTerm} (h : s.Coded R L O D bs M u) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U))
    (hU : resOkB R Ts U = true)
    {c : Expr} (hc : c ∈ sameBodies R (s.tys R L Ts) (s.facts R L Ts) s.ps s.b) {t : Template}
    (ht : t.ok R L s Ts U c = true) : (t.lift s).Coded R L O D bs M u := by
  simp only [Template.ok, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, hcp⟩, hts⟩, hsk⟩, hnb⟩, hpar⟩, hho⟩, hfv⟩, hxs⟩, htc⟩, hbd⟩ := ht
  have hbd := exprEq_eq _ _ _ hbd
  refine h.liftBy hO hTW hD hty hw hT ok2 hcp hts hsk htc fun v ws w' hws hvals hvT hs1 hself => ?_
  rw [List.all_eq_true] at hts hpar hho hfv
  have hcpm : ∀ q ∈ t.cps s, q.2 ∈ s.caps := fun q hq => by
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp hq
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
    exact List.mem_of_find?_eq_some hp'
  have hE1 := LamSrc.lookup_captured ok1 ws
  have hE2 := LamSrc.lookup_captured ok2 w'
  split at hxs
  swap
  · cases hxs
  next xs hxs' =>
  rw [Template.pairsOk, List.all_eq_true] at hxs
  refine csame_of_evals hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) (resOkB_spec hO hEC hTW hR hU) hc
    (lamPairsOf_eq hxs')
    (V1 := cpEnv (t.cps s) v ++ env_vars (capture (.Env [] (s.vars ws)) (.Lambda s.ps s.b)))
    hs1 hself
    (fun ys hys bx hbx => LamSrc.ctxH ok1 (fun p hp => hws p hp) hys hbx)
    (fun ys hys bx hbx => LamSrc.factsH ok1 (fun p hp => hws p hp) hys hbx)
    (fun x y hm => ?_) (fun W hW ys bx hbx n => ?_)
  · have h := hxs _ hm
    dsimp only at h
    rw [cpEnv_lookup]
    split at h
    · next p hp =>
      have hm := lookup_memP hp
      have := hE1 p (hcpm _ hm)
      simp only [capture, env_vars] at this ⊢
      rw [← beq_iff_eq.mp h, this, hvals.copy _ hm]
      exact rr_refl _
    · next hp =>
      rw [beq_iff_eq.mp h]
      exact rr_refl _
  · have hrest := (runs_world hO hTW hW).rest
    refine Eq.trans (b := eval W R.program true n _ (cutE (cut2 t.cut) t.e0)) (cut_eval hnb (fun z hz hn => ?_)
      (fun x hx => by simpa using hho x hx) (fun q hq => ?_)) (congrArg (eval W R.program true n _) hbd.symm)
    · by_cases hzp : z ∈ param_ids s.ps
      · rw [append_env_list, append_env_list]
        refine Inox.Local.lookup_append_of bx fun hne => ?_
        rw [← Inox.Closures.bind_all_keys_eq hbx] at hzp
        obtain ⟨b, hb, he⟩ := List.mem_map.mp hzp
        exact absurd he (hne b hb)
      · rw [lookup_bind_not _ hbx hzp, lookup_bind_not _ hbx hzp, cpEnv_lookup]
        have h := hfv z (fvE_sound _ (by
          simp only [occurs_free, hz]
          simp [mt Inox.Canon.mem_id_iff.mp hzp]))
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
          List.any_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, p, hp, rfl⟩, h3⟩ := h.resolve_left hn
        rw [h2]
        have e1 := hE1 p hp
        have e2 := hE2 p (hvals.capO p hp h1 h3)
        simp only [Template.lift, capture, env_vars] at e1 e2 ⊢
        rw [e1, e2]
        rw [hvals.other p hp h1 h3]
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hq
      have hkey : ∀ x, occurs_free x h.t = true ∨ x = h.c → x ∉ param_ids s.ps := fun x hx hp => by
        have := hpar x hp
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
        refine this (mem_cutKeys_fv hq ?_)
        rcases hx with hx | rfl
        · exact .inl (fvE_sound _ hx)
        · exact .inr (by simp [fvE])
      dsimp only
      rw [(hvals.term h hh).2 W hrest _ _ _ fun x hx => ?_, eval, env_vars, lookup_bind_not _ hbx (hkey _ (.inr rfl))]
      · have e2 := hE2 _ (hvals.capT h hh)
        simp only [Template.lift, capture, env_vars] at e2 ⊢
        exact e2.symm
      · rw [lookup_bind_not _ hbx (hkey _ (.inl hx)), cpEnv_lookup]
        have := hts h hh
        simp only [termOk, Bool.and_eq_true, List.all_eq_true] at this
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (this.2 x (fvE_sound _ hx))
        have e := cpEnv_lookup (v := v) (V := []) (x := x) (t.cps s)
        rw [List.append_nil] at e
        rw [e, hp]

end

/-! ## The templates of a body -/

/-- The result of `r`, if it gives one, or that of `k`. -/
def orAbs (r : StateM (List Hole) (Option Expr)) (k : StateM (List Hole) Expr) : StateM (List Hole) Expr := do
  match ← r with
  | some e => return e
  | none => k

mutual
/-- `e` with what `f` gives for the largest expressions at positions of evaluation that it gives one for. -/
def absE (f : Expr → StateM (List Hole) (Option Expr)) : Expr → StateM (List Hole) Expr
  | .Let y x1 x2 => orAbs (f (.Let y x1 x2)) do return .Let y (← absE f x1) (← absE f x2)
  | .PropAssume p b => orAbs (f (.PropAssume p b)) do return .PropAssume p (← absE f b)
  | .Assume x0 x1 => orAbs (f (.Assume x0 x1)) do return .Assume (← absE f x0) (← absE f x1)
  | .Application x0 x1 => orAbs (f (.Application x0 x1)) do return .Application (← absE f x0) (← absEL f x1)
  | .UninterpretedCall y0 x1 x2 => orAbs (f (.UninterpretedCall y0 x1 x2)) do
      return .UninterpretedCall y0 x1 (← absEL f x2)
  | .FunctionInvocation y0 x1 x2 => orAbs (f (.FunctionInvocation y0 x1 x2)) do
      return .FunctionInvocation y0 x1 (← absEL f x2)
  | .IfExpr x0 x1 x2 => orAbs (f (.IfExpr x0 x1 x2)) do
      return .IfExpr (← absE f x0) (← absE f x1) (← absE f x2)
  | .ADT y0 x1 x2 => orAbs (f (.ADT y0 x1 x2)) do return .ADT y0 x1 (← absEL f x2)
  | .IsConstructor x0 y0 => orAbs (f (.IsConstructor x0 y0)) do return .IsConstructor (← absE f x0) y0
  | .ADTSelector x0 y0 => orAbs (f (.ADTSelector x0 y0)) do return .ADTSelector (← absE f x0) y0
  | .Equals x0 x1 => orAbs (f (.Equals x0 x1)) do return .Equals (← absE f x0) (← absE f x1)
  | .And x0 => orAbs (f (.And x0)) do return .And (← absEL f x0)
  | .Or x0 => orAbs (f (.Or x0)) do return .Or (← absEL f x0)
  | .Implies x0 x1 => orAbs (f (.Implies x0 x1)) do return .Implies (← absE f x0) (← absE f x1)
  | .Not x0 => orAbs (f (.Not x0)) do return .Not (← absE f x0)
  | .StringConcat x0 x1 => orAbs (f (.StringConcat x0 x1)) do return .StringConcat (← absE f x0) (← absE f x1)
  | .SubString x0 x1 x2 => orAbs (f (.SubString x0 x1 x2)) do
      return .SubString (← absE f x0) (← absE f x1) (← absE f x2)
  | .StringLength x0 => orAbs (f (.StringLength x0)) do return .StringLength (← absE f x0)
  | .Plus x0 x1 => orAbs (f (.Plus x0 x1)) do return .Plus (← absE f x0) (← absE f x1)
  | .Minus x0 x1 => orAbs (f (.Minus x0 x1)) do return .Minus (← absE f x0) (← absE f x1)
  | .UMinus x0 => orAbs (f (.UMinus x0)) do return .UMinus (← absE f x0)
  | .Times x0 x1 => orAbs (f (.Times x0 x1)) do return .Times (← absE f x0) (← absE f x1)
  | .Division x0 x1 => orAbs (f (.Division x0 x1)) do return .Division (← absE f x0) (← absE f x1)
  | .Remainder x0 x1 => orAbs (f (.Remainder x0 x1)) do return .Remainder (← absE f x0) (← absE f x1)
  | .Modulo x0 x1 => orAbs (f (.Modulo x0 x1)) do return .Modulo (← absE f x0) (← absE f x1)
  | .LessThan x0 x1 => orAbs (f (.LessThan x0 x1)) do return .LessThan (← absE f x0) (← absE f x1)
  | .GreaterThan x0 x1 => orAbs (f (.GreaterThan x0 x1)) do return .GreaterThan (← absE f x0) (← absE f x1)
  | .LessEquals x0 x1 => orAbs (f (.LessEquals x0 x1)) do return .LessEquals (← absE f x0) (← absE f x1)
  | .GreaterEquals x0 x1 => orAbs (f (.GreaterEquals x0 x1)) do
      return .GreaterEquals (← absE f x0) (← absE f x1)
  | .BVNot x0 => orAbs (f (.BVNot x0)) do return .BVNot (← absE f x0)
  | .BVAnd x0 x1 => orAbs (f (.BVAnd x0 x1)) do return .BVAnd (← absE f x0) (← absE f x1)
  | .BVOr x0 x1 => orAbs (f (.BVOr x0 x1)) do return .BVOr (← absE f x0) (← absE f x1)
  | .BVXor x0 x1 => orAbs (f (.BVXor x0 x1)) do return .BVXor (← absE f x0) (← absE f x1)
  | .BVShiftLeft x0 x1 => orAbs (f (.BVShiftLeft x0 x1)) do return .BVShiftLeft (← absE f x0) (← absE f x1)
  | .BVAShiftRight x0 x1 => orAbs (f (.BVAShiftRight x0 x1)) do
      return .BVAShiftRight (← absE f x0) (← absE f x1)
  | .BVLShiftRight x0 x1 => orAbs (f (.BVLShiftRight x0 x1)) do
      return .BVLShiftRight (← absE f x0) (← absE f x1)
  | .BVNarrowingCast x0 y0 => orAbs (f (.BVNarrowingCast x0 y0)) do return .BVNarrowingCast (← absE f x0) y0
  | .BVWideningCast x0 y0 => orAbs (f (.BVWideningCast x0 y0)) do return .BVWideningCast (← absE f x0) y0
  | .BVUnsignedToSigned x0 => orAbs (f (.BVUnsignedToSigned x0)) do return .BVUnsignedToSigned (← absE f x0)
  | .BVSignedToUnsigned x0 => orAbs (f (.BVSignedToUnsigned x0)) do return .BVSignedToUnsigned (← absE f x0)
  | .BVToInt x0 => orAbs (f (.BVToInt x0)) do return .BVToInt (← absE f x0)
  | .IntToBV y0 y1 x2 => orAbs (f (.IntToBV y0 y1 x2)) do return .IntToBV y0 y1 (← absE f x2)
  | .FPEquals x0 x1 => orAbs (f (.FPEquals x0 x1)) do return .FPEquals (← absE f x0) (← absE f x1)
  | .FPAdd x0 x1 x2 => orAbs (f (.FPAdd x0 x1 x2)) do return .FPAdd (← absE f x0) (← absE f x1) (← absE f x2)
  | .FPSub x0 x1 x2 => orAbs (f (.FPSub x0 x1 x2)) do return .FPSub (← absE f x0) (← absE f x1) (← absE f x2)
  | .FPUMinus x0 => orAbs (f (.FPUMinus x0)) do return .FPUMinus (← absE f x0)
  | .FPFMA x0 x1 x2 x3 => orAbs (f (.FPFMA x0 x1 x2 x3)) do
      return .FPFMA (← absE f x0) (← absE f x1) (← absE f x2) (← absE f x3)
  | .FPMul x0 x1 x2 => orAbs (f (.FPMul x0 x1 x2)) do return .FPMul (← absE f x0) (← absE f x1) (← absE f x2)
  | .FPDiv x0 x1 x2 => orAbs (f (.FPDiv x0 x1 x2)) do return .FPDiv (← absE f x0) (← absE f x1) (← absE f x2)
  | .FPAbs x0 => orAbs (f (.FPAbs x0)) do return .FPAbs (← absE f x0)
  | .FPMax x0 x1 => orAbs (f (.FPMax x0 x1)) do return .FPMax (← absE f x0) (← absE f x1)
  | .FPMin x0 x1 => orAbs (f (.FPMin x0 x1)) do return .FPMin (← absE f x0) (← absE f x1)
  | .FPRound x0 x1 => orAbs (f (.FPRound x0 x1)) do return .FPRound (← absE f x0) (← absE f x1)
  | .Sqrt x0 x1 => orAbs (f (.Sqrt x0 x1)) do return .Sqrt (← absE f x0) (← absE f x1)
  | .FPCast y0 y1 x2 x3 => orAbs (f (.FPCast y0 y1 x2 x3)) do return .FPCast y0 y1 (← absE f x2) (← absE f x3)
  | .FPFromBinary y0 y1 x2 => orAbs (f (.FPFromBinary y0 y1 x2)) do return .FPFromBinary y0 y1 (← absE f x2)
  | .FPToBV y0 y1 x2 x3 => orAbs (f (.FPToBV y0 y1 x2 x3)) do return .FPToBV y0 y1 (← absE f x2) (← absE f x3)
  | .FPToReal x0 => orAbs (f (.FPToReal x0)) do return .FPToReal (← absE f x0)
  | .FPLessThan x0 x1 => orAbs (f (.FPLessThan x0 x1)) do return .FPLessThan (← absE f x0) (← absE f x1)
  | .FPGreaterThan x0 x1 => orAbs (f (.FPGreaterThan x0 x1)) do
      return .FPGreaterThan (← absE f x0) (← absE f x1)
  | .FPLessEquals x0 x1 => orAbs (f (.FPLessEquals x0 x1)) do return .FPLessEquals (← absE f x0) (← absE f x1)
  | .FPGreaterEquals x0 x1 => orAbs (f (.FPGreaterEquals x0 x1)) do
      return .FPGreaterEquals (← absE f x0) (← absE f x1)
  | .FPIsZero x0 => orAbs (f (.FPIsZero x0)) do return .FPIsZero (← absE f x0)
  | .FPIsInfinite x0 => orAbs (f (.FPIsInfinite x0)) do return .FPIsInfinite (← absE f x0)
  | .FPIsNaN x0 => orAbs (f (.FPIsNaN x0)) do return .FPIsNaN (← absE f x0)
  | .FPIsNegative x0 => orAbs (f (.FPIsNegative x0)) do return .FPIsNegative (← absE f x0)
  | .FPIsPositive x0 => orAbs (f (.FPIsPositive x0)) do return .FPIsPositive (← absE f x0)
  | .FPIsNormal x0 => orAbs (f (.FPIsNormal x0)) do return .FPIsNormal (← absE f x0)
  | .FPIsSubnormal x0 => orAbs (f (.FPIsSubnormal x0)) do return .FPIsSubnormal (← absE f x0)
  | .Tuple x0 => orAbs (f (.Tuple x0)) do return .Tuple (← absEL f x0)
  | .TupleSelect x0 y0 => orAbs (f (.TupleSelect x0 y0)) do return .TupleSelect (← absE f x0) y0
  | .FiniteSet x0 y1 => orAbs (f (.FiniteSet x0 y1)) do return .FiniteSet (← absEL f x0) y1
  | .FiniteBag x0 y1 => orAbs (f (.FiniteBag x0 y1)) do return .FiniteBag (← absEE f x0) y1
  | .FiniteMap x0 x1 y2 y3 => orAbs (f (.FiniteMap x0 x1 y2 y3)) do
      return .FiniteMap (← absEE f x0) (← absE f x1) y2 y3
  | .SetAdd x0 x1 => orAbs (f (.SetAdd x0 x1)) do return .SetAdd (← absE f x0) (← absE f x1)
  | .ElementOfSet x0 x1 => orAbs (f (.ElementOfSet x0 x1)) do return .ElementOfSet (← absE f x0) (← absE f x1)
  | .SubsetOf x0 x1 => orAbs (f (.SubsetOf x0 x1)) do return .SubsetOf (← absE f x0) (← absE f x1)
  | .SetIntersection x0 x1 => orAbs (f (.SetIntersection x0 x1)) do
      return .SetIntersection (← absE f x0) (← absE f x1)
  | .SetUnion x0 x1 => orAbs (f (.SetUnion x0 x1)) do return .SetUnion (← absE f x0) (← absE f x1)
  | .SetDifference x0 x1 => orAbs (f (.SetDifference x0 x1)) do
      return .SetDifference (← absE f x0) (← absE f x1)
  | .BagAdd x0 x1 => orAbs (f (.BagAdd x0 x1)) do return .BagAdd (← absE f x0) (← absE f x1)
  | .MultiplicityInBag x0 x1 => orAbs (f (.MultiplicityInBag x0 x1)) do
      return .MultiplicityInBag (← absE f x0) (← absE f x1)
  | .BagIntersection x0 x1 => orAbs (f (.BagIntersection x0 x1)) do
      return .BagIntersection (← absE f x0) (← absE f x1)
  | .BagUnion x0 x1 => orAbs (f (.BagUnion x0 x1)) do return .BagUnion (← absE f x0) (← absE f x1)
  | .BagDifference x0 x1 => orAbs (f (.BagDifference x0 x1)) do
      return .BagDifference (← absE f x0) (← absE f x1)
  | .MapApply x0 x1 => orAbs (f (.MapApply x0 x1)) do return .MapApply (← absE f x0) (← absE f x1)
  | .MapUpdated x0 x1 x2 => orAbs (f (.MapUpdated x0 x1 x2)) do
      return .MapUpdated (← absE f x0) (← absE f x1) (← absE f x2)
  | .MapMerge x0 x1 x2 => orAbs (f (.MapMerge x0 x1 x2)) do
      return .MapMerge (← absE f x0) (← absE f x1) (← absE f x2)
  | e => orAbs (f e) (return e)
/-- `absE` of each expression. -/
def absEL (f : Expr → StateM (List Hole) (Option Expr)) : List Expr → StateM (List Hole) (List Expr)
  | [] => return []
  | e :: es => return (← absE f e) :: (← absEL f es)
/-- `absE` of both expressions of each pair. -/
def absEE (f : Expr → StateM (List Hole) (Option Expr)) : List ExprPair → StateM (List Hole) (List ExprPair)
  | [] => return []
  | .ExprPair a b :: es => return .ExprPair (← absE f a) (← absE f b) :: (← absEE f es)
end

section
variable [ByResults]

/-- The template of the body `c` of the lambda `s` whose holes are the largest terms of the captured
variables of scalars alone. -/
def templateOf (s : LamSrc) (c : Expr) : Template :=
  let cp := (s.caps.filter fun p => selfK (s.kd p.src) && (scalarK p.ty).isSome &&
    !decide (p.src ∈ param_ids s.ps)).map fun p => ("copy!" ++ p.src, p.src)
  let σ := cp.map fun p => (p.2, Expr.Variable p.1)
  let cps := Template.cps ⟨c, c, [], cp⟩ s
  let f (e : Expr) : StateM (List Hole) (Option Expr) := do
    if !(fvE e).all fun x => (σ.lookup x).isSome then return none
    let t := cutE σ e
    match infer [] [] (cpCtx cps) t with
    | some k =>
      if !termOk cps t k.ty then return none
      let i := toString (← get).length
      modify fun hs => ⟨"hole!" ++ i, t, "term!" ++ i, k.ty⟩ :: hs
      return some (.Variable ("hole!" ++ i))
    | none => return none
  let (e0, hs) := (absE f c).run []
  let hs := hs.reverse
  ⟨e0, cutE (hs.map fun h => (h.h, .Variable h.c)) e0, hs, cp⟩

/-- What a term of the captured variables is: a variable, a literal, or a term that computes. -/
inductive HoleKind where
  | var | lit | term
  deriving DecidableEq

/-- What the terms of the holes of `t` are. -/
def Template.kinds (t : Template) : List HoleKind :=
  t.hs.map fun h => match h.t with
    | .Variable _ => .var
    | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _ | .StringLiteral _
    | .BVLiteral _ _ _ => .lit
    | _ => .term

/-- The lambdas that capture the values of the terms of the bodies of `s`, with what these are. -/
def LamSrc.lifts (R : InputRead) (L : Link) (s : LamSrc) : List (List HoleKind × LamSrc) :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) =>
    if resOkB R Ts U then
      (s.bodies R L Ts).filterMap fun c =>
        let t := templateOf s c
        if t.ok R L s Ts U c then some (t.kinds, t.lift s) else none
    else []
  | _ => []

/-- `srcPairs` of the lambdas that capture the values of the terms of the bodies of `s1` and `s2`, without
the pairs of one term, where one of these terms computes or one of the lambdas has a literal where the
other has a variable, as `fun x => x + 3` and `fun x => x + n` where `n` is 3: `srcPairs` compares the
others. -/
def liftPairs (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  let l2 := s2.lifts R L
  (s1.lifts R L).flatMap fun (k1, t1) => l2.flatMap fun (k2, t2) =>
    if k1 != k2 || k1.contains .term then
      (srcPairs R L D (fun s _ => [s.b]) t1 t2).map fun ts => (ts.filter fun t => t.1 != t.2).eraseDups
    else []

theorem LamSrc.lifts_coded [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {L : Link} {D : List Data} (hD : DataOk D) (hty : LogosTyping)
    {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s : LamSrc} {u : SmtTerm}
    (h : s.Coded R L O D bs M u) {q : List HoleKind × LamSrc} (hq : q ∈ s.lifts R L) : q.2.Coded R L O D bs M u := by
  unfold LamSrc.lifts at hq
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  split at hq
  swap
  · cases hq
  next hU =>
  obtain ⟨c, hc, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next ht =>
  cases hq
  exact h.lift hO hEC hTW hR hD hty hw hT hU hc ht

/-- **Lambdas whose terms of `liftPairs` are equal have one code.** -/
theorem liftPairs_eq [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {L : Link} {D : List Data} (hD : DataOk D) (hty : LogosTyping)
    {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s1 s2 : LamSrc} {u1 u2 : SmtTerm}
    (h1 : s1.Coded R L O D bs M u1) (h2 : s2.Coded R L O D bs M u2)
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ liftPairs R L D s1 s2)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  obtain ⟨⟨k1, t1⟩, hm1, hts⟩ := List.mem_flatMap.mp hts
  obtain ⟨⟨k2, t2⟩, hm2, hts⟩ := List.mem_flatMap.mp hts
  dsimp only at hts
  split at hts
  swap
  · cases hts
  obtain ⟨ts', hts', rfl⟩ := List.mem_map.mp hts
  refine srcPairs_eq hO hEC hTW hR hD (LamSrc.lifts_coded hO hEC hTW hR hD hty hw h1 hm1)
    (LamSrc.lifts_coded hO hEC hTW hR hD hty hw h2 hm2) (fun s Ts c hc => ?_) hts' fun t hm hr => ?_
  · rw [List.mem_singleton.mp hc]
    exact .head _
  · by_cases he : t.1 = t.2
    · rw [he]
    · exact ht t (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hm, by simpa using he⟩)) hr

/-- `srcPairs` and `liftPairs` of the lambdas that `n1` and `n2` name. -/
def lamPairs (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  match letSrc? R L D Γ n1, letSrc? R L D Γ n2 with
  | some s1, some s2 =>
    if s1.okB && !L.jfTy (erase (L.dTy R s1.h)) && (s2.okB && !L.jfTy (erase (L.dTy R s2.h))) then
      srcPairs R L D (LamSrc.bodies R L) s1 s2 ++ liftPairs R L D s1 s2
    else []
  | _, _ => []

theorem facts_interps (R : InputRead) (is : List Interpretation) (L : Link) (s : LamSrc) :
    s.facts { R with interps := is } L = s.facts R L := by
  funext Ts
  simp only [LamSrc.facts, kindClass_congr (R := R) (R' := { R with interps := is }) (L := L)
    (L' := L) rfl rfl rfl]
  rfl

theorem tys_interps (R : InputRead) (is : List Interpretation) (L : Link) (s : LamSrc) :
    s.tys { R with interps := is } L = s.tys R L := rfl

theorem bodies_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    LamSrc.bodies { R with interps := is } L = LamSrc.bodies R L := by
  funext s Ts
  simp only [LamSrc.bodies, sameBodies_interps, facts_interps, tys_interps]

theorem srcPairs_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data) :
    srcPairs { R with interps := is } L D = srcPairs R L D := rfl

theorem lifts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    LamSrc.lifts { R with interps := is } L = LamSrc.lifts R L := by
  funext s
  simp only [LamSrc.lifts, bodies_interps]
  rfl

theorem lamPairs_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data)
    (Γ : List (Id × Ty)) :
    lamPairs { R with interps := is } L D Γ = lamPairs R L D Γ := by
  have h1 : letSrc? { R with interps := is } L D Γ = letSrc? R L D Γ := by
    funext n
    cases n <;> rfl
  funext n1 n2
  simp only [lamPairs, h1, liftPairs, bodies_interps, srcPairs_interps, lifts_interps]
  rfl

theorem lamPairs_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (hk : (L'.sig R).lamKind = (L.sig R).lamKind) (hl : (L'.sig R).lams = (L.sig R).lams)
    (hd : (L'.sig R).lamDefs = (L.sig R).lamDefs) (h2 : L'.κ = L.κ)
    (h3 : L'.instTargs R = L.instTargs R) (h4 : kindVTy R L' = kindVTy R L) (h5 : L'.appTy R = L.appTy R)
    (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R) (h8 : lamInfo L' = lamInfo L)
    (h9 : lamCaps L' = lamCaps L) (D : List Data) : lamPairs R L' D = lamPairs R L D := by
  have hs : letSrc? R L' D = letSrc? R L D := by
    funext Γ n
    cases n <;> simp only [letSrc?, lamSrc?, LamSrc.typedB, LamSrc.ctx, hk, hl, hd, h4, h5, h8, h9]
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  have hb : LamSrc.bodies R L' = LamSrc.bodies R L := by
    funext s Ts
    simp only [LamSrc.bodies, hf, LamSrc.tys, h4]
  have hl : LamSrc.lifts R L' = LamSrc.lifts R L := by
    have hc : ∀ s Ts U, LamSrc.typedB s R L' Ts U = LamSrc.typedB s R L Ts U := fun s Ts U => by
      simp only [LamSrc.typedB, LamSrc.ctx, h4]
    have ho : ∀ t s Ts U c, Template.ok t R L' s Ts U c = Template.ok t R L s Ts U c := fun t s Ts U c => by
      simp only [Template.ok, hc]
    funext s
    simp only [LamSrc.lifts, hb, h5, ho]
  funext Γ n1 n2
  simp only [lamPairs, liftPairs, srcPairs, hs, hb, hl, h5, h6, h7]

/-- The lists of pairs of terms whose equalities make the lambdas that `n1` and `n2` name equal, where
the link accepts these (`srcOk2`). -/
def refPairs (R : InputRead) (r : TermSteps) (L : Link) (n1 n2 : LamRef) :
    List (List (SmtTerm × SmtTerm)) :=
  if srcOk2 R r L n1 && srcOk2 R r L n2 then
    lamPairs R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n1 n2 else []

theorem refPairs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    refPairs { R with interps := is } r L = refPairs R r L := by
  funext n1 n2
  simp only [refPairs, srcOk2, srcOkB_interps, withRefs_interps, lamPairs_interps]
  rfl

end

end Inox.Certify
