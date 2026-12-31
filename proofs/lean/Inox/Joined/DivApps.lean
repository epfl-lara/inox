/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedTyping
public import Inox.Joined.LamBeta
public import Inox.Joined.CodedLams
public import Inox.Joined.CapEnv
public import Inox.Quotient.Contract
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
# Divisions as applications of lambdas, where the graph answers function values

The encoder names the divisions in the body of a lambda by lambdas of their own. `divApps` puts the
applications of these in the places of the divisions, and `divApps_up` says that the body keeps its value
in a graph that answers the applications of these lambdas by their results.
-/

namespace Inox.Joined
open Inox.Semantics Inox.FMono Inox.FLocal Inox.Quotient

/-- The number of the operation (`divOf?`) of a lambda that divides its only parameter, whose type names no
variables, by a variable that it captures, and this variable. -/
def divLam? : List Param → Expr → Option (Nat × Id)
  | [.Param x T], b => match divOf? b with
    | some (i, .Variable x', .Variable y) => if (x' = x ∧ y ≠ x) ∧ Inox.Local.tyClosed T = true then some (i, y) else none
    | _ => none
  | _, _ => none

/-- The application, to `a`, of the lambda of `ds` that divides by `d`, with the operation `i`. -/
def divApp? (ds : List (List Param × Expr)) (i : Nat) (a d : Expr) : Option Expr :=
  match d with
  | .Variable y => (ds.find? fun q => divLam? q.1 q.2 == some (i, y)).map fun q =>
      .Application (.Lambda q.1 q.2) [a]
  | _ => none

/-- `e` with applications of the lambdas `ds` in the places of divisions, but for those under lets that bind
one of `Y`. -/
def divApps (ds : List (List Param × Expr)) (Y : List Id) : Expr → Expr
  | .Division a b => (divApp? ds 0 (divApps ds Y a) b).getD (.Division (divApps ds Y a) (divApps ds Y b))
  | .Remainder a b => (divApp? ds 1 (divApps ds Y a) b).getD (.Remainder (divApps ds Y a) (divApps ds Y b))
  | .Modulo a b => (divApp? ds 2 (divApps ds Y a) b).getD (.Modulo (divApps ds Y a) (divApps ds Y b))
  | .Plus a b => .Plus (divApps ds Y a) (divApps ds Y b)
  | .Minus a b => .Minus (divApps ds Y a) (divApps ds Y b)
  | .Times a b => .Times (divApps ds Y a) (divApps ds Y b)
  | .LessThan a b => .LessThan (divApps ds Y a) (divApps ds Y b)
  | .LessEquals a b => .LessEquals (divApps ds Y a) (divApps ds Y b)
  | .GreaterThan a b => .GreaterThan (divApps ds Y a) (divApps ds Y b)
  | .GreaterEquals a b => .GreaterEquals (divApps ds Y a) (divApps ds Y b)
  | .Equals a b => .Equals (divApps ds Y a) (divApps ds Y b)
  | .Implies a b => .Implies (divApps ds Y a) (divApps ds Y b)
  | .UMinus a => .UMinus (divApps ds Y a)
  | .Not a => .Not (divApps ds Y a)
  | .IfExpr c a b => .IfExpr (divApps ds Y c) (divApps ds Y a) (divApps ds Y b)
  | .Let z v b => .Let z (divApps ds Y v) (if z ∈ Y then b else divApps ds Y b)
  | e => e

section
variable {O : Oracle} {P : Program} {F : Value → Prop} {G : Graph}

/-- The environments that bind no type parameter and where the variables `Y` have the values `l`. -/
def FixedAt (Y : List Id) (l : Id → Result Value) (env : Env) : Prop :=
  env_types env = [] ∧ ∀ y ∈ Y, lookup_var (env_vars env) y = l y

/-- An evaluation of `e` in an environment of `E` has the same value for `e'`, with some fuel. -/
def UpIn (G : Graph) (O : Oracle) (P : Program) (E : Env → Prop) (e e' : Expr) : Prop :=
  ∀ n env v, E env → feval G O P n env e = .Ok v → ∃ m, feval G O P m env e' = .Ok v

theorem UpIn.at (hO : O.Sound) {E : Env → Prop} {e e' : Expr} (h : UpIn G O P E e e') {env : Env}
    (hE : E env) : ∃ M : Int, ∀ m, M ≤ m → ∀ v, feval G O P m env e = .Ok v → feval G O P m env e' = .Ok v := by
  by_cases hv : ∃ k w, feval G O P k env e = .Ok w
  · obtain ⟨k, w, hw⟩ := hv
    obtain ⟨k', hw'⟩ := h k env w hE hw
    refine ⟨max k k', fun m hm v hv => ?_⟩
    rw [(feval_mono_all hO (show k ≤ m by omega) _ _).ok hw] at hv
    cases hv
    exact (feval_mono_all hO (show k' ≤ m by omega) _ _).ok hw'
  · exact ⟨0, fun m _ v hm => absurd ⟨m, v, hm⟩ hv⟩

theorem UpIn.refl {E : Env → Prop} {e : Expr} : UpIn G O P E e e := fun n _ _ _ h => ⟨n, h⟩

/-- The application of a function value of `F` has the result that it has without a graph. -/
theorem resultApps_ok (hO : O.Sound) (hG : G.app = resultApps O P F) {f : Value} (hF : F f) {n m : Int}
    {vs : List Value} {v : Value} (hm : 0 < m) (h : fapply noGraph O P n f vs = .Ok v) :
    fapply G O P m f vs = .Ok v := by
  have hx : ∃ v n, fapply noGraph O P n f vs = .Ok v := ⟨v, n, h⟩
  have ha := resultApps_some (O := O) (P := P) hF
  rw [← hG] at ha
  unfold fapplyA
  simp only [ha, ite_eq_right (show ¬ m ≤ 0 by omega)]
  simp only [dite_eq_left hx]
  obtain ⟨k, hk⟩ := hx.choose_spec
  have h1 := (fapply_mono_all hO (show n ≤ max n k by omega) _ _).ok h
  rw [(fapply_mono_all hO (show k ≤ max n k by omega) _ _).ok hk] at h1
  exact h1

theorem divLam?_spec {ps : List Param} {b : Expr} {i : Nat} {y : Id} (h : divLam? ps b = some (i, y)) :
    ∃ x T, ps = [.Param x T] ∧ (y ≠ x ∧ Inox.Local.tyClosed T = true) ∧ divOf? b = some (i, .Variable x, .Variable y) := by
  unfold divLam? at h
  split at h
  · split at h
    · split at h
      · next hx =>
        cases h
        exact ⟨_, _, rfl, ⟨hx.1.2, hx.2⟩, by rwa [← hx.1.1]⟩
      · cases h
    · cases h
  · cases h

/-- The operation of the number `i` of `divOf?`. -/
def divOp : Nat → Expr → Expr → Expr
  | 0 => .Division
  | 1 => .Remainder
  | _ => .Modulo

theorem divOf?_spec {t a d : Expr} {i : Nat} (h : divOf? t = some (i, a, d)) : t = divOp i a d ∧ i ≤ 2 := by
  unfold divOf? at h
  split at h <;> cases h <;> exact ⟨rfl, by omega⟩

open Classical in
/-- **The application of a lambda that divides has the value of the division.** -/
theorem divApp_up (hO : O.Sound) (hG : G.app = resultApps O P F) {q : Value → Value}
    (hq : ∀ w, Inox.Encoded.IsPrim w = true → q w = w) (hclo : ∀ v, G.clo v = if F v then mapCaps q v else v)
    {E : Env → Prop} {ds : List (List Param × Expr)}
    (hF : ∀ d ∈ ds, ∀ env, E env → F (mapCaps q (.ClosureV d.1 d.2 (capture env (.Lambda d.1 d.2)))))
    {i : Nat} {a d t t' : Expr} (ht : divOf? t = some (i, a, d)) (h : divApp? ds i a d = some t') :
    UpIn G O P E t t' := by
  intro n env v hE hv
  unfold divApp? at h
  split at h
  swap
  · cases h
  next y =>
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hd
  have hdl := List.find?_some hd
  simp only [beq_iff_eq] at hdl
  obtain ⟨x, T, hps, ⟨hyx, hT⟩, hb⟩ := divLam?_spec hdl
  have hFc := hF d hmem env hE
  obtain ⟨ps, b⟩ := d
  simp only at hps hb hFc
  subst hps
  obtain ⟨tys, vars⟩ := env
  -- the dividend and the divisor have values
  obtain ⟨va, w, hva, hw, hop⟩ : ∃ va w, feval G O P n (.Env tys vars) a = .Ok va ∧ lookup_var vars y = .Ok w ∧
      ∀ m, feval noGraph O P m (.Env tys (append_env [.Binding x va] vars)) b = .Ok v := by
    have hx : ∀ va, lookup_var (append_env [.Binding x va] vars) x = .Ok va := fun va => by
      simp [append_env, lookup_var]
    have hy : ∀ va, lookup_var (append_env [.Binding x va] vars) y = lookup_var vars y := fun va => by
      simp [append_env, lookup_var, hyx]
    obtain ⟨rfl, hi⟩ := divOf?_spec ht
    obtain ⟨rfl, -⟩ := divOf?_spec hb
    cases hva : feval G O P n (.Env tys vars) a with
    | Ok va =>
      cases hw : lookup_var vars y with
      | Ok w =>
        refine ⟨va, w, rfl, rfl, fun m => ?_⟩
        match i, hi with
        | 0, _ | 1, _ | 2, _ =>
          simp only [divOp, fevalA, env_vars, hx, hy, hw, hva] at hv ⊢
          exact hv
      | _ =>
        match i, hi with
        | 0, _ | 1, _ | 2, _ => simp only [divOp, fevalA, env_vars, hw, hva] at hv; cases hv
    | _ =>
      match i, hi with
      | 0, _ | 1, _ | 2, _ => simp only [divOp, fevalA, hva] at hv; cases hv
  -- the lambda captures the divisor only, a primitive value, which the closure keeps
  have hwp : Inox.Encoded.IsPrim w = true := by
    have hop := hop 1
    obtain ⟨rfl, hi⟩ := divOf?_spec hb
    have hx : lookup_var (append_env [.Binding x va] vars) x = .Ok va := by simp [append_env, lookup_var]
    have hy : lookup_var (append_env [.Binding x va] vars) y = .Ok w := by simp [append_env, lookup_var, hyx, hw]
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      simp only [divOp, fevalA, env_vars, hx, hy] at hop
      cases va <;> cases w <;> first | rfl | cases hop
  have hmap : mapCaps q (.ClosureV [.Param x T] b (capture (.Env tys vars) (.Lambda [.Param x T] b))) =
      .ClosureV [.Param x T] b (capture (.Env tys vars) (.Lambda [.Param x T] b)) := by
    rw [capture_map]
    simp only [capture]
    rw [Inox.Canon.sort_trim_eq fun z hz => ?_]
    obtain rfl : z = y := by
      obtain ⟨rfl, hi⟩ := divOf?_spec hb
      match i, hi with
      | 0, _ | 1, _ | 2, _ =>
        simp only [divOp, occurs_free, occurs_free_params, param_ids, mem_id, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Inox.Local.fv_closed z hT] at hz
        grind
    rw [lookup_mapBind, hw]
    simp only [hq w hwp]
  rw [hmap] at hFc
  have hcl : G.clo (.ClosureV [.Param x T] b (capture (.Env tys vars) (.Lambda [.Param x T] b))) =
      .ClosureV [.Param x T] b (capture (.Env tys vars) (.Lambda [.Param x T] b)) := by
    rw [hclo, hmap, ite_self]
  refine ⟨max n 1, ?_⟩
  rw [fevalA]
  simp only [fevalA, feval_listA, hcl, (feval_mono_all hO (show n ≤ max n 1 by omega) _ _).ok hva]
  refine resultApps_ok hO hG hFc (n := 1) (by omega) ?_
  rw [fapply_capture asmC_local, fapplyA_closure, dite_eq_right (by omega)]
  simp only [param_ids, bind_all]
  exact hop _

/-- An operation of `a` and `b`, which `ha` and `hb` relate to operands of the same values. -/
local macro "div_step " G:ident O:ident P:ident N:ident env:ident a:ident b:ident ha:ident hb:ident hv:ident :
    tactic => `(tactic| (
  simp only [divOp, fevalA, feval_boolA] at $hv:ident ⊢
  cases h1 : feval $G $O $P $N $env $a with
  | Ok va =>
    simp only [h1, $ha:ident _ h1] at $hv:ident ⊢
    first
    | exact $hv
    | (cases h2 : feval $G $O $P $N $env $b with
      | Ok vb => simp only [h2, $hb:ident _ h2] at $hv:ident ⊢; exact $hv
      | _ => simp only [h2] at $hv:ident ⊢; first | (cases $hv:ident; done) | (split at $hv:ident <;> first
        | (cases $hv:ident; done)
        | (split at $hv:ident <;> simp_all)))
  | _ => simp only [h1] at $hv:ident; cases $hv:ident))

open Classical in
/-- **A body has its value with the applications of the lambdas `ds` in the places of divisions**, in a graph
that answers the closures of these, in the environments of `FixedAt`. -/
theorem divApps_up (hO : O.Sound) (hG : G.app = resultApps O P F) {q : Value → Value}
    (hq : ∀ w, Inox.Encoded.IsPrim w = true → q w = w) (hclo : ∀ v, G.clo v = if F v then mapCaps q v else v) {Y : List Id} {l : Id → Result Value}
    {ds : List (List Param × Expr)}
    (hF : ∀ d ∈ ds, ∀ env, FixedAt Y l env → F (mapCaps q (.ClosureV d.1 d.2 (capture env (.Lambda d.1 d.2))))) :
    ∀ e, UpIn G O P (FixedAt Y l) e (divApps ds Y e) := by
  have two : ∀ {c c' : Expr} {a b a' b' : Expr}, UpIn G O P (FixedAt Y l) a a' → UpIn G O P (FixedAt Y l) b b' →
      (∀ N env v, (∀ v, feval G O P N env a = .Ok v → feval G O P N env a' = .Ok v) →
        (∀ v, feval G O P N env b = .Ok v → feval G O P N env b' = .Ok v) →
        feval G O P N env c = .Ok v → feval G O P N env c' = .Ok v) →
      UpIn G O P (FixedAt Y l) c c' := by
    intro c c' a b a' b' ha hb h n env v hE hv
    obtain ⟨Ma, ha⟩ := ha.at hO hE
    obtain ⟨Mb, hb⟩ := hb.at hO hE
    exact ⟨max n (max Ma Mb), h _ env v (ha _ (by omega)) (hb _ (by omega))
      ((feval_mono_all hO (show n ≤ max n (max Ma Mb) by omega) _ _).ok hv)⟩
  have trans : ∀ {a b c : Expr}, UpIn G O P (FixedAt Y l) a b → UpIn G O P (FixedAt Y l) b c →
      UpIn G O P (FixedAt Y l) a c := fun h1 h2 n env v hE hv => by
    obtain ⟨m, hm⟩ := h1 n env v hE hv
    exact h2 m env v hE hm
  have div : ∀ {i : Nat} {t : Expr} {a b : Expr}, UpIn G O P (FixedAt Y l) t (divOp i (divApps ds Y a) (divApps ds Y b)) →
      i ≤ 2 → UpIn G O P (FixedAt Y l) t ((divApp? ds i (divApps ds Y a) b).getD
        (divOp i (divApps ds Y a) (divApps ds Y b))) := by
    intro i t a b h hi
    cases hd : divApp? ds i (divApps ds Y a) b with
    | none => exact h
    | some t' =>
      refine trans h (divApp_up hO hG hq hclo hF (i := i) (a := divApps ds Y a) (d := b) ?_ hd)
      have hb : divApps ds Y b = b := by
        unfold divApp? at hd
        split at hd
        · rw [divApps]; all_goals simp
        · cases hd
      rw [hb]
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
  intro e
  fun_induction divApps ds Y e with
  | case1 a b iha ihb =>
    refine div (i := 0) (two iha ihb fun N env v ha hb hv => ?_) (by omega)
    div_step G O P N env a b ha hb hv
  | case2 a b iha ihb =>
    refine div (i := 1) (two iha ihb fun N env v ha hb hv => ?_) (by omega)
    div_step G O P N env a b ha hb hv
  | case3 a b iha ihb =>
    refine div (i := 2) (two iha ihb fun N env v ha hb hv => ?_) (by omega)
    div_step G O P N env a b ha hb hv
  | case13 a iha | case14 a iha =>
    refine two iha iha fun N env v ha hb hv => ?_
    div_step G O P N env a a ha hb hv
  | case15 c a b ihc iha ihb =>
    intro n env v hE hv
    obtain ⟨Mc, hc⟩ := ihc.at hO hE
    obtain ⟨Ma, ha⟩ := iha.at hO hE
    obtain ⟨Mb, hb⟩ := ihb.at hO hE
    refine ⟨max n (max Mc (max Ma Mb)), ?_⟩
    generalize hN : max n (max Mc (max Ma Mb)) = N
    replace hc := hc N (by omega)
    replace ha := ha N (by omega)
    replace hb := hb N (by omega)
    replace hv := (feval_mono_all hO (show n ≤ N by omega) _ _).ok hv
    rw [fevalA] at hv ⊢
    unfold feval_boolA at hv ⊢
    cases h1 : feval G O P N env c with
    | Ok vc =>
      simp only [h1, hc _ h1] at hv ⊢
      cases vc <;> simp only [reduceCtorEq] at hv ⊢
      split at hv
      · next h => rw [dite_eq_left h]; exact ha _ hv
      · next h => rw [dite_eq_right h]; exact hb _ hv
    | Stuck => simp only [h1] at hv; cases hv
    | OutOfFuel => simp only [h1] at hv; cases hv
  | case16 z a b iha ihb =>
    intro n env v hE hv
    obtain ⟨Ma, ha⟩ := iha.at hO hE
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      by_cases hz : z ∈ Y
      · refine ⟨max n Ma, ?_⟩
        rw [fevalA, ha _ (by omega) _ ((feval_mono_all hO (show n ≤ max n Ma by omega) _ _).ok hw)]
        simp only [ite_eq_left hz]
        exact (feval_mono_all hO (show n ≤ max n Ma by omega) _ _).ok hv
      have hE' : FixedAt Y l (env_bind env z w) := by
        obtain ⟨tys, vars⟩ := env
        refine ⟨hE.1, fun y hy => ?_⟩
        rw [← hE.2 y hy]
        have : y ≠ z := fun h => hz (h ▸ hy)
        simp [env_bind, env_vars, lookup_var, this]
      obtain ⟨Mb, hb⟩ := ihb.at hO hE'
      generalize hN : max n (max Ma Mb) = N
      refine ⟨N, ?_⟩
      rw [fevalA, ha N (by omega) _ ((feval_mono_all hO (show n ≤ N by omega) _ _).ok hw)]
      simp only [ite_eq_right hz]
      exact hb N (by omega) _ ((feval_mono_all hO (show n ≤ N by omega) _ _).ok hv)
    · cases hv
    · cases hv
  | case17 => exact UpIn.refl
  | case4 a b iha ihb | case5 a b iha ihb | case6 a b iha ihb | case7 a b iha ihb | case8 a b iha ihb
  | case9 a b iha ihb | case10 a b iha ihb | case11 a b iha ihb | case12 a b iha ihb =>
    refine two iha ihb fun N env v ha hb hv => ?_
    div_step G O P N env a b ha hb hv

end

end Inox.Joined
