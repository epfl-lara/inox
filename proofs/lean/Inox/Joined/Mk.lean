/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Down
public import Inox.Extensional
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


namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] {ta tb : List TypeBinding}

open Inox.Semantics Inox.Bridge
open Inox.Lowered (mkClo)

/-!
## The classes and the typing of the closures that apply function values of the input

The closures `mkClo` (`Inox.Lowered.Mk`) of one class call the same function on the same code
(`mkClo_same`), so their SMT values are equal exactly when their codes are. With a typing in which
the function values of a type are such closures (`mkTyping`), a dispatcher of the type applies
them as the bridge asks (`appSig_mk`).
-/

section Classes
open Inox.Classes Inox.Equivalent

/-- The integer of a literal. -/
def litOf : Expr → Option Int
  | .IntegerLiteral j => some j
  | _ => none

/-- The function that a body of a closure of `mkClo` calls, with the integer literal that it
passes first. -/
def bodyLit : Expr → Option (Id × Option Int)
  | .FunctionInvocation f _ args => some (f, args.head?.bind litOf)
  | _ => none

/-- The function that the body of a closure calls, with the integer literal that it passes
first. -/
def cloLit : Value → Option (Id × Option Int)
  | .ClosureV _ b _ => bodyLit b
  | _ => none

theorem join_some {a b : Option (List IdPair)} {xs : List IdPair} (h : join_pairs a b = some xs) :
    (∃ ys, a = some ys) ∧ ∃ zs, b = some zs := by
  unfold join_pairs at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact ⟨⟨_, rfl⟩, _, rfl⟩

theorem pairs_if_some {c : Bool} {xs : List IdPair} (h : pairs_if c = some xs) : c = true := by
  unfold pairs_if at h
  split at h
  · assumption
  · cases h

theorem litOf_pair {rho : List IdPair} {a a' : Expr} {xs : List IdPair}
    (h : pair_expr ta tb rho a a' = some xs) : litOf a = litOf a' := by
  cases ha : litOf a with
  | some j =>
    obtain rfl : a = .IntegerLiteral j := by cases a <;> simp [litOf] at ha ⊢; exact ha
    unfold pair_expr at h
    split at h
    · simp [litOf, of_decide_eq_true (pairs_if_some h)]
    · cases h
  | none =>
    cases hb : litOf a' with
    | none => rfl
    | some k =>
      obtain rfl : a' = .IntegerLiteral k := by cases a' <;> simp [litOf] at hb ⊢; exact hb
      cases a <;> simp only [pair_expr, reduceCtorEq] at h
      simp [litOf] at ha

theorem fi_of_bodyLit {b : Expr} {j : Id × Option Int} (h : bodyLit b = some j) :
    ∃ f tps args, b = .FunctionInvocation f tps args := by
  cases b <;> simp [bodyLit] at h ⊢

theorem fi_pair_left {rho : List IdPair} {f : Id} {tps : List Ty} {args : List Expr} {c : Expr}
    {xs : List IdPair} (h : pair_expr ta tb rho (.FunctionInvocation f tps args) c = some xs) :
    ∃ f' tps' args', c = .FunctionInvocation f' tps' args' := by
  unfold pair_expr at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

theorem fi_pair_right {rho : List IdPair} {f : Id} {tps : List Ty} {args : List Expr} {b : Expr}
    {xs : List IdPair} (h : pair_expr ta tb rho b (.FunctionInvocation f tps args) = some xs) :
    ∃ f' tps' args', b = .FunctionInvocation f' tps' args' := by
  cases b <;> simp only [pair_expr, reduceCtorEq] at h
  exact ⟨_, _, _, rfl⟩

theorem bodyLit_fi {rho : List IdPair} {f f' : Id} {tps tps' : List Ty} {args args' : List Expr}
    {xs : List IdPair}
    (h : pair_expr ta tb rho (.FunctionInvocation f tps args) (.FunctionInvocation f' tps' args') = some xs) :
    bodyLit (.FunctionInvocation f tps args) = bodyLit (.FunctionInvocation f' tps' args') := by
  rw [pair_expr] at h
  obtain ⟨⟨_, h1⟩, _, h2⟩ := join_some h
  obtain rfl : f = f' := of_decide_eq_true (pairs_if_some h1)
  obtain ⟨-, _, h3⟩ := join_some h2
  cases args with
  | nil => cases args' with
    | nil => rfl
    | cons a' _ => simp [pair_exprs] at h3
  | cons a args => cases args' with
    | nil => simp [pair_exprs] at h3
    | cons a' args' =>
      rw [pair_exprs] at h3
      obtain ⟨⟨_, h4⟩, -⟩ := join_some h3
      simp only [bodyLit, List.head?_cons, Option.bind_some]
      rw [litOf_pair h4]

/-- Matching bodies pass the same literal first. -/
theorem bodyLit_pair {rho : List IdPair} {b c : Expr} {xs : List IdPair}
    (h : pair_expr ta tb rho b c = some xs) : bodyLit b = bodyLit c := by
  cases hb : bodyLit b with
  | some j =>
    obtain ⟨f, tps, args, rfl⟩ := fi_of_bodyLit hb
    obtain ⟨f', tps', args', rfl⟩ := fi_pair_left h
    exact hb ▸ bodyLit_fi h
  | none =>
    cases hc : bodyLit c with
    | none => rfl
    | some k =>
      obtain ⟨f, tps, args, rfl⟩ := fi_of_bodyLit hc
      obtain ⟨f', tps', args', rfl⟩ := fi_pair_right h
      rw [← hb, ← hc]
      exact bodyLit_fi h

/-- Equivalent values have the same literal. -/
theorem cloLit_ev {v w : Value} (h : EV v w) : cloLit v = cloLit w := by
  refine eqv_elim (motive := fun v w => cloLit v = cloLit w) v w h (fun _ _ => rfl)
    (fun _ _ _ => rfl) ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)
  intro ps b tys vars qs c tys2 vars2 pairs hj _
  exact bodyLit_pair (join_some hj).2.choose_spec

/-- Values of one class have the same literal. -/
theorem cloLit_same {v w : Value} (h : Same v w) : cloLit v = cloLit w := by
  induction h with
  | step h => exact cloLit_ev h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The closures `mkClo` of one class call the same function on the same code. -/
theorem mkClo_same {h h' : Id} {ps qs : List Param} {j k : Int}
    (hs : Same (mkClo h ps j) (mkClo h' qs k)) : h = h' ∧ j = k := by
  simpa [cloLit, mkClo, bodyLit, litOf] using cloLit_same hs

end Classes

section Typing
open Inox.Classes

/-- The typing of function values where a function value of the type `As → B` is a closure
`mkClo h ps j` of a function `h` of that type (`Hs As B h`), whose parameters are `fnParams`, as
many as `As`. -/
@[instance_reducible] def mkTyping (Hs : List Ty → Ty → Id → Prop) : FunTyping :=
  ⟨fun f As B => ∃ h j, f = mkClo h (Inox.Lowered.fnParams As.length) j ∧ Hs As B h⟩

/-- The function values that the typing types are closures `mkClo` of the parameters `fnParams`: two
of one function and one code are one value. -/
def FnParamsTy : Prop :=
  ∀ v As B, FunTyping.ok v As B → ∃ h j, v = mkClo h (Inox.Lowered.fnParams As.length) j

theorem mkTyping_params (Hs : List Ty → Ty → Id → Prop) : @FnParamsTy (mkTyping Hs) :=
  fun _ _ _ ⟨h, j, he, _⟩ => ⟨h, j, he⟩

theorem mkTyping_fun {Hs : List Ty → Ty → Id → Prop} {D : List Data} {f : Value} {As : List Ty}
    {B : Ty} (hf : @HasV (mkTyping Hs) D f (.FunctionType As B)) :
    ∃ h ps j, f = mkClo h ps j ∧ Hs As B h ∧ (param_ids ps).Nodup ∧
      (param_ids ps).length = As.length := by
  cases f <;> simp only [HasV] at hf
  obtain ⟨-, h, j, he, hH⟩ := hf
  exact ⟨h, _, j, he, hH, Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩

/-- With the typing `mkTyping`, a dispatcher of the function values from `As` to `B` is one of
the typing of the programs without function equality, where the functions `h` of the type answer
the codes and arguments of the types `As` by values of the type of the dispatcher, with the
same answer at arguments of these types with the same SMT values: the application of a closure
`mkClo h ps j` is the answer of `h` at the code `j` and the arguments, and closures of the
same SMT value call the same function on the same code. -/
theorem appSig_mk {Hs : List Ty → Ty → Id → Prop} {G : Graph} [G.Unfolds] {O : Oracle} {P : Program}
    {D : List Data} (hO : O.Sound)
    (hNF : match P with | .Program _ _ _ _ eq _ => eq = .NoFunctionEquality)
    {s : Sig} {As : List Ty} {B : Ty} (happ : s.app = true)
    (hps : s.params.map Prod.snd = .FunctionType As B :: As) (hGs : G s.name = none)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd)
    (hgr : ∀ h, Hs As B h → ∃ g, G h = some g ∧ ∀ j vs v, FragTy D B →
      List.Forall₂ (@HasV (mkTyping Hs) D) vs As → g (.IntV j :: vs) = .Ok v →
        @HasV (mkTyping Hs) D v s.ret)
    (hinv : ∀ h, Hs As B h → ∀ g, G h = some g → ∀ j vs vs',
      List.Forall₂ (@HasV (mkTyping Hs) D) vs As → List.Forall₂ (@HasV (mkTyping Hs) D) vs' As →
      vs.map (trV D) = vs'.map (trV D) → g (.IntV j :: vs) = g (.IntV j :: vs')) :
    @AppSig (mkTyping Hs) _ G O P D s := by
  let _ := mkTyping Hs
  refine ⟨happ, hGs, hno, fun n f vs v hvs ha => ?_, fun n f vs v f' vs' hvs hvs' he ha => ?_,
    fun fuel T f g c hT hf _ he => ?_⟩
  · rw [hps] at hvs
    obtain ⟨hf, hvs1⟩ := List.forall₂_cons.mp hvs
    obtain ⟨h, ps, j, rfl, hH, hnd, hlen⟩ := mkTyping_fun hf
    obtain ⟨g, hg, hty⟩ := hgr h hH
    have hfr : FragTy D B := hf.1.2
    rw [Inox.Lowered.fapply_mkClo hg hnd j (hlen.trans hvs1.length_eq.symm) (Inox.Lowered.fapply_mkClo_fuel ha)] at ha
    exact hty j vs v hfr hvs1 ha
  · rw [hps] at hvs hvs'
    obtain ⟨hf, hvs1⟩ := List.forall₂_cons.mp hvs
    obtain ⟨hf', hvs1'⟩ := List.forall₂_cons.mp hvs'
    obtain ⟨h, ps, j, rfl, hH, hnd, hlen⟩ := mkTyping_fun hf
    obtain ⟨h', qs, k, rfl, -, hnd', hlen'⟩ := mkTyping_fun hf'
    simp only [List.map_cons, List.cons.injEq] at he
    have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
      have := he.1
      simp only [mkClo, trV] at this
      injection this
    obtain ⟨rfl, rfl⟩ := mkClo_same (funCode_eq_iff.1 hc)
    obtain ⟨g, hg, -⟩ := hgr h hH
    have hn := Inox.Lowered.fapply_mkClo_fuel ha
    rw [Inox.Lowered.fapply_mkClo hg hnd j (hlen.trans hvs1.length_eq.symm) hn] at ha
    exact ⟨n, v, by
      rw [Inox.Lowered.fapply_mkClo hg hnd' j (hlen'.trans hvs1'.length_eq.symm) hn,
        ← hinv h hH g hg j vs vs' hvs1 hvs1' he.2, ha], rfl⟩
  · have hT' : T = .FunctionType As B := by
      rw [← List.head?_map, hps] at hT
      simpa using hT.symm
    subst hT'
    obtain ⟨h, ps, j, rfl, -⟩ := mkTyping_fun hf
    rw [hO.value_eq] at he
    cases P with
    | Program fs cs ss is eq _ =>
      simp only at hNF
      subst hNF
      simp [mkClo] at he

/-- A function of Logos that says where the applications of function values of a type fail
(`FailSig`), in the typing `mkTyping Hs`: the applications of closures `mkClo` fail where their
graph does, and closures with the same codes, applied to arguments of the same SMT values, have
the same graph, which answers these arguments alike. -/
theorem failSig_mk {Hs : List Ty → Ty → Id → Prop} {G : Graph} [G.Unfolds] {O : Oracle} {P : Program}
    {D : List Data} {s : Sig} {As : List Ty} {B : Ty} (hret : s.ret = .BooleanType)
    (hGs : G s.name = none)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd)
    (happ : s.app = false) (hps : s.params.map Prod.snd = .FunctionType As B :: As)
    (hgr : ∀ h, Hs As B h → ∃ g, G h = some g)
    (hinv : ∀ h, Hs As B h → ∀ g, G h = some g → ∀ j vs vs',
      List.Forall₂ (@HasV (mkTyping Hs) D) vs As → List.Forall₂ (@HasV (mkTyping Hs) D) vs' As →
      vs.map (trV D) = vs'.map (trV D) → g (.IntV j :: vs) = g (.IntV j :: vs')) :
    @FailSig (mkTyping Hs) _ G O P D s := by
  let _ := mkTyping Hs
  refine ⟨hret, hGs, hno, happ, fun f vs f' vs' hvs hvs' he hnf hF => hnf fun n a ha => ?_⟩
  rw [hps] at hvs hvs'
  obtain ⟨hf, hvs1⟩ := List.forall₂_cons.mp hvs
  obtain ⟨hf', hvs1'⟩ := List.forall₂_cons.mp hvs'
  obtain ⟨h, ps, j, rfl, hH, hnd, hlen⟩ := mkTyping_fun hf
  obtain ⟨h', qs, k, rfl, -, hnd', hlen'⟩ := mkTyping_fun hf'
  simp only [List.map_cons, List.cons.injEq] at he
  have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
    have := he.1
    simp only [mkClo, trV] at this
    injection this
  obtain ⟨rfl, rfl⟩ := mkClo_same (funCode_eq_iff.1 hc)
  obtain ⟨g, hg⟩ := hgr h hH
  have hn := Inox.Lowered.fapply_mkClo_fuel ha
  rw [Inox.Lowered.fapply_mkClo hg hnd j (hlen.trans hvs1.length_eq.symm) hn] at ha
  exact hF n a (by
    rw [Inox.Lowered.fapply_mkClo hg hnd' j (hlen'.trans hvs1'.length_eq.symm) hn,
      ← hinv h hH g hg j vs vs' hvs1 hvs1' he.2, ha])

end Typing

end Inox.Joined
