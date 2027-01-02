/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackPreds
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

/-!
# Printed equations read back

`eqCheckP` (`Inox/Source.lean`) reads the body of the function or predicate of an equation back
from its source (`bodyOf`), with the hints of the equation and, as the calls of the functions of no
parameters, the constants of the body that are neither parameters nor captured variables
(`globalsOf`). This file proves the converse: it accepts each equation that Inox prints of a
function or of a predicate of the fragment (`eqCheckP_of`).

The reader's calls differ from those of `ReadsBack`, which has all the functions of `S`
(`eqHints`). The two read the printed body alike (`bodyOf_eq`): `backG` reads a term alike with
hints that agree on all but the calls, and with calls that agree on its constants (`backG_congr`),
and the constants of a printed body are its parameters, at the sorts of their types, and functions
(`consts_trM`), on which both agree (`sameCalls_globals`). The round trip of `ReadBack.lean`
(`readBack`) then gives `eqCheck` (`eqCheck_of`), that of `ReadBackProps.lean` (`pinferReads`)
`peqCheck` (`peqCheck_of`), and the preservation of `safeB` by the read-back (`safeB_reads` of
`ReadBackSafe.lean`) `safeCheck`.

What Inox prints is stated as premises: `PrintsEq` (the parameters and the two equations of the
function, the signature that the reader reads of it, and captured variables named after no
function), `PrintedBody` (a printable body of the fragment of the kind of the result, or a
printable proposition of a predicate), and `ReadsBack` for the hints of the equation.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

variable [FunTyping] [FunCodes]

/-! ## The constants of printed terms -/

theorem consts_apply_sub {f a : SmtTerm} {p : native_String × SmtType}
    (h : p ∈ consts (.Apply f a)) : p ∈ consts f ∨ p ∈ consts a := by
  cases f <;> simp_all [consts] <;> tauto

theorem consts_spine {p : native_String × SmtType} :
    ∀ {h : SmtTerm} {ts : List SmtTerm}, p ∈ consts (spine h ts) → p ∈ consts h ∨ ∃ t ∈ ts, p ∈ consts t
  | _, [], hp => .inl hp
  | h, a :: as, hp => by
    rcases consts_spine (h := .Apply h a) (ts := as) hp with hp | ⟨t, ht, hp⟩
    · rcases consts_apply_sub hp with hp | hp
      · exact .inl hp
      · exact .inr ⟨a, by simp, hp⟩
    · exact .inr ⟨t, by simp [ht], hp⟩

theorem consts_andT {p : native_String × SmtType} :
    ∀ {ts : List SmtTerm}, p ∈ consts (andT ts) → ∃ t ∈ ts, p ∈ consts t
  | [], hp => by simp [andT, consts] at hp
  | t :: ts, hp => by
    simp only [andT, consts, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨t, by simp, hp⟩
    · obtain ⟨t', ht', hp⟩ := consts_andT hp
      exact ⟨t', by simp [ht'], hp⟩

theorem consts_orT {p : native_String × SmtType} :
    ∀ {ts : List SmtTerm}, p ∈ consts (orT ts) → ∃ t ∈ ts, p ∈ consts t
  | [], hp => by simp [orT, consts] at hp
  | t :: ts, hp => by
    simp only [orT, consts, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨t, by simp, hp⟩
    · obtain ⟨t', ht', hp⟩ := consts_orT hp
      exact ⟨t', by simp [ht'], hp⟩

theorem consts_exs (t : SmtTerm) : ∀ ks : List (native_String × SmtType), consts (exs ks t) = consts t
  | [] => rfl
  | (_, _) :: ks => by simp only [exs, consts, consts_exs t ks]

theorem substSmt_not_uconst (σ : List (native_String × SmtType × SmtTerm)) {f : SmtTerm}
    (h : ∀ s T, f ≠ .UConst s T) : ∀ s T, substSmt σ f ≠ .UConst s T := by
  intro s T
  cases f
  case UConst a b => exact (h a b rfl).elim
  all_goals simp [substSmt]

/-- The constants of a term after a substitution: those of the term that it doesn't substitute,
and those of the terms that it substitutes. -/
theorem consts_substSmt (σ : List (native_String × SmtType × SmtTerm)) {p : native_String × SmtType} :
    ∀ (n : Nat) (t : SmtTerm), sizeOf t < n → p ∈ consts (substSmt σ t) →
      (p ∈ consts t ∧ σ.find? (fun e => e.1 == p.1 && e.2.1 == p.2) = none) ∨
        ∃ e ∈ σ, p ∈ consts e.2.2
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn => by
    have ih : ∀ t', sizeOf t' < sizeOf t → p ∈ consts (substSmt σ t') →
        (p ∈ consts t' ∧ σ.find? (fun e => e.1 == p.1 && e.2.1 == p.2) = none) ∨
          ∃ e ∈ σ, p ∈ consts e.2.2 := fun t' h => consts_substSmt σ n t' (by omega)
    cases t
    case UConst s T =>
      intro hp
      simp only [substSmt, substConst] at hp
      split at hp
      · rename_i e he
        exact .inr ⟨e, List.mem_of_find?_eq_some he, hp⟩
      · rename_i he
        simp only [consts, List.mem_singleton] at hp
        subst hp
        exact .inl ⟨by simp [consts], he⟩
    case Apply f a =>
      intro hp
      by_cases hf : ∃ s T, f = .UConst s T
      · obtain ⟨s, T, rfl⟩ := hf
        simp only [substSmt, substConst] at hp
        split at hp
        · rename_i e he
          rcases consts_apply_sub hp with hp | hp
          · exact .inr ⟨e, List.mem_of_find?_eq_some he, hp⟩
          · rcases ih a (by first | (simp; done) | (simp; omega)) hp with ⟨h1, h2⟩ | h
            · exact .inl ⟨by simpa [consts] using h1, h2⟩
            · exact .inr h
        · simp only [consts] at hp
          rcases ih a (by first | (simp; done) | (simp; omega)) hp with ⟨h1, h2⟩ | h
          · exact .inl ⟨by simpa [consts] using h1, h2⟩
          · exact .inr h
      · have hf' : ∀ s T, f ≠ .UConst s T := fun s T h => hf ⟨s, T, h⟩
        simp only [substSmt] at hp
        rw [consts_apply (substSmt_not_uconst σ hf'), List.mem_append] at hp
        rw [consts_apply hf', List.mem_append]
        rcases hp with hp | hp
        · rcases ih f (by first | (simp; done) | (simp; omega)) hp with ⟨h1, h2⟩ | h
          · exact .inl ⟨.inl h1, h2⟩
          · exact .inr h
        · rcases ih a (by first | (simp; done) | (simp; omega)) hp with ⟨h1, h2⟩ | h
          · exact .inl ⟨.inr h1, h2⟩
          · exact .inr h
    all_goals
      try simp only [substSmt, consts, List.mem_append, or_imp, List.not_mem_nil, false_imp_iff,
        true_and, and_true]
    all_goals
      (repeat' apply And.intro) <;>
      first
        | trivial
        | (intro hp'
           rcases ih _ (by first | (simp; done) | (simp; omega)) hp' with ⟨h1, h2⟩ | h
           · exact .inl ⟨by simp [h1], h2⟩
           · exact .inr h)

/-- The constant `p` of a printed term is a variable of `Γ`, at the sort of its type, or a
function of `S`. -/
def ConstOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (p : native_String × SmtType) :
    Prop :=
  (∃ x T, Γ.lookup x = some T ∧ p = (nm x, trT D T)) ∨ ∃ f s, findSig S f = some s ∧ p.1 = nm f

theorem find?_none_of_mem {α : Type} {f : α → Bool} {l : List α} {a : α}
    (h : l.find? f = none) (ha : a ∈ l) : f a = false := by
  have := List.find?_eq_none.mp h a ha
  simpa using this

theorem mem_ptys_of {D : List Data} {qs : List (Id × Ty)} {x : Id} {T : Ty} (h : (x, T) ∈ qs) :
    (nm x, trT D T) ∈ ptys D qs := by
  simp only [ptys, List.mem_map]
  exact ⟨(x, T), h, rfl⟩

theorem findSig_of_mem {S : List Sig} {g : Sig} (hg : g ∈ S) : ∃ sg, findSig S g.name = some sg := by
  cases h : findSig S g.name with
  | some sg => exact ⟨sg, rfl⟩
  | none =>
    have := List.find?_eq_none.mp h g hg
    simp at this

/-- **The constants of printed terms.** The constants of the term that Inox prints of an expression,
other than the functions that it applies, are its variables, at the sorts of their types, and
functions. -/
theorem consts_trM {D : List Data} {S : List Sig} :
    ∀ (n : Nat) (e : Expr) (Γ : List (Id × Ty)), sizeOf e < n →
      ∀ p ∈ consts (trM D S Γ e), ConstOf D S Γ p
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, Γ, hn, p, hp => by
    have ih : ∀ e' Γ', sizeOf e' < sizeOf e → p ∈ consts (trM D S Γ' e') → ConstOf D S Γ' p :=
      fun e' Γ' h hp => consts_trM n e' Γ' (by omega) p hp
    have ihs : ∀ es : List Expr, (∀ e' ∈ es, sizeOf e' < sizeOf e) → ∀ t ∈ trsM D S Γ es,
        p ∈ consts t → ConstOf D S Γ p := by
      intro es hes t ht hpt
      rw [trsM_eq, List.mem_map] at ht
      obtain ⟨e', he', rfl⟩ := ht
      exact ih e' Γ (hes e' he') hpt
    have fn : ∀ f, (∃ s, findSig S f = some s) → ConstOf D S Γ (nm f, p.2) := by
      rintro f ⟨s, hs⟩
      exact .inr ⟨f, s, hs, rfl⟩
    cases e
    case Variable x =>
      simp only [trM] at hp
      split at hp
      · rename_i T hT
        simp only [consts, List.mem_singleton] at hp
        exact .inl ⟨x, T, hT, hp⟩
      · simp [consts] at hp
    case FunctionInvocation f tps args =>
      simp only [trM] at hp
      split at hp
      · rename_i s hs
        rcases consts_spine hp with hp | ⟨t, ht, hp⟩
        · simp only [consts, List.mem_singleton] at hp
          subst hp
          exact fn f ⟨s, hs⟩
        · exact ihs args (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
      · simp [consts] at hp
    case Application f args =>
      simp only [trM] at hp
      split at hp
      · split at hp
        · rename_i sg hsg
          rcases consts_spine hp with hp | ⟨t, ht, hp⟩
          · simp only [consts, List.mem_singleton] at hp
            subst hp
            exact fn _ (findSig_of_mem (findApp_spec hsg).1)
          · rcases List.mem_cons.mp ht with rfl | ht
            · exact ih f Γ (by size_tac) hp
            · exact ihs args (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
        · simp [consts] at hp
      · simp [consts] at hp
    case ADT c tps args =>
      simp only [trM] at hp
      split at hp
      · rcases consts_spine hp with hp | ⟨t, ht, hp⟩
        · simp [consts] at hp
        · exact ihs args (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
      · simp [consts] at hp
    case Tuple es =>
      simp only [trM] at hp
      split at hp
      · rcases consts_spine hp with hp | ⟨t, ht, hp⟩
        · simp [consts] at hp
        · exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
      · simp [consts] at hp
    case FiniteSet es A =>
      simp only [trM] at hp
      split at hp
      · simp [consts] at hp
      · rename_i t ht
        simp only [consts] at hp
        exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t
          (by rw [ht]; simp) hp
      · simp [consts] at hp
    case And es =>
      simp only [trM] at hp
      obtain ⟨t, ht, hp⟩ := consts_andT hp
      exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
    case Or es =>
      simp only [trM] at hp
      obtain ⟨t, ht, hp⟩ := consts_orT hp
      exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
    case PropAnd es =>
      simp only [trM] at hp
      obtain ⟨t, ht, hp⟩ := consts_andT hp
      exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
    case PropOr es =>
      simp only [trM] at hp
      obtain ⟨t, ht, hp⟩ := consts_orT hp
      exact ihs es (fun e' he' => by have := List.sizeOf_lt_of_mem he'; simp; omega) t ht hp
    case Let x v b =>
      have key : ∀ w : SmtTerm, p ∈ consts (trM D S ((x, tyE D S Γ v) :: Γ) b) →
          [(nm x, trT D (tyE D S Γ v), w)].find? (fun e => e.1 == p.1 && e.2.1 == p.2) = none →
          ConstOf D S Γ p := by
        intro w hp hf
        rcases ih b _ (by size_tac) hp with ⟨y, T, hy, rfl⟩ | h
        · simp only [List.lookup] at hy
          split at hy
          · rename_i hyx
            simp only [beq_iff_eq] at hyx
            simp only [Option.some.injEq] at hy
            subst hyx hy
            simp at hf
          · exact .inl ⟨y, T, hy, rfl⟩
        · exact .inr h
      simp only [trM] at hp
      split at hp
      · rcases consts_substSmt _ _ _ (Nat.lt_succ_self _) hp with ⟨hp, hf⟩ | ⟨σe, hσ, hp⟩
        · simp only [markB, consts, List.mem_append, List.mem_singleton, List.not_mem_nil,
            or_false, or_self] at hp
          obtain hp | hp : p = (nm x, trT D (tyE D S Γ v)) ∨
              p ∈ consts (trM D S ((x, tyE D S Γ v) :: Γ) b) := by tauto
          · rw [hp] at hf
            simp at hf
          · exact key _ hp hf
        · simp only [List.mem_singleton] at hσ
          subst hσ
          exact ih v Γ (by size_tac) (by simpa [markV, consts] using hp)
      · rcases consts_substSmt _ _ _ (Nat.lt_succ_self _) hp with ⟨hp, hf⟩ | ⟨σe, hσ, hp⟩
        · exact key _ hp hf
        · simp only [List.mem_singleton] at hσ
          subst hσ
          exact ih v Γ (by size_tac) hp
    case Forall ps b =>
      simp only [trM, consts, consts_exs] at hp
      rcases consts_substSmt _ _ _ (Nat.lt_succ_self _) hp with ⟨hp, hf⟩ | ⟨σe, hσ, hp⟩
      · rcases ih b _ (by size_tac) hp with ⟨y, T, hy, rfl⟩ | h
        · rcases lookup_append_cases hy with hy | hy
          · have hm : (nm y, trT D T, SmtTerm.Var (nm y) (trT D T)) ∈
                boundSubst (ptys D (paramPairs ps)) := by
              simp only [boundSubst, List.mem_map]
              exact ⟨_, mem_ptys_of hy, rfl⟩
            have := find?_none_of_mem hf hm
            simp at this
          · exact .inl ⟨y, T, hy, rfl⟩
        · exact .inr h
      · simp only [boundSubst, List.mem_map] at hσ
        obtain ⟨k, -, rfl⟩ := hσ
        simp [consts] at hp
    case FractionLiteral n d =>
      simp only [trM, lit] at hp
      split_ifs at hp <;> simp [consts] at hp
    all_goals
      revert hp
      simp only [trM]
      (repeat' split)
    all_goals
      try simp only [consts, List.mem_append, or_imp, List.not_mem_nil, false_imp_iff, imp_false,
        not_false_eq_true, List.mem_singleton]
    all_goals
      (repeat' apply And.intro) <;> first
        | exact ih _ _ (by size_tac)
        | trivial

/-! ## The hints and the calls that the reader is given -/

/-- The hints `al` and `al'` agree on all that `backG` reads of them: all but the calls. -/
structure SameHints (al al' : BackHints) : Prop where
  apps : al.apps = al'.apps
  vars : al.vars = al'.vars
  props : al.props = al'.props

theorem SameHints.propE {al al' : BackHints} (h : SameHints al al') : al.propE = al'.propE := by
  funext e
  fun_induction al.propE e <;> simp_all [BackHints.propE, h.props]

theorem SameHints.fnOf {al al' : BackHints} (h : SameHints al al') : al.fnOf = al'.fnOf := by
  funext t
  cases t <;> simp [BackHints.fnOf, h.vars]

theorem SameHints.reSet {al al' : BackHints} (h : SameHints al al') : al.reSet = al'.reSet := by
  funext a e
  simp only [BackHints.reSet, h.fnOf]

theorem assumeOf_congr {al al' : BackHints} (h : SameHints al al') : assumeOf al = assumeOf al' := by
  funext p b
  simp only [assumeOf, h.propE]

theorem assumeEach_congr {al al' : BackHints} (h : SameHints al al') : assumeEach al = assumeEach al' := by
  funext es b
  induction es with
  | nil => rfl
  | cons p ps ih => simp only [assumeEach, assumeOf_congr h, ih, h.propE]

/-- The calls `gl` and `gl'` agree on the constants of `t`. -/
def SameCalls (gl gl' : List native_String) (t : SmtTerm) : Prop :=
  ∀ p ∈ consts t, gl.contains p.1 = gl'.contains p.1

/-- The calls `gl` and `gl'` agree on the constants of the arguments that the head `f` of an
application already has. -/
def ArgCalls (gl gl' : List native_String) (f : SmtTerm) : Prop :=
  SameCalls gl gl' (.Apply f (.Boolean false))

theorem sameCalls_apply {gl gl' : List native_String} {f a : SmtTerm} :
    SameCalls gl gl' (.Apply f a) ↔ ArgCalls gl gl' f ∧ SameCalls gl gl' a := by
  cases f <;> simp [ArgCalls, SameCalls, consts, or_imp, forall_and, and_assoc]

theorem argCalls_apply {gl gl' : List native_String} {f a : SmtTerm} :
    ArgCalls gl gl' (.Apply f a) ↔ ArgCalls gl gl' f ∧ SameCalls gl gl' a := by
  simp only [ArgCalls]
  rw [sameCalls_apply (f := .Apply f a)]
  simp [ArgCalls, SameCalls, consts, sameCalls_apply]
  cases f <;> simp [SameCalls, consts, or_imp, forall_and, and_assoc]

theorem sameCalls_uconst {gl gl' : List native_String} {s : native_String} {T : SmtType} :
    SameCalls gl gl' (.UConst s T) ↔ gl.contains s = gl'.contains s := by
  simp [SameCalls, consts]

/-- **The calls that the reader reads.** `backG` reads a term as it does with hints that agree on
all but the calls and with calls that agree on the constants of the term. -/
theorem backG_congr {tl : List native_String} {al al' : BackHints} {gl gl' : List native_String}
    (h : SameHints al al') :
    ∀ t, SameCalls gl gl' t → backG tl al gl t = backG tl al' gl' t := by
  have hpe := h.propE
  have hfo := h.fnOf
  have hrs := h.reSet
  have ha := h.apps
  refine (backG.mutual_induct tl al gl
    (motive_1 := fun t => SameCalls gl gl' t → backG tl al gl t = backG tl al' gl' t)
    (motive_2 := fun t => ArgCalls gl gl' t →
      backArgsG tl al gl t = backArgsG tl al' gl' t)
    (motive_3 := fun t => SameCalls gl gl' t → backOrG tl al gl t = backOrG tl al' gl' t)
    (motive_4 := fun t => SameCalls gl gl' t → backAndG tl al gl t = backAndG tl al' gl' t)
    (motive_5 := fun t => SameCalls gl gl' t → backExG tl al gl t = backExG tl al' gl' t)
    (motive_6 := fun c b => SameCalls gl gl' c → backLets tl al gl c b = backLets tl al' gl' c b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  all_goals
    intros
    rename_i hc
    try simp only [sameCalls_apply, argCalls_apply] at *
    try simp only [SameCalls, consts, List.forall_mem_append, List.mem_nil_iff, false_imp_iff,
      implies_true, and_true, true_and, List.mem_singleton, forall_eq] at *
    simp only [backG, backArgsG, backAndG, backOrG, backExG, backLets]
  all_goals
    simp only [hpe, hfo, hrs, ha, assumeOf_congr h, assumeEach_congr h] at *
  all_goals
    simp_all only [implies_true, true_implies, forall_const]
  all_goals
    first
      | (simp; done)
      | (split <;> simp_all)


/-! ## The body of a printed equation -/

/-- The hints that the body of the equation `e` is read with (`bodyOf`), with the functions of
`S` as the calls. -/
def eqHints (S : List Sig) (e : Equation) : BackHints :=
  { apps := e.fns.apps.map fun p => idOf p.1
    vars := (fnVars e.tuples e.fns).map fun p => (idOf p.1, p.2)
    calls := S.map fun s => nm s.name
    props := e.props }

/-- What Inox prints of the function or predicate `s` of `S` whose body is `b`, as the equation `e`:
its parameters, the equation of its call and of the translation of its body, the same with the
assumptions of the body marked (`trM`) as the source, and the signature that the reader reads
(`sigOf`), of the name, parameters and result of `s`; the variables that the body captures are
named after no function. -/
structure PrintsEq (D : List Data) (S : List Sig) (e : Equation) (s : Sig) (b : Expr) : Prop where
  mem : s ∈ S
  params : e.params = ptys D s.params
  term : __eo_to_smt e.term = .eq
    (spine (.UConst (nm s.name) (s.toDef D).ty) ((ptys D s.params).map fun q => .UConst q.1 q.2))
    (tr D S s.params b)
  source : ∃ l, __eo_to_smt (e.source.getD e.term) = .eq l (trM D S s.params b)
  name : (sigOf e).name = s.name
  sigParams : (sigOf e).params = s.params
  ret : (sigOf e).ret = s.ret
  locals : ∀ g ∈ S, e.locals.contains g.name = false

theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} :
    a ∈ l.eraseDups ↔ a ∈ l := List.mem_eraseDups

theorem mem_of_lookup_eq {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)}, Γ.lookup x = some T → (x, T) ∈ Γ
  | [], h => by simp at h
  | p :: Γ, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      simp only [beq_iff_eq] at hx
      simp only [Option.some.injEq] at h
      subst hx h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq h)

/-- The calls of the functions of no parameters that the body of a printed equation is read with
(`globalsOf`) are, at each of its constants, the functions of `S`. -/
theorem sameCalls_globals {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}
    (hS : SigOk D S) (hP : PrintsEq D S e s b) {l : SmtTerm}
    (hl : __eo_to_smt (e.source.getD e.term) = .eq l (trM D S s.params b)) :
    SameCalls ((globalsOf e).map Prod.fst) (S.map fun g => nm g.name) (trM D S s.params b) := by
  have hfresh : ∀ x T, s.params.lookup x = some T → ∀ g ∈ S, g.name ≠ x := fun x T hx g hg h =>
    hS.fresh s hP.mem (x, T) (mem_of_lookup_eq hx) g hg h.symm
  have hfn : ∀ c, (S.map fun g => nm g.name).contains c = true ↔ ∃ f sg, findSig S f = some sg ∧ c = nm f := by
    intro c
    simp only [List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨sg, hsg⟩ : ∃ sg, findSig S g.name = some sg := by
        cases h : findSig S g.name with
        | some sg => exact ⟨sg, rfl⟩
        | none =>
          have := List.find?_eq_none.mp h g hg
          simp at this
      exact ⟨g.name, sg, hsg, rfl⟩
    · rintro ⟨f, sg, hsg, rfl⟩
      obtain ⟨hm, hn⟩ := findSig_spec hsg
      exact ⟨sg, hm, by rw [hn]⟩
  have hgl : ∀ c, ((globalsOf e).map Prod.fst).contains c = true ↔
      ∃ q ∈ consts (trM D S s.params b), q.1 = c ∧ e.params.contains q = false ∧
        e.locals.contains (idOf q.1) = false := by
    intro c
    simp only [globalsOf, hl, List.contains_iff_mem, List.mem_map, mem_eraseDups_iff,
      List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨q, ⟨hq, h1, h2⟩, rfl⟩
      exact ⟨q, hq, rfl, h1, h2⟩
    · rintro ⟨q, hq, rfl, h1, h2⟩
      exact ⟨q, ⟨hq, h1, h2⟩, rfl⟩
  intro p hp
  rcases consts_trM _ _ _ (Nat.lt_succ_self _) p hp with ⟨x, T, hx, rfl⟩ | ⟨f, sg, hsg, hpf⟩
  · -- a parameter: no function, and left out of the globals
    have h1 : (S.map fun g => nm g.name).contains (nm x) = false := by
      cases h : (S.map fun g => nm g.name).contains (nm x)
      · rfl
      · obtain ⟨f, sg, hsg, hf⟩ := (hfn _).mp h
        obtain ⟨hm, hn⟩ := findSig_spec hsg
        exact absurd (hn.trans (nm_inj hf).symm) (hfresh x T hx sg hm)
    rw [h1]
    cases h : ((globalsOf e).map Prod.fst).contains (nm x)
    · rfl
    · obtain ⟨q, hq, hq1, hq2, -⟩ := (hgl _).mp h
      rcases consts_trM _ _ _ (Nat.lt_succ_self _) q hq with ⟨y, U, hy, rfl⟩ | ⟨f, sg, hsg, hf⟩
      · have hxy := nm_inj hq1
        subst hxy
        rw [hx] at hy
        cases hy
        rw [hP.params] at hq2
        simp [mem_ptys_of (mem_of_lookup_eq hx)] at hq2
      · obtain ⟨hm, hn⟩ := findSig_spec hsg
        exact absurd (hn.trans (nm_inj (hf.symm.trans hq1))) (hfresh x T hx sg hm)
  · -- a function: one of the globals
    have h1 : (S.map fun g => nm g.name).contains p.1 = true := (hfn _).mpr ⟨f, sg, hsg, hpf⟩
    rw [h1]
    obtain ⟨hm, hn⟩ := findSig_spec hsg
    refine (hgl _).mpr ⟨p, hp, rfl, ?_, ?_⟩
    · cases h : e.params.contains p
      · rfl
      · rw [hP.params] at h
        simp only [List.contains_iff_mem, ptys, List.mem_map] at h
        obtain ⟨⟨y, U⟩, hy, hyp⟩ := h
        have : y = f := nm_inj (by rw [← hpf]; exact (congrArg Prod.fst hyp))
        subst this
        exact absurd hn (hS.fresh s hP.mem (y, U) hy sg hm).symm
    · rw [hpf, idOf_nm, ← hn]
      exact hP.locals sg hm

/-- **The body of a printed equation** reads as the printed body does with the hints of the
equation and the functions of `S` as the calls. -/
theorem bodyOf_eq {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}
    (hS : SigOk D S) (hP : PrintsEq D S e s b) :
    bodyOf e = back e.tuples (eqHints S e) (trM D S s.params b) := by
  obtain ⟨l, hl⟩ := hP.source
  simp only [bodyOf, hl, back]
  exact backG_congr (tl := e.tuples)
    (al := { apps := e.fns.apps.map fun p => idOf p.1
             vars := (fnVars e.tuples e.fns).map fun p => (idOf p.1, p.2)
             props := e.props })
    (al' := eqHints S e) ⟨rfl, rfl, rfl⟩ _ (sameCalls_globals hS hP hl)

/-! ## The checks of printed equations -/

theorem propE_nil_of {al : BackHints} (e : Expr) (h : al.propE e = false) :
    ({} : BackHints).propE e = false := by
  revert h
  fun_induction al.propE e <;> simp_all [BackHints.propE]

theorem sigOf_safe {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}
    (hP : PrintsEq D S e s b) : (sigOf e).safe = e.safe := by
  simp [sigOf, hP.term]

theorem sigOf_prop' {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}
    (hP : PrintsEq D S e s b) : (sigOf e).prop = ({} : BackHints).propE (bodyOf e) := by
  simp [sigOf, hP.term]

/-- The body `b` that Inox prints of the function or predicate of the equation `e`: a value of
the fragment of the kind of the result of the function, or the proposition of the fragment of a
predicate, which calls no predicate, whose equation checks no result and is not marked as never
getting stuck, and which the reader reads as a predicate. -/
inductive PrintedBody (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (e : Equation) (s : Sig) (b : Expr) : Prop where
  | fn {k : K} : Printable tl al D S s.params [] b → infer D S s.params b = some k →
      kind D s.ret = some k → PrintedBody tl al D S e s b
  | pred : PPrintable tl al D S s.params b → pinfer D S false s.params b = true →
      isBoolTy s.ret = true → (sigOf e).prop = true → e.refs.isEmpty = true → e.safe = false →
      PrintedBody tl al D S e s b

theorem toDef_sigOf {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}
    (hP : PrintsEq D S e s b) : (sigOf e).toDef D = s.toDef D := by
  simp [Sig.toDef, hP.name, hP.sigParams, hP.ret]

section Checks

variable {D : List Data} {S : List Sig} {e : Equation} {s : Sig} {b : Expr}

/-- **`eqCheck` accepts the printed equation of a function.** -/
theorem eqCheck_of (hR : ReadsBack e.tuples (eqHints S e) D S s.params) (hP : PrintsEq D S e s b)
    (hp : Printable e.tuples (eqHints S e) D S s.params [] b) {k : K}
    (hk : infer D S s.params b = some k) (hret : kind D s.ret = some k) : eqCheck D S e = true := by
  have hb := bodyOf_eq hR.sig hP
  obtain ⟨hi, ht⟩ := readBack hR hp hk
  have hu : k.unsign = k := kind_unsign s.ret k hret (hR.sigsUnsigned s hP.mem).1
  rw [hu] at hi
  simp only [eqCheck, toDef_sigOf hP, hP.name, hP.sigParams, hP.ret, hb, ht, hi, hret, hP.params, hP.term,
    Option.isSome_some, decide_true, Bool.and_self]

/-- **`peqCheck` accepts the printed equation of a predicate.** -/
theorem peqCheck_of (hR : ReadsBack e.tuples (eqHints S e) D S s.params) (hP : PrintsEq D S e s b)
    (hp : PPrintable e.tuples (eqHints S e) D S s.params b)
    (hf : pinfer D S false s.params b = true) (hbool : isBoolTy s.ret = true) :
    peqCheck D S e = true := by
  have hb := bodyOf_eq hR.sig hP
  obtain ⟨hi, ht⟩ := pinferReads hR hp hf
  simp only [peqCheck, toDef_sigOf hP, hP.name, hP.sigParams, hP.ret, hb, ht, hi, hbool, hP.params, hP.term,
    decide_true, Bool.and_self]

/-- The reading of the printed body of a function reads as no proposition. -/
theorem sigOf_prop_fn (hR : ReadsBack e.tuples (eqHints S e) D S s.params) (hP : PrintsEq D S e s b)
    (hp : Printable e.tuples (eqHints S e) D S s.params [] b) {k : K}
    (hk : infer D S s.params b = some k) : (sigOf e).prop = false := by
  rw [sigOf_prop' hP, bodyOf_eq hR.sig hP]
  exact propE_nil_of _ (readsAsTop hR hp hk).2.2.1

/-- **`eqCheckP` accepts the printed equation of a function or of a predicate**, where the calls
of a function marked as never getting stuck check no result, or it is bare, and its body can't get
stuck. -/
theorem eqCheckP_of (hR : ReadsBack e.tuples (eqHints S e) D S s.params) (hP : PrintsEq D S e s b)
    (hB : PrintedBody e.tuples (eqHints S e) D S e s b)
    (hsafe : e.safe = true → (e.refs.isEmpty || e.bare) = true ∧ safeB D S s.params b = true) :
    eqCheckP D S e = true := by
  have hb := bodyOf_eq hR.sig hP
  cases hB with
  | fn hp hk hret =>
    have hprop := sigOf_prop_fn hR hP hp hk
    have hc := eqCheck_of hR hP hp hk hret
    simp only [eqCheckP, hprop, hc, Bool.false_eq_true, ite_false, Bool.true_and]
    simp only [safeCheck, sigOf_safe hP, hprop, hP.sigParams, hb, Bool.not_false, Bool.true_and]
    cases hs : e.safe
    · rfl
    · obtain ⟨h1, h2⟩ := hsafe hs
      simp [h1, safeB_reads hR hp hk h2]
  | pred hp hf hbool hprop hrefs hns =>
    have hc := peqCheck_of hR hP hp hf hbool
    simp [eqCheckP, hprop, hc, hrefs, safeCheck, sigOf_safe hP, hns]

end Checks

end Inox.Bridge
