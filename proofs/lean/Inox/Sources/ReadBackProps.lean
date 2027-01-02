/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBack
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
# Printed propositions read back

`sourceCheck` and `predsCheckP` read the propositions of the query back from their terms
(`back`) and check them with `pinferF`. This file proves the converse for the propositions that
Inox prints (`PPrintable`): a proposition `e` of the fragment where the facts `Φ` hold reads back
from the term that Inox prints of it (`trM`) as a proposition of the fragment where the facts `Φ'`
of the reading hold, of the same translation (`propReadsQ`, and `pinferReadsQ` without facts):

    pinferF pc Φ e → FactsRead Φ Φ' → pinferF pc Φ' (back (trM e)) ∧ tr (back (trM e)) = tr e

The facts `Φ'` are the readings of the facts `Φ` (`FactsRead`): each fact is a printed Boolean of
the fragment whose reading is a fact of `Φ'` of the same value. The facts of a proposition read as
facts of its reading (`factsRead_bool`, `factsRead_prop`), because the reading of a printed Boolean
has the head of the Boolean where `boolFacts` and `propFacts` look at it (`rd_and_inv`,
`rd_call_inv`, ...).

What Inox prints is `PPrintable`: its Booleans are printable (`Printable`), its predicate calls
are of predicates that the hints name, the conditions of its assumptions are propositions or
quantifiers of the fragment (`PCond`), and its quantifiers read back (`PrintableQ`, with
`forallReads`). The round trip here (`propReadsQ`, `pinferReadsQ`) takes as a premise that the
bodies of the printed quantifiers can't get stuck where the facts of the reading hold if they can't
where the facts of the proposition hold (`QuantsSafe`, on `fsafeFB`), which `quantSafe` of
`Inox/Sources/ReadBackSafe.lean` proves; `propReads` and `pinferReads` of
`Inox/Sources/ReadBackPreds.lean` are the round trip without it.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

variable [FunTyping] [FunCodes]

section Heads
variable (tl : List native_String) (al : BackHints) (gl : List native_String)

theorem assumeOf_cases (p b : Expr) :
    (∃ x y, assumeOf al p b = .PropAssume x y) ∨ ∃ x y, assumeOf al p b = .Assume x y := by
  unfold assumeOf
  split
  · exact .inl ⟨_, _, rfl⟩
  · split_ifs
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩

theorem assumeEach_cases {es : List Expr} (hes : es ≠ []) (b : Expr) :
    ∃ x y, assumeEach al es b = .PropAssume x y := by
  cases es with
  | nil => exact absurd rfl hes
  | cons p ps =>
    unfold assumeEach
    split <;> exact ⟨_, _, rfl⟩

theorem any_ne_nil {α} {f : α → Bool} {es : List α} (h : es.any f = true) : es ≠ [] := by
  rintro rfl; simp at h

set_option hygiene false in
/-- The readings that are not of the head of a given constructor: all but those of the terms of the
given head and of the bodies of `let`s. -/
macro "inv_tac" : tactic => `(tactic| (
  unfold backG at h
  split at h
  all_goals first
    | (cases h; done)
    | exact .inl ⟨_, _, rfl⟩
    | exact .inr ⟨_, _, _, rfl⟩
    | exact .inl ⟨_, _, _, rfl⟩
    | exact .inr (.inl ⟨_, _, rfl⟩)
    | exact .inr (.inr ⟨_, _, _, rfl⟩)
    | skip
  all_goals exfalso
  all_goals first
    | (dsimp only at h; split_ifs at h <;> cases h; done)
    | (revert h; split
       all_goals (try split_ifs)
       all_goals first
         | (intro h; cases h; done)
         | (rcases assumeEach_cases al (any_ne_nil (by assumption)) _ with ⟨_, _, he⟩
            rw [he]; intro h; cases h; done)
         | (rcases assumeOf_cases al _ _ with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he] <;>
            intro h <;> cases h; done)
         | (intro h; split at h <;> cases h; done))))

theorem backG_and_inv {t : SmtTerm} {es : List Expr} (h : backG tl al gl t = .And es) :
    (∃ a r, t = .and a r) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_or_inv {t : SmtTerm} {es : List Expr} (h : backG tl al gl t = .Or es) :
    (∃ a r, t = .or a r) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_implies_inv {t : SmtTerm} {a b : Expr} (h : backG tl al gl t = .Implies a b) :
    (∃ x y, t = .imp x y) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_call_inv {t : SmtTerm} {f : Id} {tps : List Ty} {args : List Expr}
    (h : backG tl al gl t = .FunctionInvocation f tps args) :
    (∃ s T, t = .UConst s T) ∨ (∃ g a, t = .Apply g a) ∨
      ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_propAssume_inv {t : SmtTerm} {x y : Expr} (h : backG tl al gl t = .PropAssume x y) :
    (∃ c b b', t = .ite (.xor c (.Boolean false)) b b') ∨
      ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

end Heads

section TrHeads
variable {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}

theorem andT_cases (ts : List SmtTerm) : andT ts = .Boolean true ∨ ∃ a r, andT ts = .and a r := by
  cases ts <;> simp [andT]

theorem orT_cases (ts : List SmtTerm) : orT ts = .Boolean false ∨ ∃ a r, orT ts = .or a r := by
  cases ts <;> simp [orT]

theorem spine_eq_nonapp {h t : SmtTerm} {ts : List SmtTerm} (ht : ∀ f a, t ≠ .Apply f a)
    (he : spine h ts = t) : ts = [] ∧ h = t := by
  rcases List.eq_nil_or_concat ts with rfl | ⟨ts', a, rfl⟩
  · exact ⟨rfl, he⟩
  · rw [List.concat_eq_append, spine_append] at he; exact absurd he.symm (ht _ _)

theorem spine_ne_apply {h : SmtTerm} {ts : List SmtTerm} {t : SmtTerm}
    (ht : ∀ f a, t ≠ .Apply f a) (he : spine h ts = t) : h = t := by
  rcases spine_cases h ts with e | ⟨f, a, e⟩
  · rw [← e, he]
  · rw [he] at e; exact absurd e (ht f a)

set_option hygiene false in
/-- The printed terms of a given head: those of the expressions whose translations have it. -/
macro "trinv_tac" : tactic => `(tactic| (
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne_apply (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (left; exact ⟨_, rfl⟩) | (right; left; exact ⟨_, rfl⟩) | (right; right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; right; exact ⟨_, .inl rfl⟩) | (right; right; right; exact ⟨_, .inr rfl⟩)))

theorem trM_and_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .and a r) :
    (∃ es, e = .And es) ∨ (∃ es, e = .PropAnd es) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv_tac

theorem trM_or_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .or a r) :
    (∃ es, e = .Or es) ∨ (∃ es, e = .PropOr es) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv_tac

theorem trM_imp_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .imp a r) :
    (∃ x y, e = .Implies x y) ∨ (∃ x y, e = .PropImplies x y) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne_apply (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (left; exact ⟨_, _, rfl⟩) | (right; left; exact ⟨_, _, rfl⟩)
    | (right; right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; right; exact ⟨_, .inl rfl⟩) | (right; right; right; exact ⟨_, .inr rfl⟩)

theorem trM_xorTrue_inv {e : Expr} {c b b' : SmtTerm}
    (h : trM D S Γ e = .ite (.xor c (.Boolean true)) b b') :
    (∃ c0 a0 b0, (e = .IfExpr c0 a0 b0 ∨ e = .PropIf c0 a0 b0) ∧ trM D S Γ c0 = .xor c (.Boolean true)) ∨
      (∃ x v b, e = .Let x v b) ∨ ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne_apply (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (simp only [SmtTerm.ite.injEq] at h; exact .inl ⟨_, _, _, .inl rfl, h.1⟩)
    | (simp only [SmtTerm.ite.injEq] at h; exact .inl ⟨_, _, _, .inr rfl, h.1⟩)
    | (right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; exact ⟨_, .inl rfl⟩) | (right; right; exact ⟨_, .inr rfl⟩)

set_option hygiene false in
macro "trinv2_tac" : tactic => `(tactic| (
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | skip))

theorem trM_uconst_inv {e : Expr} {s : native_String} {T : SmtType} (h : trM D S Γ e = .UConst s T) :
    (∃ x, e = .Variable x) ∨ (∃ f tps, e = .FunctionInvocation f tps []) ∨
      (∃ x v b, e = .Let x v b) ∨ ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv2_tac
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
    | exact .inr (.inr (.inr ⟨_, .inl rfl⟩))
    | exact .inr (.inr (.inr ⟨_, .inr rfl⟩))
    | skip
  all_goals first
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h; cases hh; done)
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h
       simp only [trsM_eq, List.map_eq_nil_iff] at hn; subst hn; exact .inr (.inl ⟨_, _, rfl⟩))
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h; simp [trsM] at hn)

/-- The expressions whose printed terms may be applications. -/
def callLike : Expr → Bool
  | .FunctionInvocation _ _ _ | .Application _ _ | .ADT _ _ _ | .Tuple _ | .IsConstructor _ _
  | .ADTSelector _ _ | .TupleSelect _ _ | .Let _ _ _ | .BVUnsignedToSigned _
  | .BVSignedToUnsigned _ => true
  | _ => false

/-- The expressions whose printed terms may be marks of assumptions. -/
def markLike : Expr → Bool
  | .Assume _ _ | .PropAssume _ _ | .IfExpr _ _ _ | .PropIf _ _ _ | .Let _ _ _
  | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ => true
  | _ => false

theorem trM_apply_inv {e : Expr} {g a : SmtTerm} (h : trM D S Γ e = .Apply g a) :
    callLike e = true := by
  trinv2_tac
  all_goals first | rfl | (exact absurd (spine_eq_nonapp (fun _ _ => by simp) (h.trans rfl)).2 (by simp))

theorem trM_mark_inv {e : Expr} {c b b' : SmtTerm}
    (h : trM D S Γ e = .ite (.xor c (.Boolean false)) b b') : markLike e = true := by
  trinv2_tac
  all_goals first | rfl | (exact absurd (spine_eq_nonapp (fun _ _ => by simp) h).2 (by simp))

end TrHeads


/-! ## Facts -/

section Facts
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- The expression read back from the term that Inox prints of `e`, outside of quantifiers. -/
abbrev rd (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (e : Expr) : Expr :=
  back tl al (trM D S Γ e)

/-- The facts `Φ'` of the readings are those that the facts `Φ` read as: each fact of `Φ` is a
printed Boolean of the fragment, whose reading is a fact of `Φ'` of the same value. -/
def FactsRead (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (Φ Φ' : List (Expr × Bool)) : Prop :=
  ∀ p ∈ Φ, Printable tl al D S Γ [] p.1 ∧ infer D S Γ p.1 = some .bool ∧
    (rd tl al D S Γ p.1, p.2) ∈ Φ'

theorem FactsRead.nil (Φ' : List (Expr × Bool)) : FactsRead tl al D S Γ [] Φ' :=
  fun _ h => (List.not_mem_nil h).elim

theorem FactsRead.mono {Φ Φ' Ψ' : List (Expr × Bool)} (h : FactsRead tl al D S Γ Φ Φ')
    (hs : Φ' ⊆ Ψ') : FactsRead tl al D S Γ Φ Ψ' :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1, hs (h p hp).2.2⟩

theorem FactsRead.append {Φ Ψ Φ' Ψ' : List (Expr × Bool)} (h1 : FactsRead tl al D S Γ Φ Φ')
    (h2 : FactsRead tl al D S Γ Ψ Ψ') : FactsRead tl al D S Γ (Φ ++ Ψ) (Φ' ++ Ψ') := fun p hp =>
  (List.mem_append.mp hp).elim (fun hp => (h1.mono (List.subset_append_left _ _)) p hp)
    (fun hp => (h2.mono (List.subset_append_right _ _)) p hp)


/-- `readsAs` outside of quantifiers. -/
theorem readsAsTop (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e) {k : K}
    (h : infer D S Γ e = some k) :
    infer D S Γ (rd tl al D S Γ e) = some k.unsign ∧ tr D S Γ (rd tl al D S Γ e) = tr D S Γ e ∧
      al.propE (rd tl al D S Γ e) = false ∧ plainTop (trM D S Γ e) = true ∧
      (k = .real → isNumT (trM D S Γ e) = false) ∧
      __smtx_typeof (trM D S Γ e) = __smtx_typeof (tr D S Γ e) ∧
      noForallTop (rd tl al D S Γ e) = true := by
  have h' := readsAs hR (ReadSubst.nil tl al S) hp h
  simp only [ReadsAs, substSmt_nil] at h'
  exact h'

theorem mem_boolFactsL {p : Expr × Bool} {r : Bool} :
    ∀ {es : List Expr}, p ∈ boolFactsL es r ↔ ∃ e ∈ es, p ∈ boolFacts e r
  | [] => by simp [boolFactsL]
  | e :: es => by simp [boolFactsL, mem_boolFactsL (es := es)]

theorem boolFactsL_map {f : Expr → Expr} {r : Bool} {es : List Expr}
    (h : ∀ e ∈ es, ∀ p ∈ boolFacts e r, p ∈ boolFacts (f e) r) :
    ∀ p ∈ boolFactsL es r, p ∈ boolFactsL (es.map f) r := by
  intro p hp
  obtain ⟨e, he, hp⟩ := mem_boolFactsL.mp hp
  exact mem_boolFactsL.mpr ⟨f e, List.mem_map_of_mem he, h e he p hp⟩

theorem mem_boolFacts_self (x : Expr) (r : Bool) (h1 : ∀ es, x = .And es → r = false)
    (h2 : ∀ es, x = .Or es → r = true) (h3 : ∀ a b, x = .Implies a b → r = true) :
    (x, r) ∈ boolFacts x r := by
  cases x
  case Not a => simp [boolFacts]
  case And es => cases h1 es rfl; simp [boolFacts]
  case Or es => cases h2 es rfl; simp [boolFacts]
  case Implies a b => cases h3 a b rfl; simp [boolFacts]
  all_goals simp [boolFacts]

/-- A printed `let`, which Inox keeps, reads as a `let`. -/
theorem rd_let (hp : Printable tl al D S Γ [] (.Let x v b)) :
    ∃ y v' b', rd tl al D S Γ (.Let x v b) = .Let y v' b' := by
  have hn := hp.node
  simp only [printableNode, Bool.and_eq_true] at hn
  simp only [rd, back, trM, hn.1.1.1.1, ↓reduceIte, substSmt_markB]
  have := backG_let' (tl := tl) (al := al) al.calls [] (nm x) (trM D S Γ v)
    (substSmt [(nm x, trT D (tyE D S Γ v), markV (nm x) (trM D S Γ v))]
      (trM D S ((x, tyE D S Γ v) :: Γ) b))
  rw [substSmt_nil] at this
  exact ⟨_, _, _, this⟩

/-- A printed Boolean reads as a conjunction only where it is one. -/
theorem rd_and_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {es : List Expr} (h : rd tl al D S Γ e = .And es) :
    ∃ es', e = .And es' := by
  rcases backG_and_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_and_inv ht with ⟨es', rfl⟩ | ⟨es', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨es', rfl⟩
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAsTop hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a disjunction only where it is one. -/
theorem rd_or_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {es : List Expr} (h : rd tl al D S Γ e = .Or es) :
    ∃ es', e = .Or es' := by
  rcases backG_or_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_or_inv ht with ⟨es', rfl⟩ | ⟨es', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨es', rfl⟩
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAsTop hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a implication only where it is one. -/
theorem rd_implies_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {x y : Expr} (h : rd tl al D S Γ e = .Implies x y) :
    ∃ x' y', e = .Implies x' y' := by
  rcases backG_implies_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_imp_inv ht with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨x', y', rfl⟩
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAsTop hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

theorem rd_not (hR : ReadsBack tl al D S Γ) {a : Expr} (hp : Printable tl al D S Γ [] (.Not a))
    (hk : infer D S Γ (.Not a) = some .bool) : rd tl al D S Γ (.Not a) = .Not (rd tl al D S Γ a) := by
  have ha : infer D S Γ a = some .bool := by
    simp only [infer] at hk; split at hk <;> simp_all
  obtain ⟨-, -, pa, qa, -⟩ := readsAsTop hR (hp.sub a (by simp [readSubs])) ha
  simp only [rd, back] at pa ⊢
  simp only [trM, backG_not_plain _ qa, pa, Bool.false_eq_true, ↓reduceIte]

theorem rd_implies (hR : ReadsBack tl al D S Γ) {a b : Expr}
    (hp : Printable tl al D S Γ [] (.Implies a b)) (hk : infer D S Γ (.Implies a b) = some .bool) :
    rd tl al D S Γ (.Implies a b) = .Implies (rd tl al D S Γ a) (rd tl al D S Γ b) := by
  have hab : infer D S Γ a = some .bool ∧ infer D S Γ b = some .bool := by
    simp only [infer] at hk; split at hk <;> simp_all
  obtain ⟨-, -, pa, -⟩ := readsAsTop hR (hp.sub a (by simp [readSubs])) hab.1
  obtain ⟨-, -, pb, -⟩ := readsAsTop hR (hp.sub b (by simp [readSubs])) hab.2
  simp only [rd, back] at pa pb ⊢
  simp only [trM, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem inferAll_mem {es : List Expr} (h : inferAll D S Γ es = true) :
    ∀ e ∈ es, infer D S Γ e = some .bool := (inferAll_iff es).mp h

theorem rd_and (hR : ReadsBack tl al D S Γ) {es : List Expr} (hne : es ≠ [])
    (hp : Printable tl al D S Γ [] (.And es)) (hk : infer D S Γ (.And es) = some .bool) :
    rd tl al D S Γ (.And es) = .And (es.map (rd tl al D S Γ)) := by
  have hall : ∀ e ∈ es, infer D S Γ e = some .bool := by
    simp only [infer] at hk; split at hk
    · exact inferAll_mem (by assumption)
    · cases hk
  have hq : ∀ e ∈ es, al.propE (rd tl al D S Γ e) = false := fun e he =>
    (readsAsTop hR (hp.sub e (by simpa [readSubs] using he)) (hall e he)).2.2.1
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have hq' : (backG tl al al.calls (trM D S Γ e) ::
        List.map (backG tl al al.calls ∘ trM D S Γ) es).any al.propE = false := by
      simp only [List.any_cons, List.any_map, Bool.or_eq_false_iff, List.any_eq_false,
        Function.comp, Bool.not_eq_true]
      exact ⟨hq e List.mem_cons_self, fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩
    simp only [rd, back, trM, trsM, andT, backG, backAndG_andT, trsM_eq, List.map_map, hq',
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    rfl

theorem rd_or (hR : ReadsBack tl al D S Γ) {es : List Expr} (hne : es ≠ [])
    (hp : Printable tl al D S Γ [] (.Or es)) (hk : infer D S Γ (.Or es) = some .bool) :
    rd tl al D S Γ (.Or es) = .Or (es.map (rd tl al D S Γ)) := by
  have hall : ∀ e ∈ es, infer D S Γ e = some .bool := by
    simp only [infer] at hk; split at hk
    · exact inferAll_mem (by assumption)
    · cases hk
  have hq : ∀ e ∈ es, al.propE (rd tl al D S Γ e) = false := fun e he =>
    (readsAsTop hR (hp.sub e (by simpa [readSubs] using he)) (hall e he)).2.2.1
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have hq' : (backG tl al al.calls (trM D S Γ e) ::
        List.map (backG tl al al.calls ∘ trM D S Γ) es).any al.propE = false := by
      simp only [List.any_cons, List.any_map, Bool.or_eq_false_iff, List.any_eq_false,
        Function.comp, Bool.not_eq_true]
      exact ⟨hq e List.mem_cons_self, fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩
    simp only [rd, back, trM, trsM, orT, backG, backOrG_orT, trsM_eq, List.map_map, hq',
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    rfl

theorem infer_not_bool {a : Expr} (hk : infer D S Γ (.Not a) = some .bool) :
    infer D S Γ a = some .bool := by
  simp only [infer] at hk; split at hk <;> simp_all

theorem infer_implies_bool {a b : Expr} (hk : infer D S Γ (.Implies a b) = some .bool) :
    infer D S Γ a = some .bool ∧ infer D S Γ b = some .bool := by
  simp only [infer] at hk; split at hk <;> simp_all

theorem infer_and_bool {es : List Expr} (hk : infer D S Γ (.And es) = some .bool) :
    ∀ e ∈ es, infer D S Γ e = some .bool := by
  simp only [infer] at hk; split at hk
  · exact inferAll_mem (by assumption)
  · cases hk

theorem infer_or_bool {es : List Expr} (hk : infer D S Γ (.Or es) = some .bool) :
    ∀ e ∈ es, infer D S Γ e = some .bool := by
  simp only [infer] at hk; split at hk
  · exact inferAll_mem (by assumption)
  · cases hk

/-- The facts of the value `r` of a printed Boolean read as facts of its reading. -/
theorem factsRead_bool (hR : ReadsBack tl al D S Γ) : ∀ (n : Nat) (e : Expr), sizeOf e < n →
    Printable tl al D S Γ [] e → infer D S Γ e = some .bool → ∀ r : Bool,
      FactsRead tl al D S Γ (boolFacts e r) (boolFacts (rd tl al D S Γ e) r)
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hn, hp, hk, r => by
    have self : ∀ x, (x, r) ∈ boolFacts x r → (∀ p ∈ boolFacts e r, p = (e, r)) →
        rd tl al D S Γ e = x → FactsRead tl al D S Γ (boolFacts e r) (boolFacts x r) := by
      intro x hx he hxe p hp'
      rw [he p hp']
      exact ⟨hp, hk, by rw [hxe]; exact hx⟩
    have dflt : (∀ es, e = .And es → r = false) → (∀ es, e = .Or es → r = true) →
        (∀ a b, e = .Implies a b → r = true) → (∀ a, e ≠ .Not a) →
        FactsRead tl al D S Γ (boolFacts e r) (boolFacts (rd tl al D S Γ e) r) := by
      intro h1 h2 h3 h4
      have he : boolFacts e r = [(e, r)] := by
        cases e
        case Not a => exact absurd rfl (h4 a)
        case And es => cases h1 es rfl; simp [boolFacts]
        case Or es => cases h2 es rfl; simp [boolFacts]
        case Implies a b => cases h3 a b rfl; simp [boolFacts]
        all_goals simp [boolFacts]
      refine self _ (mem_boolFacts_self _ r ?_ ?_ ?_) (by simp [he]) rfl
      · intro es h; obtain ⟨es', rfl⟩ := rd_and_inv hR hp hk h; exact h1 es' rfl
      · intro es h; obtain ⟨es', rfl⟩ := rd_or_inv hR hp hk h; exact h2 es' rfl
      · intro a b h; obtain ⟨a', b', rfl⟩ := rd_implies_inv hR hp hk h; exact h3 a' b' rfl
    have ih : ∀ e', sizeOf e' < sizeOf e → Printable tl al D S Γ [] e' →
        infer D S Γ e' = some .bool → ∀ r, FactsRead tl al D S Γ (boolFacts e' r)
          (boolFacts (rd tl al D S Γ e') r) :=
      fun e' he' => factsRead_bool hR n e' (by omega)
    cases e
    case Not a =>
      have ha := infer_not_bool hk
      have iha := ih a (by simp) (hp.sub a (by simp [readSubs])) ha (!r)
      rw [rd_not hR hp hk]
      simp only [boolFacts]
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨hp, hk, by rw [← rd_not hR hp hk]; exact List.mem_cons_self⟩
      · exact (iha.mono (List.subset_cons_self _ _)) p hp'
    case And es =>
      cases r
      · exact dflt (fun _ _ => rfl) (by simp) (by simp) (by simp)
      · by_cases hne : es = []
        · subst hne; simp [boolFacts, boolFactsL]; exact FactsRead.nil _
        rw [rd_and hR hne hp hk]
        simp only [boolFacts]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_boolFactsL.mp hp'
        have hix := ih x (by have := List.sizeOf_lt_of_mem hx; simp; omega)
          (hp.sub x (by simpa [readSubs] using hx)) (infer_and_bool hk x hx) true p hpx
        exact ⟨hix.1, hix.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx, hix.2.2⟩⟩
    case Or es =>
      cases r
      · by_cases hne : es = []
        · subst hne; simp [boolFacts, boolFactsL]; exact FactsRead.nil _
        rw [rd_or hR hne hp hk]
        simp only [boolFacts]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_boolFactsL.mp hp'
        have hix := ih x (by have := List.sizeOf_lt_of_mem hx; simp; omega)
          (hp.sub x (by simpa [readSubs] using hx)) (infer_or_bool hk x hx) false p hpx
        exact ⟨hix.1, hix.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx, hix.2.2⟩⟩
      · exact dflt (by simp) (fun _ _ => rfl) (by simp) (by simp)
    case Implies a b =>
      cases r
      · have hab := infer_implies_bool hk
        rw [rd_implies hR hp hk]
        simp only [boolFacts]
        exact (ih a (by first | (simp; done) | (simp; omega)) (hp.sub a (by simp [readSubs])) hab.1 true).append
          (ih b (by first | (simp; done) | (simp; omega)) (hp.sub b (by simp [readSubs])) hab.2 false)
      · exact dflt (by simp) (by simp) (fun _ _ _ => rfl) (by simp)
    all_goals exact dflt (by simp) (by simp) (by simp) (by simp)

theorem ite_xorTrue_absurd (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {c b b' : SmtTerm}
    (ht : trM D S Γ e = .ite (.xor c (.Boolean true)) b b')
    (hn : ∀ y v b, rd tl al D S Γ e ≠ .Let y v b) : False := by
  rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
  · simp only [infer] at hk
    split at hk
    · rename_i hc0 _ _
      have := (readsAsTop hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
      rw [hc] at this; cases this
    · cases hk
  · simp [infer] at hk
  · obtain ⟨_, _, _, hl⟩ := rd_let hp; exact hn _ _ _ hl
  all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a call only where it is one. -/
theorem rd_call_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {f : Id} {tps : List Ty} {args : List Expr}
    (h : rd tl al D S Γ e = .FunctionInvocation f tps args) :
    ∃ f' tps' args', e = .FunctionInvocation f' tps' args' := by
  rcases backG_call_inv tl al al.calls h with ⟨s, T, ht⟩ | ⟨g, a, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_uconst_inv ht with ⟨x, rfl⟩ | ⟨f', tps', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      cases hx : Γ.lookup x with
      | none => simp [hx] at hk
      | some T =>
        have hc := hR.varNotCall x T hx
        simp only [rd, back, trM, hx, backG, hc, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · exact ⟨_, _, _, rfl⟩
    · first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · have hcl := trM_apply_inv ht
    cases e <;> simp only [callLike, Bool.false_eq_true] at hcl
    case FunctionInvocation => exact ⟨_, _, _, rfl⟩
    case Application fn xs =>
      simp only [rd, back, trM] at h
      split at h
      · split at h
        · rename_i s hs
          rw [backG_spine_app _ _ _ _ _ _ _ (by rw [idOf_nm]; exact hR.apps _ _ s hs)] at h
          cases h
        · simp [backG] at h
      · simp [backG] at h
    case ADT =>
      simp only [rd, back, trM] at h
      split at h
      · rw [backG_spine_ctor] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case Tuple =>
      simp only [rd, back, trM] at h
      split at h
      · rw [backG_spine_ctor] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case IsConstructor =>
      simp only [rd, back, trM] at h
      split at h <;> simp [backG] at h
    case ADTSelector =>
      simp only [rd, back, trM] at h
      split at h
      · simp only [backG] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case TupleSelect =>
      simp only [rd, back, trM] at h
      split at h
      · simp only [backG] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case Let => first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · exact (ite_xorTrue_absurd hR hp hk ht (fun _ _ _ h' => by rw [h'] at h; cases h)).elim

/-- A printed Boolean never reads as an assumption of a proposition. -/
theorem rd_propAssume_absurd (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {x y : Expr} (h : rd tl al D S Γ e = .PropAssume x y) : False := by
  rcases backG_propAssume_inv tl al al.calls h with ⟨c, b, b', ht⟩ | ⟨c, b, b', ht⟩
  · have hcl := trM_mark_inv ht
    cases e <;> simp only [markLike, Bool.false_eq_true] at hcl
    case Assume p q =>
      simp only [infer] at hk
      split at hk
      · rename_i hpb
        obtain ⟨-, -, pp, -, -, -, np⟩ := readsAsTop hR (hp.sub p (by simp [readSubs])) hpb
        obtain ⟨-, -, pq, -⟩ := readsAsTop hR (hp.sub q (by simp [readSubs])) hk
        simp only [rd, back] at pp np pq h
        have hf := forallOf_of_noForallTop np
        simp only [trM, backG_mark _ np pp, assumeOf, hf, pp, pq, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at h
        cases h
      · cases hk
    case IfExpr c0 a0 b0 =>
      simp only [trM, SmtTerm.ite.injEq] at ht
      simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAsTop hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [ht.1] at this; cases this
      · cases hk
    case PropIf => simp [infer] at hk
    case PropAssume => first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    case Let => first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · exact ite_xorTrue_absurd hR hp hk ht (fun _ _ _ h' => by rw [h'] at h; cases h)

theorem propFacts_of {x : Expr} (r : Bool) (h1 : ∀ f tps args, x ≠ .FunctionInvocation f tps args)
    (h2 : ∀ p b, x ≠ .PropAssume p b) (h3 : infer D S Γ x = some .bool) :
    propFacts x r = boolFacts x r := by
  cases x
  case FunctionInvocation f tps args => exact absurd rfl (h1 f tps args)
  case PropAssume p b => exact absurd rfl (h2 p b)
  all_goals first | (simp [infer] at h3; done) | (cases r <;> rfl) | (cases r <;> simp [propFacts])

/-- The facts of the value `r` of a printed Boolean, as a proposition, read as facts of its
reading. -/
theorem factsRead_prop (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) (r : Bool) :
    FactsRead tl al D S Γ (propFacts e r) (propFacts (rd tl al D S Γ e) r) := by
  by_cases hc : ∃ f tps args, e = .FunctionInvocation f tps args
  · obtain ⟨f, tps, args, rfl⟩ := hc
    simp only [propFacts]; exact FactsRead.nil _
  have hnc : ∀ f tps args, e ≠ .FunctionInvocation f tps args := fun f tps args he => hc ⟨_, _, _, he⟩
  have he : propFacts e r = boolFacts e r := by
    refine propFacts_of r hnc (fun p b h => ?_) hk
    subst h; first | (have := hp.node; simp [printableNode] at this; done) | (obtain ⟨_, _, _, hl⟩ := rd_let hp; rw [hl] at h; cases h)
  have hr : propFacts (rd tl al D S Γ e) r = boolFacts (rd tl al D S Γ e) r := by
    refine propFacts_of r (fun f tps args h => ?_) (fun p b h => rd_propAssume_absurd hR hp hk h)
      (readsAsTop hR hp hk).1
    obtain ⟨f', tps', args', rfl⟩ := rd_call_inv hR hp hk h
    exact hnc f' tps' args' rfl
  rw [he, hr]
  exact factsRead_bool hR _ e (Nat.lt_succ_self _) hp hk r

end Facts

/-! ## Propositions -/

section Props
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- `x` reads as a proposition, or is a Boolean of the fragment. -/
def PropOrBool (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (x : Expr) : Prop :=
  al.propE x = true ∨ infer D S Γ x = some .bool

/-- The quantifier that `x` says holds (`forallOf`), if any, is of the fragment. -/
def FC (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (x : Expr) : Prop :=
  ∀ q, forallOf x = some q → formulaCheck D S Γ q = true

/-- `x`, read as the condition of an assumption, is a proposition or a Boolean, whose quantifier,
and those of its conjuncts, are of the fragment. -/
def CondReads (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (x : Expr) : Prop :=
  PropOrBool al D S Γ x ∧ FC D S Γ x ∧
    ∀ es, (x = .And es ∨ x = .PropAnd es) → ∀ y ∈ es, PropOrBool al D S Γ y ∧ FC D S Γ y

theorem pinferF_of_infer {pc : Bool} {Φ : List (Expr × Bool)} {x : Expr}
    (h : infer D S Γ x = some .bool) : pinferF D S pc Φ Γ x = true := by
  cases x
  all_goals first | (simp [infer] at h; done) | skip
  all_goals simp [pinferF, h]

theorem inferForall_of {ps : List Param} {q : Expr} (h : formulaCheck D S Γ (.Forall ps q) = true) :
    inferForall D S Γ (.Forall ps q) = safeB D S (paramPairs ps ++ Γ) q := by
  match ps, h with
  | [], h => simp [formulaCheck, paramPairs] at h
  | [.Param x T], h =>
    simp only [formulaCheck, Bool.and_eq_true] at h
    simp only [inferForall, paramPairs, List.cons_append, List.nil_append, h, Bool.true_and]
  | .Param x T :: p2 :: rest, h =>
    simp only [formulaCheck, Bool.and_eq_true] at h
    simp only [inferForall, h, Bool.true_and]

/-- An assumption of a quantifier of the fragment, or of anything else than a quantifier, has the
kind of its body. -/
theorem infer_propAssume {q c : Expr}
    (hq : ∀ ps b, q = .Forall ps b → formulaCheck D S Γ q = true) :
    infer D S Γ (.PropAssume q c) = infer D S Γ c := by
  simp only [infer]
  cases q
  case Forall ps b =>
    have hf := hq ps b rfl
    rw [inferForall_of hf]
    simp only [trackB, Bool.not_or_self, ↓reduceIte]
  all_goals simp [trackB]

/-- An assumption around a proposition or a Boolean of the fragment. -/
theorem propAssume_ok {pc : Bool} {Φ : List (Expr × Bool)} {q c : Expr}
    (hq : ∀ ps b, q = .Forall ps b → formulaCheck D S Γ q = true)
    (hc : pinferF D S pc Φ Γ c = true) (hb : PropOrBool al D S Γ c) :
    pinferF D S pc Φ Γ (.PropAssume q c) = true ∧ CondReads al D S Γ (.PropAssume q c) ∧
      tr D S Γ (.PropAssume q c) = tr D S Γ c := by
  refine ⟨by simp [pinferF, hc], ⟨?_, ?_, fun es h => by rcases h with h | h <;> cases h⟩, rfl⟩
  · rcases hb with hb | hb
    · exact .inl (by simpa [BackHints.propE] using hb)
    · exact .inr (by rw [infer_propAssume hq, hb])
  · intro x hx
    unfold forallOf at hx
    split at hx
    · rename_i he; cases he
    · rename_i qs q0 he
      simp only [Option.some.injEq] at hx; subst hx
      simp only [Expr.PropAssume.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hq _ _ rfl
    · cases hx

theorem notForall_of_none {p : Expr} (h : forallOf p = none) :
    ∀ ps b, p = .Forall ps b → formulaCheck D S Γ p = true := by
  rintro ps b rfl; simp [forallOf] at h

theorem fc_some {p q : Expr} (hp : FC D S Γ p) (h : forallOf p = some q) :
    ∀ ps b, q = .Forall ps b → formulaCheck D S Γ q = true := fun _ _ _ => hp q h

/-- An assumption of a condition `x` that reads as a proposition or a Boolean. -/
theorem assumeOf_ok {pc : Bool} {Φ : List (Expr × Bool)} {x c : Expr}
    (hx : PropOrBool al D S Γ x) (hfx : FC D S Γ x)
    (hc : pinferF D S pc Φ Γ c = true) (hb : PropOrBool al D S Γ c) :
    pinferF D S pc Φ Γ (assumeOf al x c) = true ∧ CondReads al D S Γ (assumeOf al x c) ∧
      tr D S Γ (assumeOf al x c) = tr D S Γ c := by
  unfold assumeOf
  split
  · rename_i q hq
    exact propAssume_ok (fc_some hfx hq) hc hb
  · rename_i hq
    split_ifs with hpr
    · exact propAssume_ok (notForall_of_none hq) hc hb
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hpr
      have hix : infer D S Γ x = some .bool := hx.resolve_left (by simp [hpr.1])
      have hic : infer D S Γ c = some .bool := hb.resolve_left (by simp [hpr.2])
      have hi : infer D S Γ (.Assume x c) = some .bool := by simp [infer, hix, hic]
      exact ⟨pinferF_of_infer hi, ⟨.inr hi, fun q h => by simp [forallOf] at h,
        fun es h => by rcases h with h | h <;> cases h⟩, rfl⟩

theorem condReads_pb {x : Expr} (h : CondReads al D S Γ x) : PropOrBool al D S Γ x := h.1

theorem foldr_assumeOf_ok {pc : Bool} {Φ : List (Expr × Bool)} {c : Expr}
    (hc : pinferF D S pc Φ Γ c = true) (hb : CondReads al D S Γ c) :
    ∀ {es : List Expr}, (∀ y ∈ es, PropOrBool al D S Γ y ∧ FC D S Γ y) →
      pinferF D S pc Φ Γ (es.foldr (assumeOf al) c) = true ∧
        CondReads al D S Γ (es.foldr (assumeOf al) c) ∧ tr D S Γ (es.foldr (assumeOf al) c) = tr D S Γ c
  | [], _ => ⟨hc, hb, rfl⟩
  | y :: ys, h => by
    obtain ⟨h1, h2, h3⟩ := foldr_assumeOf_ok hc hb (fun z hz => h z (List.mem_cons_of_mem _ hz))
    obtain ⟨g1, g2, g3⟩ := assumeOf_ok (h y List.mem_cons_self).1 (h y List.mem_cons_self).2 h1 h2.1
    exact ⟨g1, g2, g3.trans h3⟩

theorem assumeEach_ok {pc : Bool} {Φ : List (Expr × Bool)} {c : Expr}
    (hc : pinferF D S pc Φ Γ c = true) (hb : CondReads al D S Γ c) :
    ∀ {es : List Expr}, (∀ y ∈ es, PropOrBool al D S Γ y ∧ FC D S Γ y) →
      pinferF D S pc Φ Γ (assumeEach al es c) = true ∧
        CondReads al D S Γ (assumeEach al es c) ∧ tr D S Γ (assumeEach al es c) = tr D S Γ c
  | [], _ => ⟨hc, hb, rfl⟩
  | y :: ys, h => by
    have hy := h y List.mem_cons_self
    have hys : ∀ z ∈ ys, PropOrBool al D S Γ z ∧ FC D S Γ z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    unfold assumeEach
    split
    · rename_i q hq
      obtain ⟨h1, h2, h3⟩ := foldr_assumeOf_ok hc hb hys
      obtain ⟨g1, g2, g3⟩ := propAssume_ok (fc_some hy.2 hq) h1 h2.1
      exact ⟨g1, g2, g3.trans h3⟩
    · rename_i hq
      obtain ⟨h1, h2, h3⟩ := assumeEach_ok hc hb hys
      obtain ⟨g1, g2, g3⟩ := propAssume_ok (notForall_of_none hq) h1 h2.1
      exact ⟨g1, g2, g3.trans h3⟩

theorem propFacts_sub {x : Expr} (h : al.propE x = false) (r : Bool) :
    propFacts x r ⊆ boolFacts x r := by
  cases x
  all_goals first | (simp [BackHints.propE] at h; done) | skip
  case FunctionInvocation => simp [propFacts]
  case PropAssume => simp [propFacts]
  all_goals (cases r <;> simp [propFacts])

theorem mem_propFactsL {p : Expr × Bool} {r : Bool} :
    ∀ {es : List Expr}, p ∈ propFactsL es r ↔ ∃ e ∈ es, p ∈ propFacts e r
  | [] => by simp [propFactsL]
  | e :: es => by simp [propFactsL, mem_propFactsL (es := es)]

/-- The body of the quantifier `∀ ps. q` can't get stuck where the facts of its reading hold, if
it can't where the facts it is read with hold (`fsafeFB`): the premise on the quantifiers of a
proposition that its reading is of the fragment. -/
def QuantSafe (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ps : List Param) (q : Expr) : Prop :=
  ∀ Φ Φ', FactsRead tl al D S Γ Φ Φ' → fsafeFB D S Φ Γ (.Forall ps q) = true →
    fsafeFB D S Φ' Γ (rd tl al D S Γ (.Forall ps q)) = true

/-- `QuantSafe` of each printed quantifier of the fragment (`quantSafe` of
`Inox/Sources/ReadBackSafe.lean`). -/
def QuantsSafe (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Prop :=
  ∀ ps q, PrintableQ tl al D S Γ ps q → formulaCheck D S Γ (.Forall ps q) = true →
    QuantSafe tl al D S Γ ps q

mutual
/-- The proposition `e` is one that Inox prints: its Booleans are printable (`Printable`), its
quantifiers read back (`PrintableQ`, `QuantSafe`), the predicates that it calls are those of the
hints, and the conditions of its assumptions are propositions or quantifiers (`PCond`). -/
inductive PPrintable (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Expr → Prop where
  | bool {e : Expr} : Printable tl al D S Γ [] e → infer D S Γ e = some .bool →
      PPrintable tl al D S Γ e
  | all {ps : List Param} {q : Expr} : PrintableQ tl al D S Γ ps q →
      PPrintable tl al D S Γ (.Forall ps q)
  | and {es : List Expr} : (∀ e ∈ es, PPrintable tl al D S Γ e) → PPrintable tl al D S Γ (.PropAnd es)
  | or {es : List Expr} : (∀ e ∈ es, PPrintable tl al D S Γ e) → PPrintable tl al D S Γ (.PropOr es)
  | not {a : Expr} : PPrintable tl al D S Γ a → PPrintable tl al D S Γ (.PropNot a)
  | implies {a b : Expr} : PPrintable tl al D S Γ a → PPrintable tl al D S Γ b →
      PPrintable tl al D S Γ (.PropImplies a b)
  | equals {a b : Expr} : PPrintable tl al D S Γ a → PPrintable tl al D S Γ b →
      PPrintable tl al D S Γ (.PropEquals a b)
  | ite {c a b : Expr} : PPrintable tl al D S Γ c → PPrintable tl al D S Γ a →
      PPrintable tl al D S Γ b → PPrintable tl al D S Γ (.PropIf c a b)
  | call {f : Id} {args : List Expr} : al.props.contains f = true → al.apps.contains f = false →
      (∀ a ∈ args, Printable tl al D S Γ [] a) → PPrintable tl al D S Γ (.FunctionInvocation f [] args)
  | assume {p b : Expr} : PCond tl al D S Γ p → PPrintable tl al D S Γ b →
      PPrintable tl al D S Γ (.PropAssume p b)

/-- The condition `p` of an assumption that Inox prints: a proposition of the fragment, a
quantifier of the fragment, or a conjunction of them. -/
inductive PCond (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Expr → Prop where
  | prop {p : Expr} : PPrintable tl al D S Γ p → pinferF D S true [] Γ p = true → PCond tl al D S Γ p
  | all {ps : List Param} {q : Expr} : PrintableQ tl al D S Γ ps q →
      formulaCheck D S Γ (.Forall ps q) = true → PCond tl al D S Γ (.Forall ps q)
  | and {es : List Expr} : (∀ e ∈ es, PCond tl al D S Γ e) → PCond tl al D S Γ (.PropAnd es)
end

/-- The proposition read back from the term that Inox prints of `e` is of the fragment where the
facts `Φ'` hold, translates as `e` does, is a condition that assumptions read (`CondReads`), and has
facts that are the readings of those of `e`; the term of `e` is read as its own constructor. -/
def PReads (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (pc : Bool) (Φ' : List (Expr × Bool)) (e : Expr) : Prop :=
  pinferF D S pc Φ' Γ (rd tl al D S Γ e) = true ∧ tr D S Γ (rd tl al D S Γ e) = tr D S Γ e ∧
    CondReads al D S Γ (rd tl al D S Γ e) ∧ plainTop (trM D S Γ e) = true ∧
    ∀ r, FactsRead tl al D S Γ (propFacts e r) (propFacts (rd tl al D S Γ e) r)

/-- `PReads` of the propositions below the size `n`. -/
def PBelow (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (n : Nat) : Prop :=
  ∀ e, sizeOf e < n → PPrintable tl al D S Γ e → ∀ pc Φ Φ', pinferF D S pc Φ Γ e = true →
    FactsRead tl al D S Γ Φ Φ' → PReads tl al D S Γ pc Φ' e

theorem pr_bool (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) (pc : Bool) (Φ' : List (Expr × Bool)) :
    PReads tl al D S Γ pc Φ' e := by
  obtain ⟨i, t, -, q, -, -, nf⟩ := readsAsTop hR hp hk
  have i : infer D S Γ (rd tl al D S Γ e) = some .bool := by simpa [K.unsign] using i
  refine ⟨pinferF_of_infer i, t, ⟨.inr i, ?_, ?_⟩, q, factsRead_prop hR hp hk⟩
  · intro x hx; rw [forallOf_of_noForallTop nf] at hx; cases hx
  · intro es h
    rcases h with h | h
    · rw [h] at nf i
      intro y hy
      refine ⟨.inr (infer_and_bool i y hy), fun x hx => ?_⟩
      simp only [noForallTop, Bool.not_eq_true', List.any_eq_false, isForall,
        Option.isSome_iff_exists, not_exists] at nf
      exact absurd hx (nf y hy x)
    · rw [h] at i; simp [infer] at i

theorem pr_all (hR : ReadsBack tl al D S Γ) {ps : List Param} {q : Expr}
    (hq : PrintableQ tl al D S Γ ps q) (hQ : QuantsSafe tl al D S Γ) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.Forall ps q) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' (.Forall ps q) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  obtain ⟨⟨hfc, hsafe⟩, hnr⟩ := hf
  obtain ⟨ps', q', hrd, -, hfc', htr⟩ := forallReads hR hq hfc
  have hsafe' := hQ ps q hq hfc Φ Φ' hΦ hsafe
  simp only [PReads, rd] at hsafe' ⊢
  rw [hrd] at hsafe' ⊢
  refine ⟨?_, htr, ⟨.inl rfl, ?_, ?_⟩, rfl, fun r => ?_⟩
  · simp only [pinferF, hfc', hsafe', htr, hnr, Bool.and_self]
  · intro x hx; simp only [forallOf, Option.some.injEq] at hx; subst hx; exact hfc'
  · intro es h; rcases h with h | h <;> cases h
  · simp only [propFacts]; exact FactsRead.nil _

theorem condReads_nonAnd {x : Expr} (hb : PropOrBool al D S Γ x) (hf : ∀ q, forallOf x = some q → False)
    (hn : ∀ es, x ≠ .And es ∧ x ≠ .PropAnd es) : CondReads al D S Γ x :=
  ⟨hb, fun q h => (hf q h).elim, fun es h => by
    rcases h with h | h
    · exact absurd h (hn es).1
    · exact absurd h (hn es).2⟩

theorem pr_not (_hR : ReadsBack tl al D S Γ) {a : Expr}
    (ih : PBelow tl al D S Γ (sizeOf (Expr.PropNot a))) (hp : PPrintable tl al D S Γ a) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropNot a) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' (.PropNot a) := by
  simp only [pinferF] at hf
  obtain ⟨f1, t1, c1, q1, r1⟩ := ih a (by simp) hp pc Φ Φ' hf hΦ
  have hrd : rd tl al D S Γ (.PropNot a) =
      if al.propE (rd tl al D S Γ a) then .PropNot (rd tl al D S Γ a) else .Not (rd tl al D S Γ a) := by
    simp only [rd, back, trM, backG_not_plain _ q1]; rfl
  simp only [PReads]; rw [hrd]
  by_cases hpa : al.propE (rd tl al D S Γ a) = true
  · simp only [hpa, ↓reduceIte]
    refine ⟨by simpa [pinferF] using f1, by simp only [tr]; rw [t1],
      condReads_nonAnd (.inl (by simp [BackHints.propE])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩), rfl, fun r => by simpa [propFacts] using r1 (!r)⟩
  · have hpa' : al.propE (rd tl al D S Γ a) = false := by simpa using hpa
    simp only [hpa', Bool.false_eq_true, ↓reduceIte]
    have ia : infer D S Γ (rd tl al D S Γ a) = some .bool := c1.1.resolve_left hpa
    have i : infer D S Γ (.Not (rd tl al D S Γ a)) = some .bool := by simp [infer, ia]
    refine ⟨pinferF_of_infer i, by simp only [tr]; rw [t1],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    have h2 : propFacts (.Not (rd tl al D S Γ a)) r =
        (.Not (rd tl al D S Γ a), r) :: boolFacts (rd tl al D S Γ a) !r := by
      cases r <;> simp [propFacts, boolFacts]
    simp only [propFacts, h2]
    exact (r1 (!r)).mono (fun x hx => List.mem_cons_of_mem _ (propFacts_sub hpa' _ hx))

theorem pr_implies (_hR : ReadsBack tl al D S Γ) {a b : Expr}
    (ih : PBelow tl al D S Γ (sizeOf (Expr.PropImplies a b))) (hpa : PPrintable tl al D S Γ a)
    (hpb : PPrintable tl al D S Γ b) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropImplies a b) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' (.PropImplies a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  obtain ⟨f1, t1, c1, q1, r1⟩ := ih a (by first | (simp; done) | (simp; omega)) hpa pc Φ Φ' hf.1 hΦ
  obtain ⟨f2, t2, c2, q2, r2⟩ := ih b (by first | (simp; done) | (simp; omega)) hpb pc _ _ hf.2 ((r1 true).append hΦ)
  have hrd : rd tl al D S Γ (.PropImplies a b) =
      if al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b) then
        .PropImplies (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .Implies (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG]; rfl
  simp only [PReads]; rw [hrd]
  by_cases hp : (al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b)) = true
  · simp only [hp, ↓reduceIte]
    refine ⟨by simp [pinferF, f1, f2], by simp only [tr]; rw [t1, t2],
      condReads_nonAnd (.inl (by simp [BackHints.propE])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩), rfl, fun r => ?_⟩
    cases r
    · simp only [propFacts]; exact (r1 true).append (r2 false)
    · simp only [propFacts]; exact FactsRead.nil _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
    simp only [hp.1, hp.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have ia : infer D S Γ (rd tl al D S Γ a) = some .bool := c1.1.resolve_left (by simp [hp.1])
    have ib : infer D S Γ (rd tl al D S Γ b) = some .bool := c2.1.resolve_left (by simp [hp.2])
    have i : infer D S Γ (.Implies (rd tl al D S Γ a) (rd tl al D S Γ b)) = some .bool := by
      simp [infer, ia, ib]
    refine ⟨pinferF_of_infer i, by simp only [tr]; rw [t1, t2],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    cases r
    · have h2 : propFacts (.Implies (rd tl al D S Γ a) (rd tl al D S Γ b)) false =
          boolFacts (rd tl al D S Γ a) true ++ boolFacts (rd tl al D S Γ b) false := by
        simp [propFacts, boolFacts]
      simp only [propFacts, h2]
      exact ((r1 true).mono (propFacts_sub hp.1 _)).append ((r2 false).mono (propFacts_sub hp.2 _))
    · simp only [propFacts]; exact FactsRead.nil _

theorem pr_equals (_hR : ReadsBack tl al D S Γ) {a b : Expr}
    (ih : PBelow tl al D S Γ (sizeOf (Expr.PropEquals a b))) (hpa : PPrintable tl al D S Γ a)
    (hpb : PPrintable tl al D S Γ b) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropEquals a b) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' (.PropEquals a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  obtain ⟨f1, t1, c1, q1, r1⟩ := ih a (by first | (simp; done) | (simp; omega)) hpa pc Φ Φ' hf.1 hΦ
  obtain ⟨f2, t2, c2, q2, r2⟩ := ih b (by first | (simp; done) | (simp; omega)) hpb pc Φ Φ' hf.2 hΦ
  have hrd : rd tl al D S Γ (.PropEquals a b) =
      if al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b) then
        .PropEquals (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .Equals (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG]; rfl
  simp only [PReads]; rw [hrd]
  by_cases hp : (al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b)) = true
  · simp only [hp, ↓reduceIte]
    refine ⟨by simp [pinferF, f1, f2], by simp only [tr]; rw [t1, t2],
      condReads_nonAnd (.inl (by simp [BackHints.propE])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩), rfl, fun r => ?_⟩
    simp only [propFacts]; exact FactsRead.nil _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
    simp only [hp.1, hp.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have ia : infer D S Γ (rd tl al D S Γ a) = some .bool := c1.1.resolve_left (by simp [hp.1])
    have ib : infer D S Γ (rd tl al D S Γ b) = some .bool := c2.1.resolve_left (by simp [hp.2])
    have i : infer D S Γ (.Equals (rd tl al D S Γ a) (rd tl al D S Γ b)) = some .bool := by
      simp [infer, ia, ib, K.isFoD]
    refine ⟨pinferF_of_infer i, by simp only [tr]; rw [t1, t2],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    simp only [propFacts]; exact FactsRead.nil _

theorem pr_ite (_hR : ReadsBack tl al D S Γ) {c a b : Expr}
    (ih : PBelow tl al D S Γ (sizeOf (Expr.PropIf c a b))) (hpc : PPrintable tl al D S Γ c)
    (hpa : PPrintable tl al D S Γ a) (hpb : PPrintable tl al D S Γ b) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropIf c a b) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' (.PropIf c a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  obtain ⟨⟨hfc, hfa⟩, hfb⟩ := hf
  obtain ⟨f0, t0, c0, q0, r0⟩ := ih c (by first | (simp; done) | (simp; omega)) hpc pc Φ Φ' hfc hΦ
  obtain ⟨f1, t1, c1, q1, r1⟩ := ih a (by first | (simp; done) | (simp; omega)) hpa pc _ _ hfa ((r0 true).append hΦ)
  obtain ⟨f2, t2, c2, q2, r2⟩ := ih b (by first | (simp; done) | (simp; omega)) hpb pc _ _ hfb ((r0 false).append hΦ)
  have hrd : rd tl al D S Γ (.PropIf c a b) =
      if al.propE (rd tl al D S Γ c) || al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b)
      then .PropIf (rd tl al D S Γ c) (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .IfExpr (rd tl al D S Γ c) (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG_ite_plain _ q0]; rfl
  simp only [PReads]; rw [hrd]
  by_cases hp : (al.propE (rd tl al D S Γ c) || al.propE (rd tl al D S Γ a) ||
      al.propE (rd tl al D S Γ b)) = true
  · simp only [hp, ↓reduceIte]
    refine ⟨by simp [pinferF, f0, f1, f2], by simp only [tr]; rw [t0, t1, t2],
      condReads_nonAnd (.inl (by simp [BackHints.propE])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩), rfl, fun r => ?_⟩
    simp only [propFacts]; exact FactsRead.nil _
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
    simp only [hp.1.1, hp.1.2, hp.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have ic : infer D S Γ (rd tl al D S Γ c) = some .bool := c0.1.resolve_left (by simp [hp.1.1])
    have ia : infer D S Γ (rd tl al D S Γ a) = some .bool := c1.1.resolve_left (by simp [hp.1.2])
    have ib : infer D S Γ (rd tl al D S Γ b) = some .bool := c2.1.resolve_left (by simp [hp.2])
    have i : infer D S Γ (.IfExpr (rd tl al D S Γ c) (rd tl al D S Γ a) (rd tl al D S Γ b)) =
        some .bool := by
      simp [infer, ia, ib, ic]
    refine ⟨pinferF_of_infer i, by simp only [tr]; rw [t0, t1, t2],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    simp only [propFacts]; exact FactsRead.nil _

/-- The propositions of a conjunction or a disjunction, each read where those before it have the
truth `r`. -/
theorem pr_seq {n : Nat} (ih : PBelow tl al D S Γ n) {pc r : Bool} :
    ∀ {es : List Expr} {Φ Φ' : List (Expr × Bool)}, (∀ e ∈ es, sizeOf e < n ∧ PPrintable tl al D S Γ e) →
      pinferSeq D S pc r Φ Γ es = true → FactsRead tl al D S Γ Φ Φ' →
      pinferSeq D S pc r Φ' Γ (es.map (rd tl al D S Γ)) = true ∧
        ∀ e ∈ es, tr D S Γ (rd tl al D S Γ e) = tr D S Γ e ∧ CondReads al D S Γ (rd tl al D S Γ e) ∧
          plainTop (trM D S Γ e) = true ∧
          ∀ r, FactsRead tl al D S Γ (propFacts e r) (propFacts (rd tl al D S Γ e) r)
  | [], _, _, _, _, _ => ⟨rfl, by simp⟩
  | e :: es, Φ, Φ', h, hs, hΦ => by
    simp only [pinferSeq, Bool.and_eq_true] at hs
    obtain ⟨f1, t1, c1, q1, r1⟩ :=
      ih e (h e List.mem_cons_self).1 (h e List.mem_cons_self).2 pc Φ Φ' hs.1 hΦ
    obtain ⟨g1, g2⟩ := pr_seq ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hs.2 ((r1 r).append hΦ)
    refine ⟨by simp only [List.map_cons, pinferSeq, f1, g1, Bool.and_self], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨t1, c1, q1, r1⟩
    · exact g2 x hx

theorem rd_propAnd {es : List Expr} (hne : es ≠ []) :
    rd tl al D S Γ (.PropAnd es) =
      if (es.map (rd tl al D S Γ)).any al.propE then .PropAnd (es.map (rd tl al D S Γ))
      else .And (es.map (rd tl al D S Γ)) := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    simp only [rd, back, trM, trsM, andT, backG, backAndG_andT, trsM_eq, List.map_map, List.map_cons]
    rfl

theorem rd_propOr {es : List Expr} (hne : es ≠ []) :
    rd tl al D S Γ (.PropOr es) =
      if (es.map (rd tl al D S Γ)).any al.propE then .PropOr (es.map (rd tl al D S Γ))
      else .Or (es.map (rd tl al D S Γ)) := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    simp only [rd, back, trM, trsM, orT, backG, backOrG_orT, trsM_eq, List.map_map, List.map_cons]
    rfl

theorem pr_and {es : List Expr} (ih : PBelow tl al D S Γ (sizeOf (Expr.PropAnd es)))
    (hp : ∀ e ∈ es, PPrintable tl al D S Γ e) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropAnd es) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    PReads tl al D S Γ pc Φ' (.PropAnd es) := by
  simp only [pinferF] at hf
  obtain ⟨g1, g2⟩ := pr_seq ih (fun e he => ⟨by have := List.sizeOf_lt_of_mem he; simp; omega,
    hp e he⟩) hf hΦ
  by_cases hne : es = []
  · subst hne
    have hrd : rd tl al D S Γ (.PropAnd []) = .BooleanLiteral true := by
      simp [rd, back, trM, trsM, andT, backG]
    simp only [PReads]; rw [hrd]
    have i : infer D S Γ (.BooleanLiteral true) = some .bool := rfl
    refine ⟨pinferF_of_infer i, by simp [tr, trs, andT],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    cases r <;> simp only [propFacts, propFactsL] <;> exact FactsRead.nil _
  have htrs : trs D S Γ (es.map (rd tl al D S Γ)) = trs D S Γ es := trs_map (fun x hx => (g2 x hx).1)
  have hq : plainTop (trM D S Γ (.PropAnd es)) = true := by
    simp only [trM]; rcases andT_cases (trsM D S Γ es) with e | ⟨_, _, e⟩ <;> rw [e] <;> rfl
  simp only [PReads]; rw [rd_propAnd hne]
  have hel : ∀ y ∈ es.map (rd tl al D S Γ), PropOrBool al D S Γ y ∧ FC D S Γ y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact ⟨(g2 x hx).2.1.1, (g2 x hx).2.1.2.1⟩
  by_cases hany : (es.map (rd tl al D S Γ)).any al.propE = true
  · simp only [hany, ↓reduceIte]
    refine ⟨by simpa [pinferF] using g1, by simp only [tr, htrs],
      ⟨.inl (by simp [BackHints.propE]), fun x hx => by simp [forallOf] at hx, fun es' h => ?_⟩,
      hq, fun r => ?_⟩
    · rcases h with h | h
      · cases h
      · cases h; exact hel
    · cases r
      · simp only [propFacts]; exact FactsRead.nil _
      · simp only [propFacts]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_propFactsL.mp hp'
        have := (g2 x hx).2.2.2 true p hpx
        exact ⟨this.1, this.2.1, mem_propFactsL.mpr ⟨_, List.mem_map_of_mem hx, this.2.2⟩⟩
  · have hany' : ∀ x ∈ es, al.propE (rd tl al D S Γ x) = false := fun x hx => by
      simp only [List.any_map, Bool.not_eq_true, List.any_eq_false, Function.comp] at hany
      simpa using hany x hx
    simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hall : ∀ y ∈ es.map (rd tl al D S Γ), infer D S Γ y = some .bool := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (g2 x hx).2.1.1.resolve_left (by simp [hany' x hx])
    have i : infer D S Γ (.And (es.map (rd tl al D S Γ))) = some .bool := by
      simp only [infer, (inferAll_iff _).mpr hall, ↓reduceIte]
    refine ⟨pinferF_of_infer i, by simp only [tr, htrs],
      ⟨.inr i, fun x hx => by simp [forallOf] at hx, fun es' h => ?_⟩, hq, fun r => ?_⟩
    · rcases h with h | h
      · cases h; exact hel
      · cases h
    · cases r
      · simp only [propFacts]; exact FactsRead.nil _
      · have h2 : propFacts (.And (es.map (rd tl al D S Γ))) true =
            boolFactsL (es.map (rd tl al D S Γ)) true := by simp [propFacts, boolFacts]
        simp only [propFacts, h2]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_propFactsL.mp hp'
        have := (g2 x hx).2.2.2 true p hpx
        exact ⟨this.1, this.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx,
          propFacts_sub (hany' x hx) _ this.2.2⟩⟩

theorem pr_or {es : List Expr} (ih : PBelow tl al D S Γ (sizeOf (Expr.PropOr es)))
    (hp : ∀ e ∈ es, PPrintable tl al D S Γ e) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropOr es) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    PReads tl al D S Γ pc Φ' (.PropOr es) := by
  simp only [pinferF] at hf
  obtain ⟨g1, g2⟩ := pr_seq ih (fun e he => ⟨by have := List.sizeOf_lt_of_mem he; simp; omega,
    hp e he⟩) hf hΦ
  by_cases hne : es = []
  · subst hne
    have hrd : rd tl al D S Γ (.PropOr []) = .BooleanLiteral false := by
      simp [rd, back, trM, trsM, orT, backG]
    simp only [PReads]; rw [hrd]
    have i : infer D S Γ (.BooleanLiteral false) = some .bool := rfl
    refine ⟨pinferF_of_infer i, by simp [tr, trs, orT],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      rfl, fun r => ?_⟩
    cases r <;> simp only [propFacts, propFactsL] <;> exact FactsRead.nil _
  have htrs : trs D S Γ (es.map (rd tl al D S Γ)) = trs D S Γ es := trs_map (fun x hx => (g2 x hx).1)
  have hq : plainTop (trM D S Γ (.PropOr es)) = true := by
    simp only [trM]; rcases orT_cases (trsM D S Γ es) with e | ⟨_, _, e⟩ <;> rw [e] <;> rfl
  simp only [PReads]; rw [rd_propOr hne]
  by_cases hany : (es.map (rd tl al D S Γ)).any al.propE = true
  · simp only [hany, ↓reduceIte]
    refine ⟨by simpa [pinferF] using g1, by simp only [tr, htrs],
      condReads_nonAnd (.inl (by simp [BackHints.propE])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩), hq, fun r => ?_⟩
    cases r
    · simp only [propFacts]
      intro p hp'
      obtain ⟨x, hx, hpx⟩ := mem_propFactsL.mp hp'
      have := (g2 x hx).2.2.2 false p hpx
      exact ⟨this.1, this.2.1, mem_propFactsL.mpr ⟨_, List.mem_map_of_mem hx, this.2.2⟩⟩
    · simp only [propFacts]; exact FactsRead.nil _
  · have hany' : ∀ x ∈ es, al.propE (rd tl al D S Γ x) = false := fun x hx => by
      simp only [List.any_map, Bool.not_eq_true, List.any_eq_false, Function.comp] at hany
      simpa using hany x hx
    simp only [Bool.not_eq_true] at hany
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hall : ∀ y ∈ es.map (rd tl al D S Γ), infer D S Γ y = some .bool := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (g2 x hx).2.1.1.resolve_left (by simp [hany' x hx])
    have i : infer D S Γ (.Or (es.map (rd tl al D S Γ))) = some .bool := by
      simp only [infer, (inferAll_iff _).mpr hall, ↓reduceIte]
    refine ⟨pinferF_of_infer i, by simp only [tr, htrs],
      condReads_nonAnd (.inr i) (fun x hx => by simp [forallOf] at hx) (fun es => ⟨by simp, by simp⟩),
      hq, fun r => ?_⟩
    cases r
    · have h2 : propFacts (.Or (es.map (rd tl al D S Γ))) false =
          boolFactsL (es.map (rd tl al D S Γ)) false := by simp [propFacts, boolFacts]
      simp only [propFacts, h2]
      intro p hp'
      obtain ⟨x, hx, hpx⟩ := mem_propFactsL.mp hp'
      have := (g2 x hx).2.2.2 false p hpx
      exact ⟨this.1, this.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx,
        propFacts_sub (hany' x hx) _ this.2.2⟩⟩
    · simp only [propFacts]; exact FactsRead.nil _

theorem pr_call (hR : ReadsBack tl al D S Γ) {f : Id} {args : List Expr}
    (hprop : al.props.contains f = true) (happ : al.apps.contains f = false)
    (hargs : ∀ a ∈ args, Printable tl al D S Γ [] a) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.FunctionInvocation f [] args) = true) :
    PReads tl al D S Γ pc Φ' (.FunctionInvocation f [] args) := by
  simp only [pinferF, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_nil, Bool.true_and,
    Bool.and_eq_true] at hf
  rcases hf with hf | ⟨hpc, hf⟩
  · simp only [infer] at hf
    split at hf
    · rename_i s hs
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rw [hR.props f s hs hc.1] at hprop; cases hprop
      · cases hf
    · cases hf
  split at hf
  · rename_i s hs
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨hsp, hsr⟩, hia⟩ := hf
    obtain ⟨hsS, hsn⟩ := findSig_spec hs
    have hrb : ∀ e ∈ args, ∀ k, infer D S Γ e = some k →
        infer D S Γ (rd tl al D S Γ e) = some k.unsign ∧ tr D S Γ (rd tl al D S Γ e) = tr D S Γ e :=
      fun e he k hk => ⟨(readsAsTop hR (hargs e he) hk).1, (readsAsTop hR (hargs e he) hk).2.1⟩
    have hrd : rd tl al D S Γ (.FunctionInvocation f [] args) =
        .FunctionInvocation f [] (args.map (rd tl al D S Γ)) := by
      cases args with
      | nil =>
        have hps : s.params = [] := by
          have := inferArgs_nil hia; simpa using this
        have hcall := hR.calls s hsS hps
        rw [hsn] at hcall
        simp only [rd, back, trM, hs, trsM, spine, backG, hcall, ↓reduceIte, idOf_nm, List.map_nil]
      | cons a rest =>
        have hne : trsM D S Γ (a :: rest) ≠ [] := by simp [trsM]
        simp only [rd, back, trM, hs]
        rw [backG_spine_call tl al al.calls _ _ hne (by rw [idOf_nm]; exact happ), idOf_nm,
          trsM_eq, List.map_map]
        rfl
    have hia' : inferArgs D S Γ (args.map (rd tl al D S Γ)) (s.params.map Prod.snd) = true :=
      inferArgs_map (fun T hT => by
          obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hT
          exact (hR.sigsUnsigned s hsS).2 p hp')
        (fun e he k hk => (hrb e he k hk).1) hia
    have htrs : trs D S Γ (args.map (rd tl al D S Γ)) = trs D S Γ args := trs_map (fun e he => by
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hia e he)
      exact (hrb e he k' hk').2)
    simp only [PReads]; rw [hrd]
    refine ⟨?_, by simp only [tr, hs, htrs],
      condReads_nonAnd (.inl (by simp only [BackHints.propE, hprop])) (fun x hx => by simp [forallOf] at hx)
        (fun es => ⟨by simp, by simp⟩),
      by simp only [trM, hs]; exact (plainTop_spine rfl rfl _).1, fun r => ?_⟩
    · simp only [pinferF, hs, hsp, hsr, hia', hpc, List.isEmpty_nil, Bool.and_self, Bool.true_and,
        Bool.or_true]
    · simp only [propFacts]; exact FactsRead.nil _
  · cases hf

/-- The conditions of assumptions that Inox prints read as conditions (`CondReads`). -/
theorem condReads_of_pcond (hR : ReadsBack tl al D S Γ) {n : Nat} (ih : PBelow tl al D S Γ n) :
    ∀ (m : Nat) (p : Expr), sizeOf p < m → sizeOf p < n → PCond tl al D S Γ p →
      CondReads al D S Γ (rd tl al D S Γ p)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, p, hm, hn, hc => by
    cases hc with
    | prop hp hpf => exact (ih p hn hp true [] [] hpf (FactsRead.nil _)).2.2.1
    | all hq hfc =>
      obtain ⟨ps', q', hrd, -, hfc', -⟩ := forallReads hR hq hfc
      simp only [rd]; rw [hrd]
      exact ⟨.inl rfl, fun x hx => by simp only [forallOf, Option.some.injEq] at hx; subst hx; exact hfc',
        fun es h => by rcases h with h | h <;> cases h⟩
    | and hes =>
      rename_i es
      by_cases hne : es = []
      · subst hne
        have hrd : rd tl al D S Γ (.PropAnd []) = .BooleanLiteral true := by
          simp [rd, back, trM, trsM, andT, backG]
        rw [hrd]
        exact condReads_nonAnd (.inr rfl) (fun x hx => by simp [forallOf] at hx)
          (fun es => ⟨by simp, by simp⟩)
      have hel : ∀ x ∈ es, CondReads al D S Γ (rd tl al D S Γ x) := fun x hx =>
        condReads_of_pcond hR ih m x (by have := List.sizeOf_lt_of_mem hx; simp at hm; omega)
          (by have := List.sizeOf_lt_of_mem hx; simp at hn; omega) (hes x hx)
      have hel' : ∀ y ∈ es.map (rd tl al D S Γ), PropOrBool al D S Γ y ∧ FC D S Γ y := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact ⟨(hel x hx).1, (hel x hx).2.1⟩
      rw [rd_propAnd hne]
      split_ifs with hany
      · exact ⟨.inl (by simp [BackHints.propE]), fun x hx => by simp [forallOf] at hx,
          fun es' h => by rcases h with h | h <;> cases h; exact hel'⟩
      · have hall : ∀ y ∈ es.map (rd tl al D S Γ), infer D S Γ y = some .bool := fun y hy => by
          refine (hel' y hy).1.resolve_left ?_
          simp only [Bool.not_eq_true, List.any_eq_false] at hany
          simpa using hany y hy
        have i : infer D S Γ (.And (es.map (rd tl al D S Γ))) = some .bool := by
          simp only [infer, (inferAll_iff _).mpr hall, ↓reduceIte]
        exact ⟨.inr i, fun x hx => by simp [forallOf] at hx,
          fun es' h => by rcases h with h | h <;> cases h; exact hel'⟩

theorem pr_assume (hR : ReadsBack tl al D S Γ) {p b : Expr}
    (ih : PBelow tl al D S Γ (sizeOf (Expr.PropAssume p b))) (hc : PCond tl al D S Γ p)
    (hb : PPrintable tl al D S Γ b) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropAssume p b) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    PReads tl al D S Γ pc Φ' (.PropAssume p b) := by
  have hfb : pinferF D S pc Φ Γ b = true := by
    simp only [pinferF, Bool.or_eq_true, decide_eq_true_eq] at hf
    rcases hf with hf | hf
    · refine pinferF_of_infer ?_
      simp only [infer] at hf; split at hf
      · exact hf
      · cases hf
    · exact hf
  obtain ⟨f1, t1, c1, -, -⟩ := ih b (by simp) hb pc Φ Φ' hfb hΦ
  have cp := condReads_of_pcond hR ih _ p (Nat.lt_succ_self _) (by simp; omega) hc
  have key : pinferF D S pc Φ' Γ (rd tl al D S Γ (.PropAssume p b)) = true ∧
      CondReads al D S Γ (rd tl al D S Γ (.PropAssume p b)) ∧
      tr D S Γ (rd tl al D S Γ (.PropAssume p b)) = tr D S Γ (rd tl al D S Γ b) := by
    simp only [rd, back] at cp f1 c1 ⊢
    simp only [trM, backG]
    generalize backG tl al al.calls (trM D S Γ p) = p' at cp
    split
    · rename_i es
      split_ifs
      · exact assumeEach_ok f1 c1 (cp.2.2 es (.inl rfl))
      · exact assumeOf_ok cp.1 cp.2.1 f1 c1.1
    · rename_i es
      split_ifs
      · exact assumeEach_ok f1 c1 (cp.2.2 es (.inr rfl))
      · exact propAssume_ok (fun _ _ h => by cases h) f1 c1.1
    · exact assumeOf_ok cp.1 cp.2.1 f1 c1.1
  refine ⟨key.1, by rw [key.2.2, t1]; simp only [tr], key.2.1, rfl, fun r => ?_⟩
  simp only [propFacts]; exact FactsRead.nil _

private theorem pr_step (hR : ReadsBack tl al D S Γ) (hQ : QuantsSafe tl al D S Γ) {n : Nat} (ih : PBelow tl al D S Γ n) :
    PBelow tl al D S Γ (n + 1) := by
  intro e he hp pc Φ Φ' hf hΦ
  have ih' : PBelow tl al D S Γ (sizeOf e) := fun e' he' => ih e' (by omega)
  cases hp with
  | bool hp hk => exact pr_bool hR hp hk pc Φ'
  | all hq => exact pr_all hR hq hQ hf hΦ
  | and hes => exact pr_and ih' hes hf hΦ
  | or hes => exact pr_or ih' hes hf hΦ
  | not ha => exact pr_not hR ih' ha hf hΦ
  | implies ha hb => exact pr_implies hR ih' ha hb hf hΦ
  | equals ha hb => exact pr_equals hR ih' ha hb hf hΦ
  | ite hc ha hb => exact pr_ite hR ih' hc ha hb hf hΦ
  | call hprop happ hargs => exact pr_call hR hprop happ hargs hf
  | assume hc hb => exact pr_assume hR ih' hc hb hf hΦ

private theorem pr_below (hR : ReadsBack tl al D S Γ) (hQ : QuantsSafe tl al D S Γ) :
    ∀ n, PBelow tl al D S Γ n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => pr_step hR hQ (pr_below hR hQ n)

/-- **The round trip of the propositions.** A proposition of the fragment that Inox prints, which
is of the fragment where the facts `Φ` hold, reads back from the term that Inox prints of it as a
proposition of the fragment where the readings `Φ'` of the facts hold, which translates to the same
term; and its facts read as those of its reading. -/
theorem propReadsQ (hR : ReadsBack tl al D S Γ) (hQ : QuantsSafe tl al D S Γ) {e : Expr}
    (hp : PPrintable tl al D S Γ e)
    {pc : Bool} {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ e = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' e :=
  pr_below hR hQ (sizeOf e + 1) e (Nat.lt_succ_self _) hp pc Φ Φ' hf hΦ

/-- `propReadsQ`, of a proposition read where no facts hold (`pinfer`). -/
theorem pinferReadsQ (hR : ReadsBack tl al D S Γ) (hQ : QuantsSafe tl al D S Γ) {e : Expr}
    (hp : PPrintable tl al D S Γ e)
    {pc : Bool} (hf : pinfer D S pc Γ e = true) :
    pinfer D S pc Γ (back tl al (trM D S Γ e)) = true ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e :=
  have h := propReadsQ hR hQ hp (Φ' := []) hf (FactsRead.nil _)
  ⟨h.1, h.2.1⟩

end Props

end Inox.Bridge
