/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackN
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
# Printed queries read back

The expressions of the query that `sourceCheck` (`Inox/Source.lean`) reads as Booleans with
assumptions (`inferQ`, of `QTy`) read back from the terms that Inox prints of them as such
expressions, which translate to the same terms (`qReads`). The conditions of their assumptions
that are Booleans of the fragment (`condsE`) read back as conditions of the assumptions of the
expressions read back, of the same translations, so the base clauses that are the translations of
the expressions of the query or of such conditions pass `plainBaseB` (`plainBaseB_of`), and
`baseCheck` accepts what Inox prints (`baseCheck_of`), where the propositions of the query are
accepted by `pinfer` and their base clauses by `propBaseB`.

What Inox prints is the premise `QPrintable`: an expression of `QTy` whose Booleans of the
fragment are printable (`Printable`) and whose quantifiers are (`PrintableQ`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh

variable [FunTyping] [FunCodes]

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- `readsAs` outside of quantifiers. -/
theorem readsAs0 (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e) {k : K}
    (h : infer D S Γ e = some k) :
    infer D S Γ (back tl al (trM D S Γ e)) = some k.unsign ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e ∧
      al.propE (back tl al (trM D S Γ e)) = false ∧ plainTop (trM D S Γ e) = true ∧
      noForallTop (back tl al (trM D S Γ e)) = true := by
  have h' := readsAs hR (ReadSubst.nil tl al S) hp h
  simp only [ReadsAs, substSmt_nil] at h'
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.2⟩

/-! ## The readings of the connectives -/

theorem read_assume {p b : Expr} (hn : noForallTop (back tl al (trM D S Γ p)) = true)
    (hp : al.propE (back tl al (trM D S Γ p)) = false)
    (hb : al.propE (back tl al (trM D S Γ b)) = false) :
    back tl al (trM D S Γ (.Assume p b)) =
      .Assume (back tl al (trM D S Γ p)) (back tl al (trM D S Γ b)) := by
  simp only [back] at hn hp hb ⊢
  have hf := forallOf_of_noForallTop hn
  simp only [trM, backG_mark _ hn hp, assumeOf, hf, hp, hb, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]

/-- The reading of the mark of an assumption whose condition reads as no conjunction. -/
theorem backG_mark_of (gl : List native_String) {c a : SmtTerm}
    (h1 : ∀ es, backG tl al gl c ≠ .And es) (h2 : ∀ es, backG tl al gl c ≠ .PropAnd es) :
    backG tl al gl (.ite (.xor c (.Boolean false)) a a) =
      assumeOf al (backG tl al gl c) (backG tl al gl a) := by
  simp only [backG]

theorem read_propAssume {ps ps' : List Param} {q q' b : Expr}
    (hq : back tl al (trM D S Γ (.Forall ps q)) = .Forall ps' q') :
    back tl al (trM D S Γ (.PropAssume (.Forall ps q) b)) =
      .PropAssume (.Forall ps' q') (back tl al (trM D S Γ b)) := by
  simp only [back] at hq ⊢
  have h1 : ∀ es, backG tl al al.calls (trM D S Γ (.Forall ps q)) ≠ .And es := fun es e => by
    rw [hq] at e; cases e
  have h2 : ∀ es, backG tl al al.calls (trM D S Γ (.Forall ps q)) ≠ .PropAnd es := fun es e => by
    rw [hq] at e; cases e
  have := backG_mark_of (tl := tl) (al := al) al.calls h1 h2 (a := trM D S Γ b)
  simp only [trM] at this ⊢
  rw [this]
  simp only [trM] at hq
  rw [hq]
  simp only [assumeOf, forallOf]

/-- The reading of an assumption whose condition is the assumption of a quantifier around `true`,
which reads as the assumption of the quantifier. -/
theorem read_propAssumeT {ps ps' : List Param} {q q' b : Expr}
    (hq : back tl al (trM D S Γ (.Forall ps q)) = .Forall ps' q') :
    back tl al (trM D S Γ (.PropAssume (.PropAssume (.Forall ps q) (.BooleanLiteral true)) b)) =
      .PropAssume (.Forall ps' q') (back tl al (trM D S Γ b)) := by
  have hc := read_propAssume (tl := tl) (al := al) (D := D) (S := S) (Γ := Γ)
    (b := .BooleanLiteral true) hq
  simp only [back] at hc ⊢
  have h1 : ∀ es, backG tl al al.calls (trM D S Γ (.PropAssume (.Forall ps q) (.BooleanLiteral true)))
      ≠ .And es := fun es e => by rw [hc] at e; cases e
  have h2 : ∀ es, backG tl al al.calls (trM D S Γ (.PropAssume (.Forall ps q) (.BooleanLiteral true)))
      ≠ .PropAnd es := fun es e => by rw [hc] at e; cases e
  have := backG_mark_of (tl := tl) (al := al) al.calls h1 h2 (a := trM D S Γ b)
  simp only [trM] at this hc ⊢
  rw [this, hc]
  simp only [assumeOf, forallOf, backG]

theorem read_ite {c a b : Expr} (hc : plainTop (trM D S Γ c) = true)
    (pc : al.propE (back tl al (trM D S Γ c)) = false)
    (pa : al.propE (back tl al (trM D S Γ a)) = false)
    (pb : al.propE (back tl al (trM D S Γ b)) = false) :
    back tl al (trM D S Γ (.IfExpr c a b)) =
      .IfExpr (back tl al (trM D S Γ c)) (back tl al (trM D S Γ a)) (back tl al (trM D S Γ b)) := by
  simp only [back] at pc pa pb ⊢
  simp only [trM, backG_ite_plain _ hc, pc, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem read_not {a : Expr} (ha : plainTop (trM D S Γ a) = true)
    (pa : al.propE (back tl al (trM D S Γ a)) = false) :
    back tl al (trM D S Γ (.Not a)) = .Not (back tl al (trM D S Γ a)) := by
  simp only [back] at pa ⊢
  simp only [trM, backG_not_plain _ ha, pa, Bool.false_eq_true, ↓reduceIte]

theorem read_implies {a b : Expr}
    (pa : al.propE (back tl al (trM D S Γ a)) = false)
    (pb : al.propE (back tl al (trM D S Γ b)) = false) :
    back tl al (trM D S Γ (.Implies a b)) =
      .Implies (back tl al (trM D S Γ a)) (back tl al (trM D S Γ b)) := by
  simp only [back] at pa pb ⊢
  simp only [trM, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem read_and {e : Expr} {es : List Expr}
    (h : ∀ x ∈ e :: es, al.propE (back tl al (trM D S Γ x)) = false) :
    back tl al (trM D S Γ (.And (e :: es))) =
      .And ((e :: es).map fun x => back tl al (trM D S Γ x)) := by
  have hm : (trsM D S Γ es).map (backG tl al al.calls) =
      es.map fun x => back tl al (trM D S Γ x) := by
    rw [trsM_eq, List.map_map]; rfl
  have hq2 : (backG tl al al.calls (trM D S Γ e) ::
      es.map (fun x => backG tl al al.calls (trM D S Γ x))).any al.propE = false := by
    simp only [List.any_cons, List.any_map, List.any_eq_false, Function.comp, Bool.or_eq_false_iff]
    exact ⟨h e (List.mem_cons_self ..), fun x hx => by
      simpa [back] using h x (List.mem_cons_of_mem _ hx)⟩
  simp only [back, trM, trsM, andT, backG, backAndG_andT, hm, List.map_cons]
  simp only [hq2, Bool.false_eq_true, ↓reduceIte]

theorem read_or {e : Expr} {es : List Expr}
    (h : ∀ x ∈ e :: es, al.propE (back tl al (trM D S Γ x)) = false) :
    back tl al (trM D S Γ (.Or (e :: es))) =
      .Or ((e :: es).map fun x => back tl al (trM D S Γ x)) := by
  have hm : (trsM D S Γ es).map (backG tl al al.calls) =
      es.map fun x => back tl al (trM D S Γ x) := by
    rw [trsM_eq, List.map_map]; rfl
  have hq2 : (backG tl al al.calls (trM D S Γ e) ::
      es.map (fun x => backG tl al al.calls (trM D S Γ x))).any al.propE = false := by
    simp only [List.any_cons, List.any_map, List.any_eq_false, Function.comp, Bool.or_eq_false_iff]
    exact ⟨h e (List.mem_cons_self ..), fun x hx => by
      simpa [back] using h x (List.mem_cons_of_mem _ hx)⟩
  simp only [back, trM, trsM, orT, backG, backOrG_orT, hm, List.map_cons]
  simp only [hq2, Bool.false_eq_true, ↓reduceIte]

/-! ## The conditions of the assumptions of the fragment -/

/-- The Booleans of the fragment that hold where `e` does (`heldIn`), and the conditions of its
assumptions (`condsE`), have ones of `e'` of the same translations. -/
def HeldReads (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e e' : Expr) : Prop :=
  (∀ p ∈ heldIn e, infer D S Γ p = some .bool →
    ∃ p' ∈ heldIn e', infer D S Γ p' = some .bool ∧ tr D S Γ p' = tr D S Γ p) ∧
  (∀ p ∈ condsE e, infer D S Γ p = some .bool →
    ∃ p' ∈ condsE e', infer D S Γ p' = some .bool ∧ tr D S Γ p' = tr D S Γ p)

theorem heldReads_nil {e e' : Expr} (h1 : heldIn e = []) (h2 : condsE e = []) :
    HeldReads D S Γ e e' := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [h1] at hp; cases hp
  · rw [h2] at hp; cases hp

theorem mem_heldIn_and {p : Expr} {es : List Expr} :
    p ∈ heldIn (.And es) ↔ ∃ e ∈ es, p = e ∨ p ∈ heldIn e := by
  simp only [heldIn, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨e, he, h⟩⟩

theorem mem_condsE_and {p : Expr} {es : List Expr} :
    p ∈ condsE (.And es) ↔ ∃ e ∈ es, p ∈ condsE e := by
  simp only [condsE, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨e, he, h⟩⟩

theorem infer_or_pair {g q : Expr} (h : infer D S Γ (.Or [g, q]) = some .bool) :
    infer D S Γ q = some .bool := by
  simp only [infer] at h
  split at h
  · rename_i hall
    exact (inferAll_iff _).mp hall q (by simp)
  · cases h

/-- The Booleans that hold where an expression of the fragment does, and the conditions of its
assumptions, read back as those of the expression read back. -/
theorem heldReads (hR : ReadsBack tl al D S Γ) : ∀ (n : Nat) (e : Expr), sizeOf e < n →
    Printable tl al D S Γ [] e → ∀ k, infer D S Γ e = some k →
      HeldReads D S Γ e (back tl al (trM D S Γ e))
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hs, hp, k, h => by
    have ih := heldReads hR n
    cases e
    case Assume p b =>
      have hpb := h
      simp only [infer] at hpb
      split at hpb
      · rename_i hpB
        have rp := readsAs0 hR (hp.sub p (by simp [readSubs])) hpB
        have rb := readsAs0 hR (hp.sub b (by simp [readSubs])) hpb
        have hp' := ih p (by simp at hs; omega) (hp.sub p (by simp [readSubs])) _ hpB
        have hb' := ih b (by simp at hs; omega) (hp.sub b (by simp [readSubs])) _ hpb
        rw [read_assume rp.2.2.2.2 rp.2.2.1 rb.2.2.1]
        refine ⟨fun q hq hi => ?_, fun q hq hi => ?_⟩
        · simp only [heldIn, List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · exact ⟨_, Or.inl rfl, rp.1, rp.2.1⟩
          · obtain ⟨q', hq', h'⟩ := hb'.1 q hq hi
            exact ⟨q', Or.inr hq', h'⟩
        · simp only [condsE, List.mem_cons, List.mem_append] at hq ⊢
          rcases hq with (rfl | hq) | hq
          · exact ⟨_, Or.inl (Or.inl rfl), rp.1, rp.2.1⟩
          · obtain ⟨q', hq', h'⟩ := hp'.1 q hq hi
            exact ⟨q', Or.inl (Or.inr hq'), h'⟩
          · obtain ⟨q', hq', h'⟩ := hb'.2 q hq hi
            exact ⟨q', Or.inr hq', h'⟩
      · cases hpb
    case IfExpr g a b =>
      by_cases ht : a = .BooleanLiteral true
      · subst ht
        have hi := h
        simp only [infer] at hi
        split at hi
        · rename_i ka kb hg ha hb
          have rg := readsAs0 hR (hp.sub g (by simp [readSubs])) hg
          have ra := readsAs0 hR (hp.sub (.BooleanLiteral true) (by simp [readSubs]))
            (k := .bool) (by simp [infer])
          have rb := readsAs0 hR (hp.sub b (by simp [readSubs])) hb
          have hb' := ih b (by simp at hs; omega) (hp.sub b (by simp [readSubs])) _ hb
          rw [read_ite rg.2.2.2.1 rg.2.2.1 ra.2.2.1 rb.2.2.1]
          have hT : back tl al (trM D S Γ (.BooleanLiteral true)) = .BooleanLiteral true := by
            simp only [back, trM, backG]
          rw [hT]
          refine ⟨fun q hq hq' => ?_, fun q hq _ => by simp [condsE] at hq⟩
          simp only [heldIn, List.mem_map] at hq ⊢
          obtain ⟨q0, hq0, rfl⟩ := hq
          obtain ⟨q', hq', iq', tq'⟩ := hb'.1 q0 hq0 (infer_or_pair hq')
          refine ⟨.Or [back tl al (trM D S Γ g), q'], ⟨q', hq', rfl⟩, ?_, ?_⟩
          · simp only [infer]
            rw [if_pos ((inferAll_iff _).mpr fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact rg.1
              · exact iq')]
          · simp only [tr, trs, rg.2.1, tq']
        · cases hi
      · exact heldReads_nil (by simp [heldIn, ht]) (by simp [condsE])
    case And es =>
      have hi := h
      simp only [infer] at hi
      split at hi
      · rename_i hall
        have hes : ∀ x ∈ es, infer D S Γ x = some .bool := (inferAll_iff es).mp hall
        have hsub : ∀ x ∈ es, Printable tl al D S Γ [] x := fun x hx =>
          hp.sub x (by simpa [readSubs] using hx)
        have hlt : ∀ x ∈ es, sizeOf x < n := fun x hx => by
          have := List.sizeOf_lt_of_mem hx; simp at hs; omega
        cases es with
        | nil => exact heldReads_nil (by simp [heldIn]) (by simp [condsE])
        | cons e0 es0 =>
          rw [read_and fun x hx => (readsAs0 hR (hsub x hx) (hes x hx)).2.2.1]
          refine ⟨fun q hq hq' => ?_, fun q hq hq' => ?_⟩
          · obtain ⟨x, hx, hqx⟩ := mem_heldIn_and.mp hq
            have rx := readsAs0 hR (hsub x hx) (hes x hx)
            rcases hqx with rfl | hqx
            · exact ⟨_, mem_heldIn_and.mpr ⟨_, List.mem_map_of_mem hx, Or.inl rfl⟩, rx.1, rx.2.1⟩
            · obtain ⟨q', hq', h'⟩ := (ih x (hlt x hx) (hsub x hx) _ (hes x hx)).1 q hqx hq'
              exact ⟨q', mem_heldIn_and.mpr ⟨_, List.mem_map_of_mem hx, Or.inr hq'⟩, h'⟩
          · obtain ⟨x, hx, hqx⟩ := mem_condsE_and.mp hq
            obtain ⟨q', hq', h'⟩ := (ih x (hlt x hx) (hsub x hx) _ (hes x hx)).2 q hqx hq'
            exact ⟨q', mem_condsE_and.mpr ⟨_, List.mem_map_of_mem hx, hq'⟩, h'⟩
      · cases hi
    case PropAssume p b => exact absurd hp.node (by simp [printableNode])
    all_goals exact heldReads_nil (by simp [heldIn]) (by simp [condsE])

/-! ## The expressions of the query -/

/-- The expression `e` of the query is one of `QTy` that Inox prints: a Boolean of the fragment
that is printable (`Printable`), or an assumption of such a Boolean or of a printable quantifier
(`PrintableQ`, `formulaCheck`), a conditional on such a Boolean, a conjunction, a disjunction, a
negation or an implication, around such expressions. -/
inductive QPrintable (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Expr → Prop where
  | base {e : Expr} : Printable tl al D S Γ [] e → infer D S Γ e = some .bool →
      QPrintable tl al D S Γ e
  | assume {p b : Expr} : Printable tl al D S Γ [] p → infer D S Γ p = some .bool →
      QPrintable tl al D S Γ b → QPrintable tl al D S Γ (.Assume p b)
  | forall {ps : List Param} {q b : Expr} : PrintableQ tl al D S Γ ps q →
      formulaCheck D S Γ (.Forall ps q) = true → QPrintable tl al D S Γ b →
      QPrintable tl al D S Γ (.PropAssume (.Forall ps q) b)
  | forallN {ps : List Param} {q b : Expr} : PrintableQN tl al D S Γ [] ps q →
      formulaCheck D S Γ (.Forall (chainParams ps q) (chainBody q)) = true → QPrintable tl al D S Γ b →
      QPrintable tl al D S Γ (.PropAssume (.Forall ps q) b)
  | forallT {ps : List Param} {q b : Expr} : PrintableQ tl al D S Γ ps q →
      formulaCheck D S Γ (.Forall ps q) = true → QPrintable tl al D S Γ b →
      QPrintable tl al D S Γ (.PropAssume (.PropAssume (.Forall ps q) (.BooleanLiteral true)) b)
  | forallP {ps : List Param} {q b : Expr} : paramPairs ps ≠ [] →
      trackB D S Γ (back tl al (trM D S Γ (.Forall ps q))) = false →
      Printable tl al D S Γ [] b → infer D S Γ b = some .bool →
      QPrintable tl al D S Γ (.PropAssume (.Forall ps q) b)
  | ite {c a b : Expr} : Printable tl al D S Γ [] c → infer D S Γ c = some .bool →
      QPrintable tl al D S Γ a → QPrintable tl al D S Γ b → QPrintable tl al D S Γ (.IfExpr c a b)
  | and {es : List Expr} : (∀ e ∈ es, QPrintable tl al D S Γ e) → QPrintable tl al D S Γ (.And es)
  | or {es : List Expr} : (∀ e ∈ es, QPrintable tl al D S Γ e) → QPrintable tl al D S Γ (.Or es)
  | not {a : Expr} : QPrintable tl al D S Γ a → QPrintable tl al D S Γ (.Not a)
  | implies {a b : Expr} : QPrintable tl al D S Γ a → QPrintable tl al D S Γ b →
      QPrintable tl al D S Γ (.Implies a b)

/-- The conditions of the assumptions of `e` that are Booleans of the fragment have ones of `e'`
of the same translations. -/
def CondsReads (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e e' : Expr) : Prop :=
  ∀ p ∈ condsE e, infer D S Γ p = some .bool →
    ∃ p' ∈ condsE e', infer D S Γ p' = some .bool ∧ tr D S Γ p' = tr D S Γ p

/-- The expression `e'` read back from the term that Inox prints of the expression `e` of the
query is of `QTy` and translates as `e` does, and the conditions of its assumptions do as those of
`e`; it is no proposition, and the term of `e` is read as its own constructor. -/
def QReadsAs (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e e' : Expr) :
    Prop :=
  (inferQ D S Γ e').isSome ∧ tr D S Γ e' = tr D S Γ e ∧ al.propE e' = false ∧
    plainTop (trM D S Γ e) = true ∧ CondsReads D S Γ e e'

theorem inferQ_of_infer {e : Expr} (h : infer D S Γ e = some .bool) : inferQ D S Γ e = some e := by
  unfold inferQ; rw [if_pos h]

theorem inferQs_isSome : ∀ {es : List Expr}, (∀ e ∈ es, (inferQ D S Γ e).isSome) →
    (inferQs D S Γ es).isSome
  | [], _ => by simp [inferQs]
  | e :: es, h => by
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (h e (List.mem_cons_self ..))
    obtain ⟨es', hes'⟩ := Option.isSome_iff_exists.mp
      (inferQs_isSome (es := es) fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [inferQs, he', hes']

theorem condsReads_nil {e e' : Expr} (h : condsE e = []) : CondsReads D S Γ e e' := by
  intro p hp; rw [h] at hp; cases hp

theorem trs_map_congr {es : List Expr} {f : Expr → Expr} (h : ∀ e ∈ es, tr D S Γ (f e) = tr D S Γ e) :
    trs D S Γ (es.map f) = trs D S Γ es := by
  rw [trs_eq, trs_eq, List.map_map]
  exact List.map_congr_left h

/-- The term of a quantifier reads back as a quantifier. -/
theorem back_forall_shape {ps : List Param} {q : Expr} (hne : paramPairs ps ≠ []) :
    ∃ ps' q', back tl al (trM D S Γ (.Forall ps q)) = .Forall ps' q' := by
  simp only [back, trM]
  cases h : ptys D (paramPairs ps) with
  | nil => simp [ptys] at h; exact absurd h hne
  | cons p rest =>
    obtain ⟨s, T⟩ := p
    simp only [exs]
    rw [backG_not_exists]
    exact ⟨_, _, rfl⟩

/-- **The round trip of the expressions of the query.** An expression of `QTy` that Inox prints
reads back from its term as an expression of `QTy` that translates to the same term, the
conditions of whose assumptions do as those of the expression. -/
theorem qReads (hR : ReadsBack tl al D S Γ) {e : Expr} (h : QPrintable tl al D S Γ e) :
    QReadsAs al D S Γ e (back tl al (trM D S Γ e)) := by
  induction h with
  | base hp hi =>
    have r := readsAs0 hR hp hi
    refine ⟨by rw [inferQ_of_infer r.1]; rfl, r.2.1, r.2.2.1, r.2.2.2.1, ?_⟩
    exact (heldReads hR _ _ (Nat.lt_succ_self _) hp _ hi).2
  | @assume p b hp hi _ ih =>
    have rp := readsAs0 hR hp hi
    have hp' := heldReads hR _ _ (Nat.lt_succ_self _) hp _ hi
    obtain ⟨ib, tb, pb, -, cb⟩ := ih
    rw [read_assume rp.2.2.2.2 rp.2.2.1 pb]
    refine ⟨?_, by simp only [tr, tb], by simp only [BackHints.propE, pb], rfl, ?_⟩
    · unfold inferQ
      split
      · rfl
      · have : infer D S Γ (back tl al (trM D S Γ p)) = some .bool := rp.1
        simp only [this, ↓reduceIte, ib]
    · intro q hq hq'
      simp only [condsE, List.mem_cons, List.mem_append] at hq ⊢
      rcases hq with (rfl | hq) | hq
      · exact ⟨_, Or.inl (Or.inl rfl), rp.1, rp.2.1⟩
      · obtain ⟨q', hq', h'⟩ := hp'.1 q hq hq'
        exact ⟨q', Or.inl (Or.inr hq'), h'⟩
      · obtain ⟨q', hq', h'⟩ := cb q hq hq'
        exact ⟨q', Or.inr hq', h'⟩
  | @«forall» ps q b hq hf _ ih =>
    obtain ⟨ps', q', hread, -, hf', ht'⟩ := forallReads hR hq hf
    obtain ⟨ib, tb, pb, -, cb⟩ := ih
    rw [read_propAssume hread]
    refine ⟨?_, by simp only [tr, tb], by simp only [BackHints.propE, pb], rfl, ?_⟩
    · unfold inferQ
      split
      · rfl
      · simp only [hf', ↓reduceIte, ib]
    · intro p hp hp'
      simp only [condsE, List.mem_cons] at hp ⊢
      rcases hp with rfl | hp
      · simp [infer] at hp'
      · obtain ⟨p', hp'', h'⟩ := cb p hp hp'
        exact ⟨p', Or.inr hp'', h'⟩
  | @forallP ps q b hne htr hp hi =>
    obtain ⟨ps', q', hread⟩ := back_forall_shape (tl := tl) (al := al) (D := D) (S := S) (Γ := Γ)
      (q := q) hne
    have r := readsAs0 hR hp hi
    have cb := (heldReads hR _ _ (Nat.lt_succ_self _) hp _ hi).2
    rw [hread] at htr
    rw [read_propAssume hread]
    have i : infer D S Γ (.PropAssume (.Forall ps' q') (back tl al (trM D S Γ b))) = some .bool := by
      simp only [infer, htr, Bool.not_false, Bool.true_or, ↓reduceIte]; exact r.1
    refine ⟨by rw [inferQ_of_infer i]; rfl, by simp only [tr, r.2.1],
      by simp only [BackHints.propE, r.2.2.1], rfl, ?_⟩
    intro p hp hp'
    simp only [condsE, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · simp [infer] at hp'
    · obtain ⟨p', hp'', h'⟩ := cb p hp hp'
      exact ⟨p', Or.inr hp'', h'⟩
  | @forallN ps q b hq hf _ ih =>
    obtain ⟨ps', q', hread, hf'⟩ := forallReadsN hR hq hf
    obtain ⟨ib, tb, pb, -, cb⟩ := ih
    rw [read_propAssume hread]
    refine ⟨?_, by simp only [tr, tb], by simp only [BackHints.propE, pb], rfl, ?_⟩
    · unfold inferQ
      split
      · rfl
      · simp only [hf', ↓reduceIte, ib]
    · intro p hp hp'
      simp only [condsE, List.mem_cons] at hp ⊢
      rcases hp with rfl | hp
      · simp [infer] at hp'
      · obtain ⟨p', hp'', h'⟩ := cb p hp hp'
        exact ⟨p', Or.inr hp'', h'⟩
  | @forallT ps q b hq hf _ ih =>
    obtain ⟨ps', q', hread, -, hf', -⟩ := forallReads hR hq hf
    obtain ⟨ib, tb, pb, -, -⟩ := ih
    rw [read_propAssumeT hread]
    refine ⟨?_, by simp only [tr, tb], by simp only [BackHints.propE, pb], rfl,
      condsReads_nil (by simp [condsE])⟩
    unfold inferQ
    split
    · rfl
    · simp only [hf', ↓reduceIte, ib]
  | @ite c a b hp hi _ _ iha ihb =>
    have rc := readsAs0 hR hp hi
    obtain ⟨ia, ta, pa, -, -⟩ := iha
    obtain ⟨ib, tb, pb, -, -⟩ := ihb
    rw [read_ite rc.2.2.2.1 rc.2.2.1 pa pb]
    refine ⟨?_, by simp only [tr, rc.2.1, ta, tb], by simp only [BackHints.propE], rfl,
      condsReads_nil (by simp [condsE])⟩
    unfold inferQ
    split
    · rfl
    · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp ia
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ib
      have : infer D S Γ (back tl al (trM D S Γ c)) = some .bool := rc.1
      simp only [this, ↓reduceIte, ha', hb', Option.isSome_some]
  | @and es _ ih =>
    cases es with
    | nil =>
      have hT : back tl al (trM D S Γ (.And [])) = .BooleanLiteral true := by
        simp only [back, trM, trsM, andT, backG]
      rw [hT]
      exact ⟨by rw [inferQ_of_infer (by simp [infer])]; rfl, by simp [tr, trs, andT], rfl, rfl,
        condsReads_nil (by simp [condsE])⟩
    | cons e0 es0 =>
      rw [read_and fun x hx => (ih x hx).2.2.1]
      refine ⟨?_, ?_, ?_, rfl, ?_⟩
      · unfold inferQ
        split
        · rfl
        · simp only [Option.isSome_map]
          exact inferQs_isSome fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact (ih y hy).1
      · simp only [tr]; rw [trs_map_congr fun x hx => (ih x hx).2.1]
      · rw [BackHints.propE]
        all_goals simp
      · intro q hq hq'
        obtain ⟨x, hx, hqx⟩ := mem_condsE_and.mp hq
        obtain ⟨q', hq'', h'⟩ := (ih x hx).2.2.2.2 q hqx hq'
        exact ⟨q', mem_condsE_and.mpr ⟨_, List.mem_map_of_mem hx, hq''⟩, h'⟩
  | @or es _ ih =>
    cases es with
    | nil =>
      have hT : back tl al (trM D S Γ (.Or [])) = .BooleanLiteral false := by
        simp only [back, trM, trsM, orT, backG]
      rw [hT]
      exact ⟨by rw [inferQ_of_infer (by simp [infer])]; rfl, by simp [tr, trs, orT], rfl, rfl,
        condsReads_nil (by simp [condsE])⟩
    | cons e0 es0 =>
      rw [read_or fun x hx => (ih x hx).2.2.1]
      refine ⟨?_, ?_, ?_, rfl, condsReads_nil (by simp [condsE])⟩
      · unfold inferQ
        split
        · rfl
        · simp only [Option.isSome_map]
          exact inferQs_isSome fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact (ih y hy).1
      · simp only [tr]; rw [trs_map_congr fun x hx => (ih x hx).2.1]
      · rw [BackHints.propE]
        all_goals simp
  | @not a _ ih =>
    obtain ⟨ia, ta, pa, qa, -⟩ := ih
    rw [read_not qa pa]
    refine ⟨?_, by simp only [tr, ta], by simp only [BackHints.propE], rfl,
      condsReads_nil (by simp [condsE])⟩
    unfold inferQ
    split
    · rfl
    · simp only [Option.isSome_map, ia]
  | @implies a b _ _ iha ihb =>
    obtain ⟨ia, ta, pa, -, -⟩ := iha
    obtain ⟨ib, tb, pb, -, -⟩ := ihb
    rw [read_implies pa pb]
    refine ⟨?_, by simp only [tr, ta, tb], by simp only [BackHints.propE], rfl,
      condsReads_nil (by simp [condsE])⟩
    unfold inferQ
    split
    · rfl
    · obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp ia
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ib
      simp only [ha', hb', Option.isSome_some]

/-! ## The base clauses -/

/-- The term `s` of the query is one that Inox prints of an expression of `QTy` (`QPrintable`). -/
def PrintsQ (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (s : Term) (e : Expr) : Prop :=
  __eo_to_smt s = trM D S Γ e ∧ QPrintable tl al D S Γ e

/-- The base clause `t` is the translation of the expression `e` of the query, or of a condition of
its assumptions that is a Boolean of the fragment. -/
def BaseOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (t : Term) (e : Expr) : Prop :=
  __eo_to_smt t = tr D S Γ e ∨ ∃ p ∈ condsE e, infer D S Γ p = some .bool ∧ __eo_to_smt t = tr D S Γ p

/-- The expressions of `QTy` of the query that Inox prints pass the check of `baseCheck`. -/
theorem inferQ_back_of (hR : ReadsBack tl al D S Γ) {s : Term} {e : Expr}
    (h : PrintsQ tl al D S Γ s e) : (inferQ D S Γ (back tl al (__eo_to_smt s))).isSome := by
  rw [h.1]; exact (qReads hR h.2).1

/-- **The converse of `plainBaseB`.** A base clause that Inox prints of an expression of `QTy` of
the query, or of a condition of its assumptions, passes `plainBaseB`. -/
theorem plainBaseB_of (hR : ReadsBack tl al D S Γ) {query : List Term} {s t : Term} {e : Expr}
    (hs : s ∈ query) (he : PrintsQ tl al D S Γ s e) (ht : BaseOf D S Γ t e) :
    plainBaseB tl al D S Γ query t = true := by
  have r := qReads hR he.2
  simp only [plainBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨s, hs, inferQ_back_of hR he, ?_⟩
  rw [he.1]
  rcases ht with ht | ⟨p, hp, hi, ht⟩
  · exact Or.inl (by rw [ht, r.2.1])
  · obtain ⟨p', hp', hi', ht'⟩ := r.2.2.2.2 p hp hi
    exact Or.inr ⟨p', hp', by simp [hi', ht, ht']⟩

/-- **The converse of `baseCheck`.** Where each term of the query is one that Inox prints of an
expression of `QTy`, or reads as a proposition of the fragment (`pinfer`), and each base clause is
the translation of an expression of `QTy` of the query or of a condition of its assumptions, or
passes `propBaseB`, `baseCheck` accepts them. -/
theorem baseCheck_of (hR : ReadsBack tl al D S Γ) {base query : List Term}
    (hq : ∀ s ∈ query, (∃ e, PrintsQ tl al D S Γ s e) ∨
      pinfer D S true Γ (back tl al (__eo_to_smt s)) = true)
    (hb : ∀ t ∈ base, (∃ s ∈ query, ∃ e, PrintsQ tl al D S Γ s e ∧ BaseOf D S Γ t e) ∨
      propBaseB tl al D S Γ query t = true) :
    baseCheck tl al D S Γ base query = true := by
  simp only [baseCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨fun s hs => ?_, fun t ht => ?_⟩
  · rcases hq s hs with ⟨e, he⟩ | hp
    · exact Or.inl (inferQ_back_of hR he)
    · exact Or.inr hp
  · rcases hb t ht with ⟨s, hs, e, he, hbt⟩ | hp
    · exact Or.inl (plainBaseB_of hR hs he hbt)
    · exact Or.inr hp

end Inox.Bridge
