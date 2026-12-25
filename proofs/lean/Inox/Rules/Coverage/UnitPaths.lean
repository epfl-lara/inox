/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Units
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# What unit propagation finds

`UDerives C S l` is the least set of literals that holds those of `S` and the clauses of `C`, as
true, and is closed under the steps of `ugive`. `UDerives.mem` proves that `propagate C S` holds
every such literal, so that `unitFact` accepts `(=> b φ)` wherever some term is derived both true
and false from `b` true and `φ` false (`unitFact_of_derives`).

`unitFact_unreachable` is the case of the failures of the query: where `C` holds the clause
`(not ψ)` of the failure `ψ` of an expression of the query (`noFailClauses`) and the definition
`(= fails a)` of the failure `fails`, `unitFact` accepts `(=> b (not fails))` wherever `a` is a
disjunct of `ψ` along a path (`FailPath`) whose conditions are derived where `b` holds.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm

/-- The literals that unit propagation derives from the clauses `C` and the literals `S`. -/
inductive UDerives (C : List SmtTerm) (S : List Lit) : Lit → Prop
  | base {l : Lit} : l ∈ S → UDerives C S l
  | clause {c : SmtTerm} : c ∈ C → UDerives C S (c, true)
  | notE {x : SmtTerm} {v : Bool} : UDerives C S (.not x, v) → UDerives C S (x, !v)
  | andT_L {x y : SmtTerm} : UDerives C S (.and x y, true) → UDerives C S (x, true)
  | andT_R {x y : SmtTerm} : UDerives C S (.and x y, true) → UDerives C S (y, true)
  | andF_L {x y : SmtTerm} : UDerives C S (.and x y, false) → UDerives C S (y, true) →
      UDerives C S (x, false)
  | andF_R {x y : SmtTerm} : UDerives C S (.and x y, false) → UDerives C S (x, true) →
      UDerives C S (y, false)
  | orF_L {x y : SmtTerm} : UDerives C S (.or x y, false) → UDerives C S (x, false)
  | orF_R {x y : SmtTerm} : UDerives C S (.or x y, false) → UDerives C S (y, false)
  | orT_L {x y : SmtTerm} : UDerives C S (.or x y, true) → UDerives C S (y, false) →
      UDerives C S (x, true)
  | orT_R {x y : SmtTerm} : UDerives C S (.or x y, true) → UDerives C S (x, false) →
      UDerives C S (y, true)
  | impT {k ψ : SmtTerm} : UDerives C S (.imp k ψ, true) → UDerives C S (k, true) →
      UDerives C S (ψ, true)
  | eqT_L {p ψ : SmtTerm} {w : Bool} : UDerives C S (.eq p ψ, true) → UDerives C S (p, w) →
      UDerives C S (ψ, w)
  | eqT_R {p ψ : SmtTerm} {w : Bool} : UDerives C S (.eq p ψ, true) → UDerives C S (ψ, w) →
      UDerives C S (p, w)
  | iteT {k a b : SmtTerm} {v : Bool} : UDerives C S (.ite k a b, v) → UDerives C S (k, true) →
      UDerives C S (a, v)
  | iteF {k a b : SmtTerm} {v : Bool} : UDerives C S (.ite k a b, v) → UDerives C S (k, false) →
      UDerives C S (b, v)

theorem known_of_mem {S : List Lit} {x : SmtTerm} {w : Bool} (h : (x, w) ∈ S) :
    known S x w = true := by
  unfold known; simp [h]

/-- A set of literals that is closed under `ugive` and holds `S` holds every derived literal. -/
theorem UDerives.mem {C : List SmtTerm} {S R : List Lit} (hcl : UClosed C R) (hsub : S ⊆ R)
    {l : Lit} (h : UDerives C S l) : l ∈ R := by
  have step : ∀ (t : SmtTerm) (v : Bool) (l' : Lit), (t, v) ∈ R → l' ∈ ugive R t v → l' ∈ R :=
    fun t v l' ht hl' => hcl (t, v) (List.mem_append_right _ ht) l' hl'
  induction h with
  | base h => exact hsub h
  | clause hc =>
    exact hcl (_, true) (List.mem_append_left _ (List.mem_map_of_mem hc)) _ (mem_ugive_self _ _ _)
  | notE _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andT_L _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andT_R _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | andF_L _ _ ih ihy => exact step _ _ _ ih (by simp [ugive, known_of_mem ihy, mem_ugive_self])
  | andF_R _ _ ih ihx => exact step _ _ _ ih (by simp [ugive, known_of_mem ihx, mem_ugive_self])
  | orF_L _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | orF_R _ ih => exact step _ _ _ ih (by simp [ugive, mem_ugive_self])
  | orT_L _ _ ih ihy => exact step _ _ _ ih (by simp [ugive, known_of_mem ihy, mem_ugive_self])
  | orT_R _ _ ih ihx => exact step _ _ _ ih (by simp [ugive, known_of_mem ihx, mem_ugive_self])
  | impT _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])
  | @eqT_L p ψ w _ _ ih ihp =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihp, mem_ugive_self])
  | @eqT_R p ψ w _ _ ih ihψ =>
    cases w <;> exact step _ _ _ ih (by simp [ugive, known_of_mem ihψ, mem_ugive_self])
  | iteT _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])
  | iteF _ _ ih ihk => exact step _ _ _ ih (by simp [ugive, known_of_mem ihk, mem_ugive_self])

/-- `unitFact` accepts `(=> b φ)` wherever a term is derived both true and false from `b` true and
`φ` false. -/
theorem unitFact_of_derives {C : List SmtTerm} {b φ x : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (ht : UDerives C [(b, true), (φ, false)] (x, true))
    (hf : UDerives C [(b, true), (φ, false)] (x, false)) :
    unitFact C (.imp b φ) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(b, true), (φ, false)]
  simp only [unitFact, hb, hφ, decide_true, Bool.true_and]
  exact clash_of_mem (ht.mem hcl hsub) (hf.mem hcl hsub)

/-- The disjunct `a` of the failure `ψ`: along disjunctions, conjunctions whose other side holds
where `b` does, and conditionals whose condition is known there. -/
inductive FailPath (C : List SmtTerm) (S : List Lit) : SmtTerm → SmtTerm → Prop
  | refl {a : SmtTerm} : FailPath C S a a
  | orL {x y a : SmtTerm} : FailPath C S x a → FailPath C S (.or x y) a
  | orR {x y a : SmtTerm} : FailPath C S y a → FailPath C S (.or x y) a
  | andL {x y a : SmtTerm} : UDerives C S (y, true) → FailPath C S x a → FailPath C S (.and x y) a
  | andR {x y a : SmtTerm} : UDerives C S (x, true) → FailPath C S y a → FailPath C S (.and x y) a
  | iteT {k x y a : SmtTerm} : UDerives C S (k, true) → FailPath C S x a →
      FailPath C S (.ite k x y) a
  | iteF {k x y a : SmtTerm} : UDerives C S (k, false) → FailPath C S y a →
      FailPath C S (.ite k x y) a

/-- Every disjunct along a path of a false failure is false. -/
theorem FailPath.derives {C : List SmtTerm} {S : List Lit} {ψ a : SmtTerm} (h : FailPath C S ψ a)
    (hψ : UDerives C S (ψ, false)) : UDerives C S (a, false) := by
  induction h with
  | refl => exact hψ
  | orL _ ih => exact ih (.orF_L hψ)
  | orR _ ih => exact ih (.orF_R hψ)
  | andL hy _ ih => exact ih (.andF_L hψ hy)
  | andR hx _ ih => exact ih (.andF_R hψ hx)
  | iteT hk _ ih => exact ih (.iteT hψ hk)
  | iteF hk _ ih => exact ih (.iteF hψ hk)

/-- **Unreachable, by the failures of the query.** Where `C` holds the clause `(not ψ)` of the
failure of an expression of the query and the definition `(= fails a)` of the failure `fails`,
`unitFact` accepts `(=> b (not fails))` wherever `a` is a disjunct of `ψ` along a path whose
conditions are derived where `b` holds. -/
theorem unitFact_unreachable {C : List SmtTerm} {b fails a ψ : SmtTerm}
    (hnf : SmtTerm.not ψ ∈ C) (hdef : SmtTerm.eq fails a ∈ C)
    (hp : FailPath C [(b, true), (.not fails, false)] ψ a)
    (hb : __smtx_typeof b = .Bool) (hf : __smtx_typeof (SmtTerm.not fails) = .Bool) :
    unitFact C (.imp b (.not fails)) = true := by
  have hψ : UDerives C [(b, true), (.not fails, false)] (ψ, false) :=
    .notE (v := true) (.clause hnf)
  have hfa : UDerives C [(b, true), (.not fails, false)] (fails, true) :=
    .notE (v := false) (.base (by simp))
  exact unitFact_of_derives hb hf (.eqT_L (.clause hdef) hfa) (hp.derives hψ)

/-- The terms that unit propagation knows true: those it derives true, `true`, and conjunctions of
such terms. -/
inductive UKnown (C : List SmtTerm) (S : List Lit) : SmtTerm → Prop
  | der {x : SmtTerm} : UDerives C S (x, true) → UKnown C S x
  | tru : UKnown C S (.Boolean true)
  | and {x y : SmtTerm} : UKnown C S x → UKnown C S y → UKnown C S (.and x y)

theorem UKnown.isKnown {C : List SmtTerm} {S R : List Lit} (hcl : UClosed C R) (hsub : S ⊆ R)
    {x : SmtTerm} (h : UKnown C S x) : known R x true = true := by
  induction h with
  | der h => exact known_of_mem (h.mem hcl hsub)
  | tru => unfold known; simp
  | and _ _ ihx ihy => unfold known; simp [ihx, ihy]

/-- The conjunction of terms that propagation derives true is known true. -/
theorem UKnown.foldr_and {C : List SmtTerm} {S : List Lit} :
    ∀ {gs : List SmtTerm}, (∀ g ∈ gs, UDerives C S (g, true)) →
      UKnown C S (gs.foldr .and (.Boolean true))
  | [], _ => .tru
  | _ :: _, h => .and (.der (h _ List.mem_cons_self))
      (UKnown.foldr_and fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- `unitFact` accepts `(=> b φ)` where a clause `(=> k φ)` of `C` has a premise that unit
propagation knows true where `b` is. -/
theorem unitFact_imp {C : List SmtTerm} {b k φ : SmtTerm} (h : SmtTerm.imp k φ ∈ C)
    (hk : UKnown C [(b, true), (φ, false)] k)
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool) :
    unitFact C (.imp b φ) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(b, true), (φ, false)]
  have hkn := hk.isKnown hcl hsub
  have ht : (φ, true) ∈ propagate C [(b, true), (φ, false)] :=
    hcl (.imp k φ, true) (List.mem_append_left _ (List.mem_map_of_mem h)) _
      (by simp [ugive, hkn, mem_ugive_self])
  simp only [unitFact, hb, hφ, decide_true, Bool.true_and]
  exact clash_of_mem ht (hsub (by simp))

end Inox.Rules.Coverage
