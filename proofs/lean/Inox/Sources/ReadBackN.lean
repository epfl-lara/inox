/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBack
public import Inox.Sources.InferCongr
import all Inox.Semantics

@[expose] public section

/-!
# Reading back nested quantifiers

The reader (`backExG`) reads a quantifier whose body is a quantifier, `∀ x. ∀ z. q`, as the one
quantifier `∀ x z. q` over the parameters of both. The quantifiers that Inox prints nested
(`PrintableQN`) read back so, as quantifiers over all the parameters of the chain (`chainParams`) of the
body read back under all of them (`chainReads`). Where the flattened quantifier passes
`formulaCheck`, so does the quantifier read back (`forallReadsN`): its body is read under the
parameters of the chain innermost first (`chainCtx`), which `formulaCheck` has outermost first, the
same variables where their names differ, under which `infer` is the same.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh

variable [FunTyping] [FunCodes]

/-! ## Substitutions, composed -/

theorem substConst_cons_eq (p : native_String × SmtType × SmtTerm)
    (ρ : List (native_String × SmtType × SmtTerm)) (s : native_String) (T : SmtType) :
    substConst (p :: ρ) s T = if (p.1 == s && p.2.1 == T) = true then p.2.2 else substConst ρ s T := by
  unfold substConst
  simp only [List.find?]
  cases h : (p.1 == s && p.2.1 == T) <;> simp

theorem substSmt_substConst (σ ρ : List (native_String × SmtType × SmtTerm)) (s : native_String)
    (T : SmtType) : substSmt σ (substConst ρ s T) =
      substConst (ρ.map (fun p => (p.1, p.2.1, substSmt σ p.2.2)) ++ σ) s T := by
  induction ρ with
  | nil => simp [substConst, substSmt]
  | cons p ρ ih =>
    rw [substConst_cons_eq, List.map_cons, List.cons_append, substConst_cons_eq]
    split <;> simp_all

/-- Substituting in a term with constants substituted is substituting for all of them at once. -/
theorem substSmt_comp (σ ρ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) :
    substSmt σ (substSmt ρ t) = substSmt (ρ.map (fun p => (p.1, p.2.1, substSmt σ p.2.2)) ++ σ) t := by
  fun_induction substSmt ρ t <;> simp_all [substSmt, substSmt_substConst]

theorem boundSubst_map (σ : List (native_String × SmtType × SmtTerm))
    (ks : List (native_String × SmtType)) :
    (boundSubst ks).map (fun p => (p.1, p.2.1, substSmt σ p.2.2)) = boundSubst ks := by
  simp [boundSubst, substSmt]

theorem substSmt_exs (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (ks : List (native_String × SmtType)) (t : SmtTerm), substSmt σ (exs ks t) = exs ks (substSmt σ t)
  | [], _ => rfl
  | _ :: ks, t => by simp only [exs, substSmt, substSmt_exs σ ks t]

theorem ReadSubst.append {tl : List native_String} {al : BackHints} {S : List Sig}
    {ρ σ : List (native_String × SmtType × SmtTerm)} (h1 : ReadSubst tl al S ρ)
    (h2 : ReadSubst tl al S σ) : ReadSubst tl al S (ρ ++ σ) where
  reads p hp := (List.mem_append.mp hp).elim (h1.reads p) (h2.reads p)
  notFun p hp := (List.mem_append.mp hp).elim (h1.notFun p) (h2.notFun p)

theorem trM_forall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ps : List Param) (q : Expr) :
    trM D S Γ (.Forall ps q) = .not (exs (ptys D (paramPairs ps)) (.not (substSmt
      (boundSubst (ptys D (paramPairs ps))) (trM D S (paramPairs ps ++ Γ) q)))) := by
  simp only [trM]

/-! ## The chains of quantifiers -/

/-- The parameters of the quantifier `∀ ps. q`, and of the quantifiers that it is the body of, in
turn. -/
def chainParams : List Param → Expr → List Param
  | ps, .Forall ps2 q2 => ps ++ chainParams ps2 q2
  | ps, _ => ps

/-- The body of the innermost quantifier of a chain. -/
def chainBody : Expr → Expr
  | .Forall _ q2 => chainBody q2
  | q => q

/-- The variables of the parameters of a chain of quantifiers, innermost first, as the body of the
innermost has them. -/
def chainCtx : List Param → Expr → List (Id × Ty)
  | ps, .Forall ps2 q2 => chainCtx ps2 q2 ++ paramPairs ps
  | ps, _ => paramPairs ps

theorem paramPairs_append : ∀ (ps qs : List Param), paramPairs (ps ++ qs) = paramPairs ps ++ paramPairs qs
  | [], _ => rfl
  | .Param _ _ :: ps, qs => by simp only [List.cons_append, paramPairs, paramPairs_append ps qs]

theorem flatCtx_of {ps : List Param} {q : Expr} (h : ∀ ps2 q2, q ≠ .Forall ps2 q2) :
    chainCtx ps q = paramPairs ps := by
  cases q <;> first | rfl | exact absurd rfl (h _ _)

theorem flatCtx_perm (ps : List Param) (q : Expr) : (paramPairs (chainParams ps q)).Perm (chainCtx ps q) := by
  fun_induction chainParams ps q with
  | case1 ps ps2 q2 ih =>
    simp only [chainCtx, paramPairs_append]
    exact (ih.append_left _).trans List.perm_append_comm
  | case2 ps q hq =>
    rw [flatCtx_of (fun a b e => by subst e; exact hq a b rfl)]

theorem not_forall_of_infer {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {q : Expr} {k : K}
    (h : infer D S Γ q = some k) : ∀ ps2 q2, q ≠ .Forall ps2 q2 := by
  rintro ps2 q2 rfl
  simp [infer] at h

theorem flatP_of {ps : List Param} {q : Expr} (h : ∀ ps2 q2, q ≠ .Forall ps2 q2) : chainParams ps q = ps := by
  cases q <;> first | rfl | exact absurd rfl (h _ _)

theorem flatB_of {q : Expr} (h : ∀ ps2 q2, q ≠ .Forall ps2 q2) : chainBody q = q := by
  cases q <;> first | rfl | exact absurd rfl (h _ _)

/-- What the parameters `ps` of a printed quantifier must be: some, of types that read back as
themselves, named after no call, no function value of the hints and no function of `S`. -/
structure QuantParamsOk (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (ps : List Param) : Prop where
  ne : ps ≠ []
  tys : ∀ p ∈ paramPairs ps, tyOf tl (trT D p.2) = p.2
  notCall : ∀ p ∈ paramPairs ps, al.calls.contains (nm p.1) = false
  notHinted : ∀ p ∈ paramPairs ps, al.vars.lookup p.1 = none
  notFun : ∀ p ∈ paramPairs ps, ∀ s ∈ S, p.1 ≠ s.name

/-- The chain of quantifiers `∀ ps. q` that Inox prints, under the variables `Γ` and the
substitution `σ` of the quantifiers around it: its parameters are fine (`QuantParamsOk`), and its body is
a quantifier of such a chain, or a printable Boolean. -/
inductive PrintableQN (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) :
    List (Id × Ty) → List (native_String × SmtType × SmtTerm) → List Param → Expr → Prop where
  | leaf {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)} {ps : List Param}
      {q : Expr} : QuantParamsOk tl al D S ps →
      Printable tl al D S (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps)) ++ σ) q →
      infer D S (paramPairs ps ++ Γ) q = some .bool → PrintableQN tl al D S Γ σ ps q
  | nest {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)} {ps ps2 : List Param}
      {q2 : Expr} : QuantParamsOk tl al D S ps →
      PrintableQN tl al D S (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps)) ++ σ) ps2 q2 →
      PrintableQN tl al D S Γ σ ps (.Forall ps2 q2)

section
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}

/-- The reading of the existential quantifiers of the bound variables `ks` over the negation of a
term that reads as a quantifier: those of its parameters too. -/
theorem backExG_exs_forall (gl : List native_String) {Y : SmtTerm} {ps' : List Param} {q' : Expr}
    (hY : backG tl al gl Y = .Forall ps' q') :
    ∀ ks : List (native_String × SmtType), backExG tl al gl (exs ks (.not Y)) =
      (ks.map (fun k => Param.Param (idOf k.1) (tyOf tl k.2)) ++ ps', q')
  | [] => by simp only [exs, backExG, hY, List.map_nil, List.nil_append]
  | k :: ks => by simp only [exs, backExG, backExG_exs_forall gl hY ks, List.map_cons, List.cons_append]

theorem QuantParamsOk.bound (h : QuantParamsOk tl al D S ps) : BoundOk al S (ptys D (paramPairs ps)) := by
  constructor
  · intro k hk s hs e
    simp only [ptys, List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact h.notFun p hp s hs (nm_inj e)
  · intro k hk
    simp only [ptys, List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    rw [idOf_nm]; exact h.notHinted p hp

theorem QuantParamsOk.readsBack {Γ : List (Id × Ty)} (hR : ReadsBack tl al D S Γ)
    (h : QuantParamsOk tl al D S ps) : ReadsBack tl al D S (paramPairs ps ++ Γ) :=
  hR.bind (fun p hp => by rw [← h.tys p hp]; exact tyUnsigned_tyOf tl _) h.notCall h.notHinted

/-- The printed term of a chain of quantifiers, under the substitution `σ`, reads back as the
quantifier over all of their parameters (`chainParams`), of a body of the fragment under them. -/
theorem chainReads : ∀ {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}
    {ps : List Param} {q : Expr}, PrintableQN tl al D S Γ σ ps q → ReadsBack tl al D S Γ →
    ReadSubst tl al S σ → ∃ q', backG tl al al.calls (substSmt σ (trM D S Γ (.Forall ps q))) =
      .Forall (chainParams ps q) q' ∧ infer D S (chainCtx ps q ++ Γ) q' = some .bool := by
  intro Γ σ ps q h
  induction h with
  | @leaf Γ σ ps q hp hq hi =>
    intro hR hσ
    have hR' := hp.readsBack hR
    have hσ' := hp.bound.readSubst.append hσ
    obtain ⟨hi', -, hpe, -, -, -, hnt⟩ := readsAs hR' hσ' hq hi
    have hnf := not_forall_of_infer hi
    rw [flatP_of hnf, flatCtx_of hnf]
    rw [trM_forall]
    simp only [substSmt, substSmt_exs, substSmt_comp, boundSubst_map]
    generalize substSmt (boundSubst (ptys D (paramPairs ps)) ++ σ) (trM D S (paramPairs ps ++ Γ) q) = b
      at hi' hpe hnt
    have hb1 : ∀ ps q, backG tl al al.calls b ≠ .Forall ps q := fun ps q e => by
      simp only [back] at hnt; rw [e] at hnt; simp [noForallTop, isForall, forallOf] at hnt
    have hb2 : ∀ p ps q, backG tl al al.calls b ≠ .PropImplies p (.Forall ps q) := fun p ps q e => by
      simp only [back] at hpe; rw [e] at hpe; simp [BackHints.propE] at hpe
    refine ⟨backG tl al al.calls b, ?_, hi'⟩
    obtain ⟨⟨x, T⟩, ps0, rfl⟩ : ∃ p ps0, ps = p :: ps0 := by
      cases ps with
      | nil => exact absurd rfl hp.ne
      | cons p ps0 => exact ⟨p, ps0, rfl⟩
    simp only [paramPairs, ptys, List.map_cons, exs]
    rw [backG_not_exists]
    have := backExG_exs (tl := tl) (al := al) al.calls hb1 hb2 (ptys D (paramPairs ps0))
    simp only [ptys] at this
    rw [this]
    have hps := params_readBack (tl := tl) (D := D) (.Param x T :: ps0) hp.tys
    simp only [paramPairs, ptys, List.map_cons] at hps
    exact congrArg (fun ps => Expr.Forall ps (backG tl al al.calls b)) hps
  | @nest Γ σ ps ps2 q2 hp _ ih =>
    intro hR hσ
    obtain ⟨q', hY, hi⟩ := ih (hp.readsBack hR) (hp.bound.readSubst.append hσ)
    refine ⟨q', ?_, by simpa only [chainCtx, List.append_assoc] using hi⟩
    rw [trM_forall]
    simp only [substSmt, substSmt_exs, substSmt_comp, boundSubst_map]
    generalize substSmt (boundSubst (ptys D (paramPairs ps)) ++ σ)
      (trM D S (paramPairs ps ++ Γ) (.Forall ps2 q2)) = Y at hY
    obtain ⟨⟨x, T⟩, ps0, rfl⟩ : ∃ p ps0, ps = p :: ps0 := by
      cases ps with
      | nil => exact absurd rfl hp.ne
      | cons p ps0 => exact ⟨p, ps0, rfl⟩
    simp only [paramPairs, ptys, List.map_cons, exs]
    rw [backG_not_exists]
    have := backExG_exs_forall (tl := tl) (al := al) al.calls hY (ptys D (paramPairs ps0))
    simp only [ptys] at this
    rw [this]
    have hps := params_readBack (tl := tl) (D := D) (.Param x T :: ps0) hp.tys
    simp only [paramPairs, ptys, List.map_cons] at hps
    simp only [chainParams, List.cons_append]
    rw [← List.cons_append, hps, List.cons_append]

/-- The names of the parameters that `formulaCheck` accepts differ. -/
theorem formulaCheck_nodup {Γ : List (Id × Ty)} {ps : List Param} {q : Expr}
    (h : formulaCheck D S Γ (.Forall ps q) = true) : ((paramPairs ps).map Prod.fst).Nodup := by
  match ps, h with
  | [], _ => simp [paramPairs]
  | [.Param x T], _ => simp [paramPairs]
  | .Param x T :: p2 :: rest, h =>
    simp only [formulaCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2

/-- **The round trip of the chains of quantifiers.** The term that Inox prints of a chain of
quantifiers reads back as a quantifier that `formulaCheck` accepts, where it accepts the
quantifier over all the parameters of the chain. -/
theorem forallReadsN {Γ : List (Id × Ty)} (hR : ReadsBack tl al D S Γ)
    {ps : List Param} {q : Expr} (hq : PrintableQN tl al D S Γ [] ps q)
    (hf : formulaCheck D S Γ (.Forall (chainParams ps q) (chainBody q)) = true) :
    ∃ ps' q', back tl al (trM D S Γ (.Forall ps q)) = .Forall ps' q' ∧
      formulaCheck D S Γ (.Forall ps' q') = true := by
  obtain ⟨q', h1, h2⟩ := chainReads hq hR (ReadSubst.nil tl al S)
  rw [substSmt_nil] at h1
  refine ⟨_, q', h1, ?_⟩
  have hb := (formulaCheck_forall hf).2.2
  have hl := lookup_perm (flatCtx_perm ps q) (formulaCheck_nodup hf) Γ
  rw [formulaCheck_body ((infer_congr_lookup hl q').trans (h2.trans hb.symm))]
  exact hf

end

end Inox.Bridge
