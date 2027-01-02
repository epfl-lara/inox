/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvEquiv
public import Inox.Joined.LamsGeneric
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas that evaluation comes to, across a match

Expressions that match (`pair_expr`) come to matching lambdas: if the evaluation of `e1` comes to a
lambda (`LamIn`), that of a matching `e2` that type checks comes to a lambda that matches it, in
contexts that give the variables that the match pairs the same erased types (`CRel`)
(`lamIn_pair`). The subexpressions that evaluation comes to match one to one (`pair_valKids`), and
the values of matching `Let`s have the same types, which the type check of the semantics gives
(`letsPair_of`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.QEquiv (CRel join_iff pairs_if_iff)

section
variable {ta tb : List TypeBinding}

/-- `a` and `b` match under `rho`, by pairs among `ps`. -/
def PairIn (ta tb : List TypeBinding) (rho ps : List IdPair) (a b : Expr) : Prop :=
  ∃ qs, pair_expr ta tb rho a b = some qs ∧ ∀ q ∈ qs, q ∈ ps

theorem PairIn.of {rho ps qs : List IdPair} {a b : Expr} (h : pair_expr ta tb rho a b = some qs)
    (hm : ∀ q ∈ qs, q ∈ ps) : PairIn ta tb rho ps a b := ⟨qs, h, hm⟩

theorem PairIn.mono {rho ps ps' : List IdPair} {a b : Expr} (h : PairIn ta tb rho ps a b)
    (hs : ∀ q ∈ ps, q ∈ ps') : PairIn ta tb rho ps' a b :=
  let ⟨qs, hq, hm⟩ := h; ⟨qs, hq, fun q h => hs q (hm q h)⟩

theorem forall₂_mono {R S : Expr → Expr → Prop} (H : ∀ a b, R a b → S a b) :
    ∀ {es fs : List Expr}, List.Forall₂ R es fs → List.Forall₂ S es fs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (H _ _ h) (forall₂_mono H t)

theorem forall₂_mem_rel {R : Expr → Expr → Prop} {a : Expr} :
    ∀ {es fs : List Expr}, List.Forall₂ R es fs → a ∈ es → ∃ b ∈ fs, R a b
  | _, _, .nil, h => by cases h
  | _, _, .cons hr t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, r⟩ := forall₂_mem_rel t h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

theorem pair_exprs_kids {rho : List IdPair} : ∀ {es fs : List Expr} {ps : List IdPair},
    pair_exprs ta tb rho es fs = some ps → List.Forall₂ (PairIn ta tb rho ps) es fs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [pair_exprs] at h
  | _ :: _, [], _, h => by simp [pair_exprs] at h
  | e :: es, f :: fs, ps, h => by
    simp only [pair_exprs, join_iff] at h
    obtain ⟨xs, ys, h1, h2, rfl⟩ := h
    exact .cons ⟨xs, h1, fun q hq => List.mem_append_left _ hq⟩
      (forall₂_mono (fun _ _ h => h.mono fun q hq => List.mem_append_right _ hq)
        (pair_exprs_kids h2))

theorem pair_entries_kids {rho : List IdPair} : ∀ {es fs : List ExprPair} {ps : List IdPair},
    pair_entries ta tb rho es fs = some ps →
      List.Forall₂ (PairIn ta tb rho ps) (es.flatMap fun | .ExprPair a b => [a, b])
        (fs.flatMap fun | .ExprPair a b => [a, b])
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [pair_entries] at h
  | .ExprPair _ _ :: _, [], _, h => by simp [pair_entries] at h
  | .ExprPair a b :: es, .ExprPair c d :: fs, ps, h => by
    simp only [pair_entries, join_iff] at h
    obtain ⟨xs, ys, ⟨xa, xb, ha, hb, rfl⟩, h2, rfl⟩ := h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact .cons ⟨xa, ha, fun q hq => by simp [hq]⟩ (.cons ⟨xb, hb, fun q hq => by simp [hq]⟩
      (forall₂_mono (fun _ _ h => h.mono fun q hq => by simp [hq]) (pair_entries_kids h2)))

set_option maxHeartbeats 8000000 in
/-- The subexpressions that the evaluation of matching expressions comes to match one to one. -/
theorem pair_valKids {rho ps : List IdPair} {e f : Expr} (h : pair_expr ta tb rho e f = some ps) :
    List.Forall₂ (PairIn ta tb rho ps) (valKids e) (valKids f) := by
  cases e <;> unfold pair_expr at h <;> (split at h) <;> (try (cases h; done)) <;>
    simp only [valKids] <;>
    (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq] at h) <;>
    (try casesm* ∃ _, _, _ ∧ _) <;> subst_vars <;>
    first
      | exact .nil
      | exact pair_exprs_kids ‹_›
      | exact forall₂_mono (fun _ _ h => h.mono fun q hq => by simp [hq]) (pair_exprs_kids ‹_›)
      | exact forall₂_mono (fun _ _ h => h.mono fun q hq => by simp [hq]) (pair_entries_kids ‹_›)
      | (refine .cons (PairIn.of ‹pair_expr _ _ _ _ _ = some _› fun q hq => by simp [hq]) ?_
         first
          | exact forall₂_mono (fun _ _ h => h.mono fun q hq => by simp [hq]) (pair_exprs_kids ‹_›)
          | exact forall₂_mono (fun _ _ h => h.mono fun q hq => by simp [hq]) (pair_entries_kids ‹_›)
          | (repeat' (refine .cons (PairIn.of ‹pair_expr _ _ _ _ _ = some _› fun q hq => by simp [hq]) ?_))
            exact .nil)

theorem pair_lambda_inv {rho ps : List IdPair} {qs : List Param} {b f : Expr}
    (h : pair_expr ta tb rho (.Lambda qs b) f = some ps) : ∃ qs' c, f = .Lambda qs' c := by
  unfold pair_expr at h; split at h
  · exact ⟨_, _, rfl⟩
  · cases h

theorem pair_let_inv {rho ps : List IdPair} {y : Id} {a c f : Expr}
    (h : pair_expr ta tb rho (.Let y a c) f = some ps) :
    ∃ y' a' c' xs ys, f = .Let y' a' c' ∧ pair_expr ta tb rho a a' = some xs ∧
      pair_expr ta tb (.IdPair y y' :: rho) c c' = some ys ∧ ps = xs ++ ys := by
  unfold pair_expr at h; split at h
  · obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    exact ⟨_, _, _, xs, ys, rfl, h1, h2, rfl⟩
  · cases h

theorem forall₂_mem_rel' {R : Expr → Expr → Prop} {b : Expr} :
    ∀ {es fs : List Expr}, List.Forall₂ R es fs → b ∈ fs → ∃ a ∈ es, R a b
  | _, _, .nil, h => by cases h
  | _, _, .cons hr t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, r⟩ := forall₂_mem_rel' t h
      exact ⟨a, List.mem_cons_of_mem _ ha, r⟩

/-- What the second of two matching expressions assumes matches what the first one does. -/
theorem assumed_pair {p f : Expr} (h : Assumed p f) : ∀ {rho ps : List IdPair} {e : Expr},
    pair_expr ta tb rho e f = some ps → ∃ q rho' ps', Assumed q e ∧ pair_expr ta tb rho' q p = some ps' := by
  induction h with
  | here =>
    intro rho ps e h
    cases e <;> unfold pair_expr at h <;> try exact (by cases h)
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    exact ⟨_, _, _, .here, h1⟩
  | kid ha _ ih =>
    intro rho ps e h
    obtain ⟨a, ha', qs, hq, -⟩ := forall₂_mem_rel' (pair_valKids h) ha
    obtain ⟨q, r, s, h1, h2⟩ := ih hq
    exact ⟨q, r, s, .kid ha' h1, h2⟩
  | letA _ ih =>
    intro rho ps e h
    cases e <;> unfold pair_expr at h <;> try exact (by cases h)
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    obtain ⟨q, r, s, h1, h2⟩ := ih h1
    exact ⟨q, r, s, .letA h1, h2⟩
  | letB _ ih =>
    intro rho ps e h
    cases e <;> unfold pair_expr at h <;> try exact (by cases h)
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    obtain ⟨q, r, s, h1, h2⟩ := ih h2
    exact ⟨q, r, s, .letB h1, h2⟩
  | lam _ ih =>
    intro rho ps e h
    cases e <;> unfold pair_expr at h <;> try exact (by cases h)
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_iff.1 h
    obtain ⟨q, r, s, h1, h2⟩ := ih h2
    exact ⟨q, r, s, .lam h1, h2⟩

theorem pair_error_inv {rho ps : List IdPair} {e : Expr} (h : pair_expr ta tb rho e .Error = some ps) :
    e = .Error := by
  cases e <;> first | rfl | (unfold pair_expr at h; simp at h)

theorem isError_iff {e : Expr} : isError e = true ↔ e = .Error := by
  cases e <;> simp [isError]

theorem tcE_let_inv {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {y : Id} {a c : Expr}
    {T : Ty} (h : tcE cs ss GT σ Γ (.Let y a c) = some T) :
    ∃ U, tcE cs ss GT σ Γ a = some U ∧ tcE cs ss GT σ ((y, U) :: Γ) c = some T := by
  simp only [tcE] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

theorem eCtx_cons (x : Id) (T : Ty) (Γ : List (Id × Ty)) :
    eCtx ((x, T) :: Γ) = .Param x (erase T) :: eCtx Γ := rfl

/-- The values of matching `Let`s that type check, in contexts related by the match, have one
type up to erasure. -/
def LetsPair (P : Program) (GT GT' : List (Callee × List Ty × List Ty × Ty)) (σ σ' : List (Id × Ty))
    (ta tb : List TypeBinding) : Prop :=
  ∀ (rho ps : List IdPair) (a1 a2 : Expr) (Γ1 Γ2 : List (Id × Ty)) (U1 U2 : Ty),
    pair_expr ta tb rho a1 a2 = some ps → CRel rho ps (eCtx Γ1) (eCtx Γ2) →
    tcE (pCs P) (pSs P) GT σ Γ1 a1 = some U1 → tcE (pCs P) (pSs P) GT' σ' Γ2 a2 = some U2 →
    erase U1 = erase U2

/-- The variable of the first expression that a pair pairs. -/
def _root_.Inox.Semantics.IdPair.fst : IdPair → Id
  | .IdPair a _ => a

/-- The variable of the second expression that a pair pairs. -/
def _root_.Inox.Semantics.IdPair.snd : IdPair → Id
  | .IdPair _ b => b

variable {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} {σ σ' : List (Id × Ty)}

/-- The lambdas that the evaluation of an expression comes to, the evaluation of a matching one
that type checks comes to as well: matching lambdas, which type check, under a match `rho'` of
their contexts by pairs among those of the match of the expressions, in contexts related by `rho'`
as the starting ones are by `rho`, for the pairs `Q`. The context of the first lambda extends the
starting one with the variables that `rho'` adds to `rho`. -/
theorem lamIn_pair_of (HT : LetsPair P GT GT' σ σ' ta tb) {Q : List IdPair} :
    ∀ {Γ1 : List (Id × Ty)} {e1 : Expr} {Δ1 : List (Id × Ty)} {ps1 : List Param} {b1 : Expr},
    LamIn P GT σ Γ1 e1 Δ1 ps1 b1 →
    ∀ {rho ps : List IdPair} {e2 : Expr} {Γ2 : List (Id × Ty)} {T2 : Ty},
    pair_expr ta tb rho e1 e2 = some ps → (∀ q ∈ ps, q ∈ Q) → CRel rho Q (eCtx Γ1) (eCtx Γ2) →
    tcE (pCs P) (pSs P) GT' σ' Γ2 e2 = some T2 →
    ∃ Δ2 ps2 b2 rho' ps', LamIn P GT' σ' Γ2 e2 Δ2 ps2 b2 ∧
      pair_expr ta tb rho' (.Lambda ps1 b1) (.Lambda ps2 b2) = some ps' ∧ (∀ q ∈ ps', q ∈ ps) ∧
      CRel rho' Q (eCtx Δ1) (eCtx Δ2) ∧
      (∃ T, tcE (pCs P) (pSs P) GT' σ' Δ2 (.Lambda ps2 b2) = some T) ∧
      ∃ D D2 R, Δ1 = D ++ Γ1 ∧ Δ2 = D2 ++ Γ2 ∧ rho' = R ++ rho ∧ D.map Prod.fst = R.map IdPair.fst ∧
        D2.map Prod.fst = R.map IdPair.snd := by
  intro Γ1 e1 Δ1 ps1 b1 hin
  induction hin with
  | lam =>
    intro rho ps e2 Γ2 T2 hp _ hc ht
    obtain ⟨qs, c, rfl⟩ := pair_lambda_inv hp
    exact ⟨_, _, _, rho, ps, .lam, hp, fun _ h => h, hc, ⟨_, ht⟩, [], [], [], rfl, rfl, rfl, rfl, rfl⟩
  | kid ha hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨a2, ha2, qs, hq, hm⟩ := forall₂_mem_rel (pair_valKids hp) ha
    have hne : isError a2 = false := by
      cases h : isError a2
      · rfl
      · rw [isError_iff] at h; subst h
        have := lamIn_not_error hin
        rw [pair_error_inv hq] at this; cases this
    obtain ⟨U, hU⟩ := tcE_kid ht ha2 hne
    obtain ⟨Δ2, ps2, b2, rho', ps', h1, h2, h3, h4, h5, h6⟩ :=
      ih hq (fun q h => hQ q (hm q h)) hc hU
    exact ⟨Δ2, ps2, b2, rho', ps', .kid ha2 h1, h2, fun q h => hm q (h3 q h), h4, h5, h6⟩
  | @letV Γ Δ y a c U ps b ha hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨y', a', c', xs, ys, rfl, h1, h2, rfl⟩ := pair_let_inv hp
    obtain ⟨U', hU', hc'⟩ := tcE_let_inv ht
    have hE := HT rho xs _ _ _ _ _ _ h1 (hc.mono fun q h => hQ q (List.mem_append_left _ h)) ha hU'
    have hc2 : CRel (.IdPair y y' :: rho) Q (eCtx ((y, U) :: Γ)) (eCtx ((y', U') :: Γ2)) := by
      rw [eCtx_cons, eCtx_cons, ← hE]; exact hc.cons _ _ _
    obtain ⟨Δ2, ps2, b2, rho', ps', r1, r2, r3, r4, r5, D, D2, R, rfl, rfl, rfl, hDR, hDR2⟩ :=
      ih h2 (fun q h => hQ q (List.mem_append_right _ h)) hc2 hc'
    exact ⟨_, ps2, b2, _, ps', .letV hU' r1, r2, fun q h => List.mem_append_right _ (r3 q h),
      r4, r5, D ++ [(y, U)], D2 ++ [(y', U')], R ++ [.IdPair y y'], by simp, by simp, by simp,
      by simp [hDR, IdPair.fst], by simp [hDR2, IdPair.snd]⟩
  | letA hin ih =>
    intro rho ps e2 Γ2 T2 hp hQ hc ht
    obtain ⟨y', a', c', xs, ys, rfl, h1, h2, rfl⟩ := pair_let_inv hp
    obtain ⟨U', hU', -⟩ := tcE_let_inv ht
    obtain ⟨Δ2, ps2, b2, rho', ps', r1, r2, r3, r4, r5, r6⟩ :=
      ih h1 (fun q h => hQ q (List.mem_append_left _ h)) hc hU'
    exact ⟨Δ2, ps2, b2, rho', ps', .letA r1, r2, fun q h => List.mem_append_left _ (r3 q h),
      r4, r5, r6⟩

/-- The type check of the semantics gives the values of matching `Let`s one type, for type checks
whose instances agree with one list of instances and whose substitutions agree with the type
environments of the match. -/
theorem letsPair_of {O : Oracle} (hO : O.SoundRest) {gt : List Inst} (hg : GoodInsts P gt)
    (hA : InstAgree GT (instL gt)) (hA' : InstAgree GT' (instL gt)) (hag : TyAgree σ ta)
    (hag' : TyAgree σ' tb) : LetsPair P GT GT' σ σ' ta tb := by
  intro rho ps a1 a2 Γ1 Γ2 U1 U2 hp hc h1 h2
  have hσ : ∀ {σ : List (Id × Ty)} {tys : List TypeBinding}, TyAgree σ tys →
      SubstAgree σ (ctxL (env_subst O tys)) := fun {σ tys} hag T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  obtain ⟨gt', -, hA2, H⟩ := exists_variants hg (Inox.QEquiv.subPair_env hO ta tb) a1 a2
  have e := H rho ps (eCtx Γ1) (eCtx Γ2) hp hc
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  simp only [pCs, pSs] at h1 h2
  rw [type_of_eq fs cs ss is eqs fx gt' _ a1 (Nat.lt_succ_self _),
    type_of_eq fs cs ss is eqs fx gt' _ a2 (Nat.lt_succ_self _), eCtx_eq, eCtx_eq,
    tcE_mono_of (instAgree_trans hA hA2) (hσ hag) a1 (ctxAgree_erase Γ1) U1 h1,
    tcE_mono_of (instAgree_trans hA' hA2) (hσ hag') a2 (ctxAgree_erase Γ2) U2 h2] at e
  cases e; rfl

/-- `lamIn_pair_of`, for the type checks of `letsPair_of`. -/
theorem lamIn_pair {O : Oracle} (hO : O.SoundRest) {gt : List Inst} (hg : GoodInsts P gt)
    (hA : InstAgree GT (instL gt)) (hA' : InstAgree GT' (instL gt)) (hag : TyAgree σ ta)
    (hag' : TyAgree σ' tb) {Q rho ps : List IdPair} {Γ1 Γ2 Δ1 : List (Id × Ty)} {e1 e2 : Expr}
    {ps1 : List Param} {b1 : Expr} {T2 : Ty}
    (hin : LamIn P GT σ Γ1 e1 Δ1 ps1 b1) (hp : pair_expr ta tb rho e1 e2 = some ps)
    (hQ : ∀ q ∈ ps, q ∈ Q) (hc : CRel rho Q (eCtx Γ1) (eCtx Γ2))
    (ht : tcE (pCs P) (pSs P) GT' σ' Γ2 e2 = some T2) :
    ∃ Δ2 ps2 b2 rho' ps', LamIn P GT' σ' Γ2 e2 Δ2 ps2 b2 ∧
      pair_expr ta tb rho' (.Lambda ps1 b1) (.Lambda ps2 b2) = some ps' ∧ (∀ q ∈ ps', q ∈ ps) ∧
      CRel rho' Q (eCtx Δ1) (eCtx Δ2) ∧
      (∃ T, tcE (pCs P) (pSs P) GT' σ' Δ2 (.Lambda ps2 b2) = some T) ∧
      ∃ D D2 R, Δ1 = D ++ Γ1 ∧ Δ2 = D2 ++ Γ2 ∧ rho' = R ++ rho ∧ D.map Prod.fst = R.map IdPair.fst ∧
        D2.map Prod.fst = R.map IdPair.snd :=
  lamIn_pair_of (letsPair_of hO hg hA hA' hag hag') hin hp hQ hc ht

end

end Inox.Joined
