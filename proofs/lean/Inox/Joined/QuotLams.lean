/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLamRens
public import Inox.Lowered.QuotientApps
public import Inox.Lowered.QuotientLams
public import Inox.Joined.QuotCaps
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
# The lambdas that a link names by codes, next to quotients

A link of an input with quotients may name lambdas by the codes of their closures (`Link.lc`), where
these capture scalars, tuples of these, sets, maps and constructions of plain sorts of compared types
(`Link.capQ`, `dec_coll`), and function values of the input that the query passes as their codes
(`lamsClosed`, `Link.capsPlain`), and by other names of `Link.lr`, lambdas of the input that are these
up to the names of the variables that they bind. The closures that such lambdas give in environments
whose captured values are lowered to the same values of the query are of one class with the closure in
the environment of these decoded (`lc_caps`), so have one code (`lamAt_code`, `lamRen_code`), and the
graph `lamsBy` that answers the constants of the lambdas with the lowering that their closures share
gives what the lowering asks of the graph of the query (`lamOk_link`), on any source graph `Gs` and
with any codes `C` of the classes of `codesT`. The closures are of the kinds of their dispatchers where
the function values `Cd` of these have them (`hfl`), at captured values of `CapV` or function values of
`Cd`, which are of their types (`hCd`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- The lambda that the signature of such a link names by the constant `c` is one of `Link.lc`, at the
kind of the codes of its dispatcher. -/
theorem lams_closed (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {k : LK}
    (hl : (L.sig R).lams c = some (ps, b, k)) :
    ∃ g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) ∧ k = .code g := by
  obtain ⟨-, -, -, hlm⟩ := lamsClosed_spec h
  simp only [Link.sig, hlm, List.lookup_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at hl
  obtain ⟨⟨ps', b', g⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  refine ⟨g, ?_, rfl⟩
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or]
  exact h1

omit [FunTyping] [ByResults] in
/-- A lambda that the link names by a code is one of `Link.lc` or of `Link.lf`. -/
theorem mem_lcf {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) : (c, ps, b, g) ∈ L.lc ++ L.lf := by
  cases hc : L.lc.lookup c with
  | some q =>
    rw [hc] at hg; cases hg
    exact List.mem_append_left _ (Inox.Lowered.mem_of_lookup hc)
  | none =>
    rw [hc] at hg
    exact List.mem_append_right _ (Inox.Lowered.mem_of_lookup (show L.lf.lookup c = some (ps, b, g) from hg))

omit [FunTyping] [ByResults] in
/-- No binding is kept of the variables that don't occur free in `e`. -/
theorem trim_vars_closed {e : Expr} (h : ∀ y, occurs_free y e = false) :
    ∀ (seen : List Id) (vs : List Binding), trim_vars e seen vs = []
  | _, [] => by simp only [trim_vars]
  | seen, .Binding y _ :: rest => by
    simp only [trim_vars, h, Bool.false_eq_true, false_and, dite_false]
    exact trim_vars_closed h _ rest

omit [FunTyping] in
/-- The variables that a lambda that such a link names by a code has free are those that it captures. -/
theorem lc_free {c : Id} {ps : List Param} {b : Expr} {T : Ty}
    (hwf : LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) T) {y : Id}
    (hy : occurs_free y (.Lambda ps b) = true) : y ∈ ((L.la.lookup c).getD []).map Prod.fst := by
  have := free_lam_closedIn hwf.1 hy
  simpa [Link.laCtx, List.map_map, Function.comp_def] using this

omit [FunTyping] [ByResults] in
theorem forall₂_memL {α β : Type} {P : α → β → Prop} : ∀ {as : List α} {ws : List β},
    List.Forall₂ P as ws → List.Forall₂ (fun a w => a ∈ as ∧ P a w) as ws
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 =>
    .cons ⟨List.mem_cons_self, h1⟩ ((forall₂_memL h2).imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

omit [FunTyping] [ByResults] in
/-- The environment of the values `ws` of the variables `as` binds each to its value. -/
theorem forall₂_zipB {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → (as.map Prod.fst).Nodup →
      List.Forall₂ (fun p w => lookup_var (zipB (as.map Prod.fst) ws) p.1 = .Ok w ∧ P p w) as ws
  | [], [], .nil, _ => .nil
  | q :: as, w :: ws, .cons h1 h2, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine .cons ⟨by simp [zipB, lookup_var], h1⟩ ((forall₂_memL (forall₂_zipB h2 hnd.2)).imp fun p u ⟨hp, hl, hu⟩ => ?_)
    have hne : p.1 ≠ q.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
    refine ⟨?_, hu⟩
    simp only [zipB, List.map_cons, List.zip_cons_cons, lookup_var] at hl ⊢
    rw [dite_eq_right hne]
    exact hl

omit [FunTyping] [ByResults] in
theorem codesAt_of_code {CT : DCodes} {C C' : Codes} (hC : C.code = C'.code) (g : Id) (j : Int) :
    codesAt CT g C j = codesAt CT g C' j := by
  simp only [codesAt, hC]

omit [FunTyping] in
/-- The values `ws` that the query passes for the variables `as`, decoded, are those of each. -/
theorem forall₂_decArgs {cd : Ty → Value → Int} {c : Id} {P : Id × Id → Value → Prop} :
    ∀ {as : List (Id × Id)} {ws : List Value}, List.Forall₂ P as ws →
      List.Forall₂ (fun p d => ∃ w', P p w' ∧ d = L.dec O cd R c p.1 w') as
        (decArgs (L.decs O cd R c as) ws)
  | [], [], .nil => by simp only [Link.decs, List.map_nil, decArgs]; exact .nil
  | _ :: _, w :: _, .cons h1 h2 => by
    simp only [Link.decs, List.map_cons, decArgs]
    exact .cons ⟨w, h1, rfl⟩ (forall₂_decArgs h2)

/-- The variables of scalar types that the lambda of the constant `c` captures (`Link.capKd`) have values of
their kinds in `vs`. -/
abbrev CapKinds (R : InputRead) (L : Link) (c : Id) (vs : List Binding) : Prop :=
  ∀ z k, L.capKd R c z = some k → ∃ w, lookup_var vs z = .Ok w ∧ k.has w

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
omit [FunTyping] [ByResults] in
/-- A base value of a scalar type is of the kind of the values of the type (`valKOf`). -/
theorem valK_of_baseV {T : Ty} (hp : capScalar T = true) {w : Value} (h : baseV T w = true) :
    (valKOf T).has w := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩ <;> cases w <;>
    simp_all [baseV, valKOf, ValK.has, value_in_range] <;> omega

omit [FunTyping] [ByResults] in
/-- The variables of `Link.capKd` are captured variables of scalar types, not passed as codes. -/
theorem capKd_spec {c z : Id} {k : ValK} (h : L.capKd R c z = some k) :
    (∃ q ∈ (L.la.lookup c).getD [], q.1 = z) ∧ L.capG R c z = none ∧ capScalar (L.ltTy c z) = true ∧
      k = valKOf (L.ltTy c z) := by
  unfold Link.capKd at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    cases h
    exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · cases h

/-- **The captured values of the closures of a lambda that such a link names by a code are those that
the query passes for them**: an environment `vs` of values of the variables that the lambda of the
constant `c` captures that are lowered to `ws` binds them, to values of `CapV` or function values of
`Cd`, and has values of one class with the environment of `ws` decoded, where the representatives of
`C` are those of the values of sorts without an equality. -/
theorem lc_caps [KeepsAdmitted O R.program] (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) {c : Id} {ps0 : List Param} {b0 : Expr}
    {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) {C : Codes} {Cd : Vals}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w) {vs : List Binding} {ws : List Value}
    (hws : List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.sig R).lamArgs c) ws) :
    (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
      EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs
        (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)) ∧
      (∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧
        (CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w)) ∧
      CapKinds R L c vs ∧
      CapKinds R L c (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)) := by
  obtain ⟨⟨hlaO, hnd, -⟩, -, -, hcp, -⟩ := lamsClosed_lam h hg
  change List.Forall₂ _ ((L.la.lookup c).getD []) ws at hws
  have key : ∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧ ∃ d,
      lookup_var (zipB (((L.la.lookup c).getD []).map Prod.fst)
        (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)) p.1 = .Ok d ∧
      ∃ T, L.laTy R c p.1 = some T ∧ CSame O R.program (erase T) w d ∧
      (CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) ∧
      ∀ k, L.capKd R c p.1 = some k → k.has w ∧ k.has d := by
    intro p hp
    obtain ⟨d, ⟨w', ⟨w, hw, hH, hV⟩, rfl⟩, hz⟩ := lookup_zipB (forall₂_decArgs hws) hnd p hp
    refine ⟨w, hw, _, hz, ?_⟩
    rcases capQ_spec (capsQ_spec hcp p hp) with ⟨hgN, hq⟩ | ⟨g', hgS, hfn⟩
    · obtain ⟨T, hT⟩ : ∃ T, L.laTy R c p.1 = some T := by
        rcases hlaO p hp with ⟨-, hs⟩ | ⟨_, _, _, hg', -⟩
        · exact Option.isSome_iff_exists.mp hs
        · rw [hgN] at hg'; cases hg'
      obtain ⟨rfl, hTN⟩ := laTy_argN hgN hT
      refine ⟨_, hT, ?_⟩
      by_cases hpl : capPlain (L.ltTy c p.1) = true
      · rw [dec_plain (O := O) (cd := linkCd O R.program) hgN hpl hH hV]
        rw [lamKind_plain hgN] at hH
        obtain ⟨hb, hpr, -, -⟩ := has_plain hpl (has_tdK.mp hH)
        have hc : CVal O R.program (erase (L.ltTy c p.1)) w := by
          rw [capPlain_erase hpl]
          exact val_fo (foTy_plain hpl) (foKeys_plain hpl) (hb _ _)
        refine ⟨.step (cstep_self hc.selfT), .inl (.inl hpr), fun k hk => ?_⟩
        obtain ⟨-, -, hsc, rfl⟩ := capKd_spec hk
        have hk' := valK_of_baseV hsc (has_scalar hsc (has_tdK.mp hH)).1
        exact ⟨hk', hk'⟩
      · -- a set, a map or a construction of a plain sort, passed as its value
        have hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true := by
          rcases hTN with hI | ⟨hS, -⟩
          · rw [hI] at hpl; exact absurd rfl hpl
          · exact hS
        obtain ⟨hs, hcv⟩ := dec_coll off hO hTW hK hS hrep hC hgN (hq.resolve_left hpl) hH hV
        exact ⟨hs, .inl hcv, fun k hk => absurd (capPlain_of_scalar (capKd_spec hk).2.2.1) hpl⟩
    · -- a function value, passed as its code
      have hkk : (L.sig R).lamKind c p.1 = .code g' := by simp only [Link.sig, hgS, hfn]
      rw [hkk] at hH hV
      cases hH with | code hcd =>
      obtain ⟨_, _, _, j, B, hwe, rfl, hj, hb⟩ := vk_code_clo hV
      rw [← hwe] at hb
      rw [codesAt_of_code hC] at hj
      have hu : TypedCodeOf O R.program (linkCd O R.program) (L.dTy R g') w j :=
        ⟨codeOf_codesAt hj hb, codeTy_val (hCd _ _ hcd)⟩
      obtain ⟨Ts, U, happ, hla⟩ : ∃ Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧
          L.laTy R c p.1 = some (.FunctionType Ts U) := by
        rcases hlaO p hp with ⟨hn, -⟩ | ⟨g'', Ts, U, hg'', happ, hla⟩
        · rw [hgS] at hn; cases hn
        · rw [hgS] at hg''; cases hg''; exact ⟨Ts, U, happ, hla⟩
      have hdT : L.dTy R g' = .FunctionType Ts U := by simp only [Link.dTy, happ, Option.getD_some]
      refine ⟨_, hla, ?_, .inr ⟨g', Ts, U, happ, hcd⟩, fun k hk => ?_⟩
      swap
      · obtain ⟨-, hgn, -⟩ := capKd_spec hk
        rw [hgS] at hgn; cases hgn
      have hdec : L.dec O (linkCd O R.program) R c p.1 (.IntV j) =
          decodeT O R.program (linkCd O R.program) (L.dTy R g') j := by simp only [Link.dec, hgS]
      rw [hdec]
      have hs := TypedCodeOf.csame (classCodes_chain hO.toSoundRest) hu (decodeT_spec hu)
      rw [hdT] at hs ⊢
      exact hs
  refine ⟨fun p hp => ?_, fun x T hx => ?_, fun p hp => ?_, fun z k hk => ?_, fun z k hk => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨w, hw, -⟩ := key q hq
    exact ⟨w, hw⟩
  · obtain ⟨q, hq, rfl, hTq⟩ := ibVarTy_map hx
    obtain ⟨w, h1, d, h2, T', hT, hs, -⟩ := key q hq
    rw [hT, Option.getD_some] at hTq
    subst hTq
    exact .inl ⟨w, d, h1, h2, hs⟩
  · obtain ⟨w, hw, -, -, -, -, -, hp, -⟩ := key p hp
    exact ⟨w, hw, hp⟩
  · obtain ⟨⟨q, hq, rfl⟩, -⟩ := capKd_spec hk
    obtain ⟨w, hw, d, -, T, -, -, -, hkw⟩ := key q hq
    exact ⟨w, hw, (hkw k hk).1⟩
  · obtain ⟨⟨q, hq, rfl⟩, -⟩ := capKd_spec hk
    obtain ⟨w, -, d, hd, T, -, -, -, hkw⟩ := key q hq
    exact ⟨d, hd, (hkw k hk).2⟩

omit [FunTyping] in
/-- **The closures of the lambdas that a link names by the constant `c` have one code** at the values of
the variables that they capture, next to quotients: each is a closure of a lambda that the query may name
by codes, one of `Link.lc` or `Link.lf` with the lets of the link around it, or of its other names
(`Link.lr`), or a lambda that is one of these where the type parameters in scope have their types, in an
environment that binds the variables that it captures to values of `CapV` or function values of `Cd`. It
is a function value of the type of the dispatcher, of the code of the function value of the lambda of the
constant with the lets around it (`letsFn`) in the environment of the values `ws` that the query passes
for the variables that it captures. -/
theorem lamAt_code (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    {Gs : Graph} {c : Id} {ws : List Value} {v : Value}
    (hv : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws v) :
    ∃ ps0 b0 g ps b tys vs Ts U, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) ∧
      v = lamClo ps b tys vs ∧
      R.codes (.Lambda ps b) = true ∧
      (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
          (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U)
          (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0
            (zipB (((L.la.lookup c).getD []).map Prod.fst)
              (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws))) := by
  obtain ⟨e, k, ⟨tys, vs⟩, n, hn, hws, he⟩ := hv
  have hds0 : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
  have hds : ∀ Θ, ((L.sig R).at Θ).lamDefs c = (L.ld.lookup c).getD [] := fun Θ => by
    simp only [LSig.at, Link.sig]
  -- the primitive values of the captured variables, and of the lets around the lambda
  have hprim : ∀ {ps0 b0 g}, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) → ∀ {ps b T}
      {vs' : List Binding}, LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) T →
      (∀ y, y ∉ ((L.ld.lookup c).getD []).map Prod.fst → lookup_var vs' y = lookup_var vs y) →
      (∀ y ∈ ((L.ld.lookup c).getD []).map Prod.fst, ∃ w, lookup_var vs' y = .Ok w ∧
        Inox.Encoded.IsPrim w = true) →
      ∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs' y = .Ok w →
        CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w := by
    intro ps0 b0 g hg ps b T vs' hwf h3 h4 y w hy hw
    by_cases hm : y ∈ ((L.ld.lookup c).getD []).map Prod.fst
    · obtain ⟨w', hw', hp⟩ := h4 y hm
      rw [hw] at hw'
      cases hw'
      exact .inl (.inl (primTup_of_prim hp))
    · have hy' : occurs_free y (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) = true := by
        simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hy ⊢
        rcases hy with h1 | ⟨h1, h2⟩
        · exact .inl h1
        · exact .inr ⟨h1, free_letsE h2 hm⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (lc_free hwf hy')
      obtain ⟨w', hw', hpw⟩ := (lc_caps off hO hTW h hg hC hK hrep hCd hws).2.2.1 p hp
      rw [h3 _ hm] at hw
      rw [show env_vars (Env.Env tys vs) = vs from rfl, hw] at hw'
      cases hw'
      exact hpw
  rcases hn with ⟨Θ, ⟨ps0, b0, hl, ⟨ps, b⟩, hren, hq⟩, hTy⟩ | ⟨hty, ps0, b0, hl, rfl⟩
  swap
  · obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
    simp only [env_types] at hty
    subst hty
    rw [hds0] at he
    obtain ⟨hb, hrel, -, hyv, -⟩ := lc_caps off hO hTW h hg hC hK hrep hCd hws
    obtain ⟨vs', h1, h2, h3, h4⟩ := letsPk_eval hO.toSoundRest hpk (tys := []) hyv ps0 b0
    rw [show env_vars (Env.Env [] vs) = vs from rfl] at h1 h2 h3
    rw [h1 O hO.toSoundRest] at he
    cases he
    obtain ⟨Ts, U, hT, hf, hcd, hco, hwf⟩ :=
      lamQ_code hO hEC hTW (absurd · off) h hg (.inl rfl) (.inl rfl) hb hrel (h2 O hO.toSoundRest R.program true 0)
    exact ⟨ps0, b0, g, ps0, b0, [], vs', Ts, U, hg, rfl, hco, hprim hg hwf h3 h4, hT, hf, hcd⟩
  obtain ⟨g, hg, rfl⟩ := lams_closed h hl
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  have hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr := by
    rcases hren with he | he
    · exact .inl he
    · right
      simp only [LSig.at, Link.sig] at he
      obtain ⟨⟨c', q⟩, hqf, hqe⟩ := List.mem_map.mp he
      obtain ⟨hq', hqc⟩ := List.mem_filter.mp hqf
      obtain rfl : c' = c := by simpa using hqc
      obtain rfl : q = (ps, b) := hqe
      exact hq'
  rw [hds] at hq
  obtain ⟨hb, hrel, -, hyv, -⟩ := lc_caps off hO hTW h hg hC hK hrep hCd hws
  rcases hq with ⟨hn, rfl⟩ | ⟨hi, hee, hX, hq⟩
  · obtain ⟨vs', h1, h2, h3, h4⟩ := letsPk_eval hO.toSoundRest hpk (tys := tys) hyv ps b
    rw [show env_vars (Env.Env tys vs) = vs from rfl] at h1 h2 h3
    dsimp only at he
    rw [h1 O hO.toSoundRest] at he
    cases he
    obtain ⟨Ts, U, hT, hf, hcd, hco, hwf⟩ :=
      lamQ_code hO hEC hTW (absurd · off) h hg hr (.inr hn) hb hrel (h2 O hO.toSoundRest R.program true 0)
    exact ⟨ps0, b0, g, ps, b, tys, vs', Ts, U, hg, rfl, hco, hprim hg hwf h3 h4, hT, hf, hcd⟩
  · -- a lambda of the input, so without lets
    have hi' : R.codes e = true := by simpa only [LSig.at, Link.sig, hQ, Bool.false_or] using hi
    obtain ⟨ps', b', rfl⟩ : ∃ ps' b', e = .Lambda ps' b' := by
      cases e <;> first | exact ⟨_, _, rfl⟩ | simp [InputRead.codes] at hi'
    have hnil : (L.ld.lookup c).getD [] = [] := by
      cases hd : (L.ld.lookup c).getD [] with
      | nil => rfl
      | cons d ds => rw [hd] at hq; simp [Inox.TypeSubst.esubst, letsE] at hq
    rw [hnil] at hq hpk ⊢
    simp only [letsE, List.foldr_nil] at hq
    change Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) (.Lambda ps' b') = .Lambda ps b at hq
    have hev0 : eval O R.program true 0 (.Env [] vs) (letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) =
        .Ok (lamClo ps b [] vs) := by rw [hnil]; simp only [letsE, List.foldr_nil, eval]
    obtain ⟨Ts, U, hT, -, hcd, -, hwf⟩ :=
      lamQ_code hO hEC hTW (absurd · off) h hg hr (tys := []) (.inl rfl) hb hrel hev0
    rw [hnil] at hcd hwf
    simp only [letsE, List.foldr_nil] at hwf
    obtain rfl : lamClo ps' b' tys vs = v := by simpa only [fevalA, Result.Ok.injEq] using he
    have hvE : eval O R.program true 0 (.Env tys vs) (.Lambda ps' b') = .Ok (lamClo ps' b' tys vs) := by
      simp only [eval]
    obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val_inst (Θ := Θ) hO hTW (absurd · off) hee hX
      (hq.symm ▸ hwf) hb (envSame_self hrel) hTy hvE
    rw [hq] at hv'
    obtain rfl : lamClo ps b [] vs = v' := by simpa only [eval, env_vars, Result.Ok.injEq] using hv'
    refine ⟨ps0, b0, g, ps', b', tys, vs, Ts, U, hg, rfl, hi', fun y w hy hw => ?_, hT, hf, hc.trans hcd⟩
    rw [← Inox.TypeSubst.occ_inst (σ := Inox.TypeSubst.instS Θ) hee, hq] at hy
    exact hprim hg (by rw [hnil]; exact hwf) (fun _ _ => rfl) (by rw [hnil]; simp) y w hy hw

/-- **The closures of a lambda that the link names by a code have one lowering** at the values `ws` that
the query passes for the variables that it captures, the code of its closure in the environment of these. -/
theorem lamOne_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g))
    (ws : List Value) :
    ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u (.IntV (linkCd O R.program (L.dTy R g)
        (letsFn O R.program ((L.ld.lookup c).getD []) ps b (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)))))
        (linkCT O (linkCd O R.program) R L) := by
  intro u hu
  obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', rfl, -, -, hT, -, hcd⟩ :=
    lamAt_code off hO hEC hTW h hQ hC hK hrep hCd hu
  obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
    have := hg'.symm.trans hg
    simpa using this
  have hdT : L.dTy R g' = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
  obtain ⟨B, hB, hb⟩ := codesAt_cd (O := O) (cd := linkCd O R.program) (R := R) (L := L) (h := g')
    (T := L.dTy R g') linkCT_takes rfl (lamClo ps' b' tys vs)
  have hB' : codesAt (linkCT O (linkCd O R.program) R L) g' (codesT O R.program (linkCd O R.program))
      (linkCd O R.program (L.dTy R g')
        (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)))) = some B := by
    rw [hdT, ← hcd, ← hdT]; exact hB
  exact vk_code_of ((codesAt_of_code hC _ _).trans hB') hb

omit [FunTyping] in
/-- The signature names each lambda of `Link.lc` and `Link.lf` of such a link by its constant. -/
theorem lams_lc (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) :
    (L.sig R).lams c = some (ps, b, .code g) := by
  obtain ⟨-, -, -, hlm⟩ := lamsClosed_spec h
  simp only [Link.sig, hlm, List.lookup_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.none_or]
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or] at hg
  rw [hg]
  rfl

/-- **The graph `lamsBy` answers the constant of a lambda of such a link with the code of the function
value of the lambda with the lets of the link around it (`letsFn`) in the environment of the values that
the query passes for the variables that it captures**, where these are of their kinds. -/
theorem lamBy_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) (hjf : L.jf = []) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) {ws : List Value}
    {vs : List Binding}
    (hws : List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws) :
    lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok (.IntV (linkCd O R.program (L.dTy R g) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws))))) := by
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  obtain ⟨-, -, -, hyv, -⟩ := lc_caps off hO hTW h hg hC hK hrep hCd hws
  obtain ⟨vs', h1, -⟩ := letsPk_eval hO.toSoundRest hpk (tys := []) hyv ps b
  have hat : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws
      (lamClo ps b [] vs') := by
    refine ⟨_, .code g, .Env [] vs, 1, .inr ⟨rfl, ps, b, lams_lc h hg, rfl⟩, hws, ?_⟩
    have hds : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
    rw [hds]
    exact h1 O hO.toSoundRest _ _ _ _
  have hone := lamOne_link (Gs := Gs) off hO hEC hTW h hQ hC hK hrep hCd hg ws
  have hex : ∃ v', ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u v' (linkCT O (linkCd O R.program) R L) := ⟨_, hone⟩
  have hex' : (∃ v', ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u v' (linkCT O (linkCd O R.program) R L)) ∧
      ∃ v, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws v := ⟨hex, _, hat⟩
  simp only [lamBy, eq_true hex', dite_true]
  have hv := hex.choose_spec _ hat
  obtain ⟨-, -, -, j, -, -, hj, -⟩ := vk_code_clo hv
  rw [hj] at hv ⊢
  rw [vk_code_link hjf hv, ← vk_code_link hjf (hone _ hat)]

/-- **The graph answers a function of the query that a lambda is lifted to with values of its type**,
the code of the closure of the lambda in the environment of its arguments decoded, so alike on
arguments that are the same values of Logos. -/
theorem lf_graphTy (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) (hQ : L.quots.isNone = false) (hjf : L.jf = []) {C : Codes} {Cd : Vals}
    {Gs G : Graph} (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w) (hD : DataOk (dataOf r)) {c : Id} {ps : List Param}
    {b : Expr} {g : Id} (hl : L.lf.lookup c = some (ps, b, g)) {s : Sig} (hs : s ∈ freeSigs r)
    (hsn : s.name = c)
    (hG : G c = some (lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g))) :
    GraphTy G (dataOf r) s := by
  obtain ⟨-, hlf, -, -⟩ := lamsClosed_spec h
  obtain ⟨hfc, -⟩ := hlf _ (Inox.Lowered.mem_of_lookup hl)
  obtain ⟨hsg, -, -, -, -, -, -, -, hlc, -⟩ := lfCheck_spec hfc
  obtain ⟨-, -, hret, hqa, hfo⟩ := hsg s hs hsn
  have hl' : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) := by rw [hlc]; exact hl
  have key : ∀ ws v, lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok v → v = .IntV (linkCd O R.program (L.dTy R g) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O (linkCd O R.program) R c ((L.la.lookup c).getD [])) ws)))) := by
    intro ws v hv
    obtain ⟨hall, u, hu⟩ := lamBy_some hv
    have hvu := hall u hu
    obtain ⟨-, -, -, j, -, -, rfl, -⟩ := vk_code_clo hvu
    rw [vk_code_link hjf hvu, vk_code_link hjf (lamOne_link (Gs := Gs) off hO hEC hTW h hQ hC hK hrep hCd hl' ws u hu)]
  rw [← hsn] at hG key
  refine ⟨_, hG, fun vs v hvs hv => ?_⟩
  rw [key vs v hv, hret]
  refine ⟨trivial, fun vs' v' hvs' htr hv' => ?_⟩
  rw [key vs' v' hv', decArgs_congr (trVs_canonDs hD hfo vs vs' _
    (fun T hT => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT; exact hqa p hp)
    (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') htr)]

/-- **The closures of the lambdas that the link names by codes agree**: each is of the kind of its
dispatcher where `Cd` has the function values of the type of the dispatcher whose captured values are
primitive (`hfl`), and those at the same values of the captured variables have the code of the closure
in the environment of these, with any codes `C` of the classes of `codesT`. -/
theorem lamsAgree_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    (hfl : ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
      ∀ ps b, R.codes (.Lambda ps b) = true →
      ∀ tys vs, (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) →
      CodeTy O R L g (lamClo ps b tys vs) → Cd.code g (lamClo ps b tys vs)) :
    LamsAgree (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program where
  has c ps b k hl ws v hv := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', rfl, hco, hcl, hT, hf, -⟩ :=
      lamAt_code off hO hEC hTW h hQ hC hK hrep hCd hv
    obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
      have := hg'.symm.trans hg
      simpa using this
    have hmem : (c, ps0, b0, g') ∈ L.lm ++ (L.lc ++ L.lf) := List.mem_append_right _ (mem_lcf hg)
    exact .code (hfl c ps0 b0 g' hg ps' b' hco tys vs hcl (codeTy_lam hO hTW hT hf hmem))
  one c ps b k hl ws v _ := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    exact ⟨_, lamOne_link off hO hEC hTW h hQ hC hK hrep hCd hg ws⟩

/-- **The constant of a lambda has the code of its closure in the environment of the input**: where the
graph `lamsBy` answers the constant `c` of a lambda of `Link.lc` or `Link.lf` with `v` at what the query passes for the
variables that the lambda captures, which the values of the environment `vs` are lowered to, `v` is a code
that the dispatcher `g` of the lambda takes for its function value with the lets of the link around it
(`letsFn`) in `vs`. The values that the lambda whose body has the lets captures are primitive or
function values of `Cd`. -/
theorem lcVal_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    (hfl : ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
      ∀ ps b, R.codes (.Lambda ps b) = true →
      ∀ tys vs, (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) →
      CodeTy O R L g (lamClo ps b tys vs) → Cd.code g (lamClo ps b tys vs))
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) {ws : List Value}
    {vs : List Binding}
    (hws : List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws)
    {v : Value} (hv : lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok v) :
    R.codes (.Lambda ps b) = true ∧ CapKinds R L c vs ∧
    (∀ y w, occurs_free y (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) = true → lookup_var vs y = .Ok w →
      CapV O R.program w ∨ ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) ∧
    ∃ j, v = .IntV j ∧
      TakesCode (linkCT O (linkCd O R.program) R L) C Cd g j
        (letsFn O R.program ((L.ld.lookup c).getD []) ps b vs) := by
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  obtain ⟨hb, hrel, hpr, hyv, -⟩ := lc_caps off hO hTW h hg hC hK hrep hCd hws
  obtain ⟨vs', h1, h2, -⟩ := letsPk_eval hO.toSoundRest hpk (tys := []) hyv ps b
  obtain ⟨_, _, -, -, -, hco, hwf⟩ :=
    lamQ_code hO hEC hTW (absurd · off) h hg (.inl rfl) (.inl rfl) hb hrel (h2 O hO.toSoundRest R.program true 0)
  have hlf : letsFn O R.program ((L.ld.lookup c).getD []) ps b vs = lamClo ps b [] vs' :=
    letsFn_eq hO (h2 O hO.toSoundRest R.program true 0)
  have hat : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws
      (lamClo ps b [] vs') := by
    refine ⟨_, .code g, .Env [] vs, 1, .inr ⟨rfl, ps, b, lams_lc h hg, rfl⟩, hws, ?_⟩
    have hds : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
    rw [hds]
    exact h1 O hO.toSoundRest _ _ _ _
  rw [hlf]
  refine ⟨hco, hyv, fun y w hy hw => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (lc_free hwf hy)
    obtain ⟨w', hw', hpw⟩ := hpr p hp
    rw [hw] at hw'
    cases hw'
    exact hpw
  · have hH := (lamsAgree_link (Gs := Gs) off hO hEC hTW h hQ hC hK hrep hCd hfl).has c ps b _ (lams_lc h hg) ws _ hat
    obtain ⟨_, _, _, j, B, he, hj, hB, hb⟩ := vk_code_clo ((lamBy_some hv).1 _ hat)
    cases hH with
    | code hH => exact ⟨j, hj, hH, B, hB, he ▸ hb⟩

/-- **The graph that answers the constants of the lambdas by their closures' lowerings gives what the
lowering asks** of the graph of the query, for a link that names lambdas by codes only. -/
theorem lamOk_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs G : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w)
    (hfl : ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
      ∀ ps b, R.codes (.Lambda ps b) = true →
      ∀ tys vs, (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        CapV O R.program w ∨
          ∃ g' Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧ Cd.code g' w) →
      CodeTy O R L g (lamClo ps b tys vs) → Cd.code g (lamClo ps b tys vs))
    (hG : ∀ c ps b k, (L.sig R).lams c = some (ps, b, k) →
      G c = some (lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c k)) :
    LamOk (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs G O R.program :=
  lamOk_lamsBy (lamsAgree_link off hO hEC hTW h hQ hC hK hrep hCd hfl) hG

end

end Inox.Joined
