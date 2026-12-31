/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLink
public import Inox.Joined.CapEnv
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
# The lambdas that a link of an input with quotients names by one code

A link that `lamsClosed` accepts names each lambda of `Link.lc` by the code of its closures, and may
name others by the same constant (`Link.lr`): lambdas of the input that are that of the constant up to
the names of the variables that they bind, or once simplified (`lrCheck`). The closures of each, in an environment of the
variables that they capture, have the code of the closure of the lambda of the constant in an
environment of values of one class with these, at the type of its dispatcher (`lamRen_code`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (mapBind mapCaps lookup_mapBind)

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The closure of the lambda `ps ↦ b` in the environment of `tys` and `vs`. -/
abbrev lamClo (ps : List Param) (b : Expr) (tys : List TypeBinding) (vs : List Binding) : Value :=
  .ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))

omit [FunTyping] in
/-- A lambda that type checks in the context of a constant of no captured variables has no free
variables. -/
theorem lamWf_closed {c : Id} {ps : List Param} {b : Expr} {T : Ty}
    (hwf : LamWf R (L.laCtx R c []) (.Lambda ps b) T) : ∀ y, occurs_free y (.Lambda ps b) = false := by
  intro y
  cases hy : occurs_free y (.Lambda ps b) with
  | false => rfl
  | true =>
    have := free_lam_closedIn hwf.1 (z := y) (by
      simp only [occurs_free, occurs_free_params, param_ids, mem_id, Bool.not_false, Bool.true_and,
        Bool.false_or]
      exact hy)
    simp [Link.laCtx] at this

/-- The closures of a lambda that type checks in the context of a constant of no captured variables,
where no type is bound or it names no type parameter, are function values of its type, of the code of its
closure in the empty environment. -/
theorem lamWf_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {c : Id}
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hwf : LamWf R (L.laCtx R c []) (.Lambda ps b) (.FunctionType Ts U))
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (.Lambda ps b)) (vs : List Binding) :
    (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
        (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps b [] []) := by
  have hev : ∀ tys vs, eval O R.program true 0 (.Env tys vs) (.Lambda ps b) =
      .Ok (lamClo ps b tys vs) := fun _ _ => by simp only [eval]
  obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val (vs2 := []) hO hTW hR hwf
    (fun p hp => by simp [Link.laCtx] at hp) (fun x T hx => by simp [Link.laCtx, ibVarTy] at hx)
    hty (hev tys vs)
  simp only [eval, Result.Ok.injEq] at hv'
  subst hv'
  exact ⟨hf, hcd⟩

omit [FunTyping] [ByResults] in
theorem capture_nil (ps : List Param) (b : Expr) : capture (.Env [] []) (.Lambda ps b) = .Env [] [] := by
  simp only [capture, trim_vars, sort_bindings]

omit [FunTyping] [ByResults] in
/-- The kinds of the variables that the lets don't bind. -/
theorem letKd_not_mem {y : Id} : ∀ {ds : List (Id × Expr)} (kd : Id → Option ValK), y ∉ ds.map Prod.fst →
    letKd kd ds y = kd y
  | [], _, _ => rfl
  | (x, e) :: ds, kd, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [letKd, letKd_not_mem _ h.2]
    simp [h.1]

omit [FunTyping] [ByResults] in
/-- **The lets of `letsPk` around a lambda have primitive values**, the same with every sound oracle, in
every program, with any graph and fuel, where the variables of the kinds `kd` have values of these: the
value of the lets around the lambda is the closure of the lambda in the environment that binds them, and
that in the environment whose values `q` replaces, which keeps the primitive ones, is the closure whose values
`q` replaces. The variables that the lets bind are of the kinds of `letKd`. -/
theorem letsPk_eval {O0 : Oracle} (h0 : O0.SoundRest) {q : Value → Value}
    (hq : ∀ w, Inox.Encoded.IsPrim w = true → q w = w) : ∀ {kd : Id → Option ValK} {ds : List (Id × Expr)},
    letsPk kd ds = true → ∀ {tys : List TypeBinding} {vs : List Binding},
    (∀ z k, kd z = some k → ∃ w, lookup_var vs z = .Ok w ∧ k.has w ∧ q w = w) → ∀ (ps : List Param) (b : Expr),
    ∃ vs', (∀ (O : Oracle), O.SoundRest → ∀ A G P n,
        fevalA A G O P n (.Env tys vs) (letsE ds (.Lambda ps b)) = .Ok (G.clo (lamClo ps b tys vs'))) ∧
      (∀ (O : Oracle), O.SoundRest → ∀ P g n,
        eval O P g n (.Env tys vs) (letsE ds (.Lambda ps b)) = .Ok (lamClo ps b tys vs')) ∧
      (∀ (O : Oracle), O.SoundRest → ∀ P n,
        eval O P true n (.Env tys (vs.map (mapBind q))) (letsE ds (.Lambda ps b)) =
          .Ok (lamClo ps b tys (vs'.map (mapBind q)))) ∧
      (∀ y, y ∉ ds.map Prod.fst → lookup_var vs' y = lookup_var vs y) ∧
      (∀ y ∈ ds.map Prod.fst, ∃ w, lookup_var vs' y = .Ok w ∧ Inox.Encoded.IsPrim w = true ∧ ∃ κ, letKd kd ds y = some κ ∧ κ.has w)
  | _, [], _, tys, vs, _, ps, b =>
    ⟨vs, fun _ _ _ _ _ _ => by simp only [letsE, List.foldr_nil, fevalA],
      fun _ _ _ _ _ => by simp only [letsE, List.foldr_nil, eval],
      fun _ _ _ _ => by simp only [letsE, List.foldr_nil, eval],
      fun _ _ => rfl, by simp⟩
  | kd, (x, e) :: ds, hk, tys, vs, hy, ps, b => by
    simp only [letsPk] at hk
    split at hk
    · next κ hκ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hne, hds⟩ := hk
      obtain ⟨w, hw, hev, hfe⟩ := pkind_value (env := .Env tys vs)
        (fun z k hz => let ⟨w, h1, h2, _⟩ := hy z k hz; ⟨w, h1, h2⟩) hκ h0
      have hy' : ∀ z k, (fun y => if y = x then some κ else kd y) z = some k →
          ∃ w', lookup_var (.Binding x w :: vs) z = .Ok w' ∧ k.has w' ∧ q w' = w' := by
        intro z k hz
        by_cases hzx : z = x
        · subst hzx
          simp only [ite_true, Option.some.injEq] at hz
          subst hz
          exact ⟨w, by simp [lookup_var], hw, hq w (ValK.prim hne hw)⟩
        · simp only [hzx, ite_false] at hz
          obtain ⟨w', h1, h2⟩ := hy z k hz
          exact ⟨w', by simpa [lookup_var, hzx] using h1, h2⟩
      obtain ⟨vs', h1, h2, h2', h3, h4⟩ := letsPk_eval h0 hq hds (tys := tys) hy' ps b
      refine ⟨vs', fun O hO A G P n => ?_, fun O hO P g n => ?_, fun O hO P n => ?_, fun y hyn => ?_, fun y hym => ?_⟩
      · simp only [letsE, List.foldr_cons, fevalA, hfe O hO A G P n]
        exact h1 O hO A G P n
      · simp only [letsE, List.foldr_cons, eval, hev O hO P g n]
        exact h2 O hO P g n
      · have hv : eval O P true n (.Env tys (vs.map (mapBind q))) e = .Ok w := by
          rw [Inox.Local.eval_local (v2 := vs) fun z hz => ?_]
          · exact hev O hO P true n
          · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (pkind_free e kd (by simp [hκ]) z hz)
            obtain ⟨u, hu, -, hqu⟩ := hy z k hk
            rw [lookup_mapBind, hu]; simp only [hqu]
        simp only [letsE, List.foldr_cons, eval, hv, env_bind]
        have := h2' O hO P n
        simpa only [letsE, List.map_cons, mapBind, hq w (ValK.prim hne hw)] using this
      · simp only [List.map_cons, List.mem_cons, not_or] at hyn
        rw [h3 y hyn.2]
        simp [lookup_var, hyn.1]
      · simp only [List.map_cons, List.mem_cons] at hym
        by_cases hmem : y ∈ ds.map Prod.fst
        · simpa only [letKd, hκ] using h4 y hmem
        · rcases hym with rfl | hym
          · refine ⟨w, by rw [h3 _ hmem]; simp [lookup_var], ValK.prim hne hw, κ, ?_, hw⟩
            rw [letKd, letKd_not_mem _ hmem]
            simp [hκ]
          · exact absurd hym hmem
    · cases hk

omit [FunTyping] [ByResults] in
/-- **The lets of `letsPk` around a lambda, moved into it, run its body**: they bind values `ls` in front of
the environment `vs`, the closure of the lambda with the lets around it, where `q` replaces the captured values, is that in the
environment of these, and where no let binds or reads a parameter of the lambda (`letsIn`), the body of
the lambda in the environment of these and of bindings `bs` of the parameters has the values of the
lets around it in that of `bs` and `vs`, with any graph. -/
theorem letsPk_run {O : Oracle} {P : Program} (hO : O.Sound) {q : Value → Value}
    (hq : ∀ w, Inox.Encoded.IsPrim w = true → q w = w) {ps : List Param} {b : Expr} :
    ∀ {kd : Id → Option ValK} {ds : List (Id × Expr)}, letsPk kd ds = true → letsIn ps ds = true →
    ∀ {vs : List Binding}, (∀ z k, kd z = some k → ∃ w, lookup_var vs z = .Ok w ∧ k.has w ∧ q w = w) →
    ∃ ls : List Binding,
      (∀ n, eval O P true n (.Env [] (vs.map (mapBind q))) (letsE ds (.Lambda ps b)) =
        .Ok (lamClo ps b [] ((ls ++ vs).map (mapBind q)))) ∧
      (∀ y, y ∉ ds.map Prod.fst → lookup_var (ls ++ vs) y = lookup_var vs y) ∧
      (∀ y ∈ ds.map Prod.fst, ∃ w, lookup_var (ls ++ vs) y = .Ok w ∧ Inox.Encoded.IsPrim w = true ∧ ∃ κ, letKd kd ds y = some κ ∧ κ.has w) ∧
      (∀ z w, Binding.Binding z w ∈ ls → z ∈ ds.map Prod.fst) ∧
      ∀ (Gs : Graph) (bs : List Binding), (∀ z v, Binding.Binding z v ∈ bs → z ∈ param_ids ps) →
        ∀ m w, feval Gs O P m (.Env [] (ls ++ (bs ++ vs))) b = .Ok w →
          feval Gs O P m (.Env [] (bs ++ vs)) (letsE ds b) = .Ok w
  | _, [], _, _, vs, _ =>
    ⟨[], fun _ => by simp only [letsE, List.foldr_nil, eval, List.nil_append], fun _ _ => rfl,
      by simp, by simp, fun _ _ _ _ _ h => by simpa only [letsE, List.foldr_nil, List.nil_append] using h⟩
  | kd, (x, a) :: ds, hk, hin, vs, hy => by
    simp only [letsPk] at hk
    split at hk
    · next κ hκ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hne, hds⟩ := hk
      simp only [letsIn, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hin
      obtain ⟨⟨hx, ha⟩, hin⟩ := hin
      obtain ⟨w, hw, hev, hfe⟩ := pkind_value (env := .Env [] vs)
        (fun z k hz => let ⟨w, h1, h2, _⟩ := hy z k hz; ⟨w, h1, h2⟩) hκ hO.toSoundRest
      have hy' : ∀ z k, (fun y => if y = x then some κ else kd y) z = some k →
          ∃ w', lookup_var (.Binding x w :: vs) z = .Ok w' ∧ k.has w' ∧ q w' = w' := by
        intro z k hz
        by_cases hzx : z = x
        · subst hzx
          simp only [ite_true, Option.some.injEq] at hz
          subst hz
          exact ⟨w, by simp [lookup_var], hw, hq w (ValK.prim hne hw)⟩
        · simp only [hzx, ite_false] at hz
          obtain ⟨w', h1, h2⟩ := hy z k hz
          exact ⟨w', by simpa [lookup_var, hzx] using h1, h2⟩
      obtain ⟨ls, h1, h3, h4, h6, h5⟩ := letsPk_run (P := P) (ps := ps) (b := b) hO hq hds
        (by simpa only [letsIn, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] using hin) hy'
      have hxp : x ∉ param_ids ps := fun h => by rw [mem_id_iff.mpr h] at hx; cases hx
      -- the bindings of the parameters don't bind `x`
      have hsw : ∀ (bs : List Binding), (∀ z v, Binding.Binding z v ∈ bs → z ∈ param_ids ps) → ∀ z,
          lookup_var (.Binding x w :: (bs ++ vs)) z = lookup_var (bs ++ .Binding x w :: vs) z := by
        intro bs hbs z
        by_cases hzx : z = x
        · subst hzx
          rw [lookup_append_not_mem fun v hv => hxp (hbs _ _ hv)]
          simp [lookup_var]
        · simp only [lookup_var, hzx, dite_false]
          exact lookup_append_congr bs (by simp [lookup_var, hzx])
      refine ⟨ls ++ [.Binding x w], fun n => ?_, fun y hyn => ?_, fun y hym => ?_, fun z v hz => ?_,
        fun Gs bs hbs m u hb => ?_⟩
      · have hv : eval O P true n (.Env [] (vs.map (mapBind q))) a = .Ok w := by
          rw [Inox.Local.eval_local (v2 := vs) fun z hz => ?_]
          · exact hev O hO.toSoundRest P true n
          · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (pkind_free a kd (by simp [hκ]) z hz)
            obtain ⟨u, hu, -, hqu⟩ := hy z k hk
            rw [lookup_mapBind, hu]; simp only [hqu]
        simp only [letsE, List.foldr_cons, eval, hv, env_bind]
        have := h1 n
        simpa only [letsE, List.append_assoc, List.singleton_append, List.map_cons, mapBind,
          hq w (ValK.prim hne hw)] using this
      · simp only [List.map_cons, List.mem_cons, not_or] at hyn
        rw [List.append_assoc, List.singleton_append, h3 y hyn.2]
        simp [lookup_var, hyn.1]
      · rw [List.append_assoc, List.singleton_append]
        simp only [List.map_cons, List.mem_cons] at hym
        by_cases hmem : y ∈ ds.map Prod.fst
        · simpa only [letKd, hκ] using h4 y hmem
        · rcases hym with rfl | hym
          · refine ⟨w, by rw [h3 _ hmem]; simp [lookup_var], ValK.prim hne hw, κ, ?_, hw⟩
            rw [letKd, letKd_not_mem _ hmem]
            simp [hκ]
          · exact absurd hym hmem
      · simp only [List.mem_append, List.mem_singleton, Binding.Binding.injEq] at hz
        rcases hz with hz | ⟨rfl, -⟩
        · exact List.mem_cons_of_mem _ (h6 z v hz)
        · exact List.mem_cons_self
      · have hav : feval Gs O P m (.Env [] (bs ++ vs)) a = .Ok w := by
          rw [Inox.FLocal.feval_local (v2 := vs)]
          · exact hfe O hO.toSoundRest _ _ _ _
          · intro z hz
            exact lookup_append_not_mem fun v hv => by
              rw [ha z (hbs _ _ hv)] at hz
              cases hz
        simp only [letsE, List.foldr_cons, fevalA, hav, env_bind]
        rw [Inox.FLocal.feval_local (v2 := bs ++ .Binding x w :: vs) (fun z _ => hsw bs hbs z)]
        refine h5 Gs bs hbs m u ?_
        rw [← hb]
        refine Inox.FLocal.feval_local (fun z _ => ?_) _
        simp only [List.append_assoc, List.singleton_append]
        exact lookup_append_congr ls (hsw bs hbs z).symm
    · cases hk

/-- **The lambdas that a link of `lamsClosed` names by one constant have one code** over values of one
class of the variables that they capture: a lambda of the constant `c` of `Link.lc` or `Link.lf` without
lets around it, or one of its other names of `Link.lr`, is a lambda of the input that the query may name
by codes, which type checks in the context of the captured variables, and its closures in an environment
`vs1` of these, where no type is bound or it names no type parameter, are function values of the type of
the dispatcher of the constant, of the code of the closure of the lambda of the constant in an
environment `vs2` of values of one class with those of `vs1`. -/
theorem lamRen_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    (h : lamsClosed R r L = true) {c : Id} {ps0 ps : List Param} {b0 b : Expr} {g : Id}
    (hld : L.ld.lookup c = none)
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) (hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr)
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (.Lambda ps b)) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hrel : EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs1 vs2) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs1) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs1)
          (lamClo ps b tys vs1))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs1) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps0 b0 [] vs2) ∧
      R.codes (.Lambda ps b) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  obtain ⟨-, -, hlr, hlm⟩ := lamsClosed_spec h
  obtain ⟨⟨-, -, -, Ts, U, hT, hwf0, -⟩, -, -, -, hcodes0, -⟩ := lamsClosed_lam h hg
  rw [hld] at hwf0
  simp only [Option.getD_none, Inox.Lowered.letsE, List.foldr_nil] at hwf0
  have clo : ∀ ps b tys vs, eval O R.program true 0 (.Env tys vs) (.Lambda ps b) =
      .Ok (lamClo ps b tys vs) := fun _ _ _ _ => by simp only [eval]
  rcases hr with he | hmr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val hO hTW hR hwf0 hb hrel hty (clo ps b tys vs1)
    simp only [eval, Result.Ok.injEq] at hv'
    subst hv'
    exact ⟨Ts, U, hT, hf, hcd, hcodes0, hwf0⟩
  · obtain ⟨hrc, hcodes, -⟩ := hlr _ hmr
    have hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, g) := by
      simp only [hlm, List.lookup_nil]; exact hg
    obtain ⟨-, Ts1, U1, hT1, ha, hwf⟩ := lrCheck_spec hrc hl
    obtain ⟨rfl, rfl⟩ : Ts = Ts1 ∧ U = U1 := by
      have := hT.symm.trans hT1
      simpa using this
    have hf := (lamWf_val hO hTW hR hwf hb hrel hty (clo ps b tys vs1)).1
    have hf1 := (lamWf_val hO hTW hR hwf hb hrel (.inl rfl) (clo ps b [] vs1)).1
    obtain ⟨hf0, m, v', hv', hcd⟩ := lamWf_val hO hTW hR hwf0 hb hrel (.inl rfl) (clo ps0 b0 [] vs1)
    simp only [eval, Result.Ok.injEq] at hv'
    subst hv'
    refine ⟨Ts, U, hT, hf, Eq.trans (chainCodeT_eq (.trans
      (.step ⟨CVal.selfT ⟨hf.1.2, hf.2⟩, CVal.selfT ⟨hf1.1.2, hf1.2⟩, .inr (by
        rcases hty with rfl | hty
        · exact Inox.Equivalent.eqv_refl _
        · exact ev_lam_tys hty tys [] _)⟩)
      (lamAlike_csame hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) ha (envSame_vals hb hrel)
        (CVal.selfT ⟨hf1.1.2, hf1.2⟩) (CVal.selfT ⟨hf0.1.2, hf0.2⟩)))) hcd, hcodes, hwf⟩

omit [FunTyping] [ByResults] in
/-- A variable that an expression has free, and that no let of `ds` binds, is free in the lets of `ds`
around it. -/
theorem free_letsE {y : Id} {e : Expr} (hy : occurs_free y e = true) :
    ∀ {ds : List (Id × Expr)}, y ∉ ds.map Prod.fst → occurs_free y (letsE ds e) = true
  | [], _ => by simpa [letsE] using hy
  | (x, v) :: ds, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    have := free_letsE hy (ds := ds) hn.2
    simp only [letsE, List.foldr_cons] at this ⊢
    simp [occurs_free, hn.1, this]

/-- **The lambda of a constant of a link of `lamsClosed` with the lets of the link around it has one code**
over values of one class of the variables that it captures: its closures in an environment `vs1` of
these, where no type is bound or it names no type parameter, are function values of the type of the
dispatcher of the constant, of the code of the function value of the lambda with the lets around it
(`letsFn`) in an environment `vs2` of values of one class with those of `vs1`. The lambda whose body has
the lets type checks in the context of the captured variables. -/
theorem lamLets_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    (h : lamsClosed R r L = true) {c : Id} {ps0 : List Param} {b0 : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) {tys : List TypeBinding}
    (hty : tys = [] ∨ NoTyParams (letsE ((L.ld.lookup c).getD []) (.Lambda ps0 b0))) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hrel : EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs1 vs2) {n : Int} {v : Value}
    (hv : eval O R.program true n (.Env tys vs1) (letsE ((L.ld.lookup c).getD []) (.Lambda ps0 b0)) = .Ok v) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) v ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) v v)) ∧
      linkCd O R.program (.FunctionType Ts U) v =
        linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 vs2) ∧
      R.codes (.Lambda ps0 b0) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (.Lambda ps0 (letsE ((L.ld.lookup c).getD []) b0)) (.FunctionType Ts U) := by
  obtain ⟨⟨-, -, -, Ts, U, hT, hwfE, hwf'⟩, -, -, -, hcodes0, -⟩ := lamsClosed_lam h hg
  obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val hO hTW hR hwfE hb hrel hty hv
  exact ⟨Ts, U, hT, hf, by rw [hcd, letsFn_eq hO hv'], hcodes0, hwf'⟩

/-- **The lambdas that a link of `lamsClosed` names by one constant have one code** over values of one
class of the variables that they capture, with the lets of the link around them: those of `lamLets_code`
and `lamRen_code`, whose lambdas of `Link.lr` are of constants of `Link.lc`, without lets. -/
theorem lamQ_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    (h : lamsClosed R r L = true) {c : Id} {ps0 ps : List Param} {b0 b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) (hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr)
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (letsE ((L.ld.lookup c).getD []) (.Lambda ps b)))
    {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hrel : EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs1 vs2) {n : Int} {v : Value}
    (hv : eval O R.program true n (.Env tys vs1) (letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) = .Ok v) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) v ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) v v)) ∧
      linkCd O R.program (.FunctionType Ts U) v =
        linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 vs2) ∧
      R.codes (.Lambda ps b) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U) := by
  rcases hr with he | hmr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact lamLets_code hO hTW hR h hg hty hb hrel hv
  · obtain ⟨-, -, hlr, -⟩ := lamsClosed_spec h
    obtain ⟨-, -, hsome⟩ := hlr _ hmr
    obtain ⟨-, -, hlcl, -⟩ := lamsClosed_lam h hg
    have hld : L.ld.lookup c = none := hlcl (by simpa using hsome)
    rw [hld] at hv hty ⊢
    simp only [Option.getD_none, letsE, List.foldr_nil, eval, Result.Ok.injEq] at hv hty ⊢
    subst hv
    obtain ⟨Ts, U, hT, hf, hcd, hco, hwf⟩ := lamRen_code hO hTW hR h hld hg (.inr hmr) hty hb hrel
    exact ⟨Ts, U, hT, hf, by rw [letsFn_nil hO]; exact hcd, hco, hwf⟩

end

end Inox.Joined
