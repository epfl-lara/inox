/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
public import Inox.Joined.Inhabited
public import Inox.Joined.WitVals
public import Inox.Joined.Link
public import Inox.Joined.WitLink
import all Inox.FEval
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
# Checking the extensions of an input by arguments where function values differ

`diffsCheckP R ds` checks of each definition of `ds` that it is that of two expressions of the
input, variables or lambdas, of one type of function values of parameters of `ToldR` and
results of `extTyOf` (`sideTy`), that are variables that the input says differ (`neqIn`) or whose parameters are of types
that have values, and that its variables are fresh: then the solutions of `R` extend to solutions of `R.addVarsL ds` (`diffsOkP_of_check`), whose values of
the arguments are where the two function values differ if they do (`diffsHold_at`), so that `R` has
no solution where the extension has none (`no_solution_withWits`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The definition `d` extends `R` by arguments where two expressions of the input differ: `f` and
`g` have function values of parameters `Ts`, of `ToldR`, and results `U` of `extTyOf` (`sideTy`), which
have values
at every argument where functions are total (`sideTotal`, or since the classes go by results); the variables `ws` are distinct, one for
each parameter, and fresh. -/
def diffTyCheck [ByResults] (R : InputRead) (d : DiffDef) : Bool :=
  sideTy R d.f (.FunctionType d.Ts d.U) && sideTy R d.g (.FunctionType d.Ts d.U) &&
  (!R.total || ByResults.on || sideTotal R d.f d.Ts d.U && sideTotal R d.g d.Ts d.U) &&
  d.Ts.all (toldTy (!R.total) ByResults.on R.ctors R.sorts) &&
  extTyOf (!R.total) ByResults.on R.ctors R.sorts d.U &&
  tyEq 100 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
  decide d.ws.Nodup && d.ws.length == d.Ts.length &&
  d.ws.all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
    R.query.all (fun q => !occurs_free w q) &&
    R.vars.all fun p => !occurs_free_type w (R.tyOf p.1 p.2)

/-- The input says that the function variables of `d` differ. -/
def diffNeq (R : InputRead) (d : DiffDef) : Bool :=
  match d.f, d.g with
  | .Variable f, .Variable g => neqIn R f g
  | _, _ => false

/-- `inhabited` at some depth up to 100, from the smallest: the check of a datatype takes time
exponential in the depth where it has a constructor with several fields of the datatype. -/
def hasValue (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (List.range 100).any fun n => inhabited false cs ss n T

theorem hasValue_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, Inhab O P T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabited_typed hO hTW (pt := false) (by simp) n T hn

/-- `hasValue_typed`, with a value that the oracle needs to admit. -/
theorem hasValue_typedR {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, InhabR O P false T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabitedR_typed hO hTW (pt := false) (by simp) n [] false T hn

/-- The definition `d` is of `diffTyCheck`, of variables that the input says differ or whose
parameters are of types that have values. -/
def diffStepCheckP [ByResults] (R : InputRead) (d : DiffDef) : Bool :=
  diffTyCheck R d && (diffNeq R d || d.Ts.all (hasValue R.ctors R.sorts))

/-- What `diffTyCheck` gives of a definition in every solution of `R`: as `DiffStepP`, where the
values of `f` and `g` aren't extensionally equal if the input says that they differ. -/
theorem diffTy_of_check [ByResults] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    (hE : IsExt R.program) {d : DiffDef}
    (h : diffTyCheck R d = true) :
    (∀ T ∈ d.Ts, ToldR R.program T) ∧ ExtT O R.program d.U ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
    FreshFor R d.ws ∧
    ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
      feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
      feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
      CVal O R.program (.FunctionType d.Ts d.U) fv ∧ CVal O R.program (.FunctionType d.Ts d.U) gv ∧
      (diffNeq R d = true → O.ext_equal R.program fv gv = false) ∧
      (R.total = true → ∀ ys, CVals O R.program d.Ts ys →
        (∃ a, Has O R.program fv ys a) ∧ ∃ c, Has O R.program gv ys c) := by
  simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, htot⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
  have hTs' : ∀ T ∈ d.Ts, ToldR R.program T := fun T h => by
    simp only [ToldR, partFns_program]; exact hTs T h
  have hU' : ExtT O R.program d.U := extT_of_extTy hO hTW (fun on => (hR on).told) <| by
    simp only [extTy, partFns_program]; exact hU
  refine ⟨hTs', hU', hnd, hlen, fun w hw => ?_, fun vs hsol bs hbs => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfr w hw
    exact ⟨by simpa using h1, h2, h3, h4⟩
  obtain ⟨fv, hf, hfT⟩ := side_value hO hTW hsol hbs hR hsf
  obtain ⟨gv, hg, hgT⟩ := side_value hO hTW hsol hbs hR hsg
  refine ⟨0, fv, gv, hf 0, hg 0, hfT, hgT,
    fun hne => ?_, fun ht ys hys => ?_⟩
  · -- they differ, as the input says
    unfold diffNeq at hne
    split at hne
    rotate_left
    · cases hne
    next f' g' hf' hg' =>
    have hfl := hf 0
    have hgl := hg 0
    rw [hf'] at hfl
    rw [hg'] at hgl
    simp only [fevalA, env_vars] at hfl hgl
    simp only [neqIn, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hne
    obtain ⟨q, hqm, p, hp, hpe⟩ := hne
    obtain ⟨-, bs', hbs', hq⟩ := hsol
    rw [hbs] at hbs'
    cases hbs'
    obtain ⟨n, hn⟩ := hq q hqm
    obtain ⟨x, y, hx, hy, hxy⟩ := neqT_ok q hn p hp
    simp only [env_vars] at hx hy
    rcases hpe with rfl | rfl
    · rw [hfl] at hx; rw [hgl] at hy
      cases hx; cases hy
      exact hxy
    · rw [hgl] at hx; rw [hfl] at hy
      cases hx; cases hy
      cases he : O.ext_equal R.program fv gv
      · rfl
      · rw [ext_symm hO hTW hEC hE
          (.fn (argsVal_toldR hO hTW (fun on => (hR on).told) hTs') hU') hfT hgT he] at hxy; cases hxy
  · by_cases on : ByResults.on
    · have hP : TotalFns R.program := by simp [InputRead.program, ht, TotalFns]
      exact ⟨val_total on hP hfT hys, val_total on hP hgT hys⟩
    simp only [ht, on, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_eq_true] at htot
    have hsh := fun T hm => told_sh (P := R.program) (T := T)
      (by simpa only [ToldR, Told, on, Bool.or_false] using hTs' T hm)
      (by simp [InputRead.program, ht, partFns])
    exact ⟨side_total hO hTW ht hsol hbs (sideTy_vars hsf) htot.1 (hf 0) hsh hys.1,
      side_total hO hTW ht hsol hbs (sideTy_vars hsg) htot.2 (hg 0) hsh hys.1⟩

/-! ## The definitions of the witnesses, and the theorem through them

The extension of the input is that by the arguments alone (`addVarsL`), whose values are, if the
two variables differ, where their applications do (`DiffAt`): one of them has no value and the other
has one, or both have values that differ, which is the only case where functions are total. -/

/-- `diffStepCheckP` of each definition, in the input extended by the arguments of those before
it. -/
def diffsCheckP [ByResults] (R : InputRead) : List DiffDef → Bool
  | [] => true
  | d :: ds => diffStepCheckP R d && diffsCheckP (R.addVars d.ws d.Ts) ds

/-- The expressions and the variables of the definition `d`, as `Link.dw` has them. -/
def DiffDef.dw (d : DiffDef) : Expr × Expr × List Id × Ty :=
  (d.f, d.g, d.ws, .FunctionType d.Ts d.U)

/-- The expression of the input that the link `L` lowers to the variable `y` of the query, of a
function value: a variable or a lambda. -/
def Link.sideOf (L : Link) (y : Id) : Option Expr :=
  match L.pre y with
  | some x => some (.Variable x)
  | none => ((L.lm ++ L.lc).lookup y).map fun (ps, b, _) => .Lambda ps b

/-- `sideOf`, where the variables `ws` are arguments of the witnesses that are defined already. -/
def Link.sideIn (L : Link) (ws : List Id) (y : Id) : Option Expr :=
  if ws.contains y then some (.Variable y) else L.sideOf y

/-- The definition of the arguments `ws` of a witness, where the function values that the link `L`
lowers to `y` and `z` differ, in the input `R` extended by the arguments `known`: where it is of
`diffStepCheckP`. -/
def witDiff [ByResults] (R : InputRead) (L : Link) (known : List Id) (w : Id × Id × List Id) :
    Option DiffDef :=
  match L.sideIn known w.1, L.sideIn known w.2.1 with
  | some f, some g =>
    match (tcE R.ctors R.sorts (instL (lamGt R f)) [] (sideCtx R f) f).map erase with
    | some (.FunctionType Ts U) => some ⟨f, g, w.2.2, Ts, U⟩
    | _ => none
  | _, _ => none

/-- The definitions of the witnesses `ps` that are steps, each in the input extended by those before
it, and those that are none of them yet, whose function values may be arguments of later ones: in one
pass. -/
def diffPass [ByResults] (L : Link) : InputRead → List Id → List (Id × Id × List Id) →
    List DiffDef × List (Id × Id × List Id)
  | _, _, [] => ([], [])
  | R, known, w :: ps => match witDiff R L known w with
    | some d => if diffStepCheckP R d then
        let q := diffPass L (R.addVars d.ws d.Ts) (d.ws ++ known) ps
        (d :: q.1, q.2)
      else
        let q := diffPass L R known ps
        (q.1, w :: q.2)
    | none =>
      let q := diffPass L R known ps
      (q.1, w :: q.2)

/-- The definitions of `n` passes over the witnesses `ps`, until one takes none. -/
def diffPasses [ByResults] (L : Link) : Nat → InputRead → List Id → List (Id × Id × List Id) →
    List DiffDef
  | 0, _, _, _ => []
  | n + 1, R, known, ps =>
    let q := diffPass L R known ps
    if q.1.isEmpty then [] else
      q.1 ++ diffPasses L n (R.addVarsL q.1) (q.1.flatMap (·.ws) ++ known) q.2

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`: of each witness whose function values are those of expressions of the input
(`Link.sideOf`) or arguments of other witnesses, of a type of function values. -/
def witDiffs [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) : List DiffDef :=
  if !R.extEq then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let ps := (witFsC r (dataOf r) (sigsR r) Γ ++
      witTsOf r (dataOf r) (sigsR r) Γ).map fun w =>
    (w.2.2.1.1, w.2.2.2.1.1, w.2.2.2.2.map Prod.fst)
  diffPasses L ps.length R [] ps

theorem diffPass_ok [ByResults] (L : Link) : ∀ (ps : List (Id × Id × List Id)) (R : InputRead)
    (known : List Id), diffsCheckP R (diffPass L R known ps).1 = true
  | [], _, _ => rfl
  | w :: ps, R, known => by
    unfold diffPass
    split
    · split
      · next h => simp only [diffsCheckP, h, diffPass_ok L ps, Bool.and_self]
      · exact diffPass_ok L ps R known
    · exact diffPass_ok L ps R known

theorem diffsCheckP_append [ByResults] : ∀ (ds es : List DiffDef) (R : InputRead),
    diffsCheckP R ds = true → diffsCheckP (R.addVarsL ds) es = true → diffsCheckP R (ds ++ es) = true
  | [], _, _, _, h => h
  | d :: ds, es, R, h, h' => by
    simp only [diffsCheckP, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, diffsCheckP_append ds es _ h.2 h'⟩

theorem diffPasses_ok [ByResults] (L : Link) : ∀ (n : Nat) (R : InputRead) (known : List Id)
    (ps : List (Id × Id × List Id)), diffsCheckP R (diffPasses L n R known ps) = true
  | 0, _, _, _ => rfl
  | n + 1, R, known, ps => by
    unfold diffPasses
    dsimp only
    split
    · rfl
    · exact diffsCheckP_append _ _ _ (diffPass_ok L ps R known) (diffPasses_ok L n _ _ _)

theorem witDiffs_ok [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) :
    diffsCheckP R (witDiffs R r L) = true ∧ (witDiffs R r L = [] ∨ R.extEq = true) := by
  unfold witDiffs
  split
  · exact ⟨rfl, .inl rfl⟩
  · next h => exact ⟨diffPasses_ok _ _ _ _ _, .inr (by simpa using h)⟩

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names, and are where the function values of the definitions differ if they do. Those that are
function values are applied through the graph of their type. -/
def Link.addWits (L : Link) (ds : List DiffDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w)
    ψ := L.ψ ++ ds.flatMap fun d => (d.ws.zip d.Ts).filterMap fun (w, T) =>
      if isFunArrow T then (fnTyGraph L.fg T).map (w, ·) else none
    dw := ds.map DiffDef.dw }

theorem diffsOkP_of_check [ByResults] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead}, O.TypingWF R.program → IsExt R.program →
      (ByResults.on → ResultsOk O R.program) → diffsCheckP R ds = true → DiffsOkP O R ds
  | [], _, _, _, _, _ => trivial
  | d :: ds, R, hTW, hE, hR, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at h
    have h1 := h.1
    simp only [diffStepCheckP, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h1
    obtain ⟨hTs, hU, -, hlen, hfr, hfg⟩ := diffTy_of_check hO hEC hTW hR hE h1.1
    refine ⟨⟨hTs, hU, hlen, hfr, fun vs hs bs hbs => ?_⟩,
      diffsOkP_of_check hO hEC ds (R := R.addVars d.ws d.Ts) hTW hE hR h.2⟩
    · obtain ⟨-, hin⟩ := h1
      obtain ⟨n, fv, gv, h1, h2, h3, h4, h5, h6⟩ := hfg vs hs bs hbs
      refine ⟨n, fv, gv, h1, h2, h3, h4, hin.imp h5 fun hi => ?_, h6⟩
      obtain ⟨ys, -, hys, -⟩ := inhab_list (r := false) hTW
        (fun T h => hasValue_typedR hO hTW T h) d.Ts
        (List.all_eq_true.mpr hi)
      exact ⟨ys, (argsVal_toldR hO hTW (fun on => (hR on).told) hTs ys).1 (hTW.detC _ _ (hys []))⟩

theorem addVars_ids {R : InputRead} {ws : List Id} {Ts : List Ty} (h : ws.length = Ts.length) :
    (R.addVars ws Ts).vars.map Prod.fst = R.vars.map Prod.fst ++ ws := by
  simp only [InputRead.addVars, List.map_append]
  rw [List.map_fst_zip (by omega)]

theorem forall₂_zipBinds {ws : List Id} {ys : List Value} (hnd : ws.Nodup)
    (hl : ws.length = ys.length) :
    List.Forall₂ (fun w y => w ∈ ws ∧ lookup_var (zipBinds ws ys) w = .Ok y) ws ys := by
  rw [List.forall₂_iff_zip]
  exact ⟨hl, fun {w y} h => ⟨(List.of_mem_zip h).1, lookup_zipBinds hnd hl w y h⟩⟩

/-- The values of the variables of the extended input are where the function variables of each
definition differ (`DiffAt`). -/
theorem diffsHold_at [ByResults] {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead} {vs xs : List Value}
    {bs : List Binding}, diffsCheckP R ds = true → bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    DiffsHold O R ds bs xs → ∃ cs, bind_all ((R.addVarsL ds).vars.map Prod.fst) (vs ++ xs) =
      .Ok (bs ++ cs) ∧ ∀ p ∈ ds.map DiffDef.dw, DiffAt O R.program R.total (bs ++ cs) p
  | [], _, _, _, _, _, hbs, h => by
    obtain rfl : _ = [] := h
    exact ⟨[], by simpa [InputRead.addVarsL] using hbs, fun p hp => by simp at hp⟩
  | d :: ds, R, vs, xs, bs, hc, hbs, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at hc
    obtain ⟨ys, zs, rfl, hyl, ⟨n, fv, gv, hf, hg, hd⟩, hh⟩ := h
    have hc1 := hc.1
    simp only [diffStepCheckP, Bool.and_eq_true] at hc1
    replace hc1 := hc1.1
    simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq] at hc1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, -⟩, -⟩, -⟩, her⟩, hnd⟩, hlen⟩, hfr⟩ := hc1
    replace her := Inox.Lowered.tyEq_eq _ _ _ her
    have hb1 : bind_all ((R.addVars d.ws d.Ts).vars.map Prod.fst) (vs ++ ys) =
        .Ok (bs ++ zipBinds d.ws ys) := by
      rw [addVars_ids hlen]
      exact bind_all_append hbs (bind_all_zip hyl.symm)
    obtain ⟨cs, hcs, hds⟩ := diffsHold_at ds hc.2 hb1 hh
    refine ⟨zipBinds d.ws ys ++ cs, by simpa [InputRead.addVarsL, List.append_assoc] using hcs,
      fun p hp => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hext : ∀ {e v}, sideTy R e (.FunctionType d.Ts d.U) = true →
          feval noGraph O R.program n (.Env [] bs) e = .Ok v →
          feval noGraph O R.program n (.Env [] (bs ++ (zipBinds d.ws ys ++ cs))) e = .Ok v := by
        intro e v hs hv
        rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n [] _ _
          (side_agree hbs (sideTy_vars hs) _)]
        exact hv
      refine ⟨n, fv, gv, ys, hext hsf hf, hext hsg hg, ?_, ?_⟩
      rotate_left
      · simp only [DiffDef.dw]; rw [her]; exact hd.imp_left fun h => ⟨_, _, rfl, h⟩
      refine (forall₂_zipBinds hnd hyl.symm).imp fun w y ⟨hw, hl⟩ => ?_
      have hw' : w ∉ R.vars.map Prod.fst := by
        have := (hfr w hw).1.1.1
        simpa using this
      have hk := keys_bind_all hbs w hw'
      rw [lookup_append_of_ne hk]
      exact lookup_append_of_ok hl
    · rw [← List.append_assoc]
      exact hds p hp

theorem addVarsL_interps (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    ({ R with interps := is }).addVarsL ds = { R.addVarsL ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => addVarsL_interps is ds (R.addVars d.ws d.Ts)

theorem addVarsL_program : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).program = R.program
  | [], _ => rfl
  | d :: ds, R => addVarsL_program ds (R.addVars d.ws d.Ts)

theorem addVarsL_ctors : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).ctors = R.ctors ∧ (R.addVarsL ds).sorts = R.sorts
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => addVarsL_ctors ds (R.addVars d.ws d.Ts)

theorem addVarsL_total : ∀ (ds : List DiffDef) (R : InputRead), (R.addVarsL ds).total = R.total
  | [], _ => rfl
  | d :: ds, R => addVarsL_total ds (R.addVars d.ws d.Ts)

theorem addVarsL_fields : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).unintTys = R.unintTys ∧ (R.addVarsL ds).interps = R.interps ∧
      (R.addVarsL ds).funTys = R.funTys
  | [], _ => ⟨rfl, rfl, rfl⟩
  | d :: ds, R => addVarsL_fields ds (R.addVars d.ws d.Ts)

theorem addVarsL_take {n : Nat} : ∀ (ds : List DiffDef) (R : InputRead), n ≤ R.vars.length →
    (R.addVarsL ds).vars.take n = R.vars.take n
  | [], _, _ => rfl
  | d :: ds, R, h => (addVarsL_take ds (R.addVars d.ws d.Ts) (by
      simp only [InputRead.addVars, List.length_append]; omega)).trans (by
      simp only [InputRead.addVars]; exact List.take_append_of_le_length h)

theorem interpsTyped_addVarsL {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead},
    InputRead.InterpsTyped O R → InputRead.InterpsTyped O (R.addVarsL ds)
  | [], _, h => h
  | d :: ds, R, h => interpsTyped_addVarsL ds (R := R.addVars d.ws d.Ts) h

theorem diffStepCheckP_interps [ByResults] (R : InputRead) (is : List Interpretation) (d : DiffDef) :
    diffStepCheckP { R with interps := is } d = diffStepCheckP R d := rfl

theorem diffsCheckP_interps [ByResults] (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    diffsCheckP { R with interps := is } ds = diffsCheckP R ds
  | [], _ => rfl
  | d :: ds, R => by
    have h := diffsCheckP_interps is ds (R.addVars d.ws d.Ts)
    simp only [diffsCheckP, diffStepCheckP_interps]
    rw [← h]
    rfl

/-- An input has no solution, whatever the interpretations of its uninterpreted functions, where
its extension by the arguments of definitions of `diffsCheckP` has none whose values are where the
function values of the definitions differ if they do, in a program that compares functions by their
values. The variables of the input have the parts of the sets and maps that the link says, whatever
other variables are bound, and its function values are of `CallsTyped`. -/
theorem no_solution_withWits [ByResults] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent)
    {R : InputRead} {L : Link} {ds : List DiffDef} (hok : diffsCheckP R ds = true)
    (hE : ds = [] ∨ R.extEq = true) (hn : L.outer ≤ R.vars.length)
    (hR : ByResults.on → ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → ResultsOk O { R with interps := is }.program)
    (h : ∀ (is : List Interpretation), InputRead.InterpsTyped O { R.addVarsL ds with interps := is } →
      O.TypingWF { R.addVarsL ds with interps := is }.program →
      ∀ vs, WitFIn O { R.addVarsL ds with interps := is } (L.addWits ds) vs →
        ¬ InputSolution O { R.addVarsL ds with interps := is } vs) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ d ∈ L.parts,
          PartAt O { R with interps := is } (bs ++ cs) d) →
        InputRead.CallsTyped O { R with interps := is } L.outer
          (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW vs hparts hcalls
  have h' := h is (by rw [← addVarsL_interps]; exact interpsTyped_addVarsL ds hit)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hTW)
  rcases hE with rfl | hx
  · refine h' vs fun bs hbs => ⟨fun p hp => by simp [Link.addWits] at hp, fun d hd => ?_, ?_⟩
    · have := hparts bs hbs [] d hd
      rwa [List.append_nil] at this
    · rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
      exact hcalls
  rw [← addVarsL_interps] at h'
  have hc : diffsCheckP { R with interps := is } ds = true := by rw [diffsCheckP_interps]; exact hok
  have hx' : IsExt ({ R with interps := is } : InputRead).program := by
    simp [IsExt, InputRead.program, hx]
  intro hsol
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  have hR' := fun on => hR on is hit hTW
  obtain ⟨xs, hsx, hh⟩ := inputSolution_addVarsL hO hEC ds hTW hx' (fun on => (hR' on).told)
    (diffsOkP_of_check hO hEC ds hTW hx' hR' hc) hsol hbs
  refine h' _ (fun bs' hbs' => ?_) hsx
  obtain ⟨cs, hcs, hd⟩ := diffsHold_at ds hc hbs hh
  rw [hcs] at hbs'
  cases hbs'
  refine ⟨fun p hp => ?_, fun d hd' => ?_, ?_⟩
  rotate_left 2
  · rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    obtain ⟨h1, h2, h3⟩ := addVarsL_fields ds { R with interps := is }
    exact callsTyped_vars (addVarsL_program ds _) (addVarsL_total ds _) h1 h2 h3
      (addVarsL_take ds { R with interps := is } hn) hbs hcalls
  · rw [addVarsL_program, addVarsL_total]
    exact hd p hp
  · exact partAt_vars (addVarsL_program ds _) (addVarsL_ctors ds _).1 (addVarsL_ctors ds _).2
      (hparts bs hbs cs d hd')

end Inox.Joined
