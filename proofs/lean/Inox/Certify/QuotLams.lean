/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Lambdas
public import Inox.Joined.BuiltFacts
public import Inox.Joined.DivApps
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The lambdas of the query next to quotients

The query of an input with quotients names lambdas of the input by constants (`Link.lc`), and those that
the bodies of functions create by calls of functions of what they capture (`Link.lf`). It states the
applications of each by an equation (`lamEqs`, `liftLams`). `quotLamTab` has those of these equations whose
body is the lowering of the body of the lambda, with results that SMT compares as the input does
(`quotBodyOk`). The captured variables of the latter have to be lowerings of values of the input
(`quotCapB`). The graph of the query answers the applications of a code as the input applies the function
value, and the body has an equal value where the chosen members of the classes are read
(`QuotBase.lamRuns`), so the applications of these codes run the bodies of the equations
(`quotCode_runs`, `quotLamTab_means`), and the rules about lambdas hold of them.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered
open Inox.Rules (LamCode LamTab LamHead)

/-- The variables of `Γ` that the lambda of the parameters `ps` and the body `b` captures, where the query
has variables for them, but those of the names of `xs`. -/
def quotCapCtx (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) :
    Id → Option (Expr × LK) := fun z =>
  if occurs_free z (.Lambda ps b) then
    match Γ z with
    | some (.Variable y, k) => if y ∈ xs then none else some (.Variable y, k)
    | _ => none
  else none

/-- The lambdas that the query lifts to functions (`Link.lf`) which divide their parameter by a variable of
the context `Γ` (`divLam?`), which they capture at its kind, and this variable, which is none of `xs`. -/
def quotDivLams (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (xs : List Id) :
    List ((List Param × Expr) × Id) :=
  (L.lf.map Prod.fst).filterMap fun c => match L.lf.lookup c with
    | some (qs, a, _) => match divLam? qs a, (L.la.lookup c).getD [] with
      | some (_, y), [p] => match Γ y with
        | some (_, k) =>
          if p.1 = y ∧ y ∉ xs ∧ ((L.sig R).lamKind c y).eqB k = true ∧ (L.ld.lookup c).isNone = true then
            some ((qs, a), y)
          else none
        | none => none
      | _, _ => none
    | none => none

/-- Whether the equation `e` states the applications of the codes of a lambda of the parameters `ps` and
the body `b`, whose dispatcher is `h`: its body is what `b` is lowered to where the captured variables are
those of `Γ`, with results of a kind whose equality is kept, for the instances `es`, of a type that SMT
compares, or, for a dispatcher of classes, of integers, Booleans, codes and tuples of these, which hold
function values. The body may have applications of the lambdas that the query makes of its divisions in the places
of these (`quotDivLams`). -/
def quotBodyOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) (h : Id)
    (ps : List Param) (b : Expr) (Γ : Id → Option (Expr × LK)) : Bool :=
  match (sigOf e).params, (L.sig R).apps h with
  | (_, .IntegerType) :: xs, some (ks, k) =>
    let Γb := quotCapCtx Γ ps b (xs.map Prod.fst)
    let ds := quotDivLams R L Γb (param_ids ps)
    decide ((sigOf e).name = h) && decide (xs.map Prod.fst).Nodup &&
      eqTyCheck (dataOf r) (sigOf e).ret &&
      (L.clsDisp R h && codeIn (L.clsSorts R) k && clsLK (L.clsSorts R) k &&
          !resFnFree R.program (arrowRes (erase (L.dTy R h))) ||
        repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
          (!L.clsDisp R h || ks.all (clsArgB (L.fnTys R) (L.clsSorts R)))) &&
      (b :: if ds.isEmpty then [] else [divApps (ds.map Prod.fst) (ds.map Prod.snd) b]).any fun b =>
        lamLowersB (L.sig R) (lamBodyCtx Γb (param_ids ps) (xs.map Prod.fst) ks) b (Inox.Bridge.bodyOf e) k
  | _, _ => false

/-- Whether the equation `e` is that of a lambda of `Link.lc` (`quotBodyOk`). -/
def quotLamOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, .IntegerType) :: _ => match L.lc.lookup c with
    | some (ps, b, h) => ((queryVars r).lookup c matches some .IntegerType) &&
        quotBodyOk R r L es e h ps b (L.ctx R)
    | none => false
  | _ => false

/-- The codes of the lambdas of `Link.lc` whose equations `quotLamOk` accepts. -/
def quotLamCodes (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List LamCode :=
  ((lamEqs r).filter (quotLamOk R r L es)).filterMap (lamCode? (dataOf r) (queryVars r) (.Boolean true))

/-- Whether the term `u` is a variable of the query whose value is a code that the function `g` applies:
that of a function value of the input, or of a lambda of `Link.lc`. -/
def quotCapCodeB (R : InputRead) (r : TermSteps) (L : Link) (g : Id) (u : SmtTerm) : Bool :=
  (queryVars r).any fun z => decide (u = .UConst (nm z.1) (trT (dataOf r) .IntegerType)) &&
    ((queryVars r).lookup z.1 matches some .IntegerType) &&
    ((match L.pre z.1 with
      | some x => match L.ctx R x with
        | some (.Variable y, .code g') => y == z.1 && g' == g
        | _ => false
      | none => false) ||
    match L.lc.lookup z.1 with
    | some (_, _, h) => h == g
    | none => false)

/-- Whether the term `u`, of the type `T`, has the value of what a value of the input of the kind `k` is
lowered to, to the depth `n`: a code (`quotCapCodeB`), a term of a type without datatypes whose values are
all lowerings of values of the kind, a constant that `Δ` defines as such a term, or the call of a function
that a lambda of the body of a function is lifted to, at such terms. -/
def quotCapB (R : InputRead) (r : TermSteps) (L : Link) (Δ : List (SmtTerm × SmtTerm)) :
    Nat → LK → Ty → SmtTerm → Bool
  | 0, _, _, _ => false
  | n + 1, k, T, u => (match k with
    | .code g => (T matches .IntegerType) && quotCapCodeB R r L g u
    | k => capValB (dataOf r) (queryVars r) T u && (kindsPairs [k] [T]).isEmpty && backsB (dataOf r) [] [k] [T]) ||
    (Δ.any fun d => decide (d.1 = u) && Inox.Rules.valueSortB d.2 && quotCapB R r L Δ n k T d.2) ||
    (sigsR r).any fun s => !s.prop && (tyBeq s.ret T && tyBeq T .IntegerType) &&
      decide (u = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs u)) &&
      match L.lf.lookup s.name with
      | some (_, _, h) => (LK.code h).eqB k &&
        decide ((lamCaps L s.name).length = s.params.length) &&
        decide ((smtArgs u).length = s.params.length) &&
        decide ((lamCaps L s.name).map Prod.fst).Nodup &&
        ((smtArgs u).zip ((lamCaps L s.name).zip s.params)).all fun a =>
          quotCapB R r L Δ n ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1
      | none => false

/-- Whether `l` is a lambda of the body of a function of the input that the link lifts to a function
(`Link.lf`), whose captured variables have values of the input in the query (`quotCapB`), with the
equation of its applications (`quotBodyOk`) for its body with the lets of the link moved into it. -/
def quotLiftOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (l : LiftLam) : Bool :=
  match L.lf.lookup l.sig.name with
  | some (ps, b, h) => (L.lc.lookup l.sig.name).isNone &&
    decide ((lamCaps L l.sig.name).map Prod.fst = l.caps.map LiftCap.src) &&
    decide (l.caps.map LiftCap.src).Nodup && decide (l.caps.map LiftCap.id).Nodup &&
    l.caps.all (fun p => quotCapB R r L l.defs 1000 ((L.sig R).lamKind l.sig.name p.src) p.ty p.tm) &&
    quotBodyOk R r L es l.eq h ps (letsE ((L.ld.lookup l.sig.name).getD []) b)
      (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) &&
    (sigsR r).any (fun s => decide (s.name = l.sig.name) &&
      decide ((s.toDef (dataOf r)).ty = (l.sig.toDef (dataOf r)).ty) &&
      !s.prop && tysBeq (s.params.map Prod.snd) (l.caps.map LiftCap.ty))
  | none => false

/-- The codes of the lambdas of the bodies of functions that `quotLiftOk` accepts, wherever the query
creates them. -/
def quotLiftCodes (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List LamCode :=
  (((liftLams r (sigsR r) L).map fun l => { l with place := [] }).filter (quotLiftOk R r L es)).map
    (·.code (dataOf r) [])

/-- What the rules know of the lambdas of an input with quotients: the applications that run bodies. -/
def quotLamTab (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : LamTab :=
  ⟨quotLamCodes R r L es ++ quotLiftCodes R r L es, [], fun _ _ => false⟩

section
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Inox.Lowered.Codes} {Cd : Vals} {CT : DCodes}

/-- `LinkLowers.expr`, in environments that bind no type parameters. -/
theorem _root_.Inox.Joined.LinkLowers.expr0 [G.Reads] [S.Selects Gs] (H : LinkLowers Gs G O Ps P S C Cd CT)
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT)
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers S Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hT : env_types env = []) {n : Int} {v : Value}
    (hv : feval Gs O Ps n env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' B', VK S.cmap C k v v' CT ∧
      ∀ m, B' ≤ m → feval G O P m env' e' = .Ok v' := by
  have hS := H.first
  obtain ⟨h0, v', h1, B', -, h2⟩ := lowers_eval0 hO hTW H.funs H.ctors H.none hsrc
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨H.lam,
      fun t k h => (by rw [hS.valKinds] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    H.inl
    hS.refsOk
    ⟨H.merges, H.constOk,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun _ _ => ⟨hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    (hS.tyOk0 hO) n.toNat h B env env' hE hT n (Int.self_le_toNat n) v hv
  exact ⟨h0, v', max n B', h1, fun m hm => h2 m hm⟩

end

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] [ByResults] in
theorem quotDivLams_spec {Γ : Id → Option (Expr × LK)} {xs : List Id} {q : (List Param × Expr) × Id}
    (h : q ∈ quotDivLams R L Γ xs) : ∃ c g i p e k, L.lf.lookup c = some (q.1.1, q.1.2, g) ∧
      divLam? q.1.1 q.1.2 = some (i, q.2) ∧ (L.la.lookup c).getD [] = [p] ∧ p.1 = q.2 ∧
      Γ q.2 = some (e, k) ∧ q.2 ∉ xs ∧ (L.sig R).lamKind c q.2 = k ∧ L.ld.lookup c = none := by
  obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  exact ⟨_, _, _, _, _, _, by assumption, by assumption, by assumption, hc.1, by assumption, hc.2.1,
    LK.eqB_eq _ _ hc.2.2.1, Option.isNone_iff_eq_none.mp hc.2.2.2⟩

/-- **The body of a lambda keeps its value with applications of the lambdas of `quotDivLams` in the places of
its divisions**, in the graph that the constraints of the input are read with, where the variables `Γ` that
it captures have values that the query has the lowerings of. -/
theorem quotDivs_up {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) (hO : O.Sound) {Γ : Id → Option (Expr × LK)} {vs vars : List Binding} {B0 : Int}
    (hE : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O (linkCd O R.program) R L)) {xs : List Id} {us : List Value}
    {bs : List Binding} (hb : bind_all xs us = .Ok bs) {b : Expr} :
    UpIn (linkSrc E O R F) O R.program
      (FixedAt ((quotDivLams R L Γ xs).map Prod.snd) fun y => lookup_var (append_env bs vs) y) b
      (divApps ((quotDivLams R L Γ xs).map Prod.fst) ((quotDivLams R L Γ xs).map Prod.snd) b) := by
  refine divApps_up hO (F := F) rfl (fun q hq env hfix => ?_) b
  obtain ⟨q, hm, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, g, i, p, e, k, hlf, -, hla, hp, hΓ, hxs, hk, hld⟩ := quotDivLams_spec hm
  obtain ⟨tys, vars'⟩ := env
  obtain ⟨rfl, hfix⟩ := hfix
  have hy := hfix q.2 (List.mem_map_of_mem hm)
  obtain ⟨w, hw, hH, v, hv, -⟩ := hE _ _ _ hΓ
  replace hy : lookup_var vars' q.2 = .Ok w := by
    refine Eq.trans hy (Eq.trans ?_ hw)
    exact Inox.SameUpTo.lookup_append_bind xs us bs vs hb q.2 hxs
  obtain ⟨gg, -, hL⟩ := H.lifts c q.1.1 q.1.2 g hlf
  obtain ⟨-, -, j, -, hT⟩ := hL [v] vars' (by
    rw [hla]
    exact .cons ⟨w, by rw [hp]; exact hy, by rw [hp]; exact ⟨hk ▸ hH, hk ▸ hv⟩⟩ .nil)
  have hF := hT.1.2.1
  rw [hld, Option.getD_none, letsFn_nil hO] at hF
  exact hF

/-- **The applications of the code of a lambda whose equation `quotBodyOk` accepts run its body**, in
the graph of the query of an input with quotients: the code of `q` is one that the dispatcher `h` takes
for the closure of the lambda in the environment `vs`, whose values the values of the variables `Γ` are
lowered to. -/
theorem quotCode_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F)
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {M : SmtModel}
    {q : LamCode} {c1 h : Id} {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)}
    (he : quotBodyOk R r L es q.eq h ps b Γ = true) {b0 : Expr}
    (hl : (L.lc.lookup c1 <|> L.lf.lookup c1) = some (ps, b0, h))
    (hb0 : b = letsE ((L.ld.lookup c1).getD []) b0) {vs vars : List Binding}
    (hEnv : EnvTy (dataOf r) q.ctx (.Env [] vars)) {B0 : Int}
    (hE : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0 Γ
      (.Env [] vs) (.Env [] vars) (linkCT O (linkCd O R.program) R L))
    (hkd0 : CapKinds R L c1 vs) (hcap : CapturesOk E O R L F ps b vs) {j : Int}
    (hj : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) h j (letsFn O R.program ((L.ld.lookup c1).getD []) ps b0 vs))
    (hcode : __smtx_model_eval M q.code = .Numeral j) :
    q.RunsIn (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M [] vars := by
  have := H.applies
  have := H.selects
  unfold quotBodyOk at he
  split at he
  swap
  · cases he
  next c xs ks k hpar hap =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hname, hnd⟩, hret⟩, hkd⟩, hlow⟩ := he
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  -- the function value is the code of the closure
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = j := by
    rw [hcode] at hfc
    simpa [trV] using hfc
  subst hi
  have haT : HasV (dataOf r) a (sigOf q.eq).ret := by
    rw [show (sigOf q.eq).ret = s.ret from hh.ret.symm]
    exact Inox.Rules.sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hh.name.trans hname
  -- the graph answers the application
  obtain ⟨gg, hgg⟩ : ∃ gg, linkGraph E O R r L Q es F h = some gg := H.answers h _ hap
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      rw [fapplyA_other (by intros; simp)] at hres
      cases hres
  obtain ⟨us, u, hus, hvks, hu, hua, hlen, hbody⟩ := H.lamRuns c1 ps b0 h hl ks k hap (by
    cases hc : L.clsDisp R h
    · exact .inl rfl
    · simp only [hc, Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hkd
      rcases hkd with hkd | hkd
      · exact .inr (.inl hkd.1.1)
      · exact .inr (.inr hkd.2)) vs hkd0 (hb0 ▸ hcap) i hj gg hgg ws a hans
  rw [← hb0] at hbody
  -- the body has a value there, which is lowered to that of the body of the equation
  obtain ⟨b1, hb1⟩ := bind_all_ok (ids := param_ids ps) (vs := us) (by rw [param_ids_length, hlen])
  obtain ⟨b2, hb2⟩ := bind_all_ok (ids := xs0.map Prod.fst) (vs := ws) (by simpa using hws.length_eq.symm)
  obtain ⟨m, u2, hev, hveq⟩ := hbody b1 [] (sort_bindings (trim_vars (.Lambda ps b) [] vs)) hb1 (by simp only [capture])
  have hEc : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) B0
      (quotCapCtx Γ ps b (xs0.map Prod.fst))
      (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] vs))) (.Env [] vars)
      (linkCT O (linkCd O R.program) R L) := by
    intro z e' k' hz
    unfold quotCapCtx at hz
    split at hz
    swap
    · cases hz
    next hoc =>
    split at hz
    swap
    · cases hz
    next y k'' hctx =>
    split at hz
    · cases hz
    cases hz
    obtain ⟨v, h1, h2⟩ := hE z _ _ hctx
    exact ⟨v, (Inox.Canon.lookup_sort_trim hoc vs).trans h1, h2⟩
  have hE' := envOk_lamBody hEc (ps := param_ids ps) (ys := xs0.map Prod.fst) (by
    intro z e' k' _ hz
    unfold quotCapCtx at hz
    split at hz
    swap
    · cases hz
    split at hz
    swap
    · cases hz
    split at hz
    · cases hz
    next hy =>
    cases hz
    exact ⟨_, rfl, hy⟩) hnd hus hvks hb1 hb2
  -- so has the one with applications of lambdas in the places of divisions
  obtain ⟨b0, hb0, hlow⟩ := List.any_eq_true.mp hlow
  obtain ⟨m, hev⟩ : ∃ m, feval (linkSrc E O R F) O R.program m
      (.Env [] (append_env b1 (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) b0 = .Ok u2 := by
    rcases List.mem_cons.mp hb0 with rfl | hb0
    · exact ⟨m, hev⟩
    split at hb0
    · cases hb0
    cases List.mem_singleton.mp hb0
    exact quotDivs_up H hO hEc hb1 m _ _ ⟨rfl, fun _ _ => rfl⟩ hev
  obtain ⟨hu2, v', B', hv', hB'⟩ := (lamLowersB_sound hlow).elim
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h hE' rfl hev)
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h (envOk_sbvView hE') rfl hev)
  have hDk := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  have hvT : HasV (dataOf r) v' (sigOf q.eq).ret :=
    (ev hO hty hS hP.data (call_ty' hO hty hS hP B') hh.body _ v'
      (envTy_bounds hEnv hws hb2) (hB' _ (Int.le_refl _))).1
  refine ⟨ws, b2, B', v', ⟨hws, rfl, hb2⟩, hB' _ (Int.le_refl _), ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hkd
  rcases hkd with hkd | ⟨⟨hrk, hkeys⟩, -⟩
  · rcases hveq with ⟨hf, -⟩ | ⟨-, rfl⟩
    · rw [hkd.2] at hf; cases hf
    · rw [vk_cls_unique H.clsData H.codeOne hkd.1.2 hu hua hv' haT hvT]
  · rcases hveq with ⟨-, hveq⟩ | ⟨-, rfl⟩
    · exact (lowered_same H.hyps hkeys hrk hu hu2 hua hv' hveq (eqTy_of_check hDk hret) haT hvT).symm
    · exact (lowered_unique H.hyps hkeys hrk hu hua hv' (eqTy_of_check hDk hret) haT hvT).symm

/-- **The applications of a lambda that `quotLamOk` accepts run its body**, in the graph of the query
of an input with quotients. -/
theorem quotLam_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {e : Equation} (he : quotLamOk R r L es e = true)
    {q : LamCode} (hq : lamCode? (dataOf r) (queryVars r) (.Boolean true) e = some q) :
    q.Runs (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  unfold quotLamOk at he
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c xs hpar =>
  rw [hpar] at hq
  cases hq
  split at he
  swap
  · cases he
  next ps b h hlc =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨hc, he⟩ := he
  replace hc : (queryVars r).lookup c = some .IntegerType := by
    split at hc
    · assumption
    · cases hc
  obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
  cases hb1.symm.trans hbs
  obtain ⟨-, hld, hkd, hcap, j, hcj, hj⟩ := hlam.1 c ps b h hlc
  intro _
  refine ⟨[], bs', ⟨hEnv, fun z T hz => ?_⟩, quotCode_runs H.toQuotBase hO hTW hty hsrc hS hP he
    (c1 := c) (by rw [hlc]; rfl) (by rw [hld]; rfl) hEnv hE hkd hcap
    (by rw [hld, Option.getD_none, letsFn_nil hO]; exact hj) (hV c _ hc _ hcj)⟩
  obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

/-- **The call of the function that a lambda of the body of a function is lifted to has the value of a
code of the closure of the lambda**, in the values `wf` of the variables that it captures, where the terms
of its arguments have the values `f` that these are lowered to. -/
theorem quotCall_spec {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    (H : QuotBase E O R r L Q es F) {M : SmtModel}
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {ps : List Param} {b : Expr} {g : Id}
    (hlf : L.lf.lookup s.name = some (ps, b, g)) {α : Type} {as : List α} {src : α → Id}
    {ty : α → Ty} {tm : α → SmtTerm} {f wf : α → Value}
    (hsrc : (lamCaps L s.name).map Prod.fst = as.map src)
    (hst : s.params.map Prod.snd = as.map ty) (hn : (as.map src).Nodup)
    (hf : ∀ a ∈ as, HasV (dataOf r) (f a) (ty a))
    (hfe : ∀ a ∈ as, __smtx_model_eval M (tm a) = trV (dataOf r) (f a))
    (hwf : ∀ a ∈ as, LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R)
      (linkCodes E O R.program (linkCd O R.program)) (quotVals E O R L es F) s.name (src a) (wf a) (f a)) :
    (∀ a ∈ as, lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a)) ∧
    CapKinds R L s.name (Inox.Classes.zipBind (as.map src) (as.map wf)) ∧
    CapturesOk E O R L F ps (letsE ((L.ld.lookup s.name).getD []) b)
      (Inox.Classes.zipBind (as.map src) (as.map wf)) ∧
    ∃ j, TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) g j (letsFn O R.program ((L.ld.lookup s.name).getD []) ps b
          (Inox.Classes.zipBind (as.map src) (as.map wf))) ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (as.map tm)) =
        .Numeral j := by
  have hb : ∀ a ∈ as,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a) := by
    intro a ha
    obtain ⟨w, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind src hn
      (Inox.Joined.forall₂_of_map (P := fun a v => v = wf a) wf as fun _ _ => rfl)) a ha
    exact h1
  obtain ⟨gg, hgg, hL⟩ := H.lifts _ ps b g hlf
  have hargs : List.Forall₂ (fun x v => ∃ w,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) x = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) s.name x w v) (as.map src) (as.map f) :=
    List.forall₂_map_left_iff.mpr (Inox.Joined.forall₂_of_map f as fun a ha =>
      ⟨wf a, hb a ha, hwf a ha⟩)
  obtain ⟨hkd, hcap, j, hgv, hj⟩ := hL _ _ (List.forall₂_map_left_iff.mp
    (Eq.subst (motive := fun l => List.Forall₂ _ l (as.map f)) hsrc.symm hargs))
  have hvs : List.Forall₂ (HasV (dataOf r)) (as.map f) (s.params.map Prod.snd) := by
    rw [hst]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr hf))
  have hsr : SRes (linkGraph E O R r L Q es F) O (linkProgram R r L) 1 s (as.map f) (.IntV j) := .inl ⟨hsp, by
    rw [Inox.Bridge.fcall_graph hgg (by decide)]
    exact hgv⟩
  have hfe' : (as.map tm).map (__smtx_model_eval M) = (as.map f).map (trV (dataOf r)) := by
    simp only [List.map_map]
    exact List.map_congr_left hfe
  refine ⟨hb, hkd, hcap, j, hj, ?_⟩
  rw [eval_spine _ _ _ rfl, hfe', Inox.Rules.eval_of_sres hcalls hs hvs hsr]
  rfl

omit [FunTyping] [ByResults] in
/-- Lets around a lambda give a closure where they have values. -/
theorem eval_letsE_clo {O : Oracle} {P : Program} {g : Bool} {ps : List Param} {b : Expr} :
    ∀ {ds : List (Id × Expr)} {n : Int} {env : Env} {v : Value},
      eval O P g n env (letsE ds (.Lambda ps b)) = .Ok v → ∃ ps' b' e, v = .ClosureV ps' b' e
  | [], _, _, _, h => by
    simp only [letsE, List.foldr_nil, eval, Result.Ok.injEq] at h
    exact ⟨_, _, _, h.symm⟩
  | (x, a) :: ds, n, env, v, h => by
    simp only [letsE, List.foldr_cons, eval] at h
    split at h
    · exact eval_letsE_clo (ds := ds) h
    all_goals cases h

omit [FunTyping] [ByResults] in
/-- The function value of a lambda with lets around it is a closure. -/
theorem letsFn_clo {O : Oracle} {P : Program} {ds : List (Id × Expr)} {ps : List Param} {b : Expr}
    {vs : List Binding} : ∃ ps' b' e, letsFn O P ds ps b vs = .ClosureV ps' b' e := by
  unfold letsFn
  split
  · next h => exact eval_letsE_clo (Classical.choose_spec (Classical.choose_spec h))
  · exact ⟨_, _, _, rfl⟩

omit [FunTyping] in
/-- A code that a dispatcher takes for a function value is what the value is lowered to. -/
theorem takesCode_low {E : Bool → Id → Bool} {es : List Id} {F : Value → Prop} {g : Id} {j : Int}
    {ps : List Param} {b : Expr} {env : Env}
    (h : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j (.ClosureV ps b env)) :
    Has (L.sig R).kinds (quotVals E O R L es F) (.code g) (.ClosureV ps b env) ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (.code g) (.ClosureV ps b env)
        (.IntV j) (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨h1, B, h2, h3⟩ := h
  exact ⟨.code h1, Inox.Lowered.vk_code_of h2 h3⟩

/-- A term that `quotCapB` accepts has the value of a value of its type, which one of the input of the
kind `k` is lowered to. -/
theorem quotCap_spec {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hty : LogosTyping) (hD : dataCheck (dataOf r) = true) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {Δ : List (SmtTerm × SmtTerm)}
    (hΔ : ∀ d ∈ Δ, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) :
    ∀ {n : Nat} {k : LK} {T : Ty} {u : SmtTerm}, quotCapB R r L Δ n k T u = true →
    ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (quotVals E O R L es F) k w ∧
      VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k w v
        (linkCT O (linkCd O R.program) R L)
  | 0, _, _, _, h => by simp [quotCapB] at h
  | n + 1, k, T, u, h0 => by
    unfold quotCapB at h0
    simp only [Bool.or_eq_true (_ || _), Bool.or_eq_true] at h0
    rcases h0 with (h | h) | h
    · split at h
      · next g =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hT, h⟩ := h
        obtain rfl : T = .IntegerType := by
          split at hT
          · rfl
          · cases hT
        simp only [quotCapCodeB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨z, -, ⟨rfl, hz⟩, h⟩ := h
        replace hz : (queryVars r).lookup z.1 = some .IntegerType := by
          split at hz
          · assumption
          · cases hz
        obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
        cases hb1.symm.trans hbs
        rcases h with h | h
        · split at h
          swap
          · cases h
          split at h
          swap
          · cases h
          next hctx =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, -, hH, v, hv, hev⟩ := hE _ _ _ hctx
          have h1 := hev 1 (by decide)
          rw [fevalA] at h1
          exact ⟨v, w, hEnv _ _ hz v h1, hV _ _ hz v h1, hH, hv⟩
        · split at h
          swap
          · cases h
          next ps b g' hlc =>
          simp only [beq_iff_eq] at h
          subst h
          obtain ⟨-, -, -, -, j, hj1, hj2⟩ := hlam.1 _ _ _ _ hlc
          obtain ⟨a1, a2⟩ := takesCode_low hj2
          exact ⟨_, _, hEnv _ _ hz _ hj1, hV _ _ hz _ hj1, a1, a2⟩
      · next k _ =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨h, hkp⟩, hbk⟩ := h
        obtain ⟨v, hv, he⟩ := capVal_spec hty hD hw hEnv hV (fun x T hx =>
          bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hx))) h
        obtain ⟨ws, hws, hwv⟩ := back_vals (K := (L.sig R).cmap) (Cd := quotVals E O R L es F)
          (C := linkCodes E O R.program (linkCd O R.program)) (CT := linkCT O (linkCd O R.program) R L)
          (A := []) (cs := []) (D := dataOf r)
          (fun p hp => absurd hp List.not_mem_nil) rfl [v] hbk (hasVs_iff.mpr (.cons hv .nil))
        cases hws with
        | tupleCons hw1 hw2 =>
          simp only [VKs] at hwv
          exact ⟨v, _, hv, he, hw1, hwv.1⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, ⟨rfl, hv⟩, h⟩ := h
      rw [eval_eq_true_eq (hΔ d hd) (Inox.Rules.ne_regLan_of_valueSortB hty hw hv)]
      exact quotCap_spec H hty hD hbs hEnv hw hcalls hV hΔ h
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨s, hs, ⟨⟨hsp, hsT, hT⟩, hu⟩, h⟩ := h
      cases tyBeq_eq _ _ hT
      split at h
      swap
      · cases h
      next ps b g hlf =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hk, hla⟩, hlu⟩, hnd⟩, hargs⟩ := h
      cases LK.eqB_eq _ _ hk
      generalize hl : (smtArgs u).zip ((lamCaps L s.name).zip s.params) = l at hargs
      have hl1 : l.map (·.1) = smtArgs u := by
        rw [← hl]; exact List.map_fst_zip (by simp; omega)
      have hl2 : l.map (·.2) = (lamCaps L s.name).zip s.params := by
        rw [← hl]; exact List.map_snd_zip (by simp; omega)
      have hsrc : (lamCaps L s.name).map Prod.fst = l.map (·.2.1.1) := by
        rw [show l.map (·.2.1.1) = ((l.map (·.2)).map (·.1)).map (·.1) by
          simp only [List.map_map]; rfl, hl2, List.map_fst_zip (by omega)]
      have hst : s.params.map Prod.snd = l.map (·.2.2.2) := by
        rw [show l.map (·.2.2.2) = ((l.map (·.2)).map (·.2)).map (·.2) by
          simp only [List.map_map]; rfl, hl2, List.map_snd_zip (by omega)]
      have : Nonempty Value := ⟨.UnitV⟩
      have hv := fun a ha => quotCap_spec H hty hD hbs hEnv hw hcalls hV hΔ (hargs a ha)
      choose! q w hq hqe hwh hwk using hv
      obtain ⟨-, -, -, j, hj, hve⟩ := quotCall_spec H.toQuotBase hcalls hs hsp hlf hsrc hst (hsrc ▸ hnd) hq hqe
        fun a ha => ⟨hwh a ha, hwk a ha⟩
      obtain ⟨_, _, _, he⟩ := letsFn_clo (O := O) (P := R.program) (ds := (L.ld.lookup s.name).getD [])
        (ps := ps) (b := b) (vs := Inox.Classes.zipBind (l.map (·.2.1.1)) (l.map w))
      rw [he] at hj
      obtain ⟨a1, a2⟩ := takesCode_low hj
      exact ⟨.IntV j, _, trivial, by rw [hu, ← hl1, hve]; rfl, a1, a2⟩

/-- **The applications of a lambda that `quotLiftOk` accepts run its body**, in the graph of the query of
an input with quotients. -/
theorem quotLift_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {l : LiftLam} (he : quotLiftOk R r L es l = true) :
    (l.code (dataOf r) []).Runs (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  unfold quotLiftOk at he
  split at he
  swap
  · cases he
  next ps b h hlf =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at he
  obtain ⟨⟨⟨⟨⟨⟨hlc, hla⟩, hns⟩, hni⟩, hcaps⟩, hbody⟩, s, hs, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩ := he
  have hst := tysBeq_eq _ _ hst
  have hD : dataCheck (dataOf r) = true := by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1
  replace hlc : (L.lc.lookup l.sig.name <|> L.lf.lookup l.sig.name) = some (ps, b, h) := by
    rw [hlc]; exact hlf
  intro hg
  -- the values of the captured variables, in the query and in the input
  have : Nonempty Value := ⟨.UnitV⟩
  have hval := fun p hp => quotCap_spec H hty hD hbs hEnv hw hcalls hV (guard_defs hg).1 (hcaps p hp)
  choose! f wf hf hfe hwf hwfk using hval
  have hbQ := lookups_zipBind LiftCap.id hni (Inox.Joined.forall₂_of_map (P := fun p v => v = f p) f l.caps
    fun _ _ => rfl)
  replace hbQ : ∀ p ∈ l.caps, lookup_var (Inox.Classes.zipBind (l.caps.map LiftCap.id)
      (l.caps.map f)) p.id = .Ok (f p) := fun p hp => by
    obtain ⟨v, h1, rfl⟩ := exists_of_forall₂ hbQ p hp
    exact h1
  obtain ⟨hbI, hkd, hcap, j, hj, hcode⟩ := quotCall_spec H.toQuotBase hcalls hs hsp (hsn ▸ hlf) (hsn ▸ hla) hst hns
    hf hfe fun p hp => ⟨hsn ▸ hwf p hp, hsn ▸ hwfk p hp⟩
  rw [hsd, hsn] at hcode
  have hlkc : ∀ z T, (l.caps.map fun p => (p.id, p.ty)).lookup z = some T →
      ∃ p ∈ l.caps, p.id = z ∧ p.ty = T := fun z T hz => by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hz)
    cases he
    exact ⟨p, hp, rfl, rfl⟩
  have hEt : EnvTy (dataOf r) (l.code (dataOf r) []).ctx
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f))) := by
    intro z T hz v hv
    obtain ⟨p, hp, rfl, rfl⟩ := hlkc z T (by simpa [LiftLam.code] using hz)
    simp only [env_vars] at hv
    rw [hbQ p hp] at hv
    cases hv
    exact hf p hp
  have hEv : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) 1
      (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars)
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.src) (l.caps.map wf)))
      (.Env [] (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)))
      (linkCT O (linkCd O R.program) R L) := by
    refine envOk_caps (ws := l.caps.map f) (List.forall₂_map_left_iff.mpr
      (Inox.Joined.forall₂_of_map f l.caps fun p hp => ?_))
    exact ⟨wf p, hbI p hp, hbQ p hp, hwf p hp, hwfk p hp⟩
  refine ⟨[], _, ⟨hEt, fun z T hz => ?_⟩, quotCode_runs H.toQuotBase hO hTW hty hsrc hS hP hbody hlc
    rfl hEt hEv (hsn ▸ hkd) (hsn ▸ hcap) (hsn ▸ hj) hcode⟩
  obtain ⟨p, hp, rfl, rfl⟩ := hlkc z T (by simpa [LiftLam.code] using hz)
  refine ⟨f p, hbQ p hp, ?_⟩
  have h1 : (l.code (dataOf r) []).caps.lookup p.id = some (p.ty, p.tm) :=
    Inox.Joined.lookup_nodup (p := (p.id, p.ty, p.tm))
      (by simpa only [LiftLam.code, List.map_map, Function.comp_def] using hni)
      (List.mem_map_of_mem (f := fun p : LiftCap => (p.id, p.ty, p.tm)) hp)
  simp only [LamCode.term, h1]
  exact hfe p hp

/-- **The rules about lambdas hold of those of `quotLamTab`**, in the models of the query that have the
values of its variables. -/
theorem quotLamTab_means {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hw : model_wf M) (hA : Agrees (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) (queryVars r)
      (.Env [] bs') M) :
    (quotLamTab R r L es).Means (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M where
  runs q hq := by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
      exact quotLam_runs H hO hTW hty hsrc hS hP hbs hEnv hA.2.1 (List.mem_filter.mp he).2 hq
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      exact quotLift_runs H hO hTW hty hsrc hS hP hbs hEnv hw hA.1 hA.2.1 (List.mem_filter.mp hl).2
  fails _ h := by cases h
  same _ _ _ _ h := by cases h

end

end Inox.Certify
