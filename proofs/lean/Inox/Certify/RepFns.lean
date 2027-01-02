/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BodyItems
public import Inox.Certify.BuiltLink
public import Inox.Certify.CallLink
public import Inox.Certify.LamReadsLink
public import Inox.Quotient.InferSubst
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
# The functions of the representations of results

The solver reads the result of a call of a function of the input as the class of the representation that the call
builds, which it names by a function of its own. In the body of that function, the representations of the results of
inner calls are those that it gives too, where the body of the input's function reads the chosen members of their
classes. `repFns` finds these functions of the query, and `repFns_ok` proves that the class of what they give is the
result of the call (`RepFnOk`): by induction on the evaluation in the input, the representations of the inner results
are members of their classes, and a branch of the body gives equal results with any of these
(`InputRead.QuotientsOk.builts`).
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined
open Inox.Quotient (HasE Built BuiltWith ReadAs TypedArgs Within Veq cmpT readB readFn readRep inList simpleA
  ctorSort detB isRepB RepR)

/-- The expression `e` of the query with its value in the function `g`, under its bindings and in its branches, where
the function `i`, if any, holds of the result, as an invariant. -/
def inCall (g : Id) (i : Option Id) : Expr → Expr
  | .Let x v b => .Let x v (inCall g i b)
  | .IfExpr c a b => .IfExpr c (inCall g i a) (inCall g i b)
  | e => match i with
    | none => .FunctionInvocation g [] [e]
    | some h => .Assume (.FunctionInvocation h [] [.FunctionInvocation g [] [e]]) (.FunctionInvocation g [] [e])

/-- The functions of the query that may be the invariant of the quotient `q`: those of a value of its datatype. -/
def invCands (S : List Sig) (q : ClassSig) : List Id :=
  (S.filter fun s => tysEqB (s.params.map Prod.snd) [.ADTType q.d []] && tyBeq s.ret .BooleanType).map (·.name)

/-- The branches of the body `e` of a function, for `pc`, or else `e` as a single one. -/
def bodyBranches (pc : Bool) (e : Expr) : List (List (Expr × Bool) × Expr) := if pc then branches e else [([], e)]

/-- A read of the representation of the value of the expression `arg` of the input, by the function or field `g`, with the
variable `z` for it: `arg` is lowered to `low`, of the instance `sd` of a datatype in the query, and the quotient is `q`, with
representations of the kind `k`. Where `via` is a function with the arguments `es` in the query, of the kinds `ks`, it gives the
representation. -/
structure RepRead where
  z : Id
  g : Id
  tps : List Ty
  arg : Expr
  low : Expr
  sd : Id
  q : ClassSig
  k : LK
  via : Option (RepFn × List LK)

/-- The expression of the query that `rd` reads the representation of. -/
def RepRead.from (rd : RepRead) : Expr := match rd.via, rd.low with
  | some (e, _), .FunctionInvocation _ _ es' => .FunctionInvocation e.g [] es'
  | _, a => a

section
variable (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id)

/-- The selection of the representation that `rd` reads, in the query. -/
def RepRead.term (rd : RepRead) : Expr := match findCtor (dataOf r) rd.q.c with
  | some (_, _, [(f, _)]) => .ADTSelector rd.from f
  | _ => .Error

/-- `a` is a variable of `xs`. -/
def isVarOf (xs : List Id) : Expr → Bool
  | .Variable x => xs.contains x
  | _ => false

/-- The expressions are of the types. -/
def argTysB (D : List Data) (S : List Sig) (Δ : List (Id × Ty)) : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, T :: Ts => (infer D S Δ e).any (fun K => tyBeq K.ty T) && argTysB D S Δ es Ts
  | _, _ => false

/-- The function of `Rs` that gives the representation of the call `a` of the input, which is lowered to `a'`, of the
instance `sd`, in the types `Δ` of the query, with the kinds of the arguments. -/
def repVia (Rs : List RepFn) (S' : LSig) (Γ : Id → Option (Expr × LK)) (Δ : List (Id × Ty)) (a a' : Expr) (sd : Id)
    (q : ClassSig) : Option (RepFn × List LK) :=
  match a, a' with
  | .FunctionInvocation h hts as, .FunctionInvocation h' [] as' =>
    match Rs.find? (·.f == h'), S'.funAt h hts with
    | some e, some (g, ks, k) =>
      if g == h' && k.eqB (.data sd) && e.q.c == q.c && e.q.d == q.d && e.q.g == q.g &&
          lowersCheck S' 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks) &&
          ((sigsR r).all fun sf => sf.name != h' || argTysB (dataOf r) (sigsR r) Δ as' (sf.params.map Prod.snd)) then some (e, ks) else none
    | _, _ => none
  | _, _ => none

/-- The reads of representations in the expression `p`, a piece of the body of a function of the parameters `xs`, which `Γ`
lowers at `S'`, in the types `Δ` of the query, where the functions `Rs` of the query give representations. -/
def repReads (Rs : List RepFn) (S' : LSig) (Γ : Id → Option (Expr × LK)) (Δ : List (Id × Ty)) (xs : List Id)
    (p : Expr) : Option (List RepRead) :=
  let calls := (paramReads Q.readFns Q.sels xs 1000 p).foldl (fun acc c =>
    if acc.any fun d => d.1 == c.1 && exprBeq d.2.2 c.2.2 && tysEqB d.2.1 c.2.1 then acc else acc ++ [c]) []
  calls.zipIdx.mapM fun ((g, tps, a), j) => match lower S' (fun _ _ => none) 1000 Γ a with
    | some (a', .data sd) =>
      if lowersCheck S' 1000 Γ a a' (.data sd) &&
          (strictAt a 1000 p || isVarOf xs a) then
        (readClass R r L Q es W g sd).bind fun (q, k) =>
          let via := repVia r Rs S' Γ Δ a a' sd q
          if via.isSome || (infer (dataOf r) (sigsR r) Δ a').any (fun K => tysEqB [K.ty] [.ADTType q.d []]) then
            some { z := "read$" ++ toString j, g, tps, arg := a, low := a', sd, q, k, via }
          else none
      else none
    | _ => none

/-- The piece `p'` of the body of a function of the query, of the parameters `ys`, is the lowering of the piece `p` of the
body of the function of the parameters `xs` of the kinds `ks` at `S'`, where those of the query have the types `Δ`, with the representations that `repReads` gives for its
reads, and has values of the kind `k`. -/
def repPieceB (Rs : List RepFn) (S' : LSig) (Δ : List (Id × Ty)) (xs ys : List Id) (ks : List LK) (p p' : Expr)
    (k : LK) : Bool :=
  let P := R.program
  match repReads R r L Q es W Rs S' (argsCtx xs ys ks) Δ xs p with
  | none => false
  | some rds =>
    let rs : NamedReads := rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)
    let zs := rds.map (·.z)
    let named := nameReads rs 1000 p
    -- the representations in the query have the same variables
    let sel (rd : RepRead) : Id := match findCtor (dataOf r) rd.q.c with
      | some (_, _, [(f, _)]) => f
      | _ => ""
    let named' := nameReads (rds.map fun rd => ((rd.z, rd.from, sel rd), [])) 1000 p'
    let back := rds.map fun rd => (rd.z, rd.term r)
    (readNamed P rs named).any (exprBeq · p) && (Inox.Quotient.substChain back named').any (exprBeq · p') &&
      readsApart rs && back.all (fun e => back.all fun e' => !occurs_free e.1 e'.2) &&
      decide (zs ++ ys).Nodup && exprsApart (rds.map (·.arg)) &&
      rds.all (fun rd => (callIds rd.arg).all fun g => (readB P g).isNone && !isRepB P g) &&
      (callIds named).all (fun g => (readB P g).isNone && !isRepB P g) &&
      lowersCheck S' 1000 (argsCtx (zs ++ xs) (zs ++ ys) (rds.map (·.k) ++ ks)) named named' k

/-- The function `e.g` of the query gives the representations of the results of the function of the input that the link lowers to
`e.f`, where those of `Rs` do: each branch of its body builds the representation that the same branch of the input's function
takes the class of, or has the same value. -/
def repFnB (pc : Bool) (Rs : List RepFn) (e : RepFn) : Bool :=
  let P := R.program
  let D := dataOf r
  let ty := Inox.Lowered.kindTy L.srt (L.instTargs R)
  match L.φ.filter (·.2 == e.f), (sigsR r).find? (·.name == e.f), (sigsR r).find? (·.name == e.g),
      lookup_fun (Inox.Quotient.funs (linkProgram R r L)) e.g with
  | [(h, _)], some sf, some sg, .Ok (.FunDef _ [] ys _ _ body') =>
    let f := L.fn h
    let o := L.θs.lookup h
    match lookup_fun R.funs f, (L.sig R).funs f o with
    | .Ok (.FunDef f' tparams xs pts ret body), some (_, ks, .data s) =>
      let θ := o.getD []
      let Θ := tparams.zip θ
      let S' := (L.sig R).at Θ
      let b := readBody Q.readFns Q.sels xs body
      let Ts := ks.map ty
      let piece := repPieceB R r L Q es W Rs S' (ys.zip (sf.params.map Prod.snd)) xs ys ks
      Q.ans.contains e.f && f' == f && R.reached.contains f && (readB P f).isNone && !sf.prop && !sf.app && !sg.prop && !sg.app &&
        noAnswerB R L e.g && !Q.ans.contains e.g &&
        tparams.length == θ.length && xs.length == ks.length && ys.length == ks.length && decide ys.Nodup && decide xs.Nodup &&
        tysEqB (sg.params.map Prod.snd) (sf.params.map Prod.snd) && sf.params.length == ks.length &&
        tyBeq sf.ret (.ADTType e.q.d []) && tyBeq sg.ret (.ADTType e.q.d []) &&
        (sigsR r).any (fun c => c.name == e.q.g && !c.prop && tysEqB (c.params.map Prod.snd) [.ADTType e.q.d []] &&
          tyBeq c.ret (.ADTType e.q.d [])) &&
        Q.abs.any (fun a => (classAt R r L Q es W a).any (fun q => q.c == e.q.c && q.d == e.q.d && q.g == e.q.g) &&
          match L.ctorKinds R a.1 a.2.1 with
          | some (s', [_]) => s' == s
          | _ => false) &&
        (ks.all (repKind (typedInsts R L es).contains) && ks.all (setTags L.srt (L.instTargs R))) &&
        (repKind (comparedSorts es.contains (L.sig R).clSorts) (.data s) && keysIn (L.sig R).eqSorts (.data s)) &&
        tysEqB (pts.map (Inox.Lowered.tyAt Θ)) Ts && pts.all (Inox.Lowered.boundTy Θ) && simpleA Ts &&
        Ts.all (fun U => detB (inList (quotInsts R L)) U && flatTyB (pSs P) U) &&
        Inox.Lowered.boundTy Θ ret && cmpT (cmpSorts P) false (Inox.Lowered.tyAt Θ ret) && (ret matches .ADTType _ _) &&
        SameBody.sameBody xs body b && (exprBeq b body || exprBeq b (SameBody.norm 1000 xs body)) &&
        dataCheck D && qArgF D (foDatas D) sf.ret &&
        R.instsReached.any (fun q => q.1 == f && tysBeq q.2 θ) &&
        (bodyBranches pc b).all fun l => (bodyBranches pc body').any fun l' => l.1.length == l'.1.length &&
          ((l.1.zip l'.1).all fun p => p.1.2 == p.2.2 && piece p.1.1 p.2.1 .prim) &&
          (piece l.2 (inCall e.q.g none l'.2) (.data s) || piece l.2 l'.2 (.data s) ||
            (invCands (sigsR r) e.q).any fun i => piece l.2 (inCall e.q.g (some i) l'.2) (.data s))
    | _, _ => false
  | _, _, _, _ => false

end

/-- The functions of the query with results of a quotient that the graph of the link doesn't answer, each with the functions of `Quots.ans` of
the same parameters and result. -/
def repFnCands (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es W : List Id) : List RepFn :=
  let qs := Q.abs.filterMap (classAt R r L Q es W)
  (sigsR r).flatMap fun s => if s.app || s.prop || !noAnswerB R L s.name || Q.ans.contains s.name then [] else
    match qs.find? fun q => tyBeq s.ret (.ADTType q.d []) with
    | none => []
    | some q => (sigsR r).filterMap fun sf =>
      if Q.ans.contains sf.name && tyBeq sf.ret s.ret && tysEqB (sf.params.map Prod.snd) (s.params.map Prod.snd) then
        some ⟨sf.name, s.name, q⟩ else none

/-- The functions of `repFnCands` that meet `repFnB`, where the others that do give representations. -/
def repFns (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (pc : Bool) : List RepFn :=
  let W := flatInsts R r L (es.length + 1) (typedInsts R L es)
  let C := repFnCands R r L Q es W
  if C.isEmpty then [] else
  if W.all (fun s => (typedInsts R L es).contains s && flatInstB R r L W s) then
    let Rs := (C.length + 1).repeat (fun C => C.filter (repFnB R r L Q es W pc C)) C
    if Rs.all (repFnB R r L Q es W pc Rs) then Rs else []
  else []

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}

omit [FunTyping] [ByResults] in
/-- An expression after the substitutions of `rs` has the value that it has where the variables have those of their
expressions. -/
theorem eval_substChain {G : Graph} {P : Program} {n : Int} {tys : List TypeBinding} {bs : List Binding} :
    ∀ {rs : List (Id × Expr)} {ls : List Value} {e e' : Expr}, Inox.Quotient.substChain rs e = some e' →
      (∀ r ∈ rs, ∀ r' ∈ rs, occurs_free r.1 r'.2 = false) →
      List.Forall₂ (fun r l => feval G O P n (.Env tys bs) r.2 = .Ok l) rs ls → ∀ {bl : List Binding},
      bind_all (rs.map (·.1)) ls = .Ok bl → feval G O P n (.Env tys (bl ++ bs)) e = feval G O P n (.Env tys bs) e'
  | [], _, _, _, h, _, hr, _, hb => by
    cases hr
    cases h
    rw [List.map_nil, bind_all] at hb
    cases hb
    rfl
  | (z, a) :: rs, _, e, e', h, ha, hr, bl, hb => by
    cases hr with
    | @cons _ l _ ls h1 h2 =>
    simp only [Inox.Quotient.substChain, Option.bind_eq_some_iff] at h
    obtain ⟨e1, he, h⟩ := h
    rw [List.map_cons, bind_all] at hb
    split at hb <;> cases hb
    next bl' hb' =>
    rw [← eval_substChain h (fun r hr r' hr' => ha r (.tail _ hr) r' (.tail _ hr')) h2 hb']
    refine Inox.Simplified.subst_eval (env := .Env tys (bl' ++ bs)) ?_ 1000 e e1 he
    rw [feval_bind_apart (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact ha r (.tail _ hr) _ (.head _)) hb']
    exact h1

omit [FunTyping] [ByResults] in
/-- The value of `inCall` is that of the function at the value of the expression. -/
theorem eval_inCall {G : Graph} {P : Program} {g : Id} {i : Option Id} {n : Int} {w : Value} : ∀ {e : Expr} {env : Env},
    feval G O P n env (inCall g i e) = .Ok w →
      ∃ u, feval G O P n env e = .Ok u ∧ fcall G O P n g [] (env_types env) [u] = .Ok w := by
  intro e
  have hcall : ∀ {e : Expr} {env : Env}, feval G O P n env (.FunctionInvocation g [] [e]) = .Ok w →
      ∃ u, feval G O P n env e = .Ok u ∧ fcall G O P n g [] (env_types env) [u] = .Ok w := by
    intro e env h
    rw [fevalA] at h
    simp only [feval_listA] at h
    split at h <;> try cases h
    next vs hvs =>
    split at hvs <;> cases hvs
    next u hu => exact ⟨u, hu, h⟩
  fun_induction inCall g i e with
  | case1 x v b ih =>
    intro env h
    rw [fevalA] at h ⊢
    split at h <;> try cases h
    next u hu =>
    obtain ⟨y, h1, h2⟩ := ih h
    rw [Inox.Simplified.env_types_bind] at h2
    exact ⟨y, by simpa only [hu] using h1, h2⟩
  | case2 c a b iha ihb =>
    intro env h
    rw [fevalA] at h
    split at h <;> try cases h
    next c0 hc =>
    cases c0
    · obtain ⟨u, h1, h2⟩ := ihb h
      exact ⟨u, by rw [fevalA]; simp only [hc]; exact h1, h2⟩
    · obtain ⟨u, h1, h2⟩ := iha h
      exact ⟨u, by rw [fevalA]; simp only [hc]; exact h1, h2⟩
  | case3 e => exact fun {env} h => hcall h
  | case4 e h' =>
    intro env h
    rw [fevalA] at h
    split at h <;> try cases h
    split at h <;> try cases h
    exact hcall h

omit [FunTyping] [ByResults] in
/-- An expression with a value has that of one of `bodyBranches`. -/
theorem bodyBranches_of_eval {G : Graph} {P : Program} {pc : Bool} {e : Expr} {n : Int} {env : Env} {v : Value}
    (h : feval G O P n env e = .Ok v) :
    ∃ l ∈ bodyBranches pc e, (∀ p ∈ l.1, feval G O P n env p.1 = .Ok (.BoolV p.2)) ∧ feval G O P n env l.2 = .Ok v := by
  cases pc
  · exact ⟨_, .head _, (fun _ h' => by cases h'), h⟩
  · exact branches_of_eval e h

omit [FunTyping] [ByResults] in
/-- An expression has the value of the one of `bodyBranches` whose conditions hold. -/
theorem eval_of_bodyBranch {G : Graph} {P : Program} {pc : Bool} {e : Expr} {n : Int} {env : Env} {v : Value}
    {l : List (Expr × Bool) × Expr} (hl : l ∈ bodyBranches pc e)
    (h1 : ∀ p ∈ l.1, feval G O P n env p.1 = .Ok (.BoolV p.2)) (h2 : feval G O P n env l.2 = .Ok v) :
    feval G O P n env e = .Ok v := by
  cases pc
  · cases List.mem_singleton.mp hl; exact h2
  · exact eval_of_branch e l hl h1 h2

omit [FunTyping] [ByResults] in
/-- The expressions of `bodyBranches` are pieces of the body. -/
theorem pieceOf_leaf {pc : Bool} {ret : Ty} {e : Expr} {l : List (Expr × Bool) × Expr} (hl : l ∈ bodyBranches pc e) {s : Id}
    {θ : List Ty} (hr : ret = .ADTType s θ) : PieceOf pc ret e l.2 := by
  cases pc
  · cases List.mem_singleton.mp hl; exact .inl rfl
  · exact .inr ⟨rfl, List.mem_flatMap.mpr ⟨l, hl, .head _⟩, _, _, hr⟩

omit [FunTyping] [ByResults] in
/-- The conditions of `bodyBranches` are pieces of the body. -/
theorem pieceOf_cond {pc : Bool} {ret : Ty} {e : Expr} {l : List (Expr × Bool) × Expr} (hl : l ∈ bodyBranches pc e)
    {q : Expr × Bool} (hq : q ∈ l.1) {s : Id} {θ : List Ty} (hr : ret = .ADTType s θ) : PieceOf pc ret e q.1 := by
  cases pc
  · cases List.mem_singleton.mp hl; cases hq
  · exact .inr ⟨rfl, List.mem_flatMap.mpr ⟨l, hl, .tail _ (List.mem_map_of_mem hq)⟩, _, _, hr⟩

/-- The values of the datatype of a quotient are constructions of a representation. -/
theorem class_shape {F : Value → Prop} (H : QuotBase (cmpSorts R.program) O R r L Q es F) {W : List Id} {e : Id × List Ty × Id}
    {q : ClassSig} (he : classAt R r L Q es W e = some q) {v : Value} (hv : HasV (dataOf r) v (.ADTType q.d [])) :
    ∃ x, v = .ADTV q.c [] [x] := by
  obtain ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -⟩ := classAt_spec he
  obtain ⟨-, ⟨d, i, fs, g1, g2, g3⟩, -⟩ := H.hyps.data _ _ _ _ _ h1 h7 h2
  cases v <;> simp only [HasV] at hv
  obtain ⟨rfl, d1, i1, fs1, a1, a2, a3⟩ := hv
  obtain ⟨hm, p, hp, e⟩ := findCtor_mem a1
  have := h13 _ hm a2 p hp
  rw [e] at this
  subst this
  rw [g1] at a1; cases a1
  rw [g3] at a3
  rename_i vs
  match vs, a3 with
  | [x'], _ => exact ⟨x', rfl⟩
  | [], g3 => exact g3.elim
  | _ :: _ :: _, g3 => exact g3.2.elim

omit [FunTyping] [ByResults] in
/-- What `repVia` gives. -/
theorem repVia_spec {Rs : List RepFn} {S' : LSig} {Γ : Id → Option (Expr × LK)} {Δ : List (Id × Ty)} {a a' : Expr} {sd : Id}
    {q : ClassSig} {e : RepFn} {ks : List LK} (h : repVia r Rs S' Γ Δ a a' sd q = some (e, ks)) :
    e ∈ Rs ∧ ∃ h hts as as', a = .FunctionInvocation h hts as ∧ a' = .FunctionInvocation e.f [] as' ∧
      S'.funAt h hts = some (e.f, ks, .data sd) ∧ e.q.c = q.c ∧ e.q.d = q.d ∧ e.q.g = q.g ∧
      lowersCheck S' 1000 Γ (.Tuple as) (.Tuple as') (.tuple ks) = true ∧
      ∀ sf ∈ sigsR r, sf.name = e.f → argTysB (dataOf r) (sigsR r) Δ as' (sf.params.map Prod.snd) = true := by
  unfold repVia at h
  split at h
  swap
  · cases h
  next g hts as h' as' =>
  split at h
  swap
  · cases h
  next e0 g1 ks1 k1 he hg =>
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨rfl, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
  obtain rfl : e.f = g1 := by simpa using List.find?_some he
  cases LK.eqB_eq _ _ c2
  refine ⟨List.mem_of_find?_eq_some he, _, _, _, _, rfl, rfl, hg, c3, c4, c5, c6, fun sf hs hn => ?_⟩
  have := List.all_eq_true.mp c7 sf hs
  simpa only [hn, bne_self_eq_false, Bool.false_or] using this

omit [ByResults] in
/-- The values of the expressions of `argTysB` are of their types. -/
theorem argTysB_ok {G : Graph} {P : Program} {n : Int} {env : Env} {Δ : List (Id × Ty)}
    (typed : ∀ {e : Expr} {K} {w : Value}, infer (dataOf r) (sigsR r) Δ e = some K → feval G O P n env e = .Ok w →
      HasV (dataOf r) w K.ty) : ∀ {es : List Expr} {Ts : List Ty} {vs : List Value},
      argTysB (dataOf r) (sigsR r) Δ es Ts = true → feval_list G O P n env es = .Ok vs → List.Forall₂ (HasV (dataOf r)) vs Ts
  | [], [], _, _, h => by rw [feval_listA] at h; cases h; exact .nil
  | e :: es, T :: Ts, vs, ht, h => by
    simp only [argTysB, Bool.and_eq_true] at ht
    obtain ⟨K, hK, e1⟩ := (by simpa only [Option.any_eq_true] using ht.1)
    rw [feval_listA] at h
    split at h <;> try cases h
    next v hv =>
    split at h <;> cases h
    next us hus => exact .cons (tyBeq_eq _ _ e1 ▸ typed hK hv) (argTysB_ok typed ht.2 hus)
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by cases h

omit [FunTyping] [ByResults] in
/-- What `repReads` gives. -/
theorem repReads_spec {W : List Id} {Rs : List RepFn} {S' : LSig} {Γ : Id → Option (Expr × LK)} {Δ : List (Id × Ty)}
    {xs : List Id} {p : Expr} {rds : List RepRead} (h : repReads R r L Q es W Rs S' Γ Δ xs p = some rds) : ∀ rd ∈ rds,
      readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k) ∧ lowersCheck S' 1000 Γ rd.arg rd.low (.data rd.sd) = true ∧
      (strictAt rd.arg 1000 p = true ∨ ∃ x ∈ xs, rd.arg = .Variable x) ∧
      rd.via = repVia r Rs S' Γ Δ rd.arg rd.low rd.sd rd.q ∧
      (rd.via.isSome = true ∨ ∃ K, infer (dataOf r) (sigsR r) Δ rd.low = some K ∧ K.ty = .ADTType rd.q.d []) := by
  intro rd hrd
  unfold repReads at h
  dsimp only at h
  obtain ⟨⟨⟨g, tps, a⟩, j⟩, -, h⟩ := mapM_mem h hrd
  dsimp only at h
  split at h
  swap
  · cases h
  next a' sd hlw =>
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨q, k⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  swap
  · cases h
  next hv =>
  cases h
  refine ⟨hq, hc.1, hc.2.imp id fun h => ?_, rfl, (Bool.or_eq_true_iff.mp hv).imp id fun h => ?_⟩
  · unfold isVarOf at h
    split at h
    · exact ⟨_, List.contains_iff_mem.mp h, rfl⟩
    · cases h
  · obtain ⟨K, hK, h⟩ := (by simpa only [Option.any_eq_true] using h)
    exact ⟨K, hK, by simpa using tysEqB_eq h⟩
where
  mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ {b : β}, b ∈ l' →
      ∃ a ∈ l, f a = some b
    | [], _, h, b, hb => by simp at h; subst h; cases hb
    | a :: l, l', h, b, hb => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨b0, h0, l0, h1, rfl⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, .head _, h0⟩
      · obtain ⟨a', ha, h⟩ := mapM_mem h1 hb
        exact ⟨a', .tail _ ha, h⟩

/-- Where a call of the input that the link lowers to one of `e.f` has a value with the fuel `n`, `e.g` gives a representation whose
class is the value of the call in the query. -/
def RepAt (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) (F : Value → Prop)
    (n : Int) (e : RepFn) : Prop :=
  ∀ f o ks k, (L.sig R).funs f o = some (e.f, ks, k) → ∀ Θ tps tenv vs vs' v0, TyOk O Θ (.Env tenv []) →
    (∀ θ, o = some θ → TysAt Θ tps θ) →
    Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks) (.TupleV vs) →
    VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ks vs vs'
      (linkCT O (linkCd O R.program) R L) →
    (∀ sf ∈ sigsR r, sf.name = e.f → List.Forall₂ (HasV (dataOf r)) vs' (sf.params.map Prod.snd)) →
    fcall (linkSrc (cmpSorts R.program) O R F) O R.program n f tps tenv vs = .Ok v0 →
    ∃ m x v', fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m e.g [] [] vs' =
        .Ok (.ADTV e.q.c [] [x]) ∧
      fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m e.f [] [] vs' = .Ok v' ∧
      HasV (dataOf r) (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) ∧
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) e.q
        (.ADTV e.q.c [] [x]) v' ∧ HasV (dataOf r) v' (.ADTType e.q.d [])

/-- The selection of the representation of a construction. -/
theorem eval_repSel {F : Value → Prop} (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    (hPD : ProgData (dataOf r) (linkProgram R r L)) {W : List Id} {c : Id × List Ty × Id} {rd : RepRead}
    (he : classAt R r L Q es W c = some rd.q) {env : Env} {N : Int} {m : Value}
    (hv : feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) N env rd.from =
      .Ok (.ADTV rd.q.c [] [m])) :
    feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) N env (rd.term r) = .Ok m := by
  obtain ⟨c, θ, s, k, f, kr, rfl, h1, h2, h3, -⟩ := classAt_spec he
  have h7 := (classAt_spec he)
  obtain ⟨_, _, _, _, _, _, e1, e2, -, -, -, -, -, -, h7, -⟩ := h7
  cases e1
  cases h1.symm.trans e2
  obtain ⟨-, ⟨d, i, fs, g1, g2, g3⟩, -⟩ := H.hyps.data _ _ _ _ _ h1 h7 h2
  obtain ⟨sel, T, rfl⟩ : ∃ sel T, fs = [(sel, T)] := by
    match fs, g3 with
    | [(a, b)], _ => exact ⟨a, b, rfl⟩
  simp only [RepRead.term, g1]
  rw [fevalA_select, hv]
  dsimp only
  rw [Graph.select_reads]
  have hl : ∃ T', lookup_ctor (Inox.Quotient.ctors (linkProgram R r L)) rd.q.c =
      .Ok (.Constructor rd.q.c d.name [.Param sel T']) := by
    revert hPD
    cases linkProgram R r L with
    | Program fs cs ss is eqm ft =>
    intro hPD
    obtain ⟨⟨ps, a1, a2⟩, -⟩ := hPD.1 _ _ _ _ g1
    cases a2 with
    | cons a3 a4 =>
    cases a4
    rename_i pr
    cases pr
    simp only [FieldParam] at a3
    obtain ⟨rfl, -⟩ := a3
    exact ⟨_, a1⟩
  obtain ⟨T', hl⟩ := hl
  exact selectField_ctor hl

/-- **A read of the representation of an expression that the query has a representation for** is one of a member of its
class, which the selection in the query gives. -/
theorem read_one (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program) {F : Value → Prop}
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {W : List Id} {Rs : List RepFn} {n : Int} (IH : ∀ e ∈ Rs, RepAt O R r L Q es F n e) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {Δ : List (Id × Ty)} {tys : List TypeBinding} {bs bsp : List Binding} {B : Int}
    (hE : EnvOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (L.sig R).kinds
      (quotVals (cmpSorts R.program) O R L es F) B Γ (.Env tys bs) (.Env [] bsp) (linkCT O (linkCd O R.program) R L))
    (hT : ∀ bs, TyOk O Θ (.Env tys bs))
    (hΔ : ∀ x T, Δ.lookup x = some T → ∃ v, lookup_var bsp x = .Ok v ∧ HasV (dataOf r) v T) {rd : RepRead}
    (h1 : readClass R r L Q es W rd.g rd.sd = some (rd.q, rd.k))
    (h2 : lowersCheck ((L.sig R).at Θ) 1000 Γ rd.arg rd.low (.data rd.sd) = true)
    (h4 : rd.via = repVia r Rs ((L.sig R).at Θ) Γ Δ rd.arg rd.low rd.sd rd.q)
    (h5 : rd.via.isSome = true ∨ ∃ K, infer (dataOf r) (sigsR r) Δ rd.low = some K ∧ K.ty = .ADTType rd.q.d []) {va : Value}
    (hva : feval (linkSrc (cmpSorts R.program) O R F) O R.program n (.Env tys bs) rd.arg = .Ok va) :
    ∃ (p : Value × Value) (m' : Value) (B' : Int), ReadAs O R.program (LinkRep (cmpSorts R.program) O R.program)
        (linkCh (cmpSorts R.program) O R F) (linkSrc (cmpSorts R.program) O R F) tys bs (rd.z, rd.arg, rd.g) p.1 p.2 ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) rd.k p.2 ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) rd.k p.2 m'
        (linkCT O (linkCd O R.program) R L) ∧
      (∀ N, B' ≤ N → feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) N (.Env [] bsp)
        (rd.term r) = .Ok m') ∧ ∀ sel, Inox.Quotient.ReadSel R.program rd.g sel → ∃ l, readRep R.program sel va = .Ok l := by
  have : (L.sig R).Applies (linkSrc (cmpSorts R.program) O R F) := H.applies
  have : (L.sig R).Selects (linkSrc (cmpSorts R.program) O R F) := H.selects
  obtain ⟨sel, c, b1, -, b2, b3, k', s', T, b4⟩ := readClass_spec h1
  have hDO := dataOk_of_check hD
  have typed := fun {a' : Expr} {K} (hK : infer (dataOf r) (sigsR r) Δ a' = some K) {m : Int} {w : Value}
      (hw : feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) m (.Env [] bsp) a' = .Ok w) =>
    ((ev hO hL hS hP.2.1 (call_ty' hO hL hS hP m) (infer_sound hDO (foData_of_check hD) _ _ _ _ hK)) (.Env [] bsp) w
      (fun x T hx u hu => by
        obtain ⟨u1, hu1, huT⟩ := hΔ x T hx
        rw [lookup_var_det hu hu1]; exact huT) hw).1
  obtain ⟨f2, va', B1, f3, f4⟩ := LinkLowers.expr H.lowers hO hTW H.source H.apps
    ((lowers_sound _ _).1 _ _ _ _ h2) hE (hT bs) hva
  obtain ⟨x, rfl⟩ := class_value H b2 b3 f2
  -- a construction whose class is the value in the query
  obtain ⟨m', B2, hfrom, hm, hcl, haT⟩ : ∃ m' B2,
      (∀ N, B2 ≤ N → feval (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) N (.Env [] bsp)
        rd.from = .Ok (.ADTV rd.q.c [] [m'])) ∧
      HasV (dataOf r) (.ADTV rd.q.c [] [m']) (.ADTType rd.q.d []) ∧
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) rd.q
        (.ADTV rd.q.c [] [m']) va' ∧ HasV (dataOf r) va' (.ADTType rd.q.d []) := by
    cases hvia : rd.via with
    | none =>
      obtain ⟨K, hK, hKt⟩ := h5.resolve_left (by simp [hvia])
      have haT := typed hK (f4 B1 (Int.le_refl _))
      rw [hKt] at haT
      obtain ⟨m', rfl⟩ := class_shape H b2 haT
      obtain ⟨c0, θ, s, k0, f, kr, rfl, e1, e2, e3, -, -, e5, e6, e7, e8, -, -, -, -, e13, -⟩ := classAt_spec b2
      cases e1.symm.trans b3
      exact ⟨m', B1, by simpa only [RepRead.from, hvia] using f4, haT,
        quotClasses_low H b3 e2 e3 e5 e6 e7 e8 e13 f2 f3 haT, haT⟩
    | some ek =>
      obtain ⟨e, ks⟩ := ek
      obtain ⟨he, h, hts, as, as', ha, hl, hf, c1, c2, c3, hlw, hKt⟩ := repVia_spec (h4.symm.trans hvia)
      rw [ha, fevalA] at hva
      split at hva <;> try cases hva
      next vs hvs =>
      obtain ⟨g2, w', B2, g3, g4⟩ := LinkLowers.expr H.lowers hO hTW H.source H.apps
        ((lowers_sound _ _).1 _ _ _ _ hlw) hE (hT bs) (n := n) (v := .TupleV vs) (by rw [fevalA]; simp only [hvs])
      obtain ⟨vs', rfl, g3⟩ : ∃ vs', w' = .TupleV vs' ∧ VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program
          (linkCd O R.program)) ks vs vs' (linkCT O (linkCd O R.program) R L) := by
        cases w' <;> simp only [VK] at g3
        exact ⟨_, rfl, g3⟩
      obtain ⟨o, ho, hθ⟩ := funAt_spec hf
      have hargs : ∀ N, B2 ≤ N → feval_list (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) N
          (.Env [] bsp) as' = .Ok vs' := by
        intro N hN
        have := g4 N hN
        rw [fevalA] at this
        split at this <;> cases this
        assumption
      obtain ⟨m, x, v', i1, i2, i3, i4, haT⟩ := IH e he h o ks _ ho Θ hts tys vs vs' _ (hT []) hθ g2 g3
        (fun sf hs hn => argTysB_ok (fun hK hw => typed hK hw) (hKt sf hs hn) (hargs B2 (Int.le_refl _))) hva
      have hv' : v' = va' := by
        have h1 := f4 (max (max B1 B2) m) (by omega)
        rw [hl, fevalA, hargs _ (by omega)] at h1
        have h2 := (Inox.FMono.fcall_mono_all hO (by omega : m ≤ max (max B1 B2) m) _ _ _ _).ok i2
        exact Result.Ok.inj (h2.symm.trans h1)
      subst hv'
      rw [c1, c2] at i3
      refine ⟨x, max B2 m, fun N hN => ?_, i3, ?_, c2 ▸ haT⟩
      · simp only [RepRead.from, hvia, hl]
        rw [fevalA, hargs _ (by omega)]
        rw [← c1]
        exact (Inox.FMono.fcall_mono_all hO (by omega : m ≤ N) _ _ _ _).ok i1
      · obtain ⟨n1, w1, j1, j2, j3⟩ := i4
        exact ⟨n1, w1, by rw [← c3, ← c1]; exact j1, c2 ▸ j2, j3⟩
  obtain ⟨d0, f, y, m, d1, d2, d3, d4, d5⟩ := read_up hO H b2 (readClass_bool h1) b3 f2 f3 haT hm hcl
  refine ⟨(y, m), m', B2, ⟨n, c.1, c.2.1, x, f, sel, hva, d1, b1, by rw [d2]; exact readRep_ctor d1 b4, d3⟩, d4, d5,
    fun N hN => eval_repSel H hP.2.1 b2 (hfrom N hN), fun sel' hs => ?_⟩
  cases Inox.Quotient.readSel_unique b1 hs
  exact ⟨x, readRep_ctor d1 b4⟩

omit [FunTyping] [ByResults] in
/-- Values for each element of a list, from some number on. -/
theorem collect {α β : Type} {P : α → β → Prop} {E : α → β → Int → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∃ b B, P a b ∧ ∀ N : Int, B ≤ N → E a b N) →
      ∃ (bs : List β) (B : Int), List.Forall₂ P l bs ∧ ∀ N, B ≤ N → List.Forall₂ (fun a b => E a b N) l bs
  | [], _ => ⟨[], 0, .nil, fun _ _ => .nil⟩
  | a :: l, h => by
    obtain ⟨b, B, h1, h2⟩ := h a (.head _)
    obtain ⟨bs, B', h3, h4⟩ := collect fun a h' => h a (.tail _ h')
    exact ⟨b :: bs, max B B', .cons h1 h3, fun N hN => .cons (h2 N (by omega)) (h4 N (by omega))⟩

omit [FunTyping] [ByResults] in
/-- The values of kinds and their lowerings, one for each element of a list. -/
theorem collect_has {α : Type} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
    {k : α → LK} : ∀ {l : List α} {ps : List ((Value × Value) × Value)},
    List.Forall₂ (fun a p => Has T Cd (k a) p.1.2 ∧ VK K C (k a) p.1.2 p.2 CT) l ps →
      Has T Cd (.tuple (l.map k)) (.TupleV (ps.map (·.1.2))) ∧ VKs K C (l.map k) (ps.map (·.1.2)) (ps.map (·.2)) CT
  | _, _, .nil => ⟨.tupleNil, by simp [VKs]⟩
  | _, _, .cons h hs => by
    obtain ⟨h1, h2⟩ := collect_has hs
    exact ⟨.tupleCons h.1 h1, by simp only [List.map_cons, VKs]; exact ⟨h.2, h2⟩⟩

/-- **A piece of the body of a function of the input, and its lowering with the representations that the query has** for its reads,
have equal values. -/
theorem piece_up (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program)
    {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop} {pc : Bool} (hA : R.QuotientsOk O C pc)
    (H : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O)) (hS : SigOk (dataOf r) (sigsR r))
    (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (dataOf r) (sigsR r) (linkProgram R r L))
    {W : List Id} {Rs : List RepFn} {n : Int} (IH : ∀ e ∈ Rs, RepAt O R r L Q es (R.Answers O) n e) {Θ : List (Id × Ty)}
    {f : Id} {tparams xs ys : List Id} {pts : List Ty} {ret : Ty} {body b : Expr} {ks : List LK}
    (hlk : lookup_fun (Inox.Quotient.funs R.program) f = .Ok (.FunDef f tparams xs pts ret body)) (hre : f ∈ R.reached)
    (hrf : readFn R.program f = none) {tps : List Ty} {tenv : List TypeBinding} (hl : tparams.length = tps.length)
    (hcmp : cmpT (cmpSorts R.program) false (O.resolve (bind_types tparams tps tenv) ret) = true)
    (hsame : SameBody.sameBody xs body b = true)
    (hb : b = body ∨ b = SameBody.norm 1000 xs body) (hinst : (f, O.resolve_all tenv tps) ∈ R.instsReached)
    {vs vs' : List Value} {bs bsp : List Binding} (hargs : TypedArgs O R.program f tps tenv vs)
    (hk : ks.all (repKind (typedInsts R L es).contains) = true)
    (hv : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.tuple ks) (.TupleV vs))
    (hvk : VKs (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) ks vs vs'
      (linkCT O (linkCd O R.program) R L))
    (hbs : bind_all xs vs = .Ok bs) (hbsp : bind_all ys vs' = .Ok bsp) (hxl : xs.length = ks.length)
    (hyl : ys.length = ks.length) (hxn : xs.Nodup) (hyn : ys.Nodup)
    (hT : ∀ bs, TyOk O Θ (.Env (bind_types tparams tps tenv) bs)) {Δ : List (Id × Ty)}
    (hΔ : ∀ x T, Δ.lookup x = some T → ∃ v, lookup_var bsp x = .Ok v ∧ HasV (dataOf r) v T) {p p' : Expr} {k : LK}
    (hp : PieceOf pc ret b p) (h : repPieceB R r L Q es W Rs ((L.sig R).at Θ) Δ xs ys ks p p' k = true) {u : Value}
    (hu : feval (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n (.Env (bind_types tparams tps tenv) bs) p =
      .Ok u) :
    ∃ w w' m, Veq O R.program u w true ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) k w ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k w w'
        (linkCT O (linkCd O R.program) R L) ∧
      ∀ N, m ≤ N → feval (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) N
        (.Env [] bsp) p' = .Ok w' := by
  have : (L.sig R).Applies (Inox.Quotient.classGraph O R.program
      (linkCh (cmpSorts R.program) O R (R.Answers O)) (fun _ => none) (R.Answers O)) := H.applies
  have : (L.sig R).Selects (Inox.Quotient.classGraph O R.program
      (linkCh (cmpSorts R.program) O R (R.Answers O)) (fun _ => none) (R.Answers O)) := H.selects
  unfold repPieceB at h
  dsimp only at h
  split at h
  · cases h
  next rds hrds =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := h
  generalize nameReads (rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)) 1000 p = named at *
  generalize nameReads _ 1000 p' = named' at *
  have hspec := repReads_spec hrds
  obtain ⟨bsp0, hbsp0, hEp⟩ := envOk_args (G := linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O))
    (O := O) (Q := linkProgram R r L) (tys := bind_types tparams tps tenv) hyn hxl hyl hv hvk hbs
  cases hbsp0.symm.trans hbsp
  -- the reads
  have hread : ∀ rd ∈ rds, ∃ va, feval (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n
      (.Env (bind_types tparams tps tenv) bs) rd.arg = .Ok va := by
    intro rd hrd
    obtain ⟨-, -, h, -⟩ := hspec rd hrd
    rcases h with h | ⟨x, hx, h⟩
    · exact strictAt_ok 1000 h hu
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hlv := Inox.Lowered.vks_length hvk
      exact ⟨vs[i]'(by omega), by
        rw [h, fevalA]; exact lookup_bind_get hxn hbs i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _)⟩
  obtain ⟨ps, B0, hps, hev⟩ := collect (α := RepRead) (β := (Value × Value) × Value)
    (P := fun rd p => ReadAs O R.program (LinkRep (cmpSorts R.program) O R.program)
        (linkCh (cmpSorts R.program) O R (R.Answers O)) (linkSrc (cmpSorts R.program) O R (R.Answers O))
        (bind_types tparams tps tenv) bs (rd.z, rd.arg, rd.g) p.1.1 p.1.2 ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) rd.k p.1.2 ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) rd.k p.1.2 p.2
        (linkCT O (linkCd O R.program) R L))
    (E := fun rd p N => feval (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) N
      (.Env [] bsp) (rd.term r) = .Ok p.2)
    (fun rd hrd => by
      obtain ⟨va, hva⟩ := hread rd hrd
      obtain ⟨s1, s2, -, s4, s5⟩ := hspec rd hrd
      obtain ⟨p, m', B', a1, a2, a3, a4, -⟩ := read_one hO hL hTW H hS hD hP IH hEp hT hΔ s1 s2 s4 s5 hva
      exact ⟨(p, m'), B', ⟨a1, a2, a3⟩, a4⟩)
  obtain ⟨m2, m3⟩ := collect_has (k := fun rd : RepRead => rd.k) (hps.imp fun _ _ h => h.2)
  have m1 := hps.imp fun _ _ h => h.1
  have hpl := hps.length_eq
  have hlv := Inox.Lowered.vks_length hvk
  -- the piece with variables for its reads
  let Bt : Built := { fn := f, targs := tps, tenv, reads := rds.map fun rd => (rd.z, rd.arg, rd.g), body := named }
  obtain ⟨_, hnamed, h⟩ := (by simpa only [Option.any_eq_true] using c1)
  cases exprBeq_eq _ _ h
  have hap : ∀ r1 ∈ rds.map (fun rd => ((rd.z, rd.arg, rd.g), rd.tps)),
      ∀ r2 ∈ rds.map (fun rd => ((rd.z, rd.arg, rd.g), rd.tps)), occurs_free r1.1.1 r2.1.2.1 = false := by
    simp only [readsApart, List.all_eq_true, Bool.not_eq_true'] at c3
    exact c3
  have noRead : ∀ {g : Id}, ((readB R.program g).isNone && !isRepB R.program g) = true →
      readFn R.program g = none ∧ ¬ Inox.Quotient.IsRep R.program g := by
    intro g h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Inox.Quotient.readB_eq, Bool.not_eq_true'] at h
    exact ⟨h.1, fun h' => by rw [Inox.Quotient.isRepB_iff.mpr h'] at h; cases h.2⟩
  have hB := hA.builts Bt ⟨hre, hrf, tparams, xs, pts, ret, body, b, p, rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps),
    hlk, hl, hcmp, by simp [Bt], hnamed, hsame, c3, by simpa [Function.comp_def] using exprsApart_nodup c6, by
      intro r1 hr1 g hg
      obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hr1
      exact noRead (List.all_eq_true.mp (List.all_eq_true.mp c7 rd hrd) g hg),
    fun g hg => noRead (List.all_eq_true.mp c8 g hg), hb, hp, hinst⟩
  obtain ⟨bl, hbl⟩ := Inox.Bridge.bind_all_ok (ids := Bt.reads.map (·.1) ++ xs) (vs := (ps.map (·.1)).map (·.1) ++ vs)
    (by simp [Bt, hpl, hxl, hlv.2])
  obtain ⟨bm, hbm⟩ := Inox.Bridge.bind_all_ok (ids := Bt.reads.map (·.1) ++ xs) (vs := (ps.map (·.1)).map (·.2) ++ vs)
    (by simp [Bt, hpl, hxl, hlv.2])
  have hzs : Bt.reads.map (·.1) = rds.map (·.z) := by simp [Bt]
  obtain ⟨bs2, hbs2, hE⟩ := envOk_args (G := linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O))
    (O := O) (Q := linkProgram R r L) (tys := bind_types tparams tps tenv) (xs := rds.map (·.z) ++ xs) c5 (by simp [hxl]) (by simp [hyl])
    (has_append m2 hv) (vks_append m3 hvk) (bs := bm)
    (by have h := hbm; rw [hzs, List.map_map] at h; exact h)
  obtain ⟨w, w', m, h1, h2, h3, h4⟩ := built_piece hO hTW H.lowers H.source H.apps hB (List.mem_singleton.mpr rfl)
    (rs := rds.map fun rd => ((rd.z, rd.arg, rd.g), rd.tps)) (by simp [Bt]) hlk hnamed hap hargs
    (fun u hu f hf => (no_holds H.typedKinds.eqOk hv (repKind_tuple.trans hk) f (.tuple hu hf)).elim) hbs
    (fun r1 hr1 m0 u sel hu hsel => by
      obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp hr1
      obtain ⟨va, hva⟩ := hread rd hrd
      obtain ⟨s1, s2, -, s4, s5⟩ := hspec rd hrd
      obtain ⟨_, _, _, -, -, -, -, a5⟩ := read_one hO hL hTW H hS hD hP IH hEp hT hΔ s1 s2 s4 s5 hva
      have e1 := (Inox.FMono.feval_mono_all hO (le_max_left n m0) _ _).ok hva
      have e2 := (Inox.FMono.feval_mono_all hO (le_max_right n m0) _ _).ok hu
      have e3 : (Result.Ok va : Result Value) = .Ok u := e1.symm.trans e2
      cases e3
      exact a5 sel hsel)
    (ms := ps.map (·.1)) (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr m1)) hbl hbm
    ((lowers_sound _ _).1 _ _ _ _ c9) hE (hT bm) hu
  refine ⟨w, w', max m B0, h1, h2, h3, fun N hN => ?_⟩
  obtain ⟨bz, hbz⟩ := Inox.Bridge.bind_all_ok (ids := rds.map (·.z)) (vs := ps.map (·.2)) (by simp [hpl])
  cases (Inox.Steps.Quant.bind_all_append hbz hbsp).symm.trans hbs2
  obtain ⟨_, hback, h⟩ := (by simpa only [Option.any_eq_true] using c2)
  cases exprBeq_eq _ _ h
  rw [← eval_substChain hback (by simpa only [List.all_eq_true, Bool.not_eq_true'] using c4)
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hev N (by omega)))) (bl := bz)
    (by rw [← hbz, List.map_map]; rfl)]
  exact h4 N (by omega)

omit [FunTyping] [ByResults] in
/-- What holds of each element of a list from some number on holds of all of them from some number on. -/
theorem bound_all {α : Type} {E : α → Int → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ B, ∀ N : Int, B ≤ N → E a N) →
    ∃ B, ∀ N : Int, B ≤ N → ∀ a ∈ l, E a N
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | a :: l, h => by
    obtain ⟨B, h1⟩ := h a (.head _)
    obtain ⟨B', h2⟩ := bound_all fun a h' => h a (.tail _ h')
    refine ⟨max B B', fun N hN b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 N (by omega)
    · exact h2 N (by omega) b hb

omit [FunTyping] [ByResults] in
/-- The elements of two lists of the same length at the same position. -/
theorem zip_partner {α β : Type} : ∀ {l : List α} {l' : List β}, l.length = l'.length → ∀ {b : β}, b ∈ l' →
    ∃ a ∈ l, (a, b) ∈ l.zip l'
  | [], [], _, _, h => by cases h
  | a :: l, b' :: l', hl, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, .head _, .head _⟩
    · obtain ⟨a', h1, h2⟩ := zip_partner (by simpa using hl) h
      exact ⟨a', .tail _ h1, .tail _ h2⟩

omit [FunTyping] [ByResults] in
/-- The value of the body of a function without type parameters that the graph doesn't answer is that of the call. -/
theorem fcall_of_body {G : Graph} {P : Program} {g g' : Id} {ys : List Id} {pts : List Ty} {ret : Ty} {body : Expr}
    (h : lookup_fun (Inox.Quotient.funs P) g = .Ok (.FunDef g' [] ys pts ret body)) (hG : G g = none) {vs : List Value}
    {bs : List Binding} (hbs : bind_all ys vs = .Ok bs) {N : Int} (hN : 0 < N) {v : Value}
    (hv : feval G O P (N - 1) (.Env [] bs) body = .Ok v) : fcall G O P N g [] [] vs = .Ok v := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [Inox.Quotient.funs] at h
  rw [fcallA, dite_eq_right (by omega), hG]
  simp only [h, hbs, bind_types]
  exact hv

/-- **A function of the query that `repFnB` accepts gives representations**, where the functions of `Rs` do for the calls with less
fuel. -/
theorem repAt_step (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program)
    (hty : quotTypesCheck R L es = true)
    {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop} {pc : Bool} (hA : R.QuotientsOk O C pc) (hQ : L.quots = some Q)
    (H : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O)) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (dataOf r) (sigsR r) (linkProgram R r L))
    {W : List Id} {Rs : List RepFn} {n : Int} (IH : ∀ e ∈ Rs, RepAt O R r L Q es (R.Answers O) (n - 1) e) {e : RepFn}
    (h : repFnB R r L Q es W pc Rs e = true) : RepAt O R r L Q es (R.Answers O) n e := by
  intro f o ks k hfun Θ0 tps tenv vs vs' v0 hT0 hθ0 hv hvk hvT hc0
  unfold repFnB at h
  dsimp only at h
  split at h
  swap
  · cases h
  next h0 g0 sf sg g' ys pts' ret' body' hφ hsf hsg hlg =>
  split at h
  swap
  · cases h
  next f' tparams xs pts ret body g1 ks1 s hlk hfk =>
  obtain rfl : g0 = e.f := by
    have : (h0, g0) ∈ L.φ.filter (·.2 == e.f) := by rw [hφ]; exact .head _
    simpa using (List.mem_filter.mp this).2
  obtain ⟨rfl, rfl⟩ := funs_unique hφ hfun rfl
  cases hfk.symm.trans hfun
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩,
    c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, c22, c22'⟩, c23, c23'⟩, c24⟩, c25⟩, c26⟩, c27⟩, c28⟩, c29⟩, c30⟩, c31⟩, c32⟩,
    c33⟩, c34⟩, c35⟩, c36⟩ := h
  subst c2
  have : (L.sig R).Applies (linkSrc (cmpSorts R.program) O R (R.Answers O)) := H.applies
  have : (L.sig R).Selects (linkSrc (cmpSorts R.program) O R (R.Answers O)) := H.selects
  have hsfm := List.mem_of_find?_eq_some hsf
  have hsgm := List.mem_of_find?_eq_some hsg
  have hsfn : sf.name = e.f := by simpa using List.find?_some hsf
  have hsgn : sg.name = e.g := by simpa using List.find?_some hsg
  have hsfr := tyBeq_eq _ _ c18
  have hsgr := tyBeq_eq _ _ c19
  have hvf := hvT sf hsfm hsfn
  -- the call in the input
  have hrf : readFn R.program (L.fn h0) = none := by
    rw [← Inox.Quotient.readB_eq]; exact Option.isNone_iff_eq_none.mp c4
  have hGf : linkSrc (cmpSorts R.program) O R (R.Answers O) (L.fn h0) = none := by
    simp [linkSrc, Inox.Quotient.classGraph, Inox.Quotient.readGraph,
      Inox.Quotient.resultGraph, hrf]
  obtain ⟨gg, hgg, -⟩ := ansGraph_ok (Gs := linkSrc (cmpSorts R.program) O R (R.Answers O))
    (G := baseGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) (O := O) (Ps := R.program)
    (P := linkProgram R r L) (S := L.sig R)
    (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
    (Cd := quotVals (cmpSorts R.program) O R L es (R.Answers O))
    (CT := linkCT O (linkCd O R.program) R L) c1
  obtain ⟨hv0, v', hvv, hcv⟩ : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.data s) v0 ∧
      ∃ v', VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) v0 v'
        (linkCT O (linkCd O R.program) R L) ∧
        ∀ N : Int, 1 ≤ N → fcall (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) N e.f
          [] [] vs' = .Ok v' := by
    rcases H.lowers.none _ _ _ _ _ hfun hGf with h | ⟨gg', h1, h2⟩
    · rw [hgg] at h; cases h
    · cases hgg.symm.trans h1
      obtain ⟨h3, v1, h4, h5⟩ := (h2 _ _ _ _ _ hT0 hθ0 hv hvk n).1 v0 hc0
      exact ⟨h3, v1, h4, fun N hN => by rw [fcall_graph hgg (by omega)]; exact h5⟩
  have hv1 : HasV (dataOf r) v' (.ADTType e.q.d []) := by
    rw [← hsfr]
    exact (call_ty' hO hL hS hP 1).1 sf hsfm c5 [] vs' v' hvf (by rw [hsfn]; exact hcv 1 (Int.le_refl _))
  -- its type arguments
  have hlk' : lookup_fun (Inox.Quotient.funs R.program) (L.fn h0) =
      .Ok (.FunDef (L.fn h0) tparams xs pts ret body) := hlk
  obtain ⟨tps1, hc1, hl1, hr1⟩ : ∃ tps1,
      fcall (linkSrc (cmpSorts R.program) O R (R.Answers O)) O R.program n (L.fn h0) tps1 tenv vs = .Ok v0 ∧
        tparams.length = tps1.length ∧ O.resolve_all tenv tps1 = (L.θs.lookup h0).getD [] := by
    cases ho : L.θs.lookup h0 with
    | none =>
      rw [ho] at c11
      obtain rfl : tparams = [] := by simpa using c11
      exact ⟨[], (fcall_noTparams hlk' _ _ _ _).symm.trans hc0, rfl, by rw [hO.resolve_all]; rfl⟩
    | some θ =>
      have h1 := hθ0 θ ho
      have h2 := h1.1
      rw [ho] at c11
      refine ⟨tps, hc0, ?_, tysAt_resolve hO hT0 h1⟩
      simpa [← h2] using c11
  generalize hΘ : tparams.zip ((L.θs.lookup h0).getD []) = Θ at *
  have hTy : ∀ bs, TyOk O Θ (.Env (bind_types tparams tps1 tenv) bs) := fun bs => hΘ ▸ tyOk_bind hO hr1
  have hlv := Inox.Lowered.vks_length hvk
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := xs) (vs := vs) (c12.trans hlv.2)
  obtain ⟨bsp, hbsp⟩ := Inox.Bridge.bind_all_ok (ids := ys) (vs := vs') (by omega)
  have hf : Inox.Encoded.FunIn (L.fn h0) tparams xs body R.program := by
    revert hlk'
    cases R.program
    exact fun h => ⟨_, _, h⟩
  obtain ⟨-, bs1, hbs1, hbody⟩ := fcall_inv hGf hf hc1
  cases hbs1.symm.trans hbs
  have hTs := tysEqB_eq c24
  have hW1 := hty
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hW1
  have hres : pts.map (O.resolve (bind_types tparams tps1 tenv)) =
      ks.map (Inox.Lowered.kindTy L.srt (L.instTargs R)) := by
    rw [← hTs]
    exact List.map_congr_left fun t ht => resolve_tyAt hO (hTy bs) (List.all_eq_true.mp c25 t ht)
  have hargs : TypedArgs O R.program (L.fn h0) tps1 tenv vs :=
    typedArgs_of_has hW1.1.1.1.1.1.1.1.1 hO hTW hlk' hres
      (fun U hU => by simpa [InstTy] using List.all_eq_true.mp c27 U hU) c26 hbs
      (by simpa using hlv.2.symm) (hasE_of_hass H.typedKinds H.typedTys (fun _ h => h) c22 c22' hv)
      (stored_of_hass (E := (typedInsts R L es).contains) (fun _ h => h) c22 c22' hv)
  have hΔ : ∀ x T, (ys.zip (sf.params.map Prod.snd)).lookup x = some T →
      ∃ v, lookup_var bsp x = .Ok v ∧ HasV (dataOf r) v T := by
    have hle : ys.length = (sf.params.map Prod.snd).length := by simp [c13, c17]
    refine fun x T hx => Inox.Bridge.bind_lookup _ vs' bsp ?_ ?_ x T hx
    · rwa [List.map_fst_zip (by omega)]
    · rwa [List.map_snd_zip (by omega)]
  have piece := fun {p p' : Expr} {k : LK} (hp : PieceOf pc ret (readBody Q.readFns Q.sels xs body) p)
      (h : repPieceB R r L Q es W Rs ((L.sig R).at Θ) (ys.zip (sf.params.map Prod.snd)) xs ys ks p p' k = true) {u : Value}
      (hu : feval _ _ _ _ _ p = .Ok u) => piece_up hO hL hTW hA H hS c33 hP IH hlk' (List.contains_iff_mem.mp c3) hrf hl1
        (by
          have e : O.resolve (bind_types tparams tps1 tenv) ret = _ := resolve_tyAt hO (hTy bs) c28
          rw [e]; exact c29) c31
        ((Bool.or_eq_true_iff.mp c32).imp (exprBeq_eq _ _) (exprBeq_eq _ _))
        (by
          obtain ⟨q, hq, e⟩ := List.any_eq_true.mp c35
          simp only [Bool.and_eq_true, beq_iff_eq] at e
          obtain ⟨e1, e2⟩ := e
          have e2 := tysBeq_eq _ _ e2
          rw [hr1, ← e1, ← e2]
          exact hq) hargs c22 hv hvk hbs hbsp c12 c13 c15 c14 hTy hΔ hp h hu
  rw [← Inox.SameBody.sameBody_eval c31 (bind_bound hbs)] at hbody
  obtain ⟨l, hl, hc1, hleaf⟩ := bodyBranches_of_eval hbody
  obtain ⟨l', hl', hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp c36 l hl)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hcheck
  obtain ⟨⟨hlen, hconds⟩, hlast⟩ := hcheck
  obtain ⟨s0, θ0, hadt⟩ : ∃ s θ, ret = .ADTType s θ := by
    revert c30
    cases ret <;> simp
  -- its conditions
  obtain ⟨B1, hB1⟩ := bound_all (l := l'.1) (E := fun q N =>
      feval (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) N (.Env [] bsp) q.1 =
        .Ok (.BoolV q.2)) (fun q hq => by
    obtain ⟨q0, hq0, hz⟩ := zip_partner hlen hq
    obtain ⟨e1, e2⟩ := hconds _ hz
    obtain ⟨w, w', m, h1, h2, h3, h4⟩ := piece (pieceOf_cond hl hq0 hadt) e2 (hc1 q0 hq0)
    obtain ⟨hp, rfl⟩ := h3
    cases veq_prim hO rfl hp h1
    exact ⟨m, fun N hN => e1 ▸ h4 N hN⟩)
  -- the expression in it
  obtain ⟨u, B2, w, w', hu, h1, h2, h3, hcase⟩ : ∃ (u : Value) (B2 : Int) (w w' : Value),
      (∀ N, B2 ≤ N → feval (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) N
        (.Env [] bsp) l'.2 = .Ok u) ∧ Veq O R.program v0 w true ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.data s) w ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) w w'
        (linkCT O (linkCd O R.program) R L) ∧
      (u = w' ∨ ∃ m, fcall (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) m e.q.g
        [] [] [u] = .Ok w') := by
    have hp : PieceOf pc ret (readBody Q.readFns Q.sels xs body) l.2 := pieceOf_leaf hl hadt
    have hlast : (∃ i, repPieceB R r L Q es W Rs ((L.sig R).at Θ) (ys.zip (sf.params.map Prod.snd)) xs ys ks l.2
          (inCall e.q.g i l'.2) (.data s) = true) ∨
        repPieceB R r L Q es W Rs ((L.sig R).at Θ) (ys.zip (sf.params.map Prod.snd)) xs ys ks l.2 l'.2 (.data s) = true := by
      rcases hlast with (h | h) | h
      · exact .inl ⟨none, h⟩
      · exact .inr h
      · obtain ⟨i, -, h⟩ := List.any_eq_true.mp h
        exact .inl ⟨some i, h⟩
    rcases hlast with ⟨_, h⟩ | h
    · obtain ⟨w, w', m, h1, h2, h3, h4⟩ := piece hp h hleaf
      obtain ⟨u, h5, h6⟩ := eval_inCall (h4 m (Int.le_refl _))
      exact ⟨u, m, w, w', fun N hN => (Inox.FMono.feval_mono_all hO hN _ _).ok h5, h1, h2, h3, .inr ⟨m, h6⟩⟩
    · obtain ⟨w, w', m, h1, h2, h3, h4⟩ := piece hp h hleaf
      exact ⟨w', m, w, w', h4, h1, h2, h3, .inl rfl⟩
  -- the call of the function that gives the representation
  have hcg : ∀ N, max 0 (max B1 B2) + 1 ≤ N → fcall (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O
      (linkProgram R r L) N e.g [] [] vs' = .Ok u := fun N hN =>
    fcall_of_body hlg (linkGraph_none hQ c9) hbsp (by omega)
      (eval_of_bodyBranch hl' (hB1 (N - 1) (by omega)) (hu (N - 1) (by omega)))
  have huT : HasV (dataOf r) u (.ADTType e.q.d []) := by
    rw [← hsgr]
    exact (call_ty' hO hL hS hP _).1 sg hsgm c7 [] vs' u (tysEqB_eq c16 ▸ hvf) (by rw [hsgn]; exact hcg _ (Int.le_refl _))
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp c21
  simp only [Bool.and_eq_true] at ha
  obtain ⟨ha, hak⟩ := ha
  obtain ⟨q, hq, ha⟩ := (by simpa only [Option.any_eq_true] using ha)
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨q1, q2⟩, q3⟩ := ha
  obtain ⟨x, hux⟩ := class_shape H hq (q2 ▸ huT)
  rw [q1] at hux
  subst hux
  refine ⟨max 1 (max 0 (max B1 B2) + 1), x, v', hcg _ (by omega), hcv _ (by omega), huT, ?_, hv1⟩
  have hveq := fun (hw1 : HasV (dataOf r) w' (.ADTType e.q.d [])) =>
    (H.hyps.veq_iff c23' c23 hv0 h2 hvv h3 (qArgF_spec (hsfr ▸ c34)).1 (qArgF_spec (hsfr ▸ c34)).2 hv1 hw1).1 h1
  rcases hcase with rfl | ⟨m, hm⟩
  · obtain ⟨c0, θ, s', k0, f, kr, rfl, e1, e2, e3, -, -, e5, e6, e7, e8, -, -, -, -, e13, -⟩ := classAt_spec hq
    rw [e1] at hak
    obtain rfl : s' = s := by simpa using hak
    obtain ⟨n1, w1, j1, j2, j3⟩ := quotClasses_low H e1 e2 e3 e5 e6 e7 e8 e13 h2 h3 (q2 ▸ huT)
    exact ⟨n1, w1, q3 ▸ j1, q2 ▸ j2, j3.trans (hveq huT).symm⟩
  · obtain ⟨sq, hsq, hs⟩ := List.any_eq_true.mp c20
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
    have hw1 : HasV (dataOf r) w' (.ADTType e.q.d []) := by
      rw [← tyBeq_eq _ _ s4]
      exact (call_ty' hO hL hS hP m).1 sq hsq s2 [] _ w' (by rw [tysEqB_eq s3]; exact .cons huT .nil) (by rw [s1]; exact hm)
    exact ⟨m, w', hm, hw1, (hveq hw1).symm⟩

omit [FunTyping] [ByResults] in
/-- The signatures and the quotient of a function that `repFnB` accepts. -/
theorem repFnB_sigs {W : List Id} {Rs : List RepFn} {e : RepFn} {pc : Bool} (h : repFnB R r L Q es W pc Rs e = true) :
    Q.ans.contains e.f = true ∧ ∃ sf sg, (sigsR r).find? (·.name == e.f) = some sf ∧
      (sigsR r).find? (·.name == e.g) = some sg ∧ sf.app = false ∧ sf.prop = false ∧ sg.prop = false ∧
      sg.params.map Prod.snd = sf.params.map Prod.snd ∧ sf.ret = .ADTType e.q.d [] ∧
      ∃ h0 g1 ks s, L.φ.filter (·.2 == e.f) = [(h0, e.f)] ∧ (readB R.program (L.fn h0)).isNone = true ∧
        (L.sig R).funs (L.fn h0) (L.θs.lookup h0) = some (g1, ks, .data s) ∧
        ∃ a q k, classAt R r L Q es W a = some q ∧ q.c = e.q.c ∧ q.d = e.q.d ∧ q.g = e.q.g ∧
          L.ctorKinds R a.1 a.2.1 = some (s, [k]) := by
  unfold repFnB at h
  dsimp only at h
  split at h
  swap
  · cases h
  next h0 g0 sf sg g' ys pts' ret' body' hφ hsf hsg hlg =>
  split at h
  swap
  · cases h
  next f' tparams xs pts ret body g1 ks1 s hlk hfk =>
  obtain rfl : g0 = e.f := by
    have : (h0, g0) ∈ L.φ.filter (·.2 == e.f) := by rw [hφ]; exact .head _
    simpa using (List.mem_filter.mp this).2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩,
    c14⟩, c15⟩, c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨a, -, ha⟩ := List.any_eq_true.mp c21
  simp only [Bool.and_eq_true] at ha
  obtain ⟨ha, hak⟩ := ha
  obtain ⟨q, hq, ha⟩ := (by simpa only [Option.any_eq_true] using ha)
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨q1, q2⟩, q3⟩ := ha
  split at hak
  swap
  · cases hak
  next s' k hk =>
  obtain rfl : s' = s := by simpa using hak
  exact ⟨c1, sf, sg, hsf, hsg, c6, c5, c7, tysEqB_eq c16, tyBeq_eq _ _ c18, h0, _, _, _, hφ, c4, hfk, a, q, k, hq, q1, q2, q3, hk⟩

/-- **The functions of `repFns` give the representations of the results.** -/
theorem repFns_ok (hO : O.Sound) (hL : Inox.Extend.LogosTyping) (hTW : O.TypingWF R.program)
    (hty : quotTypesCheck R L es = true) {C : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop}
    {pc : Bool} (hA : R.QuotientsOk O C pc) (hQ : L.quots = some Q)
    (H : QuotBase (cmpSorts R.program) O R r L Q es (R.Answers O))
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (dataOf r) (sigsR r)
      (linkProgram R r L)) : ∀ e ∈ repFns R r L Q es pc,
    RepFnOk (linkGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) O (linkProgram R r L) (dataOf r) (sigsR r) e := by
  intro e he
  unfold repFns at he
  dsimp only at he
  split at he
  · cases he
  split at he
  swap
  · cases he
  split at he
  swap
  · cases he
  next hall =>
  generalize Nat.repeat _ _ _ = Rs at he hall
  have hall := List.all_eq_true.mp hall
  have run : ∀ (k : Nat) (n : Int), n ≤ k → ∀ e ∈ Rs, RepAt O R r L Q es (R.Answers O) n e := by
    intro k
    induction k with
    | zero =>
      intro n hn e _ f o ks k _ Θ tps tenv vs vs' v0 _ _ _ _ _ h
      rw [Inox.Bridge.fcall_zero (by simpa using hn)] at h
      cases h
    | succ k ih => exact fun n hn e he => repAt_step hO hL hTW hty hA hQ H hS hP (ih (n - 1) (by omega)) (hall e he)
  obtain ⟨c1, sf, sg, hsf, hsg, h1, h2, h3, h4, h5, h0, g1, ks, s, hφ, hrd, hfk, a, q, k0, hq, q1, q2, q3, hk⟩ := repFnB_sigs (hall e he)
  intro sf' hs' hn' sg' hsg' hgn'
  obtain rfl : sf' = sf := sig_eq_of_name hS.nodup hs' (List.mem_of_find?_eq_some hsf)
    (hn'.trans (by simpa using List.find?_some hsf : sf.name = e.f).symm)
  obtain rfl : sg' = sg := sig_eq_of_name hS.nodup hsg' (List.mem_of_find?_eq_some hsg)
    (hgn'.trans (by simpa using List.find?_some hsg : sg.name = e.g).symm)
  refine ⟨h1, h2, h3, h4, fun vs' n v hvs hcall => ?_⟩
  -- the call in the input
  obtain ⟨gg, hgg, hans⟩ := ansGraph_ok (Gs := linkSrc (cmpSorts R.program) O R (R.Answers O))
    (G := baseGraph (cmpSorts R.program) O R r L Q es (R.Answers O)) (O := O) (Ps := R.program)
    (P := linkProgram R r L) (S := L.sig R)
    (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
    (Cd := quotVals (cmpSorts R.program) O R L es (R.Answers O))
    (CT := linkCT O (linkCd O R.program) R L) c1
  have hgv : gg vs' = .Ok v := by
    by_cases h0 : n ≤ 0
    · rw [fcallA, dite_eq_left h0] at hcall; cases hcall
    · rwa [hn', fcall_graph hgg h0] at hcall
  obtain ⟨⟨f0, o0, ks0, k1, Θ0, tps, tenv, vs, n0, v0, hf0, hT0, hθ0, hv, hvk, hc0⟩, -⟩ := hans _ _ hgv
  have hvT : HasV (dataOf r) v (.ADTType e.q.d []) := h5 ▸ (call_ty' hO hL hS hP n).1 _ hs' h2 [] vs' v hvs hcall
  obtain ⟨m, x, v', i1, i2, i3, i4, -⟩ := run n0.toNat n0 (Int.self_le_toNat n0) e he f0 o0 ks0 k1 hf0 Θ0 tps tenv vs vs' v0
    hT0 hθ0 hv hvk (fun sf' h h' => by
      obtain rfl := sig_eq_of_name hS.nodup h hs' (h'.trans hn'.symm)
      exact hvs) hc0
  obtain rfl : v' = v := by
    have e1 := (Inox.FMono.fcall_mono_all hO (le_max_left m n) _ _ _ _).ok i2
    have e2 := (Inox.FMono.fcall_mono_all hO (le_max_right m n) _ _ _ _).ok hcall
    rw [hn'] at e2
    exact Result.Ok.inj (e1.symm.trans e2)
  refine ⟨m, x, hgn' ▸ i1, i3, i4, hvT, ?_⟩
  -- the result is its own class
  obtain ⟨rfl, rfl⟩ := funs_unique hφ hf0 rfl
  cases hfk.symm.trans hf0
  have hlow : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es (R.Answers O)) (.data s) v0 ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) v0 v'
        (linkCT O (linkCd O R.program) R L) := by
    have hrf : readFn R.program (L.fn h0) = none := by
      rw [← Inox.Quotient.readB_eq]; exact Option.isNone_iff_eq_none.mp hrd
    have hGf : linkSrc (cmpSorts R.program) O R (R.Answers O) (L.fn h0) = none := by
      simp [linkSrc, Inox.Quotient.classGraph, Inox.Quotient.readGraph,
        Inox.Quotient.resultGraph, hrf]
    rcases H.lowers.none _ _ _ _ _ hf0 hGf with h | ⟨gg', a1, a2⟩
    · rw [hgg] at h; cases h
    · cases hgg.symm.trans a1
      obtain ⟨a3, v1, a4, a5⟩ := (a2 _ _ _ _ _ hT0 hθ0 hv hvk n0).1 v0 hc0
      cases hgv.symm.trans a5
      exact ⟨a3, a4⟩
  obtain ⟨c0, θ, s', k2, f, kr, rfl, e1, e2, e3, -, -, e5, e6, e7, e8, -, -, -, -, e13, -⟩ := classAt_spec hq
  cases hk.symm.trans e1
  obtain ⟨n1, w1, j1, j2, j3⟩ := quotClasses_low H e1 e2 e3 e5 e6 e7 e8 e13 hlow.1 hlow.2 (q2 ▸ hvT)
  exact ⟨n1, w1, q3 ▸ j1, q2 ▸ j2, j3⟩

end

end Inox.Certify
