/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.MergedAssumptions
public import Inox.Joined.LeftOut
public import Inox.Joined.UnfoldProp
public import Inox.Steps.Exact
public import Inox.Steps.Values
public import Inox.Lowered.Relation
public import Inox.Quotient.SameBody
public import Inox.Joined.OwnNames
public import Inox.PrimsDistinct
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
# The steps of the simplifications of the definitions

Inox simplifies the body of a definition of the input before it lowers it, and the certificate
records the steps as it does those of the constraints. The program of the input keeps the
definition, and so do the theorems about it: where the definition is compared with the equation
of the query that it is lowered to, the equation is that of the body after its steps
(`bodySimp`), which stands for the body (`BodyTo`, `bodySimp_to`). At every call, the simplified
body has then the value of the definition, with the same fuel, and whatever the values of the
other functions and the truth of the quantifiers that the program decides. In a program with
partial functions it is stuck where the definition is: a step is taken there where it keeps the
result both ways, with some fuel (`Steps.Both`).

A call evaluates the body at arguments of the kinds of the parameters, so that the parameters have
values of their kinds, primitive ones for the primitive kinds (`kindFacts`): these decide the
selections of fields and the testers of the body (`Steps.Exact`), with the functions that only
give Booleans (`Steps.Exact.boolFns`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The values of the kind are primitive ones, which the equality of the semantics compares by
identity. -/
def primParam : LK → Bool
  | .int | .bool | .bv _ _ | .char | .unit | .real | .str | .sbv _ => true
  | _ => false

theorem primParam_value {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK}
    {v : Value} (hk : primParam k = true) (h : Has T Cd k v) : primValue v = true := by
  cases h <;> simp_all [primParam, primValue]

/-- The variables `params` with their kinds, the first of each name. -/
def paramKinds (params : List Id) (ks : List LK) : List (Id × LK) :=
  params.filterMap fun x => ((params.zip ks).lookup x).map (x, ·)

/-- The facts that the kinds `ks` of the parameters `params` give in the body of a function, where
`K` gives the kinds of the fields of the constructors and of the results of the function values. -/
def kindFacts (K : KindTab) (params : List Id) (ks : List LK) :
    List Fact :=
  .kinded K (paramKinds params ks) :: (paramKinds params ks).filterMap fun p =>
    if primParam p.2 then some (.prim p.1) else none

theorem bind_kind {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {params : List Id} {ks : List LK} {vs : List Value} {bs : List Binding},
      Has T Cd (.tuple ks) (.TupleV vs) → bind_all params vs = .Ok bs → ∀ {x k},
        (params.zip ks).lookup x = some k → ∃ v, lookup_var bs x = .Ok v ∧ Has T Cd k v
  | [], _, _, _, _, _, _, _, hx => by simp at hx
  | _ :: _, [], _, _, _, _, _, _, hx => by simp at hx
  | p :: ps, k :: ks, [], _, h, _, _, _, _ => by cases h
  | p :: ps, k :: ks, v :: vs, bs, h, hb, x, k2, hx => by
    cases h with
    | tupleCons hv hr =>
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        by_cases hxp : x = p
        · subst hxp
          simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at hx
          subst hx
          exact ⟨v, by simp [lookup_var], hv⟩
        · have hne : (x == p) = false := by simpa using hxp
          obtain ⟨u, h1, h2⟩ := bind_kind hr hbs1 (x := x) (k := k2)
            (by simpa only [List.zip_cons_cons, List.lookup, hne] using hx)
          exact ⟨u, by simp [lookup_var, hxp, h1], h2⟩
      · cases hb
      · cases hb

theorem kindFacts_hold {As : Asm} {O : Oracle} {P : Program}
    {K : KindTab} {Cd : Vals} {params : List Id}
    {ks : List LK} {vs : List Value} {bs : List Binding} {tys : List TypeBinding}
    (hK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧ ∃ fs, CtorIn c fs P)
    (hPr : Inox.Simplified.Results K Cd noGraph O P As)
    (h : Has K.kinds Cd (.tuple ks) (.TupleV vs)) (hb : bind_all params vs = .Ok bs) (fuel : Int) :
    ∀ f ∈ kindFacts K params ks, f.Holds (A := As) O P fuel (.Env tys bs) := by
  intro f hf
  have hp : ∀ p ∈ paramKinds params ks, ∃ v, lookup_var bs p.1 = .Ok v ∧ Has K.kinds Cd p.2 v := by
    intro p hp
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hp
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact bind_kind h hb hk
  rcases List.mem_cons.mp hf with rfl | hf
  · refine ⟨Cd, hp, hPr, fun c s tps ks hc => ?_⟩
    obtain ⟨ht, fs, hi⟩ := hK c s tps ks hc
    cases P
    obtain ⟨s', hi⟩ := hi
    exact ⟨ht, s', fs, hi⟩
  · obtain ⟨p, hm, hx⟩ := List.mem_filterMap.mp hf
    obtain ⟨v, hv, hkv⟩ := hp p hm
    split at hx
    · next hpr =>
      cases hx
      exact ⟨v, hv, primParam_value hpr hkv⟩
    · cases hx

/-- The facts that hold in the body of a function of the parameters `params` of the kinds `ks`, in a
program of the functions `fns`, where its type parameters have the types `Θ`. -/
def bodyFacts (fns : List FunDef) (K : KindTab) (Θ : List (Id × Ty)) (params : List Id) (ks : List LK) :
    List Fact :=
  .tyArgs Θ :: kindFacts K params ks ++ (Inox.Steps.Exact.boolFns fns).map .boolFn

theorem bodyFacts_hold {As : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : KindTab} {Cd : Vals} {Θ : List (Id × Ty)} {params : List Id}
    {ks : List LK} {vs : List Value} {bs : List Binding} {tys : List TypeBinding}
    (hK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧
      ∃ fs, CtorIn c fs (.Program fns cs ss is eqm ft))
    (hPr : Inox.Simplified.Results K Cd noGraph O (.Program fns cs ss is eqm ft) As)
    (h : Has K.kinds Cd (.tuple ks) (.TupleV vs)) (hb : bind_all params vs = .Ok bs)
    (hT : TyOk O Θ (.Env tys bs)) (fuel : Int) :
    ∀ f ∈ bodyFacts fns K Θ params ks, f.Holds (A := As) O (.Program fns cs ss is eqm ft) fuel (.Env tys bs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact hT
    · exact kindFacts_hold hK hPr h hb fuel f hf
  · exact Inox.Steps.Exact.boolFns_hold fuel _ f hf

/-- Whether the step of the rule `rule` that rewrites `t` into `t'` keeps the result both ways. -/
def bothWays (cs : List Constructor) (ss : List ADTSort) (rule : String) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  revCheck cs ss rule Fs t t' || Inox.Steps.Exact.exactCheck cs Fs t t'

/-- `t` with `r` at the position `q`. -/
def placed (q : List Nat) (r t : Expr) : Option Expr :=
  rewriteAt (fun _ _ => some r) (fun _ _ _ => true) [] q t

/-- What the step `s` at the position `q` of `t` makes of `t`, where the facts `Fs` hold, if it keeps
the value of `t`, and the result both ways if `part`, `fns` being the functions of the program. The
names of the parameters of lambdas stay those of `t` (`ownNames`). -/
def stepRule (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (s : Step)
    (q : List Nat) : StepRule := fun part Fs t => (placed q s.result t).bind fun r' =>
  let r := ownNames t r'
  if Inox.Steps.Exact.exactCheck cs Fs t r ||
    Inox.Steps.Values.valCheck fns cs ss s.rule Fs t r && (!part || revCheck cs ss s.rule Fs t r) ||
    Inox.Steps.Values.bothCheck fns cs ss s.rule Fs t r || mergeP part t r
  then some r else none

/-- The variables of `e` that have values where the facts `Fs` hold. -/
def valuedVars (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (e : Expr) : List Id :=
  (fvE e).filter fun x => (Inox.Steps.Values.valOf cs ss 100 Fs (.Variable x)).isSome

/-- What the step `s` makes of the proposition `t`, where the facts `Fs` hold, if it keeps its
truth: a step of propositional logic, or one between propositions that match up to the names of the
variables that they bind and to the unfolding of a call (`matchCheckIn`). -/
def stepRuleT (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (s : Step)
    (q : List Nat) : StepRule := fun part Fs t =>
  (placed q s.result t).bind fun r =>
    if s.rule == "logic" && propLogic cs part Fs t r ||
      matchCheckIn fns (valuedVars cs ss Fs t) part t r then some r else none

/-- `e` after the step `s`, if it holds where the facts `Fs` do. Where `part`, the step must keep
the result both ways. The steps in the propositions that `e` assumes, and under these assumptions,
are those of `deep`, where the functions are total if `tot`. A step may hold only of an expression
around the one that it changes, as the selection of a field of a constructor given by its operand
does: it is then taken there. -/
def bodyStep (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool) (Fs : List Fact)
    (s : Step) (e : Expr) : Option Expr :=
  (List.range (Nat.min 4 s.pos.length + 1)).findSome? fun k =>
    let p := s.pos.take (s.pos.length - k)
    let q := s.pos.drop (s.pos.length - k)
    (rewriteAt (stepRule fns cs ss s q part) (bothWays cs ss s.rule) Fs p e).or
      (deep cs ss (stepRule fns cs ss s q) (stepRuleT fns cs ss s q) tot (2 * p.length + 2) part Fs p e)

/-- `bodySteps`, where the steps of `d` are left out. -/
def bodyStepsD (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool) (Fs : List Fact) :
    LeftOut → List Step → Expr → Expr
  | _, [], e => e
  | d, s :: steps, e => match bodyStep fns cs ss tot part Fs (d.step s) e with
    | some e' => bodyStepsD fns cs ss tot part Fs (d.taken s) steps e'
    | none => bodyStepsD fns cs ss tot part Fs (d.leave e s) steps e

/-- `e` after those of its steps that hold, each where those before it that hold have been taken: a
step in the body of a lambda or of a quantifier is left out, and the ones around it are taken, whose
results have the lambda without it (`LeftOut`). -/
def bodySteps (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool) (Fs : List Fact)
    (steps : List Step) (e : Expr) : Expr :=
  bodyStepsD fns cs ss tot part Fs {} steps e

/-- The steps of the simplification among `simps` that starts at `b`, at the positions of `b`. A
definition that assumes a contract of its result, `(let r e (assume p r))`, or its precondition,
is simplified without them: the steps of `e` are then those of the value of the `let`, and those of
the body of an assumption are at its second operand. -/
def findSteps (simps : List (Expr × List Step)) (b : Expr) : Option (List Step) :=
  match simps.find? (fun p => exprEq 1000 p.1 b) with
  | some (_, steps) => some steps
  | none =>
    let under := fun (pre : List Nat) (steps : List Step) =>
      steps.map fun s => { s with pos := pre ++ s.pos }
    match b with
    | .Let _ v _ => (findSteps simps v).map (under [1, 0, 1])
    | .Assume _ a => (findSteps simps a).map (under [2])
    | _ => none

/-- The body `b` of a function of the parameters `params` of the kinds `ks`, after the steps of
its simplification among `simps`, with one assumption for each proposition (`splitAll`). The
functions of the program are `fns`, `K` gives the kinds of the fields of its constructors, and `Θ`
the types of the type parameters of the function. -/
def bodySimp (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool)
    (K : KindTab) (Θ : List (Id × Ty)) (simps : List (Expr × List Step))
    (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  let Fs := bodyFacts fns K Θ params ks
  splitAll cs ss part Fs (match findSteps simps b with
    | some steps => bodySteps fns cs ss tot part Fs steps b
    | none => b)

section
variable {As : Asm} {O : Oracle} {P : Program} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}

/-- The steps of `stepRule` keep the value, and both ways where they say so. -/
theorem stepRule_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} {s : Step} {q : List Nat} {A : Asm}
    (hL : Inox.FMono.Lv noGraph O (.Program fns cs ss is eqm ft) A) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (ht : stepRule fns cs ss s q part Fs t = some t') :
    Refines (A := A) O (.Program fns cs ss is eqm ft) Fs t t' ∧
      (bothWays cs ss s.rule Fs t t' = true → Equiv (A := A) O (.Program fns cs ss is eqm ft) Fs t t') ∧
      (part = true → Inox.Steps.Both A O (.Program fns cs ss is eqm ft) Fs t t') := by
  have hex : ∀ {A Fs t t'}, Inox.Steps.Exact.exactCheck cs Fs t t' = true →
      Equiv (A := A) O (.Program fns cs ss is eqm ft) Fs t t' :=
    fun h => Inox.Steps.Exact.exactCheck_equiv h
  have hA := hL.local hO
  simp only [stepRule] at ht
  obtain ⟨r, -, ht⟩ := Option.bind_eq_some_iff.mp ht
  split at ht
  · next hc =>
    cases ht
    have hv := Inox.Steps.Values.valCheck_refines (A := A) (is := is) (eqm := eqm) (ft := ft)
      (fns := fns) (cs := cs) (ss := ss) (rule := s.rule) (Fs := Fs) (t := t)
      (t' := ownNames t r) hO hA
    have rev : Refines (A := A) O (.Program fns cs ss is eqm ft) Fs t (ownNames t r) →
        bothWays cs ss s.rule Fs t (ownNames t r) = true →
          Equiv (A := A) O (.Program fns cs ss is eqm ft) Fs t (ownNames t r) := fun hr hb =>
      (Bool.or_eq_true_iff.mp hb).elim (revCheck_equiv rfl hr) hex
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ((hc | ⟨hc, hp⟩) | hc) | hc
    · exact ⟨refines_of_equiv (hex hc), fun _ => hex hc, fun _ => Inox.Steps.both_of_equiv (hex hc)⟩
    · refine ⟨hv hc, rev (hv hc), fun h => ?_⟩
      rcases hp with hp | hp
      · rw [h] at hp; cases hp
      · exact Inox.Steps.both_of_equiv (revCheck_equiv rfl (hv hc) hp)
    · have hk := Inox.Steps.Values.bothCheck_both (A := A) (is := is) (eqm := eqm) (ft := ft) hO hA hc
      exact ⟨hk.refines, rev hk.refines, fun _ => hk⟩
    · have hk := mergeP_keeps hO hRsp hTW hL (Fs := Fs) hc
      exact ⟨hk.1, rev hk.1, hk.2⟩
  · cases ht

/-- The steps of `stepRuleT` keep the truth of a proposition. -/
theorem stepRuleT_sim (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} {s : Step} {q : List Nat} {A : Asm}
    (hL : Inox.FMono.Lv noGraph O (.Program fns cs ss is eqm ft) A) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (h : stepRuleT fns cs ss s q part Fs t = some t') :
    Sim A O (.Program fns cs ss is eqm ft) part Fs t t' := by
  unfold stepRuleT at h
  obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hc =>
    cases h
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    · exact propLogic_sim (Bool.and_eq_true_iff.mp hc).2
    · refine matchCheckIn_sim (P := .Program fns cs ss is eqm ft) hO hRsp hTW hL hc fun y hy env hF => ?_
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hy).2
      obtain ⟨w, hw, -⟩ := Inox.Steps.Values.valOf_ok (n := 0) (hL.local hO) _ _ _ hk fun f hf => hF f hf 0
      exact ⟨w, by simpa only [fevalA] using hw⟩
  · cases h

theorem bodyStep_keeps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Inox.FMono.Lv noGraph O P As)
    {tot : Bool} (hP : ∃ is eqm ft, P = .Program fns cs ss is eqm ft ∧ (tot = true → ft = .TotalFunctions))
    {part : Bool} {Fs : List Fact} {s : Step} {e e' : Expr}
    (h : bodyStep fns cs ss tot part Fs s e = some e') : Keeps As O P part Fs e e' := by
  obtain ⟨is, eqm, ft, rfl, ht⟩ := hP
  have hP : ∃ fs is' eqm' ft', Program.Program fns cs ss is eqm ft = .Program fs cs ss is' eqm' ft' :=
    ⟨_, _, _, _, rfl⟩
  have hA := hL.local hO
  obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  generalize s.pos.take (s.pos.length - k) = p at h
  generalize s.pos.drop (s.pos.length - k) = q at h
  have key := fun A (hL : Inox.FMono.Lv noGraph O (.Program fns cs ss is eqm ft) A) part Fs t t' h =>
    stepRule_ok (s := s) (q := q) (part := part) (Fs := Fs) (t := t) (t' := t') hO hRsp hTW hL h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact ⟨rewriteAt_refines hO hA (fun Fs t t' ht => (key _ hL _ Fs t t' ht).1)
        (fun Fs t t' ht hq => (key _ hL _ Fs t t' ht).2.1 hq) _ _ _ _ h,
      fun hp => Inox.Steps.rewriteAt_both hO hA (fun Fs t t' ht => (key _ hL _ Fs t t' ht).2.2 hp) _ _ _ _ h⟩
  · refine (steps_ok hO hTW ht (fun A hA part Fs t t' h =>
      have h := key A hA part Fs t t' h; ⟨h.1, h.2.2⟩) (fun A hA part Fs t t' h => stepRuleT_sim hO hRsp hTW hA h) hL _ _ _ _ _ _).1 h

theorem bodyStepsD_keeps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Inox.FMono.Lv noGraph O P As)
    {tot : Bool} (hP : ∃ is eqm ft, P = .Program fns cs ss is eqm ft ∧ (tot = true → ft = .TotalFunctions))
    {part : Bool} {Fs : List Fact} :
    ∀ (steps : List Step) (d : LeftOut) (e : Expr),
      Keeps As O P part Fs e (bodyStepsD fns cs ss tot part Fs d steps e)
  | [], _, _ => ⟨refines_refl, fun _ => .refl⟩
  | s :: steps, d, e => by
    unfold bodyStepsD
    split
    · next e1 h =>
      have h1 := bodyStep_keeps hO hRsp hTW hL hP h
      have h2 := bodyStepsD_keeps (part := part) (Fs := Fs) hO hRsp hTW hL hP steps (d.taken s) e1
      exact ⟨refines_trans h1.1 h2.1, fun hp => (h1.2 hp).trans hO (h2.2 hp)⟩
    · exact bodyStepsD_keeps hO hRsp hTW hL hP steps _ e

theorem bodySteps_keeps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Inox.FMono.Lv noGraph O P As)
    {tot : Bool} (hP : ∃ is eqm ft, P = .Program fns cs ss is eqm ft ∧ (tot = true → ft = .TotalFunctions))
    {part : Bool} {Fs : List Fact} (steps : List Step) (e : Expr) :
    Keeps As O P part Fs e (bodySteps fns cs ss tot part Fs steps e) :=
  bodyStepsD_keeps hO hRsp hTW hL hP steps {} e

end

/-- The parameters have values where their arguments are bound. -/
theorem bind_bound : ∀ {params : List Id} {vs : List Value} {bs : List Binding}
    {tys : List TypeBinding}, bind_all params vs = .Ok bs → SameBody.Bound params (.Env tys bs)
  | [], _, _, _, _ => fun x hx => by cases hx
  | p :: ps, [], _, _, h => by simp [bind_all] at h
  | p :: ps, v :: vs, bs, tys, h => by
    rw [bind_all] at h
    split at h
    · next bs1 h1 =>
      cases h
      exact (bind_bound (tys := tys) h1).bind p v
    · cases h
    · cases h

/-- A body of the same `norm` stands for the body of a function, whatever the graph answers: also
next to quotients, whose representations are chosen values. -/
theorem sameBody_to {Gs : Graph} {O : Oracle} {P : Program} {S : LSig} {Θ : List (Id × Ty)} {params : List Id}
    {ks : List LK} {k : LK} {b b1 : Expr} (h : SameBody.sameBody params b b1 = true) :
    BodyTo Gs O P S Θ params ks k b b1 := by
  intro A _ _ _ Cd _ tys vs bs _ hb _ fuel
  have he := fun fuel => SameBody.sameBody_eval (As := A) (G := Gs) (O := O) (P := P) h
    (fuel := fuel) (bind_bound (tys := tys) hb)
  rw [he fuel]
  exact ⟨fun v hv => ⟨v, hv, .inl rfl⟩, fun _ => ⟨id, fun h0 hv => ⟨fuel, h0, hv⟩⟩⟩

/-- Where `b1` stands for the body of a function, so does its `norm`. -/
theorem normBody_to {Gs : Graph} {O : Oracle} {P : Program} {S : LSig} {Θ : List (Id × Ty)} {params : List Id}
    {ks : List LK} {k : LK} {b b1 : Expr} (h : BodyTo Gs O P S Θ params ks k b b1) :
    BodyTo Gs O P S Θ params ks k b (SameBody.norm 1000 params b1) := by
  intro A hA hl hK Cd hPr tys vs bs hv hb hT fuel
  have he := fun fuel => SameBody.norm_eval (As := A) (G := Gs) (O := O) (P := P) 1000 params b1
    fuel _ (bind_bound (tys := tys) hb)
  rw [he fuel]
  exact h A hA hl hK Cd hPr tys vs bs hv hb hT fuel

/-! ## Guards of the lambdas whose bodies Inox simplified

Inox simplifies the body of a lambda with the conditions of its place, such as `d` in
`(ite d (ap (lambda ((x Int)) (ite d (+ x k) 0)) c a) a)`, where the lambda becomes
`(lambda ((x Int)) (+ x k))` and no longer captures `d`. The closures of the two lambdas are not
the same value, and are of one class only where the conditions hold. The body keeps the lambda of
the input, and binds instead, around it, the variables that it captures to the values that the
conditions of its place give them (`guardLam`): `(let d true L)` is the same closure as `L`
wherever `d` holds, whatever the quantifiers that are decided (`guardLam_equiv`). A lambda with
lets around it is one that the lowering names by a constant of the query (`Lowered.Lowers.lamLet`),
of the variables that are free in the lets and the lambda, here without `d`, and the lets have
values in every environment of these: the closure is then of the class of that of the simplified
lambda. -/

/-- The variable and the literal value that a fact gives it: a Boolean variable that holds or
fails, or a variable equal to an integer or a Boolean literal. -/
def pinOf : Fact → Option (Id × Expr)
  | .holds (.Variable x) => some (x, .BooleanLiteral true)
  | .holds (.Not (.Variable x)) => some (x, .BooleanLiteral false)
  | .holds (.Equals (.Variable x) (.IntegerLiteral i)) => some (x, .IntegerLiteral i)
  | .holds (.Equals (.Variable x) (.BooleanLiteral b)) => some (x, .BooleanLiteral b)
  | _ => none

/-- The variables free in `e` that the facts `Fs` give literal values, once each. -/
def pinLets (Fs : List Fact) (e : Expr) : List (Id × Expr) :=
  (Fs.filterMap pinOf).foldl (fun acc d =>
    if occurs_free d.1 e && acc.all (·.1 != d.1) then acc ++ [d] else acc) []

/-- The lambda `e` with lets around it of the variables that it captures that the facts `Fs`
give literal values, if there are any. -/
def guardLam (Fs : List Fact) (e : Expr) : Option Expr :=
  match e with
  | .Lambda _ _ => if (pinLets Fs e).isEmpty then none else some (letsE (pinLets Fs e) e)
  | _ => none

/-- `e` with the guard of the outermost lambda on the path `p`, where a step at `p` is in the
body of a lambda. -/
def guardAt (Fs : List Fact) (p : List Nat) (e : Expr) : Option Expr :=
  (List.range p.length).findSome? fun n =>
    rewriteAt guardLam (fun _ _ _ => true) Fs (p.take n) e

/-- `bodyStep`, or, where it doesn't hold, the guard of the lambda that the step is in. -/
def bodyStepG (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool) (Fs : List Fact)
    (s : Step) (e : Expr) : Option Expr :=
  (bodyStep fns cs ss tot part Fs s e).orElse fun _ => guardAt Fs s.pos e

/-- `bodySteps` with `bodyStepG`. -/
def bodyStepsG (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool) (Fs : List Fact) :
    List Step → Expr → Expr
  | [], e => e
  | s :: steps, e => bodyStepsG fns cs ss tot part Fs steps ((bodyStepG fns cs ss tot part Fs s e).getD e)

/-- `bodySimp`, where the lambdas whose bodies the steps simplify are under their guards. -/
def bodySimpG (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot part : Bool)
    (K : KindTab) (Θ : List (Id × Ty)) (simps : List (Expr × List Step))
    (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  let Fs := bodyFacts fns K Θ params ks
  splitAll cs ss part Fs (match findSteps simps b with
    | some steps => bodyStepsG fns cs ss tot part Fs steps b
    | none => b)

section
variable {As : Asm} {O : Oracle} {P : Program} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}

/-- A fact of `pinOf` that holds gives the variable the value of the literal. -/
theorem pinOf_holds (hO : O.Sound) {f : Fact} {x : Id} {l : Expr} (hp : pinOf f = some (x, l))
    {fuel : Int} {env : Env} (h : f.Holds (A := As) O P fuel env) :
    ∃ v, lookup_var (env_vars env) x = .Ok v ∧
      ∀ (A : Asm) (G : Graph) (n : Int) (env' : Env), fevalA A G O P n env' l = .Ok v := by
  unfold pinOf at hp
  split at hp <;> cases hp
  · simp only [Fact.Holds, fevalA] at h
    exact ⟨_, h, fun _ _ _ _ => by simp [fevalA]⟩
  · simp only [Fact.Holds, fevalA] at h
    split at h
    · next a hb =>
      cases a
      · exact ⟨_, by simpa [fevalA] using Simplified.eval_bool_ok.mp hb, fun _ _ _ _ => by simp [fevalA]⟩
      · simp at h
    · cases h
    · cases h
  all_goals
    simp only [Fact.Holds, fevalA] at h
    split at h
    · next a ha =>
      split at h
      · next same hs =>
        cases h
        exact ⟨a, ha, fun _ _ _ _ => by
          rw [Inox.value_eq_prim_true hO.toSoundRest (by rfl) hs]; simp [fevalA]⟩
      · cases h
      · cases h
    · cases h
    · cases h

theorem pinLets_mem {Fs : List Fact} {e : Expr} {d : Id × Expr} (h : d ∈ pinLets Fs e) :
    ∃ f ∈ Fs, pinOf f = some d := by
  unfold pinLets at h
  suffices H : ∀ (l acc : List (Id × Expr)), (∀ d ∈ acc, ∃ f ∈ Fs, pinOf f = some d) →
      (∀ d ∈ l, ∃ f ∈ Fs, pinOf f = some d) →
      ∀ d ∈ l.foldl (fun acc d =>
        if occurs_free d.1 e && acc.all (·.1 != d.1) then acc ++ [d] else acc) acc,
        ∃ f ∈ Fs, pinOf f = some d from
    H _ [] (by simp) (fun d hd => by
      obtain ⟨f, hf, hfd⟩ := List.mem_filterMap.mp hd; exact ⟨f, hf, hfd⟩) d h
  intro l
  induction l with
  | nil => intro acc hacc _ d hd; exact hacc d hd
  | cons a l ih =>
    intro acc hacc hl d hd
    simp only [List.foldl_cons] at hd
    refine ih _ ?_ (fun d hd => hl d (List.mem_cons_of_mem _ hd)) d hd
    split
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hacc d hd
      · cases List.mem_singleton.mp hd; exact hl a List.mem_cons_self
    · exact hacc

/-- Lets of variables to the values that they have, around a lambda, give its closure. -/
theorem letsE_pins {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding}
    {fuel : Int} :
    ∀ (ds : List (Id × Expr)) (vs : List Binding),
      (∀ d ∈ ds, ∃ v, lookup_var vars d.1 = .Ok v ∧
        ∀ (A : Asm) (G : Graph) (n : Int) (env' : Env), fevalA A G O P n env' d.2 = .Ok v) →
      Inox.Local.Agree (.Lambda ps b) vs vars →
      fevalA As noGraph O P fuel (.Env tys vs) (letsE ds (.Lambda ps b)) =
        fevalA As noGraph O P fuel (.Env tys vars) (.Lambda ps b)
  | [], vs, _, hag => by
    simp only [letsE, List.foldr_nil, fevalA]
    rw [hag.capture_eq tys]
  | d :: ds, vs, hd, hag => by
    obtain ⟨v, hv, hl⟩ := hd d List.mem_cons_self
    have : letsE (d :: ds) (.Lambda ps b) = .Let d.1 d.2 (letsE ds (.Lambda ps b)) := rfl
    rw [this, fevalA, hl]
    refine letsE_pins ds _ (fun d hd' => hd d (List.mem_cons_of_mem _ hd')) fun z hz => ?_
    show lookup_var (.Binding d.1 v :: vs) z = lookup_var vars z
    rw [lookup_var]
    split
    · next hzd => subst hzd; exact hv.symm
    · exact hag z hz

/-- **The lets that pin the variables of a lambda keep its value**, the same closure, wherever the
facts hold. -/
theorem guardLam_equiv (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : guardLam Fs t = some t') :
    Equiv (A := As) O P Fs t t' := by
  intro fuel env hF
  unfold guardLam at h
  split at h
  · next ps b =>
    split at h
    · cases h
    · cases h
      obtain ⟨tys, vars⟩ := env
      refine (letsE_pins _ vars (fun d hd => ?_) (Inox.Local.Agree.refl _ _)).symm
      obtain ⟨f, hf, hfd⟩ := pinLets_mem hd
      exact pinOf_holds hO hfd (hF f hf)
  · cases h

theorem guardAt_equiv (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {p : List Nat}
    {e e' : Expr} (h : guardAt Fs p e = some e') : Equiv (A := As) O P Fs e e' := by
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
  exact rewriteAt_equiv hO hA (fun Fs t t' ht => guardLam_equiv hO ht) Fs _ e e' hn

theorem bodyStepG_keeps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Inox.FMono.Lv noGraph O P As)
    {tot : Bool} (hP : ∃ is eqm ft, P = .Program fns cs ss is eqm ft ∧ (tot = true → ft = .TotalFunctions))
    {part : Bool} {Fs : List Fact}
    {s : Step} {e e' : Expr} (h : bodyStepG fns cs ss tot part Fs s e = some e') :
    Keeps As O P part Fs e e' := by
  unfold bodyStepG at h
  cases hb : bodyStep fns cs ss tot part Fs s e with
  | some e1 =>
    rw [hb] at h
    cases h
    exact bodyStep_keeps hO hRsp hTW hL hP hb
  | none =>
    rw [hb] at h
    have he := guardAt_equiv (P := P) hO (hL.local hO) (by simpa using h)
    exact ⟨refines_of_equiv he, fun _ => Inox.Steps.both_of_equiv he⟩

theorem bodyStepsG_keeps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Inox.FMono.Lv noGraph O P As)
    {tot : Bool} (hP : ∃ is eqm ft, P = .Program fns cs ss is eqm ft ∧ (tot = true → ft = .TotalFunctions))
    {part : Bool} {Fs : List Fact} :
    ∀ (steps : List Step) (e : Expr), Keeps As O P part Fs e (bodyStepsG fns cs ss tot part Fs steps e)
  | [], _ => ⟨refines_refl, fun _ => .refl⟩
  | s :: steps, e => by
    unfold bodyStepsG
    have h1 : Keeps As O P part Fs e ((bodyStepG fns cs ss tot part Fs s e).getD e) := by
      cases h : bodyStepG fns cs ss tot part Fs s e with
      | some e' => exact bodyStepG_keeps hO hRsp hTW hL hP h
      | none => exact ⟨refines_refl, fun _ => .refl⟩
    have h2 := bodyStepsG_keeps (part := part) (Fs := Fs) hO hRsp hTW hL hP steps
      ((bodyStepG fns cs ss tot part Fs s e).getD e)
    exact ⟨refines_trans h1.1 h2.1,
      fun hp => (h1.2 hp).trans hO (h2.2 hp)⟩

end

/-- The body of a definition after its steps, with the guards of its lambdas, stands for the
body. -/
theorem bodySimpG_to {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered)
    {tot : Bool} (ht : tot = true → ft = .TotalFunctions) (S : LSig) (Θ : List (Id × Ty))
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (k : LK) (b : Expr) :
    BodyTo noGraph O (.Program fns cs ss is eqm ft) S Θ params ks k b
      (bodySimpG fns cs ss tot S.isPartial S.tab Θ simps params ks b) := by
  unfold bodySimpG
  intro A hL _ hK Cd hPr tys vs bs hHas hbs hT fuel
  have hF : ∀ f ∈ bodyFacts fns S.tab Θ params ks,
      f.Holds (A := A) O (.Program fns cs ss is eqm ft) fuel (.Env tys bs) :=
    bodyFacts_hold (K := S.tab) hK
      (hPr.le hO (hL.le hO)) hHas hbs hT fuel
  have h0 : Keeps A O (.Program fns cs ss is eqm ft) S.isPartial
      (bodyFacts fns S.tab Θ params ks) b (match findSteps simps b with
        | some steps => bodyStepsG fns cs ss tot S.isPartial
            (bodyFacts fns S.tab Θ params ks) steps b
        | none => b) := by
    split
    · exact bodyStepsG_keeps (As := A) hO hRsp hTW hL ⟨is, eqm, ft, rfl, ht⟩ _ b
    · exact .refl
  obtain ⟨h1, h2⟩ := h0.trans hO (splitAll_keeps hO hL _)
  refine ⟨fun v hv => ⟨v, h1 fuel _ v hF hv, .inl rfl⟩, fun hp => ?_⟩
  obtain ⟨h3, m, hm, h4⟩ := h2 hp fuel _ hF
  exact ⟨fun hs => (h3.resolve_left (by rw [hs]; simp)).trans hs,
    fun h0 hf => ⟨m, Int.le_trans h0 hm, by rw [h4.resolve_left hf]; exact hf⟩⟩

/-- The body of a definition after its steps stands for the body. -/
theorem bodySimp_to {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered)
    {tot : Bool} (ht : tot = true → ft = .TotalFunctions) (S : LSig) (Θ : List (Id × Ty))
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (k : LK) (b : Expr) :
    BodyTo noGraph O (.Program fns cs ss is eqm ft) S Θ params ks k b
      (bodySimp fns cs ss tot S.isPartial S.tab Θ simps params ks b) := by
  unfold bodySimp
  intro A hL _ hK Cd hPr tys vs bs hHas hbs hT fuel
  have hF : ∀ f ∈ bodyFacts fns S.tab Θ params ks,
      f.Holds (A := A) O (.Program fns cs ss is eqm ft) fuel (.Env tys bs) :=
    bodyFacts_hold (K := S.tab) hK
      (hPr.le hO (hL.le hO)) hHas hbs hT fuel
  have h0 : Keeps A O (.Program fns cs ss is eqm ft) S.isPartial
      (bodyFacts fns S.tab Θ params ks) b (match findSteps simps b with
        | some steps => bodySteps fns cs ss tot S.isPartial
            (bodyFacts fns S.tab Θ params ks) steps b
        | none => b) := by
    split
    · exact bodySteps_keeps (As := A) hO hRsp hTW hL ⟨is, eqm, ft, rfl, ht⟩ _ b
    · exact .refl
  obtain ⟨h1, h2⟩ := h0.trans hO (splitAll_keeps hO hL _)
  refine ⟨fun v hv => ⟨v, h1 fuel _ v hF hv, .inl rfl⟩, fun hp => ?_⟩
  obtain ⟨h3, m, hm, h4⟩ := h2 hp fuel _ hF
  exact ⟨fun hs => (h3.resolve_left (by rw [hs]; simp)).trans hs,
    fun h0 hf => ⟨m, Int.le_trans h0 hm, by rw [h4.resolve_left hf]; exact hf⟩⟩

end Inox.Joined
