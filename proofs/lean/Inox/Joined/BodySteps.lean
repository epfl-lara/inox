/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Exact
public import Inox.Steps.Table
public import Inox.Lowered.Relation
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
result both ways (`revCheck`).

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

/-- The facts that the kinds `ks` of the parameters `params` give in the body of a function, where
`K` gives the kinds of the fields of the constructors. -/
def kindFacts (K : KindTab) (params : List Id) (ks : List LK) :
    List Fact :=
  params.flatMap fun x => match (params.zip ks).lookup x with
    | some k => .kinded K x k :: if primParam k then [.prim x] else []
    | none => []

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
    (h : Has K.kinds Cd (.tuple ks) (.TupleV vs)) (hb : bind_all params vs = .Ok bs) (fuel : Int) :
    ∀ f ∈ kindFacts K params ks, f.Holds (A := As) O P fuel (.Env tys bs) := by
  intro f hf
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hf
  split at hx
  · next k hk =>
    obtain ⟨v, hv, hkv⟩ := bind_kind h hb hk
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨v, hv, ⟨Cd, hkv⟩, fun c s tps ks hc => ?_⟩
      obtain ⟨ht, fs, hi⟩ := hK c s tps ks hc
      cases P
      obtain ⟨s', hi⟩ := hi
      exact ⟨ht, s', fs, hi⟩
    · split at hx
      · next hp =>
        cases List.mem_singleton.mp hx
        exact ⟨v, hv, primParam_value hp hkv⟩
      · cases hx
  · cases hx

/-- Whether the step of the rule `rule` that rewrites `t` into `t'` keeps the result both ways. -/
def bothWays (cs : List Constructor) (ss : List ADTSort) (rule : String) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  revCheck cs ss rule Fs t t' || Inox.Steps.Exact.exactCheck cs Fs t t'

/-- `e` after the step `s`, if it holds where the facts `Fs` do. Where `part`, the step must keep
the result both ways. -/
def bodyStep (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact)
    (s : Step) (e : Expr) : Option Expr :=
  rewriteAt (fun Fs t => if Inox.Steps.Exact.exactCheck cs Fs t s.result ||
      (ruleCheck cs ss s.rule Fs t s.result || Inox.Steps.stepCheck s.rule Fs t s.result) &&
        (!part || revCheck cs ss s.rule Fs t s.result)
    then some s.result else none) (bothWays cs ss s.rule) Fs s.pos e

/-- `e` after those of its steps that hold, each where those before it that hold have been taken: a
step in the body of a lambda or of a quantifier is left out, and the ones around it are taken. -/
def bodySteps (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact) :
    List Step → Expr → Expr
  | [], e => e
  | s :: steps, e => bodySteps cs ss part Fs steps ((bodyStep cs ss part Fs s e).getD e)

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
its simplification among `simps`. The functions of the program are `fns`, and `K` gives the kinds
of the fields of its constructors. -/
def bodySimp (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (K : KindTab) (simps : List (Expr × List Step))
    (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  match findSteps simps b with
  | some steps =>
    bodySteps cs ss part (kindFacts K params ks ++ (Inox.Steps.Exact.boolFns fns).map .boolFn)
      steps b
  | none => b

section
variable {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}

/-- `b1` has the value of `b` where the facts hold, and is stuck where `b` is if `part`. -/
def Keeps (As : Asm) (O : Oracle) (P : Program) (part : Bool) (Fs : List Fact) (b b1 : Expr) :
    Prop :=
  Refines (A := As) O P Fs b b1 ∧ (part = true → Equiv (A := As) O P Fs b b1)

theorem bodyStep_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact}
    {s : Step} {e e' : Expr} (h : bodyStep cs ss part Fs s e = some e') : Keeps As O P part Fs e e' := by
  obtain ⟨fns, is, eqm, ft, hP'⟩ := id hP
  have hex : ∀ {Fs t t'}, Inox.Steps.Exact.exactCheck cs Fs t t' = true →
      Equiv (A := As) O P Fs t t' := by
    intro Fs t t' h; rw [hP']; exact Inox.Steps.Exact.exactCheck_equiv h
  have key : ∀ Fs t t', (if Inox.Steps.Exact.exactCheck cs Fs t s.result ||
      (ruleCheck cs ss s.rule Fs t s.result || Inox.Steps.stepCheck s.rule Fs t s.result) &&
        (!part || revCheck cs ss s.rule Fs t s.result)
      then some s.result else none) = some t' →
      Refines (A := As) O P Fs t t' ∧
        (bothWays cs ss s.rule Fs t t' = true → Equiv (A := As) O P Fs t t') ∧
        (part = true → Equiv (A := As) O P Fs t t') := by
    intro Fs t t' ht
    split at ht
    · next hc =>
      cases ht
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact ⟨refines_of_equiv (hex hc), fun _ => hex hc, fun _ => hex hc⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
      have hr := hc.1.elim (ruleCheck_refines (As := As) hO hP)
        (Inox.Steps.stepCheck_refines hO hA)
      refine ⟨hr, fun hb => ?_, fun hp => ?_⟩
      · exact (Bool.or_eq_true_iff.mp hb).elim (revCheck_equiv hP' hr) hex
      · rcases hc.2 with h | h
        · rw [hp] at h; cases h
        · exact revCheck_equiv hP' hr h
    · cases ht
  exact ⟨rewriteAt_refines hO hA (fun Fs t t' ht => (key Fs t t' ht).1)
      (fun Fs t t' ht hq => (key Fs t t' ht).2.1 hq) _ _ _ _ h,
    fun hp => rewriteAt_equiv hO hA (fun Fs t t' ht => (key Fs t t' ht).2.2 hp) _ _ _ _ h⟩

theorem bodySteps_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact} :
    ∀ (steps : List Step) (e : Expr), Keeps As O P part Fs e (bodySteps cs ss part Fs steps e)
  | [], _ => ⟨refines_refl, fun _ _ _ _ => rfl⟩
  | s :: steps, e => by
    unfold bodySteps
    have h1 : Keeps As O P part Fs e ((bodyStep cs ss part Fs s e).getD e) := by
      cases h : bodyStep cs ss part Fs s e with
      | some e' => exact bodyStep_keeps hO hA hP h
      | none => exact ⟨refines_refl, fun _ _ _ _ => rfl⟩
    have h2 := bodySteps_keeps (part := part) (Fs := Fs) hO hA hP steps
      ((bodyStep cs ss part Fs s e).getD e)
    exact ⟨refines_trans h1.1 h2.1,
      fun hp fuel env hF => (h1.2 hp fuel env hF).trans (h2.2 hp fuel env hF)⟩

end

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
def bodyStepG (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact)
    (s : Step) (e : Expr) : Option Expr :=
  (bodyStep cs ss part Fs s e).orElse fun _ => guardAt Fs s.pos e

/-- `bodySteps` with `bodyStepG`. -/
def bodyStepsG (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact) :
    List Step → Expr → Expr
  | [], e => e
  | s :: steps, e => bodyStepsG cs ss part Fs steps ((bodyStepG cs ss part Fs s e).getD e)

/-- `bodySimp`, where the lambdas whose bodies the steps simplify are under their guards. -/
def bodySimpG (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (K : KindTab) (simps : List (Expr × List Step))
    (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  match findSteps simps b with
  | some steps =>
    bodyStepsG cs ss part (kindFacts K params ks ++ (Inox.Steps.Exact.boolFns fns).map .boolFn)
      steps b
  | none => b

section
variable {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}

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

theorem bodyStepG_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact}
    {s : Step} {e e' : Expr} (h : bodyStepG cs ss part Fs s e = some e') :
    Keeps As O P part Fs e e' := by
  unfold bodyStepG at h
  cases hb : bodyStep cs ss part Fs s e with
  | some e1 =>
    rw [hb] at h
    cases h
    exact bodyStep_keeps hO hA hP hb
  | none =>
    rw [hb] at h
    have he := guardAt_equiv (P := P) hO hA (by simpa using h)
    exact ⟨refines_of_equiv he, fun _ => he⟩

theorem bodyStepsG_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact} :
    ∀ (steps : List Step) (e : Expr), Keeps As O P part Fs e (bodyStepsG cs ss part Fs steps e)
  | [], _ => ⟨refines_refl, fun _ _ _ _ => rfl⟩
  | s :: steps, e => by
    unfold bodyStepsG
    have h1 : Keeps As O P part Fs e ((bodyStepG cs ss part Fs s e).getD e) := by
      cases h : bodyStepG cs ss part Fs s e with
      | some e' => exact bodyStepG_keeps hO hA hP h
      | none => exact ⟨refines_refl, fun _ _ _ _ => rfl⟩
    have h2 := bodyStepsG_keeps (part := part) (Fs := Fs) hO hA hP steps
      ((bodyStepG cs ss part Fs s e).getD e)
    exact ⟨refines_trans h1.1 h2.1,
      fun hp fuel env hF => (h1.2 hp fuel env hF).trans (h2.2 hp fuel env hF)⟩

end

/-- The body of a definition after its steps, with the guards of its lambdas, stands for the
body. -/
theorem bodySimpG_to {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _} (hO : O.Sound) (S : LSig)
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (k : LK) (b : Expr) :
    BodyTo noGraph O (.Program fns cs ss is eqm ft) S params ks k b
      (bodySimpG fns cs ss S.isPartial ⟨S.kinds, S.dtargs⟩ simps params ks b) := by
  unfold bodySimpG
  split
  · next steps _ =>
    intro A _ hA hK Cd tys vs bs hHas hbs fuel
    have hF : ∀ f ∈ kindFacts ⟨S.kinds, S.dtargs⟩ params ks ++
        (Inox.Steps.Exact.boolFns fns).map Fact.boolFn,
        f.Holds (A := A) O (.Program fns cs ss is eqm ft) fuel (.Env tys bs) := fun f hf =>
      (List.mem_append.mp hf).elim (kindFacts_hold hK hHas hbs fuel f)
        (Inox.Steps.Exact.boolFns_hold fuel _ f)
    obtain ⟨h1, h2⟩ := bodyStepsG_keeps (As := A) hO hA ⟨fns, is, eqm, ft, rfl⟩
      (part := S.isPartial) steps b
    exact ⟨fun v hv => ⟨v, h1 fuel _ v hF hv, .inl rfl⟩,
      fun hp => ⟨fun hs => (h2 hp fuel _ hF).symm.trans hs,
        fun h0 hf => ⟨fuel, h0, by rw [h2 hp fuel _ hF]; exact hf⟩⟩⟩
  · exact BodyTo.refl

/-- The body of a definition after its steps stands for the body. -/
theorem bodySimp_to {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _} (hO : O.Sound) (S : LSig)
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (k : LK) (b : Expr) :
    BodyTo noGraph O (.Program fns cs ss is eqm ft) S params ks k b
      (bodySimp fns cs ss S.isPartial ⟨S.kinds, S.dtargs⟩ simps params ks b) := by
  unfold bodySimp
  split
  · next steps _ =>
    intro A _ hA hK Cd tys vs bs hHas hbs fuel
    have hF : ∀ f ∈ kindFacts ⟨S.kinds, S.dtargs⟩ params ks ++
        (Inox.Steps.Exact.boolFns fns).map Fact.boolFn,
        f.Holds (A := A) O (.Program fns cs ss is eqm ft) fuel (.Env tys bs) := fun f hf =>
      (List.mem_append.mp hf).elim (kindFacts_hold hK hHas hbs fuel f)
        (Inox.Steps.Exact.boolFns_hold fuel _ f)
    obtain ⟨h1, h2⟩ := bodySteps_keeps (As := A) hO hA ⟨fns, is, eqm, ft, rfl⟩
      (part := S.isPartial) steps b
    exact ⟨fun v hv => ⟨v, h1 fuel _ v hF hv, .inl rfl⟩,
      fun hp => ⟨fun hs => (h2 hp fuel _ hF).symm.trans hs,
        fun h0 hf => ⟨fuel, h0, by rw [h2 hp fuel _ hF]; exact hf⟩⟩⟩
  · exact BodyTo.refl

end Inox.Joined
