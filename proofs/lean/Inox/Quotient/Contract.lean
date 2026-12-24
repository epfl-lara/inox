/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEq
public import Inox.Quotient.Chosen
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# What the solver assumes of the reads of representations

The solver reads a value of a quotient that isn't constructed in place as the chosen member of its
class, whatever member the program built. Here a program reads a representation through a read
function, whose body is the read `q.rep` of its parameter (`readFn` of `Laws.lean`), and an
evaluation where these reads are of the chosen members is one with a graph (`readGraph`): the
calls of the read functions have the representations of the chosen members as their results, and
any other read, such as that of a value constructed in place, reads the value itself.

`ReadsChosen` assumes that the constraints of a query have the same truth in both evaluations,
where the variables have values of their types. It is about truth, so it says nothing of the
closures and representations that evaluation goes through, which may differ, nor of the fuel. The
congruence of the functions of the program (`Congruent`) isn't enough for it: a value may be read
after another member of its class was found equal to it, as a key of a map, in the middle of a
function that gives equal results on equal arguments.

A function that gives equal results on the members of a class may also terminate on each only
because it calls itself on another one, and not terminate when it reads the chosen member each
time. Stainless accepts such functions, as its measures may differ on the members of a class. So
the graph also answers the calls of the functions `A` with their results in the program
(`resultGraph`), which doesn't unfold them, and `BodiesChosen` assumes that these results are
those of their bodies in the evaluation with the graph, up to what programs can't tell apart. With
no function in `A`, every call is unfolded, and `BodiesChosen` says nothing.

`QuotientAssumption` is all that is assumed of a program with quotients, with the laws of the
equivalences. A program without quotients satisfies it, with no function in `A`
(`assumption_of_noEq`), and has the same evaluations with and without the graph
(`classGraph_of_noEq`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The result of the read `v.sel` of a value of a quotient of `P`. -/
def readRep (P : Program) (sel : Id) (v : Value) : Result Value :=
  match P, v with
  | .Program fs cs ss is eqm ft, .ADTV c _ vs =>
    match sort_equality (.Program fs cs ss is eqm ft) c, lookup_ctor cs c with
    | some _, .Ok (.Constructor _ _ fields) => select_field fields vs sel
    | _, _ => .Stuck
  | _, _ => .Stuck

/-- The read `sel` of the member `ch v` of the class of `v`, where `v` can be read. -/
def readChosen (P : Program) (ch : Value → Value) (sel : Id) : List Value → Result Value
  | [v] => match readRep P sel v with
    | .Ok _ => readRep P sel (ch v)
    | r => r
  | _ => .Stuck

/-- The graph of the read functions of `P`: they read the members that `ch` chooses. -/
noncomputable def readGraph (P : Program) (ch : Value → Value) : Graph := fun f =>
  (readFn P f).map (readChosen P ch)

open Classical in
/-- The graph of the results that the functions `A` of `P` have in `P` with some fuel, each at the
type arguments that `A` gives: a graph answers a function without its type arguments, and the
program of a certificate has one instance of each function. -/
noncomputable def resultGraph (O : Oracle) (P : Program) (A : Id → Option (List Ty)) :
    Graph := fun f =>
  (A f).map fun θ vs =>
    if h : ∃ v n, fcall noGraph O P n f θ [] vs = .Ok v then .Ok h.choose else .OutOfFuel

/-- The graph that reads the members that `ch` chooses, and answers the functions `A` with their
results. -/
noncomputable def classGraph (O : Oracle) (P : Program) (ch : Value → Value)
    (A : Id → Option (List Ty)) : Graph := fun f => (readGraph P ch f).or (resultGraph O P A f)

/-- The propositions `qs` have the same truth, for values of the types of the variables `vars`,
where the representations are read as those of the members that `ch` chooses, and the functions
`A` are answered by their results. -/
def ReadsChosen (O : Oracle) (P : Program) (ch : Value → Value) (A : Id → Option (List Ty))
    (vars : List (Id × Ty)) (qs : List Expr) : Prop :=
  ∀ vs bs, bind_all (vars.map Prod.fst) vs = .Ok bs →
    List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd) →
    ∀ q ∈ qs, ∀ n b, ftruth noGraph O P n (.Env [] bs) q = .Ok b →
      ∃ m, ftruth (classGraph O P ch A) O P m (.Env [] bs) q = .Ok b

/-- The functions `A` have as many type parameters as `A` gives them type arguments and, at these
and on arguments of the types of their parameters, the results of their bodies where the
representations are read as those of the members that `ch` chooses and the calls of `A` are
answered by their results: a result that can't be told apart, where either has one. -/
def BodiesChosen (O : Oracle) (P : Program) (ch : Value → Value)
    (A : Id → Option (List Ty)) : Prop :=
  match P with
  | .Program fs cs ss is eqm ft => ∀ f θ, A f = some θ → ∃ g tparams params ptypes r body,
      lookup_fun fs f = .Ok (.FunDef g tparams params ptypes r body) ∧
      tparams.length = θ.length ∧
      ∀ vs bs, TypedArgs O (.Program fs cs ss is eqm ft) f θ [] vs → bind_all params vs = .Ok bs →
        (∀ n v, fcall noGraph O (.Program fs cs ss is eqm ft) n f θ [] vs = .Ok v →
          ∃ m w, feval (classGraph O (.Program fs cs ss is eqm ft) ch A) O
            (.Program fs cs ss is eqm ft) m (.Env (bind_types tparams θ []) bs) body = .Ok w ∧
              SameV O (.Program fs cs ss is eqm ft) v w) ∧
        ∀ m w, feval (classGraph O (.Program fs cs ss is eqm ft) ch A) O
            (.Program fs cs ss is eqm ft) m (.Env (bind_types tparams θ []) bs) body = .Ok w →
          ∃ n v, fcall noGraph O (.Program fs cs ss is eqm ft) n f θ [] vs = .Ok v

/-- What the solver assumes of a program with quotients and of the constraints `qs` of a query on
the variables `vars`, for the least members of the classes as the chosen ones, and the functions
`A` answered by their results. The laws are assumed of the representations
`Rep`, which are those of the values of the quotients' types at least (`TypedRep`). Stainless proves
them of these alone. A larger `Rep`, such as one that ignores the types that sets, bags and maps
carry, needs the laws of its other representations as well: they hold because no function sees the
types that collections carry, which only typing reads, but this is a step of its own that the user of
a larger `Rep` has to prove. -/
structure QuotientAssumption (Rep : Id → List Ty → Value → Prop) (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (A : Id → Option (List Ty)) (vars : List (Id × Ty)) (qs : List Expr) : Prop where
  /-- The equivalences are equivalences on the representations. -/
  laws : Laws O P Rep
  /-- The equivalences hold of equal representations. -/
  equal : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x →
    Rep f tps y → Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true)
  /-- The bodies of the functions can't tell the members of a class apart. -/
  bodies : BodiesChosen O P (least O P F Rep) A
  /-- The constraints can't tell them apart. -/
  reads : ReadsChosen O P (least O P F Rep) A vars qs

/-- A program without quotients has no read function. -/
theorem readFn_of_noEq {P : Program} (h : ¬ HasQuotients P) (f : Id) : readFn P f = none := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readFn]
  split
  · split
    · rename_i hr
      obtain ⟨c, _, _, _, hc, _⟩ := hr.2
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hc
      exact absurd ⟨c, e, he⟩ h
    · rfl
  · rfl

/-- The graph of a program without quotients answers nothing. -/
theorem readGraph_of_noEq {P : Program} (h : ¬ HasQuotients P) (ch : Value → Value) :
    readGraph P ch = noGraph := by
  funext f; simp only [readGraph, readFn_of_noEq h, Option.map_none, noGraph]

/-- A graph that answers no function with its results only reads the chosen members. -/
theorem classGraph_none (O : Oracle) (P : Program) (ch : Value → Value) :
    classGraph O P ch (fun _ => none) = readGraph P ch := by
  funext f; simp only [classGraph, resultGraph, Option.map_none, Option.or_none]

/-- The graph of a program without quotients answers nothing but the results of `A`. -/
theorem classGraph_of_noEq {O : Oracle} {P : Program} (h : ¬ HasQuotients P)
    (ch : Value → Value) : classGraph O P ch (fun _ => none) = noGraph := by
  rw [classGraph_none, readGraph_of_noEq h]

/-- Where every call is unfolded, nothing is assumed of the functions. -/
theorem bodiesChosen_none (O : Oracle) (P : Program) (ch : Value → Value) :
    BodiesChosen O P ch fun _ => none := by
  cases P; exact fun _ _ h => by cases h

/-- What the graph answers for a function of `A` is a result of its calls, and where a call has a
result the graph answers it. -/
theorem resultGraph_ok {O : Oracle} {P : Program} {A : Id → Option (List Ty)} (hO : O.Sound)
    {f : Id} {θ : List Ty} (hA : A f = some θ) :
    ∃ g, resultGraph O P A f = some g ∧ ∀ vs v,
      g vs = .Ok v ↔ ∃ n, fcall noGraph O P n f θ [] vs = .Ok v := by
  refine ⟨_, by rw [resultGraph, hA, Option.map_some], fun vs v => ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩⟩
  · split at h
    · rename_i hv; cases h; exact hv.choose_spec
    · cases h
  · have hv : ∃ v n, fcall noGraph O P n f θ [] vs = .Ok v := ⟨v, n, hn⟩
    rw [dite_eq_left hv]
    obtain ⟨m, hm⟩ := hv.choose_spec
    have h1 := (FMono.fcall_mono_all hO (Int.le_max_left n m) _ _ _ _).ok hn
    rw [(FMono.fcall_mono_all hO (Int.le_max_right n m) _ _ _ _).ok hm] at h1
    exact h1

/-- A program without quotients satisfies the assumption, whatever the query. -/
theorem assumption_of_noEq {Rep : Id → List Ty → Value → Prop} {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {vars : List (Id × Ty)} {qs : List Expr} (h : ¬ HasQuotients P) :
    QuotientAssumption Rep O P F (fun _ => none) vars qs where
  laws := laws_of_noEq h
  equal c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  bodies := bodiesChosen_none _ _ _
  reads _ _ _ _ _ _ n _ hb := ⟨n, by rw [classGraph_of_noEq h]; exact hb⟩

/-- The laws, and functions that give equal results on equal arguments, make the equivalences hold
of equal representations. -/
theorem assumption_of_laws {Rep : Id → List Ty → Value → Prop} {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
    {A : Id → Option (List Ty)} {vars : List (Id × Ty)} {qs : List Expr} (hO : O.Sound)
    (hQ : QuotientLaws Rep O P)
    (hT : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x →
      Rep f tps y → TypedArgs O P f tps [] [x, y])
    (hB : BodiesChosen O P (least O P F Rep) A)
    (hR : ReadsChosen O P (least O P F Rep) A vars qs) :
    QuotientAssumption Rep O P F A vars qs where
  laws := hQ.laws
  equal _ _ _ _ _ hc hx hy h := equiv_of_sameV hO hQ hT hc hx hy (.eq h)
  bodies := hB
  reads := hR

/-- Where no solution is one that reads the chosen members, there is no solution. -/
theorem no_solution_of_chosen {Rep : Id → List Ty → Value → Prop} {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Shape)} {A : Id → Option (List Ty)} {vars : List (Id × Ty)}
    {qs : List Expr}
    (hA : QuotientAssumption Rep O P F A vars qs) {vs : List Value} {bs : List Binding}
    (hb : bind_all (vars.map Prod.fst) vs = .Ok bs)
    (hv : List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs (vars.map Prod.snd))
    (h : ¬ ∀ q ∈ qs, ∃ n, ftruth (classGraph O P (least O P F Rep) A) O P n (.Env [] bs) q =
      .Ok true) :
    ¬ ∀ q ∈ qs, ∃ n, ftruth noGraph O P n (.Env [] bs) q = .Ok true := fun hs =>
  h fun q hq => let ⟨n, hn⟩ := hs q hq; hA.reads vs bs hb hv q hq n true hn

/-! ## The read functions, and the chosen members of the lowering -/

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

/-- What `readRep` reads of a value of a quotient of one field. -/
theorem readRep_ok {sel : Id} {v x : Value} (h : readRep P sel v = .Ok x) :
    ∃ c f tps vs, v = .ADTV c tps vs ∧ sort_equality P c = some f ∧ x ∈ vs := by
  have mem : ∀ {fs : List Param} {vs : List Value}, select_field fs vs sel = .Ok x → x ∈ vs := by
    intro fs
    induction fs with
    | nil => intro vs h; simp [select_field] at h
    | cons p fs ih =>
      intro vs h
      cases p; cases vs with
      | nil => simp [select_field] at h
      | cons w ws =>
        simp only [select_field] at h
        split at h
        · cases h; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
  cases P with
  | Program fs cs ss is eqm ft =>
  cases v <;> simp only [readRep] at h <;> try cases h
  split at h
  · rename_i hc _; exact ⟨_, _, _, _, rfl, hc, mem h⟩
  · cases h

/-- Two members of a class are read alike through the graph. -/
theorem readChosen_congr (hch : Choice O P F Rep ch) {s : Id} {tps : List Ty} {a b x y : Value}
    {sel : Id} (ha : HasS O P F Rep (.adt s tps) a) (hb : HasS O P F Rep (.adt s tps) b)
    (h : Veq O P a b true) (hx : readRep P sel a = .Ok x) (hy : readRep P sel b = .Ok y) :
    readChosen P ch sel [a] = readChosen P ch sel [b] := by
  simp only [readChosen, hx, hy, hch.eq _ _ _ _ ha hb h]

/-- What the graph answers for a value of a quotient is the representation of the chosen member,
which is the one that the value is lowered with: the read of the lowered value is the lowered
answer, as the representations of a shape are lowered. -/
theorem readChosen_low {a a' x : Value} {sel : Id} (h : readChosen Ps ch sel [a] = .Ok x)
    (l : LowQ Ps K ch RS J a a') : ∃ c' tps' x', a' = .ADTV c' tps' [x'] ∧
      ((∃ f tps T, RS f tps = some T ∧ Lows Ps K (LowQ Ps K ch RS J) x x') ∨
        ((∃ f tps, RS f tps = none) ∧ J x x')) := by
  simp only [readChosen] at h
  split at h
  · obtain ⟨c, f, tps, vs, e, -, hm⟩ := readRep_ok h
    cases l with
    | shape e1 _ _ h1 l1 =>
      rw [e1] at e; cases e; cases List.mem_singleton.1 hm
      exact ⟨_, _, _, rfl, .inl ⟨_, _, _, h1, l1⟩⟩
    | other e1 _ _ h1 l1 =>
      rw [e1] at e; cases e; cases List.mem_singleton.1 hm
      exact ⟨_, _, _, rfl, .inr ⟨⟨_, _, h1⟩, l1⟩⟩
  · rename_i hr; exact (hr x h).elim

/-- A read function reads its argument where no graph answers it: the assumption is about the
graph alone. -/
theorem call_readFn {f sel : Id} {g : Graph} (hg : g f = none) (h : readFn P f = some sel)
    {A : Asm} {n : Int} (hn : 1 < n) {tps : List Ty} {tenv : List TypeBinding} {v x : Value}
    (hx : readRep P sel v = .Ok x) : fcallA A g O P n f tps tenv [v] = .Ok x := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readFn] at h
  split at h
  · rename_i hf
    split at h
    · rename_i hr
      cases h
      obtain ⟨rfl, -⟩ := hr
      cases v <;> simp only [readRep] at hx <;> try cases hx
      rw [fcallA]
      simp only [show ¬ n ≤ 0 by omega, hg, hf, bind_all, dite_false]
      rw [fevalA, fevalA]
      simp only [env_vars, lookup_var, dite_true]
      split at hx
      · rename_i hc; simp only [hc]; exact hx
      · cases hx
    · cases h
  · cases h

/-- The call of a read function through the graph reads the chosen member. -/
theorem call_readGraph {f sel : Id} (h : readFn P f = some sel) {B : Id → Option (List Ty)} {A : Asm}
    {n : Int} (hn : 0 < n)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} :
    fcallA A (classGraph O P ch B) O P n f tps tenv vs = readChosen P ch sel vs := by
  rw [fcallA]
  simp only [show ¬ n ≤ 0 by omega, classGraph, readGraph, h, Option.map_some, Option.some_or,
    dite_false]

end

end Inox.Quotient
