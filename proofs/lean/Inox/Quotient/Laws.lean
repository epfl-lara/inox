/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Classes
public import Inox.Quotient.ValueEq
public import Inox.Mathlib.Forall2
import all Inox.Semantics

@[expose] public section

/-!
# What the solver assumes of a program with quotients

`semantics.md` ("The solver assumes more of a program with quotients") states it in words: the
equivalence of each quotient gives a Boolean on all representations of its type and is
reflexive, symmetric and transitive, and the functions of the program give equal results on equal
values, though they may read their representations. `QuotientLaws Rep O P` states it of the oracle
`O` and the program `P`:

- `laws`: the laws of `Inox/Quotient/ValueEq.lean` on the representations in `Rep`. These include
  the ones that front-ends prove the laws of (`TypedRep`): the representations `x` of the values
  `abs(x)` that have the type of the quotient, at the type arguments `tps` that they hold, in some
  environment, where these are of the type arguments `C` whose values are compared;
- `congr`: a function of the program, other than one that only reads a representation
  (`readFn`), has results that can't be told apart on arguments that can't (`SameV`): equal
  values, or values, closures included, that hold equal ones at the same places. The arguments
  have the types of the parameters, since an equivalence is only one on the values of its type. Invariants are functions of the program, so they are congruent too.

`semantics.md` also assumes this of the refinements in the types of the program and of the
constraints of the query, which are not functions: `QuotientLaws` doesn't state it of them.

A program without quotients satisfies the laws whatever its representations
(`laws_of_noEq`), so the assumption is only needed of programs with quotients
(`HasQuotients`). Under the laws, the equality of the values of a shape is an equivalence
(`veq_refl`, `veq_symm`, `veq_trans` of `Inox/Quotient/ValueEq.lean`), and the representations
of `TypedRep` are those of the values of the quotients' types.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The program has a quotient: a constructor of a sort with an equivalence. -/
def HasQuotients (P : Program) : Prop := ∃ c f, sort_equality P c = some f

/-- The field `sel` is the representation of a quotient of `P`. -/
def IsRep (P : Program) (sel : Id) : Prop :=
  match P with
  | .Program fs cs ss is eqm ft => ∃ c k s T,
      (sort_equality (.Program fs cs ss is eqm ft) c).isSome ∧
        lookup_ctor cs c = .Ok (.Constructor k s [.Param sel T])

open Classical in
/-- The representation that the function `f` of `P` reads, if it is a read function of a quotient:
its body is the read of its one parameter. -/
noncomputable def readFn (P : Program) (f : Id) : Option Id :=
  match P with
  | .Program fs cs ss is eqm ft =>
    match lookup_fun fs f with
    | .Ok (.FunDef _ _ [x] _ _ (.ADTSelector (.Variable y) sel)) =>
      if x = y ∧ IsRep (.Program fs cs ss is eqm ft) sel then some sel else none
    | _ => none

/-- `x` is the representation of a value `abs(x)` of a quotient of equivalence `f`, which holds the
type arguments `tps`, and has the type of its sort in some environment. The type arguments are of
`C`, those whose values are compared: an equivalence that compares values of a type parameter has no
result where these are functions. -/
def TypedRep (C : List Ty → Prop) (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (x : Value) : Prop :=
  C tps ∧ ∃ c env s args, sort_equality P c = some f ∧
    O.has_type P env (.ADTV c tps [x]) (.ADTType s args)

/-- Two type environments that give each type the same meaning. -/
def SameTys (O : Oracle) (tys tys' : List TypeBinding) : Prop :=
  ∀ t, O.resolve tys t = O.resolve tys' t

/-- Two values that programs can't tell apart, if they respect the equivalences of the quotients:
the same value, two equal ones, or two that hold such values at the same places. Maps also are
when they give such values to each key, of a set `C` of keys that the program compares and that
holds those of both: they may list different members of a class of keys, and in another order.
Closures and propositions, which are not compared, are the same code where the variables have such
values, in type environments that give types the same meaning, or code that is the same up to the
names of its variables. -/
inductive SameV (O : Oracle) (P : Program) : Value → Value → Prop where
  | refl (v : Value) : SameV O P v v
  | eq {v w : Value} : Veq O P v w true → SameV O P v w
  | tuple {ps : List (Value × Value)} : (∀ p ∈ ps, SameV O P p.1 p.2) →
      SameV O P (.TupleV (ps.map (·.1))) (.TupleV (ps.map (·.2)))
  | adt {c : Id} {tps : List Ty} {ps : List (Value × Value)} : (∀ p ∈ ps, SameV O P p.1 p.2) →
      SameV O P (.ADTV c tps (ps.map (·.1))) (.ADTV c tps (ps.map (·.2)))
  | set {b : Ty} {ps : List (Value × Value)} : (∀ p ∈ ps, SameV O P p.1 p.2) →
      SameV O P (.SetV b (ps.map (·.1))) (.SetV b (ps.map (·.2)))
  | bag {b : Ty} {ps : List ((Value × Value) × Int)} : (∀ p ∈ ps, SameV O P p.1.1 p.1.2) →
      SameV O P (.BagV b (ps.map fun p => .BagEntry p.1.1 p.2))
        (.BagV b (ps.map fun p => .BagEntry p.1.2 p.2))
  | map {k v : Ty} {ps : List ((Value × Value) × (Value × Value))} {d d' : Value} :
      (∀ p ∈ ps, SameV O P p.1.1 p.1.2) → (∀ p ∈ ps, SameV O P p.2.1 p.2.2) → SameV O P d d' →
      SameV O P (.MapV k v (ps.map fun p => .MapEntry p.1.1 p.2.1) d)
        (.MapV k v (ps.map fun p => .MapEntry p.1.2 p.2.2) d')
  | lookups {k v k' v' : Ty} {xs ys : List MapEntry} {d d' : Value} (C : Value → Prop) :
      EquivOn C (eqB O P) → (∀ x a, MapEntry.MapEntry x a ∈ xs → C x) →
      (∀ x a, MapEntry.MapEntry x a ∈ ys → C x) → SameV O P d d' →
      (∀ x, C x → SameV O P (mapGetB (eqB O P) x d xs) (mapGetB (eqB O P) x d' ys)) →
      SameV O P (.MapV k v xs d) (.MapV k' v' ys d')
  | closure {ps : List Param} {b : Expr} {tys tys' : List TypeBinding}
      {vars : List (Id × (Value × Value))} : SameTys O tys tys' →
      (∀ p ∈ vars, SameV O P p.2.1 p.2.2) →
      SameV O P (.ClosureV ps b (.Env tys (vars.map fun p => .Binding p.1 p.2.1)))
        (.ClosureV ps b (.Env tys' (vars.map fun p => .Binding p.1 p.2.2)))
  | prop {b : Expr} {tys tys' : List TypeBinding} {vars : List (Id × (Value × Value))} :
      SameTys O tys tys' → (∀ p ∈ vars, SameV O P p.2.1 p.2.2) →
      SameV O P (.PropV b (.Env tys (vars.map fun p => .Binding p.1 p.2.1)))
        (.PropV b (.Env tys' (vars.map fun p => .Binding p.1 p.2.2)))
  | code {v v' w w' : Value} : Classes.Same v v' → SameV O P v' w' → Classes.Same w' w → SameV O P v w

/-- The arguments `vs` have the types of the parameters of the function `f` of `P`, at the type
arguments `tps`, which may mention the parameters. -/
def TypedArgs (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    (vs : List Value) : Prop :=
  match P with
  | .Program fs _ _ _ _ _ => ∃ g tparams params ptypes r body bs,
      lookup_fun fs f = .Ok (.FunDef g tparams params ptypes r body) ∧ bind_all params vs = .Ok bs ∧
        O.have_types P (.Env (bind_types tparams tps tenv) bs) vs ptypes

/-- The functions of the program respect the equivalences of the quotients, except the read
functions, which tell the members of a class apart: on arguments of the types of its parameters
that can't be told apart, a function has results that can't be told apart, or gets stuck on
both. -/
def Congruent (O : Oracle) (P : Program) : Prop :=
  ∀ (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs ws : List Value),
    readFn P f = none → TypedArgs O P f tps tenv vs → TypedArgs O P f tps tenv ws →
      List.Forall₂ (SameV O P) vs ws →
      (∀ n v, call O P false n f tps tenv vs = .Ok v →
        ∃ m w, call O P false m f tps tenv ws = .Ok w ∧ SameV O P v w) ∧
      (∀ n, call O P false n f tps tenv vs = .Stuck → ∃ m, call O P false m f tps tenv ws = .Stuck)

/-- A function that is called on two arguments isn't a read function. -/
theorem readFn_two {O : Oracle} {P : Program} {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {x y : Value} (h : TypedArgs O P f tps tenv [x, y]) : readFn P f = none := by
  cases P with
  | Program fs cs ss is eqm ft =>
  obtain ⟨g, tparams, params, ptypes, r, body, bs, h1, h2, -⟩ := h
  simp only [readFn]
  split
  · rename_i e
    rw [h1] at e; cases e
    simp [bind_all] at h2
  · rfl

/-- What the solver assumes of a program with quotients: their equivalences are equivalences on
representations `Rep`, those of the values of their types at least, and the functions of the program
respect them. -/
structure QuotientLaws (Rep : Id → List Ty → Value → Prop) (O : Oracle) (P : Program) : Prop where
  laws : Laws O P Rep
  congr : Congruent O P

/-- A program without quotients satisfies the laws, on any representations. -/
theorem laws_of_noEq {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    (h : ¬ HasQuotients P) : Laws O P Rep where
  total c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  refl c f _ _ hc := absurd ⟨c, f, hc⟩ h
  symm c f _ _ _ _ hc := absurd ⟨c, f, hc⟩ h
  trans c f _ _ _ _ _ _ hc := absurd ⟨c, f, hc⟩ h

/-- Laws on a set of representations hold on its subsets. -/
theorem Laws.mono {O : Oracle} {P : Program} {Rep Rep' : Id → List Ty → Value → Prop}
    (h : Laws O P Rep) (hR : ∀ f tps x, Rep' f tps x → Rep f tps x) : Laws O P Rep' where
  total c f tps x y hc hx hy := h.total c f tps x y hc (hR _ _ _ hx) (hR _ _ _ hy)
  refl c f tps x hc hx := h.refl c f tps x hc (hR _ _ _ hx)
  symm c f tps x y n hc hx hy := h.symm c f tps x y n hc (hR _ _ _ hx) (hR _ _ _ hy)
  trans c f tps x y z n n' hc hx hy hz :=
    h.trans c f tps x y z n n' hc (hR _ _ _ hx) (hR _ _ _ hy) (hR _ _ _ hz)

end Inox.Quotient
