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
equivalence of each quotient gives a Boolean or a proposition on all representations of its type and
is reflexive, symmetric and transitive (it holds where it gives `true` or a proposition that holds),
and the functions of the program give equal results on equal
values, though they may read their representations. `QuotientLaws Rep O P` states it of the oracle
`O` and the program `P`:

- `glaws`: the general laws (`GLaws`) on the representations in `Rep`. Where the equivalences give
  Booleans, these are the laws of `Inox/Quotient/ValueEq.lean` (`QuotientLaws.laws`). `Rep` includes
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
(`glaws_of_noEq`), so the assumption is only needed of programs with quotients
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
Their defaults are such values too, unless the keys of both cover the `N` classes of keys that the
first key type has. Closures and propositions, which are not compared, are the same code where the variables have such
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
  | lookups {k v k' v' : Ty} {xs ys : List MapEntry} {d d' : Value} {N : Option Int}
      (C : Value → Prop) :
      EquivOn C (eqB O P) → (∀ x a, MapEntry.MapEntry x a ∈ xs → C x) →
      (∀ x a, MapEntry.MapEntry x a ∈ ys → C x) → CountIs P k N →
      (¬ Cov (eqB O P) N xs ys → SameV O P d d') →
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

section General
variable (O : Oracle) (P : Program)

/-- The equivalence `f` holds of `x` and `y`: with some fuel, its call gives `true`, or a proposition
that holds. -/
def EqvH (f : Id) (tps : List Ty) (x y : Value) : Prop :=
  (∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true)) ∨
    ∃ n t env, call O P false n f tps [] [x, y] = .Ok (.PropV t env) ∧
      O.answer (.prop_holds P env t) = true

/-- The laws of the equivalences, which may be propositions, on the representations `Rep`: with some
fuel, `f` gives a Boolean or a proposition on any two of them, and holds (`EqvH`) of a representation
and itself, symmetrically and transitively. -/
structure GLaws (Rep : Id → List Ty → Value → Prop) : Prop where
  total : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
    ∃ n, (∃ b, call O P false n f tps [] [x, y] = .Ok (.BoolV b)) ∨
      ∃ t env, call O P false n f tps [] [x, y] = .Ok (.PropV t env)
  refl : ∀ c f tps x, sort_equality P c = some f → Rep f tps x → EqvH O P f tps x x
  symm : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
    EqvH O P f tps x y → EqvH O P f tps y x
  trans : ∀ c f tps x y z, sort_equality P c = some f → Rep f tps x → Rep f tps y →
    Rep f tps z → EqvH O P f tps x y → EqvH O P f tps y z → EqvH O P f tps x z

/-- The equivalence `f` gives only Booleans on `x` and `y`. -/
def BoolOn (f : Id) (tps : List Ty) (x y : Value) : Prop :=
  ∀ n v, call O P false n f tps [] [x, y] = .Ok v → ∃ b, v = .BoolV b

/-- The representations of `Rep` of the quotients whose equivalence gives only Booleans on `Rep`, at their
type arguments. These are the ones that `value_eq` compares: it is stuck on a proposition. -/
def BoolRep (Rep : Id → List Ty → Value → Prop) (f : Id) (tps : List Ty) (x : Value) : Prop :=
  Rep f tps x ∧ ∀ y z, Rep f tps y → Rep f tps z → BoolOn O P f tps y z

end General

variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

/-- Two results of a call that don't run out of fuel are the same. -/
theorem call_ok_det (hO : O.Sound) {f : Id} {tps : List Ty} {vs : List Value} {n m : Int}
    {v w : Value} (h : call O P false n f tps [] vs = .Ok v) (h' : call O P false m f tps [] vs = .Ok w) :
    v = w := by
  rcases Int.le_total n m with hnm | hnm
  · rcases call_mono_all hO hnm f tps [] vs with e | e
    · rw [h] at e; cases e
    · rw [h, h'] at e; cases e; rfl
  · rcases call_mono_all hO hnm f tps [] vs with e | e
    · rw [h'] at e; cases e
    · rw [h, h'] at e; cases e; rfl

theorem EqvH.bool {f : Id} {tps : List Ty} {x y : Value} (h : EqvH O P f tps x y)
    (hb : BoolOn O P f tps x y) : ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true) := by
  rcases h with h | ⟨n, t, env, h, -⟩
  · exact h
  · obtain ⟨b, hb⟩ := hb n _ h; cases hb

/-- On the representations whose equivalence gives Booleans, the laws are those of `value_eq`. -/
theorem GLaws.bool (h : GLaws O P Rep) : Laws O P (BoolRep O P Rep) where
  total c f tps x y hc hx hy := by
    obtain ⟨n, ⟨b, hb⟩ | ⟨t, env, he⟩⟩ := h.total c f tps x y hc hx.1 hy.1
    · exact ⟨n, b, hb⟩
    · obtain ⟨b, hb⟩ := hx.2 x y hx.1 hy.1 n _ he; cases hb
  refl c f tps x hc hx := (h.refl c f tps x hc hx.1).bool (hx.2 x x hx.1 hx.1)
  symm c f tps x y n hc hx hy e :=
    (h.symm c f tps x y hc hx.1 hy.1 (.inl ⟨n, e⟩)).bool (hx.2 y x hy.1 hx.1)
  trans c f tps x y z n n' hc hx hy hz e e' :=
    (h.trans c f tps x y z hc hx.1 hy.1 hz.1 (.inl ⟨n, e⟩) (.inl ⟨n', e'⟩)).bool (hx.2 x z hx.1 hz.1)

/-- Laws of equivalences that give Booleans are general laws. -/
theorem Laws.glaws (hO : O.Sound) (h : Laws O P Rep) : GLaws O P Rep where
  total c f tps x y hc hx hy := by
    obtain ⟨n, b, hb⟩ := h.total c f tps x y hc hx hy
    exact ⟨n, .inl ⟨b, hb⟩⟩
  refl c f tps x hc hx := .inl (h.refl c f tps x hc hx)
  symm c f tps x y hc hx hy e := by
    obtain ⟨n, b, hb⟩ := h.total c f tps x y hc hx hy
    have e' : ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true) := by
      rcases e with e | ⟨m, t, env, e, -⟩
      · exact e
      · cases call_ok_det hO hb e
    obtain ⟨m, hm⟩ := e'
    exact .inl (h.symm c f tps x y m hc hx hy hm)
  trans c f tps x y z hc hx hy hz e e' := by
    have ev : ∀ {a b : Value}, Rep f tps a → Rep f tps b → EqvH O P f tps a b →
        ∃ n, call O P false n f tps [] [a, b] = .Ok (.BoolV true) := by
      intro a b ha hb e
      obtain ⟨n, r, hr⟩ := h.total c f tps a b hc ha hb
      rcases e with e | ⟨m, t, env, e, -⟩
      · exact e
      · cases call_ok_det hO hr e
    obtain ⟨n, hn⟩ := ev hx hy e
    obtain ⟨n', hn'⟩ := ev hy hz e'
    exact .inl (h.trans c f tps x y z n n' hc hx hy hz hn hn')

/-- What the solver assumes of a program with quotients: their equivalences, which may be
propositions, are equivalences on representations `Rep`, those of the values of their types at least,
and the functions of the program respect them. -/
structure QuotientLaws (Rep : Id → List Ty → Value → Prop) (O : Oracle) (P : Program) : Prop where
  glaws : GLaws O P Rep
  congr : Congruent O P

/-- The laws of `value_eq`, on the representations whose equivalence gives Booleans. -/
theorem QuotientLaws.laws (h : QuotientLaws Rep O P) : Laws O P (BoolRep O P Rep) := h.glaws.bool

/-- The equivalences give only Booleans on the representations. -/
def BoolEqvs (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) : Prop :=
  ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y → BoolOn O P f tps x y

/-- Where the equivalences give Booleans, every representation is one that `value_eq` compares. -/
theorem BoolEqvs.boolRep (h : BoolEqvs O P Rep) {c f : Id} {tps : List Ty} {x : Value}
    (hc : sort_equality P c = some f) (hx : Rep f tps x) : BoolRep O P Rep f tps x :=
  ⟨hx, fun y z hy hz => h c f tps y z hc hy hz⟩

/-- General laws of equivalences that give Booleans are those of `value_eq`. -/
theorem GLaws.ofBoolEqvs (h : GLaws O P Rep) (hb : BoolEqvs O P Rep) : Laws O P Rep where
  total c f tps x y hc hx hy :=
    h.bool.total c f tps x y hc (hb.boolRep hc hx) (hb.boolRep hc hy)
  refl c f tps x hc hx := h.bool.refl c f tps x hc (hb.boolRep hc hx)
  symm c f tps x y n hc hx hy :=
    h.bool.symm c f tps x y n hc (hb.boolRep hc hx) (hb.boolRep hc hy)
  trans c f tps x y z n m hc hx hy hz :=
    h.bool.trans c f tps x y z n m hc (hb.boolRep hc hx) (hb.boolRep hc hy) (hb.boolRep hc hz)

/-- The equivalences of the laws of `value_eq` give Booleans. -/
theorem Laws.boolEqvs (hO : O.Sound) (h : Laws O P Rep) : BoolEqvs O P Rep := by
  intro c f tps x y hc hx hy n v hv
  obtain ⟨m, b, hb⟩ := h.total c f tps x y hc hx hy
  cases call_ok_det hO hv hb
  exact ⟨b, rfl⟩

/-- Laws on a set of representations hold on its subsets. -/
theorem Laws.mono {O : Oracle} {P : Program} {Rep Rep' : Id → List Ty → Value → Prop}
    (h : Laws O P Rep) (hR : ∀ f tps x, Rep' f tps x → Rep f tps x) : Laws O P Rep' where
  total c f tps x y hc hx hy := h.total c f tps x y hc (hR _ _ _ hx) (hR _ _ _ hy)
  refl c f tps x hc hx := h.refl c f tps x hc (hR _ _ _ hx)
  symm c f tps x y n hc hx hy := h.symm c f tps x y n hc (hR _ _ _ hx) (hR _ _ _ hy)
  trans c f tps x y z n n' hc hx hy hz :=
    h.trans c f tps x y z n n' hc (hR _ _ _ hx) (hR _ _ _ hy) (hR _ _ _ hz)

/-- A program without quotients satisfies the general laws, on any representations. -/
theorem glaws_of_noEq {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    (h : ¬ HasQuotients P) : GLaws O P Rep where
  total c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  refl c f _ _ hc := absurd ⟨c, f, hc⟩ h
  symm c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  trans c f _ _ _ _ hc := absurd ⟨c, f, hc⟩ h

/-- General laws on a set of representations hold on its subsets. -/
theorem GLaws.mono {O : Oracle} {P : Program} {Rep Rep' : Id → List Ty → Value → Prop}
    (h : GLaws O P Rep) (hR : ∀ f tps x, Rep' f tps x → Rep f tps x) : GLaws O P Rep' where
  total c f tps x y hc hx hy := h.total c f tps x y hc (hR _ _ _ hx) (hR _ _ _ hy)
  refl c f tps x hc hx := h.refl c f tps x hc (hR _ _ _ hx)
  symm c f tps x y hc hx hy := h.symm c f tps x y hc (hR _ _ _ hx) (hR _ _ _ hy)
  trans c f tps x y z hc hx hy hz :=
    h.trans c f tps x y z hc (hR _ _ _ hx) (hR _ _ _ hy) (hR _ _ _ hz)

end Inox.Quotient
