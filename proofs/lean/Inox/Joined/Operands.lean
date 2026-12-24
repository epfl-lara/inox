/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Subst
public import Inox.Joined.LamInstances
public import Inox.Joined.LamRen
public import Inox.Joined.PropKinds
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.PerCheck
public import Inox.Lowered.Check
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
# The operands of extensional equalities, memberships and inclusions

An operand of an extensional equality of function values is any expression that has the type of a
dispatcher of the link, a type of functions at which extensional equality is the equality of
classes (`extTy`), and that the ordinary lowering takes to an expression of the query (`fkE`):
a variable, a lambda with whatever it captures, a field of a datatype, a call. Its variables have
the types of the kinds at which they are lowered (`kindVTy`), or their declared types (`declTy`),
those of the input and the parameters of the quantifiers that the query witnesses alike. Then its value is a function
value of the dispatcher's type, whose lowering is its code there (`fkE_sound`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The variables of the query that name the closures of the lambdas of `lm` and the codes of
those of `lc`, as `Link.lmArgs`, where `all`, also those whose closures capture the witnesses
`Link.ωg` that the query doesn't have. -/
def Link.lmArgsW (L : Link) (all : Bool) : List (Id × List Id) :=
  ((L.lm ++ L.lc).filter fun q => all ||
      ((L.la.lookup q.1).getD []).all fun p => !L.ωg.any (·.2 == p.2)).map
    fun q => (q.1, ((L.la.lookup q.1).getD []).map Prod.snd)

/-- The conjunct `e` of the query with the constants that name the closures of lambdas
(`Link.lmArgsW`) read as calls, where `e` binds none of them, makes no closure and quantifies
only where it assumes a quantifier; otherwise `e`. The graph answers these calls with the values that the query's
variables have (`Inox.Subst.feval_substC`). -/
def lamSubW (L : Link) (all : Bool) (e : Expr) : Expr :=
  if Inox.Subst.subOk (L.lmArgsW all) e then Inox.Subst.substC (L.lmArgsW all) e else e

/-- `lamSubW` for the lambdas that capture only variables of the query. -/
def lamSub (L : Link) (e : Expr) : Expr := lamSubW L false e

mutual
/-- The type of the values of the kind `k`, where the kind tells one: `Fn g` for the function
values of the dispatcher `g`, and `Dt s` for the data of the sort `s`. -/
def kindVTyOf (Fn Dt : Id → Option Ty) : LK → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | .real => some .RealType
  | .unit => some .UnitType
  | .char => some .CharType
  | .str => some .StringType
  | .rm => some .RoundingModeType
  | .bv s w => some (.BVType s w)
  | .sbv w => some (.BVType true w)
  | .fp e s => if 1 ≤ e ∧ 2 ≤ s then some (.FPType e s) else none
  | .code g | .fn g _ => Fn g
  | .data s => Dt s
  | .tuple ks => (kindVTysOf Fn Dt ks).map .TupleType
  | _ => none
/-- `kindVTyOf` of each kind. -/
def kindVTysOf (Fn Dt : Id → Option Ty) : List LK → Option (List Ty)
  | [] => some []
  | k :: ks => (kindVTyOf Fn Dt k).bind fun T => (kindVTysOf Fn Dt ks).map (T :: ·)
end

/-- The type of the values of the kind `k` in the link (`tcv_of_has`): that of its dispatcher for
function values, and that of the sort for data without function values. -/
def kindVTy (R : InputRead) (L : Link) : LK → Option Ty :=
  kindVTyOf (L.appTy R) fun s =>
    if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
      some (.ADTType (L.srt s) (L.instTargs R s)) else none

/-- The types of the free variables of `e`: those of the kinds at which `Γ` lowers them, and where
a kind has none, their declared types (`Δ`). -/
def opCtx (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (e : Expr) :
    List (Id × Ty) :=
  (fvE e).eraseDups.filterMap fun x =>
    (((Γ x).bind fun p => kindVTy R L p.2) <|> (Δ x).map erase).map (x, ·)

/-- The variables of `a` are of first-order types, or of the types of their kinds where the relation of
the classes speaks of them, and `a` has the same results in environments of values of one class (`sameB`), as where the classes go by
results. -/
def opSame (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a : Expr) :
    Bool :=
  ((fvE a).all fun x => (ibVarTy (opCtx R L Γ Δ a) x).any fun T =>
    foTy R.sorts (foSorts R.ctors R.sorts) (erase T) ||
      ((Γ x).bind fun p => kindVTy R L p.2).isSome && perTy (defsProg R.funs R.ctors R.sorts) (erase T)) &&
  lamClosedIn (fvE (.Lambda [] a)) [] a && sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGt R a)) (opCtx R L Γ Δ a) a

/-- The expression `a` type checks at the erased type `U`, where its variables have the types of
`opCtx`, which has them all: the semantics types the values that a closure captures, also those
that only the types in its body mention. Its values are ones that the classes of the codes speak
of. -/
def opTyped [ByResults] (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a : Expr)
    (U : Ty) : Bool :=
  ((fvE a).all fun x => (ibVarTy (opCtx R L Γ Δ a) x).isSome) && (!ByResults.on || opSame R L Γ Δ a) &&
    match tcE R.ctors R.sorts (instL (lamGt R a)) [] (opCtx R L Γ Δ a) a with
    | some T => ebeq T (erase U)
    | none => false

mutual
/-- The type of the values of the kind `k` in which extensional equality compares function values:
`kindVTyOf`, and the types of sets, of maps and of the wrappers of type parameters. -/
def xTyOf (Fn W Dt : Id → Option Ty) : LK → Option Ty
  | .tuple ks => (xTysOf Fn W Dt ks).map .TupleType
  | .wrap c => W c.2
  | .mset _ e => (xTyOf Fn W Dt e).map .SetType
  | .mmap _ _ k w => (xTyOf Fn W Dt k).bind fun K => (xTyOf Fn W Dt w).map (.MapType K ·)
  | k => kindVTyOf Fn Dt k
/-- `xTyOf` of each kind. -/
def xTysOf (Fn W Dt : Id → Option Ty) : List LK → Option (List Ty)
  | [] => some []
  | k :: ks => (xTyOf Fn W Dt k).bind fun T => (xTysOf Fn W Dt ks).map (T :: ·)
end

/-- The type of the values of the kind `k` in the link: `xTyOf` of the types of the dispatchers, of
the type parameters that `L.τ` wraps, and of the sorts at the type arguments of their instances. -/
def xTy (R : InputRead) (L : Link) : LK → Option Ty :=
  xTyOf (L.appTy R) (fun c => (L.τ.find? (·.2 == c)).map fun p => .TypeParameter p.1)
    fun s => some (.ADTType (L.srt s) (L.instTargs R s))

/-- The function values of the dispatcher `g` are of the erased type `U`, a type of functions of
`extTy` over which no quantifier of the query quantifies. -/
def xFn [ByResults] (R : InputRead) (L : Link) (g : Id) (U : Ty) : Bool :=
  isArrow (kindTy R L (.code g)) && extTy R.program (erase (kindTy R L (.code g))) &&
    !L.jfTy (erase (kindTy R L (.code g))) &&
    tyEq 100 U (erase (kindTy R L (.code g)))

/-- The instance `i` is one of `S`, of the sort `s` at the type arguments `tps`. -/
def xDt (R : InputRead) (L : Link) (S : List Id) (i s : Id) (tps : List Ty) : Bool :=
  S.contains i && s == L.srt i && tysEqB tps (erase_all (L.instTargs R i))

/-- The instances of sorts whose constructions are extensionally equal where their fields are, and whose fields
are of kinds of `xk`. -/
def xSorts [ByResults] (R : InputRead) (L : Link) : List Id :=
  filterFix (fun S i => xSort R.program (L.sig R).eqSorts (xFn R L) (xDt R L S) (L.sig R).kinds (L.srt i)
    (erase_all (L.instTargs R i))) ((L.instIds R).length + 1) (L.instIds R)

/-- The kind `k` of values of the erased type `U` whose extensional equality is the equality of the
values of the query that they are lowered to (`xk_ext`). -/
def xOk [ByResults] (R : InputRead) (L : Link) (k : LK) (U : Ty) : Bool :=
  xk R.ctors R.sorts (L.sig R).eqSorts (xFn R L) (xDt R L (xSorts R L)) k U

theorem xDt_ok [ByResults] {R : InputRead} {L : Link} {i s : Id} {tps : List Ty}
    (h : xDt R L (xSorts R L) i s tps = true) :
    xSort R.program (L.sig R).eqSorts (xFn R L) (xDt R L (xSorts R L)) (L.sig R).kinds s tps = true := by
  simp only [xDt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rw [Inox.Lowered.tysEqB_eq h.2, h.1.2]
  exact List.all_eq_true.mp (filterFix_all (by simp)) i h.1.1

/-- The variable `y` of the query (of `Γt`) names the closure of a lambda, or stands for a variable of
function values of the input: the closures that are its values have the parameters `fnParams`. -/
def fnVarOk (R : InputRead) (L : Link) (Γt : List (Id × Ty)) (y : Id) : Bool :=
  (Γt.lookup y).isSome && match L.pre y with
  | some x => (R.vars.lookup x).any isFunArrow
  | none => (L.lm.lookup y).isSome

/-- An expression of the query whose values that are closures are those of the variables of
`ok`. -/
def closShape (ok : Id → Bool) : Expr → Bool
  | .Variable y => ok y
  | .IfExpr _ a b => closShape ok a && closShape ok b
  | .Assume _ a => closShape ok a
  | _ => false

/-- The operand `a` of an extensional equality is lowered to `a'` at the kind `k`, where `Γ` lowers
its variables: at a kind of function values of a type of `extTy`, or at another kind, of tuples or
of datatypes with function values, of `xOk`. -/
def fkE [ByResults] (S : LSig) (R : InputRead) (L : Link) (all : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a a' : Expr) (k : LK) :
    Bool :=
  (match k with
    | .fn _ _ => arrowTyB (tyE D Sq Γt a') && closShape (fnVarOk R L Γt) a' && fnTyOk (kindTy R L k)
    | .code _ => fnTyOk (kindTy R L k)
    | _ => !arrowTyB (tyE D Sq Γt a') && (xTy R L k).any fun U =>
      xOk R L k (erase U) && opTyped R L Γ Δ a U) &&
  lowersCheck S 1000 Γ a (lamSubW L all a') k
where
  /-- The operand is of the type `T` of function values of `extTy`, over which no quantifier of the
  query quantifies: the codes of these are those of one class each. -/
  fnTyOk (T : Ty) : Bool :=
    isArrow T && extTy R.program (erase T) && !L.jfTy (erase T) && opTyped R L Γ Δ a T

/-- `fkE`, or `fkE` of the renaming of the parameters of a lambda that the link names, where the
lambda type checks at the type of the kind. -/
def fkR [ByResults] (S : LSig) (R : InputRead) (L : Link) (all : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a a' : Expr) (k : LK) :
    Bool :=
  fkE S R L all D Sq Γt Γ Δ a a' k ||
  match a, a' with
  | .Lambda ps b, .Variable c => match L.lm.lookup c <|> L.lc.lookup c with
    | some (ps', b', _) => fnKind k && lamRen ps b ps' b' &&
        opTyped R L Γ Δ (.Lambda ps b) (kindTy R L k) && fkE S R L all D Sq Γt Γ Δ (.Lambda ps' b') a' k
    | none => false
  | _, _ => false

theorem fkR_spec [ByResults] {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkR S R L all D Sq Γt Γ Δ a a' k = true) :
    fkE S R L all D Sq Γt Γ Δ a a' k = true ∨ ∃ ps b ps' b', a = .Lambda ps b ∧ fnKind k = true ∧
      lamRen ps b ps' b' = true ∧ opTyped R L Γ Δ (.Lambda ps b) (kindTy R L k) = true ∧
      fkE S R L all D Sq Γt Γ Δ (.Lambda ps' b') a' k = true := by
  simp only [fkR, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr ⟨_, _, _, _, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
      · cases h
    · cases h

/-- The kinds of the operands of an extensional equality that is lowered to one of `a'`: that of
closures, of a type of function values of the query, that of codes, and those of values that aren't
function values, which the query compares as the semantics does. -/
def OpKind (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty)) (a' : Expr) (k : LK) : Prop :=
  (∃ g n, k = .fn g n ∧ arrowTyB (tyE D Sq Γt a') = true) ∨ (∃ g, k = .code g) ∨
    fnKind k = false ∧ arrowTyB (tyE D Sq Γt a') = false

/-- The operands of `fkE` are at a kind `.fn` of a type of function values of the query, at a kind
`.code`, or at a kind of other values. -/
theorem fkE_kind [ByResults] {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkE S R L all D Sq Γt Γ Δ a a' k = true) :
    OpKind D Sq Γt a' k := by
  simp only [fkE, Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨_, _, rfl, h.1.1⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · next h1 h2 =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine .inr (.inr ⟨?_, h.1⟩)
    cases k <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- `fkE_kind` for `fkR`. -/
theorem fkR_kind [ByResults] {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkR S R L all D Sq Γt Γ Δ a a' k = true) :
    OpKind D Sq Γt a' k := by
  rcases fkR_spec h with h | ⟨_, _, _, _, _, _, _, _, h⟩ <;> exact fkE_kind h

/-- The declared types of the variables of the input. -/
def InputRead.declTys (R : InputRead) : Id → Option Ty :=
  declTy R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) fun _ => none

/-- The operands of extensional propositions outside quantifiers, where the input has extensional
equalities of function values: where it hasn't, there are none to lower. -/
def fkX [ByResults] (R : InputRead) (L : Link) (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty))
    (a a' : Expr) (k : LK) : Bool :=
  R.extEq && fkR (L.sig R) R L false D Sq Γt (L.ctx R) R.declTys a a' k

end Inox.Joined
