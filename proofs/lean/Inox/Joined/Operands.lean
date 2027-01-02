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
public import Inox.Joined.LamsPure
public import Inox.Joined.Witnesses
public import Inox.Joined.ExtIn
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
classes (`extTo` where it holds, and `extIn` where it doesn't), and that the ordinary lowering takes to an expression of the query (`fkE`):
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
function values, and that of the sort for data without function values, whose equalities have the types of
the fields. -/
def kindVTy (R : InputRead) (L : Link) : LK → Option Ty :=
  kindVTyOf (L.appTy R) fun s =>
    if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) && (L.ins R).eqTyped s then
      some (.ADTType (L.srt s) (L.instTargs R s)) else none

/-- The types of the free variables of `e`: those of the kinds at which `Γ` lowers them, and where
a kind has none, their declared types (`Δ`). -/
def opCtx (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (e : Expr) :
    List (Id × Ty) :=
  (fvE e).eraseDups.filterMap fun x =>
    (((Γ x).bind fun p => kindVTy R L p.2) <|> (Δ x).map erase).map (x, ·)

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

/-- The types at which the codes of extensionally equal function values are equal (`extTo`), or, where `neg`,
those of different ones differ (`extIn`). -/
def extDir [ByResults] (P : Program) (neg : Bool) (T : Ty) : Bool := if neg then extIn P T else extTo P T

/-- The function values of the dispatcher `g` are of the erased type `U`, a type of functions of
`extDir` over which no quantifier of the query quantifies. -/
def xFn [ByResults] (R : InputRead) (L : Link) (neg : Bool) (g : Id) (U : Ty) : Bool :=
  isArrow (kindTy R L (.code g)) && extDir R.program neg (erase (kindTy R L (.code g))) &&
    !L.jfTy (erase (kindTy R L (.code g))) &&
    tyEq 100 U (erase (kindTy R L (.code g)))

/-- The instance `i` is one of `S`, of the sort `s` at the type arguments `tps`. -/
def xDt (R : InputRead) (L : Link) (S : List Id) (i s : Id) (tps : List Ty) : Bool :=
  S.contains i && s == L.srt i && tysEqB tps (erase_all (L.instTargs R i))

/-- The instances of sorts whose constructions are extensionally equal where their fields are, and whose fields
are of kinds of `xk`. -/
def xSorts [ByResults] (R : InputRead) (L : Link) (neg : Bool) : List Id :=
  filterFix (fun S i => xSort R.program (L.sig R).eqSorts (xFn R L neg) (xDt R L S) (L.sig R).kinds (L.srt i)
    (erase_all (L.instTargs R i))) ((L.instIds R).length + 1) (L.instIds R)

/-- The kind `k` of values of the erased type `U` that are lowered to equal values of the query where they are
extensionally equal, or to different ones where they aren't if `neg` (`xk_low`). -/
def xOk [ByResults] (R : InputRead) (L : Link) (neg : Bool) (k : LK) (U : Ty) : Bool :=
  xk R.ctors R.sorts (L.sig R).eqSorts (xFn R L neg) (xDt R L (xSorts R L neg)) k U

/-- The variables of `a` are of first-order types, or of the types of their kinds where the relation of
the classes speaks of them, or are lowered at kinds of `xOk` at such types, and `a` has the same
results in environments of values of one class (`sameB`), as where the classes go by results. -/
def opSame [ByResults] (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty)
    (a : Expr) : Bool :=
  ((fvE a).all fun x => (ibVarTy (opCtx R L Γ Δ a) x).any fun T =>
    foTy R.sorts (foSorts R.ctors R.sorts) (erase T) && foKeys R.ctors R.sorts (erase T) ||
      (Γ x).any (fun p => (kindVTy R L p.2).isSome || xOk R L false p.2 (erase T) || xOk R L true p.2 (erase T)) &&
        perTy (defsProg R.funs R.ctors R.sorts) (erase T)) &&
  lamClosedIn (fvE (.Lambda [] a)) [] a &&
    sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R a)) (keptFns R) (opCtx R L Γ Δ a) a

/-- The expression `a` type checks at the erased type `U`, where its variables have the types of
`opCtx`, which has them all: the semantics types the values that a closure captures, also those
that only the types in its body mention. Its values are ones that the classes of the codes speak
of, and the semantics admits the closures that `a` makes (`lamsPure`). -/
def opTyped [ByResults] (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a : Expr)
    (U : Ty) : Bool :=
  ((fvE a).all fun x => (ibVarTy (opCtx R L Γ Δ a) x).isSome) && (!ByResults.on || opSame R L Γ Δ a) &&
    match tcE R.ctors R.sorts (instL (lamGtU R a)) [] (opCtx R L Γ Δ a) a with
    | some T => ebeq T (erase U) &&
      lamsPure R.ctors R.sorts (instL (lamGtU R a)) [] (opCtx R L Γ Δ a) a
    | none => false

theorem xDt_ok [ByResults] {R : InputRead} {L : Link} {neg : Bool} {i s : Id} {tps : List Ty}
    (h : xDt R L (xSorts R L neg) i s tps = true) :
    xSort R.program (L.sig R).eqSorts (xFn R L neg) (xDt R L (xSorts R L neg)) (L.sig R).kinds s tps = true := by
  simp only [xDt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rw [Inox.Lowered.tysEqB_eq h.2, h.1.2]
  exact List.all_eq_true.mp (filterFix_all (by simp)) i h.1.1

/-- The variable `y` of the query (of `Γt`) names the closure of a lambda or its code, or stands for a
variable of function values of the input: the closures that are its values have the parameters
`fnParams`. -/
def fnVarOk (R : InputRead) (L : Link) (Γt : List (Id × Ty)) (y : Id) : Bool :=
  (Γt.lookup y).isSome && match L.pre y with
  | some x => (R.vars.lookup x).any isFunArrow
  | none => (L.lm.lookup y).isSome || (L.lc.lookup y).isSome

/-- An expression whose values are those of expressions of `ok`: one of these, or the branches of
conditionals and what assumptions guard. -/
def leafShape (ok : Expr → Bool) : Expr → Bool
  | .IfExpr c a b => ok (.IfExpr c a b) || leafShape ok a && leafShape ok b
  | .Assume p a => ok (.Assume p a) || leafShape ok a
  | e => ok e

/-- An expression of the query whose values that are closures are those of the variables of
`ok`. -/
def closShape (ok : Id → Bool) : Expr → Bool :=
  leafShape fun e => match e with
    | .Variable y => ok y
    | _ => false

/-- The declared types of the variables of the input. -/
def InputRead.declTys (R : InputRead) : Id → Option Ty :=
  declTy R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) fun _ => none

/-- The names of the witnesses of function values, with their types: those of `Link.wkeys` where the
values of elements have no kinds. -/
def Link.fnKeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs { fns := L.wg R } L.ω)

/-- A type of function values has no kind of `witKindT`, nor one of the elements. -/
theorem arrow_kinds {U : Ty} (hT : isArrow (witKeyTy U) = true) :
    witKindT U = none ∧ isArrow U = true ∧ ∀ cg : Wits, cg.ek U = none := by
  have hk : witKindT U = none := by
    unfold witKeyTy at hT
    split at hT
    · next hs =>
      exfalso
      unfold witTy at hT
      split at hT <;> first
        | (simp [isArrow] at hT; done)
        | (cases U <;> simp [isArrow, witKindT, ewitKind, witKind, keptTy] at hT hs)
    · next hs => simpa using hs
  have hw : witKeyTy U = U := by simp [witKeyTy, hk]
  rw [hw] at hT
  exact ⟨hk, hT, fun cg => by cases U <;> simp [isArrow] at hT <;> first | exact cg.ek_fn _ _ | exact cg.ek_pi _ _⟩

theorem witVar_fns {cg : Wits} {ω : List (Id × Id)} {x : Id} {T : Ty} {p : Id × LK}
    (h : witVar { fns := cg.fns } ω x T = some p) (hT : isArrow (witKeyTy (baseTy T)) = true) :
    witVar cg ω x T = some p := by
  have hf : witFnKind { fns := cg.fns } (baseTy T) = witFnKind cg (baseTy T) := by
    cases baseTy T <;> rfl
  obtain ⟨hk, -, he⟩ := arrow_kinds hT
  unfold witVar at h ⊢
  rw [witKindW_none (he _), hk] at h ⊢
  rw [hf, he] at h
  rw [he]
  split at h
  · next hc => cases hc
  · simp only [Option.or_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨k, hk', he⟩ := Option.map_eq_some_iff.mp h
    rw [hk']; simpa using he
  · cases h

/-- A witness of a parameter of a type of function values is one that `witFnKind` gives a kind. -/
theorem witVar_arrow {cg : Wits} {ω : List (Id × Id)} {x : Id} {T : Ty} {p : Id × LK}
    (h : witVar cg ω x T = some p) (hT : isArrow (witKeyTy (baseTy T)) = true) :
    (witFnKind cg (witKeyTy (baseTy T))).isSome = true := by
  obtain ⟨y, k⟩ := p
  generalize hU : baseTy T = U at hT
  obtain ⟨hk, hA, he⟩ := arrow_kinds hT
  have hw : witKeyTy U = U := by simp [witKeyTy, hk]
  rw [hw]
  obtain ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩ := witVar_cases h <;> rw [hU] at h
  · rw [hk] at h; cases h.1
  · rw [h]; rfl
  · rw [he] at h; cases h
  · have h := h.2.2.1
    exfalso
    cases U <;> simp [isArrow, freeAdt] at hA h

theorem keysOf_fns {cg : Wits} {ω : List (Id × Id)} {k : Id × Ty} : ∀ {ps : List Param},
    k ∈ keysOf { fns := cg.fns } ω ps → isArrow k.2 = true →
      k ∈ keysOf cg ω ps ∧ (witFnKind cg k.2).isSome = true
  | [], h, _ => by simp [keysOf] at h
  | .Param x T :: ps, h, hk => by
    simp only [keysOf, List.mem_append] at h ⊢
    rcases h with h | h
    · cases hw : witVar { fns := cg.fns } ω x T with
      | none => rw [hw] at h; simp at h
      | some q =>
        rw [hw] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        exact ⟨.inl (by rw [witVar_fns hw hk]; simp), witVar_arrow (witVar_fns hw hk) hk⟩
    · exact ⟨.inr (keysOf_fns h hk).1, (keysOf_fns h hk).2⟩

theorem moreKeys_fns {cg : Wits} {ω : List (Id × Id)} {ps : List Param} {k : Id × Ty}
    (h : k ∈ moreKeys { fns := cg.fns } ω ps) (ha : isArrow k.2 = true) :
    k ∈ moreKeys cg ω ps ∧ (witFnKind cg k.2).isSome = true := by
  unfold moreKeys at h ⊢
  split at h
  · next x T =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.mp h
    have := keysOf_fns hk ha
    exact ⟨List.mem_flatMap.mpr ⟨y, hy, this.1⟩, this.2⟩
  · cases h

theorem witKeys_fns {cg : Wits} {ω : List (Id × Id)} (e : Expr) :
    ∀ k ∈ witKeys { fns := cg.fns } ω e, isArrow k.2 = true →
      k ∈ witKeys cg ω e ∧ (witFnKind cg k.2).isSome = true := by
  fun_induction witKeys { fns := cg.fns } ω e
  next ps body ih =>
    intro k hk ha
    simp only [witKeys, List.mem_append] at hk ⊢
    rcases hk with hk | hk | hk
    · exact ⟨.inl (keysOf_fns hk ha).1, (keysOf_fns hk ha).2⟩
    · exact ⟨.inr (.inl (moreKeys_fns hk ha).1), (moreKeys_fns hk ha).2⟩
    · exact ⟨.inr (.inr (ih k hk ha).1), (ih k hk ha).2⟩
  next e ih => intro k hk ha; simpa only [witKeys] using ih k hk ha
  next _ r ih => intro k hk ha; simpa only [witKeys] using ih k hk ha
  next ps ih =>
    intro k hk ha
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨⟨q, hq, (ih q hq k hk ha).1⟩, (ih q hq k hk ha).2⟩
  next ps ih =>
    intro k hk ha
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨⟨q, hq, (ih q hq k hk ha).1⟩, (ih q hq k hk ha).2⟩
  next => intro k hk; simp at hk

/-- The witnesses of function values are those that the functions of the link that apply them give,
whatever the kinds of the other elements. -/
theorem witKeysC_fns {fns : List FunDef} {cg : Wits} {ω : List (Id × Id)} (e : Expr) :
    ∀ k ∈ witKeysC fns { fns := cg.fns } ω e, isArrow k.2 = true →
      k ∈ witKeysC fns cg ω e ∧ (witFnKind cg k.2).isSome = true := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witKeysC]
    intro k hk ha
    split at hk
    · split at hk
      · next h => rw [ite_eq_left h]; exact witKeys_fns _ k hk ha
      · have := (witKeys_fns (cg := {}) _ k hk ha).2
        rw [witFnKind_nil] at this; cases this
    · cases hk
  all_goals exact witKeys_fns _

/-- The type at which the code of the function value of the variable `x` of the input is taken:
that of its dispatcher, or its own where the query applies no dispatcher to it. -/
def Link.xCodeTy (L : Link) (R : InputRead) (x : Id) : Ty :=
  match L.ψ.lookup x with
  | some g => L.dTy R g
  | none => (R.vars.lookup x).getD .UnitType

/-- The variable `y` of the query witnesses a parameter of the type `T` of function values, which has a
default one, so that its value is the code of a function value also where nothing makes the quantifier
false. Where the classes go by results, the semantics tells the values of the type (`toldTy`). -/
def witCodeOk (R : InputRead) (L : Link) (y : Id) (T : Ty) : Bool :=
  L.ω.any (·.2 == y) && (dfltV R.ctors R.sorts (erase T)).isSome &&
    (L.fnKeys R).any fun p => p.1 == y && isArrow p.2 && tyEq 100 (erase p.2) (erase T) &&
      (!L.qt || tyEq 100 p.2 (erase p.2) && toldTy R.loosePats true true R.ctors R.sorts (erase T) &&
        perTy R.program (erase T))

/-- The values of the expression `e` of the query are codes of function values of the type `T`, also
where the query quantifies over function values of this type, as every integer stands for one then: a
variable for one of the input, a witness of a quantifier (`witCodeOk`), the constant of a lambda that type checks at `T`, or an application
with results of the type `T`. -/
def codeLeaf [ByResults] (R : InputRead) (L : Link) (Γt : List (Id × Ty)) (T : Ty) (e : Expr) : Bool :=
  match e with
  | .Variable y => (Γt.lookup y).isSome && match L.pre y with
    | some x => (R.vars.lookup x).any (fun T0 => isFunArrow T0 && tyEq 100 (erase T0) (erase T) &&
        (!L.qt || (L.fk R T0).isSome)) && tyEq 100 (erase (L.xCodeTy R x)) (erase T)
    | none => witCodeOk R L y T || match lamSub L (.Variable y) with
      | .FunctionInvocation c [] args => match (L.sig R).lams c with
        | some (ps, b, k) => fnKind k && tyEq 100 (erase (kindTy R L k)) (erase T) &&
            ((L.sig R).lamDefs c).isEmpty &&
            capsEq (L.sig R) c (L.ctx R) args ((L.sig R).lamArgs c) &&
            opTyped R L (L.ctx R) R.declTys (.Lambda ps b) T
        | none => false
      | _ => false
  | .FunctionInvocation g [] _ => match L.appTy R g with
    | some (.FunctionType _ U) => isFunArrow U && tyEq 100 (erase U) (erase T)
    | _ => false
  | _ => false

/-- The values of an expression of the query of the type `T` of function values are codes of these: no
integer stands for a default function value of this type, or the expression says so (`codeLeaf`). -/
def codeShape [ByResults] (R : InputRead) (L : Link) (Γt : List (Id × Ty)) (T : Ty) (e : Expr) : Bool :=
  !L.jfTy (erase T) || leafShape (codeLeaf R L Γt T) e

/-- The operand `a` of an extensional equality is lowered to `a'` at the kind `k`, where `Γ` lowers
its variables: at a kind of function values of a type of `extDir`, or at another kind, of tuples or
of datatypes with function values, of `xOk`. The extensional equality of the operand is one that doesn't
hold where `neg`. -/
def fkE [ByResults] (S : LSig) (R : InputRead) (L : Link) (all neg : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a a' : Expr) (k : LK) :
    Bool :=
  (match k with
    | .fn _ _ => arrowTyB (tyE D Sq Γt a') && closShape (fnVarOk R L Γt) a' && fnTyOk (kindTy R L k)
    | .code _ => fnTyOk (kindTy R L k)
    | _ => !arrowTyB (tyE D Sq Γt a') && (xTy R L k).any fun U =>
      xOk R L neg k (erase U) && opTyped R L Γ Δ a U) &&
  lowersCheck S 1000 Γ a (lamSubW L all a') k
where
  /-- The operand is of the type `T` of function values, of `extTo`, and its values in the query are
  codes (`codeShape`), which are those of one class each. For an equality that doesn't hold (`neg`),
  those of `extIn` do too, whatever integers stand for them: the functions that one integer stands
  for are extensionally equal. -/
  fnTyOk (T : Ty) : Bool :=
    isArrow T && extDir R.program neg (erase T) &&
      (neg || codeShape R L Γt T a') && opTyped R L Γ Δ a T

/-- `fkE`, or `fkE` of the renaming of the parameters of a lambda that the link names, where the
lambda type checks at the type of the kind. -/
def fkR [ByResults] (S : LSig) (R : InputRead) (L : Link) (all neg : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a a' : Expr) (k : LK) :
    Bool :=
  fkE S R L all neg D Sq Γt Γ Δ a a' k ||
  match a, a' with
  | .Lambda ps b, .Variable c => match L.lm.lookup c <|> L.lc.lookup c with
    | some (ps', b', _) => fnKind k && lamRen ps b ps' b' &&
        opTyped R L Γ Δ (.Lambda ps b) (kindTy R L k) && fkE S R L all neg D Sq Γt Γ Δ (.Lambda ps' b') a' k
    | none => false
  | _, _ => false

theorem fkR_spec [ByResults] {S : LSig} {R : InputRead} {L : Link} {all neg : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkR S R L all neg D Sq Γt Γ Δ a a' k = true) :
    fkE S R L all neg D Sq Γt Γ Δ a a' k = true ∨ ∃ ps b ps' b', a = .Lambda ps b ∧ fnKind k = true ∧
      lamRen ps b ps' b' = true ∧ opTyped R L Γ Δ (.Lambda ps b) (kindTy R L k) = true ∧
      fkE S R L all neg D Sq Γt Γ Δ (.Lambda ps' b') a' k = true := by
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
theorem fkE_kind [ByResults] {S : LSig} {R : InputRead} {L : Link} {all neg : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkE S R L all neg D Sq Γt Γ Δ a a' k = true) :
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
theorem fkR_kind [ByResults] {S : LSig} {R : InputRead} {L : Link} {all neg : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkR S R L all neg D Sq Γt Γ Δ a a' k = true) :
    OpKind D Sq Γt a' k := by
  rcases fkR_spec h with h | ⟨_, _, _, _, _, _, _, _, h⟩ <;> exact fkE_kind h

/-- The function values of the operands of the extensional equalities are of a type of `extDir`. -/
theorem fkE_extDir [ByResults] {S : LSig} {R : InputRead} {L : Link} {all neg : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkE S R L all neg D Sq Γt Γ Δ a a' k = true) (hk : fnKind k = true) :
    extDir R.program neg (erase (kindTy R L k)) = true := by
  simp only [fkE, Bool.and_eq_true] at h
  obtain ⟨h, -⟩ := h
  split at h
  · simp only [fkE.fnTyOk, Bool.and_eq_true] at h
    exact h.2.1.1.2
  · simp only [fkE.fnTyOk, Bool.and_eq_true] at h
    exact h.1.1.2
  · next h1 h2 =>
    cases k <;> first | (cases hk; done) | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- `fkE_extDir` for `fkR`. -/
theorem fkR_extDir [ByResults] {S : LSig} {R : InputRead} {L : Link} {all neg : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK}
    (h : fkR S R L all neg D Sq Γt Γ Δ a a' k = true) (hk : fnKind k = true) :
    extDir R.program neg (erase (kindTy R L k)) = true := by
  rcases fkR_spec h with h | ⟨_, _, _, _, _, _, _, _, h⟩ <;> exact fkE_extDir h hk

unseal Link.rtypSym in
/-- `fkR` doesn't depend on the interpretations of the input. -/
theorem fkR_interps [ByResults] {S : LSig} {R : InputRead} {is : List Interpretation} {L : Link} {all neg : Bool}
    {D : List Data} {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {Δ : Id → Option Ty} {a a' : Expr} {k : LK} :
    fkR S { R with interps := is } L all neg D Sq Γt Γ Δ a a' k = fkR S R L all neg D Sq Γt Γ Δ a a' k := by
  have h : ∀ T, extDir ({ R with interps := is } : InputRead).program neg T = extDir R.program neg T := fun _ => rfl
  have hk : kindTy { R with interps := is } L k = kindTy R L k := rfl
  have hs : ∀ T, codeShape { R with interps := is } L Γt T a' = codeShape R L Γt T a' := fun T => by
    have hf : L.fnKeys { R with interps := is } = L.fnKeys R := rfl
    have hS : L.sig { R with interps := is } = L.sig R := rfl
    have hc : L.ctx { R with interps := is } = L.ctx R := rfl
    have hd : InputRead.declTys { R with interps := is } = R.declTys := rfl
    have hx : ∀ x, L.xCodeTy { R with interps := is } x = L.xCodeTy R x := fun _ => rfl
    have hp : ∀ T, perTy ({ R with interps := is } : InputRead).program T = perTy R.program T := fun T => by
      rw [perTy_eq, perTy_eq]; rfl
    have hkt : ∀ k, kindTy { R with interps := is } L k = kindTy R L k := fun _ => rfl
    have hfk : ∀ T, L.fk { R with interps := is } T = L.fk R T := fun _ => rfl
    have ha : ∀ g, L.appTy { R with interps := is } g = L.appTy R g := fun _ => rfl
    have ho : ∀ Γ Δ a T, opTyped { R with interps := is } L Γ Δ a T = opTyped R L Γ Δ a T := fun _ _ _ _ => rfl
    have hl : codeLeaf { R with interps := is } L Γt T = codeLeaf R L Γt T := by
      funext e
      unfold codeLeaf witCodeOk
      simp only [hf, hS, hc, hd, hx, hp, hkt, hfk, ha, ho]
    unfold codeShape
    rw [hl]
  have ho : ∀ a T, opTyped { R with interps := is } L Γ Δ a T = opTyped R L Γ Δ a T := fun _ _ => rfl
  have hE : ∀ a, fkE S { R with interps := is } L all neg D Sq Γt Γ Δ a a' k =
      fkE S R L all neg D Sq Γt Γ Δ a a' k := by
    intro a
    unfold fkE fkE.fnTyOk
    simp only [h, hk, hs, ho]
    rfl
  unfold fkR
  simp only [hE]
  rfl

end Inox.Joined
