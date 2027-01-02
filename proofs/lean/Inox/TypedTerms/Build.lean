/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.TypedTerms.Invariants
public import Inox.TypedTerms.Literals
public import Inox.TypedTerms.Negation
public import Inox.TypedTerms.PredKinds
public import Inox.TypedTerms.Query
public import Inox.TypedTerms.Leaves
public import Inox.TypedTerms.MapParts
public import Inox.TypedTerms.SetParts
public import Inox.TypedTerms.SymTypes
public import Inox.Reached.Total
public import Inox.Joined.TypingGraphTy
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The typing of a term from the parts of its value

The query guards the instances of the quantifiers of the input by typings of their terms, which it
may unfold: the typing of an integer `z` by `{x: BigInt | x > 0}` is `z > 0`. `altsClauses` gives
the converse of the clauses of `Inox.TypedTerms.Clauses`: that a term is of a type where its
unfolded typing holds, for the types of the typing symbols of the query.

`build` gives, for a term `z` and a type `T` of the input, lists of conditions, each of which has
one that holds, unless `z` holds the lowering of a value of `T` (`RecOk`):

- a value of a primitive type is of it, without conditions;
- a value of the base of a refinement is of the refinement, unless its predicate doesn't hold:
  one of its negations holds then (`negs_ok`), which `pr` translates as any other predicate;
- a value of a datatype is of a sort of the input, unless one of its fields isn't of the type that
  the sort gives it, for each constructor of the input, where each field is in scope of the types
  of those after it, and likewise the components of tuples and of dependent tuples;
- a type parameter is what it stands for, in its own type environment;
- a set is of a type of sets where it is empty, or where the element that Logos chooses of it and the
  others are of the types that they should be, and the empty set, a set of one element and a union are
  where their parts are, for elements that the semantics compares where they have no functions
  (`setAlts`);
- a map is of a type of maps where the keys, the values and the maps that it is made of are, for keys
  that the lowering keeps apart (`mapAlts`);
- a value is of any type, functions too, that a typing symbol of the query says it is of, or that a
  term of `known` is known to be of.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The terms of the fields -/

/-- The constructor and the arguments of an application of a constructor. -/
def spineC : SmtTerm → Option ((native_String × SmtDatatypeDecl × Nat) × List SmtTerm)
  | .DtCons s dd i => some ((s, dd, i), [])
  | .Apply f a => (spineC f).map fun (h, as) => (h, as ++ [a])
  | _ => none

/-- The term of the field `j` of `z`, a value of the constructor `i` of `dd`: the argument of the
constructor where `z` is an application of it, or its selection. -/
def fieldT (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) (z : SmtTerm) (j : Nat) : SmtTerm :=
  match spineC z with
  | some (_, as) => (as[j]?).getD (.Apply (.DtSel s dd i j) z)
  | none => .Apply (.DtSel s dd i j) z

theorem spineC_plain {f : SmtTerm} (h : (spineC f).isSome = true) : plainHead f = true := by
  cases f <;> first | rfl | simp [spineC] at h

/-- The value of an application of a constructor is that of the constructor applied to the values
of its arguments, if it is any. -/
theorem spineC_eval (M : SmtModel) : ∀ (z : SmtTerm) {s : native_String} {dd : SmtDatatypeDecl}
    {i : Nat} {as : List SmtTerm}, spineC z = some ((s, dd, i), as) →
    __smtx_model_eval M z = .NotValue ∨
      __smtx_model_eval M z = applyVs (.DtCons s dd i) (as.map (__smtx_model_eval M))
  | .DtCons _ _ _, _, _, _, _, h => by
    simp only [spineC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact .inr rfl
  | .Apply f a, s, dd, i, as, h => by
    simp only [spineC, Option.map_eq_some_iff] at h
    obtain ⟨⟨h0, as0⟩, hf, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [eval_apply_plain M (spineC_plain (by rw [hf]; rfl)) a]
    have ih := spineC_eval M f hf
    rw [List.map_append, List.map_singleton, applyVs_snoc]
    generalize __smtx_model_eval M a = va
    by_cases hva : va = .NotValue
    · subst hva
      left
      cases __smtx_model_eval M f <;> rfl
    rcases ih with ih | ih
    · left; rw [ih]; cases va <;> rfl
    · right
      rw [ih]
      rcases List.eq_nil_or_concat (as0.map (__smtx_model_eval M)) with h0 | ⟨l, x, h0⟩ <;>
        rw [h0]
      · cases va <;> first | rfl | exact absurd rfl hva
      · rw [List.concat_eq_append, applyVs_snoc]
        cases va <;> first | rfl | exact absurd rfl hva

/-- The term of a field has the value of the field. -/
theorem fieldT_eval {M : SmtModel} {z : SmtTerm} {s : native_String} {dd : SmtDatatypeDecl}
    {i j : Nat} {us : List SmtValue} {u : SmtValue}
    (hz : __smtx_model_eval M z = applyVs (.DtCons s dd i) us) (hj : us[j]? = some u)
    (hs : __smtx_model_eval M (.Apply (.DtSel s dd i j) z) = u) :
    __smtx_model_eval M (fieldT s dd i z j) = u := by
  unfold fieldT
  split
  · next h as hsp =>
    obtain ⟨s', dd', i'⟩ := h
    rcases spineC_eval M z hsp with h | h
    · rw [hz] at h
      rcases List.eq_nil_or_concat us with h0 | ⟨l, x, h0⟩ <;> rw [h0] at h
      · cases h
      · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
    · rw [hz] at h
      obtain ⟨-, rfl⟩ := applyVs_cons_inj h
      obtain ⟨a, ha, rfl⟩ := by simpa using hj
      rw [ha]; rfl
  · exact hs

/-! ## The conditions -/

/-- The kind of the values of a type, where they are integers or Booleans, in `n` steps. -/
def tyK : Nat → List TypeBinding → Ty → Option SK
  | _, _, .IntegerType => some .int
  | _, _, .BooleanType => some .bool
  | n + 1, tenv, .RefinementType _ U _ => tyK n tenv U
  | n + 1, tenv, .TypeParameter x => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => tyK n uenv U
    | none => none
  | _, _, _ => none

mutual
/-- The kind of the values of a type, where they are integers, Booleans or tuples of these, in `n`
steps. -/
def tyKT : Nat → List TypeBinding → Ty → Option SK
  | _, _, .IntegerType => some .int
  | _, _, .BooleanType => some .bool
  | n + 1, tenv, .TupleType Ts => tyKTs n tenv Ts
  | n + 1, tenv, .RefinementType _ U _ => tyKT n tenv U
  | n + 1, tenv, .TypeParameter x => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => tyKT n uenv U
    | none => none
  | _, _, _ => none

/-- The kind of the tuples of values of the types. -/
def tyKTs : Nat → List TypeBinding → List Ty → Option SK
  | _, _, [] => some .nil
  | n, tenv, T :: Ts => match tyKT n tenv T, tyKTs n tenv Ts with
    | some k, some ks => some (.cons k ks)
    | _, _ => none
end

/-- The kinds of the variables of a context that are integers, Booleans or tuples of these. -/
def ctxK (tenv : List TypeBinding) : List CVar → List (Id × SK)
  | [] => []
  | c :: cs => match tyKT 32 tenv c.T with
    | some k => (c.x, k) :: ctxK tenv cs
    | none => (ctxK tenv cs).filter fun p => !decide (p.1 = c.x)

/-- What is known of the applications of the variable `y` of a context to arguments: the conditions
under which one may have no value, the term of the query that holds its value where it has one, and
the kind of the value. -/
abbrev AppWays := List TypeBinding → List CVar → Id → List Expr → List (List SmtTerm × SmtTerm × SK)

/-- What `build` reads: the datatypes of the query, the functions, the constructors and
the sorts of the input, the names of
the constructors that these are lowered to at their type arguments, the functions of the query and its typing symbols, the
functions of the input whose calls have values, the translation of its predicates, and the
applications of function values that the query has. -/
structure BuildSig where
  data : List Data
  funs : List FunDef
  ctors : List Constructor
  sorts : List ADTSort
  names : CMap
  sigs : List Sig
  tys : List (Id × LK × Ty)
  fk : GFK
  pr : PredTr
  /-- the types whose typing symbols read all the codes of function values (`CodesAtTy`) -/
  allC : Ty → Bool
  /-- the types of the query of the lowerings that the typing symbols of the types hold of, where these
  say so (`Mng.ty`) -/
  typed : Ty → Option Ty
  /-- the types whose values without functions the semantics compares by their normal forms (`CmpOk`) -/
  cmp : List TypeBinding → Ty → Bool
  /-- the checks of the keys of the maps whose typings are concluded (`KeyOk`) -/
  key : KeyChk
  /-- the functions to the constant maps of their argument, with the types of the keys and of the values -/
  consts : Id → Option (Ty × Ty)
  /-- the types, the kinds of their typing symbols, the kinds and the types of the query whose values are
  lowered to values of that type (`UpOk`) -/
  up : Ty → LK → LK → Ty → Bool
  /-- the conditions under which the value of a term may not be one of a value of a type of the query
  (`ValsOk`) -/
  vals : Ty → SmtTerm → Option (List SmtTerm)
  /-- the terms that hold values of their types, unless one of their conditions holds (`GHold`) -/
  known : List (List SmtTerm × TRef) := []
  /-- the predicates that have a Boolean value where the variables of the context have values of their
  types (`BoolsOk`) -/
  bools : List TypeBinding → List CVar → Expr → Bool := fun _ _ _ => false
  /-- the ways to know a refinement that applies the value (`AppsOk`) -/
  apps : AppWays := fun _ _ _ _ => []
  /-- the typing symbols of function values that hold only of those of their type, with the kinds of the
  codes that these have (`FnSymOk`) -/
  fnSym : Id → LK → Bool := fun _ _ => false

/-- The conditions under which a term may not hold a value of a type, in several ways, for a term
whose value is of a type of the query, and is the lowering at a kind. The flag asks for a value of
that type, with codes that the dispatchers accept. -/
abbrev Alts := Bool → List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm)

/-- The most ways that are kept. -/
def altCap : Nat := 8

/-- The ways `l` with the fewest conditions first, as many as `altCap`: those of the structure of a value
come before those that the typings of the terms that it is part of give, which have more. -/
def capAlts (l : List (List SmtTerm)) : List (List SmtTerm) :=
  (l.mergeSort fun a b => decide (a.length ≤ b.length)).take altCap

theorem mem_capAlts {l : List (List SmtTerm)} {G : List SmtTerm} (h : G ∈ capAlts l) : G ∈ l :=
  List.mem_mergeSort.mp (List.mem_of_mem_take h)

/-- The variable `x` occurs in the types of the parameters. -/
def occursP (x : Id) (ps : List Param) : Bool :=
  ps.any fun | .Param _ T => (fvT T).contains x

/-- The conditions of the values of the parameters `ps`, of the kinds `ks` and of the types `As` of
the query, whose terms are `sel j`, `sel (j + 1)`, …: each in the scope of those before it that it
mentions. -/
def fieldAlts (rec : Alts) (full : Bool) (sel : Nat → SmtTerm) (tenv : List TypeBinding) :
    List CVar → Nat → List LK → List Param → List Ty → List (List SmtTerm)
  | _, _, [], [], [] => [[]]
  | ctx, j, k :: ks, .Param x T :: ps, A :: As =>
    let dep := occursP x ps
    let rest := fieldAlts rec full sel tenv
      (if dep then ⟨x, k, T, A, sel j⟩ :: ctx else ctx) (j + 1) ks ps As
    capAlts ((rec (full || dep) tenv ctx (sel j) k T A).flatMap fun G => rest.map (G ++ ·))
  | _, _, _, _, _ => []

/-- The condition that `z` is not of the constructor `(s, dd, i)`, or none where it is an
application of it; nothing where it is one of another. -/
def ctorCond (z : SmtTerm) (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) :
    Option (List SmtTerm) :=
  match spineC z with
  | some (h, _) => if h = (s, dd, i) then some [] else none
  | none => some [.not (.Apply (.DtTester s dd i) z)]

/-- How many selections `z` is under. -/
def selDepth : SmtTerm → Nat
  | .Apply (.DtSel _ _ _ _) t => selDepth t + 1
  | _ => 0

/-- The conditions of a value of the sort `sI` of the input at the type arguments `args`, for each
constructor of the datatype `n` of the query, but for terms under more than two selections, which
would not end. `F` gives those of its fields and of the invariant, from the function of the latter,
the constructor, the terms of the fields, the type parameters of the sort, and the kinds and the types
of the fields. -/
def adtWays (c : BuildSig)
    (F : Option Id → Id → (Nat → SmtTerm) → List Id → List LK → List Param → List Ty →
      List (List SmtTerm))
    (tenv : List TypeBinding) (z : SmtTerm)
    (k : LK) (sI : Id) (args : List Ty) (n : Id) (lim : Nat := 2) : List (List SmtTerm) :=
  match findData c.data n, lookup_sort c.sorts sI with
  | some d, .Ok (.Sort _ tparams inv _) => if lim < selDepth z then [] else (List.range d.ctors.length).flatMap fun i =>
    match d.ctors[i]?, ctorCond z (nm d.name) d.decl i with
    | some (c', fs'), some cond =>
      match c.ctors.find? fun
        | .Constructor cn s _ =>
          c.names cn (erase_all (Intended.resolveA tenv args)) == some c' && s == sI with
      | some (.Constructor cn _ _) => match lookup_ctor c.ctors cn with
        | .Ok (.Constructor _ s1 fields) =>
          match fieldKinds c.names k cn (erase_all (Intended.resolveA tenv args)) fs'.length with
          | some ks => if s1 = sI ∧ c.names cn (erase_all (Intended.resolveA tenv args)) = some c' then
              (F inv cn (fieldT (nm d.name) d.decl i z) tparams ks fields
                (fs'.map Prod.snd)).map (cond ++ ·)
            else []
          | none => []
        | _ => []
      | none => []
    | _, _ => []
  | _, _ => []

/-- The negation of the predicate `p`, where it has a Boolean value. -/
def boolNeg (c : BuildSig) (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) : List SmtTerm :=
  if c.bools tenv ctx p then (c.pr tenv ctx (.Not p)).head?.toList else []

/-- The conditions under which the predicate `p` may not hold, in several ways: the predicates of
which one is true where it isn't (`negs`), or its negation. -/
def predAlts (c : BuildSig) (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) :
    List (List SmtTerm) :=
  match (negs tenv.isEmpty c.funs c.fk 32 (ctxK tenv ctx) p).bind
      (allSome fun q => ((c.pr tenv ctx q).head?.map ([·]))) with
  | some ts => [ts]
  | none => (boolNeg c tenv ctx p).map ([·])

/-- `adtWays` where the fields are of their types, and where the invariant holds of them
(`invExpr`), at the types of the fields where the function of the latter has type parameters of other
names (`paramsAt`). -/
def adtAlts (c : BuildSig) (rec : Alts) (full : Bool) (tenv : List TypeBinding) (z : SmtTerm)
    (k : LK) (sI : Id) (args : List Ty) (n : Id) (lim : Nat := 2) : List (List SmtTerm) :=
  adtWays c (fun inv cn sel tparams ks ps As => match inv with
    | none => fieldAlts rec full sel (bind_types tparams args tenv) [] 0 ks ps As
    | some f => match invExpr c.funs f cn ps with
      | some (tparams', p) =>
        match if tparams = tparams' then some ps else
            paramsAt (bind_types tparams args tenv) (bind_types tparams' args tenv) ps with
        | some ps' =>
          ((predAlts c (bind_types tparams' args tenv) (fieldCtx sel [] 0 ks ps' As) p).flatMap fun ts =>
            (fieldAlts rec true sel (bind_types tparams args tenv) [] 0 ks ps As).map (· ++ ts)) |> capAlts
        | none => []
      | none => []) tenv z k sI args n lim

/-- The conditions that a typing symbol of the type `T`, of a kind and of a type that `kOk` accepts, does
not hold of `z`, of one symbol at most. The symbol of a type of function values other than its own erasure
also holds of function values whose typing isn't determined (`Inox.Joined.OpenAt`). -/
def symsFor (kOk : LK → Ty → Bool) (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (T A : Ty) :
    List (List SmtTerm) :=
  (c.tys.filterMap fun (g, _) =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k', T'), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B A && kOk k' T' && sameClosed tenv T T' &&
            (!Inox.Joined.isFnTy T' || tyEq 100 (erase T') T') then
          some [.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)]
        else none
      | _ => none
    | _, _ => none).take 1

/-- The typing symbols of the type `T'` and of the kind `k'` say of a term of the type `A` of the query that it
holds the lowering, at the kind `k`, of a value of the type, which is of the type `A` where `full` asks for it. -/
def holdsKind (c : BuildSig) (full : Bool) (k : LK) (A : Ty) (k' : LK) (T' : Ty) : Bool :=
  k'.noFn && if full then symTy c.cmp c.up false T' k' k A else kindLe k' k

/-- `holdsKind` for the elements of sets, at the kind `e`. -/
def holdsElemKind (c : BuildSig) (full : Bool) (U A : Ty) (e : LK) (k' : LK) (T' : Ty) : Bool :=
  setSymKind full U A e k' || full && match k', T' with
    | .mset _ e', .SetType U' => e'.noFn && symTy c.cmp c.up false U' e' e A
    | _, _ => false

theorem holdsElemKind_noFn {c : BuildSig} {full : Bool} {U A : Ty} {e k' : LK} {T' : Ty}
    (h : holdsElemKind c full U A e k' T' = true) : k'.noFn = true := by
  simp only [holdsElemKind, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · exact setSymKind_noFn h
  · split at h
    · simp only [Bool.and_eq_true] at h; simpa only [LK.noFn] using h.1
    · cases h

/-- The condition that a typing symbol of the function values of the type `T` that holds of no others
(`BuildSig.fnSym`) does not hold of `z`. -/
def fnSyms (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (k : LK) (T A : Ty) :
    List (List SmtTerm) :=
  (c.tys.filterMap fun (g, _) =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, _, T'), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B A && tyBeq A .IntegerType && c.fnSym g k && sameClosed tenv T T' then
          some [.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)]
        else none
      | _ => none
    | _, _ => none).take 1

/-- The condition that a typing symbol of the type `T`, of a kind that `holdsKind` accepts, does not hold
of `z`. -/
def symAlts (c : BuildSig) (full : Bool) (tenv : List TypeBinding) (z : SmtTerm) (k : LK) (T A : Ty) :
    List (List SmtTerm) := symsFor (holdsKind c full k A) c tenv z T A ++ fnSyms c tenv z k T A

/-- The conditions under which `z` may not be a term of `known` that holds a value of the type `T`,
of a kind whose lowerings are of the kind `k`. -/
def knownAlts (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (k : LK) (T A : Ty) :
    List (List SmtTerm) :=
  (c.known.filterMap fun (G, r) =>
    if r.z = z ∧ (tyBeq r.A A && kindLe r.k k && sameIn tenv r.tenv T r.T) = true then
      some G else none).take 2

/-- Whether two terms may be equal, by the names and the indices in them to the depth `n`, without a look
at their types. -/
def maySame : Nat → SmtTerm → SmtTerm → Bool
  | n + 1, .Apply f x, .Apply g y => maySame n x y && maySame n f g
  | _ + 1, .UConst s _, .UConst s' _ => decide (s = s')
  | _ + 1, .DtSel _ _ i j, .DtSel _ _ i' j' => decide (i = i') && decide (j = j')
  | _ + 1, .DtCons _ _ i, .DtCons _ _ i' => decide (i = i')
  | _ + 1, .Apply _ _, .UConst _ _ => false
  | _ + 1, .UConst _ _, .Apply _ _ => false
  | _, _, _ => true

theorem maySame_self (n : Nat) (t : SmtTerm) : maySame n t t = true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [maySame, ih]

/-- `knownAlts`, which looks at the types in two terms only when their names agree. -/
def knownAltsFast (c : BuildSig) (tenv : List TypeBinding) (z : SmtTerm) (k : LK) (T A : Ty) :
    List (List SmtTerm) :=
  (c.known.filterMap fun (G, r) =>
    if maySame 12 r.z z && (tyBeq r.A A && kindLe r.k k && sameIn tenv r.tenv T r.T) then
      if r.z = z then some G else none
    else none).take 2

@[csimp] theorem knownAlts_eq_fast : @knownAlts = @knownAltsFast := by
  funext c tenv z k T A
  unfold knownAlts knownAltsFast
  congr 1
  congr 1
  funext ⟨G, r⟩
  by_cases h : r.z = z
  · subst h; simp only [maySame_self, Bool.true_and, true_and, ite_true]
  · simp only [h, false_and, ite_false, ite_self]

/-- The condition that a typing symbol of the sets of `U` does not hold of the set `z` of values of the
type `A`, for elements of the kind `e`. -/
def setSyms (c : BuildSig) (full : Bool) (tenv : List TypeBinding) (e : LK) (U A : Ty) (z : SmtTerm) :
    List (List SmtTerm) :=
  if decide (__smtx_typeof z = trT c.data (.SetType A)) then
    symsFor (holdsElemKind c full U A e) c tenv z (.SetType U) (.SetType A)
  else []

/-- Each way of `L1` with each of `L2`. -/
def bothAlts (L1 L2 : List (List SmtTerm)) : List (List SmtTerm) :=
  capAlts (L1.flatMap fun G => L2.map (G ++ ·))

/-- The conditions of a set by its parts, from those `one` of its elements and those `sym` of the
sets that it is made of. -/
def partAlts (T : SmtType) (one sym : SmtTerm → List (List SmtTerm)) :
    SmtTerm → List (List SmtTerm)
  | .set_empty T' => if T' = T then [[]] else []
  | .set_singleton a => one a
  | .set_union a b =>
    if __smtx_typeof a = .Set T ∧ __smtx_typeof b = .Set T then
      bothAlts (sym a ++ partAlts T one sym a) (sym b ++ partAlts T one sym b)
    else []
  | _ => []

/-- The conditions under which the set `z` may not be, at the kind `k`, one of elements of the type
`U`: by its parts, that it is not empty, and those of the element that Logos chooses of it and of the
others. -/
def setAlts (c : BuildSig) (rec : Alts) (full : Bool) (tenv : List TypeBinding) (ctx : List CVar)
    (z : SmtTerm) (k : LK) (U A : Ty) : List (List SmtTerm) :=
  match setKind k with
  | some e0 =>
    let e := elemKind A e0
    if c.cmp tenv U then
      let T := trT c.data A
      let one := fun a =>
        if decide (__smtx_typeof a = T) then rec full tenv ctx a e U A else []
      let sym := setSyms c full tenv e U A
      let ch := SmtTerm.map_diff z (.set_empty T)
      partAlts T one sym z ++ [[.not (.eq z (.set_empty T))]] ++
        bothAlts (sym (.set_minus z (.set_singleton ch))) (one ch)
    else []
  | none => []

/-- The argument of a constant map of keys of the type `A` and values of the type `B` of the query, which
is a call of a function of `consts`. -/
def constArg (D : List Data) (S : List Sig) (consts : Id → Option (Ty × Ty)) (A B : Ty) :
    SmtTerm → Option SmtTerm
  | .Apply (.UConst n T) a =>
    match S.find? fun s => decide (nm s.name = n ∧ (s.toDef D).ty = T) with
    | some s => match s.params.map Prod.snd, consts s.name with
      | [V], some (K, _) => if !s.prop && tyBeq V B && tyBeq K A then some a else none
      | _, _ => none
    | none => none
  | _ => none

/-- The conditions of a map by its parts, from those of its keys, of its values and of the maps that it
is made of, where `cst` gives the arguments of constant maps. -/
def mapPartAlts (key val sym : SmtTerm → List (List SmtTerm)) (cst : SmtTerm → Option SmtTerm) :
    SmtTerm → List (List SmtTerm)
  | .store m a v => bothAlts (sym m ++ mapPartAlts key val sym cst m) (bothAlts (key a) (val v))
  | z => match cst z with
    | some a => val a
    | none => []

/-- The conditions of `alts` for a term, under those of its value. -/
def withVals (c : BuildSig) (A : Ty) (z : SmtTerm) (alts : List (List SmtTerm)) :
    List (List SmtTerm) :=
  match c.vals A z with
  | some V => alts.map (V ++ ·)
  | none => []

/-- The conditions under which the map `z` may not be, at the kind `k`, one of keys of the type `U` and
values of the type `W`: those of the keys and the values that it is made of. A constant map has no
keys, which may be of any type. -/
def mapAlts (c : BuildSig) (rec : Alts) (full : Bool) (tenv : List TypeBinding) (ctx : List CVar)
    (z : SmtTerm) (k : LK) (U W A B : Ty) : List (List SmtTerm) :=
  match mapKinds k with
  | some (a0, b) => if !c.key.tag (mapTag k) A || tabAtB (mapTag k) a0 then [] else
    let a := elemKind A a0
    let one := fun k T A y => withVals c A y (rec full tenv ctx y k T A)
    if c.key tenv U a then
      mapPartAlts (one a U A) (one b W B)
        (fun m => if full then [] else withVals c (.MapType A B) m
          (symsFor (fun k _ => mapSymKind a b k) c tenv m (.MapType U W) (.MapType A B)))
        (constArg c.data c.sigs c.consts A B) z
    else match constArg c.data c.sigs c.consts A B z with
      | some v => one b W B v
      | none => []
  | none => []

/-- One step of `build`, without the typing symbols of `T` itself. -/
def buildStepAt (c : BuildSig) (rec : Alts) (lim : Nat) : Alts := fun full tenv ctx z k T A =>
  match T, A with
  | .IntegerType, .IntegerType => if Sub .int k then [[]] else []
  | .BooleanType, .BooleanType => if Sub .bool k then [[]] else []
  | .BVType s w, .BVType s' w' =>
    if s = s' ∧ w = w' ∧ Sub (.bv s w) k = true then [[]] else leafAlts c.data z k T A
  | .RefinementType y U p, A =>
    (predAlts c tenv (⟨y, k, U, A, z⟩ :: ctx) p).flatMap fun ts => (rec true tenv ctx z k U A).map (· ++ ts)
  | .TypeParameter x, A => match lookup_type tenv x with
    | some (.TypeBinding _ U uenv) => rec full uenv [] z k U A
    | none => leafAlts c.data z k T A
  | .TupleType Ts, .TupleType As => match trT c.data (.TupleType As), tupKinds k As.length with
    | .Datatype s dd, some ks =>
      if Ts.all fun T => !(fvT T).contains "" then
        fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 ks (Ts.map (.Param "")) As
      else []
    | _, _ => []
  | .SigmaType ps U, .TupleType As => match trT c.data (.TupleType As), tupKinds k As.length with
    | .Datatype s dd, some ks =>
      fieldAlts rec full (fieldT s dd 0 z) tenv ctx 0 ks (ps ++ [.Param "" U]) As
    | _, _ => []
  | .ADTType sI args, .ADTType n [] => adtAlts c rec full tenv z k sI args n lim
  | .SetType U, .SetType A => setAlts c rec full tenv ctx z k U A
  | .MapType U W, .MapType A B => mapAlts c rec full tenv ctx z k U W A B
  | _, _ => leafAlts c.data z k T A

/-- `buildStepAt` of the terms under at most two selections. -/
@[reducible] def buildStep (c : BuildSig) (rec : Alts) : Alts := buildStepAt c rec 2

/-- The conditions under which `z`, a value of the type `A` of the query, may not hold a value of
the type `T` of the input that it is the lowering of at the kind `k`, where the variables of `ctx` have the values of their terms, to the
depth `n`: in several ways, each with a condition that holds then. -/
def build (c : BuildSig) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ _ => []
  | n + 1 => fun full tenv ctx z k T A =>
    knownAlts c tenv z k T A ++ (symAlts c full tenv z k T A ++
      buildStep c (build c n) full tenv ctx z k T A)

/-- The conditions under which `z` may not hold a value of the type `B` of the query: those of `vals`,
or those of the terms of `known`. -/
def atAlts (c : BuildSig) (z : SmtTerm) (B : Ty) : List (List SmtTerm) :=
  match c.vals B z with
  | some V => [V]
  | none =>
    (c.known.filterMap fun (G, r) => if r.z = z ∧ tyBeq r.A B = true then some G else none).take 2

/-- The clauses that conclude that the terms `ks` are of the type `T` of the typing symbol `g`, of the
kind `k`, where the variables that `T` mentions have the values of the terms of `ctx`, each from
the conditions that `alts` gives. A condition on literals that never holds is left out: the clause for
`1` and the integers above zero is its typing, without `(not (> 1 0))`. -/
def symClauses (c : BuildSig) (alts : Alts) (ks : List SmtTerm) (g : Id) (k : LK) (T : Ty)
    (ctx : List CVar) : List SmtTerm :=
  match c.sigs.find? (fun s => s.name == g) with
  | some s => match s.params.map Prod.snd with
    | [B] =>
      if !s.prop && c.allC T && (c.typed T).all (tyBeq · B) then
        ks.flatMap fun z =>
          -- (a way under the condition that the call itself doesn't hold concludes nothing, and would take
          -- the place of others)
          (bothAlts ((atAlts c z B).filter
              (!·.contains (.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z))))
            ((alts (c.typed T).isSome [] ctx z k T B).filter
              (!·.contains (.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z))))).filterMap fun L =>
            let t := orAll (L.filter (!refuted ·)) (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
            if __smtx_typeof t = .Bool then some t else none
      else []
    | _ => []
  | none => []

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols
(`symClauses`), which mention no variable. -/
def altsClauses (c : BuildSig) (alts : Alts) (ks : List SmtTerm) : List SmtTerm :=
  (c.tys.map (·.1)).eraseDups.flatMap fun g =>
    match c.tys.find? (·.1 == g) with
    | some (_, k, T) => symClauses c alts ks g k T []
    | none => []

/-! ## They are sound -/


theorem lookup_filter_ne {x y : Id} (h : y ≠ x) : ∀ l : List (Id × SK),
    (l.filter fun p => !decide (p.1 = x)).lookup y = l.lookup y
  | [] => rfl
  | (z, k) :: l => by
    by_cases hz : z = x
    · subst hz
      simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.lookup_cons, beq_false_of_ne h]
      exact lookup_filter_ne h l
    · simp only [List.filter_cons, hz, decide_false, Bool.not_false, ↓reduceIte, List.lookup_cons]
      rw [lookup_filter_ne h l]

theorem lookup_filter_self {x : Id} : ∀ l : List (Id × SK),
    (l.filter fun p => !decide (p.1 = x)).lookup x = none
  | [] => rfl
  | (z, k) :: l => by
    by_cases hz : z = x
    · simp only [List.filter_cons, hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact lookup_filter_self l
    · simp only [List.filter_cons, hz, decide_false, Bool.not_false, ↓reduceIte, List.lookup_cons,
        beq_false_of_ne (Ne.symm hz)]
      exact lookup_filter_self l

theorem occursP_false {x y : Id} {T : Ty} {ps : List Param} (h : occursP x ps = false)
    (hp : Param.Param y T ∈ ps) : x ∉ fvT T := by
  intro hx
  have : occursP x ps = true := List.any_eq_true.mpr ⟨_, hp, by simpa using hx⟩
  rw [h] at this; cases this

section Sound
variable [FunTyping] [FunCodes] {c : BuildSig} {O : Oracle}
  {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {C : Codes}
  {CT : DCodes} {M : SmtModel}

/-- The value of `z` is one of the type `A` of the query. -/
def AtTy (D : List Data) (M : SmtModel) (z : SmtTerm) (A : Ty) : Prop :=
  ∃ w, HasV D w A ∧ __smtx_model_eval M z = trV D w

/-- One of the conditions of a term and a type holds, or its value is that of a value of the type. -/
def ValsOk (D : List Data) (M : SmtModel) (vals : Ty → SmtTerm → Option (List SmtTerm)) : Prop :=
  ∀ A z L, vals A z = some L → (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ AtTy D M z A

/-- The lowering reads the values of the constructors that `K` names as they are: they aren't
quotients. -/
def OwnNames (K : Id → List Ty → Option Id) (C : Codes) : Prop :=
  ∀ c tps c', K c tps = some c' → ∀ vs, C.rep c tps vs = vs

theorem ownNames_plain {K : CMap} {C : Codes} (h : C.Plain) : OwnNames K C :=
  fun _ _ _ _ _ => by rw [h]

/-- `z` holds the lowering at the kind `k` of a value of the type `T` of the input, which is of the
type `A` of the query, with codes that the dispatchers accept, where `full` says so. -/
def Got (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (full : Bool) (E : Env) (z : SmtTerm) (k : LK) (T A : Ty) : Prop :=
  ∃ v w, __smtx_model_eval M z = trV D w ∧ (full = true → HasV D w A ∧ VK K C k v w CT) ∧
    O.has_type P E v T = true ∧ VK K C k v w

/-- The predicates that `bools` accepts have a Boolean value, where the variables of the context have
values of their types. -/
def BoolsOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (bools : List TypeBinding → List CVar → Expr → Bool) : Prop :=
  ∀ tenv ctx bs p, bools tenv ctx p = true → CtxOk D O P K C CT M tenv ctx bs →
    ∃ b, Evs O P (.Env tenv bs) p (.BoolV b)

theorem withVals_ok {c : BuildSig} (hvals : ValsOk c.data M c.vals) {A : Ty} {z : SmtTerm}
    {alts : List (List SmtTerm)} {p : Prop}
    (h : AtTy c.data M z A → ∀ L ∈ alts, (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ p) :
    ∀ L ∈ withVals c A z alts,
      (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ AtTy c.data M z A ∧ p := by
  intro L hL
  unfold withVals at hL
  split at hL
  swap
  · cases hL
  next V hV =>
  obtain ⟨L1, h1, rfl⟩ := List.mem_map.mp hL
  rcases hvals _ _ _ hV with ⟨g, hg, h2⟩ | hz
  · exact .inl ⟨g, List.mem_append_left _ hg, h2⟩
  · rcases h hz L1 h1 with ⟨g, hg, h2⟩ | h
    · exact .inl ⟨g, List.mem_append_right _ hg, h2⟩
    · exact .inr ⟨hz, h⟩

/-- One of the conditions holds, or the term holds a value of the type. -/
def RecOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (rec : Alts) : Prop :=
  ∀ full tenv ctx bs z k T A G, CtxOk D O P K C CT M tenv ctx bs → AtTy D M z A →
    G ∈ rec full tenv ctx z k T A →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Got D O P K C CT M full (.Env tenv bs) z k T A

/-- The components of a tuple of the query, as terms, have their values. -/
theorem tuple_fields {D : List Data} (hD : DataOk D) {z : SmtTerm} {ws : List Value}
    {As : List Ty} {s : native_String} {dd : SmtDatatypeDecl}
    (he : __smtx_model_eval M z = trV D (.TupleV ws)) (hA : HasV D (.TupleV ws) (.TupleType As))
    (hT : trT D (.TupleType As) = .Datatype s dd) (i : Nat) (w : Value) (hi : ws[i]? = some w) :
    __smtx_model_eval M (fieldT s dd 0 z (0 + i)) = trV D w := by
  obtain ⟨_, he', hvs⟩ := hasV_tuple hA
  cases he'
  obtain ⟨-, d, hf, -, -, hT'⟩ := fragTy_tuple (hasV_fragTy hA)
  have hT2 := hT
  rw [hT'] at hT2
  cases hT2
  rw [Nat.zero_add]
  exact fieldT_eval (by rw [he, trV_tuple hD hf hvs]) (by simp [hi]) (eval_tupSel hD he hA hT hi)

/-- A construction of fields that are lowered at the kinds of `fieldKinds` is so at the kind. -/
theorem vk_of_fieldKinds {K : CMap} {CT : DCodes} {k : LK} {cn c' : Id} {θ : List Ty} {n : Nat}
    {ks : List LK} (hk : fieldKinds K k cn θ n = some ks) (hc : K cn θ = some c') {vs ws : List Value}
    {tps tps' : List Ty} (h : VKs K C ks (C.rep cn tps vs) ws CT) :
    VK K C k (.ADTV cn tps vs) (.ADTV c' tps' ws) CT := by
  unfold fieldKinds at hk
  split at hk
  · split at hk
    · next hN =>
      split at hk <;> cases hk
      next hs =>
        subst hs
        exact vk_data.mpr (.mk hc hN (vks_rels.mp h))
    · cases hk
  · split at hk <;> cases hk
    exact vk_any.mpr (.adt hc (vks_rep_any h))
  · cases hk

theorem bothAlts_mem {L1 L2 : List (List SmtTerm)} {G : List SmtTerm} (h : G ∈ bothAlts L1 L2) :
    ∃ G1 ∈ L1, ∃ G2 ∈ L2, G = G1 ++ G2 := by
  obtain ⟨G1, h1, h⟩ := List.mem_flatMap.mp (mem_capAlts h)
  obtain ⟨G2, h2, rfl⟩ := List.mem_map.mp h
  exact ⟨G1, h1, G2, h2, rfl⟩

open Classical in
/-- The clauses of conditions that are sound hold in the models where the typing symbol is that of its
type, in an environment that gives its variables the values of the terms of the context. -/
theorem symClauses_sound (hty : LogosTyping) (hwf : model_wf M)
    (hvals : ValsOk c.data M c.vals) {alts : Alts} (halts : RecOk c.data O P c.names C CT M alts)
    (hknown : GHold c.data O P c.names C CT M c.known)
    {Pq : Program} {G : Graph} {CF : Ty → Codes} {opn : Inox.Joined.Mng} {g : Id} {k : LK} {T : Ty}
    {ctx : List CVar} {bs E : List Binding}
    (hG : G g = some (typingGB opn c.data O P c.names (CF T) (.Env [] E) k T))
    (hctx : CtxOk c.data O P c.names C CT M [] ctx bs)
    (hE : ∀ v, O.has_type P (.Env [] bs) v T = O.has_type P (.Env [] E) v T)
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hopn : ∀ A, opn.ty = some A → c.typed T = some A ∧ opn.ct = CT)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (ks : List SmtTerm) :
    ∀ t ∈ symClauses c alts ks g k T ctx, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  unfold symClauses at ht
  split at ht
  swap
  · cases ht
  next s hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hprop, hall⟩, hsym⟩ := hok
  obtain ⟨z, -, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨L, hL, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hb =>
  cases ht
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  refine orAll_true hty hwf hb (Or.imp_left holds_not_refuted ?_)
  obtain ⟨G1, hG1, G2, hG2, rfl⟩ := bothAlts_mem hL
  replace hG1 := List.mem_of_mem_filter hG1
  replace hG2 := List.mem_of_mem_filter hG2
  have hat : (∃ g ∈ G1, __smtx_model_eval M g = .Boolean true) ∨ AtTy c.data M z B := by
    unfold atAlts at hG1
    split at hG1
    · next V hV =>
      rw [List.mem_singleton.mp hG1]
      exact hvals _ _ _ hV
    · obtain ⟨⟨G, r⟩, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG1)
      simp only at h
      split at h
      · next hc =>
        cases h
        refine (hknown _ _ hr).imp_right fun ⟨_, _, _, w, he, hw, _⟩ => ⟨w, ?_, hc.1 ▸ he⟩
        exact tyBeq_eq _ _ hc.2 ▸ hw
      · cases h
  rcases hat with ⟨g, hg, h⟩ | hat
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  obtain ⟨w, hw, he⟩ := hat
  rcases halts _ [] ctx bs z k T B G2 hctx ⟨w, hw, he⟩ hG2 with
    ⟨g, hg, h⟩ | ⟨v, w', he', hfl, hT', hVK⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  refine .inr ?_
  rw [hE] at hT'
  have hGg := hG
  rw [← hname, hallC T hall] at hGg
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    unfold typingGB
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_true
      (show ∃ v', trV c.data v' = trV c.data w ∧ opn.Holds O _ c.names C (.Env [] E) k T v' ∧
          TyKept c.names c.data k opn.ty (opn.HoldsC O _ c.names C (.Env [] E) k T) w
        from ⟨w', he'.symm.trans he, .inl (typingAt_of ⟨v, hT', hVK⟩), fun A hA _ _ _ _ _ => by
          obtain ⟨h1, hct⟩ := hopn A hA
          rw [h1, Option.all_some] at hsym
          obtain rfl := tyBeq_eq _ _ hsym
          obtain ⟨hw', hvc⟩ := hfl (by rw [h1]; rfl)
          exact ⟨w', by rw [trV_retype hw]; exact he'.symm.trans he,
            holdsC_of ⟨k, like_refl k, v, hT', hct ▸ hvc⟩, hw'⟩⟩))
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
      = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

/-- The clauses of conditions that are sound hold in the models where the typing symbols of the query
are those of its types. -/
theorem altsClauses_sound (hty : LogosTyping) (hwf : model_wf M)
    (hvals : ValsOk c.data M c.vals) {alts : Alts} (halts : RecOk c.data O P c.names C CT M alts)
    (hknown : GHold c.data O P c.names C CT M c.known)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hopn : ∀ g g0 k T A, c.tys.find? (·.1 == g) = some (g0, k, T) → (opn g).ty = some A →
      c.typed T = some A ∧ (opn g).ct = CT)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (ks : List SmtTerm) :
    ∀ t ∈ altsClauses c alts ks, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  · next g1 k T hf =>
    exact symClauses_sound hty hwf hvals halts hknown (hG _ _ _ _ hf) (ctx := []) (bs := [])
      trivial (fun _ => rfl) hallC (fun A => hopn _ _ _ _ A hf) hcalls ks t ht
  · cases ht

section
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

theorem tyK_has {P : Program} {v : Value} : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : SK}
    {bs : List Binding}, tyK n tenv T = some k → O.has_type P (.Env tenv bs) v T = true → k.has v := by
  intro n
  induction n with
  | zero =>
    intro tenv T k bs h hv
    cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h <;> subst h
    all_goals
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩
  | succ n ih =>
    intro tenv T k bs h hv
    cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h
    case RefinementType x U p => exact ih h ((has_type_ref hO hTW).mp hv).1
    case TypeParameter x =>
      split at h
      · next hl => exact ih h ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp hv)
      · cases h
    all_goals
      subst h
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩

omit hO hTW in
theorem tyK_prim : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : SK}, tyK n tenv T = some k →
    k.prim = true := by
  intro n
  induction n with
  | zero => intro tenv T k h; cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  | succ n ih =>
    intro tenv T k h
    cases T <;> simp only [tyK, Option.some.injEq, reduceCtorEq] at h
    case RefinementType => exact ih h
    case TypeParameter => split at h; exacts [ih h, by cases h]
    all_goals subst h; rfl

theorem tyKTs_has {P : Program} {n : Nat} {tenv : List TypeBinding} {bs : List Binding}
    (ih : ∀ {T : Ty} {k : SK} {v : Value}, tyKT n tenv T = some k →
      O.has_type P (.Env tenv bs) v T = true → k.has v) :
    ∀ {Ts : List Ty} {k : SK} {vs : List Value}, tyKTs n tenv Ts = some k →
      List.Forall₂ (fun v T => O.has_type P (.Env tenv bs) v T = true) vs Ts → k.has (.TupleV vs)
  | [], _, _, h, .nil => by rw [tyKTs] at h; cases h; rfl
  | T :: Ts, _, _, h, .cons hv hvs => by
    unfold tyKTs at h
    split at h
    · next h1 h2 => cases h; exact ⟨_, _, rfl, ih h1 hv, tyKTs_has ih h2 hvs⟩
    · cases h

theorem tyKT_has {P : Program} : ∀ {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : SK}
    {bs : List Binding} {v : Value}, tyKT n tenv T = some k → O.has_type P (.Env tenv bs) v T = true →
      k.has v := by
  intro n
  induction n with
  | zero =>
    intro tenv T k bs v h hv
    cases T <;> simp only [tyKT, Option.some.injEq, reduceCtorEq] at h <;> subst h
    all_goals
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩
  | succ n ih =>
    intro tenv T k bs v h hv
    cases T <;> simp only [tyKT, Option.some.injEq, reduceCtorEq] at h
    case RefinementType x U p => exact ih h ((has_type_ref hO hTW).mp hv).1
    case TupleType Ts =>
      obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
      exact tyKTs_has hO hTW (fun h => ih h) h hvs
    case TypeParameter x =>
      split at h
      · next hl => exact ih h ((has_type_tparam_bound hO hTW (env := .Env _ _) hl).mp hv)
      · cases h
    all_goals
      subst h
      have := (has_type_prim hO hTW (by simp)).mp hv
      cases v <;> simp [prim_has_type] at this
      exact ⟨_, rfl⟩

/-- The variables of a context have values of their kinds. -/
theorem ctxK_ok {D : List Data} {P : Program} {K : CMap} {tenv : List TypeBinding} :
    ∀ {ctx : List CVar} {bs : List Binding}, CtxOk D O P K C CT M tenv ctx bs →
      EnvK (ctxK tenv ctx) (.Env tenv bs)
  | [], [], _ => fun x k h => by simp [ctxK] at h
  | [], _ :: _, h | _ :: _, [], h => by simp [CtxOk] at h
  | u :: ctx, .Binding x v :: bs, ⟨hx, ⟨_, _, _, hT, _⟩, hr⟩ => by
    subst hx
    have ih := ctxK_ok hr
    unfold ctxK
    split
    · next k hk => exact envK_bind ih (tyKT_has hO hTW hk hT.1)
    · intro y k hy
      by_cases hyx : y = u.x
      · subst hyx; rw [lookup_filter_self] at hy; cases hy
      · rw [lookup_filter_ne hyx] at hy
        simpa [env_vars, lookup_var, hyx] using ih y k hy


/-- The conditions of the values of parameters: one holds, or the values are of the types of the
parameters, each where those before it are bound. -/
theorem fieldAlts_ok {D : List Data} {P : Program} {K : CMap} {rec : Alts}
    (hrec : RecOk D O P K C CT M rec) {full : Bool} {sel : Nat → SmtTerm}
    {tenv : List TypeBinding} : ∀ {ks : List LK} {ps : List Param} {As : List Ty} {ctx : List CVar}
    {bs bs' : List Binding} {j : Nat} {ws : List Value} {G : List SmtTerm},
    CtxOk D O P K C CT M tenv ctx bs →
    (∀ x T, Param.Param x T ∈ ps → ∀ z ∈ fvT T, lookup_var bs z = lookup_var bs' z) →
    List.Forall₂ (HasV D) ws As →
    (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = trV D w) →
    G ∈ fieldAlts rec full sel tenv ctx j ks ps As →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ vs ws', ParamsTyped O P (.Env tenv bs') vs ps ∧ VKs K C ks vs ws' ∧
        ws'.map (trV D) = ws.map (trV D) ∧
          (full = true → List.Forall₂ (HasV D) ws' As ∧ VKs K C ks vs ws' CT)
  | [], [], [], _, _, _, _, ws, _, _, _, hw, _, _ => by
    cases hw
    exact .inr ⟨[], [], trivial, trivial, rfl, fun _ => ⟨.nil, trivial⟩⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, hG => by simp [fieldAlts] at hG
  | k :: ks, .Param x T :: ps, A :: As, ctx, bs, bs', j, _, G, hc, hfv, .cons (a := w) (l₁ := ws) hw hws, hs, hG => by
    simp only [fieldAlts] at hG
    obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp (mem_capAlts hG)
    obtain ⟨G2, hG2, rfl⟩ := List.mem_map.mp hG
    have h0 : __smtx_model_eval M (sel j) = trV D w := hs 0 w rfl
    have hs' : ∀ i w', ws[i]? = some w' → __smtx_model_eval M (sel (j + 1 + i)) = trV D w' := by
      intro i w' hi
      have := hs (i + 1) w' (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    rcases hrec _ _ _ _ _ _ _ _ _ hc ⟨w, hw, h0⟩ hG1 with ⟨g, hg, hgt⟩ | ⟨v, w', he, hf, ht, hr⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    have ht' : O.has_type P (.Env tenv bs') v T = true := by
      rw [← has_type_agree hTW (hfv x T List.mem_cons_self)]; exact ht
    have hrest : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws', ParamsTyped O P (.Env tenv (.Binding x v :: bs')) vs ps ∧ VKs K C ks vs ws' ∧
          ws'.map (trV D) = ws.map (trV D) ∧
            (full = true → List.Forall₂ (HasV D) ws' As ∧ VKs K C ks vs ws' CT) := by
      cases hd : occursP x ps with
      | true =>
        simp only [hd, ↓reduceIte] at hG2
        refine fieldAlts_ok hrec (ctx := ⟨x, k, T, A, sel j⟩ :: ctx) (bs := .Binding x v :: bs)
          ⟨rfl, ⟨w', h0.symm ▸ he, (hf (by simp [hd])).1, ⟨ht, hr⟩, (hf (by simp [hd])).2⟩, hc⟩ (fun y U hy z hz => ?_)
          hws hs' hG2
        rw [lookup_var, lookup_var]
        split
        · rfl
        · exact hfv y U (List.mem_cons_of_mem _ hy) z hz
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hG2
        refine fieldAlts_ok hrec (bs := bs) hc (fun y U hy z hz => ?_) hws hs' hG2
        rw [lookup_var, hfv y U (List.mem_cons_of_mem _ hy) z hz]
        split
        · next hzx => exact absurd (hzx ▸ hz) (occursP_false hd hy)
        · rfl
    rcases hrest with ⟨g, hg, hgt⟩ | ⟨vs, ws', hp, hrs, hes, hfs⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    · refine .inr ⟨v :: vs, w' :: ws', ⟨ht', hp⟩, ⟨hr, hrs⟩, ?_, fun h =>
        ⟨.cons (hf (by simp [h])).1 (hfs h).1, (hf (by simp [h])).2, (hfs h).2⟩⟩
      simp only [List.map_cons, hes, ← he, h0]

/-- The values of a tuple are of the types of parameters without names. -/
theorem forall₂_of_params {P : Program} {tenv : List TypeBinding} : ∀ {Ts : List Ty}
    {bs bs' : List Binding} {vs : List Value}, (∀ T ∈ Ts, "" ∉ fvT T) →
    (∀ z, z ≠ "" → lookup_var bs z = lookup_var bs' z) →
    ParamsTyped O P (.Env tenv bs) vs (Ts.map (.Param "")) →
    List.Forall₂ (fun v t => O.has_type P (.Env tenv bs') v t = true) vs Ts
  | [], _, _, [], _, _, _ => .nil
  | [], _, _, _ :: _, _, _, h => by simp [ParamsTyped] at h
  | _ :: _, _, _, [], _, _, h => by simp [ParamsTyped] at h
  | T :: Ts, bs, bs', v :: vs, hn, ha, h => by
    simp only [List.map_cons, ParamsTyped] at h
    have hT := hn T List.mem_cons_self
    refine .cons ?_ (forall₂_of_params (fun T h => hn T (List.mem_cons_of_mem _ h))
      (fun z hz => ?_) h.2)
    · rw [← has_type_agree hTW fun z hz => ha z fun h => hT (h ▸ hz)]; exact h.1
    · rw [lookup_var]; simp [hz, ha z hz]

theorem sigmaTyped_of_params {P : Program} {U : Ty} : ∀ {ps : List Param} {E : Env}
    {vs : List Value}, ParamsTyped O P E vs (ps ++ [.Param "" U]) → SigmaTyped O P E vs ps U
  | [], E, vs, h => by
    rcases vs with _ | ⟨v, _ | _⟩ <;> simp only [List.nil_append, ParamsTyped] at h
    · exact h.1
    · exact h.2.elim
  | .Param x T :: ps, E, vs, h => by
    rcases vs with _ | ⟨v, vs⟩ <;> simp only [List.cons_append, ParamsTyped] at h
    have h2 := sigmaTyped_of_params h.2
    rcases ps with _ | ⟨⟨y, V⟩, ps⟩
    · rcases vs with _ | ⟨v2, _ | _⟩ <;> simp only [SigmaTyped] at h2 ⊢
      exact ⟨h.1, h2⟩
    · rcases vs with _ | ⟨v2, vs⟩ <;> simp only [SigmaTyped] at h2 ⊢
      exact ⟨h.1, h2⟩

/-- The conditions of the values of a sort of the input, where those of its fields say `Q` of their
values: one holds, or the term holds a construction of fields of which `Q` is true. -/
theorem adtWays_ok (hD : DataOk c.data) (hOwn : OwnNames c.names C)
    {F : Option Id → Id → (Nat → SmtTerm) → List Id → List LK → List Param → List Ty →
      List (List SmtTerm)}
    {Q : Option Id → Id → List Id → List LK → List Value → List Param → Prop} {full : Bool}
    (hF : ∀ inv cn sel tparams ks ps As ws G, List.Forall₂ (HasV c.data) ws As →
      (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (0 + i)) = trV c.data w) →
      G ∈ F inv cn sel tparams ks ps As → (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws', Q inv cn tparams ks vs ps ∧ VKs c.names C ks vs ws' ∧
          ws'.map (trV c.data) = ws.map (trV c.data) ∧
            (full = true → List.Forall₂ (HasV c.data) ws' As ∧ VKs c.names C ks vs ws' CT))
    {tenv : List TypeBinding} {z : SmtTerm} {k : LK} {sI : Id} {args : List Ty} {n : Id}
    {lim : Nat} {G : List SmtTerm} (hz : AtTy c.data M z (.ADTType n []))
    (hG0 : G ∈ adtWays c F tenv z k sI args n lim) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, __smtx_model_eval M z = trV c.data w ∧
        (full = true → HasV c.data w (.ADTType n []) ∧ VK c.names C k v w CT) ∧ VK c.names C k v w ∧
        ∃ cn vs ks m cn1 fields s0 tparams inv eq0,
          v = .ADTV cn (erase_all (O.resolve_all tenv args)) vs ∧
          lookup_ctor c.ctors cn = .Ok (.Constructor cn1 sI fields) ∧
          lookup_sort c.sorts sI = .Ok (.Sort s0 tparams inv eq0) ∧
          fieldKinds c.names k cn (erase_all (O.resolve_all tenv args)) m = some ks ∧
          Q inv cn tparams ks vs fields := by
  unfold adtWays at hG0
  split at hG0
  · next d s0 tparams inv eq0 hfd hls =>
    split at hG0
    · cases hG0
    obtain ⟨hd, hdn⟩ := findData_spec hfd
    obtain ⟨i, -, hG⟩ := List.mem_flatMap.mp hG0
    split at hG
    · next c' fs' cond hci hcond =>
      split at hG
      · next cn sn fsn hfind =>
        split at hG
        · next cn1 s1 fields hlc =>
          split at hG
          case h_2 => cases hG
          next ks hks =>
          split at hG
          · next hs1 =>
            obtain ⟨rfl, hK⟩ := hs1
            obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
            obtain ⟨w, hw, he⟩ := hz
            obtain ⟨c2, ws, d2, i2, fs2, rfl, hc2, hn2, hvs⟩ := hasV_data hw
            obtain ⟨hd2, hci2⟩ := findCtor_spec hc2
            have hdd : d2 = d := data_eq_of_name hD.nodup hd2 hd (hn2.trans hdn.symm)
            subst hdd
            have hval : __smtx_model_eval M z =
                applyVs (.DtCons (nm d2.name) d2.decl i2) (ws.map (trV c.data)) := by
              rw [he]; simp only [trV, hc2, trVs_eq]
            by_cases hi : i2 = i
            · subst hi
              rw [hci] at hci2
              cases hci2
              have htst : __smtx_model_eval_dt_tester (nm d2.name) d2.decl i2
                  (trV c.data (.ADTV c' [] ws)) = .Boolean true := by
                rw [← he, hval]
                simp [__smtx_model_eval_dt_tester, head_applyVs, __smtx_apply_head_value,
                  native_veq]
              have hsel : ∀ j w, ws[j]? = some w → __smtx_model_eval M
                  (fieldT (nm d2.name) d2.decl i2 z (0 + j)) = trV c.data w := by
                intro j w hj
                rw [Nat.zero_add]
                have hlt : j < fs'.length := by
                  have := (List.getElem?_eq_some_iff.mp hj).1
                  have := hvs.length_eq
                  simp only [List.length_map] at this
                  omega
                obtain ⟨v1, hv1, hse⟩ := (eval_sel_of_tester (M := M) (j := j) hD hd hc2 hvs
                  htst).2.2 _ _ (List.getElem?_eq_getElem hlt)
                rw [hj] at hv1
                cases hv1
                refine fieldT_eval hval (by simp [hj]) ?_
                simp only [__smtx_model_eval, he]
                exact hse
              rcases hF _ _ _ _ _ _ _ _ _ hvs hsel hG1 with
                ⟨g, hg, hgt⟩ | ⟨vs, ws', hp, hrs, hes, hfs⟩
              · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
              · rw [← Intended.soundRest_resolve_all_eq hO.toSoundRest] at hK hks
                refine .inr ⟨.ADTV cn (erase_all (O.resolve_all tenv args)) vs, .ADTV c' [] ws',
                  ?_, fun h => ⟨?_, vk_of_fieldKinds hks hK (by rw [hOwn _ _ _ hK]; exact (hfs h).2)⟩,
                  vk_of_fieldKinds hks hK (by rw [hOwn _ _ _ hK]; exact hrs),
                  cn, vs, ks, _, cn1, fields, s0, tparams, inv, eq0, rfl, hlc, hls, hks, hp⟩
                · rw [he]; simp only [trV, hc2, trVs_eq, hes]
                · rw [← hn2]; exact hasV_adt hc2 (hfs h).1
            · left
              unfold ctorCond at hcond
              split at hcond
              · next h as hsp =>
                split at hcond
                · next hh =>
                  subst hh
                  exfalso
                  rcases spineC_eval M z hsp with h | h
                  · rw [hval] at h
                    rcases List.eq_nil_or_concat (ws.map (trV c.data)) with h0 | ⟨l, x, h0⟩ <;>
                      rw [h0] at h
                    · cases h
                    · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
                  · rw [hval] at h
                    have := (applyVs_cons_inj h).1
                    simp only [Prod.mk.injEq, true_and] at this
                    exact hi this
                · cases hcond
              · cases hcond
                refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
                simp only [__smtx_model_eval, hval, __smtx_model_eval_dt_tester, head_applyVs,
                  __smtx_apply_head_value, native_veq]
                simp [__smtx_model_eval_not, native_not, hi]
          · cases hG
        · cases hG
      · cases hG
    · cases hG
  · cases hG0

omit hO hTW in
/-- The negation that `boolNeg` gives of a predicate holds, or the predicate does. -/
theorem boolNeg_ok {P : Program} (hpr : PredEvalOk noGraph c.data O P c.names C CT M c.pr)
    (hbl : BoolsOk c.data O P c.names C CT M c.bools) {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs) {p : Expr} {t : SmtTerm}
    (ht : t ∈ boolNeg c tenv ctx p) :
    __smtx_model_eval M t = .Boolean true ∨ Evs O P (.Env tenv bs) p (.BoolV true) := by
  unfold boolNeg at ht
  split at ht
  swap
  · cases ht
  next hk =>
  obtain ⟨b, m, hm⟩ := hbl _ _ _ _ hk hc
  cases b with
  | true => exact .inr ⟨m, hm⟩
  | false =>
    obtain ⟨m, hm⟩ := evs_not ⟨m, hm⟩
    exact .inl (hpr tenv _ _ _ hc ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t
      (List.mem_of_mem_head? (Option.mem_toList.mp ht)))

/-- The conditions of a predicate: one holds, or the predicate does. -/
theorem predAlts_ok {P : Program} (hfs : ∃ cs ss is fe ft, P = .Program c.funs cs ss is fe ft)
    (hfk : fkOk false P c.fk = true)
    (hpr : PredEvalOk noGraph c.data O P c.names C CT M c.pr)
    (hbl : BoolsOk c.data O P c.names C CT M c.bools) {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs) {p : Expr}
    {ts : List SmtTerm} (ht : ts ∈ predAlts c tenv ctx p) :
    (∃ t ∈ ts, __smtx_model_eval M t = .Boolean true) ∨ Evs O P (.Env tenv bs) p (.BoolV true) := by
  obtain ⟨cs, ss, is, fe, ft, rfl⟩ := hfs
  unfold predAlts at ht
  split at ht
  · next ts' hts =>
    cases List.mem_singleton.mp ht
    obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
    rcases negs_ok hO hfk 32 hqs (ctxK_ok hO hTW hc)
        (fun h => by simpa [env_types] using h) with h | ⟨q, hq, m, hm⟩
    · exact .inr h
    · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact .inl ⟨t, hsub (List.mem_singleton_self _),
        hpr tenv _ _ _ hc ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩
  · obtain ⟨t, ht1, rfl⟩ := List.mem_map.mp ht
    exact (boolNeg_ok hpr hbl hc ht1).imp_left fun h => ⟨t, List.mem_singleton_self _, h⟩

/-- The conditions of the values of a sort of the input. -/
theorem adtAlts_ok (hD : DataOk c.data) (hOwn : OwnNames c.names C)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    {rec : Alts}
    (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec)
    {full : Bool} {tenv : List TypeBinding} {z : SmtTerm} {k : LK} {sI : Id} {args : List Ty} {n : Id}
    {lim : Nat} {G : List SmtTerm} {bs : List Binding} (hz : AtTy c.data M z (.ADTType n []))
    (hG0 : G ∈ adtAlts c rec full tenv z k sI args n lim) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M full (.Env tenv bs) z
        k (.ADTType sI args) (.ADTType n []) := by
  rcases adtWays_ok (Q := fun inv cn tparams _ vs ps =>
      ParamsTyped O (.Program c.funs c.ctors c.sorts is fe ft)
        (.Env (bind_types tparams args tenv) []) vs ps ∧
        ∀ f, inv = some f → ∃ tparams' p, invExpr c.funs f cn ps = some (tparams', p) ∧
          Evs O (.Program c.funs c.ctors c.sorts is fe ft)
            (.Env (bind_types tparams' args tenv) (fieldBinds [] ps vs)) p (.BoolV true))
      hO hTW hD hOwn (fun inv cn sel tparams ks ps As ws G hws hsel hG => by
      split at hG
      · exact (fieldAlts_ok hO hTW hrec (ctx := []) (bs := []) (bs' := []) trivial
          (fun _ _ _ _ _ => rfl) hws hsel hG).imp_right
            fun ⟨vs, ws', hp, h⟩ => ⟨vs, ws', ⟨hp, fun _ h => by cases h⟩, h⟩
      · next f =>
        split at hG
        swap
        · cases hG
        next tparams' p hp =>
        split at hG
        swap
        · cases hG
        next ps' hps' =>
        obtain ⟨ts, hts, hG⟩ := List.mem_flatMap.mp (mem_capAlts hG)
        obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
        rcases fieldAlts_ok hO hTW hrec (ctx := []) (bs := []) (bs' := []) trivial
          (fun _ _ _ _ _ => rfl) hws hsel hG1 with ⟨g, hg, hgt⟩ | ⟨vs, ws', hpt, hr, he, hf⟩
        · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
        obtain ⟨hA, hrc⟩ := hf rfl
        obtain ⟨hpt', hids⟩ : ParamsTyped O (.Program c.funs c.ctors c.sorts is fe ft)
            (.Env (bind_types tparams' args tenv) []) vs ps' ∧ param_ids ps' = param_ids ps := by
          split at hps'
          · next heq => cases hps'; subst heq; exact ⟨hpt, rfl⟩
          · exact ⟨paramsAt_typed hTW hps' hpt, paramsAt_ids hps'⟩
        have hc := ctxOk_fields (ctx := []) (bs := []) (j := 0) trivial hpt' hr hrc hA fun i w' hi => by
          have h1 : (ws.map (trV c.data))[i]? = some (trV c.data w') := by
            rw [← he, List.getElem?_map, hi]; rfl
          rw [List.getElem?_map] at h1
          obtain ⟨w, hw, hww⟩ := Option.map_eq_some_iff.mp h1
          rw [hsel i w hw, hww]
        rcases predAlts_ok hO hTW ⟨_, _, _, _, _, rfl⟩ hfk hpr hbl hc hts with ⟨t, ht, h⟩ | h
        · exact .inl ⟨t, List.mem_append_right _ ht, h⟩
        · exact .inr ⟨vs, ws', ⟨hpt, fun f' h' => by
            cases h'; exact ⟨tparams', p, hp, fieldBinds_ids hids ▸ h⟩⟩, hr, he, fun _ => ⟨hA, hrc⟩⟩)
      hz hG0 with
    h | ⟨v, w, he, hf, hr, cn, vs, ks, m, cn1, fields, s0, tparams, inv, eq0, rfl, hlc, hls, -, hp, hi⟩
  · exact .inl h
  · refine .inr ⟨_, w, he, hf, (Lowered.has_type_adt hO hTW).mpr ⟨cn, _, vs, cn1, fields, s0, tparams,
      inv, eq0, rfl, hlc, hls, rfl, hp, fun f hf => ?_⟩, hr⟩
    obtain ⟨tparams', p, hp', h⟩ := hi f hf
    exact invariant_of_fields hO hTW hp' hlc (paramsTyped_length hp) h _

omit hO hTW in
/-- The call of a typing symbol of the query is false, or its meaning holds of the value of its term. -/
theorem symCall_ok {P Pq : Program} {G : Graph} {CF : Ty → Codes} {m : Inox.Joined.Mng} {s : Sig}
    {k' : LK} {T' B : Ty}
    (hGg : G s.name = some (typingGB m c.data O P c.names (CF T') (.Env [] []) k' T'))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (hsS : s ∈ c.sigs) (hprop : s.prop = false)
    (hB : s.params.map Prod.snd = [B]) {z : SmtTerm} {w : Value} (hw : HasV c.data w B)
    (he : __smtx_model_eval M z = trV c.data w) :
    __smtx_model_eval M (.not (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)) =
        .Boolean true ∨
      typingGB m c.data O P c.names (CF T') (.Env [] []) k' T' [w] = .Ok (.BoolV true) := by
  obtain ⟨b, hb⟩ : ∃ b, typingGB m c.data O P c.names (CF T') (.Env [] []) k' T' [w] =
      .Ok (.BoolV b) := ⟨_, rfl⟩
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV b) := by
    rw [fcall_graph hGg (by decide)]; exact hb
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  have hev : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z) =
      .Boolean b := by
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
        = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
      eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, he]
    simp only [List.map_cons, List.map_nil] at happ
    rw [happ]
    rfl
  cases b with
  | false =>
    left
    show __smtx_model_eval_not _ = _
    rw [hev]; rfl
  | true => exact .inr hb

/-- The condition that a typing symbol does not hold of a term, or the term has the value of a
lowering of a value of its type. -/
theorem symsFor_ok {kOk : LK → Ty → Bool} (hkOk : ∀ k T, kOk k T = true → k.noFn = true)
    {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {tenv : List TypeBinding} {bs : List Binding}
    {z : SmtTerm} {T A : Ty} {L : List SmtTerm} {w : Value} (hw : HasV c.data w A)
    (he : __smtx_model_eval M z = trV c.data w) (hL : L ∈ symsFor kOk c tenv z T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ ∃ T' k v v', kOk k T' = true ∧
      (∀ v, O.has_type P (.Env tenv bs) v T = O.has_type P (.Env [] []) v T') ∧
      trV c.data v' = trV c.data w ∧ LTyped O P c.names (CF T') (.Env tenv bs) k T v v' := by
  obtain ⟨⟨g, k0, T0⟩, -, hm⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hL)
  simp only at hm
  split at hm
  · next g1 k' T' s hf hs =>
    split at hm
    · next B hB =>
      split at hm
      · next hok =>
        cases hm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨⟨⟨⟨hprop, hBA⟩, hk⟩, hsame⟩, hfn⟩ := hok
        have hBA := tyBeq_eq _ _ hBA
        subst hBA
        have hsS := List.mem_of_find?_eq_some hs
        have hname : s.name = g := by simpa using List.find?_some hs
        have hGg := hG _ _ _ _ hf
        rw [← hname] at hGg
        rcases symCall_ok hGg hcalls hsS hprop hB hw he with h | hb
        · exact .inl ⟨_, List.mem_singleton_self _, h⟩
        · obtain ⟨v', hv', k'', hkk, v, hT0, hvk⟩ := typingGB_true_or hb
          have hT : LTyped O P c.names (CF T') (.Env [] []) k'' T' v v' := by
            refine ⟨hT0.elim id fun ho => ?_, hvk⟩
            rcases Bool.or_eq_true_iff.mp hfn with h | h
            · rw [ho.1] at h; cases h
            · exact tyEq_eq _ _ _ h ▸ ho.2.1
          have hk'' := like_eq (hkOk k' T' hk) hkk
          subst hk''
          have hsc := has_type_sameClosed (P := P) hTW hsame bs []
          refine .inr ⟨T', _, v, v', hk, hsc, hv', ?_, hT.2⟩
          rw [hsc]
          exact hT.1
      · cases hm
    · cases hm
  · cases hm

/-- The typing symbols of `fnSym` hold only of the codes of the function values of their types, which
are those of the kinds that it accepts. -/
def FnSymOk (c : BuildSig) (O : Oracle) (P : Program) (C : Codes) (CT : DCodes) (CF : Ty → Codes)
    (opn : Id → Inox.Joined.Mng) : Prop :=
  ∀ g g0 k' T' k, c.tys.find? (·.1 == g) = some (g0, k', T') → c.fnSym g k = true →
    (opn g).opn = false ∧ ∀ k'' v v', k'.like k'' = true →
      O.has_type P (.Env [] []) v T' = true → VK c.names (CF T') k'' v v' →
        ∃ j, v' = .IntV j ∧ VK c.names C k v v' CT

/-- The condition that a typing symbol of function values does not hold of a term. -/
theorem fnSyms_ok {P Pq : Program} {G : Graph} {CF : Ty → Codes} {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hsy : FnSymOk c O P C CT CF opn)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {full : Bool} {tenv : List TypeBinding}
    {bs : List Binding} {z : SmtTerm} {k : LK} {T A : Ty} {L : List SmtTerm} (hz : AtTy c.data M z A)
    (hL : L ∈ fnSyms c tenv z k T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C CT M full (.Env tenv bs) z k T A := by
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨⟨g, k0, T0⟩, -, hm⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hL)
  simp only at hm
  split at hm
  swap
  · cases hm
  next g1 k' T' s hf hs =>
  split at hm
  swap
  · cases hm
  next B hB =>
  split at hm
  swap
  · cases hm
  next hok =>
  cases hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨hprop, hBA⟩, hA⟩, hsym⟩, hsame⟩ := hok
  have hBA := tyBeq_eq _ _ hBA
  subst hBA
  have hA := tyBeq_eq _ _ hA
  subst hA
  have hname : s.name = g := by simpa using List.find?_some hs
  obtain ⟨hop, hsy⟩ := hsy _ _ _ _ _ hf hsym
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg hop
  rcases symCall_ok hGg hcalls (List.mem_of_find?_eq_some hs) hprop hB hw he with h | hb
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩
  obtain ⟨v', hv', ⟨k'', hkk, v, hT, hvk⟩ | ⟨ho, -⟩, -⟩ := typingGB_true hb
  swap
  · rw [hop] at ho; cases ho
  obtain ⟨j, rfl, hr⟩ := hsy _ _ _ hkk hT hvk
  obtain ⟨i, rfl⟩ := hasV_int hw
  have hij : j = i := by simpa [trV] using hv'
  subst hij
  exact .inr ⟨v, _, he, fun _ => ⟨hw, hr⟩, (has_type_sameClosed (P := P) hTW hsame bs [] v).trans hT,
    vk_all hr⟩

/-- The condition that a typing symbol does not hold of a term. -/
theorem symAlts_ok (hrp : C.Plain) (hD : DataOk c.data) {P Pq : Program} {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C) (hcmp : CmpOk O P c.cmp) (hup : UpOk c.data O P c.names C CT c.up)
    (hsy : FnSymOk c O P C CT CF opn)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {full : Bool} {tenv : List TypeBinding}
    {bs : List Binding} {z : SmtTerm} {k : LK} {T A : Ty} {L : List SmtTerm} (hz : AtTy c.data M z A)
    (hL : L ∈ symAlts c full tenv z k T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C CT M full (.Env tenv bs) z k T A := by
  rcases List.mem_append.mp hL with hL | hL
  swap
  · exact fnSyms_ok hO hTW hG hsy hcalls hz hL
  obtain ⟨w, hw, he⟩ := hz
  refine (symsFor_ok hO hTW (fun k _ hk => (Bool.and_eq_true_iff.mp hk).1) hG hcalls (bs := bs) hw he
    hL).imp_right fun ⟨T', k', v, v', hk, hsc, hv', hT⟩ => ?_
  have hk := (Bool.and_eq_true_iff.mp hk).2
  have hr := vk_mono (hle _) (CT' := .all) (fun h => by simpa only [codesAt_all] using hle _) hT.2
  cases full with
  | false => exact ⟨v, v', by rw [he, hv'], fun h => (by cases h), hT.1, kindLe_sound hk hr⟩
  | true =>
    obtain ⟨v1, u, -, h1, h2, h3, h4, h5⟩ :=
      symTy_ok hO hTW hD hrp hup hcmp hk v v' w (hsc v ▸ hT.1) hr hw hv'
    exact ⟨v1, u, by rw [he, h2], fun _ => ⟨h3, h4⟩, hsc v1 ▸ h1, h5⟩

/-- A set of one typed element is typed. -/
theorem has_type_single {P : Program} {E : Env} {v : Value} {U : Ty} :
    O.has_type P E (.SetV (O.resolve (env_types E) U) [v]) (.SetType U) = true ↔
      O.has_type P E v U = true := by
  refine (has_type_set hO hTW).trans ⟨fun ⟨_, _, h, _, hx, _⟩ => ?_, fun h => ⟨_, _, rfl, rfl, by simpa, 0, ?_⟩⟩
  · cases h; exact hx v (.head _)
  · rw [distinct_values, distinct_values]
    split
    · rfl
    · rw [set_contains_c hO.toSoundRest (by simp [without_functions])]
      simp [without_functions]

/-- The set of a term that a typing symbol holds of is one of typed elements. -/
theorem setSym_ok (hrp : C.Plain) (hD : DataOk c.data) {P : Program} {C' : Codes} (hle : CodesLe C' C)
    (hcmp : CmpOk O P c.cmp) (hup : UpOk c.data O P c.names C CT c.up) {full : Bool} {tenv : List TypeBinding}
    {bs : List Binding} {z : SmtTerm} {k e : LK} {U A T' : Ty} {v v' w : Value}
    (hk : holdsElemKind c full U A e k T' = true)
    (hsc : ∀ v, O.has_type P (.Env tenv bs) v (.SetType U) = O.has_type P (.Env [] []) v T')
    (hv' : trV c.data v' = trV c.data w) (hT : LTyped O P c.names C' (.Env tenv bs) k (.SetType U) v v')
    (hw : HasV c.data w (.SetType A)) (he : __smtx_model_eval M z = trV c.data w) :
    SetElems c.data O P c.names C CT full M (.Env tenv bs) e z U A := by
  simp only [holdsElemKind, Bool.or_eq_true, Bool.and_eq_true] at hk
  rcases hk with hk | ⟨rfl, hk⟩
  · exact setElems_of_typed hO hTW hle hk hT hw he hv' hD
  · split at hk
    · next o e' U' =>
      simp only [Bool.and_eq_true] at hk
      have hr := vk_mono hle (CT' := .all) (fun h => by simpa only [codesAt_all] using hle) hT.2
      obtain ⟨ws, h1, h2⟩ := setElems_of_sym hO hTW hD (full := true)
        (symTy_ok hO hTW hD hrp hup hcmp (bs := []) hk.2) (hsc v ▸ hT.1) hr hw hv'
      refine ⟨ws, he.trans h1, fun s hs => ?_⟩
      obtain ⟨hy, v1, u, h3, h4, h5, h6⟩ := h2 s hs
      refine ⟨hy, v1, u, h3, h4, ?_, h6⟩
      have h := (has_type_single hO hTW).mpr h5
      rw [← hsc] at h
      obtain ⟨_, _, h, -, hx, -⟩ := (has_type_set hO hTW).mp h
      cases h
      exact hx v1 (.head _)
    · cases hk

/-- One of the conditions of `knownAlts` holds, or the term holds a value of the type. -/
theorem knownAlts_ok {P : Program} (hknown : GHold c.data O P c.names C CT M c.known) {full : Bool}
    {tenv : List TypeBinding} {bs : List Binding} {z : SmtTerm} {k : LK} {T A : Ty}
    {L : List SmtTerm} (hL : L ∈ knownAlts c tenv z k T A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C CT M full (.Env tenv bs) z k T A := by
  obtain ⟨⟨G, r⟩, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hL)
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨hz, hc⟩ := hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hA, hk⟩, hT⟩ := hc
  refine (hknown _ _ hr).imp_right fun ⟨E, _, v, w, he, hw, ⟨ht, hv⟩, hv'⟩ => ?_
  exact ⟨v, w, hz ▸ he, fun _ => ⟨tyBeq_eq _ _ hA ▸ hw, vk_sub hk hv'⟩,
    (has_type_sameIn hTW hT bs E v).trans ht, vk_sub hk hv⟩

/-- The set `z` of values of the type `A` is one of elements of the type `U`, unless one of the conditions holds. -/
def SetOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (full : Bool) (M : SmtModel) (E : Env) (e : LK) (U A : Ty)
    (f : SmtTerm → List (List SmtTerm)) : Prop :=
  ∀ z, AtTy D M z (.SetType A) → ∀ G ∈ f z, (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
    SetElems D O P K C CT full M E e z U A

omit [FunTyping] [FunCodes] hO hTW in
theorem or_both {G1 G2 : List SmtTerm} {p q r : Prop} (hr : p → q → r)
    (h1 : (∃ g ∈ G1, __smtx_model_eval M g = .Boolean true) ∨ p)
    (h2 : (∃ g ∈ G2, __smtx_model_eval M g = .Boolean true) ∨ q) :
    (∃ g ∈ G1 ++ G2, __smtx_model_eval M g = .Boolean true) ∨ r := by
  rcases h1 with ⟨g, hg, h⟩ | h1
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  rcases h2 with ⟨g, hg, h⟩ | h2
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  exact .inr (hr h1 h2)

omit [FunTyping] [FunCodes] hO hTW in
/-- A term of the sort of a type is a canonical value of it. -/
theorem canonical_of_typeof (hty : LogosTyping) (hwf : model_wf M) {T : SmtType} {a : SmtTerm}
    (ht : __smtx_typeof a = T) (hT : T ≠ .None) :
    __smtx_typeof_value (__smtx_model_eval M a) = T ∧
      __smtx_value_canonical M.usortDom (__smtx_model_eval M a) = true := by
  have h := hty.1 M a hwf (by rw [ht]; exact hT)
  rw [ht] at h
  exact h

omit hO hTW in
/-- The conditions of a set by its parts are those of its elements. -/
theorem partAlts_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data) {P : Program}
    {full : Bool} {E : Env} {e : LK} {U A : Ty} {one sym : SmtTerm → List (List SmtTerm)}
    (hT : trT c.data A ≠ .None)
    (ht : ∀ a, ∀ G ∈ one a, __smtx_typeof a = trT c.data A)
    (hone : ∀ a, AtTy c.data M a A → ∀ G ∈ one a,
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ElemTyped c.data O P c.names C CT full E e U A (__smtx_model_eval M a))
    (hsym : SetOk c.data O P c.names C CT full M E e U A sym) :
    SetOk c.data O P c.names C CT full M E e U A (partAlts (trT c.data A) one sym) := by
  let rec go : ∀ z, AtTy c.data M z (.SetType A) → ∀ G ∈ partAlts (trT c.data A) one sym z,
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        SetElems c.data O P c.names C CT full M E e z U A
    | z, hz, G, hG => by
      unfold partAlts at hG
      split at hG
      · split at hG
        · next h => subst h; exact .inr setElems_empty
        · cases hG
      · next a =>
        obtain ⟨w, hw, he⟩ := hz
        have hc := canonical_of_typeof hty hwf (ht _ G hG) hT
        rw [__smtx_model_eval.eq_def] at he
        exact (hone _ (hasV_singleton hD M.usortDom hw he hc.1 hc.2) G hG).imp_right
          (setElems_singleton hD)
      · next a b =>
        split at hG
        swap
        · cases hG
        next hab =>
        obtain ⟨w, hw, he⟩ := hz
        have ha := canonical_of_typeof hty hwf hab.1 (by simp)
        have hb := canonical_of_typeof hty hwf hab.2 (by simp)
        rw [__smtx_model_eval.eq_def] at he
        obtain ⟨za, zb⟩ := hasV_union hD M.usortDom hw he ha.1 ha.2 hb.1 hb.2
        obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hG
        exact or_both (setElems_union hD)
          ((List.mem_append.mp h1).elim (hsym a za G1) (go a za G1))
          ((List.mem_append.mp h2).elim (hsym b zb G2) (go b zb G2))
      · cases hG
  exact go

/-- The conditions of a set. -/
theorem setAlts_ok (hrp : C.Plain) (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    {P Pq : Program} (hcmp : CmpOk O P c.cmp)
    (hup : UpOk c.data O P c.names C CT c.up) {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M)
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec)
    {full : Bool} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {z : SmtTerm}
    {k : LK} {U A : Ty} {L : List SmtTerm} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs)
    (hz : AtTy c.data M z (.SetType A)) (hL : L ∈ setAlts c rec full tenv ctx z k U A) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C CT M full (.Env tenv bs) z k (.SetType U) (.SetType A) := by
  unfold setAlts at hL
  split at hL
  swap
  · cases hL
  next e0 hk =>
  simp only at hL
  split at hL
  swap
  · cases hL
  next hUA =>
  have hzz := hz
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨-, -, -, -, hF, -⟩ := hasV_set hw
  have hFS : FragTy c.data (.SetType A) := hasV_fragTy hw
  have hSE : SetEl c.data A := by simp only [FragTy] at hFS; exact hFS.2
  have hsym : SetOk c.data O P c.names C CT full M (.Env tenv bs) (elemKind A e0) U A
      (setSyms c full tenv (elemKind A e0) U A) := by
    rintro a ⟨wa, hwa, hea⟩ G1 hG1
    unfold setSyms at hG1
    split at hG1
    · next ht =>
      exact (symsFor_ok hO hTW (fun _ _ => holdsElemKind_noFn) hG hcalls hwa hea hG1).imp_right
        fun ⟨_, k, v, v', hk, hsc, hv', hT⟩ =>
          setSym_ok hO hTW hrp hD (hle _) hcmp hup hk hsc hv' hT hwa hea
    · cases hG1
  have hone : ∀ a, AtTy c.data M a A → ∀ G ∈ (if decide (__smtx_typeof a = trT c.data A) then
      rec full tenv ctx a (elemKind A e0) U A else []),
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ElemTyped c.data O P c.names C CT full (.Env tenv bs) (elemKind A e0) U A
          (__smtx_model_eval M a) := by
    intro a hat G1 hG1
    split at hG1
    · refine (hrec _ _ _ _ _ _ _ _ _ hc hat hG1).imp_right fun ⟨v, w', he', hf', hT', hr⟩ => ?_
      obtain ⟨wa, hwa, hea⟩ := hat
      exact ⟨⟨wa, hwa, hea.symm⟩, v, w', he'.symm, hf', hT', hr⟩
    · cases hG1
  suffices h : (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      SetElems c.data O P c.names C CT full M (.Env tenv bs) (elemKind A e0) z U A from
    h.imp_right fun ⟨ws, hws, hel⟩ =>
      setElems_typed hO hTW hrp hk (hcmp _ _ hUA bs) hF hSE ⟨ws, hws, fun s hs =>
        let ⟨h1, v, w, h2, h3, h4, h5⟩ := hel s hs
        ⟨h1, v, w, h2, fun h => ⟨(h3 h).1, vk_elemKind (h3 h).2⟩, h4, vk_elemKind h5⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, __smtx_model_eval M z = .Set m := by
    obtain ⟨B, xs, rfl, -⟩ := hasV_set hw
    exact ⟨_, by rw [he, trV]⟩
  by_cases h0 : m = .default (trT c.data A) (.Boolean false)
  · exact .inr ⟨[], by rw [hm, h0]; rfl, fun _ h => by cases h⟩
  rcases List.mem_append.mp hL with hL | hL
  · rcases List.mem_append.mp hL with hL | hL
    · refine partAlts_ok hty hwf hD (trT_ne hD hF) (fun a G hG => ?_) hone hsym z hzz L hL
      split at hG
      · next h => exact of_decide_eq_true h
      · cases hG
    · rw [List.mem_singleton.mp hL]
      refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
      show __smtx_model_eval_not (__smtx_model_eval_eq _ _) = _
      rw [hm, eval_set_empty]
      simp [__smtx_model_eval_eq, native_veq, h0, __smtx_model_eval_not, native_not]
  · obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hL
    -- the element that Logos chooses is one of the set
    obtain ⟨v, hv, hve⟩ := hasV_choose hD hwf.2.2.2 hw (hm.symm.trans he) h0
    have hch : __smtx_model_eval M (.map_diff z (.set_empty (trT c.data A))) = trV c.data v := by
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hm, eval_set_empty]
      exact hve
    obtain ⟨u, hu, hue⟩ := hasV_minus hD hw hv
    refine or_both (fun h1 h2 => setElems_rest hD hzz h2 h1) (hsym _ ⟨u, hu, ?_⟩ G1 h1)
      (hone _ ⟨v, hv, hch⟩ G2 h2)
    rw [__smtx_model_eval.eq_def]
    simp only
    conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
    simp only
    rw [he, hch, hue]

omit [FunTyping] [FunCodes] hO hTW in
/-- The conditions of a map by its parts are those of its keys, of its values and of the maps that it is
made of. -/
theorem mapPartAlts_ok {key val sym : SmtTerm → List (List SmtTerm)}
    {cst : SmtTerm → Option SmtTerm} {Q Rk Rv : SmtTerm → Prop}
    (hk : ∀ y, ∀ G ∈ key y, (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Rk y)
    (hv : ∀ y, ∀ G ∈ val y, (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Rv y)
    (hs : ∀ m, ∀ G ∈ sym m,
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Q m)
    (hst : ∀ m y v, Q m → Rk y → Rv v → Q (.store m y v))
    (hc : ∀ z a, cst z = some a → Rv a → Q z) :
    ∀ z, ∀ G ∈ mapPartAlts key val sym cst z,
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨ Q z := by
  intro z
  fun_induction mapPartAlts key val sym cst z with
  | case1 m y v ih =>
    intro G hG
    obtain ⟨G1, h1, G2, h2, rfl⟩ := bothAlts_mem hG
    obtain ⟨G3, h3, G4, h4, rfl⟩ := bothAlts_mem h2
    exact or_both (fun hm h => hst _ _ _ hm h.1 h.2)
      ((List.mem_append.mp h1).elim (hs m G1) (ih G1))
      (or_both And.intro (hk y G3 h3) (hv v G4 h4))
  | case2 z _ a ha => intro G hG; exact (hv a G hG).imp_right (hc z a ha)
  | case3 => intro G hG; cases hG

omit hO hTW in
/-- A call of a function to constant maps has the value of the constant map of its argument. -/
theorem constArg_ok {Pq : Program} {G : Graph} {D : List Data} {S : List Sig}
    {consts : Id → Option (Ty × Ty)} {A B : Ty}
    (hcst : ∀ g K V, consts g = some (K, V) → G g = some (constG K V))
    (hcalls : CallsOk G O Pq D S 1 M) {z a : SmtTerm} (h : constArg D S consts A B z = some a) :
    ∀ v, HasV D v B → __smtx_model_eval M a = trV D v →
      __smtx_model_eval M z = trV D (.MapV A B [] v) := by
  intro v hv he
  unfold constArg at h
  split at h
  swap
  · cases h
  next n T a' =>
  split at h
  swap
  · cases h
  next s hs =>
  split at h
  swap
  · cases h
  next V K V' hV hc =>
  split at h
  swap
  · cases h
  next hok =>
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨hprop, hVB⟩, hKA⟩ := hok
  have hVB := tyBeq_eq _ _ hVB
  have hKA := tyBeq_eq _ _ hKA
  subst hVB hKA
  have hsS := List.mem_of_find?_eq_some hs
  have hn : nm s.name = n ∧ (s.toDef D).ty = T := by simpa using List.find?_some hs
  obtain ⟨rfl, rfl⟩ := hn
  have hcall : fcall G O Pq 1 s.name [] [] [v] = .Ok (.MapV K V' [] v) := by
    rw [fcall_graph (hcst _ _ _ hc) (by decide)]; rfl
  have happ := hcalls.1 s hsS hprop [] [v] _ (by rw [hV]; exact .cons hv .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) a)
      = spine (.UConst (nm s.name) (s.toDef D).ty) [a] from rfl, eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  simp only [trV]

/-- The conditions of a map. -/
theorem mapAlts_ok (hrp : C.Plain) (hD : DataOk c.data) (hvals : ValsOk c.data M c.vals)
    {P Pq : Program} (hkey : KeyOk O P c.names C c.key) {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcst : ∀ g K V, c.consts g = some (K, V) → G g = some (constG K V))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M)
    {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec)
    {full : Bool} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding} {z : SmtTerm}
    {k : LK} {U W A B : Ty} {L : List SmtTerm} (hc : CtxOk c.data O P c.names C CT M tenv ctx bs)
    (hz : AtTy c.data M z (.MapType A B)) (hL : L ∈ mapAlts c rec full tenv ctx z k U W A B) :
    (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨
      Got c.data O P c.names C CT M full (.Env tenv bs) z k (.MapType U W) (.MapType A B) := by
  unfold mapAlts at hL
  split at hL
  swap
  · cases hL
  next a0 b hk =>
  split at hL
  · cases hL
  next ht =>
  have ht' : c.key.tag (mapTag k) A = true ∧ tabAtB (mapTag k) a0 = false := by simpa using ht
  have htag := hkey.1 _ _ ht'.1
  simp only at hL
  have hF : FragTy c.data (.MapType A B) := let ⟨_, hw, _⟩ := hz; hasV_fragTy hw
  have hone : ∀ {k T A'}, ∀ y, ∀ G ∈ withVals c A' y (rec full tenv ctx y k T A'),
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ElemTyped c.data O P c.names C CT full (.Env tenv bs) k T A' (__smtx_model_eval M y) :=
    fun y G1 hG1 => (withVals_ok hvals (fun hat G hG => hrec _ _ _ _ _ _ _ _ _ hc hat hG) G1
      hG1).imp_right fun ⟨⟨wa, hwa, hea⟩, v, w', he', hf', hT', hr⟩ =>
        ⟨⟨wa, hwa, hea.symm⟩, v, w', he'.symm, hf', hT', hr⟩
  split at hL
  swap
  · split at hL
    · next v hv =>
      exact (hone v L hL).imp_right fun h =>
        constMap_typed hO hTW hrp hk htag ht'.2 hF (constArg_ok hcst hcalls hv) h
    · cases hL
  next hU =>
  refine (mapPartAlts_ok (Q := fun z => MapIs c.data O P c.names C CT full M (.Env tenv bs)
    (elemKind A a0) b z U W A B) hone hone (fun m G1 h1 => ?_)
    (fun _ _ _ hm hy hv => mapIs_store hrp hD hkey hU hm hy hv) (fun z a ha h => ?_) z L hL).imp_right
      fun ⟨xs, d, ys, e, he, hx, hd, hn, hr, hf, hcn⟩ => ?_
  · split at h1
    · cases h1
    · next hf =>
      rw [Bool.not_eq_true] at hf
      subst hf
      exact (withVals_ok hvals (fun ⟨w, hw, he⟩ G2 h2 =>
        (symsFor_ok hO hTW (fun _ _ => mapSymKind_noFn) hG hcalls (bs := bs) hw he h2).imp_right
          fun ⟨_, k, v, v', hk, _, hv', hT⟩ =>
            mapIs_of_typed hO hTW hrp (hle _) hkey hU hD hk hT hw he hv') G1 h1).imp_right And.right
  · exact mapIs_const hD hF (constArg_ok hcst hcalls ha) h
  · exact mapIs_typed hO hTW hrp hk hkey hU htag ht'.2 ⟨xs, d, ys, e, he, hx, hd, hn,
      lookRel_mono (fun _ _ => vk_elemKind) (fun _ _ h => h) hr, fun h => ⟨(hf h).1,
        lookRel_mono (fun _ _ => vk_elemKind) (fun _ _ h => h) (hf h).2⟩, hcn⟩

/-- One step of `build` is sound where the steps under it are. -/
theorem buildStep_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hrp : C.Plain)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hcmp : CmpOk O (.Program c.funs c.ctors c.sorts is fe ft) c.cmp)
    (hkey : KeyOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C c.key)
    (hup : UpOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT c.up)
    (hvals : ValsOk c.data M c.vals)
    {Pq : Program} {Gr : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      Gr g = some (typingGB (opn g) c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcst : ∀ g K V, c.consts g = some (K, V) → Gr g = some (constG K V))
    (hcalls : CallsOk Gr O Pq c.data c.sigs 1 M)
    {rec : Alts} (hrec : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec) {lim : Nat} :
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildStepAt c rec lim) := by
  have hGr := hG
  clear hG
  intro full tenv ctx bs z k T A G hc hz hG
  have leaf : (∀ x, T = .TypeParameter x → lookup_type tenv x = none) →
      G ∈ leafAlts c.data z k T A → (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        Got c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M full (.Env tenv bs) z k
          T A := fun hx hG => by
    obtain ⟨w, hw, he⟩ := hz
    exact (leafAlts_ok hD hO hTW hx hw he hG).imp_right fun ⟨v, hT, hV⟩ =>
      ⟨v, w, he, fun _ => ⟨hw, hV _⟩, hT, hV _⟩
  unfold buildStepAt at hG
  split at hG
  · -- an integer
    split at hG
    · next hk =>
      obtain ⟨w, hw, he⟩ := hz
      cases w <;> try no_hasV hw
      exact .inr ⟨_, _, he, fun _ => ⟨hw, vk_sub hk ⟨⟨_, rfl⟩, rfl⟩⟩,
        (has_type_prim hO hTW (by simp)).mpr rfl, vk_sub hk ⟨⟨_, rfl⟩, rfl⟩⟩
    · cases hG
  · -- a Boolean
    split at hG
    · next hk =>
      obtain ⟨w, hw, he⟩ := hz
      cases w <;> try no_hasV hw
      exact .inr ⟨_, _, he, fun _ => ⟨hw, vk_sub hk ⟨⟨_, rfl⟩, rfl⟩⟩,
        (has_type_prim hO hTW (by simp)).mpr rfl, vk_sub hk ⟨⟨_, rfl⟩, rfl⟩⟩
    · cases hG
  · -- a bit-vector
    split at hG
    · next h =>
      obtain ⟨rfl, rfl, hk⟩ := h
      obtain ⟨w, hw, he⟩ := hz
      cases w <;> try no_hasV hw
      have hw' := hw
      simp only [HasV] at hw
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hw
      refine .inr ⟨_, _, he, fun _ => ⟨hw', vk_sub hk ⟨⟨_, rfl, h1, h2, h3⟩, rfl⟩⟩,
        (has_type_prim hO hTW (by simp)).mpr ?_, vk_sub hk ⟨⟨_, rfl, h1, h2, h3⟩, rfl⟩⟩
      simp [prim_has_type, pow2_eq (Int.le_of_lt h1), h2, h3]
    · exact leaf (fun _ hx => by cases hx) hG
  · -- a refinement
    next y U p =>
    obtain ⟨ts, hts, hG⟩ := List.mem_flatMap.mp hG
    obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG
    rcases hrec _ _ _ _ _ _ _ _ _ hc hz hG1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
        (⟨y, k, U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
      ⟨rfl, ⟨w, he, (hf rfl).1, ⟨hT, hr⟩, (hf rfl).2⟩, hc⟩
    rcases predAlts_ok hO hTW ⟨_, _, _, _, _, rfl⟩ hfk hpr hbl hc' hts with ⟨t, ht, h⟩ | ⟨m, hm⟩
    · exact .inl ⟨t, List.mem_append_right _ ht, h⟩
    · exact .inr ⟨v, w, he, fun _ => hf rfl,
        (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
  · -- a type parameter
    next x =>
    split at hG
    · next y U uenv hl =>
      rcases hrec _ uenv [] [] _ _ _ _ _ trivial hz hG with h | ⟨v, w, he, hf, hT, hr⟩
      · exact .inl h
      · exact .inr ⟨v, w, he, hf, (has_type_tparam_bound hO hTW (env := .Env _ _) hl).mpr hT, hr⟩
    · next hl => exact leaf (fun x' hx => by cases hx; exact hl) hG
  · -- a tuple
    next Ts As =>
    split at hG
    · next s dd ks hTT hks =>
      split at hG
      · next hn =>
        obtain ⟨w, hw, he⟩ := hz
        obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
        rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
          (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
        · exact .inl h
        · refine .inr ⟨.TupleV vs, .TupleV ws', ?_,
          fun h => ⟨?_, vk_of_tupKinds hks (hfs h).2⟩, ?_, vk_of_tupKinds hks hrs⟩
          · rw [he, trV_tuple_congr hes]
          · exact hasV_tuple_of (hasV_fragTy hw) (hfs h).1
          · refine (has_type_tuple hO hTW).mpr ⟨vs, rfl, forall₂_of_params hO hTW (fun T hT => ?_)
              (fun _ _ => rfl) hp⟩
            simpa using List.all_eq_true.mp hn T hT
      · cases hG
    · cases hG
  · -- a dependent tuple
    next ps U As =>
    split at hG
    · next s dd ks hTT hks =>
      obtain ⟨w, hw, he⟩ := hz
      obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
      rcases fieldAlts_ok hO hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
        (tuple_fields hD he hw hTT) hG with h | ⟨vs, ws', hp, hrs, hes, hfs⟩
      · exact .inl h
      · refine .inr ⟨.TupleV vs, .TupleV ws', ?_,
          fun h => ⟨?_, vk_of_tupKinds hks (hfs h).2⟩, ?_, vk_of_tupKinds hks hrs⟩
        · rw [he, trV_tuple_congr hes]
        · exact hasV_tuple_of (hasV_fragTy hw) (hfs h).1
        · exact (has_type_sigma hO hTW).mpr ⟨vs, rfl, sigmaTyped_of_params hO hTW hp⟩
    · cases hG
  · -- a datatype
    exact adtAlts_ok hO hTW hD (ownNames_plain hrp) hfk hpr hbl hrec hz hG
  · -- a set
    exact setAlts_ok hO hTW hrp hty hwf hD hcmp hup hGr hle hcalls hrec hc hz hG
  · -- a map
    exact mapAlts_ok hO hTW hrp hD hvals hkey hGr hle hcst hcalls hrec hc hz hG
  · -- a value without parts
    exact leaf (fun x hx => by simp_all) hG

/-- What `build` gives is sound at every depth. -/
theorem build_ok (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hrp : C.Plain)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hcmp : CmpOk O (.Program c.funs c.ctors c.sorts is fe ft) c.cmp)
    (hkey : KeyOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C c.key)
    (hup : UpOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT c.up)
    (hvals : ValsOk c.data M c.vals)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hsy : FnSymOk c O (.Program c.funs c.ctors c.sorts is fe ft) C CT CF opn)
    (hcst : ∀ g K V, c.consts g = some (K, V) → G g = some (constG K V))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M)
    (hknown : GHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.known) :
    ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
  | n + 1 => by
    intro full tenv ctx bs z k T A L hc hz hL0
    rcases List.mem_append.mp hL0 with hL | hL0
    · exact knownAlts_ok hO hTW hknown hL
    rcases List.mem_append.mp hL0 with hL | hL
    · exact symAlts_ok hO hTW hrp hD hG hle hcmp hup hsy hcalls hz hL
    · exact buildStep_ok hO hTW hty hwf hD hrp hfk hpr hbl hcmp hkey hup hvals hG hle hcst hcalls
        (build_ok hty hwf hD hrp hfk hpr hbl hcmp hkey hup hvals hG hle hsy hcst hcalls hknown n) _ _ _ _ _ _ _ _ _ hc hz hL


end
end Sound

end Inox.TypedTerms
