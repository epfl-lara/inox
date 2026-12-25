/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
public import Std.Data.String.ToNat
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Inox.InputPrint
import all Inox.Reading
import all Logos.Sexp

@[expose] public section

/-!
# The printed types and definitions are read back

`printTy` (`Inox/InputPrint.lean`) prints a type as the sort that Inox's printer of the sources
prints, which `readSortTy` and `tyOf` read back (`read_printTy`, `tyOf_print`) where `TyOk` holds.
These give `ParamTyOk` and `TyArgOk`, which the round trip of expressions asks of the types of the
parameters and of the type arguments (`paramTyOk_of`, `tyArgOk_of`).

`printDefine` and `printDatatype` model the commands that define the functions and the datatypes:
`tip.Printer.declareFunction` and `smtlib3.Printer.declareDatatypes`, whose commands scala-smtlib
and `Commands.DeclareDatatypesWithPars` (`smtlib3/Extensions.scala`) print, and which
`SourcePrinter` keeps (`CVC5Certificates.declarations`). `funsOf` and `sortsOf` read them
back (`funsOf_print`, `sortsOf_print`).

Mutually recursive functions, which Inox defines by one `define-funs-rec` (`printDefineFuns`),
read back as their definitions one by one (`funsOf_printDefineFuns`), as `funsOf` reads the
definition of each (`splitFuns`). Datatypes declared together, by one `declare-datatypes` of
several sorts, read back as themselves (`sortsOf_prints`), as `sortsOf` reads each
(`splitSorts`).
-/

namespace Inox.InputPrint

open Inox.Semantics Inox.Input Logos

/-! ## Numerals -/

theorem toNat?_num (k : Nat) : (Nat.repr k).toNat? = some k := Nat.toNat?_repr k

theorem digits_repr (k : Nat) :
    (Nat.repr k).isEmpty = false ∧ (Nat.repr k).all Char.isDigit = true ∧ (Nat.repr k).toNat! = k := by
  have h := toNat?_num k
  have hn : (Nat.repr k).isNat = true := by
    rw [← String.isSome_toNat?, h]
    rfl
  refine ⟨String.isEmpty_eq_false_iff.2 Nat.repr_ne_empty, ?_, ?_⟩
  · rw [String.all_bool_eq, Nat.toList_repr, List.all_eq_true]
    exact fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  · rw [← String.isNat_toSlice] at hn
    rw [← String.toNat?_toSlice] at h
    change (Nat.repr k).toSlice.toNat! = k
    unfold String.Slice.toNat? at h
    unfold String.Slice.toNat!
    simp only [hn, ite_true] at h ⊢
    exact Option.some.inj h

/-! ## The conditions on the types -/

/-- A symbol of Inox as the name of a sort: no keyword of the reader has a `!`. -/
def NameOk (a : String) : Prop := isSym a = true

/-- Whether a type is a refinement. -/
def isRefinement : Ty → Bool
  | .RefinementType .. => true
  | _ => false

/-- The predicate of a refinement is one that `readPred` reads back, with the types that it mentions
read `n` deep. -/
def PredOk (N : Names) (c : Ctx) (B : List String) (n : Nat) (p : Expr) : Prop :=
  ∀ s, printExpr N p = some s → readPred c (readSortTy c B n) s = some p

/-- The sorts of the bags of the encoder and of their trees, whose arguments are read as the elements of
bags (`readElemTy`). -/
def bagSort (s : Id) : Bool := ["Bag", "BagTree"].contains (s.takeWhile (· != '$')).toString

/-- The sort of the elements of bags that `t` is printed as reads back as `t`. A dependent tuple reads
there as one of refined types where no component depends on another (`ownRefinements`). -/
def ElemOk (N : Names) (c : Ctx) (B : List String) (n : Nat) (t : Ty) : Prop :=
  ∀ s, printTy N t = some s → readElemTy c B n s = some t

/-- A component of a tuple sort, or a parameter of a dependent function sort: the reader reads a
refinement there with its base and predicate as deep as a sort that isn't refined, one level more
than `TyOk` of the refinement gives. -/
def CompOk (N : Names) (c : Ctx) (B : List String) (n : Nat) (ok : Ty → Prop) (t : Ty) : Prop :=
  match t with
  | .RefinementType _ b p => ok b ∧ PredOk N c B n p
  | t => ok t

/-- A parameter of a dependent type: the variable of its refinement is its own, as the printer
prints the variable of the parameter for that of the refinement. -/
def BinderOk (N : Names) (c : Ctx) (B : List String) (n : Nat) (ok : Ty → Prop) : Param → Prop
  | .Param x t => CompOk N c B n ok t ∧ ∀ y b p, t = .RefinementType y b p → y = x

/-- The parameter at `i` of the sort of a dependent function type is named for the reader: it is
not refined, or a later sort mentions its variable. -/
def NamedAt (N : Names) (ps : List Param) (t : Ty) (i : Nat) : Prop :=
  ∃ x T, ps[i]? = some (.Param x T) ∧
    (isRefinement T = false ∨ ∀ ss st, printBinders N ps = some ss → printTy N t = some st →
      ((ss ++ [st]).drop (i + 1)).any (sexpMentions x) = true)

/-- The conditions under which the sort that `t` is printed as reads back as `t`, `n` deep, with
the type parameters `B`. -/
def TyOk (N : Names) (c : Ctx) (B : List String) : Nat → Ty → Prop
  | 0, _ => False
  | n + 1, t =>
    match t with
    | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
    | .RoundingModeType => True
    | .BVType _ w => 0 ≤ w
    | .FPType e s => 0 ≤ e ∧ 0 ≤ s
    -- a type parameter that the reader knows as one
    | .TypeParameter a => NameOk a ∧ c.table.kind a ≠ "sort" ∧
      (a ∈ B ∨ a ∈ c.params ∨ c.table.kind a = "usort")
    -- the components before the last aren't refinements, which would read as a `SigmaType`
    | .TupleType ts => (∀ u ∈ ts, CompOk N c B n (TyOk N c B n) u) ∧
      ∀ u ∈ ts.dropLast, isRefinement u = false
    | .SetType u => TyOk N c B n u
    | .BagType u => TyOk N c B n u ∧ ElemOk N c B n u
    | .MapType k v => TyOk N c B n k ∧ TyOk N c B n v
    -- the variable of a refined parameter isn't mentioned later, which would read as a `PiType`
    | .FunctionType ts u => (∀ u ∈ ts, TyOk N c B n u) ∧ TyOk N c B n u ∧
      ∀ i y b p, ts[i]? = some (.RefinementType y b p) → ∀ ss su, printTys N ts = some ss →
        printTy N u = some su → ((ss ++ [su]).drop (i + 1)).any (sexpMentions y) = false
    | .ADTType s ts => NameOk (N.sort s) ∧ c.table.kind (N.sort s) = "sort" ∧
      c.table.id (N.sort s) = s ∧ (∀ u ∈ ts, TyOk N c B n u) ∧
      (ts = [] → N.sort s ∉ B ∧ N.sort s ∉ c.params) ∧
      (bagSort s = true → ∀ u ∈ ts, ElemOk N c B n u)
    | .RefinementType _ b p => TyOk N c B n b ∧ PredOk N c B n p
    -- it prints as `Bool`
    | .PropType => False
    -- some parameter is named, or it reads as a `FunctionType`
    | .PiType ps u => (∀ q ∈ ps, BinderOk N c B n (TyOk N c B n) q) ∧ TyOk N c B n u ∧
      ∃ i, NamedAt N ps u i
    -- without parameters it reads as a `TupleType`
    | .SigmaType ps u => (∀ q ∈ ps, BinderOk N c B n (TyOk N c B n) q) ∧
      CompOk N c B n (TyOk N c B n) u ∧ ps ≠ []

/-! ## Reading the sorts -/

theorem isSym_ne {a : String} (h : NameOk a) (k : String) (hk : isSym k = false) : a ≠ k := by
  intro e
  subst e
  rw [NameOk, hk] at h
  cases h

theorem fpSortTy_sym {a : String} (h : NameOk a) : fpSortTy (.atom a) = none := by
  have h1 := isSym_ne h "Float16" (by decide)
  have h2 := isSym_ne h "Float32" (by decide)
  have h3 := isSym_ne h "Float64" (by decide)
  have h4 := isSym_ne h "Float128" (by decide)
  have h5 := isSym_ne h "RoundingMode" (by decide)
  unfold fpSortTy
  split <;> simp_all

theorem readSortTy_sym (c : Ctx) (B : List String) (n : Nat) {a : String} (h : NameOk a) :
    readSortTy c B (n + 1) (.atom a) =
      (if B.contains a || c.params.contains a then some (.TypeParameter a)
       else if c.table.kind a == "sort" then some (.ADTType (c.table.id a) [])
       else if c.table.kind a == "usort" then some (.TypeParameter a)
       else none) := by
  have hInt := isSym_ne h "Int" (by decide)
  have hBool := isSym_ne h "Bool" (by decide)
  have hReal := isSym_ne h "Real" (by decide)
  have hString := isSym_ne h "String" (by decide)
  have hChar := isSym_ne h "Char" (by decide)
  have hUnit := isSym_ne h "UnitTuple" (by decide)
  have hfp := fpSortTy_sym h
  rw [readSortTy.eq_def]
  simp only []
  split
  all_goals first
    | (rename_i heq; rw [hfp] at heq; cases heq)
    | simp_all

theorem readSortTy_refined (c : Ctx) (B : List String) (n : Nat) (base p : Sexp) (y : String) :
    readSortTy c B (n + 1) (.expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]) =
      (do pure (.RefinementType y (← readSortTy c B n base)
        (← readPred c (readSortTy c B n) p))) := by
  simp only [readSortTy]

theorem readSortTy_set (c : Ctx) (B : List String) (n : Nat) (a : Sexp) :
    readSortTy c B (n + 1) (.expr [.atom "Set", a]) =
      (do pure (.SetType (← readSortTy c B n a))) := by simp only [readSortTy]

theorem readSortTy_bag (c : Ctx) (B : List String) (n : Nat) (a : Sexp) :
    readSortTy c B (n + 1) (.expr [.atom "Bag", a]) =
      (do pure (.BagType (← readElemTy c B n a))) := by simp only [readSortTy]

theorem readSortTy_map (c : Ctx) (B : List String) (n : Nat) (k v : Sexp) :
    readSortTy c B (n + 1) (.expr [.atom "Array", k, v]) =
      (do pure (.MapType (← readSortTy c B n k) (← readSortTy c B n v))) := by simp only [readSortTy]

/-- A component of a tuple sort, with its name. -/
def readComp (c : Ctx) (B : List String) (n : Nat) : Sexp → Option (Option String × Ty)
  | .expr [.atom "!", base, .atom ":var", .atom y] => do
    pure (some y, ← readSortTy c B n base)
  | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
    pure (some y, .RefinementType y (← readSortTy c B n base)
      (← readPred c (readSortTy c B n) p))
  | s => do pure (none, ← readSortTy c B n s)

/-- What the components of a tuple sort make. -/
def tupleOf (cs : List (Option String × Ty)) : Option Ty :=
  match cs.reverse with
  | (_, U) :: rest =>
    if rest.all (·.1.isNone) then pure (.TupleType (cs.map (·.2)))
    else do
      let ps ← rest.reverse.mapM (fun
        | (some y, T) => some (Param.Param y T)
        | (none, _) => none)
      pure (.SigmaType ps U)
  | [] => pure (.TupleType [])

theorem readSortTy_tuple (c : Ctx) (B : List String) (n : Nat) (xs : List Sexp) :
    readSortTy c B (n + 1) (.expr (.atom "Tuple" :: xs)) =
      (xs.mapM (readComp c B n)).bind tupleOf := by
  simp only [readSortTy]
  rfl

/-- A parameter of a dependent function sort. -/
def readDom (c : Ctx) (B : List String) (n : Nat) : Sexp → Option Param
  | .expr [.atom "!", base, .atom ":var", .atom y] => do
    pure (Param.Param y (← readSortTy c B n base))
  | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
    pure (Param.Param y (.RefinementType y (← readSortTy c B n base)
      (← readPred c (readSortTy c B n) p)))
  | _ => none

/-- Whether the sort at `i` of the arrow sort `xs` names its parameter. -/
def namedSort (xs : List Sexp) (i : Nat) : Sexp → Bool
  | .expr [.atom "!", _, .atom ":var", .atom _] => true
  | .expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _] =>
    (xs.drop (i + 1)).any (sexpMentions y)
  | _ => false

theorem readSortTy_arrow (c : Ctx) (B : List String) (n : Nat) (xs : List Sexp) :
    readSortTy c B (n + 1) (.expr (.atom "->" :: xs)) =
      (if xs.dropLast.zipIdx.any (fun (p, i) => namedSort xs i p) then do
        let ps ← xs.dropLast.mapM (readDom c B n)
        pure (.PiType ps (← readSortTy c B n (← xs.getLast?)))
      else do
        let Ts ← xs.mapM (readSortTy c B n)
        match Ts.reverse with
        | U :: rest => pure (.FunctionType rest.reverse U)
        | [] => none) := by
  simp only [readSortTy]
  rfl

theorem readSortTy_app (c : Ctx) (B : List String) (n : Nat) {a : String} (h : NameOk a)
    (args : List Sexp) (hk : c.table.kind a = "sort") :
    readSortTy c B (n + 1) (.expr (.atom a :: args)) =
      (do pure (.ADTType (c.table.id a) (← args.mapM
        (if bagSort (c.table.id a) then readElemTy c B n else readSortTy c B n)))) := by
  have h1 := isSym_ne h "_" (by decide)
  have h2 := isSym_ne h "!" (by decide)
  have h3 := isSym_ne h "Array" (by decide)
  have h4 := isSym_ne h "Set" (by decide)
  have h5 := isSym_ne h "Bag" (by decide)
  rw [readSortTy.eq_def]
  simp only []
  split <;> simp_all
  all_goals first
    | exact absurd h (by unfold NameOk; decide)
    | simp [bagSort]

/-! ## The round trip of the types -/

/-- The sort of `t` reads back as `t`, `n` deep. -/
def Reads (N : Names) (c : Ctx) (B : List String) (n : Nat) (t : Ty) : Prop :=
  ∀ s, printTy N t = some s → readSortTy c B n s = some t

theorem read_tysWith (N : Names) (read : Sexp → Option Ty) :
    ∀ (ts : List Ty) (ss : List Sexp), (∀ t ∈ ts, ∀ s, printTy N t = some s → read s = some t) →
      printTys N ts = some ss → ss.mapM read = some ts
  | [], ss, _, hp => by
    simp [printTys] at hp
    subst hp
    rfl
  | t :: ts, ss, h, hp => by
    rcases hs : printTy N t with _ | s <;> rcases hss : printTys N ts with _ | ss' <;>
      simp [printTys, hs, hss] at hp
    subst hp
    simp [List.mapM_cons, h t (by simp) s hs,
      read_tysWith N read ts ss' (fun u hu => h u (by simp [hu])) hss]

theorem read_tys (N : Names) (c : Ctx) (B : List String) (n : Nat) (ts : List Ty) (ss : List Sexp)
    (h : ∀ t ∈ ts, Reads N c B n t) (hp : printTys N ts = some ss) :
    ss.mapM (readSortTy c B n) = some ts :=
  read_tysWith N _ ts ss h hp

/-- A sort that isn't a named one. -/
def Plain (s : Sexp) : Prop :=
  (∀ b y, s ≠ .expr [.atom "!", b, .atom ":var", .atom y]) ∧
  (∀ b y p, s ≠ .expr [.atom "!", b, .atom ":var", .atom y, .atom ":restrict", p])

theorem plain_print (N : Names) (c : Ctx) (B : List String) (n : Nat) (t : Ty) (s : Sexp)
    (hok : TyOk N c B n t) (hr : isRefinement t = false) (hp : printTy N t = some s) : Plain s := by
  cases n with
  | zero => exact hok.elim
  | succ n =>
    cases t with
    | RefinementType => simp [isRefinement] at hr
    | PropType => exact hok.elim
    | ADTType a ts =>
      simp only [TyOk] at hok
      have h := isSym_ne hok.1 "!" (by decide)
      rcases hss : printTys N ts with _ | ss <;> simp [printTy, hss] at hp
      subst hp
      cases ss <;> simp [Plain, appOrAtom, h]
    | BVType sg w => cases sg <;> simp [printTy] at hp <;> subst hp <;> simp [Plain]
    | TupleType ts =>
      rcases hss : printTys N ts with _ | ss <;> simp [printTy, hss] at hp
      subst hp
      simp [Plain]
    | SetType u =>
      rcases hs : printTy N u with _ | su <;> simp [printTy, hs] at hp
      subst hp
      simp [Plain]
    | BagType u =>
      rcases hs : printTy N u with _ | su <;> simp [printTy, hs] at hp
      subst hp
      simp [Plain]
    | MapType k v =>
      rcases hk : printTy N k with _ | sk <;> rcases hv : printTy N v with _ | sv <;>
        simp [printTy, hk, hv] at hp
      subst hp
      simp [Plain]
    | FunctionType ts u =>
      rcases hss : printTys N ts with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      simp [Plain]
    | PiType ps u =>
      rcases hss : printBinders N ps with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      simp [Plain]
    | SigmaType ps u =>
      rcases hss : printBinders N ps with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      simp [Plain]
    | _ => simp [printTy] at hp; subst hp; simp [Plain]

theorem readComp_plain (c : Ctx) (B : List String) (n : Nat) {s : Sexp} (h : Plain s) :
    readComp c B n s = (readSortTy c B n s).map (none, ·) := by
  unfold readComp
  split
  · exact absurd rfl (h.1 _ _)
  · exact absurd rfl (h.2 _ _ _)
  · rcases readSortTy c B n s with _ | T <;> rfl

theorem namedSort_plain (xs : List Sexp) (i : Nat) {s : Sexp} (h : Plain s) :
    namedSort xs i s = false := by
  unfold namedSort
  split
  · exact absurd rfl (h.1 _ _)
  · exact absurd rfl (h.2 _ _ _)
  · rfl

/-- A printed component of a tuple sort reads back, named where it is refined. -/
theorem read_comp (N : Names) (c : Ctx) (B : List String) (n : Nat) (t : Ty) (s : Sexp)
    (hok : CompOk N c B n (TyOk N c B n) t)
    (ih : ∀ t, TyOk N c B n t → Reads N c B n t) (hp : printTy N t = some s) :
    ∃ nm, readComp c B n s = some (nm, t) ∧ (isRefinement t = false → nm = none) := by
  by_cases hr : isRefinement t = false
  · have h : TyOk N c B n t := by
      cases t <;> first | exact hok | simp [isRefinement] at hr
    exact ⟨none, by rw [readComp_plain c B n (plain_print N c B n t s h hr hp), ih t h s hp]; rfl,
      fun _ => rfl⟩
  · cases t <;> simp [isRefinement] at hr
    rename_i y b p
    rcases hb : printTy N b with _ | sb <;> rcases hq : printExpr N p with _ | sq <;>
      simp [printTy, hb, hq] at hp
    subst hp
    refine ⟨some y, ?_, fun h => by simp [isRefinement] at h⟩
    simp [readComp, ih b hok.1 sb hb, hok.2 sq hq]

/-- A printed binder reads back as its parameter, as a component of a tuple sort and as a
parameter of an arrow sort. -/
theorem read_binder (N : Names) (c : Ctx) (B : List String) (n : Nat) (x : Id) (T : Ty) (s : Sexp)
    (hok : BinderOk N c B n (TyOk N c B n) (.Param x T))
    (ih : ∀ t, TyOk N c B n t → Reads N c B n t)
    (hp : printBinder N (.Param x T) = some s) :
    readComp c B n s = some (some x, T) ∧ readDom c B n s = some (.Param x T) ∧
      ∀ xs i, namedSort xs i s = (!isRefinement T || (xs.drop (i + 1)).any (sexpMentions x)) := by
  obtain ⟨hok, hx⟩ := hok
  by_cases hr : isRefinement T = false
  · have h : TyOk N c B n T := by
      cases T <;> first | exact hok | simp [isRefinement] at hr
    have hp' : (printTy N T).bind (fun s => some (.expr [.atom "!", s, .atom ":var", .atom x])) =
        some s := by
      cases T <;> first | simpa [printBinder] using hp | simp [isRefinement] at hr
    rcases hs : printTy N T with _ | st <;> simp [hs] at hp'
    subst hp'
    refine ⟨?_, ?_, fun xs i => by simp [namedSort, hr]⟩
    · simp [readComp, ih T h st hs]
    · simp [readDom, ih T h st hs]
  · cases T <;> simp [isRefinement] at hr
    rename_i y b p
    have := hx y b p rfl
    subst this
    rcases hb : printTy N b with _ | sb <;> rcases hq : printExpr N p with _ | sq <;>
      simp [printBinder, hb, hq] at hp
    subst hp
    refine ⟨?_, ?_, fun xs i => by simp [namedSort, isRefinement]⟩
    · simp [readComp, ih b hok.1 sb hb, hok.2 sq hq]
    · simp [readDom, ih b hok.1 sb hb, hok.2 sq hq]

theorem read_binders (N : Names) (c : Ctx) (B : List String) (n : Nat)
    (ih : ∀ t, TyOk N c B n t → Reads N c B n t) :
    ∀ (ps : List Param) (ss : List Sexp), (∀ q ∈ ps, BinderOk N c B n (TyOk N c B n) q) →
      printBinders N ps = some ss →
      ss.mapM (readComp c B n) = some (ps.map fun | .Param x T => (some x, T)) ∧
        ss.mapM (readDom c B n) = some ps ∧ ss.length = ps.length
  | [], ss, _, hp => by
    simp [printBinders] at hp
    subst hp
    exact ⟨rfl, rfl, rfl⟩
  | .Param x T :: ps, ss, h, hp => by
    rcases hs : printBinder N (.Param x T) with _ | s <;>
      rcases hss : printBinders N ps with _ | ss' <;> simp [printBinders, hs, hss] at hp
    subst hp
    have h1 := read_binder N c B n x T s (h _ (by simp)) ih hs
    have h2 := read_binders N c B n ih ps ss' (fun q hq => h q (by simp [hq])) hss
    refine ⟨?_, ?_, ?_⟩
    · simp [List.mapM_cons, h1.1, h2.1]
    · simp [List.mapM_cons, h1.2.1, h2.2.1]
    · simp [h2.2.2]

theorem print_binder_at (N : Names) : ∀ (ps : List Param) (ss : List Sexp) (i : Nat) (q : Param),
    printBinders N ps = some ss → ps[i]? = some q → ∃ s, ss[i]? = some s ∧ printBinder N q = some s
  | [], _, _, _, _, h => by simp at h
  | p :: ps, ss, i, q, hp, hi => by
    rcases hs : printBinder N p with _ | s <;> rcases hss : printBinders N ps with _ | ss' <;>
      simp [printBinders, hs, hss] at hp
    subst hp
    cases i with
    | zero =>
      simp at hi
      subst hi
      exact ⟨s, rfl, hs⟩
    | succ i => exact print_binder_at N ps ss' i q hss (by simpa using hi)

theorem print_ty_at (N : Names) : ∀ (ts : List Ty) (ss : List Sexp) (i : Nat) (s : Sexp),
    printTys N ts = some ss → ss[i]? = some s → ∃ t, ts[i]? = some t ∧ printTy N t = some s
  | [], ss, _, _, hp, h => by
    simp [printTys] at hp
    subst hp
    simp at h
  | t :: ts, ss, i, s, hp, hi => by
    rcases hs : printTy N t with _ | st <;> rcases hss : printTys N ts with _ | ss' <;>
      simp [printTys, hs, hss] at hp
    subst hp
    cases i with
    | zero =>
      simp at hi
      subst hi
      exact ⟨t, rfl, hs⟩
    | succ i => exact print_ty_at N ts ss' i s hss (by simpa using hi)

theorem tupleOf_plain (ts : List Ty) (cs : List (Option String × Ty)) (hsnd : cs.map (·.2) = ts)
    (hfst : ∀ x ∈ cs.dropLast, x.1 = none) : tupleOf cs = some (.TupleType ts) := by
  rcases List.eq_nil_or_concat cs with rfl | ⟨init, ⟨nm, U⟩, rfl⟩
  · subst hsnd
    rfl
  · rw [List.concat_eq_append] at *
    rw [List.dropLast_concat] at hfst
    have h : init.reverse.all (·.1.isNone) = true := by
      rw [List.all_eq_true]
      intro x hx
      rw [hfst x (List.mem_reverse.1 hx)]
      rfl
    simp only [tupleOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, h, ite_true, hsnd]
    rfl

theorem mapM_named (f : Option String × Ty → Option Param)
    (hf : ∀ y T, f (some y, T) = some (.Param y T)) : ∀ (ps : List Param),
    (ps.map fun | .Param x T => (some x, T)).mapM f = some ps
  | [] => rfl
  | .Param x T :: qs => by
    have ih := mapM_named f hf qs
    simp [List.mapM_cons, hf, ih]

/-- The sort of the elements of bags reads back wherever the sort does, for a type that isn't a tuple, a
dependent tuple or a refinement (`elemOk_tuple`, `elemOk_refinement`). -/
theorem elemOk_of {N : Names} {c : Ctx} {B : List String} {n : Nat} {t : Ty}
    (hs : ∀ xs, printTy N t ≠ some (.expr (.atom "Tuple" :: xs)))
    (hr : isRefinement t = false) (hok : TyOk N c B n t) (h : Reads N c B n t) :
    ElemOk N c B (n + 1) t := by
  intro s hp
  have hpl := (plain_print N c B n t s hok hr hp).2
  rw [← h s hp]
  unfold readElemTy
  split
  · exact absurd hp (hs _)
  · exact absurd rfl (hpl _ _ _)
  · rfl

/-- `elemOk_of` for a tuple, by its components. -/
theorem elemOk_tuple {N : Names} {c : Ctx} {B : List String} {n : Nat} {ts : List Ty}
    (hts : ∀ t ∈ ts, ElemOk N c B n t) (h : Reads N c B n (.TupleType ts)) :
    ElemOk N c B (n + 1) (.TupleType ts) := by
  intro s hp
  have hr := h s hp
  rcases hss : printTys N ts with _ | ss <;> simp [printTy, hss] at hp
  subst hp
  simp only [readElemTy, hr, read_tysWith N _ ts ss hts hss]
  split <;> rfl

/-- `elemOk_of` for a refinement, by its base. -/
theorem elemOk_refinement {N : Names} {c : Ctx} {B : List String} {n : Nat} {x : Id} {t : Ty}
    {p : Expr} (ht : ElemOk N c B n t) (h : Reads N c B (n + 1) (.RefinementType x t p)) :
    ElemOk N c B (n + 1) (.RefinementType x t p) := by
  intro s hp
  have hr := h s hp
  rcases hs : printTy N t with _ | st <;> rcases hq : printExpr N p with _ | sq <;>
    simp [printTy, hs, hq] at hp
  subst hp
  rw [readSortTy_refined] at hr
  simp only [readElemTy, ht st hs]
  rcases hb : readSortTy c B n st with _ | b <;>
    rcases hpr : readPred c (readSortTy c B n) sq with _ | q <;> simp [hb, hpr] at hr ⊢
  exact hr.2

theorem read_printTy_aux (N : Names) (c : Ctx) (B : List String) :
    ∀ (n : Nat) (t : Ty), TyOk N c B n t → Reads N c B n t := by
  intro n
  induction n with
  | zero => intro t h; exact h.elim
  | succ n ih =>
    intro t hok s hp
    cases t with
    | IntegerType => simp [printTy] at hp; subst hp; rfl
    | BooleanType => simp [printTy] at hp; subst hp; rfl
    | UnitType => simp [printTy] at hp; subst hp; rfl
    | CharType => simp [printTy] at hp; subst hp; rfl
    | RealType => simp [printTy] at hp; subst hp; rfl
    | StringType => simp [printTy] at hp; subst hp; rfl
    | RoundingModeType => simp [printTy] at hp; subst hp; rfl
    | PropType => exact hok.elim
    | BVType sg w =>
      simp only [TyOk] at hok
      have hd := digits_repr w.toNat
      have hw : (w.toNat : Int) = w := by omega
      cases sg <;> simp [printTy, num] at hp <;> subst hp
      · show (if !(Nat.repr w.toNat).isEmpty && (Nat.repr w.toNat).all Char.isDigit then
          some (Ty.BVType false ((Nat.repr w.toNat).toNat! : Int)) else none) = _
        rw [hd.1, hd.2.1, hd.2.2, hw]
        rfl
      · show (if !(Nat.repr w.toNat).isEmpty && (Nat.repr w.toNat).all Char.isDigit then
          some (Ty.BVType true ((Nat.repr w.toNat).toNat! : Int)) else none) = _
        rw [hd.1, hd.2.1, hd.2.2, hw]
        rfl
    | FPType e m =>
      simp only [TyOk] at hok
      have he := digits_repr e.toNat
      have hm := digits_repr m.toNat
      have h1 : (e.toNat : Int) = e := by omega
      have h2 : (m.toNat : Int) = m := by omega
      simp [printTy, num] at hp
      subst hp
      show (if !(Nat.repr e.toNat).isEmpty && (Nat.repr e.toNat).all Char.isDigit &&
          !(Nat.repr m.toNat).isEmpty && (Nat.repr m.toNat).all Char.isDigit then
          some (Ty.FPType ((Nat.repr e.toNat).toNat! : Int) ((Nat.repr m.toNat).toNat! : Int))
          else none) = _
      rw [he.1, he.2.1, he.2.2, hm.1, hm.2.1, hm.2.2, h1, h2]
      rfl
    | TypeParameter a =>
      simp only [TyOk] at hok
      obtain ⟨hn, hk, h⟩ := hok
      simp [printTy] at hp
      subst hp
      rw [readSortTy_sym c B n hn]
      by_cases hb : (B.contains a || c.params.contains a) = true
      · simp only [hb, ite_true]
      · simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hb
        rcases h with h | h | hu
        · exact absurd h hb.1
        · exact absurd h hb.2
        · simp [hb.1, hb.2, hu]
    | ADTType a ts =>
      simp only [TyOk] at hok
      obtain ⟨hn, hk, hid, hts, h0, hel⟩ := hok
      rcases hss : printTys N ts with _ | ss <;> simp [printTy, hss] at hp
      subst hp
      have hr : ss.mapM (if bagSort (c.table.id (N.sort a)) then readElemTy c B n
          else readSortTy c B n) = some ts := by
        rw [hid]
        cases hb : bagSort a with
        | true => exact read_tysWith N (readElemTy c B n) ts ss (hel hb) hss
        | false => exact read_tysWith N (readSortTy c B n) ts ss (fun u hu => ih u (hts u hu)) hss
      cases ss with
      | nil =>
        have : ts = [] := by simpa using hr.symm
        subst this
        have h0 := h0 rfl
        rw [appOrAtom, readSortTy_sym c B n hn]
        simp [h0.1, h0.2, hk, hid]
      | cons x xs =>
        rw [appOrAtom, readSortTy_app c B n hn _ hk, hr, hid]
        · rfl
        · simp
    | SetType u =>
      simp only [TyOk] at hok
      rcases hs : printTy N u with _ | su <;> simp [printTy, hs] at hp
      subst hp
      rw [readSortTy_set, ih u hok su hs]
      rfl
    | BagType u =>
      simp only [TyOk] at hok
      rcases hs : printTy N u with _ | su <;> simp [printTy, hs] at hp
      subst hp
      rw [readSortTy_bag, hok.2 su hs]
      rfl
    | MapType k v =>
      simp only [TyOk] at hok
      rcases hk : printTy N k with _ | sk <;> rcases hv : printTy N v with _ | sv <;>
        simp [printTy, hk, hv] at hp
      subst hp
      rw [readSortTy_map, ih k hok.1 sk hk, ih v hok.2 sv hv]
      rfl
    | RefinementType y b p =>
      simp only [TyOk] at hok
      rcases hb : printTy N b with _ | sb <;> rcases hq : printExpr N p with _ | sq <;>
        simp [printTy, hb, hq] at hp
      subst hp
      rw [readSortTy_refined, ih b hok.1 sb hb, hok.2 sq hq]
      rfl
    | TupleType ts =>
      simp only [TyOk] at hok
      obtain ⟨hts, hr⟩ := hok
      rcases hss : printTys N ts with _ | ss <;> simp [printTy, hss] at hp
      subst hp
      rw [readSortTy_tuple]
      have key : ∀ (us : List Ty) (ss : List Sexp),
          (∀ u ∈ us, CompOk N c B n (TyOk N c B n) u) →
          (∀ u ∈ us.dropLast, isRefinement u = false) → printTys N us = some ss →
          ∃ cs, ss.mapM (readComp c B n) = some cs ∧ cs.map (·.2) = us ∧
            ∀ x ∈ cs.dropLast, x.1 = none := by
        intro us
        induction us with
        | nil =>
          intro ss _ _ h
          simp [printTys] at h
          subst h
          exact ⟨[], rfl, rfl, by simp⟩
        | cons u us ihu =>
          intro ss hus hur h
          rcases hs : printTy N u with _ | su <;> rcases hss' : printTys N us with _ | ss' <;>
            simp [printTys, hs, hss'] at h
          subst h
          obtain ⟨cs, h1, h2, h3⟩ := ihu ss' (fun v hv => hus v (by simp [hv]))
            (fun v hv => hur v (by
              cases us with
              | nil => simp at hv
              | cons w ws => simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hv)) hss'
          obtain ⟨nm, hc1, hc2⟩ := read_comp N c B n u su (hus u (by simp)) ih hs
          refine ⟨(nm, u) :: cs, by simp [List.mapM_cons, hc1, h1], by simp [h2], ?_⟩
          intro x hx
          cases cs with
          | nil => simp at hx
          | cons d ds =>
            simp only [List.dropLast_cons_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · refine hc2 (hur u ?_)
              cases us with
              | nil => simp at h2
              | cons w ws => simp
            · exact h3 x hx
      obtain ⟨cs, h1, h2, h3⟩ := key ts ss hts hr hss
      rw [h1]
      exact tupleOf_plain ts cs h2 h3
    | FunctionType ts u =>
      simp only [TyOk] at hok
      obtain ⟨hts, hu, hm⟩ := hok
      rcases hss : printTys N ts with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      rw [readSortTy_arrow]
      have hno : (ss ++ [su]).dropLast.zipIdx.any
          (fun (p, i) => namedSort (ss ++ [su]) i p) = false := by
        rw [List.dropLast_concat, List.any_eq_false]
        rintro ⟨x, i⟩ hx
        rw [List.mem_zipIdx_iff_getElem?] at hx
        obtain ⟨v, hv, hpv⟩ := print_ty_at N ts ss i x hss hx
        have hok := hts v (List.mem_of_getElem? hv)
        by_cases hrv : isRefinement v = false
        · simp [namedSort_plain _ _ (plain_print N c B n v x hok hrv hpv)]
        · cases v <;> simp [isRefinement] at hrv
          rename_i y b p
          rcases hb : printTy N b with _ | sb <;> rcases hq : printExpr N p with _ | sq <;>
            simp [printTy, hb, hq] at hpv
          subst hpv
          have := hm i y b p hv ss su hss hsu
          simpa [namedSort] using this
      rw [hno]
      have hr := read_tys N c B n (ts ++ [u]) (ss ++ [su])
        (fun v hv => by
          rcases List.mem_append.1 hv with hv | hv
          · exact ih v (hts v hv)
          · rw [List.mem_singleton] at hv
            subst hv
            exact ih v hu)
        (by
          have : ∀ (us : List Ty) (ss : List Sexp), printTys N us = some ss →
              printTys N (us ++ [u]) = some (ss ++ [su]) := by
            intro us
            induction us with
            | nil => intro ss h; simp [printTys] at h; subst h; simp [printTys, hsu]
            | cons w ws ihw =>
              intro ss h
              rcases hw : printTy N w with _ | sw <;> rcases hws : printTys N ws with _ | sws <;>
                simp [printTys, hw, hws] at h
              subst h
              simp [printTys, hw, ihw sws hws]
          exact this ts ss hss)
      simp [hr]
    | PiType ps u =>
      simp only [TyOk] at hok
      obtain ⟨hps, hu, i, x, T, hi, hnamed⟩ := hok
      rcases hss : printBinders N ps with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      rw [readSortTy_arrow]
      obtain ⟨_, hd, _⟩ := read_binders N c B n ih ps ss hps hss
      have hyes : (ss ++ [su]).dropLast.zipIdx.any
          (fun (p, i) => namedSort (ss ++ [su]) i p) = true := by
        rw [List.dropLast_concat, List.any_eq_true]
        obtain ⟨s, hs, hps'⟩ := print_binder_at N ps ss i _ hss hi
        refine ⟨(s, i), List.mem_zipIdx_iff_getElem?.2 hs, ?_⟩
        have h := (read_binder N c B n x T s (hps _ (List.mem_of_getElem? hi)) ih hps').2.2
        show namedSort (ss ++ [su]) i s = true
        rw [h]
        rcases hnamed with hnamed | hnamed
        · simp [hnamed]
        · simp only [Bool.or_eq_true]
          exact .inr (hnamed ss su hss hsu)
      rw [hyes]
      simp [hd, ih u hu su hsu]
    | SigmaType ps u =>
      simp only [TyOk] at hok
      obtain ⟨hps, hu, hne⟩ := hok
      rcases hss : printBinders N ps with _ | ss <;> rcases hsu : printTy N u with _ | su <;>
        simp [printTy, hss, hsu] at hp
      subst hp
      rw [readSortTy_tuple]
      obtain ⟨hc, _, _⟩ := read_binders N c B n ih ps ss hps hss
      obtain ⟨nm, hl, _⟩ := read_comp N c B n u su hu ih hsu
      have : (ss ++ [su]).mapM (readComp c B n) =
          some ((ps.map fun | .Param x T => (some x, T)) ++ [(nm, u)]) := by
        simp [List.mapM_append, hc, hl]
      rw [this]
      have hnn : ((ps.map fun | .Param x T => (some x, T)).reverse.all
          (fun x : Option String × Ty => x.1.isNone)) = false := by
        cases ps with
        | nil => exact absurd rfl hne
        | cons q qs => cases q; simp
      simp only [Option.bind_some, tupleOf, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, hnn, List.reverse_reverse]
      rw [mapM_named]
      · rfl
      · intros
        rfl

/-- **The sort that a type is printed as reads back as the type**, where `TyOk` holds. -/
theorem read_printTy {N : Names} {c : Ctx} {B : List String} {n : Nat} {t : Ty} {s : Sexp}
    (hok : TyOk N c B n t) (hp : printTy N t = some s) : readSortTy c B n s = some t :=
  read_printTy_aux N c B n t hok s hp

/-- A type of a parameter of a lambda or a quantifier reads back where `TyOk` holds, as the round
trip of expressions asks (`ExprOk`). -/
theorem paramTyOk_of {N : Names} {c : Ctx} {t : Ty} {s : Sexp} (hok : TyOk N c [] 100 t)
    (hq : ∀ n, TyOk N { c with pred := fun p => (readExpr c n p).toOption } [] 100 t)
    (hp : printTy N t = some s) : ParamTyOk N c t :=
  ⟨s, hp, by simp [paramTyOf, read_printTy hok hp],
    fun n => by simp [paramTyOf, read_printTy (hq n) hp]⟩

/-- **The type that a type argument is printed as reads back as the type**, where `TyOk` holds. -/
theorem tyOf_print {N : Names} {c : Ctx} {t : Ty} {s : Sexp}
    (hok : TyOk N c [] 100 t) (hp : printTy N t = some s) : tyOf c s = some t := by
  have hr := read_printTy hok hp
  cases s with
  | atom a => simp [tyOf, hr]
  | expr xs => simpa [tyOf] using hr

/-- A type argument of a call reads back where `TyOk` holds, as the round trip of expressions asks
(`ExprOk`). -/
theorem tyArgOk_of {N : Names} {c : Ctx} {t : Ty} {s : Sexp}
    (hok : TyOk N c [] 100 t) (hp : printTy N t = some s) : TyArgOk N c t :=
  ⟨s, hp, tyOf_print hok hp⟩

/-! ## The definitions of functions -/

def paramId : Param → Id
  | .Param x _ => x

def paramTy : Param → Ty
  | .Param _ t => t

/-- The command that defines the function `f`, as `tip.Printer.declareFunction` makes it
(`define-fun`, or `define-fun-rec` where it is recursive, with `par` where it has type parameters)
and scala-smtlib prints it, with the sorts that `smtlib3.Printer.sortOf` prints. -/
def printDefine (N : Names) (kw : String) (f : Id) (tps : List String) (ps : List Param) (ret : Ty)
    (body : Expr) : Option Sexp := do
  let ps ← printSorteds N ps
  let ret ← printTy N ret
  let body ← printExpr N body
  match tps with
  | [] => pure (.expr [.atom kw, .atom (N.fn f), .expr ps, ret, body])
  | _ => pure (.expr [.atom kw, .expr [.atom "par", .expr (tps.map .atom),
      .expr [.atom (N.fn f), .expr ps, ret, body]]])

/-- The type of the elements in the body of a function with the type parameters `tps`. -/
def defElem (elem : Option Ty) : List String → Option Ty
  | [] => elem
  | [a] => some (.TypeParameter a)
  | _ => none

/-- What `funsOf` reads a function with. -/
def defCtx (c : Ctx) (tps : List String) (ps : List Param) (sorts : List Sexp) : Ctx :=
  { c with table := { c.table with sorts := (ps.map paramId).zip sorts ++ c.table.sorts },
           params := tps ++ c.params, elem := defElem c.elem tps }

theorem printSorteds_eq (N : Names) : ∀ (ps : List Param) (ss : List Sexp),
    printTys N (ps.map paramTy) = some ss →
      printSorteds N ps = some (((ps.map paramId).zip ss).map fun q => .expr [.atom q.1, q.2]) ∧
        ss.length = ps.length
  | [], ss, h => by
    simp [printTys] at h
    subst h
    exact ⟨rfl, rfl⟩
  | .Param x t :: ps, ss, h => by
    rcases hs : printTy N t with _ | s <;> rcases hss : printTys N (ps.map paramTy) with _ | ss' <;>
      simp [printTys, paramTy, hs, hss] at h
    subst h
    have ih := printSorteds_eq N ps ss' hss
    simp [printSorteds, printSorted, hs, ih.1, ih.2, paramId]

theorem sorts_of_params : ∀ (xs : List Id) (ss : List Sexp), xs.length = ss.length →
    ((xs.zip ss).map fun q => Sexp.expr [.atom q.1, q.2]).mapM
      (fun | .expr [.atom p, sort] => some (p, sort) | _ => none) = some (xs.zip ss) ∧
    (xs.zip ss).map (·.1) = xs ∧ (xs.zip ss).map (·.2) = ss
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, s :: ss, h => by
    have ih := sorts_of_params xs ss (by simpa using h)
    simp [List.mapM_cons, ih.1, ih.2.1, ih.2.2]

/-- A command other than `define-funs-rec` is left as it is by `splitFuns`. -/
theorem splitFuns_one {kw : String} (hkw : kw ≠ "define-funs-rec") (rest : List Sexp) :
    splitFuns (.expr (.atom kw :: rest)) = [.expr (.atom kw :: rest)] := by
  unfold splitFuns
  split
  · rename_i h
    simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at h
    exact absurd h.1 hkw
  · rfl

/-- The functions of definitions are those of each. -/
theorem funsOf_eq (c : Ctx) : ∀ (defs : List Sexp),
    funsOf c defs = defs.flatMap fun d => funsOf c [d]
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, ← funsOf_eq c ds]
    simp only [funsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_append]

theorem flatMap_self {α : Type} (f : α → List α) :
    ∀ (l : List α), (∀ x ∈ l, f x = [x]) → l.flatMap f = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, h x (by simp), flatMap_self f l (fun y hy => h y (by simp [hy]))]
    rfl

/-- **A printed definition of a function reads back**: its name, type parameters and parameters,
the sorts of its parameters and its result as printed, which read back as their types where `TyOk`
holds (`read_tys`, `read_printTy`, `tyOf_print`), and its body as printed, which reads back by the
round trip of expressions. -/
theorem funsOf_print (N : Names) (c : Ctx) (kw : String)
    (hkw : kw = "define-fun" ∨ kw = "define-fun-rec") (f : Id) (tps : List String)
    (ps : List Param) (ret : Ty) (body : Expr) (sorts : List Sexp) (rs bs : Sexp)
    (hps : printTys N (ps.map paramTy) = some sorts) (hr : printTy N ret = some rs)
    (hb : printExpr N body = some bs) (hn : c.table.id (N.fn f) = f) :
    ∃ d, printDefine N kw f tps ps ret body = some d ∧
      funsOf c [d] = [⟨f, tps, ps.map paramId, bs, defCtx c tps ps sorts, sorts, rs⟩] := by
  obtain ⟨hsorted, hlen⟩ := printSorteds_eq N ps sorts hps
  obtain ⟨h1, h2, h3⟩ := sorts_of_params (ps.map paramId) sorts (by simp [hlen])
  have hdef : (kw == "define-fun" || kw == "define-fun-rec") = true := by
    rcases hkw with rfl | rfl <;> rfl
  have hne : kw ≠ "define-funs-rec" := by rcases hkw with rfl | rfl <;> decide
  cases tps with
  | nil =>
    refine ⟨_, by simp [printDefine, hsorted, hr, hb]; rfl, ?_⟩
    simp only [funsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, splitFuns_one hne,
      List.filterMap_cons, List.filterMap_nil, hdef, ite_true]
    erw [h1]
    simp [defCtx, defElem, hn, h2, h3]
  | cons a tps =>
    refine ⟨_, by simp [printDefine, hsorted, hr, hb]; rfl, ?_⟩
    have ht : ∀ l : List String,
        (l.map Sexp.atom).filterMap (fun | .atom a => some a | _ => none) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [ih]
    have ha := ht (a :: tps)
    simp only [List.map_cons] at ha
    simp only [funsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, splitFuns_one hne,
      List.filterMap_cons, List.filterMap_nil, hdef, ite_true]
    erw [h1]
    simp only [List.filterMap_cons] at ha
    cases tps <;> simp_all [defCtx, defElem]
    exact ht _

/-! ## The definitions of mutually recursive functions -/

/-- The signature of a function of mutually recursive functions, as `FunDec` or `FunDecPar`
prints it: `(f ((x S) …) R)`, or `(par (A …) (f ((x S) …) R))` where it has type parameters. -/
def printDec (N : Names) (f : Id) (tps : List String) (ps : List Param) (ret : Ty) :
    Option Sexp := do
  let ps ← printSorteds N ps
  let ret ← printTy N ret
  match tps with
  | [] => pure (.expr [.atom (N.fn f), .expr ps, ret])
  | _ => pure (.expr [.atom "par", .expr (tps.map .atom), .expr [.atom (N.fn f), .expr ps, ret]])

/-- The command that defines the mutually recursive functions `fs`, each with its name, its type
parameters, its parameters, its result type and its body, as `tip.Printer.declareFunction` makes
it for a strongly connected component of several functions: `DefineFunsRec`, or
`DefineFunsRecPar` where one of them has type parameters, which scala-smtlib prints alike, as
`(define-funs-rec (F₁ … Fₙ) (b₁ … bₙ))` of their signatures (`printDec`) and their bodies. -/
def printDefineFuns (N : Names) (fs : List (Id × List String × List Param × Ty × Expr)) :
    Option Sexp := do
  let decs ← fs.mapM fun f => printDec N f.1 f.2.1 f.2.2.1 f.2.2.2.1
  let bodies ← fs.mapM fun f => printExpr N f.2.2.2.2
  pure (.expr [.atom "define-funs-rec", .expr decs, .expr bodies])

/-- The definition of one function of the group, as `define-fun-rec`. -/
def printRec (N : Names) (f : Id × List String × List Param × Ty × Expr) : Option Sexp :=
  printDefine N "define-fun-rec" f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2

/-- The definition that `splitFuns` makes of a printed signature and a printed body is that of
the function alone, where the symbol of a function without type parameters isn't `par`. -/
theorem recDef_print (N : Names) (f : Id) (tps : List String) (ps : List Param) (ret : Ty)
    (body : Expr) (dec b : Sexp) (hpar : tps = [] → N.fn f ≠ "par")
    (hd : printDec N f tps ps ret = some dec) (hb : printExpr N body = some b) :
    recDef dec b = printDefine N "define-fun-rec" f tps ps ret body := by
  rcases hps : printSorteds N ps with _ | ss <;> rcases hr : printTy N ret with _ | rs <;>
    simp [printDec, hps, hr] at hd
  cases tps with
  | nil =>
    simp only [Option.some.injEq] at hd
    subst hd
    have : N.fn f ≠ "par" := hpar rfl
    rw [show printDefine N "define-fun-rec" f [] ps ret body =
        some (.expr [.atom "define-fun-rec", .atom (N.fn f), .expr ss, rs, b]) by
      simp [printDefine, hps, hr, hb]]
    unfold recDef
    split
    · rename_i h
      simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at h
      exact absurd h.1 this
    · rename_i h
      simp only [Sexp.expr.injEq, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      rfl
    · rename_i h
      exact absurd rfl (h _ _ _)
  | cons a tps =>
    simp only [Option.some.injEq] at hd
    subst hd
    simp [printDefine, hps, hr, hb, recDef]

theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    rcases hx : f x with _ | y <;> rcases hxs : xs.mapM f with _ | ys' <;>
      simp [List.mapM_cons, hx, hxs] at h
    subst h
    simp [mapM_length f xs ys' hxs]

theorem mem_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp at h; subst h; simp at hy
  | x :: xs, ys, h, y, hy => by
    rcases hx : f x with _ | z <;> rcases hxs : xs.mapM f with _ | zs <;>
      simp [List.mapM_cons, hx, hxs] at h
    subst h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, hx⟩
    · obtain ⟨w, hw, hfw⟩ := mem_of_mapM f xs zs hxs y hy
      exact ⟨w, by simp [hw], hfw⟩

/-- **A printed definition of mutually recursive functions defines the functions as their
definitions one by one do**: `splitFuns` makes the definition of each of its functions, as
`printRec` prints it, where the symbol of each function without type parameters isn't `par`
(which no symbol of Inox is, `NameOk`), so that `funsOf` reads them as it reads those definitions
(`funsOf_print`). -/
theorem splitFuns_print (N : Names) (fs : List (Id × List String × List Param × Ty × Expr))
    (d : Sexp) (hpar : ∀ f ∈ fs, f.2.1 = [] → N.fn f.1 ≠ "par")
    (hp : printDefineFuns N fs = some d) :
    ∃ ds, fs.mapM (printRec N) = some ds ∧ splitFuns d = ds := by
  rcases hdecs : fs.mapM (fun f => printDec N f.1 f.2.1 f.2.2.1 f.2.2.2.1) with _ | decs <;>
    rcases hbs : fs.mapM (fun f => printExpr N f.2.2.2.2) with _ | bodies <;>
    simp [printDefineFuns, hdecs, hbs] at hp
  subst hp
  have hl : (decs.length == bodies.length) = true := by
    simp [mapM_length _ _ _ hdecs, mapM_length _ _ _ hbs]
  simp only [splitFuns, hl, ite_true]
  induction fs generalizing decs bodies with
  | nil =>
    simp at hdecs hbs
    subst hdecs hbs
    exact ⟨[], rfl, rfl⟩
  | cons f fs ih =>
    rcases hd : printDec N f.1 f.2.1 f.2.2.1 f.2.2.2.1 with _ | dec <;>
      rcases hds : fs.mapM (fun f => printDec N f.1 f.2.1 f.2.2.1 f.2.2.2.1) with _ | decs' <;>
      simp [List.mapM_cons, hd, hds] at hdecs
    rcases hb : printExpr N f.2.2.2.2 with _ | b <;>
      rcases hbs' : fs.mapM (fun f => printExpr N f.2.2.2.2) with _ | bodies' <;>
      simp [List.mapM_cons, hb, hbs'] at hbs
    subst hdecs hbs
    obtain ⟨ds, hds', hsplit⟩ := ih (fun g hg => hpar g (by simp [hg])) decs' hds bodies' hbs'
      (by simp [mapM_length _ _ _ hds, mapM_length _ _ _ hbs'])
    have hr := recDef_print N f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 dec b (hpar f (by simp)) hd hb
    rcases hpr : printRec N f with _ | r
    · simp only [printRec] at hpr
      rcases hpd : printDefine N "define-fun-rec" f.1 f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 with
        _ | x
      · rcases hps : printSorteds N f.2.2.1 with _ | ss <;>
          rcases hr' : printTy N f.2.2.2.1 with _ | rs <;>
          simp [printDec, hps, hr'] at hd
        cases htp : f.2.1 <;> simp [printDefine, hps, hr', hb, htp] at hpd
      · rw [hpd] at hpr; cases hpr
    · refine ⟨r :: ds, by simp [List.mapM_cons, hpr, hds'], ?_⟩
      rw [List.zip_cons_cons, List.filterMap_cons]
      simp only [printRec] at hpr
      rw [hr, hpr, hsplit]

/-- **The functions of a printed definition of mutually recursive functions read back** as those
of their definitions one by one: each as `funsOf_print` reads it, where the symbol of each
function without type parameters isn't `par`. -/
theorem funsOf_printDefineFuns (N : Names) (c : Ctx) (fs : List (Id × List String × List Param × Ty × Expr))
    (d : Sexp) (R : Id × List String × List Param × Ty × Expr → Fun)
    (hpar : ∀ f ∈ fs, f.2.1 = [] → N.fn f.1 ≠ "par")
    (hf : ∀ f ∈ fs, ∀ x, printRec N f = some x →
      funsOf c [x] = [R f])
    (hp : printDefineFuns N fs = some d) :
    funsOf c [d] = fs.map R := by
  obtain ⟨ds, hds, hsplit⟩ := splitFuns_print N fs d hpar hp
  have h1 : funsOf c [d] =
      funsOf c ds := by
    have hone : ∀ x ∈ ds, splitFuns x = [x] := by
      intro x hx
      obtain ⟨f, -, hfx⟩ := mem_of_mapM _ _ _ hds x hx
      simp only [printRec, printDefine] at hfx
      rcases hps : printSorteds N f.2.2.1 with _ | ss <;>
        rcases hr : printTy N f.2.2.2.1 with _ | rs <;>
        rcases hb : printExpr N f.2.2.2.2 with _ | b <;>
        simp [hps, hr, hb] at hfx
      cases htp : f.2.1 <;> simp only [htp] at hfx <;> simp only [Option.some.injEq] at hfx <;>
        subst hfx <;> exact splitFuns_one (by decide) _
    simp only [funsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hsplit,
      flatMap_self splitFuns ds hone]
  rw [h1, funsOf_eq]
  clear h1 hsplit hp
  induction fs generalizing ds with
  | nil => simp at hds; subst hds; rfl
  | cons f fs ih =>
    rcases hx : printRec N f with _ | x <;>
      rcases hxs : fs.mapM (printRec N) with _ | xs <;> simp [List.mapM_cons, hx, hxs] at hds
    subst hds
    rw [List.flatMap_cons, hf f (by simp) x hx,
      ih (fun g hg => hpar g (by simp [hg])) (fun g hg => hf g (by simp [hg])) xs hxs]
    rfl

/-! ## The declarations of datatypes -/

/-- A field of a constructor: `(sel S)`, with the symbol of the selector. -/
def printField (N : Names) : Param → Option Sexp
  | .Param x t => do pure (.expr [.atom (N.sel x), ← printTy N t])

/-- A constructor with its fields. -/
def printCtor (N : Names) (c : Id × List Param) : Option Sexp := do
  pure (.expr (.atom (N.ctor c.1) :: (← c.2.mapM (printField N))))

/-- The constructors of a datatype, under `par` where it has type parameters. -/
def printDecl (N : Names) (tps : List String) (ctors : List (Id × List Param)) : Option Sexp := do
  let cs ← ctors.mapM (printCtor N)
  match tps with
  | [] => pure (.expr cs)
  | _ => pure (.expr [.atom "par", .expr (tps.map .atom), .expr cs])

/-- The command that declares the datatypes `ds`, each with its type parameters and constructors,
as `smtlib3.Printer.declareDatatypes` makes it and `DeclareDatatypesWithPars` prints it. -/
def printDatatypes (N : Names) (ds : List (Id × List String × List (Id × List Param))) :
    Option Sexp := do
  let decls ← ds.mapM fun d => printDecl N d.2.1 d.2.2
  pure (.expr [.atom "declare-datatypes",
    .expr (ds.map fun d => .expr [.atom (N.sort d.1), num d.2.1.length]), .expr decls])

/-- The symbols of the constructors and the fields of a datatype stand for them in the table. -/
def CtorSyms (N : Names) (t : Table) (c : Id × List Param) : Prop :=
  t.id (N.ctor c.1) = c.1 ∧ ∀ q ∈ c.2, t.field (N.sel (paramId q)) = paramId q

theorem mapM_back {α β : Type} (f : α → Option β) (g : β → Option α) :
    ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, ∀ y, f x = some y → g y = some x) →
      xs.mapM f = some ys → ys.mapM g = some xs
  | [], ys, _, h => by
    simp at h
    subst h
    rfl
  | x :: xs, ys, hfg, h => by
    rcases hx : f x with _ | y <;> rcases hxs : xs.mapM f with _ | ys' <;>
      simp [List.mapM_cons, hx, hxs] at h
    subst h
    simp [List.mapM_cons, hfg x (by simp) y hx,
      mapM_back f g xs ys' (fun a ha => hfg a (by simp [ha])) hxs]

/-- What `sortsOf` reads the fields of a datatype with the type parameters `tps` with. -/
def declCtx (c : Ctx) (tps : List String) : Ctx :=
  { c with params := tps ++ c.params,
           pred := fun p => (readExpr { c with params := tps ++ c.params } 1000 p).toOption }

/-- A field of a constructor as `sortsOf` reads it. -/
def readField (c : Ctx) (tps : List String) : Sexp → Option Param
  | .expr [.atom f, s] => (readSortTy c tps 100 s).map (Param.Param (c.table.field f))
  | _ => none

/-- A constructor as `sortsOf` reads it. -/
def readCtor (c : Ctx) (tps : List String) : Sexp → Option (Id × List Param)
  | .expr (.atom k :: fields) => do
    let ps ← fields.mapM (readField c tps)
    pure (c.table.id k, ps)
  | _ => none

/-- The type parameters and the constructors of a declaration. -/
def declParts : Sexp → List String × List Sexp
  | .expr [.atom "par", .expr tps, .expr ctors] =>
    (tps.filterMap fun | .atom a => some a | _ => none, ctors)
  | .expr ctors => ([], ctors)
  | _ => ([], [])

theorem sortsOf_single (c : Ctx) (sort : String) (x decl : Sexp) :
    sortsOf c [.expr [.atom "declare-datatypes", .expr [.expr [.atom sort, x]], .expr [decl]]] =
    (((declParts decl).2.mapM (readCtor (declCtx c (declParts decl).1) (declParts decl).1)).map
      fun ctors => (c.table.id sort, (declParts decl).1, ctors)).toList := by
  simp only [sortsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem read_field (N : Names) (c : Ctx) (tps : List String) (q : Param) (s : Sexp)
    (hf : c.table.field (N.sel (paramId q)) = paramId q) (hty : TyOk N c tps 100 (paramTy q))
    (hp : printField N q = some s) : readField c tps s = some q := by
  obtain ⟨x, T⟩ := q
  rcases hs : printTy N T with _ | st <;> simp [printField, hs] at hp
  subst hp
  simp only [paramId] at hf
  simp only [paramTy] at hty
  simp [readField, read_printTy hty hs, hf]

theorem read_ctor (N : Names) (c : Ctx) (tps : List String) (k : Id × List Param) (s : Sexp)
    (hsyms : CtorSyms N c.table k) (hty : ∀ q ∈ k.2, TyOk N c tps 100 (paramTy q))
    (hp : printCtor N k = some s) : readCtor c tps s = some k := by
  rcases hfs : k.2.mapM (printField N) with _ | fs <;> simp [printCtor, hfs] at hp
  subst hp
  have := mapM_back (printField N) (readField c tps) k.2 fs
    (fun q hq y hy => read_field N c tps q y (hsyms.2 q hq) (hty q hq) hy) hfs
  simp [readCtor, this, hsyms.1]

theorem ctors_exprs (N : Names) (ctors : List (Id × List Param)) (cs : List Sexp)
    (h : ctors.mapM (printCtor N) = some cs) : ∀ s ∈ cs, ∃ xs, s = .expr xs := by
  induction ctors generalizing cs with
  | nil =>
    simp at h
    subst h
    simp
  | cons k ks ih =>
    rcases hk : printCtor N k with _ | s <;> rcases hks : ks.mapM (printCtor N) with _ | cs' <;>
      simp [List.mapM_cons, hk, hks] at h
    subst h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hfs : k.2.mapM (printField N) with _ | fs <;> simp [printCtor, hfs] at hk
      exact ⟨_, hk.symm⟩
    · exact ih cs' hks x hx

/-- The type parameters and the constructors of a printed declaration are those printed. -/
theorem declParts_print (N : Names) (tps : List String) (ctors : List (Id × List Param))
    (d : Sexp) (hp : printDecl N tps ctors = some d) :
    ∃ cs, ctors.mapM (printCtor N) = some cs ∧ declParts d = (tps, cs) := by
  rcases hcs : ctors.mapM (printCtor N) with _ | cs <;> simp [printDecl, hcs] at hp
  refine ⟨cs, rfl, ?_⟩
  cases tps with
  | nil =>
    simp at hp
    subst hp
    have hx := ctors_exprs N ctors cs hcs
    unfold declParts
    split
    · rename_i h
      injection h with h
      obtain ⟨_, e⟩ := hx (.atom "par") (by rw [h]; simp)
      cases e
    · rename_i h
      injection h with h
      rw [h]
    · rename_i h
      exact absurd rfl (h _)
  | cons a tps =>
    simp at hp
    subst hp
    have : ((a :: tps).map Sexp.atom).filterMap (fun | .atom a => some a | _ => none) = a :: tps := by
      generalize a :: tps = l
      induction l with
      | nil => rfl
      | cons b l ih => simp [ih]
    exact congrArg (·, cs) this

/-- **A printed datatype reads back as itself**: its type parameters, its constructors and their
fields with their types. -/
theorem sortsOf_print (N : Names) (c : Ctx) (s : Id)
    (tps : List String) (ctors : List (Id × List Param)) (d : Sexp)
    (hs : c.table.id (N.sort s) = s) (hsyms : ∀ k ∈ ctors, CtorSyms N c.table k)
    (hty : ∀ k ∈ ctors, ∀ q ∈ k.2, TyOk N (declCtx c tps) tps 100 (paramTy q))
    (hp : printDatatypes N [(s, tps, ctors)] = some d) :
    sortsOf c [d] = [(s, tps, ctors)] := by
  rcases hd : printDecl N tps ctors with _ | decl <;>
    simp [printDatatypes, List.mapM_cons, hd] at hp
  subst hp
  obtain ⟨cs, hcs, hparts⟩ := declParts_print N tps ctors decl hd
  have := mapM_back (printCtor N) (readCtor (declCtx c tps) tps) ctors cs
    (fun k hk y hy => read_ctor N (declCtx c tps) tps k y (hsyms k hk) (hty k hk) hy) hcs
  rw [sortsOf_single, hparts, this]
  simp [hs]

/-- The sorts of declarations are those of each. -/
theorem sortsOf_eq (c : Ctx) : ∀ (defs : List Sexp),
    sortsOf c defs = defs.flatMap fun d => sortsOf c [d]
  | [] => rfl
  | d :: ds => by
    rw [List.flatMap_cons, ← sortsOf_eq c ds]
    simp only [sortsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_append]

/-- `splitSorts` makes of a printed declaration of datatypes the declarations of each. -/
theorem splitSorts_print (N : Names) (ds : List (Id × List String × List (Id × List Param)))
    (d : Sexp) (hp : printDatatypes N ds = some d) :
    ∃ xs, ds.mapM (fun x => printDatatypes N [x]) = some xs ∧ splitSorts d = xs := by
  rcases hd : ds.mapM (fun d => printDecl N d.2.1 d.2.2) with _ | decls <;>
    simp [printDatatypes, hd] at hp
  subst hp
  have hl : ((ds.map fun d => Sexp.expr [.atom (N.sort d.1), num d.2.1.length]).length ==
      decls.length) = true := by
    simp [mapM_length _ _ _ hd]
  simp only [splitSorts, hl, ite_true]
  induction ds generalizing decls with
  | nil =>
    simp at hd
    subst hd
    exact ⟨[], rfl, rfl⟩
  | cons x ds ih =>
    rcases hx : printDecl N x.2.1 x.2.2 with _ | decl <;>
      rcases hds : ds.mapM (fun d => printDecl N d.2.1 d.2.2) with _ | decls' <;>
      simp [List.mapM_cons, hx, hds] at hd
    subst hd
    obtain ⟨xs, hxs, hsplit⟩ := ih decls' hds (by simp [mapM_length _ _ _ hds])
    have h1 : printDatatypes N [x] = some (.expr [.atom "declare-datatypes",
        .expr [.expr [.atom (N.sort x.1), num x.2.1.length]], .expr [decl]]) := by
      simp [printDatatypes, hx]
    refine ⟨.expr [.atom "declare-datatypes", .expr [.expr [.atom (N.sort x.1), num x.2.1.length]],
      .expr [decl]] :: xs, by simp [List.mapM_cons, h1, hxs], ?_⟩
    rw [List.map_cons, List.zip_cons_cons, List.map_cons, hsplit]

/-- **Printed datatypes read back as themselves**, those of a declaration of several datatypes as
those of each (`sortsOf_print`). -/
theorem sortsOf_prints (N : Names) (c : Ctx)
    (ds : List (Id × List String × List (Id × List Param))) (d : Sexp)
    (hs : ∀ x ∈ ds, c.table.id (N.sort x.1) = x.1)
    (hsyms : ∀ x ∈ ds, ∀ k ∈ x.2.2, CtorSyms N c.table k)
    (hty : ∀ x ∈ ds, ∀ k ∈ x.2.2, ∀ q ∈ k.2, TyOk N (declCtx c x.2.1) x.2.1 100 (paramTy q))
    (hp : printDatatypes N ds = some d) :
    sortsOf c [d] = ds := by
  obtain ⟨xs, hxs, hsplit⟩ := splitSorts_print N ds d hp
  have h1 : sortsOf c [d] = sortsOf c xs := by
    have hone : ∀ x ∈ xs, splitSorts x = [x] := by
      intro x hx
      obtain ⟨y, -, hy⟩ := mem_of_mapM _ _ _ hxs x hx
      rcases hdy : printDecl N y.2.1 y.2.2 with _ | decl <;>
        simp [printDatatypes, List.mapM_cons, hdy] at hy
      subst hy
      simp [splitSorts]
    simp only [sortsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, hsplit,
      flatMap_self splitSorts xs hone]
  rw [h1, sortsOf_eq]
  clear h1 hsplit hp
  induction ds generalizing xs with
  | nil => simp at hxs; subst hxs; rfl
  | cons y ds ih =>
    rcases hx : printDatatypes N [y] with _ | x <;>
      rcases hxs' : ds.mapM (fun x => printDatatypes N [x]) with _ | xs' <;>
      simp [List.mapM_cons, hx, hxs'] at hxs
    subst hxs
    rw [List.flatMap_cons, sortsOf_print N c y.1 y.2.1 y.2.2 x (hs y (by simp))
      (hsyms y (by simp)) (hty y (by simp)) hx,
      ih (fun z hz => hs z (by simp [hz])) (fun z hz => hsyms z (by simp [hz]))
        (fun z hz => hty z (by simp [hz])) xs' hxs']
    rfl

end Inox.InputPrint
