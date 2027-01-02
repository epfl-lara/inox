/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.ExtFo
public import Inox.Joined.KeptCalls
public import Inox.Joined.LetVals
public import Inox.Joined.PerRec
public import Inox.Joined.SelfRes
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
# Expressions that take functions with the same results to the same results

`sameB P GT N Γ e` checks that where the classes of the codes go by results, the values of `e` in
environments of values of one class are of one class (`evalSame_of_check`): evaluation keeps the
relation of functions by their results (`per_eval`), given what `Levels` asks of the lambdas and of
the functions that the evaluation comes to. The check finds both: the functions of a level are the
largest set whose bodies call only functions of the set, and have only lambdas of the level
(`callsFix`), and a lambda is of a level if its body is of the level below, and has a value wherever
its variables do (`valuedR`), which applies function values, and calls functions that have values by their
contracts (`KeptFns`), at functions where the evaluation of both, by the level below, keeps the relation
(`keepsIn`).

A function that calls itself in a lambda of its body, as `col(t) = z => col(left(t))(z) + ...`, is of no level. The closures of
such lambdas are related where all calls and lambdas are of one set (`recParts`, `per_of_rec`), if their function
values needn't terminate, and if function values that aren't of these lambdas, which the variables have and
uninterpreted functions give, take first-order arguments (`argTysL`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## The levels of a program -/

/-- What the check knows of functions (`KeptFnsOk`): the uninterpreted ones without type parameters whose
interpretations are the same as themselves as functions, with the types of their parameters and results, and
the functions of the program that have values at arguments that are the same as themselves, given their type
arguments and the types of the arguments. -/
structure KeptFns where
  unint : Id → Option (List Ty × Ty)
  call : Id → List Ty → List Ty → Bool

section
variable [ByResults] (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (N : KeptFns)

/-- Whether `T` is a type of functions whose function values needn't terminate (`ByResults.looses`). -/
def looseFn : Ty → Bool
  | .FunctionType Ts U => ByResults.looseT (.FunctionType Ts U)
  | _ => false

/-- The evaluation of `e` by the parts `Q` keeps the relation of functions by their results, at a type
that it speaks of, and whose function values terminate. -/
def keepsIn (Q : List (Id × Ty) → Parts) (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e && match tcE (pCs P) (pSs P) GT σ Γ e with
    | some T => perTy P T && !looseFn (erase T)
    | none => false

/-- The defined functions that `GT` has instances of. -/
def definedFns : List Id := GT.filterMap fun q => match q.1 with
  | .DefinedFun g => some g
  | .UninterpretedFun _ | .Assumption .. => none

/-- The instances of `GT` of the uninterpreted function `g` are of the types that `N` gives. -/
def unintIn (g : Id) : Bool := GT.all fun q => q.1 != .UninterpretedFun g ||
  q.2.1.isEmpty && match N.unint g with
    | some (Ts, U) => ebeqs Ts (erase_all q.2.2.1) && ebeq U (erase q.2.2.2)
    | none => false

/-- The evaluation of the calls of `g` keeps the relation: those of a function of `S`, or of an uninterpreted one
of `N`. -/
def callKept (S : List Id) (g : Id) : Bool :=
  (S.contains g || !(definedFns GT).contains g) && unintIn GT N g

/-- What `valuedR` takes to be rich: the expressions of `keepsIn`, the uninterpreted functions of `N` whose
interpretations terminate, and its functions that have values, where no type parameters are bound or the type
arguments mention none. -/
def keptRich (Q : List (Id × Ty) → Parts) : RichOn where
  expr := keepsIn P GT Q
  unint f As := match N.unint f with
    | some (Ts, U) => !looseFn (.FunctionType Ts U) && ebeqs As Ts
    | none => false
  call σ f θ As := (σ.isEmpty || θ.all closedErased) && N.call f θ As

/-- The parts of a level whose functions are `S`, and whose lambdas have bodies of the parts
`below`. -/
def mkParts (S : List Id) (below : Option (List (Id × Ty) → Parts)) (σ : List (Id × Ty)) : Parts where
  call := callKept GT N S
  ctor c := match ctorInv P c with
    | some g => callKept GT N S g
    | none => true
  lam Γ ps b := match below with
    | none => false
    | some Q =>
      let Γ' := (param_ids ps).zip (lamTys σ ps) ++ Γ
      match tcE (pCs P) (pSs P) GT σ Γ' b with
      | some U => perTys P (lamTys σ ps) && perTy P (erase U) &&
          partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ' b &&
          (looseFn (.FunctionType (lamTys σ ps) (erase U)) ||
            valuedR (pFs P) (pCs P) (pSs P) GT (keptRich P GT N Q) 1000 true σ {} Γ' b)
      | none => false
  prop := false
  unint := true

/-- The bodies of the instances of the function `g` are of the parts `Q`. -/
def bodiesOk (Q : List (Id × Ty) → Parts) (g : Id) : Bool :=
  GT.all fun q => q.1 != .DefinedFun g || match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tps ids _ _ body) =>
      partsOk (Q (tps.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tps.zip q.2.1)) (ids.zip q.2.2.1) body
    | _ => true

/-- The functions of `S` that are left once those whose bodies aren't of the parts that `S` gives
are taken away, until there are none; no function after `n` steps. -/
def callsFix (below : Option (List (Id × Ty) → Parts)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S => if S.all (bodiesOk P GT (mkParts P GT N S below)) then S
      else callsFix below n (S.filter (bodiesOk P GT (mkParts P GT N S below)))

/-- The functions of each of the levels, from the level `k` down to `0`. -/
def levelFns : Nat → List (List Id)
  | 0 => [callsFix P GT N none (GT.length + 1) (definedFns GT)]
  | k + 1 =>
    let L := levelFns k
    callsFix P GT N (some (partsAt L)) (GT.length + 1) (definedFns GT) :: L
where
  /-- The parts of the first level of `L`. -/
  partsAt : List (List Id) → List (Id × Ty) → Parts
    | [] => mkParts P GT N [] none
    | [S] => mkParts P GT N S none
    | S :: L => mkParts P GT N S (some (partsAt L))

/-- The parts of the evaluations of the level `k`. -/
def levelParts (k : Nat) : List (Id × Ty) → Parts := levelFns.partsAt P GT N (levelFns P GT N k)

/-- The number of the lambdas, nested through calls, that `sameB` follows. -/
def sameLevels : Nat := 10

/-! ### Functions that call themselves in lambdas -/

/-- Whether `T` is first-order, or is one of the types of `L` at `p`. -/
def argTyIn (L : List (Bool × Ty)) (p : Bool) (T : Ty) : Bool := perFo P T || L.any fun q => q.1 == p && ebeq q.2 T

/-- The types of the fields of the constructors of a datatype. -/
def sortFields (s : Id) (tps : List Ty) : List Ty := (pCs P).flatMap fun
  | .Constructor c _ _ => ((ctorTys (pCs P) (pSs P) s tps c).map erase_all).getD []

/-- The types that a type of `argTysL` needs there: of the parts, and of the parameters and results of functions. Function values that take
others that are no first-order values are of the types at `false` only. -/
def argTyParts (p : Bool) : Ty → Option (List (Bool × Ty))
  | .FunctionType Ts U => if p && !Ts.all (perFo P) then none else some ((p, U) :: Ts.map (true, ·))
  | .TupleType Ts => some (Ts.map (p, ·))
  | .SetType T => some [(p, T)]
  | .MapType K V => if perFo P K then some [(p, V)] else none
  | .ADTType s tps => some ((sortFields P s tps).map (p, ·))
  | _ => none

/-- The types of `L` whose needs are in `L`. -/
def argTysStep (L : List (Bool × Ty)) : List (Bool × Ty) := L.filter fun q => match argTyParts P q.1 q.2 with
  | some Ts => Ts.all fun q' => argTyIn P L q'.1 q'.2
  | none => false

/-- The largest part of `L` whose types have their needs in it; none after `n` steps. -/
def argTysFix : Nat → List (Bool × Ty) → List (Bool × Ty)
  | 0, _ => []
  | n + 1, L => let L' := argTysStep P L
    if L'.length = L.length then L else argTysFix n L'

/-- `L` with what its types need, up to `n` steps. -/
def argTysGrow : Nat → List (Bool × Ty) → List (Bool × Ty) → List (Bool × Ty)
  | 0, L, _ => L
  | n + 1, L, new =>
    let next := (new.flatMap fun q => (argTyParts P q.1 q.2).getD []).foldl (fun acc q =>
      if argTyIn P (L ++ acc) q.1 q.2 then acc else acc ++ [q]) []
    if next.isEmpty then L else argTysGrow n (L ++ next) next

/-- The types of the variables of `Γ` and of the uninterpreted functions, and the result type `U`, with those that they need. -/
def argTysL (Γ : List (Id × Ty)) (U : Ty) : List (Bool × Ty) :=
  let L := (false, U) :: (Γ.map (true, erase ·.2) ++
    (GT.filter fun q => q.1 matches .UninterpretedFun _).map (true, erase ·.2.2.2))
  let L := argTysGrow P 100 L L
  argTysFix P (L.length + 1) L

/-- The uninterpreted function `g` takes first-order arguments, and gives values of types of `L`. -/
def unintFo (L : List (Bool × Ty)) (g : Id) : Bool := GT.all fun q => q.1 != .UninterpretedFun g ||
  (erase_all q.2.2.1).all (perFo P) && argTyIn P L true (erase q.2.2.2)

/-- The parts whose functions are `S`, and whose lambdas have function values that needn't terminate, and bodies of the parts, up to a
depth `k`. -/
def recParts (S : List Id) (L : List (Bool × Ty)) : Nat → List (Id × Ty) → Parts
  | k, σ =>
    let call g := callKept GT N S g && unintFo P GT L g
    { call := call
      ctor := fun c => match ctorInv P c with
        | some g => call g
        | none => true
      lam := match k with
        | 0 => fun _ _ _ => false
        | k + 1 => fun Γ ps b =>
          let Γ' := (param_ids ps).zip (lamTys σ ps) ++ Γ
          match tcE (pCs P) (pSs P) GT σ Γ' b with
          | some U => looseFn (.FunctionType (lamTys σ ps) (erase U)) &&
              partsOk (recParts S L k σ) (tcE (pCs P) (pSs P) GT σ) Γ' b
          | none => false
      prop := false
      unint := true }

/-- The number of the lambdas, nested in each other, that `recB` follows. -/
def recDepth : Nat := 10

/-- The functions of `S` that are left once those whose bodies aren't of the parts that `S` gives
are taken away, until there are none; no function after `n` steps. -/
def recFix (L : List (Bool × Ty)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S => if S.all (bodiesOk P GT (recParts P GT N S L recDepth)) then S
      else recFix L n (S.filter (bodiesOk P GT (recParts P GT N S L recDepth)))

/-- `sameB` of an expression of the type `U` where functions may call themselves in lambdas. -/
def recB (Γ : List (Id × Ty)) (e : Expr) (U : Ty) : Bool :=
  let L := argTysL P GT Γ (erase U)
  let S := recFix P GT N L (GT.length + 1) (definedFns GT)
  argTyIn P L false (erase U) && Γ.all (fun q => argTyIn P L true (erase q.2)) &&
    partsOk (recParts P GT N S L recDepth []) (tcE (pCs P) (pSs P) GT []) Γ e

/-- `e` has the same results in environments that bind functions with the same results
(`evalSame_of_check`). -/
def sameB (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  match tcE (pCs P) (pSs P) GT [] Γ e with
  | some U => perTy P (erase U) && (partsOk (levelParts P GT N sameLevels []) (tcE (pCs P) (pSs P) GT []) Γ e || recB P GT N Γ e U)
  | none => false

end

/-! ## The checks read the definitions of a program only -/

/-- A program of the functions `fs` and the datatypes `cs` and `ss`. -/
abbrev defsProg (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Program :=
  .Program fs cs ss [] .NoFunctionEquality .TotalFunctions

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}

mutual
theorem perTy_defs {fs' : List FunDef} :
    ∀ T, perTy (.Program fs' cs ss is fe ft) T = perTy (defsProg fs cs ss) T
  | .FunctionType Ts U => by simp only [perTy, perTys_defs (fs' := fs') Ts, perTy_defs (fs' := fs') U]
  | .TupleType Ts => by simp only [perTy, perTys_defs (fs' := fs') Ts]
  | .ADTType _ tps => by simp only [perTy, perFo, pCs, pSs, perTys_defs (fs' := fs') tps]; rfl
  | .MapType _ V => by simp only [perTy, perFo, pCs, pSs, perTy_defs (fs' := fs') V]
  | .SetType T => by simp only [perTy, perFo, pCs, pSs, perTy_defs (fs' := fs') T]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by
    simp only [perTy, perFo, pCs, pSs]
theorem perTys_defs {fs' : List FunDef} :
    ∀ Ts, perTys (.Program fs' cs ss is fe ft) Ts = perTys (defsProg fs cs ss) Ts
  | [] => by simp only [perTys]
  | T :: Ts => by simp only [perTys, perTy_defs (fs' := fs') T, perTys_defs (fs' := fs') Ts]
end

variable [ByResults] {GT : List (Callee × List Ty × List Ty × Ty)} {N : KeptFns}

theorem mkParts_defs (S : List Id) (below : Option (List (Id × Ty) → Parts)) :
    mkParts (.Program fs cs ss is fe ft) GT N S below = mkParts (defsProg fs cs ss) GT N S below := by
  funext σ
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  have h2 : perTys (.Program fs cs ss is fe ft) = perTys (defsProg fs cs ss) := funext perTys_defs
  have h3 : keepsIn (.Program fs cs ss is fe ft) GT = keepsIn (defsProg fs cs ss) GT := by
    unfold keepsIn; rw [h1]; rfl
  unfold mkParts keptRich
  rw [h1, h2, h3]
  rfl

theorem callsFix_defs (below : Option (List (Id × Ty) → Parts)) : ∀ (n : Nat) (S : List Id),
    callsFix (.Program fs cs ss is fe ft) GT N below n S = callsFix (defsProg fs cs ss) GT N below n S
  | 0, _ => rfl
  | n + 1, S => by
    have h : bodiesOk (.Program fs cs ss is fe ft) GT = bodiesOk (defsProg fs cs ss) GT := rfl
    simp only [callsFix, mkParts_defs, h, callsFix_defs below n]

theorem partsAt_defs : ∀ L : List (List Id),
    levelFns.partsAt (.Program fs cs ss is fe ft) GT N L = levelFns.partsAt (defsProg fs cs ss) GT N L
  | [] => by simp only [levelFns.partsAt, mkParts_defs]
  | [S] => by simp only [levelFns.partsAt, mkParts_defs]
  | S :: S' :: L => by simp only [levelFns.partsAt, mkParts_defs, partsAt_defs (S' :: L)]

theorem levelFns_defs : ∀ k : Nat,
    levelFns (.Program fs cs ss is fe ft) GT N k = levelFns (defsProg fs cs ss) GT N k
  | 0 => by simp only [levelFns, callsFix_defs]
  | k + 1 => by simp only [levelFns, callsFix_defs, levelFns_defs k, partsAt_defs]

theorem recParts_defs (S : List Id) (L : List (Bool × Ty)) : ∀ k : Nat,
    recParts (.Program fs cs ss is fe ft) GT N S L k = recParts (defsProg fs cs ss) GT N S L k
  | 0 => by
    funext σ
    have h1 : unintFo (.Program fs cs ss is fe ft) GT = unintFo (defsProg fs cs ss) GT := rfl
    simp only [recParts, h1]
    rfl
  | k + 1 => by
    funext σ
    have h1 : unintFo (.Program fs cs ss is fe ft) GT = unintFo (defsProg fs cs ss) GT := rfl
    simp only [recParts, h1, recParts_defs S L k]
    rfl

theorem recFix_defs (L : List (Bool × Ty)) : ∀ (n : Nat) (S : List Id),
    recFix (.Program fs cs ss is fe ft) GT N L n S = recFix (defsProg fs cs ss) GT N L n S
  | 0, _ => rfl
  | n + 1, S => by
    have h : bodiesOk (.Program fs cs ss is fe ft) GT = bodiesOk (defsProg fs cs ss) GT := rfl
    simp only [recFix, recParts_defs, h, recFix_defs L n]

omit [ByResults] in
theorem argTyParts_defs : argTyParts (.Program fs cs ss is fe ft) = argTyParts (defsProg fs cs ss) := by
  funext p T
  cases T <;> rfl

omit [ByResults] in
theorem argTysFix_defs : ∀ (n : Nat) (L : List (Bool × Ty)),
    argTysFix (.Program fs cs ss is fe ft) n L = argTysFix (defsProg fs cs ss) n L
  | 0, _ => rfl
  | n + 1, L => by
    have h : argTysStep (.Program fs cs ss is fe ft) = argTysStep (defsProg fs cs ss) := by
      funext L; unfold argTysStep; rw [argTyParts_defs]; rfl
    simp only [argTysFix, h, argTysFix_defs n]

omit [ByResults] in
theorem argTysGrow_defs : ∀ (n : Nat) (L new : List (Bool × Ty)),
    argTysGrow (.Program fs cs ss is fe ft) n L new = argTysGrow (defsProg fs cs ss) n L new
  | 0, _, _ => rfl
  | n + 1, L, new => by
    have h : argTyIn (.Program fs cs ss is fe ft) = argTyIn (defsProg fs cs ss) := rfl
    simp only [argTysGrow, argTyParts_defs, h, argTysGrow_defs n]

theorem recB_defs (Γ : List (Id × Ty)) (e : Expr) (U : Ty) :
    recB (.Program fs cs ss is fe ft) GT N Γ e U = recB (defsProg fs cs ss) GT N Γ e U := by
  have h : argTysL (.Program fs cs ss is fe ft) GT = argTysL (defsProg fs cs ss) GT := by
    funext Γ U; simp only [argTysL, argTysFix_defs, argTysGrow_defs]
  simp only [recB, h, recFix_defs, recParts_defs]
  rfl

theorem sameB_defs (Γ : List (Id × Ty)) (e : Expr) :
    sameB (.Program fs cs ss is fe ft) GT N Γ e = sameB (defsProg fs cs ss) GT N Γ e := by
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  unfold sameB
  simp only [h1, levelParts, partsAt_defs, levelFns_defs, recB_defs]
  rfl

end

variable [ByResults] {O : Oracle} {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} {N : KeptFns}

theorem callsFix_ok {below : Option (List (Id × Ty) → Parts)} : ∀ (n : Nat) (S : List Id),
    (callsFix P GT N below n S).all
      (bodiesOk P GT (mkParts P GT N (callsFix P GT N below n S) below)) = true
  | 0, _ => rfl
  | n + 1, S => by
    unfold callsFix
    split
    · assumption
    · exact callsFix_ok n _

theorem levelParts_zero : levelParts P GT N 0 =
    mkParts P GT N (callsFix P GT N none (GT.length + 1) (definedFns GT)) none := rfl

theorem levelParts_succ (k : Nat) : levelParts P GT N (k + 1) =
    mkParts P GT N (callsFix P GT N (some (levelParts P GT N k)) (GT.length + 1) (definedFns GT))
      (some (levelParts P GT N k)) := by
  have : ∃ S L, levelFns P GT N k = S :: L := by cases k <;> exact ⟨_, _, rfl⟩
  obtain ⟨S, L, h⟩ := this
  simp only [levelParts, levelFns, h, levelFns.partsAt]

/-! ## What the lambdas of a level give -/

/-- What the classes by results need of the oracle: the semantics gives the types that the link
tells the values of exactly to the values of a class (`ResTold`), and, where functions are total, the types
of the closures that it admits are determined. -/
structure ResultsOk (O : Oracle) (P : Program) : Prop where
  told : ResTold O P
  det : partFns P = false → TypesDetR O P

theorem ResultsOk.loose {O : Oracle} {P : Program} (h : ResultsOk O P) : ∀ T v,
    selfResTy ByResults.looses (pCs P) (pSs P) true T = true → perTy P T = true → erase T = T →
      TCV O P T v → PerS O P T v v := h.told.2

/-- The interpretation of each uninterpreted function of `N` is the same as itself as a function, at the types that
`N` gives, and its functions of the program have values. -/
structure KeptFnsOk (O : Oracle) (P : Program) (N : KeptFns) : Prop where
  unint : ∀ f Ts U, N.unint f = some (Ts, U) → perTy P (.FunctionType Ts U) = true ∧
    ∃ c, PerS O P (.FunctionType Ts U) c c ∧
      ∀ n xs r, apply O P true n c xs = .Ok r ↔ callInterp O P true n f [] [] xs = .Ok r
  call : ∀ f θ As, N.call f θ As = true → ∀ tys, tys = [] ∨ θ.all closedErased = true →
    ∀ xs, List.Forall₂ (fun T v => PerS O P T v v) As xs → ∃ n r, call O P true n f θ tys xs = .Ok r

omit [ByResults] in
theorem mem2_left {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 as as xs xs := by
  have key : ∀ {as bs : List Value} {x y : Value}, (x, y) ∈ as.zip bs → (x, x) ∈ as.zip as := by
    intro as
    induction as with
    | nil => intro bs x y h; simp at h
    | cons a as ih =>
      intro bs x y h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, and_self] at h ⊢
        exact h.imp And.left ih
  have : ∀ x ∈ xs, (x, x) ∈ as.zip as ∨ CE x x := fun x hx =>
    let ⟨_, _, h⟩ := h.1 x hx
    h.imp key fun h => ⟨rfl, h.2.1, h.2.1⟩
  exact ⟨fun x hx => ⟨x, hx, this x hx⟩, fun x hx => ⟨x, hx, this x hx⟩⟩

omit [ByResults] in
mutual
/-- A value that the typed relation relates to another is related to itself. -/
theorem trp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some (perLeaf S) → TRq Ws P l T a a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlp_left h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlp_left h e) heq hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hs) .., e => by cases e; exact hs.elim
  | _, _, _, _, _, .sem (hs := hs) h ha _, e => by
    cases e; exact .sem (hs := hs) ⟨h.1, perT_left h.2⟩ ha ha
  | _, _, _, _, _, .prop (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .any (hs := hs), e => by cases e; exact hs.2.elim
  | _, _, _, _, _, .clo (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .set h hok, e => .set (trep_left h e) ⟨hok.1, hok.1⟩
  | _, _, _, _, _, .bag (hsd := hs) h, e => .bag (hsd := hs) (trbp_left h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmp_left h e) (trp_left hd e) ⟨hok.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK hKc _ h hd hok, e =>
    .mapS hK hKc (.inr fun _ => Iff.rfl) (fun κ => trcp_left hK hKc (h κ) e) (trp_left hd e)
      ⟨⟨hok.1.1, hok.1.1⟩, hok.2.1, hok.2.1⟩
  | _, _, _, _, _, .setS hT hx _ h hm hok, e =>
    .setS hT hx hx (trep_left h e) (mem2_left hm) ⟨hok.1, hok.1⟩
  | _, _, _, _, _, .refine h, e => .refine (trp_left h e)
  | _, _, _, _, _, .perm hT hKc ha _ _, _ => .perm hT hKc ha ha rfl
  | _, _, _, _, _, .permK hT hKc ha _ _, _ => .permK hT hKc ha ha rfl

theorem trlp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value},
    TRLq Ws P l Ts xs ys → l = some (perLeaf S) → TRLq Ws P l Ts xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trlp_left t e)

theorem trep_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value},
    TREq Ws P l T xs ys → l = some (perLeaf S) → TREq Ws P l T xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trep_left t e)

theorem trbp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry},
    TRBq Ws P l T xs ys → l = some (perLeaf S) → TRBq Ws P l T xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trbp_left t e)

theorem trmp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry},
    TRMq Ws P l K V xs ys → l = some (perLeaf S) → TRMq Ws P l K V xs xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trp_left h e) (trp_left hv e) (trmp_left t e)

theorem trcp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → FoKeys P K → TRCq Ws P l K V d d' xs ys →
      l = some (perLeaf S) → TRCq Ws P l K V d d xs xs
  | _, _, _, _, _, _, _, _, _, _, .same h, e => .same (trmp_left h e)
  | _, _, _, _, _, _, _, _, hK, hKc, .left _ hk h, e =>
    .same (.cons (.perm hK hKc hk hk rfl) (trp_left h e) .nil)
  | _, _, _, _, _, _, _, _, _, _, .right .., _ => .same .nil
end

omit [ByResults] in
/-- An environment related to another is related to itself. -/
theorem tenvp_left {S : FnSpec O P} {Γ : List (Id × Ty)} {vs vs' : List Binding} (h : TEnvp S Γ vs vs') :
    TEnvp S Γ vs vs := by
  refine ⟨fun x T a _ ha hs => (by rw [ha] at hs; cases hs), fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  cases ha.symm.trans ha'
  rcases Inox.Canon.lookup_cases vs' x with ⟨b, h1⟩ | h1
  · exact trp_left (h.2.1 x T a b hx ha h1) rfl
  · exact absurd h1 (h.1 x T a hx ha)

omit [ByResults] in
theorem perL_self_of {S : FnSpec O P} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun T v => PerT S T v v) Ts xs → PerL S Ts xs xs
  | _, _, .nil => by simp only [PerL]
  | _, _, .cons h t => by simp only [PerL]; exact ⟨h, perL_self_of t⟩

/-- Where functions are total and the evaluation by the parts `Q` keeps the relation, the values that
are related to themselves are rich, but for function values that needn't terminate. -/
theorem rich_per [KeepsAdmitted O P] (hO : O.SoundRest) (hM : CallMono O P) (hGT : InstsIn P GT GT')
    (hN : KeptFnsOk O P N) {Q : List (Id × Ty) → Parts} (htot : TotalFns P)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) :
    Rich O P GT (keptRich P GT N Q) (fun T v => PerS O P T v v ∧ looseFn T = false)
      fun Γ vs => TEnvp (fnSpec O P) Γ vs vs where
  fo T _ hT hk hv := ⟨perT_self_fo hT hk hv, by
    cases T <;> first | rfl | simp [FoTy, foTy] at hT⟩
  nil := tenv_nil _ _
  bind Γ vs ids Ts xs bs hE hx hb := by
    have hxx := perL_self_of (hx.imp fun _ _ h => h.1)
    obtain ⟨bs', hb', h⟩ := tenv_bind hE (trlp_of_per hxx) hb
    cases hb.symm.trans hb'
    exact h
  trim Γ vs e hE := tenv_trim hE e
  call σ tys f θ As xs h h0 hx := by
    simp only [keptRich, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    exact hN.call f θ As h.2 tys (h.1.imp_left h0) xs (hx.imp fun _ _ h => h.1)
  eval σ Γ e T tys vs m v Γ0 vs0 hA hT hL hRt h0 hag _ hV hB hE hv := by
    simp only [keptRich, keepsIn, hT, Bool.and_eq_true] at hA
    obtain ⟨m', w, h, hw⟩ := hQ m σ Γ e T tys vs vs hT hE ⟨hV, hV⟩
      ⟨⟨Γ0, tys, vs0, vs0⟩, ⟨rfl, hRt, hRt⟩, by rw [leafParts_per]; exact lamsAt_parts.1 ⟨hL, hL⟩⟩ h0 hag
      ⟨hB, hB⟩ hA.1 v hv
    have hp : perTy P (erase T) = true := by rw [tcE_erased' hT]; exact hA.2.1
    rw [← tcE_erased' hT]
    have tc := fun m => tcva_eval_sub hO hM m hGT.gt hT hL hRt hV hB hag
    refine ⟨perT_left ((trq_iff_per hO _ hp ⟨tc m v hv, tc m' w (hw m' (Int.le_refl _))⟩).1 h), ?_⟩
    simpa only [Bool.not_eq_true'] using hA.2.2
  app Ts U w xs hw hx := by
    have hl := hw.2
    have hw := perT_fn hw.1
    obtain ⟨n, r, hr⟩ := (hw.2.2 xs xs (perL_self_of (hx.imp fun _ _ h => h.1))).1 ⟨htot, hl⟩
    exact ⟨r, n, hr⟩
  interp f As xs h hx := by
    simp only [keptRich] at h
    split at h
    swap
    · cases h
    next Ts U hf =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨-, c, hc, hi⟩ := hN.unint f Ts U hf
    rw [ebeqs_sound h.2] at hx
    obtain ⟨n, r, hr⟩ := ((perT_fn hc).2.2 xs xs (perL_self_of (hx.imp fun _ _ h => h.1))).1 ⟨htot, h.1⟩
    exact ⟨n, r, (hi n xs r).1 hr⟩

section
variable (hO : O.Sound) (hGT : InstsIn P GT GT') (hN : KeptFnsOk O P N) [KeepsAdmitted O P]
include hO hGT hN

/-- The closures of a lambda whose body always has a value have values at arguments that are related. -/
theorem clo_valued (hM : CallMono O P) {Q : List (Id × Ty) → Parts} (htot : TotalFns P)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (hv : valuedR (pFs P) (pCs P) (pSs P) GT (keptRich P GT N Q) 1000 true σ {}
      ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (h0 : σ = [] → tys = []) (hag : TyAgree σ tys) {vs vs' : List Binding}
    (hE : TEnvp (fnSpec O P) Γ vs vs') (hV : CtxV O P Γ vs) (hB : CtxBound Γ vs (.Lambda ps b))
    {U : Ty} (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U)
    (hC : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs))) {xs ys : List Value}
    (hxy : PerL (fnSpec O P) (lamTys σ ps) xs ys) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r := by
  have hlen : (param_ids ps).length = (lamTys σ ps).length := by
    simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  have hR : TRLp (fnSpec O P) (erase_all (lamTys σ ps)) xs ys := by
    rw [lamTys, erase_all_erase_all]; exact trlp_of_per hxy
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', -, hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE hR hbs
  have hx : TCVL O P (erase_all (lamTys σ ps)) xs := by
    rw [lamTys, erase_all_erase_all]; exact perL_tcvl hxy
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedR_sound (evalOk_of_sound hO) hGT.gt (rich_per hO.toSoundRest hM hGT hN htot hQ) _ _ h0 hag _ _ b _ hv
    ((EvalLams.apply hGT.ok (tcE_mono hGT.agree _ _ _ hU) hB hV hag (tcva_fn_cloAsk hC)).down hGT.agree) (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs)
    (ctxV_bind hV hx hbs)
    (.bind hlen hbs fun x hx hxb => hB x (by simp [occurs_free, hx, hxb]))
    knownV_nil fun _ => tenvp_left hE'
  refine ⟨max m 0 + 1, v, ?_⟩
  rw [apply, dite_eq_right (by omega), hbs]
  exact eval_up (evalOk_of_sound hO) (by omega) hm

/-- The parts of the levels up to `N`, and none above. -/
def cutParts (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (N : KeptFns) (K k : Nat) :
    List (Id × Ty) → Parts :=
  if k ≤ K then levelParts P GT N k else fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, fun _ _ => false, false⟩

omit hGT [KeepsAdmitted O P] in
/-- The interpretations of the uninterpreted functions of `N` keep the relation of functions. -/
theorem unintIn_kept {f : Id} (hg : unintIn GT N f = true) {tps Ts : List Ty} {U : Ty} (hf : findInterp GT f tps = some (Ts, U)) :
    perTys P (erase_all Ts) = true ∧
      ∀ (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}, PerL (fnSpec O P) (erase_all Ts) xs ys →
        erase_all (O.resolve_all tenv tps0) = tps →
        ER (PerT (fnSpec O P) (erase U)) (callInterp O P true n f tps0 tenv xs)
          (fun m => callInterp O P true m f tps0 tenv ys) := by
  unfold findInterp findK at hf
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hf
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  have hu := List.all_eq_true.mp hg q (List.mem_of_find?_eq_some hq)
  simp only [hqp.1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at hu
  obtain ⟨hθ, hu⟩ := hu
  split at hu
  swap
  · cases hu
  next Ts' U' hf' =>
  obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 hu
  rw [hqe] at e1 e2
  obtain rfl := ebeqs_sound e1
  obtain rfl := ebeq_sound e2
  obtain ⟨hp, c, hcc, hi⟩ := hN.unint f _ _ hf'
  simp only [perTy, Bool.and_eq_true] at hp
  refine ⟨hp.1, fun n tps0 tenv xs ys hxy ht r hr => ?_⟩
  have ht0 : erase_all (O.resolve_all tenv tps0) = erase_all (O.resolve_all [] []) := by
    rw [ht, ← ebeqs_sound hqp.2, hθ, hO.toSoundRest.resolve_all]
  have hci : ∀ n zs, callInterp O P true n f tps0 tenv zs = callInterp O P true n f [] [] zs := fun n zs => by
    obtain ⟨_, _, _, _, _, _⟩ := P
    unfold callInterp
    rw [ht0]
  rw [hci] at hr
  obtain ⟨m, s, hs, hrs⟩ := ((perT_fn hcc).2.2 xs ys hxy).2.1 n r ((hi n xs r).2 hr)
  refine ⟨m, s, hrs, fun m' hm => ?_⟩
  simp only [hci]
  exact callInterp_up (evalOk_of_sound hO) hm ((hi m ys s).1 hs)

/-- The levels up to `K` are levels, if evaluation by those below keeps the relation. -/
theorem levels_cut (hM : CallMono O P) {K : Nat}
    (hK : ∀ k < K, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT N k) n) :
    Levels (fnSpec O P) GT (cutParts P GT N K) := by
  have hlam : ∀ {k σ Γ ps b U}, (levelParts P GT N (k + 1) σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      ((perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true) ∧
        partsOk (levelParts P GT N k σ) (tcE (pCs P) (pSs P) GT σ)
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) ∧
        (looseFn (.FunctionType (lamTys σ ps) (erase U)) = true ∨
          valuedR (pFs P) (pCs P) (pSs P) GT (keptRich P GT N (levelParts P GT N k)) 1000 true σ {}
            ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) := by
    intro k σ Γ ps b U h hU
    rw [levelParts_succ] at h
    simpa only [mkParts, hU, Bool.and_eq_true, Bool.or_eq_true] using h
  have hform : ∀ k, ∃ below n S, levelParts P GT N k =
      mkParts P GT N (callsFix P GT N below n S) below := by
    intro k
    cases k with
    | zero => exact ⟨_, _, _, levelParts_zero⟩
    | succ k => exact ⟨_, _, _, levelParts_succ k⟩
  have hc : ∀ k, (k ≤ K ∧ cutParts P GT N K k = levelParts P GT N k) ∨
      cutParts P GT N K k = fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, fun _ _ => false, false⟩ := by
    intro k
    by_cases h : k ≤ K
    · exact .inl ⟨h, by simp only [cutParts, h, ite_true]⟩
    · exact .inr (by simp only [cutParts, h, ite_false])
  -- a lambda of a level is one of `levelParts`, whose level below is not cut
  have hl : ∀ {k σ Γ ps b}, (cutParts P GT N K (k + 1) σ).lam Γ ps b = true →
      k < K ∧ (levelParts P GT N (k + 1) σ).lam Γ ps b = true := by
    intro k σ Γ ps b h
    rcases hc (k + 1) with ⟨hk, e⟩ | e
    · exact ⟨hk, by rwa [e] at h⟩
    · rw [e] at h; cases h
  refine ⟨fun k σ => ?_, fun k σ _ _ => ?_, fun k σ c g h hg => ?_, fun k σ g hg q hq he nm tps ids pts r body hl => ?_,
    fun k σ f hg tps Ts U hf => ?_, fun σ Γ ps b => ?_, fun k σ Γ ps b U h hU => ?_, fun {Ts U v} hp he hv => ?_,
    fun k σ Γ ps b U ht h hU tys vs vs' h0 hag hE hV hC hB xs ys hxy => ?_⟩
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e]
    obtain ⟨_, _, _, h⟩ := hform k; rw [h]; rfl
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e]
    obtain ⟨_, _, _, h⟩ := hform k; rw [h]; rfl
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at h ⊢
    · obtain ⟨_, _, _, h'⟩ := hform k
      rw [h'] at h ⊢
      simpa only [mkParts, hg] using h
    · cases h
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at hg ⊢
    · obtain ⟨_, _, _, h⟩ := hform k
      rw [h] at hg ⊢
      have := List.all_eq_true.mp (callsFix_ok _ _) g
        (List.contains_iff_mem.mp (((Bool.or_eq_true _ _).mp (Bool.and_eq_true_iff.1 hg).1).resolve_right fun h => by
          have hm : g ∈ definedFns GT := List.mem_filterMap.mpr ⟨q, hq, by rw [he]⟩
          simp [hm] at h))
      have := List.all_eq_true.mp this q hq
      simpa [he, hl] using this
    · cases hg
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at hg
    swap
    · cases hg
    obtain ⟨_, _, _, h⟩ := hform k
    rw [h] at hg
    exact unintIn_kept hO hN (Bool.and_eq_true_iff.1 hg).2 hf
  · rcases hc 0 with ⟨-, e⟩ | e <;> rw [e]
    rw [levelParts_zero]; rfl
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hlam h hU
    refine ⟨h1, h2, ?_⟩
    rcases hc k with ⟨-, e⟩ | e
    · rw [e]; exact h3
    · simp only [cutParts, Nat.le_of_lt hk, ite_true]; exact h3
  · exact ⟨he, hp, hv⟩
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := hlam h hU
    have h4 := h4.resolve_left (by rw [looseFn, ht.2]; exact Bool.false_ne_true)
    exact clo_valued hO hGT hN hM ht.1 (hK k hk) h4 h0 hag hE hV.1 hB hU hC hxy

/-- Evaluation by a level keeps the relation. -/
theorem per_levels (hM : CallMono O P) : ∀ (K k : Nat), k ≤ K → ∀ n,
    PerEval (fnSpec O P) GT (levelParts P GT N k) n := by
  have step : ∀ K, (∀ k < K, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT N k) n) → ∀ k ≤ K, ∀ n,
      PerEval (fnSpec O P) GT (levelParts P GT N k) n := by
    intro K hK k hk n
    have := per_eval hO.toSoundRest hM (applyMono_withAnswers (P := P) hO O.answer) hGT
      (levels_cut hO hGT hN hM hK) k n
    rwa [show cutParts P GT N K k = levelParts P GT N k by simp only [cutParts, hk, ite_true]] at this
  intro K
  induction K with
  | zero => exact step 0 fun k hk => by omega
  | succ K ih => exact step (K + 1) fun k hk => ih k (by omega)

/-! ### Functions that call themselves in lambdas -/

omit hO hGT hN [KeepsAdmitted O P] [ByResults] in
theorem argTysFix_ok : ∀ (n : Nat) (L : List (Bool × Ty)), ∀ q ∈ argTysFix P n L, ∃ Ts, argTyParts P q.1 q.2 = some Ts ∧
    ∀ q' ∈ Ts, argTyIn P (argTysFix P n L) q'.1 q'.2 = true
  | 0, _, _, h => by cases h
  | n + 1, L, q, h => by
    unfold argTysFix at h ⊢
    dsimp only at h ⊢
    split at h
    · next he =>
      simp only [he, ite_true]
      have hs : argTysStep P L = L := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp he)
      rw [← hs] at h
      have h := (List.mem_filter.mp h).2
      split at h
      · next Ts hT => exact ⟨Ts, hT, List.all_eq_true.mp h⟩
      · cases h
    · next he =>
      simp only [he, ite_false]
      exact argTysFix_ok n _ q h

omit hO hGT hN [KeepsAdmitted O P] [ByResults] in
/-- The types of `argTysL` have their needs among them. -/
theorem argTys_ok (n : Nat) (L : List (Bool × Ty)) : ArgTys P fun p T => argTyIn P (argTysFix P n L) p T = true := by
  have key : ∀ {p T}, argTyIn P (argTysFix P n L) p T = true → perFo P T = true ∨ ∃ Ts, argTyParts P p T = some Ts ∧
      ∀ q' ∈ Ts, argTyIn P (argTysFix P n L) q'.1 q'.2 = true := by
    intro p T h
    simp only [argTyIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨q, hq, rfl, h⟩
    · exact .inl h
    · rw [← ebeq_sound h]; exact .inr (argTysFix_ok n L q hq)
  have fo : ∀ {p T}, perFo P T = true → argTyIn P (argTysFix P n L) p T = true := fun h => by simp only [argTyIn, h, Bool.true_or]
  refine ⟨fun p => ⟨fun {Ts} h T hT => ?_, fun h hf => ?_, fun h hf => ?_, fun {s tps c Fs} h hf hF T hT => ?_, fun h hf => ?_, fun h hf => ?_⟩,
    fun {Ts U} h => ?_, fun {Ts U} h => ?_⟩
  · rcases key h with h | ⟨_, h1, h⟩
    · have h1 := perFo_fo h
      simp only [FoTy, foTy, foTys_all] at h1
      exact fo (perFo_iff.2 ⟨h1 T hT, FoKeysB.tuple (perFo_keysB h) T hT⟩)
    · cases h1; exact h _ (List.mem_map.mpr ⟨T, hT, rfl⟩)
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_foI h) hf
    · cases h1; exact h _ (.head _)
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_foI h) hf
    · simp only [argTyParts] at h1
      split at h1 <;> cases h1
      next hK => exact ⟨.inl (perFo_foI hK), h _ (.head _)⟩
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_foI h) hf
    · cases h1
      refine h _ (List.mem_map.mpr ⟨T, List.mem_flatMap.mpr ?_, rfl⟩)
      have hl : ∃ s0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c s0 fs) := by
        unfold ctorTys at hF
        split at hF
        · next c0 _ _ _ _ _ _ hl _ =>
          obtain rfl : c0 = c := (Inox.ValueCount.lookup_ctor_name' hl).1
          exact ⟨_, _, hl⟩
        · cases hF
      obtain ⟨s0, fs, hl⟩ := hl
      exact ⟨_, (Inox.ValueCount.lookup_ctor_name' hl).2, by simp only [hF, Option.map_some, Option.getD_some]; exact hT⟩
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_foI h) hf
    · cases h1
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_foI h) hf
    · cases h1
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_fo h) (by simp [FoTy, foTy])
    · simp only [argTyParts, Bool.true_and, Bool.not_eq_true'] at h1
      split at h1 <;> cases h1
      next hT => exact ⟨List.all_eq_true.mp (by simpa using hT), h _ (.head _)⟩
  · rcases key h with h | ⟨_, h1, h⟩
    · exact absurd (perFo_fo h) (by simp [FoTy, foTy])
    · simp only [argTyParts, Bool.false_and, Bool.false_eq_true, ite_false] at h1
      cases h1
      exact ⟨fun T hT => h _ (.tail _ (List.mem_map.mpr ⟨T, hT, rfl⟩)), h _ (.head _)⟩

omit hO hGT hN [KeepsAdmitted O P] in
theorem recFix_ok {L : List (Bool × Ty)} : ∀ (n : Nat) (S : List Id),
    (recFix P GT N L n S).all (bodiesOk P GT (recParts P GT N (recFix P GT N L n S) L recDepth)) = true
  | 0, _ => rfl
  | n + 1, S => by
    unfold recFix
    split
    · assumption
    · exact recFix_ok n _

omit hGT [KeepsAdmitted O P] in
/-- The parts of `recB` are those of evaluations that keep the relation. -/
theorem recParts_ok {L : List (Bool × Ty)} {n : Nat} {S0 S : List Id} (hS : recFix P GT N L n S0 = S) :
    RecParts (fnSpec O P) GT (fun T => argTyIn P L true T = true) (recParts P GT N S L) := by
  have hcall : ∀ {k σ g}, (recParts P GT N S L k σ).call g = true → callKept GT N S g = true ∧ unintFo P GT L g = true := by
    intro k σ g h
    cases k <;> simpa only [recParts, Bool.and_eq_true] using h
  refine ⟨fun k σ => by cases k <;> rfl, fun k σ _ _ => by cases k <;> rfl, fun k σ c g h hg => ?_, fun k σ g hg q hq he nm tps ids pts r body hl => ?_,
    fun k σ f hg tps Ts U hf => ?_, fun k σ Γ ps b U h hU => ?_, fun {Ts U v} hp he hv => ⟨he, hp, hv⟩⟩
  · cases k <;> simpa only [recParts, hg] using h
  · subst hS
    have := List.all_eq_true.mp (recFix_ok _ _) g
      (List.contains_iff_mem.mp (((Bool.or_eq_true _ _).mp (Bool.and_eq_true_iff.1 (hcall hg).1).1).resolve_right fun h => by
        have hm : g ∈ definedFns GT := List.mem_filterMap.mpr ⟨q, hq, by rw [he]⟩
        simp [hm] at h))
    have := List.all_eq_true.mp this q hq
    exact ⟨recDepth, by simpa [he, hl] using this⟩
  · obtain ⟨h1, h2⟩ := hcall hg
    have h3 := unintIn_kept hO hN (Bool.and_eq_true_iff.1 h1).2 hf
    unfold findInterp findK at hf
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hf
    have hqp := List.find?_some hq
    simp only [Bool.and_eq_true, beq_iff_eq] at hqp
    have hu := List.all_eq_true.mp h2 q (List.mem_of_find?_eq_some hq)
    simp only [hqp.1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, hqe] at hu
    exact ⟨List.all_eq_true.mp hu.1, hu.2, h3.2⟩
  · cases k with
    | zero => cases h
    | succ k =>
      simp only [recParts, hU, Bool.and_eq_true] at h
      exact ⟨fun ht => by rw [looseFn, ht.2] at h; exact absurd h.1 Bool.false_ne_true, k, h.2⟩

end

/-! ## Values equivalent to related ones -/

/-- Values of a type that are equivalent to related ones are related. -/
theorem per_ev_ends [KeepsAdmitted O P] (hO : Runs O P) (T : Ty) {a a' b b' : Value}
    (h : PerS O P T b b') (e : Inox.Equivalent.EV a b) (e' : Inox.Equivalent.EV a' b')
    (ha : TCV O P T a) (ha' : TCV O P T a') : PerS O P T a a' := by
  refine perT_coind (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
    Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a')
    (fun T a a' ⟨_, _, _, _, _, h, h'⟩ => ⟨h, h'⟩) (fun T a a' hc => ?_) ⟨b, b', h, e, e', ha, ha'⟩
  obtain ⟨b, b', h, e, e', ha, ha'⟩ := hc
  refine ⟨h.1, ?_⟩
  have key : ∀ {Us : List Ty} {as as' bs bs' : List Value},
      PerL (fnSpec O P) Us bs bs' → equiv_values as bs = true → equiv_values as' bs' = true →
      TCVL O P Us as → TCVL O P Us as' →
      RelL (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
        Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a') Us as as' := by
    intro Us
    induction Us with
    | nil => intro as as' bs bs' _ _ _ ha ha'; cases ha; cases ha'; trivial
    | cons U Us ih =>
      intro as as' bs bs' h e e' ha ha'
      cases ha with | cons ha ta =>
      cases ha' with | cons ha' ta' =>
      cases bs <;> cases bs' <;> simp only [PerL] at h
      unfold equiv_values at e e'
      simp only [Bool.and_eq_true] at e e'
      exact ⟨⟨_, _, h.1, e.1, e'.1, ha, ha'⟩, ih h.2 e.2 e'.2 ta ta'⟩
  cases T
  case FunctionType Ts U =>
    have h' := perT_fn h
    have adm : ∀ {f g : Value}, (fnSpec O P).adm (.FunctionType Ts U) g →
        TCV O P (.FunctionType Ts U) f → (fnSpec O P).adm (.FunctionType Ts U) f := by
      intro f g hg hf
      exact ⟨hg.1, hg.2.1, hf⟩
    simp only [PerF]
    refine ⟨adm h'.1 ha, adm h'.2.1 ha', fun xs ys hxy => ?_⟩
    have hxy := perL_iff_relL.2 hxy
    have h1 := h'.2.2 xs ys hxy
    have up : ∀ {f g : Value} {xs : List Value} {n : Int} {r : Value}, Inox.Equivalent.EV f g →
        apply O P true n f xs = .Ok r → ∃ s, apply O P true n g xs = .Ok s ∧ Inox.Equivalent.EV r s :=
      fun e hr => (hO.ev e (Inox.Equivalent.values_refl' _)).ok hr
    have ty : ∀ {f : Value} {xs : List Value} {n : Int} {r : Value}, TCV O P (.FunctionType Ts U) f →
        TCVL O P Ts xs → apply O P true n f xs = .Ok r → TCV O P U r := fun hf hx hr =>
      tcva_apply (fun _ => tcva_eval_at hO.rest hO.mono _) hf hx hr
    have hx := perL_tcvl hxy
    have hy := perL_tcvl (perL_symm hxy)
    refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨n, r, hr⟩ := h1.1 ht
      obtain ⟨s, hs, -⟩ := up (Inox.Equivalent.eqv_symm e) hr
      exact ⟨n, s, hs⟩
    · obtain ⟨r1, hr1, e1⟩ := up e hr
      obtain ⟨m, s1, hs1, hrs⟩ := h1.2.1 n r1 hr1
      obtain ⟨s, hs, e2⟩ := up (Inox.Equivalent.eqv_symm e') hs1
      exact ⟨m, s, hs, _, _, hrs, e1, Inox.Equivalent.eqv_symm e2, ty ha hx hr, ty ha' hy hs⟩
    · obtain ⟨s1, hs1, e1⟩ := up e' hs
      obtain ⟨n, r1, hr1, hrs⟩ := h1.2.2 m s1 hs1
      obtain ⟨r, hr, e2⟩ := up (Inox.Equivalent.eqv_symm e) hr1
      exact ⟨n, r, hr, _, _, hrs, Inox.Equivalent.eqv_symm e2, e1, ty ha hx hr, ty ha' hy hs⟩
  case TupleType Ts =>
    obtain ⟨bs, bs', rfl, rfl, hl⟩ := perT_tuple.1 h
    obtain ⟨as, rfl, ta⟩ := tcv_tuple ha
    obtain ⟨as', rfl, ta'⟩ := tcv_tuple ha'
    obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
    cases h1
    obtain ⟨_, h1, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
    cases h1
    simp only [PerF]
    exact ⟨as, as', rfl, rfl, key hl e e' ta ta'⟩
  case ADTType s tps =>
    simp only [PerF]
    rcases (em (foI P (.ADTType s tps))).symm with hf | hf
    · obtain ⟨-, c, bs, bs', Fs, rfl, rfl, hF, hl⟩ := (perT_adt hf).1 h
      obtain ⟨c1, as, Fs1, rfl, hF1, ta⟩ := tcv_adt ha
      obtain ⟨c2, as', Fs2, rfl, hF2, ta'⟩ := tcv_adt ha'
      obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      simp only [Value.ADTV.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨_, h2, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      simp only [Value.ADTV.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [hF] at hF1 hF2
      cases hF1; cases hF2
      exact .inr ⟨hf, _, _, _, _, rfl, rfl, hF, key hl e e' ta ta'⟩
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf.1) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf.1) e').symm⟩
  case MapType K V =>
    simp only [PerF]
    rcases (em (foI P (.MapType K V))).symm with hf | hf
    · have hKk := (perTy_rk_map (perT_perTy h) (perFo_false hf)).2.2.2
      have hKp := perFo_mapK (perT_perTy h)
      obtain ⟨-, -, hK, kb, tb, bs, db, kb', tb', bs', db', rfl, rfl, hd, -, hc⟩ := (perT_map hf).1 h
      obtain ⟨ka, ta, as, da, rfl, hxa, hda, hoa⟩ := tcv_map ha
      obtain ⟨ka', ta', as', da', rfl, hxa', hda', hoa'⟩ := tcv_map ha'
      obtain ⟨_, _, _, _, e1, hxb, hdb, -⟩ := tcv_map (perT_tcv _ _ _ h)
      cases e1
      obtain ⟨_, _, _, _, e1, hxb', hdb', -⟩ := tcv_map (perT_tcv _ _ _ (perT_symm _ _ _ h))
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm, hed⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm', hed'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      cases e1
      exact .inr ⟨hf, hK, hKk, ka, ta, as, da, ka', ta', as', da', rfl, rfl,
        ⟨db, db', hd, hed, hed', hda, hda'⟩, ⟨⟨hoa.1, hoa'.1⟩, hoa.2, hoa'.2⟩, fun κ =>
        relC_comp (R1 := fun T x y => ∃ b, (TCV O P T x ∧ TCV O P T b ∧ Inox.Equivalent.EV x b) ∧
            PerS O P T b y)
          (R2 := fun T y z => TCV O P T z ∧ TCV O P T y ∧ Inox.Equivalent.EV z y)
          (fun _ y _ ⟨b, e1, p⟩ e2 => ⟨b, y, p, e1.2.2, e2.2.2, e1.1, e2.1⟩)
          ⟨db, ⟨hda, hdb, hed⟩, hd⟩ ⟨hda', hdb', hed'⟩
          (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hKp
          (relC_comp (R1 := fun T x y => TCV O P T x ∧ TCV O P T y ∧ Inox.Equivalent.EV x y)
            (R2 := PerS O P) (fun _ b _ e1 p => ⟨b, e1, p⟩) ⟨hda, hdb, hed⟩ hd
            (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hKp
            (.inl (relM_cls κ (em_rel hKp hxa hxb hm))) (hc κ))
          (relC_symm (fun _ _ h => h) (.inl (relM_cls κ (em_rel hKp hxa' hxb' hm'))))⟩
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf.1) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf.1) e').symm⟩
  case SetType T =>
    simp only [PerF]
    by_cases hf : foI P (.SetType T)
    case neg =>
      obtain ⟨-, -, tb, bs, tb', bs', rfl, rfl, hl⟩ := (perT_set hf).1 h
      obtain ⟨ta, as, rfl, hxa, -⟩ := tcv_set ha
      obtain ⟨ta', as', rfl, hxa', -⟩ := tcv_set ha'
      obtain ⟨_, _, e1, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      cases e1
      obtain ⟨_, _, e1, -, he'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      cases e1
      refine .inr ⟨hf, ta, as, ta', as', rfl, rfl, ?_⟩
      have s1 := evs_setR he
      have s2 := evs_setR he'
      refine ⟨fun a hm => ?_, fun a' hm => ?_⟩
      · obtain ⟨b, hb, e⟩ := s1.1 a hm
        obtain ⟨b', hb', h⟩ := hl.1 b hb
        obtain ⟨a', hm', e'⟩ := s2.2 b' hb'
        exact ⟨a', hm', b, b', h, e, e', hxa a hm, hxa' a' hm'⟩
      · obtain ⟨b', hb', e'⟩ := s2.1 a' hm
        obtain ⟨b, hb, h⟩ := hl.2 b' hb'
        obtain ⟨a, hm', e⟩ := s1.2 b hb
        exact ⟨a, hm', b, b', h, e, e', hxa a hm', hxa' a' hm⟩
    case pos =>
      have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf.1) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf.1) e').symm⟩
  all_goals
    have h := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 h
    simp only [PerF]
    exact ⟨h.2.1, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha (perFo_fo h.2.1)) e).trans
      h.2.2.2.2).trans (canonD_ev (foVal_of_tcv ha' (perFo_fo h.2.1)) e').symm⟩

/-! ## The check -/

/-- An expression of `sameB` has values of one class in environments of one class. -/
theorem evalSame_of_check [KeepsAdmitted O P] (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P)
    (hGT : InstsIn P GT GT') (hN : KeptFnsOk O P N) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U) (hL : LamsOk (.admitted O P) P GT [] Γ e) (h : sameB P GT N Γ e = true) : EvalSame O P Γ e U := by
  simp only [sameB, hT, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hU, h⟩ := h
  have hRuns := runs_of_sound (P := P) hO hTW
  have hB' : ∀ {vs e}, CtxBound Γ vs (.Lambda [] e) → CtxBound Γ vs e := fun h x hx =>
    h x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hev : ∀ {tys tys' : List TypeBinding} {vs : List Binding} {e e' : Expr} {n : Int} {v : Value},
      Inox.Equivalent.EV (.ClosureV [] e (.Env tys vs)) (.ClosureV [] e' (.Env tys' vs)) →
      eval O P true n (.Env tys vs) e = .Ok v →
      ∃ m v', eval O P true m (.Env tys' vs) e' = .Ok v' ∧ Inox.Equivalent.EV v v' := by
    intro tys tys' vs e e' n v hc hv
    have h1 : apply O P true (max n 0 + 1) (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
      rw [apply.eq_def]
      simp only [param_ids, bind_all, append_env]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      exact eval_up (evalOk_of_sound hO) (by omega) hv
    obtain ⟨v', h2, he⟩ := (hRuns.ev hc (Inox.Equivalent.values_refl' [])).ok h1
    rw [apply.eq_def] at h2
    simp only [param_ids, bind_all, append_env] at h2
    split at h2
    · cases h2
    · exact ⟨_, v', h2, he⟩
  have envRel_symm : ∀ {vs1 vs2 : List Binding}, EnvRel (PerS O P) Γ vs1 vs2 → EnvRel (PerS O P) Γ vs2 vs1 :=
    fun hP x T hx => (hP x T hx).imp (fun ⟨a, a', h1, h2, h3⟩ => ⟨a', a, h2, h1, perT_symm _ _ _ h3⟩) And.symm
  have ctxV_left : ∀ {vs1 vs2 : List Binding}, EnvRel (PerS O P) Γ vs1 vs2 → CtxV O P Γ vs1 :=
    fun hP x T a hx ha => by
      rcases hP x T hx with ⟨b, _, h1, _, h⟩ | ⟨h1, _⟩
      · cases h1.symm.trans ha; exact perT_tcv _ _ _ h
      · rw [h1] at ha; cases ha
  have tc : ∀ {vs : List Binding} {n : Int} {v : Value}, CtxV O P Γ vs → CtxBound Γ vs e →
      eval O P true n (.Env [] vs) e = .Ok v → TCV O P (erase U) v := fun hV hB hv =>
    tcva_eval_sub hO.toSoundRest hRuns.mono _ hGT.gt hT (hL.root (Γ0 := []) (.inr tysOk_nil)) rooted_self
      hV hB tyAgree_nil _ hv
  -- the values of the expression itself, which binds no types
  have hS : ∀ {vs1 vs2 : List Binding}, CtxBound Γ vs1 (.Lambda [] e) → CtxBound Γ vs2 (.Lambda [] e) →
      EnvRel (PerS O P) Γ vs1 vs2 → ∀ {n v}, eval O P true n (.Env [] vs1) e = .Ok v →
      ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧ PerS O P (erase U) v v' := by
    intro vs1 vs2 b1 b2 hP n v hv
    have hV := And.intro (ctxV_left hP) (ctxV_left (envRel_symm hP))
    have hE := tenv_of_vals (hP.mono fun T a b h => trp_of_per h)
    rcases h with h | h
    · obtain ⟨N, v1, hr, hN⟩ := per_levels hO hGT hN hRuns.mono sameLevels sameLevels (Nat.le_refl _) n []
        Γ e U [] vs1 vs2 hT hE hV (admitsAt_of_lams hL (.inr tysOk_nil)) (fun _ => rfl) tyAgree_nil
        ⟨hB' b1, hB' b2⟩ h v hv
      exact ⟨N, v1, hN N (Int.le_refl _), (trq_iff_per hO.toSoundRest _ hU
        ⟨tc hV.1 (hB' b1) hv, tc hV.2 (hB' b2) (hN N (Int.le_refl _))⟩).1 hr⟩
    · simp only [recB, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine per_rec hO.toSoundRest hRuns.mono (applyMono_withAnswers (P := P) hO O.answer) hGT (argTys_ok _ _)
        (recParts_ok hO hN rfl) hT hU h1 (fun x T hx => .inr (List.all_eq_true.mp h2 _ (ibVarTy_pair hx))) (fun x T a a' hx h1 h2 => ?_)
        hE hV (admitsAt_of_lams hL (.inr tysOk_nil)) (fun _ => rfl) tyAgree_nil ⟨hB' b1, hB' b2⟩ h3
        (fun h => h.elim (tc hV.1 (hB' b1)) (tc hV.2 (hB' b2))) hv
      rcases hP x T hx with ⟨b, b', e1, e2, h⟩ | ⟨e1, _⟩
      · cases e1.symm.trans h1; cases e2.symm.trans h2; exact h
      · rw [e1] at h1; cases h1
  intro GT1 σ tys e1 vs1 vs2 hGT1 hag hT1 hc b0 b1 b2 hE
  have hP : EnvRel (PerS O P) Γ vs1 vs2 := hE.mono fun T a b h => (csame_iff_per on hO hTW).1 h
  refine ⟨fun n v hv => ?_, fun n v hv => ?_⟩
  · obtain ⟨n0, v0, h0, e0⟩ := hev hc hv
    obtain ⟨m, v', hv', hr⟩ := hS b1 b2 hP h0
    refine ⟨m, v', hv', (csame_iff_per on hO hTW).2 (per_ev_ends hRuns _ hr e0
      (Inox.Equivalent.eqv_refl _) (tcva_ev hO.toSoundRest KeepsAdmitted.ev (perT_tcv _ _ _ hr) e0)
      (perT_tcv _ _ _ (perT_symm _ _ _ hr)))⟩
  · obtain ⟨n0, v0, h0, -⟩ := hS b2 b1 (envRel_symm hP) hv
    obtain ⟨m, v', hv', -⟩ := hev (Inox.Equivalent.eqv_symm hc) h0
    exact ⟨m, v', hv'⟩

end Inox.Joined
