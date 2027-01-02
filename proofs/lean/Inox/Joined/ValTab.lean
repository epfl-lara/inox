/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CallTables
public import Inox.Joined.BodyVal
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
# The conditions of the values of bodies, from a table of the calls

`valC` looks for each call of a body among all calls that have values (`callC`), thousands for a
large certificate. `callTab` gives the guards of each call, in a table that is made once for all
bodies, and `valCT` and `defCondsT` are `valC` and `defConds` with it.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox.FMono
open Inox.Joined (plainData plainDatas plainQField trV_inj_plain)

/-- For calls, the guards of the sort `Bool` under which they have values. -/
abbrev CallTab := @Std.HashMap SmtTerm (List SmtTerm) smtBEq _

/-- The guards of the calls of `J`, where `m` tells which terms are of the sort `Bool`. -/
def callTabW (m : BoolTab) (J : List (SmtTerm × SmtTerm)) : CallTab :=
  J.foldr (fun q (T : CallTab) => if m.isBool q.1 then T.insert q.2 (q.1 :: T.getD q.2 []) else T) ∅

/-- The guards of the calls of `J`. -/
def callTab (J : List (SmtTerm × SmtTerm)) : CallTab := callTabW (boolTab (J.map Prod.fst)) J

theorem callTab_getD (J : List (SmtTerm × SmtTerm)) (c : SmtTerm) : (callTab J).getD c [] =
    (J.filter fun q => decide (q.2 = c) && decide (__smtx_typeof q.1 = .Bool)).map Prod.fst := by
  suffices key : ∀ (m : BoolTab), (∀ t, m.isBool t = decide (__smtx_typeof t = .Bool)) →
      ∀ J : List (SmtTerm × SmtTerm), (callTabW m J).getD c [] =
        (J.filter fun q => decide (q.2 = c) && decide (__smtx_typeof q.1 = .Bool)).map Prod.fst from
    key _ (boolTab_isBool _) J
  intro m hm J
  induction J with
  | nil => simp [callTabW]
  | cons q J ih =>
    rw [callTabW, List.foldr_cons, ← callTabW, hm]
    by_cases hb : __smtx_typeof q.1 = .Bool
    · rw [ite_eq_left (by simpa using hb), @Std.HashMap.getD_insert _ _ smtBEq _ _
        (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
        (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
      by_cases hc : q.2 = c
      · rw [ite_eq_left ((smtBEq_iff _ _).mpr hc), hc, ih, List.filter_cons_of_pos (by simp [hc, hb])]
        rfl
      · rw [ite_eq_right (fun h => hc ((smtBEq_iff _ _).mp h)), ih, List.filter_cons_of_neg (by simp [hc])]
    · rw [ite_eq_right (by simpa using hb), ih, List.filter_cons_of_neg (by simp [hb])]

/-- `callC`, from the table of the calls. -/
def callCT (T : CallTab) (c : SmtTerm) : List SmtTerm :=
  let gs := T.getD c []
  if gs.contains (.Boolean true) then []
  else match gs with
    | [] => [.Boolean true]
    | g :: gs => [gs.foldl (fun t g => .and t (.not g)) (.not g)]

theorem callCT_eq (J : List (SmtTerm × SmtTerm)) : callCT (callTab J) = callC J := by
  funext c
  simp only [callCT, callC, callTab_getD]
  rfl

set_option maxHeartbeats 1000000 in
/-- `valC`, where `k` gives the conditions of the calls. -/
def valCW (D : List Data) (S : List Sig) (k : SmtTerm → List SmtTerm) (Rs : List Id) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) : Expr → List SmtTerm
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _
  | .FractionLiteral _ _ => []
  | .Equals a b => valCW D S k Rs Γ w a ++ valCW D S k Rs Γ w b ++
      if eqTyCheck D (tyE D S Γ a) then [] else [.Boolean true]
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => valCW D S k Rs Γ w a ++ valCW D S k Rs Γ w b
  | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .SubsetOf a b =>
      valCW D S k Rs Γ w a ++ valCW D S k Rs Γ w b ++
        if eqTyCheck D (elemTy (tyE D S Γ a)) then [] else [.Boolean true]
  | .ElementOfSet a b => valCW D S k Rs Γ w a ++ valCW D S k Rs Γ w b ++
      if eqTyCheck D (tyE D S Γ a) then [] else [.Boolean true]
  | .FiniteSet es _ => es.flatMap (valCW D S k Rs Γ w)
  | .Not a | .UMinus a | .IsConstructor a _ | .TupleSelect a _ => valCW D S k Rs Γ w a
  | .ADTSelector a s => valCW D S k Rs Γ w a ++
      match (findSel D s).bind fun q => q.1.ctors[q.2.1]? with
      | some (c, _) => if (findSel D s).any fun q => decide (q.1.ctors.length = 1) then []
        else [.not (w (tr D S Γ (.IsConstructor a c)))]
      | none => [.Boolean true]
  | .Implies a b => valCW D S k Rs Γ w a ++ underC (w (tr D S Γ a)) (valCW D S k Rs Γ w b)
  | .IfExpr c a b => valCW D S k Rs Γ w c ++ (underC (w (tr D S Γ c)) (valCW D S k Rs Γ w a) ++
      underC (.not (w (tr D S Γ c))) (valCW D S k Rs Γ w b))
  | .And es => chainC true (es.map fun e => (w (tr D S Γ e), valCW D S k Rs Γ w e))
  | .Or es => chainC false (es.map fun e => (w (tr D S Γ e), valCW D S k Rs Γ w e))
  | .Assume p b => valCW D S k Rs Γ w p ++ .not (w (tr D S Γ p)) :: valCW D S k Rs Γ w b
  | .Let x a b => valCW D S k Rs Γ w a ++ if noVarB (tr D S Γ a) then
        valCW D S k Rs ((x, tyE D S Γ a) :: Γ)
          (letW D S Γ x a w) b
      else [.Boolean true]
  | .Tuple es | .ADT _ _ es => es.flatMap (valCW D S k Rs Γ w)
  | .FunctionInvocation f _ es => es.flatMap (valCW D S k Rs Γ w) ++
      match findSig S f with
      | some s => if !s.app && (Rs.contains s.name || (plainDatas D).all (plainData D (plainDatas D)) &&
            s.params.all fun p => plainQField (plainDatas D) p.2) then
          k (spine (.UConst (nm s.name) (s.toDef D).ty) (es.map fun e => w (tr D S Γ e)))
        else [.Boolean true]
      | none => [.Boolean true]
  | .Application f es => valCW D S k Rs Γ w f ++ (es.flatMap (valCW D S k Rs Γ w) ++
      match tyE D S Γ f with
      | .FunctionType As B => match findApp S As B with
        | some s => k (spine (.UConst (nm s.name) (s.toDef D).ty)
            (w (tr D S Γ f) :: es.map fun e => w (tr D S Γ e)))
        | none => [.Boolean true]
      | _ => [.Boolean true])
  | e => failC D S Γ w e

theorem valCW_eq (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) (e : Expr) : valCW D S (callC J) Rs Γ w e = valC D S J Rs Γ w e := by
  fun_induction valC D S J Rs Γ w e <;> simp only [valCW, *]
  all_goals first
    | rfl
    | (exact List.flatMap_congr fun e he => by simp only [*])
    | (refine congrArg _ (List.map_congr_left fun e he => ?_); simp only [*])
    | (congr 1
       refine List.flatMap_congr fun e he => ?_
       simp only [*])
    | (congr 2
       refine List.flatMap_congr fun e he => ?_
       simp only [*])

/-- `valC`, from the table of the calls. -/
def valCT (D : List Data) (S : List Sig) (T : CallTab) (Rs : List Id) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm)
    (e : Expr) : List SmtTerm := valCW D S (callCT T) Rs Γ w e

theorem valCT_eq (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    valCT D S (callTab J) = valC D S J := by
  funext Rs Γ w e
  rw [valCT, callCT_eq, valCW_eq]

/-- `defConds`, from the table of the calls. -/
def defCondsT (D : List Data) (S : List Sig) (T : CallTab) (Rs : List Id) (q : Equation)
    (us : List SmtTerm) : List SmtTerm :=
  let e := eqDef q
  let s := e.sig
  let w := substSmt (bindParams (ptys D s.params) us)
  let b := w (tr D S s.params e.body)
  valCT D S T Rs s.params w e.body ++ e.refs.flatMap fun (y, p) =>
    let Γ := resultFirst s y
    if !propForm p && S.all (fun s' => y != s'.name) && paramsB (ptys D Γ) (b :: us) &&
        decide (infer D S Γ p = some .bool) then
      let w' := substSmt (bindParams (ptys D Γ) (b :: us))
      valCT D S T Rs Γ w' p ++ [.not (w' (tr D S Γ p))]
    else [.Boolean true]

theorem defCondsT_eq (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    defCondsT D S (callTab J) = defConds D S J := by
  funext Rs q us
  simp only [defCondsT, defConds, defCondsOf, valCT_eq]

/-- What `defCondsT` reads of a refinement of the result of a function: the variables that it is under,
as in the input and in the query, its condition, that in the query, and whether it is one that it can check. -/
structure RefRead where
  Γ : List (Id × Ty)
  ps : List (native_String × SmtType)
  p : Expr
  t : SmtTerm
  ok : Bool
  bool : Bool

/-- What `defCondsT` reads of an equation: its function, the parameters in the query, the body in the query,
and the refinements of the result. -/
structure DefRead where
  sig : Sig
  ps : List (native_String × SmtType)
  body : Expr
  t : SmtTerm
  refs : List RefRead

/-- `DefRead` of the equation `q`. -/
def defRead (D : List Data) (S : List Sig) (q : Equation) : DefRead :=
  let e := eqDef q
  let s := e.sig
  { sig := s, ps := ptys D s.params, body := e.body, t := tr D S s.params e.body
    refs := e.refs.map fun (y, p) =>
      let Γ := resultFirst s y
      { Γ := Γ, ps := ptys D Γ, p := p, t := tr D S Γ p, ok := !propForm p && S.all (fun s' => y != s'.name)
        bool := decide (infer D S Γ p = some .bool) } }

/-- `defCondsT`, given what it reads of the equation. -/
def defCondsR (D : List Data) (S : List Sig) (T : CallTab) (Rs : List Id) (e : DefRead)
    (us : List SmtTerm) : List SmtTerm :=
  let w := substSmt (bindParams e.ps us)
  let b := w e.t
  valCT D S T Rs e.sig.params w e.body ++ e.refs.flatMap fun f =>
    if f.ok && paramsB f.ps (b :: us) && f.bool then
      let w' := substSmt (bindParams f.ps (b :: us))
      valCT D S T Rs f.Γ w' f.p ++ [.not (w' f.t)]
    else [.Boolean true]

theorem defCondsR_eq (D : List Data) (S : List Sig) (T : CallTab) (Rs : List Id) (q : Equation) :
    defCondsR D S T Rs (defRead D S q) = defCondsT D S T Rs q := by
  funext us
  simp only [defCondsR, defRead, defCondsT, List.flatMap_map]
  rfl

end Inox.Rules
