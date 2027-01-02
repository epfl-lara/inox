/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Up
public import Inox.Joined.InvGen
public import Inox.Joined.TypingsRich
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
# The typing functions of the instances of datatypes with refined type arguments

A datatype of Logos that the input uses at several instances whose type arguments are refined,
such as `List[PosInt]` and `List[NegInt]`, can't have the refinements of all of them on its
fields: its values are those of all its instances. The query then guards the quantifiers over an
instance by the call of its typing function (`Inox.typingFnName`), whose body the checker builds
from the declaration of the datatype (`Inox.typingBody`): for each constructor with fields to
check, whether the value is of it, and then the predicates of the refinements of its fields at
their selections, and the calls of the typing functions of its fields of such instances.

`typFnOk` checks that the body of each typing function of `A` is that of its instance in the
input, and `up_guarded` that a value of the datatype of Logos whose typing function holds of it
is lowered from a value of the instance (`upV`), as `up_typed` says of the values of the instances
whose refinements Logos has on the fields of their datatypes.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Encoded (IsPrim)

/-- A predicate on `y`, where `s` is the value of `y`, evaluates as the predicate at `s`. -/
theorem feval_substVar {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q Q' : Program}
    {fuel : Int} {env : Env}
    {s : Expr} {w : Value} (hs : fevalA A G O Q fuel env s = .Ok w) {y : Id} {p : Expr}
    (h : Inox.Typing.PureExpr y p) (t : List TypeBinding) (vs : List Binding) :
    fevalA A G O Q fuel env (substVar y s p) = eval O Q' true fuel (.Env t (.Binding y w :: vs)) p := by
  induction h with
  | var => simp [substVar, hs, eval, env_vars, lookup_var]
  | int n => simp [substVar, fevalA, eval]
  | bool b => simp [substVar, fevalA, eval]
  | plus _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | minus _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | lt _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | gt _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | le _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | ge _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | not _ iha => simp only [substVar, fevalA, feval_boolA, eval, eval_bool, iha]; rfl
  | times _ _ iha ihb => simp only [substVar, fevalA, eval, iha, ihb]; rfl
  | implies _ _ iha ihb => simp only [substVar, fevalA, feval_boolA, eval, eval_bool, iha, ihb]; rfl
  | assume _ _ iha ihb => simp only [substVar, fevalA, feval_boolA, eval, eval_bool, iha, ihb]; rfl
  | @eq a b _ _ hsc iha ihb =>
    simp only [substVar, fevalA, eval, iha, ihb]
    cases ha : eval O Q' true fuel (.Env t (.Binding y w :: vs)) a with
    | Ok wa =>
      cases hb : eval O Q' true fuel (.Env t (.Binding y w :: vs)) b with
      | Ok wb =>
        simp only
        rw [Inox.Typing.value_eq_scalar hO (P' := Q') (by
          rcases hsc with hsc | hsc
          · exact .inl (Inox.Typing.eval_scalarOut hsc ha)
          · exact .inr (Inox.Typing.eval_scalarOut hsc hb))]
        cases O.value_eq Q' fuel wa wb <;> rfl
      | _ => rfl
    | _ => rfl

/-- A predicate on `y` is itself at `y`. -/
theorem substVar_self {y : Id} {p : Expr} (h : Inox.Typing.PureExpr y p) :
    substVar y (.Variable y) p = p := by
  induction h <;> simp_all [substVar]

/-- The conjuncts of a branch of the body of a typing function. -/
def conjsOf : Expr → List Expr
  | .And es => es
  | e => [e]

/-- Whether a type has a refinement, in its type arguments too. -/
def hasRef : Ty → Bool
  | .RefinementType _ _ _ => true
  | .ADTType _ Ts => Ts.attach.any fun ⟨T, _⟩ => hasRef T
  | _ => false

/-- The typing function of `A` of the type `U`, with the datatype of Logos of its values. -/
def typFnOf (A : List (Ty × Id × Id)) (U : Ty) : Option (Id × Id) :=
  (A.find? fun (T, _, _) => tyEq 100 T U).map (·.2)

/-- The conjuncts `cs` are the guards of the fields `fs` of a constructor of the input, at the type
arguments of an instance, matched with the fields `fs'` of its constructor of Logos, at the
selections of these from `p`: for a refinement by a predicate on the value alone that has a value
on each value of the type of the field (`pkind`), the predicate at the selection; for a datatype type with refined type arguments,
the call of its typing function of `A` at the selection, of a datatype of Logos that is that of
the field; none for the other fields, which `fieldPair` matches with those of Logos. `iv` accepts the
conjuncts after those of the fields, of the invariant of the datatype. -/
def guardsOk (F : List FunDef) (A : List (Ty × Id × Id)) (M : List (Id × List Ty × Id)) (p : Id)
    (iv : List Expr → Bool) : List Param → List Param → List Expr → Bool
  | [], [], cs => iv cs
  | .Param _ U :: fs, .Param f' T' :: fs', cs =>
    let sel := Expr.ADTSelector (.Variable p) f'
    match U with
    | .RefinementType y B q =>
      Inox.Input.pureExprCheck y q && fieldPair F M B T' &&
      decide (pkind (fun z => if z = y then some (valKOf T') else none) q = some .bool) &&
      match cs with
      | c :: cs => exprEq 100 c (substVar y sel q) && guardsOk F A M p iv fs fs' cs
      | [] => false
    | U =>
      if hasRef U || (typFnOf A U).isSome then
        match typFnOf A U, cs with
        | some (g, s'), .FunctionInvocation g' [] [a] :: cs =>
          g' == g && exprEq 100 a sel && tyEq 100 T' (.ADTType s' []) && guardsOk F A M p iv fs fs' cs
        | _, _ => false
      else fieldPair F M U T' && guardsOk F A M p iv fs fs' cs
  | _, _, _ => false

/-- Whether `e` is the literal `true`. -/
def isTrueE : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

/-- The body `e` of a typing function of `p` checks, for each constructor `c` of `cs` of the
input, at the type arguments of `σ`, with fields to check, whether `p` is of the constructor
that `κ` matches with `c` at the instance `i`, and then the guards of its fields (`guardsOk`) and what
`iv` accepts for the invariant of the datatype; it is `true` for the others. -/
def branchesOk (F : List FunDef) (A : List (Ty × Id × Id)) (M : List (Id × List Ty × Id)) (L : Link) (Q : Program)
    (p i : Id) (σ : List (Id × Ty)) (iv : Id → List Param → List Param → List Expr → Bool) :
    List Constructor → Expr → Bool
  | [], e => isTrueE e
  | .Constructor c _ fs :: cs, e =>
    match L.κ.lookup (c, i) with
    | some c' => match lookup_ctor (Inox.Simplified.ctorsOf Q) c' with
      | .Ok (.Constructor _ _ fs') =>
        let fs := Inox.Simplified.substParams σ fs
        if guardsOk F A M p (iv c fs fs') fs fs' [] then branchesOk F A M L Q p i σ iv cs e
        else match e with
          | .IfExpr (.IsConstructor (.Variable p') c'') g rest =>
            p' == p && c'' == c' && guardsOk F A M p (iv c fs fs') fs fs' (conjsOf g) &&
              branchesOk F A M L Q p i σ iv cs rest
          | _ => false
      | _ => false
    | none => false

/-- The type at the position `i` of `Ts`, counted from 1 as `nth` does. -/
def nthTy : List Ty → Int → Option Ty
  | [], _ => none
  | T :: Ts, i => if i = 1 then some T else nthTy Ts (i - 1)

/-- The type of the component at the positions `ix` of nested tuples of the type `T`. -/
def tupComp : Ty → List Int → Option Ty
  | T, [] => some T
  | .TupleType Ts, i :: ix => (nthTy Ts i).bind fun T => tupComp T ix
  | _, _ :: _ => none

/-- The component at the positions `ix` of nested tuples of the value `v`, as `TupleSelect` gives it. -/
def tupSelV : Value → List Int → Result Value
  | v, [] => .Ok v
  | .TupleV vs, i :: ix => match nth vs i with
    | .Ok w => tupSelV w ix
    | r => r
  | _, _ :: _ => .Stuck

/-- The selection of the component at the positions `ix` of nested tuples of the field `g` of the
input from the value of `p`, of a constructor whose fields `fs` are matched with the fields `fs'` of
Logos, with the kind of its values, which has to be one of those that predicates compute with. -/
def fieldSel (p : Id) : List Param → List Param → Id → List Int → Option (Expr × ValK)
  | .Param f _ :: fs, .Param f' T' :: fs', g, ix =>
    if f = g then
      match tupComp T' ix with
      | some T'' => if valKOf T'' = .other then none
        else some (ix.foldl .TupleSelect (.ADTSelector (.Variable p) f'), valKOf T'')
      | none => none
    else fieldSel p fs fs' g ix
  | _, _, _, _ => none

/-- The kinds whose values are lowered to themselves at every kind of the lowering: not characters,
lowered to bit-vectors, nor signed bit-vectors, which may be lowered to unsigned ones. -/
def keptK : ValK → Bool
  | .int | .bool | .real | .str => true
  | .bv s _ => !s
  | _ => false

theorem keptK_ne {k : ValK} (h : keptK k = true) : k ≠ .other := by
  rintro rfl; simp [keptK] at h

/-- The kind of the sets, of values of kinds that the lowering keeps (`keptK`), of a type. The guards read no maps yet: the lookups of
the maps of the input and of those of the query that they are lowered to are related only up to the
canonical defaults of `MapLooks`. -/
def collKOf : Ty → Option CollK
  | .SetType A => if keptK (valKOf A) then some (.set (valKOf A)) else none
  | _ => none

/-- The selection of the set or map at the positions `ix` of nested tuples of the field `g` of the
input from the value of `p` (as `fieldSel`), with the kind of its values (`collKOf`). -/
def fieldColl (p : Id) : List Param → List Param → Id → List Int → Option (Expr × CollK)
  | .Param f _ :: fs, .Param f' T' :: fs', g, ix =>
    if f = g then
      match tupComp T' ix with
      | some T'' => (collKOf T'').map fun k => (ix.foldl .TupleSelect (.ADTSelector (.Variable p) f'), k)
      | none => none
    else fieldColl p fs fs' g ix
  | _, _, _, _ => none

/-- The conjuncts `cs` are those of `e`, or `e`, or none where `e` is `true`. -/
def conjsAre (e : Expr) : List Expr → Bool
  | [] => isLitB true e
  | cs => exprEq 100 (invConj cs) e

/-- The conjuncts `cs` of a branch of a typing function for the constructor `c` of a datatype state its
invariant `inv`, if it has one, at the value of `p` (`invGen`), whose fields `fs` are matched with the
fields `fs'` of Logos. -/
def invTail (F : List FunDef) (inv : Option Id) (p c : Id) (fs fs' : List Param) (cs : List Expr) :
    Bool :=
  match inv with
  | none => cs.isEmpty
  | some f => match lookup_fun F f with
    | .Ok (.FunDef _ _ [a] _ _ body) =>
      match invGen F (fieldSel p fs fs') (fieldColl p fs fs') (fun d => decide (d = c)) 8
          (fun x => if x = a then some .self else none) body with
      | some (e, .bool) => conjsAre e cs
      | _ => false
    | _ => false

/-- The names of parameters. -/
def paramNames (fs : List Param) : List Id := fs.map fun | .Param f _ => f

/-- The constructors of the sort `s` of the input. -/
def instCtors (R : InputRead) (s : Id) : List Constructor :=
  R.ctors.filter fun | .Constructor _ s1 _ => s1 == s

/-- Each typing function `g` of `A`, of the type `T` of the input, of the values of the datatype
`s'` of Logos, is that of `T`: `T` is an instance of a sort of the input at
type arguments of `argTys`, `s'` is a datatype of Logos without type parameters, each of whose
constructors `κ` matches with one of the sort, of as many fields, of distinct names, at type
arguments that are those of `T` without their refinements, and the body of `g` checks the fields
of the constructors of the sort and its invariant (`branchesOk`, `invTail`), which `κ` matches with distinct constructors,
of `s'`. -/
def typFnEntryOk (R : InputRead) (L : Link) (Q : Program) (M : List (Id × List Ty × Id))
    (A : List (Ty × Id × Id)) : Ty × Id × Id → Bool :=
  fun (T, g, s') => match T with
  | .ADTType s Ts => let i := L.nm s (erase_all Ts)
    argTys Ts && L.srt i == s &&
    (match lookup_sort (Inox.Simplified.sortsOf Q) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    ((instCtors R s).filterMap fun | .Constructor c _ _ => L.κ.lookup (c, i)).Nodup &&
    (match lookup_fun (progFuns Q) g, lookup_sort R.sorts s with
    | .Ok (.FunDef g0 [] [p] _ _ body), .Ok (.Sort s0 tps inv _) =>
      g0 == g && s0 == s && tps.length == Ts.length &&
        branchesOk R.funs A M L Q p i (tps.zip Ts) (invTail R.funs inv p) (instCtors R s) body
    | _, _ => false) &&
    ((Inox.Simplified.ctorsOf Q).all fun
      | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
        | some (c, j) => j == i && L.κ.lookup (c, i) == some c'' &&
          tyEq 100 (.ADTType s (erase_all (L.targs c''))) (.ADTType s (erase_all Ts)) &&
          (paramNames fs').Nodup &&
          match lookup_ctor R.ctors c with
          | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
            (match lookup_sort R.sorts s with
              | .Ok (.Sort _ tps _ _) =>
                L.typKinds R i (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs)
              | _ => false) &&
            (fs.zip fs').all fun
              | (.Param _ T, .Param _ _) => !isFnTy (Inox.Simplified.substTy (L.instSub R i) T)
          | _ => false
        | none => false) &&
    (instCtors R s).all fun
      | .Constructor c _ _ => match L.κ.lookup (c, i) with
        | some c'' => match lookup_ctor (Inox.Simplified.ctorsOf Q) c'' with
          | .Ok (.Constructor _ s3 _) => s3 == s'
          | _ => false
        | none => false
  | _ => false

/-- The types of fields whose values are lowered to values of their forms: integers, Booleans, reals,
strings, bit vectors, sets, maps and datatypes, maybe refined. -/
def simpleTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ | .SetType _ | .MapType _ _
  | .ADTType _ _ => true
  | .RefinementType _ T _ => simpleTy T
  | _ => false

/-- The fields of the constructors of the types of the typing functions of `A`, at their type
arguments, are of `simpleTy`. -/
def typFnsSimple (R : InputRead) (A : List (Ty × Id × Id)) : Bool :=
  A.all fun (T, _, _) => match T with
    | .ADTType s Ts => match lookup_sort R.sorts s with
      | .Ok (.Sort _ tps _ _) => (instCtors R s).all fun
        | .Constructor _ _ fs => (Inox.Simplified.substParams (tps.zip Ts) fs).all fun
          | .Param _ U => simpleTy U
      | _ => false
    | _ => false

/-- `typFnEntryOk` of each typing function of `A`. -/
def typFnOk (R : InputRead) (L : Link) (Q : Program) (M : List (Id × List Ty × Id))
    (A : List (Ty × Id × Id)) : Bool :=
  A.all (typFnEntryOk R L Q M A)

/-- What a field of the value `w` of Logos, of the type `T'` there, needs to be lowered from a
value of the type `U` of the input: the types are matched (`fieldPair`), or `U` is a refinement
by a predicate on the value alone that holds of `w`, whose base is
matched with `T'`, or `U` has a typing function of `A` that holds of `w`, of the datatype `T'`. -/
def FieldG (O : Oracle) (Ps Q : Program) (M : List (Id × List Ty × Id)) (A : List (Ty × Id × Id))
    (As : Asm) (G : Graph) (U T' : Ty) (w : Value) : Prop :=
  fieldPair (progFuns Ps) M U T' = true ∨
  (∃ y B q, U = .RefinementType y B q ∧ Inox.Input.pureExprCheck y q = true ∧
    fieldPair (progFuns Ps) M B T' = true ∧ ∃ fuel, eval O Ps true fuel (.Env [] [.Binding y w]) q = .Ok (.BoolV true)) ∨
  (∃ g s', typFnOf A U = some (g, s') ∧ T' = .ADTType s' [] ∧
    ∃ fuel tenv, fcallA As G O Q fuel g [] tenv [w] = .Ok (.BoolV true))

/-- `FieldG` of each field. -/
def FieldsG (O : Oracle) (Ps Q : Program) (M : List (Id × List Ty × Id)) (A : List (Ty × Id × Id))
    (As : Asm) (G : Graph) : List Param → List Param → List Value → Prop
  | [], [], [] => True
  | .Param _ U :: fs, .Param _ T' :: fs', w :: ws =>
    FieldG O Ps Q M A As G U T' w ∧ FieldsG O Ps Q M A As G fs fs' ws
  | _, _, _ => False

theorem select_field_app : ∀ (pre : List Param) (vpre : List Value) (f : Id) (T : Ty)
    (rest : List Param) (w : Value) (vrest : List Value), pre.length = vpre.length →
    f ∉ paramNames pre → select_field (pre ++ .Param f T :: rest) (vpre ++ w :: vrest) f = .Ok w
  | [], [], _, _, _, _, _, _, _ => by simp [select_field]
  | .Param g _ :: pre, v :: vpre, f, T, rest, w, vrest, hl, hn => by
    simp only [paramNames, List.map_cons, List.mem_cons, not_or] at hn
    simp only [List.cons_append, select_field]
    rw [dite_eq_right (Ne.symm hn.1)]
    exact select_field_app pre vpre f T rest w vrest (by simpa using hl) hn.2
  | [], _ :: _, _, _, _, _, _, hl, _ | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl

theorem nodup_tail_names {pre : List Param} {f : Id} {T : Ty} {rest : List Param}
    (h : (paramNames (pre ++ .Param f T :: rest)).Nodup) :
    f ∉ paramNames pre ∧ (paramNames ((pre ++ [.Param f T]) ++ rest)).Nodup := by
  refine ⟨fun hm => ?_, by simpa using h⟩
  simp only [paramNames, List.map_append, List.map_cons] at h hm
  exact (List.nodup_append.mp h).2.2 _ hm _ (by simp) rfl

/-- The selection of the field `f'` from the value of `p` is the value of the field. -/
theorem feval_sel {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {p c' f' s2 : Id} {tps : List Ty} {T' : Ty} {pre rest : List Param} {vpre vrest : List Value}
    {w : Value} (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ w :: vrest)))
    (hc : lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ .Param f' T' :: rest)))
    (hpre : pre.length = vpre.length) (hn : f' ∉ paramNames pre) :
    fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  simp only [Inox.Simplified.ctorsOf] at hc
  simp only [fevalA, hp, hc, Graph.Reads.sel]
  exact select_field_app pre vpre f' T' rest w vrest hpre hn

/-- The fields whose guards hold, at the selections from the value of `p`, are of `FieldG`. -/
theorem guards_sem {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Ps Q : Program}
    {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {p : Id} {fuel : Int} {env : Env}
    {c' : Id} {tps : List Ty} {s2 : Id} {iv : List Expr → Bool} :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (cs : List Expr),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk (progFuns Ps) A M p iv fs fs' cs = true →
      (∀ e ∈ cs, fevalA As G O Q fuel env e = .Ok (.BoolV true)) →
      fs'.length = vs.length →
      FieldsG O Ps Q M A As G fs fs' vs ∧
        ∃ cs0, iv cs0 = true ∧ ∀ e ∈ cs0, fevalA As G O Q fuel env e = .Ok (.BoolV true)
  | [], [], _, _, [], cs, _, _, _, _, h, hcs, _ => ⟨trivial, cs, h, hcs⟩
  | [], [], _, _, _ :: _, _, _, _, _, _, _, _, hl => by simp at hl
  | .Param x U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, hp, hc, hpre, hn, h, hcs, hl => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel := feval_sel (As := As) (G := G) (O := O) (fuel := fuel) hp hc hpre hnf
    have hrec := fun cs' (h' : guardsOk (progFuns Ps) A M p iv fs fs' cs' = true)
        (hcs' : ∀ e ∈ cs', fevalA As G O Q fuel env e = .Ok (.BoolV true)) =>
      guards_sem hO (Ps := Ps) fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs'
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' hcs' (by simpa using hl)
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hq, hfp⟩, -⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hct := hcs _ (List.Mem.head _)
        rw [feval_substVar hO (Q' := Ps) hsel (Inox.Input.pureExprCheck_sound hq) [] []] at hct
        have hr := hrec cs' h fun e he => hcs e (List.mem_cons_of_mem _ he)
        exact ⟨⟨.inr (.inl ⟨y, B, q, rfl, hq, hfp, fuel, hct⟩), hr.1⟩, hr.2⟩
      · cases h
    · next U hU =>
      split at h
      · split at h
        · next g s' g' a cs' hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, ha⟩, hT⟩, h⟩ := h
          have := Inox.Lowered.exprEq_eq _ _ _ ha
          subst this
          have hT := Inox.Lowered.tyEq_eq _ _ _ hT
          have hct := hcs _ (List.Mem.head _)
          simp only [fevalA, feval_listA, hsel] at hct
          have hr := hrec cs' h fun e he => hcs e (List.mem_cons_of_mem _ he)
          exact ⟨⟨.inr (.inr ⟨_, _, hg, hT, fuel, _, hct⟩), hr.1⟩, hr.2⟩
        · cases h
      · simp only [Bool.and_eq_true] at h
        have hr := hrec cs h.2 hcs
        exact ⟨⟨.inl h.1, hr.1⟩, hr.2⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, h, _, _ => by
    simp [guardsOk] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, hl => by simp at hl

theorem feval_boolA_true {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int}
    {env : Env} {e : Expr} (h : feval_boolA As G O Q fuel env e = .Ok true) :
    fevalA As G O Q fuel env e = .Ok (.BoolV true) := by
  unfold feval_boolA at h
  split at h
  · next v hv => cases v <;> simp at h; subst h; exact hv
  · cases h
  · cases h

/-- Each conjunct of a conjunction that evaluates to `true` does. -/
theorem andG_true {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_andA As G O Q fuel env es = .Ok (.BoolV true) →
      ∀ e ∈ es, fevalA As G O Q fuel env e = .Ok (.BoolV true)
  | [], _, _, he => by simp at he
  | e :: es, h, e', he => by
    unfold feval_andA at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · exact feval_boolA_true hb
        · exact andG_true h e' he
      · cases h
    · cases h
    · cases h

/-- Each conjunct of a branch that evaluates to `true` does. -/
theorem conjsG_true {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {g : Expr} (h : fevalA As G O Q fuel env g = .Ok (.BoolV true)) :
    ∀ e ∈ conjsOf g, fevalA As G O Q fuel env e = .Ok (.BoolV true) := by
  cases g with
  | And es =>
    simp only [conjsOf]
    simp only [fevalA] at h
    exact andG_true h
  | _ => intro e he; simp only [conjsOf, List.mem_singleton] at he; subst he; exact h

/-- Where the body of a typing function holds of a value of the constructor that `κ` matches with
the constructor `c` of the input, the fields of `c` have guards that hold. -/
theorem branches_sem {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {A : List (Ty × Id × Id)} {M : List (Id × List Ty × Id)} {L : Link} {p i c' : Id}
    {σ : List (Id × Ty)} {tps : List Ty} {vs : List Value}
    {iv : Id → List Param → List Param → List Expr → Bool}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps vs)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOk F A M L Q p i σ iv cs e = true →
      fevalA As G O Q fuel env e = .Ok (.BoolV true) →
      (cs.filterMap fun | .Constructor c _ _ => L.κ.lookup (c, i)).Nodup →
      ∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup (c, i) = some c' →
      ∃ s2 fs', lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 fs') ∧
        ∃ gs, guardsOk F A M p (iv c (Inox.Simplified.substParams σ fs) fs')
            (Inox.Simplified.substParams σ fs) fs' gs = true ∧
          ∀ e ∈ gs, fevalA As G O Q fuel env e = .Ok (.BoolV true)
  | [], _, _, _, _, _, _, _, hm, _ => by simp at hm
  | .Constructor c1 s1 fs1 :: cs, e, h, he, hnd, c, s, fs, hm, hk => by
    simp only [List.filterMap_cons] at hnd
    simp only [branchesOk] at h
    split at h
    · next c1' hk1 =>
      rw [hk1] at hnd
      simp only [List.nodup_cons] at hnd
      obtain ⟨hn1, hnd⟩ := hnd
      have hmem : ∀ c0 s0 fs0, Constructor.Constructor c0 s0 fs0 ∈ cs →
          L.κ.lookup (c0, i) = some c' → c1' ≠ c' := by
        intro c0 s0 fs0 hm0 hk0 heq
        subst heq
        exact hn1 (List.mem_filterMap.mpr ⟨_, hm0, by simp [hk0]⟩)
      split at h
      · next k1 s1' fs1' hl1 =>
        rcases List.mem_cons.mp hm with hm | hm
        · simp only [Constructor.Constructor.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          rw [hk] at hk1
          cases hk1
          have hl1' := hl1
          obtain ⟨_, _, _, hn⟩ := Inox.Simplified.lookup_ctor_mem hl1
          cases hn
          split at h
          · next hg => exact ⟨_, _, hl1', [], hg, fun _ h => by simp at h⟩
          · split at h
            · next p' c'' g rest =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨rfl, rfl⟩, hg⟩, -⟩ := h
              simp only [fevalA, feval_boolA, hp] at he
              rw [dite_eq_left (by simp)] at he
              exact ⟨_, _, hl1', _, hg, conjsG_true he⟩
            · cases h
        · have hne := hmem c s fs hm hk
          split at h
          · exact branches_sem hp cs e h he hnd c s fs hm hk
          · split at h
            · next p' c'' g rest =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, h⟩ := h
              simp only [fevalA, feval_boolA, hp] at he
              rw [dite_eq_right (by simpa using hne)] at he
              exact branches_sem hp cs rest h he hnd c s fs hm hk
            · cases h
      · cases h
    · cases h

/-- The typing function of `A` of a type is one of `A` of this type. -/
theorem typFnOf_mem {A : List (Ty × Id × Id)} {U : Ty} {g s' : Id}
    (h : typFnOf A U = some (g, s')) : (U, g, s') ∈ A := by
  simp only [typFnOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨T0, g0, s0⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hT := Inox.Lowered.tyEq_eq _ _ _ (List.find?_some (p := fun (x : Ty × Id × Id) => tyEq 100 x.1 U) hf)
  subst hT
  exact List.mem_of_find?_eq_some hf

/-! ## The calls of the typing functions of the query have Boolean values -/

/-- `e` evaluates to a Boolean, the same with all fuel from some on. -/
def Tot (As : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (e : Expr) : Prop :=
  ∃ b f0, ∀ f, f0 ≤ f → fevalA As G O Q f env e = .Ok (.BoolV b)

theorem tot_of {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {e : Expr}
    (hO : O.Sound) {f0 : Int} {b : Bool} (h : fevalA As G O Q f0 env e = .Ok (.BoolV b)) :
    Tot As G O Q env e :=
  ⟨b, f0, fun _ hf => (Inox.FMono.feval_mono_all hO hf e env).ok h⟩

/-- The conjunction of the expressions `es` has a Boolean value. -/
def TotL (As : Asm) (G : Graph) (O : Oracle) (Q : Program) (env : Env) (es : List Expr) : Prop :=
  ∃ b f0, ∀ f, f0 ≤ f → feval_andA As G O Q f env es = .Ok (.BoolV b)

theorem totL_cons {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {e : Expr}
    {es : List Expr} (h : Tot As G O Q env e) (hs : TotL As G O Q env es) :
    TotL As G O Q env (e :: es) := by
  obtain ⟨b, f0, he⟩ := h
  obtain ⟨b', f1, hr⟩ := hs
  refine ⟨b && b', max f0 f1, fun f hf => ?_⟩
  rw [feval_andA]
  simp only [feval_boolA, he f (by omega)]
  cases b <;> simp [hr f (by omega)]

/-- A conjunction whose conjuncts all hold holds. -/
theorem feval_andA_all {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, fevalA As G O Q fuel env e = .Ok (.BoolV true)) →
      feval_andA As G O Q fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_andA]
  | e :: es, h => by
    simp only [feval_andA, feval_boolA, h e (List.Mem.head _), dite_true]
    exact feval_andA_all fun e' he => h e' (List.mem_cons_of_mem _ he)

theorem conjs_total {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {g : Expr}
    (h : TotL As G O Q env (conjsOf g)) : Tot As G O Q env g := by
  obtain ⟨b, f0, hb⟩ := h
  cases g with
  | And es => exact ⟨b, f0, fun f hf => by simp only [fevalA]; exact hb f hf⟩
  | _ => exact ⟨b, f0, fun f hf => feval_and_one (hb f hf)⟩

/-- The guards of the fields of a value, where the calls of typing functions at its fields have
Boolean values, have Boolean values. -/
theorem guards_total {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {p : Id}
    {env : Env} {c' : Id} {tps : List Ty} {s2 : Id} {iv : List Expr → Bool}
    (hiv : ∀ cs, iv cs = true → TotL As G O Q env cs) :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (cs : List Expr) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk F A M p iv fs fs' cs = true →
      O.params_have_types Q E vs fs' = true →
      (∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
        ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) →
      TotL As G O Q env cs
  | [], [], _, _, _, cs, _, _, _, _, _, h, _, _ => hiv cs h
  | .Param x U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, E, hp, hc, hpre, hn, h, ht,
      hih => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hw, ht⟩ := ht
    have hrec := fun cs' (h' : guardsOk F A M p iv fs fs' cs' = true) =>
      guards_total hO hTQ hiv fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs' _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' ht
        (fun w' hw' => hih w' (List.mem_cons_of_mem _ hw'))
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hq, hfp⟩, hk⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        refine totL_cons ?_ (hrec cs' h)
        · have hpe := Inox.Input.pureExprCheck_sound hq
          have hl : lookup_var (env_vars (.Env [] [.Binding y w])) y = .Ok w := by
            simp [env_vars, lookup_var]
          obtain ⟨w', hw', c, rfl⟩ := pkind_eval (A := As) (G := G) (P := Q) (fuel := 0) hO.toSoundRest q
            (.Env [] [.Binding y w]) _ _ (fun z k hz => by
              split at hz
              · next hzy => subst hzy; cases hz; exact ⟨w, hl, valKOf_has hO hTQ hw⟩
              · cases hz) hk
          have hself := feval_substVar (A := As) (G := G) hO (Q := Q) (Q' := Q) (fuel := 0)
            (s := .Variable y) (by simpa only [fevalA] using hl) hpe [] []
          rw [substVar_self hpe] at hself
          rw [hself, ← feval_substVar hO (hsel 0) hpe] at hw'
          exact tot_of hO hw'
      · cases h
    · next U0 hU =>
      split at h
      · split at h
        · next g s' g' a cs' hg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hgg, ha⟩, hT⟩, h⟩ := h
          subst g'
          have := Inox.Lowered.exprEq_eq _ _ _ ha
          subst this
          have hT := Inox.Lowered.tyEq_eq _ _ _ hT
          subst hT
          refine totL_cons ?_ (hrec cs' h)
          · obtain ⟨b, f0, hb⟩ := hih w (List.Mem.head _) _ g s' E (typFnOf_mem hg) hw
            exact ⟨b, f0, fun f hf => by simp only [fevalA, feval_listA, hsel]; exact hb f hf⟩
        · cases h
      · simp only [Bool.and_eq_true] at h
        exact hrec cs h.2
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => by
    simp [guardsOk] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, ht, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht

/-- The body of a typing function, at a value of a constructor of Logos whose fields are typed
and where the calls of typing functions at its fields have Boolean values, has a Boolean value. -/
theorem branches_total {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {A : List (Ty × Id × Id)} {M : List (Id × List Ty × Id)} {L : Link}
    {p : Id} {σ : List (Id × Ty)} {env : Env} {cv : Id} {tps : List Ty} {vs : List Value}
    {sv : Id} {fsv : List Param} {E : Env} {iv : Id → List Param → List Param → List Expr → Bool}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV cv tps vs))
    (hl : lookup_ctor (Inox.Simplified.ctorsOf Q) cv = .Ok (.Constructor cv sv fsv))
    (hn : (paramNames fsv).Nodup) (ht : O.params_have_types Q E vs fsv = true)
    (hih : ∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOk F A M L Q p i σ iv cs e = true →
      (∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup (c, i) = some cv →
        ∀ es, iv c (Inox.Simplified.substParams σ fs) fsv es = true → TotL As G O Q env es) →
      Tot As G O Q env e
  | [], e, h, _ => by
    cases e with
    | BooleanLiteral b =>
      cases b
      · simp [branchesOk, isTrueE] at h
      · exact tot_of (f0 := 0) (b := true) hO (by simp [fevalA])
    | _ => simp [branchesOk, isTrueE] at h
  | .Constructor c1 s1 fs1 :: cs, e, h, hiv => by
    have hiv' := fun c s fs hm => hiv c s fs (List.mem_cons_of_mem _ hm)
    simp only [branchesOk] at h
    split at h
    · next c' hk1 =>
      split at h
      · next k1 s1' fs1' hl1 =>
        obtain ⟨_, _, _, hn1⟩ := Inox.Simplified.lookup_ctor_mem hl1
        cases hn1
        split at h
        · exact branches_total hO hTQ hp hl hn ht hih cs e h hiv'
        · split at h
          · next p' c'' g rest =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hpp, hcc⟩, hg⟩, hr⟩ := h
            subst p' c''
            by_cases hc : c' = cv
            · subst hc
              rw [hl] at hl1
              simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hl1
              obtain ⟨-, -, rfl⟩ := hl1
              have hgt := guards_total (cs := conjsOf g) hO hTQ
                (hiv c1 s1 fs1 (List.Mem.head _) hk1) _ fsv [] [] vs E
                (by simpa using hp) (by simpa using hl) rfl (by simpa using hn) hg ht hih
              obtain ⟨b, f0, hb⟩ := conjs_total hgt
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_left (by simp)]
                exact hb f hf⟩
            · obtain ⟨b, f0, hb⟩ := branches_total hO hTQ hp hl hn ht hih cs rest hr hiv'
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dite_eq_right (by simpa using hc)]
                exact hb f hf⟩
          · cases h
      · cases h
    · cases h

/-- Two elements of a list that `f` gives the same value are the same, where the values are distinct. -/
theorem filterMap_nodup_inj {α β : Type} {f : α → Option β} {x y : α} {b : β} :
    ∀ {l : List α}, (l.filterMap f).Nodup → x ∈ l → y ∈ l → f x = some b → f y = some b → x = y
  | [], _, h, _, _, _ => by simp at h
  | z :: l, hn, hx, hy, fx, fy => by
    have key : ∀ {w}, w ∈ l → f w = some b → f z ≠ some b := fun hw fw fz => by
      simp only [List.filterMap_cons, fz, List.nodup_cons] at hn
      exact hn.1 (List.mem_filterMap.mpr ⟨_, hw, fw⟩)
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd fx (key hy' fy)
    · exact absurd fy (key hx' fx)
    · refine filterMap_nodup_inj (l := l) ?_ hx' hy' fx fy
      simp only [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.mp hn).2

theorem select_substParams (σ : List (Id × Ty)) (g : Id) : ∀ (fs : List Param) (vs : List Value),
    select_field (Inox.Simplified.substParams σ fs) vs g = select_field fs vs g
  | [], _ => rfl
  | .Param _ _ :: _, [] => rfl
  | .Param f _ :: fs, v :: vs => by
    simp only [Inox.Simplified.substParams, select_field, select_substParams σ g fs vs]

theorem isPrim_of_has {k : ValK} (hk : k ≠ .other) {v : Value} (h : k.has v) : IsPrim v = true := by
  cases k <;> first
    | exact absurd rfl hk
    | (obtain ⟨_, rfl⟩ := h; rfl)
    | (obtain ⟨_, _, rfl, _⟩ := h; rfl)

theorem nthTy_val {O : Oracle} {P : Program} {E : Env} :
    ∀ {vs : List Value} {Ts : List Ty} {i : Int} {T : Ty},
      List.Forall₂ (fun v t => O.has_type P E v t = true) vs Ts → nthTy Ts i = some T →
        ∃ w, nth vs i = .Ok w ∧ O.has_type P E w T = true
  | [], [], _, _, _, h => by simp [nthTy] at h
  | v :: vs, T0 :: Ts, i, T, .cons h1 hs, h => by
    unfold nthTy at h
    unfold nth
    split at h
    · next hi => cases h; exact ⟨v, by simp [hi], h1⟩
    · next hi => simpa [hi] using nthTy_val hs h

/-- The component at the positions `ix` of a value of a tuple type of the query (`tupComp`) is of
the type of that component. -/
theorem tupComp_val {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {E : Env} :
    ∀ (ix : List Int) {T T'' : Ty} {w : Value}, tupComp T ix = some T'' →
      O.has_type Q E w T = true → ∃ w'', tupSelV w ix = .Ok w'' ∧ O.has_type Q E w'' T''
  | [], T, T'', w, h, hw => by
    simp only [tupComp, Option.some.injEq] at h; subst h; exact ⟨w, rfl, hw⟩
  | i :: ix, T, T'', w, h, hw => by
    cases T <;> simp only [tupComp, reduceCtorEq] at h
    case TupleType Ts =>
    obtain ⟨T0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTQ).1 hw
    obtain ⟨w0, hn, ht0⟩ := nthTy_val hvs h0
    obtain ⟨w'', h2, h3⟩ := tupComp_val hO hTQ ix h1 ht0
    exact ⟨w'', by simp only [tupSelV, hn, h2], h3⟩

/-- The selections `TupleSelect` at the positions `ix`, in the query, give the component of the
value of `b` there (`tupSelV`). -/
theorem feval_tupPath {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {fuel : Int} :
    ∀ (ix : List Int) {b : Expr} {u w : Value}, fevalA As G O Q fuel env b = .Ok u →
      tupSelV u ix = .Ok w → fevalA As G O Q fuel env (ix.foldl .TupleSelect b) = .Ok w
  | [], b, u, w, hb, h => by simp only [tupSelV, Result.Ok.injEq] at h; subst h; exact hb
  | i :: ix, b, u, w, hb, h => by
    cases u <;> simp only [tupSelV, reduceCtorEq] at h
    case TupleV vs =>
    cases hn : nth vs i <;> simp only [hn, reduceCtorEq] at h
    case Ok w0 =>
    exact feval_tupPath ix (b := .TupleSelect b i) (by simp only [fevalA, hb, hn]) h

/-- The selections `TupleSelect` at the positions `ix`, in the input, give the component of the
value of `b` there (`tupSelV`). -/
theorem eval_with_tupPath {O : Oracle} {qa : Question → Bool} {P : Program} {env : Env}
    {fuel : Int} : ∀ (ix : List Int) {b : Expr} {u w : Value}, eval_with O qa P true fuel env b = .Ok u →
      tupSelV u ix = .Ok w → eval_with O qa P true fuel env (ix.foldl .TupleSelect b) = .Ok w
  | [], b, u, w, hb, h => by simp only [tupSelV, Result.Ok.injEq] at h; subst h; exact hb
  | i :: ix, b, u, w, hb, h => by
    cases u <;> simp only [tupSelV, reduceCtorEq] at h
    case TupleV vs =>
    cases hn : nth vs i <;> simp only [hn, reduceCtorEq] at h
    case Ok w0 =>
    exact eval_with_tupPath ix (b := .TupleSelect b i) (by simp only [eval_with, hb, hn]) h

/-- The selection of a field from the value of `p` (`fieldSel`) gives the value of the field of the
value of the input that it is lowered from. -/
theorem fieldSel_val {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {L : Link} {B : Id → List Ty} {p : Id} {env : Env} {c' : Id}
    {tps : List Ty} {s2 g : Id} {ix : List Int} {e : Expr} {k : ValK} :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      O.params_have_types Q E vs fs' = true → fieldSel p fs fs' g ix = some (e, k) →
      ∃ w, LowV As G O Q env e k w ∧
        ∃ u, select_field fs (upVs L B vs) g = .Ok u ∧ tupSelV u ix = .Ok w
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, [], E, _, _, _, _, ht, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, E, hp, hc, hpre, hn, ht, h => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    simp only [fieldSel] at h
    split at h
    · next hfg =>
      subst hfg
      split at h
      · next T'' hT =>
        split at h
        · cases h
        · next hk =>
          cases h
          obtain ⟨w'', hsv, hty⟩ := tupComp_val hO hTQ ix hT ht.1
          have hw := valKOf_has hO hTQ hty
          refine ⟨w'', ⟨hw, fun fuel => feval_tupPath ix (feval_sel hp hc hpre hnf) hsv⟩,
            upV L B w, by simp only [upVs, select_field, dite_true], ?_⟩
          cases ix with
          | nil =>
            simp only [tupSelV, Result.Ok.injEq] at hsv; subst hsv
            rw [upV_prim (isPrim_of_has hk hw)]; rfl
          | cons i ix =>
            cases w <;> simp only [tupSelV, reduceCtorEq] at hsv
            simp only [upV]; exact hsv
      · cases h
    · next hfg =>
      obtain ⟨w', h1, h2⟩ := fieldSel_val (As := As) (G := G) hO hTQ fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' ht.2 h
      exact ⟨w', h1, by simpa only [upVs, select_field, hfg, dite_false] using h2⟩
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp [fieldSel] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp [fieldSel] at h

/-- The values of a type are of its kind of collections. -/
theorem collKOf_has {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env}
    {v : Value} {T : Ty} {k : CollK} (hk : collKOf T = some k) (h : O.has_type P E v T = true) :
    k.has v := by
  cases T <;> simp only [collKOf, reduceCtorEq] at hk
  case SetType A =>
    split at hk
    · cases hk
      obtain ⟨b, xs, rfl, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).1 h
      exact ⟨b, xs, rfl, fun x hx => valKOf_has hO hTW (hxs x hx)⟩
    · cases hk

/-- The selection of a set or a map from the value of `p` (`fieldColl`) gives the value of the
field of the value of the input that it is lowered from. -/
theorem fieldColl_val {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {L : Link} {B : Id → List Ty} {p : Id} {env : Env} {c' : Id}
    {tps : List Ty} {s2 g : Id} {ix : List Int} {e : Expr} {k : CollK} :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      O.params_have_types Q E vs fs' = true → fieldColl p fs fs' g ix = some (e, k) →
      ∃ w, CollLowV As G O Q env e k w ∧ k.has w ∧
        ∃ u, select_field fs (upVs L B vs) g = .Ok u ∧ tupSelV u ix = .Ok w
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, [], E, _, _, _, _, ht, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht
  | .Param f U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, E, hp, hc, hpre, hn, ht, h => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    simp only [fieldColl] at h
    split at h
    · next hfg =>
      subst hfg
      split at h
      · next T'' hT =>
        obtain ⟨k', hk, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨w'', hsv, hty⟩ := tupComp_val hO hTQ ix hT ht.1
        have hw := collKOf_has hO hTQ hk hty
        refine ⟨w'', ⟨CollK.shape_of_has hw, fun fuel => feval_tupPath ix (feval_sel hp hc hpre hnf) hsv⟩,
          hw, upV L B w, by simp only [upVs, select_field, dite_true], ?_⟩
        cases ix with
        | nil =>
          simp only [tupSelV, Result.Ok.injEq] at hsv; subst hsv
          rename_i k'
          cases k' with
          | set => obtain ⟨_, _, rfl, _⟩ := hw; rfl
          | map => obtain ⟨_, _, _, _, rfl, _⟩ := hw; rfl
        | cons i ix =>
          cases w <;> simp only [tupSelV, reduceCtorEq] at hsv
          simp only [upV]; exact hsv
      · cases h
    · next hfg =>
      obtain ⟨w', h1, h0, h2⟩ := fieldColl_val (As := As) (G := G) hO hTQ fs fs' (pre ++ [.Param f' T'])
        (vpre ++ [w]) ws _ (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' ht.2 h
      exact ⟨w', h1, h0, by simpa only [upVs, select_field, hfg, dite_false] using h2⟩
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp [fieldColl] at h
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp [fieldColl] at h

/-- The conjuncts that state an invariant (`invTail`) have a Boolean value, which is that of the
invariant at a value of the input whose fields `us` have the primitive values that the selections of them
from the value of `p` have, and the sets and maps that the selections of collections (`fieldColl`)
have, with enough fuel. -/
theorem invTail_valOf {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    {R : InputRead} {p : Id} {env : Env}
    {c s : Id} {σ : List (Id × Ty)} {fs fs' : List Param}
    {us : List Value} {inv : Option Id} {es : List Expr}
    (hsel : ∀ g ix e k, fieldSel p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
      ∃ w, LowV As G O Q env e k w ∧ ∃ u, select_field fs us g = .Ok u ∧ tupSelV u ix = .Ok w)
    (hcol : ∀ g ix e k, fieldColl p (Inox.Simplified.substParams σ fs) fs' g ix = some (e, k) →
      ∃ w, CollLowV As G O Q env e k w ∧ ∃ u u', select_field fs us g = .Ok u ∧
        tupSelV u ix = .Ok u' ∧ CollSame O k u' w)
    (hlc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs))
    (h : invTail R.funs inv p c (Inox.Simplified.substParams σ fs) fs' es = true) :
    ∃ b, (∀ fuel, feval_andA As G O Q fuel env es = .Ok (.BoolV b)) ∧
      ∀ f, inv = some f → ∀ Ts args tenv, ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
        call_with O qa R.program true fuel f args tenv [.ADTV c Ts us] = .Ok (.BoolV b) := by
  unfold invTail at h
  split at h
  · simp only [List.isEmpty_iff] at h
    subst h
    exact ⟨true, fun _ => by simp only [feval_andA], fun f hf => by cases hf⟩
  · next f =>
    split at h
    · next f0 tparams a pts r body hlf =>
      split at h
      · next e hg =>
        have key : ∀ Ts E', lookup_var (env_vars E') a = .Ok (.ADTV c Ts us) →
            GenV As G O Q R.program env E' body e .bool := fun Ts E' hE' => by
          refine invGen_eval (v := .ADTV c Ts us) hO (fun g ix e1 k1 hs => ?_)
            (fun g ix e1 k1 hs => ?_) (fun d qa fuel E1 x hx => ?_) 8 _ body e .bool E'
            (fun x s hx => ?_) hg
          · obtain ⟨w, h1, u, h2, h3⟩ := hsel _ _ _ _ hs
            refine ⟨w, h1, fun qa fuel E1 x hx => eval_with_tupPath ix ?_ h3⟩
            simp only [eval_with, hx, hlc]
            exact h2
          · obtain ⟨w, h1, u, u', h2, h3, h4⟩ := hcol _ _ _ _ hs
            refine ⟨w, h1, u', h4, fun qa fuel E1 x hx => eval_with_tupPath ix ?_ h3⟩
            simp only [eval_with, hx, hlc]
            exact h2
          · simp only [eval_with, hx]
          · split at hx
            · next hxa => subst hxa; cases hx; exact ⟨_, hE', rfl⟩
            · cases hx
        obtain ⟨b, h1, -⟩ := genV_bool (key [] (.Env [] [.Binding a (.ADTV c [] us)])
          (by simp [env_vars, lookup_var]))
        refine ⟨b, fun fuel => ?_, fun f' hf' Ts args tenv => ?_⟩
        · unfold conjsAre at h
          split at h
          · cases lit_val h h1
            simp only [feval_andA]
          · have := Inox.Lowered.exprEq_eq _ _ _ h
            subst this
            have h1 := h1 fuel
            match es with
            | [] => simpa [invConj, feval_andA, fevalA] using h1
            | [x] =>
              simp only [invConj] at h1
              simp only [feval_andA, feval_boolA, h1]
              cases b <;> rfl
            | x :: y :: es => simpa only [invConj, fevalA] using h1
        · cases hf'
          obtain ⟨b', h3, N, h4⟩ := genV_bool (key Ts (.Env (bind_types tparams args tenv)
            [.Binding a (.ADTV c Ts us)]) (by simp [env_vars, lookup_var]))
          have : b' = b := by have := (h1 0).symm.trans (h3 0); simpa using this.symm
          subst this
          refine ⟨max (N + 1) 1, fun qa fuel hf => ?_⟩
          unfold call_with
          rw [dite_eq_right (by omega)]
          simp only [InputRead.program, hlf, bind_all]
          exact h4 qa (fuel - 1) (by omega)
      · cases h
    · cases h

/-- The conjuncts that state an invariant (`invTail`) have a Boolean value, which is that of the
invariant at the value of the input, with enough fuel. -/
theorem invTail_val {As : Asm} {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) {R : InputRead} {L : Link} {B : Id → List Ty} {p : Id} {env : Env}
    {c c' : Id} {tps : List Ty} {s s2 : Id} {σ : List (Id × Ty)} {fs fs' : List Param}
    {vs : List Value} {E : Env} {inv : Option Id} {es : List Expr}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps vs))
    (hc : lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 fs'))
    (hn : (paramNames fs').Nodup) (ht : O.params_have_types Q E vs fs' = true)
    (hlc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs))
    (h : invTail R.funs inv p c (Inox.Simplified.substParams σ fs) fs' es = true) :
    ∃ b, (∀ fuel, feval_andA As G O Q fuel env es = .Ok (.BoolV b)) ∧
      ∀ f, inv = some f → ∀ Ts args tenv, ∃ N, ∀ (qa : Question → Bool) fuel, N ≤ fuel →
        call_with O qa R.program true fuel f args tenv [.ADTV c Ts (upVs L B vs)] = .Ok (.BoolV b) :=
  invTail_valOf hO (fun g ix e k hs => by
    obtain ⟨w, h1, u, h2, h3⟩ := fieldSel_val (As := As) (G := G) (L := L) (B := B) hO hTQ
      (Inox.Simplified.substParams σ fs) fs' [] [] vs E
      (by simpa using hp) (by simpa using hc) rfl (by simpa using hn) ht hs
    exact ⟨w, h1, u, by rwa [select_substParams] at h2, h3⟩) (fun g ix e k hs => by
    obtain ⟨w, h1, h0, u, h2, h3⟩ := fieldColl_val (As := As) (G := G) (L := L) (B := B) hO hTQ
      (Inox.Simplified.substParams σ fs) fs' [] [] vs E
      (by simpa using hp) (by simpa using hc) rfl (by simpa using hn) ht hs
    exact ⟨w, h1, u, w, by rwa [select_substParams] at h2, h3, .refl h0⟩) hlc h

/-- The calls of the typing functions of `A` at values of their datatypes of Logos have Boolean
values. -/
theorem typing_total {As : Asm} {G : Graph} [G.Reads] {O : Oracle} {R : InputRead} {L : Link}
    {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} (hO : O.Sound) {Q : Program}
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true)
    (hG : ∀ T g s', (T, g, s') ∈ A → G g = none) :
    ∀ n v, sizeOf v < n → ∀ U g s' E tenv, (U, g, s') ∈ A →
      O.has_type Q E v (.ADTType s' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] tenv [v] = .Ok (.BoolV b)
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, U, g, s', E, tenv, hm, h => by
    have hc := List.all_eq_true.mp hA _ hm
    simp only [typFnEntryOk] at hc
    cases U with
    | ADTType s Ts =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨-, hsQ⟩, hnd⟩, hfn⟩, hcs⟩, -⟩ := hc
      have hnd := of_decide_eq_true hnd
      have hG' := hG _ _ _ hm
      cases Q with
      | Program fns cs ss is eqs ft =>
      (rw [(hTQ.so hO).has_type] at h <;> try twf)
      cases v with
      | ADTV c'' tps' vs =>
        simp only at h
        split at h
        · next c1 s2 fields' hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at hsQ
            obtain ⟨-, rfl⟩ := hsQ
            have hpv' : O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] []) vs fields'
                = true := by simpa [bind_types] using hpv
            obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
            cases hk
            have hcc := List.all_eq_true.mp hcs _ hmem
            simp only [bne_self_eq_false, Bool.false_or] at hcc
            split at hcc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
              obtain ⟨⟨⟨⟨hji, hκ⟩, -⟩, hnodup⟩, hcc⟩ := hcc
              split at hfn
              · rename_i g0 p _ _ body s4 tps4 inv4 eq4 hlf hls4
                simp only [Bool.and_eq_true, beq_iff_eq] at hfn
                obtain ⟨⟨⟨hg0, -⟩, -⟩, hbr⟩ := hfn
                subst g0
                simp only [progFuns] at hlf
                have hp : lookup_var (env_vars (.Env [] [.Binding p
                    (.ADTV c'' (erase_all (O.resolve_all (env_types E) [])) vs)])) p =
                    .Ok (.ADTV c'' (erase_all (O.resolve_all (env_types E) [])) vs) := by
                  simp [env_vars, lookup_var]
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hiv : ∀ c s1 fs, Constructor.Constructor c s1 fs ∈ instCtors R s →
                    L.κ.lookup (c, L.nm s (erase_all Ts)) = some c'' →
                    ∀ es, invTail R.funs inv4 p c (Inox.Simplified.substParams (tps4.zip Ts) fs)
                      fields' es = true → TotL As G O (.Program fns cs ss is eqs ft)
                        (.Env [] [.Binding p
                          (.ADTV c'' (erase_all (O.resolve_all (env_types E) [])) vs)]) es := by
                  intro c s1 fs hcm hck es hes
                  split at hcc
                  · next c0 s0 fs0 hlc0 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcc
                    obtain ⟨⟨⟨⟨hc0, hs0⟩, -⟩, -⟩, -⟩ := hcc
                    subst c0 s0
                    have := filterMap_nodup_inj hnd hcm
                      (y := .Constructor _ s fs0) (by
                        simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                        exact (Inox.Simplified.lookup_ctor_mem hlc0).1) hck (beq_iff_eq.mp hκ)
                    simp only [Constructor.Constructor.injEq] at this
                    obtain ⟨rfl, rfl, rfl⟩ := this
                    obtain ⟨b, h1, -⟩ := invTail_val (As := As) (G := G) (B := L.targs) (L := L)
                      hO hTQ hp (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv' hlc0 hes
                    exact ⟨b, 0, fun f _ => h1 f⟩
                  · cases hcc
                obtain ⟨b, f0, hb⟩ := branches_total hO hTQ hp
                  (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv'
                  (fun w hw U g s'' E' hm' ht' =>
                    typing_total hO hTQ hA hG n w (hvs w hw) U g s'' E' _ hm' ht')
                  (instCtors R s) body hbr hiv
                refine ⟨b, max f0 0 + 1, fun f hf => ?_⟩
                unfold fcallA
                rw [dite_eq_right (by omega), hG']
                simp only [hlf, bind_all, bind_types]
                exact hb (f - 1) (by omega)
              · cases hfn
            · cases hcc
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp at hc

theorem nfn_of_zip {σ : List (Id × Ty)} : ∀ {fs fs' : List Param}, fs.length = fs'.length →
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ _) => !isFnTy (Inox.Simplified.substTy σ T)) = true →
      noFnParams (Inox.Simplified.substParams σ fs)
  | [], _, _, _, _, _, hm => by simp [Inox.Simplified.substParams] at hm
  | .Param g U :: fs, .Param _ _ :: fs', hl, h, f, T, hm => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Inox.Simplified.substParams] at hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact nfn_of_zip (by simpa using hl) h.2 f T hm
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

theorem params_len {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {E : Env} :
    ∀ {vs : List Value} {fs : List Param}, O.params_have_types Q E vs fs = true →
      fs.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by (rw [(hTQ.so hO).params_have_types] at h <;> try twf); simp at h
  | v :: vs, .Param f T :: fs, h => by
    (rw [(hTQ.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simpa using params_len hO hTQ h.2

/-- A field of an instance of `Link.rich` of no function type whose kind (`Link.fieldKind`) is of
`selfK`, whose value `v` of the query is of `FieldG` at the type `U` of the field at the type arguments
of the instance, has a kind of its type at these type arguments without their refinements `Ue`, that
of `fieldKindOfTy`, or one that `upV` of `v` is of and is lowered to `v` at. -/
theorem rich_up_field {O : Oracle} (hO : O.Sound) {Ps Q : Program} (hTQ : O.TypingWF Q) {L : Link}
    {R : InputRead} {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {As : Asm} {G : Graph}
    (hA : typFnOk R L Q M A = true) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hcoll : ∀ xs, Dist O Ps xs → Cd.coll xs) {K : CMap} {C : Codes} {CT : DCodes} {B : Id → List Ty}
    {i f : Id} {U Ue T' : Ty} {v : Value} {E' : Env} (hi : L.rich i = true) (hn : isFnTy Ue = false)
    (he : erase U = erase Ue) (hs : selfK (L.fieldKind R i (.Param f Ue)) = true)
    (hg : FieldG O Ps Q M A As G U T' v) (hv : O.has_type Q E' v T' = true) :
    L.fieldKind R i (.Param f Ue) = fieldKindOfTy L.nm Ue ∨
      (VK K C (L.fieldKind R i (.Param f Ue)) (upV L B v) v CT ∧
        Has T Cd (L.fieldKind R i (.Param f Ue)) (upV L B v)) := by
  rw [fieldKind_rich hi hn] at hs ⊢
  cases hk : kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) Ue with
  | none => exact .inl rfl
  | some k =>
    simp only [hk, Option.getD_some] at hs ⊢
    have hd : ∀ (s : Id) (tps : List Ty), (fun _ _ => true : Id → List Ty → Bool) s (erase_all tps) =
        (fun _ _ => true : Id → List Ty → Bool) s tps := fun _ _ => rfl
    have hnm : ∀ (s : Id) (tps : List Ty), (fun s tps => L.nm s (erase_all tps)) s (erase_all tps) =
        (fun s tps => L.nm s (erase_all tps)) s tps := fun s tps => by
      simp only [erase_all_erase_all]
    have hfk : fieldKindOfTy L.nm Ue = fieldKindOfTy L.nm U := by
      rw [← fieldKindOfTy_erase L.nm Ue, ← he, fieldKindOfTy_erase]
    -- the kinds of the type at the type arguments, with and without their refinements, are the same
    have hkU : ∀ (hsU : eraseSimple (erase U) = true),
        kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) U = some k := by
      intro hsU
      rw [← kA_erase hd hnm U hsU, he, kA_erase hd hnm Ue (he ▸ hsU), hk]
    -- a datatype of the input has the kind of `fieldKindOfTy`
    have hadt : ∀ (D : Ty) (s : Id) (tps : List Ty), baseTy D = .ADTType s tps →
        fieldKindOfTy L.nm D = fieldKindOfTy L.nm U →
        kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) D = some k →
        k = fieldKindOfTy L.nm Ue := by
      intro D s tps hb hD hkD
      rw [← kA_baseTy, hb] at hkD
      simp only [kA, ite_true, Option.some.injEq] at hkD
      rw [hfk, ← hD, ← fieldKindOfTy_baseTy, hb, ← hkD]
      rfl
    -- the fields of the types that `fieldPair` matches
    have hpair : ∀ D, fieldPair (progFuns Ps) M D T' = true →
        fieldKindOfTy L.nm D = fieldKindOfTy L.nm U →
        kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) D = some k →
        k = fieldKindOfTy L.nm Ue ∨ (VK K C k (upV L B v) v CT ∧ Has T Cd k (upV L B v)) := by
      intro D hp hD hkD
      cases hb : baseTy D with
      | ADTType s tps => exact .inl (hadt D s tps hb hD hkD)
      | RefinementType y V q => exact absurd hb (baseTy_not_ref D y V q)
      | _ =>
        have hp' := fieldPair_base _ _ hp
        rw [hb] at hp'
        rw [← kA_baseTy, hb] at hkD
        obtain ⟨h1, h2, h3⟩ := self_pair hO (Ps := Ps) hTQ (T := T) (Cd := Cd) hcoll (K := K) (C := C)
          (CT := CT) _ _ E' v hp' (by simp) (by simp) (has_type_baseTy hO hTQ T' hv) k hkD hs
        have hup : upV L B v = v := by
          cases v with
          | ADTV c tps vs => exact absurd rfl (h3 c tps vs)
          | _ => simp [upV]
        rw [hup]
        exact .inr ⟨h1, h2⟩
    rcases hg with hp | ⟨y, D, q, rfl, -, hp, -⟩ | ⟨g, s', hgf, rfl, -⟩
    · exact hpair U hp rfl (hkU (fieldPair_eraseSimple hp))
    · have hsU : eraseSimple (erase (.RefinementType y D q)) = true := by
        simp only [erase]; exact fieldPair_eraseSimple hp
      exact hpair D hp (by simp only [fieldKindOfTy]) (by
        have := hkU hsU
        simpa only [kA] using this)
    · have hT := List.all_eq_true.mp hA _ (typFnOf_mem hgf)
      simp only [typFnEntryOk] at hT
      cases U with
      | ADTType s tps =>
        exact .inl (hadt _ s tps rfl rfl (hkU rfl))
      | _ => simp at hT

/-- The fields of an instance of `Link.rich` whose kinds (`Link.fieldKind`) are of `selfK`, whose values
of the query are of `FieldsG`, at the type arguments of the instance, are lowered from their `upV` at
these kinds, and these are of them, where they are at the kinds of `fieldKindOf`. -/
theorem rich_up_fields {O : Oracle} (hO : O.Sound) {Ps Q : Program} (hTQ : O.TypingWF Q) {L : Link}
    {R : InputRead} {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {As : Asm} {G : Graph}
    (hA : typFnOk R L Q M A = true) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hcoll : ∀ xs, Dist O Ps xs → Cd.coll xs) {K : CMap} {C : Codes} {CT : DCodes} {B : Id → List Ty}
    {i : Id} (hi : L.rich i = true) {tps : List Id} {Ts : List Ty} :
    ∀ (fs fs' : List Param) (vs : List Value) (E' : Env),
      (∀ p ∈ Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs, selfK (L.fieldKind R i p) = true) →
      noFnParams (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs) →
      FieldsG O Ps Q M A As G (Inox.Simplified.substParams (tps.zip Ts) fs) fs' vs →
      O.params_have_types Q E' vs fs' = true →
      VKs K C ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (fieldKindOf L.nm))
        (upVs L B vs) vs CT →
      Has T Cd (.tuple ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (fieldKindOf L.nm)))
        (.TupleV (upVs L B vs)) →
      VKs K C ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (L.fieldKind R i))
        (upVs L B vs) vs CT ∧
      Has T Cd (.tuple ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (L.fieldKind R i)))
        (.TupleV (upVs L B vs))
  | [], _, _, _, _, _, _, _, hv, hh => by
    simp only [Inox.Simplified.substParams, List.map_nil] at hv hh ⊢
    exact ⟨hv, hh⟩
  | .Param f U :: fs, .Param f' T' :: fs', v :: vs, E', hs, hn, hg, ht, hv, hh => by
    simp only [Inox.Simplified.substParams, List.map_cons, FieldsG] at hs hn hg hv hh ⊢
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    simp only [upVs] at hv hh ⊢
    cases hh with
    | tupleCons h1 h2 =>
    have hr := rich_up_fields hO hTQ hA hcoll hi fs fs' vs _ (fun p hp => hs p (.tail _ hp))
      (fun g W hm => hn g W (.tail _ hm)) hg.2 ht.2 hv.2 h2
    rcases rich_up_field hO (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) (B := B) hTQ hA hcoll hi
      (hn _ _ (.head _)) (erase_subst tps Ts U) (hs _ (.head _)) hg.1 ht.1 with he | ⟨h3, h4⟩
    · simp only [fieldKindOf] at hv h1
      rw [he]
      exact ⟨⟨hv.1, hr.1⟩, .tupleCons h1 hr.2⟩
    · exact ⟨⟨h3, hr.1⟩, .tupleCons h4 hr.2⟩
  | .Param _ _ :: _, [], _, _, _, _, hg, _, _, _
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, hg, _, _, _ => by
    simp [Inox.Simplified.substParams, FieldsG] at hg

/-- The fields at the type arguments of an instance whose kinds are of `Link.typKinds`, whose values
of the query are of `FieldsG`, are lowered from their `upV` at the kinds of `Link.fieldKind`, and these
are of them, where they are at the kinds of `fieldKindOf`. -/
theorem typKinds_up {O : Oracle} (hO : O.Sound) {Ps Q : Program} (hTQ : O.TypingWF Q) {L : Link}
    {R : InputRead} {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {As : Asm} {G : Graph}
    (hA : typFnOk R L Q M A = true) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    (hcoll : ∀ xs, Dist O Ps xs → Cd.coll xs) {K : CMap} {C : Codes} {CT : DCodes} {B : Id → List Ty}
    {i : Id} {tps : List Id} {Ts : List Ty} {fs fs' : List Param} {vs : List Value} {E' : Env}
    (hk : L.typKinds R i (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs) = true)
    (hn : noFnParams (Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs))
    (hg : FieldsG O Ps Q M A As G (Inox.Simplified.substParams (tps.zip Ts) fs) fs' vs)
    (ht : O.params_have_types Q E' vs fs' = true)
    (hv : VKs K C ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (fieldKindOf L.nm))
        (upVs L B vs) vs CT)
    (hh : Has T Cd (.tuple ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map
        (fieldKindOf L.nm))) (.TupleV (upVs L B vs))) :
    VKs K C ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (L.fieldKind R i))
        (upVs L B vs) vs CT ∧
      Has T Cd (.tuple ((Inox.Simplified.substParams (tps.zip (erase_all Ts)) fs).map (L.fieldKind R i)))
        (.TupleV (upVs L B vs)) := by
  simp only [Link.typKinds, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hk
  rcases hk with hk | ⟨⟨hi, hs⟩, -⟩
  · rw [fieldKinds_nfn L R (plainKinds_spec hk).1 hn (plainKinds_spec hk).2]
    exact ⟨hv, hh⟩
  · exact rich_up_fields hO hTQ hA hcoll hi fs fs' vs E' hs hn hg ht hv hh

section UpG
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Vals} {A : List (Ty × Id × Id)} {As : Asm} {G : Graph}

/-- The induction hypothesis of `upG_field`: values of the query of smaller sizes, of the datatype
of Logos of a typing function of `A` that holds of them, are lowered from their `upV`, of the type
of the input of the typing function. -/
def UpIHG (O : Oracle) (R : InputRead) (L : Link) (A : List (Ty × Id × Id)) (As : Asm)
    (G : Graph) (C : Codes) (Cd : Vals) (Q : Program) (n : Nat) (CT : DCodes) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts g s' E E' args, (.ADTType s Ts, g, s') ∈ A →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
    (∃ fuel tenv, fcallA As G O Q fuel g [] tenv [v] = .Ok (.BoolV true)) →
      O.has_type R.program E (upV L L.targs v) (.ADTType s args) = true ∧
      VK (L.sig R).cmap C (.data (L.nm s (erase_all Ts))) (upV L L.targs v) v CT ∧
      Has (L.sig R).kinds Cd (.data (L.nm s (erase_all Ts))) (upV L L.targs v) ∧
      contains_function (upV L L.targs v) = false

theorem upG_field (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true) {n : Nat}
    (ih : UpIH O R L M C Cd Q n CT) (ihg : UpIHG O R L A As G C Cd Q n CT) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → FieldG O R.program Q M A As G (O.resolve (env_types E) T) T' v →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L L.targs v) T = true ∧
          VK (L.sig R).cmap C (fieldKindOfTy L.nm (O.resolve (env_types E) T)) (upV L L.targs v) v
            CT ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy L.nm (O.resolve (env_types E) T)) (upV L L.targs v) ∧
          contains_function (upV L L.targs v) = false
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rcases hp with hp | ⟨y, B, q, hU, hq, hfp, fuel, hev⟩ | ⟨g, s', hg, rfl, hf⟩
    · exact up_field hO hTW hTQ ih (m + 1) T T' v E E' hm hsz hp h
    · rw [hO.resolve] at hU
      cases T with
      | TypeParameter a =>
        simp only at hU
        split at hU
        · next b u uenv hl =>
          have hs := lookup_type_size2 hl
          obtain ⟨h1, h2, h3, h4⟩ := upG_field hO hTW hTQ hA ih ihg m u T' v (.Env uenv []) E'
            (by
              have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
              show sizeOf uenv + sizeOf u < m
              omega) hsz (.inr (.inl ⟨y, B, q, hU, hq, hfp, fuel, hev⟩)) h
          refine ⟨?_, (by rw [hO.resolve]; simp only [hl]; exact h2),
            (by rw [hO.resolve]; simp only [hl]; exact h3), h4⟩
          exact hTW.detC _ _ ((hTW.det_has_type hO h1).of_rhs fun qa =>
            Oracle.rhsWith_tparam qa hl)
        · cases hU
      | RefinementType y0 U p =>
        simp only [Ty.RefinementType.injEq] at hU
        obtain ⟨rfl, hU, rfl⟩ := hU
        subst hU
        obtain ⟨a, c, d, e⟩ := up_field hO hTW hTQ ih m U T' v E E'
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hfp h
        refine ⟨?_, (by rw [hO.resolve, fieldKindOfTy]; exact c),
          (by rw [hO.resolve, fieldKindOfTy]; exact d), e⟩
        have hf' : eval O R.program true fuel (env_bind E y0 (upV L L.targs v)) p =
            .Ok (.BoolV true) := by
          cases E with
          | Env t vs =>
          exact eval_pure_alike_true hO (Inox.Input.pureExprCheck_sound hq) upV_alike.symm hev
        have hholds : O.Det (.holds R.program (env_bind E y0 (upV L L.targs v)) p) true :=
          Oracle.Det.leaf fun qa _ => by
            simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨fuel, .BoolV true, by
              rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound hq)]; simp [hf'],
              by simp [value_holds_with]⟩
        exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ (hTW.det_has_type hO a), hqa.2 _ _ (hTW.detC_of_det hholds), Bool.and_self])
      | _ => simp at hU
    · have hmem := typFnOf_mem hg
      have hT := List.all_eq_true.mp hA _ hmem
      simp only [typFnEntryOk] at hT
      rw [hO.resolve] at hg hmem hT ⊢
      cases T with
      | TypeParameter a =>
        simp only at hg hmem hT ⊢
        cases hl : lookup_type (env_types E) a with
        | none => simp [hl] at hT
        | some bd =>
          obtain ⟨b, u, uenv⟩ := bd
          simp only [hl] at hg ⊢
          have hs := lookup_type_size2 hl
          obtain ⟨h1, h2, h3, h4⟩ := upG_field hO hTW hTQ hA ih ihg m u (.ADTType s' []) v
            (.Env uenv []) E'
            (by
              have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
              show sizeOf uenv + sizeOf u < m
              omega) hsz (.inr (.inr ⟨g, s', hg, rfl, hf⟩)) h
          exact ⟨hTW.detC _ _ ((hTW.det_has_type hO h1).of_rhs fun qa =>
            Oracle.rhsWith_tparam qa hl), h2, h3, h4⟩
      | ADTType s args =>
        obtain ⟨a, c, d, e⟩ := ihg v hsz s _ g s' E E' args hmem rfl h hf
        exact ⟨a, (by simpa only [fieldKindOfTy] using c), d, e⟩
      | _ => simp at hT

theorem upG_fields (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true) {n : Nat}
    (ih : UpIH O R L M C Cd Q n CT) (ihg : UpIHG O R L A As G C Cd Q n CT) {σ : List (Id × Ty)} :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      (∀ f T, Param.Param f T ∈ fs → O.resolve (env_types E) T = Inox.Simplified.substTy σ T) →
      FieldsG O R.program Q M A As G (Inox.Simplified.substParams σ fs) fs' vs →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L L.targs vs) fs = true ∧
        VKs (L.sig R).cmap C (fs.map (fieldKindIn O L.nm (env_types E))) (upVs L L.targs vs) vs CT ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O L.nm (env_types E))))
          (.TupleV (upVs L L.targs vs)) ∧
        any_contains_function (upVs L L.targs vs) = false
  | [], [], [], _, _, _, _, _, _, _ => by
    refine ⟨?_, trivial, .tupleNil, by simp [upVs, any_contains_function]⟩
    simp only [upVs]
    exact hO.params_of_det Oracle.Det.params_nil
  | [], [], _ :: _, _, _, _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, .Param f' T' :: fs', v :: vs, E, E', hsz, hl, hr, hg, h => by
    simp only [Inox.Simplified.substParams, FieldsG] at hg
    rw [← hr f T (by simp)] at hg
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, c, d, e⟩ := upG_field hO hTW hTQ hA ih ihg (sizeOf (env_types E) + sizeOf T + 1) T T'
      v E E' (by omega) (hsz v (by simp)) hg.1 h.1
    obtain ⟨a', c', d', e'⟩ := upG_fields hO hTW hTQ hA ih ihg fs fs' vs
      (env_bind E f (upV L L.targs v)) (env_bind E' f' v) (fun w hw => hsz w (by simp [hw]))
      (by simpa using hl)
      (fun g U hm => by rw [Inox.Simplified.env_types_bind]; exact hr g U (by simp [hm])) hg.2 h.2
    rw [Inox.Simplified.env_types_bind] at c' d'
    refine ⟨?_, ⟨c, c'⟩, .tupleCons d d', by simp [upVs, any_contains_function, e, e']⟩
    simp only [upVs]
    exact hTW.params_cons_up hO a a'
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | [], _ :: _, _, _, _, _, hl, _, _, _ | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl

/-- A value of the datatype of Logos of a typing function of `A` that holds of it is lowered from
its `upV`, which is of the type of the input of the typing function, at type arguments that
resolve to those of the type. -/
theorem up_guarded [G.Reads] (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hM : dataLinkCheck R L Q M = true) (hA : typFnOk R L Q M A = true)
    (hG : ∀ T g s', (T, g, s') ∈ A → G g = none)
    (hCd : Cd.Typed O R.program)
    (hrep : ∀ m ∈ M, ∀ c fs tps vs, lookup_ctor R.ctors c = .Ok (.Constructor c m.1 fs) → C.rep c tps vs = vs)
    (hrepG : ∀ m ∈ A, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → C.rep c tps vs = vs)
    (hcoll : ∀ xs, Dist O R.program xs → Cd.coll xs) :
    ∀ n, UpIHG O R L A As G C Cd Q n CT
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, g, s', E, E', args, hm, hres, h, ⟨fuel, tenv, hf⟩ => by
    have hc := List.all_eq_true.mp hA _ hm
    simp only [typFnEntryOk] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨-, hsrt⟩, hsQ⟩, hnd⟩, hfn⟩, hcs⟩, -⟩ := hc
    rw [beq_iff_eq] at hsrt
    generalize hnm : L.nm s (erase_all Ts) = i at hsrt hnd hfn hcs
    have hG' := hG _ _ _ hm
    cases Q with
    | Program fns cs ss is eqs ft =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ADTV c'' tps' vs =>
      simp only at h
      split at h
      · next c1 s2 fields' hlc =>
        split at h
        · next s3 tparams inv eq hls =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
          simp only [Inox.Simplified.sortsOf, hls, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at hsQ
          obtain ⟨-, rfl⟩ := hsQ
          have hpv' : O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] []) vs fields'
              = true := by simpa [bind_types] using hpv
          obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
          cases hk
          have hcc := List.all_eq_true.mp hcs _ hmem
          simp only [bne_self_eq_false, Bool.false_or] at hcc
          split at hcc
          · next c j hpre =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
            obtain ⟨⟨⟨⟨hji, hκ⟩, hE⟩, hnodup⟩, hcc⟩ := hcc
            subst hji
            have herase := Inox.Lowered.tyEq_eq _ _ _ hE
            simp only [Ty.ADTType.injEq, true_and] at herase
            split at hcc
            · next c0 s0 fs hlc0 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨⟨⟨hc0, hs0⟩, hl⟩, hpk⟩, hfs⟩ := hcc
              subst c0 s0
              split at hfn
              · rename_i g0 p _ _ body s4 tps4 inv4 eq4 hlf hls4
                simp only [Bool.and_eq_true, beq_iff_eq] at hfn
                obtain ⟨⟨⟨hg0, hs4⟩, hlen⟩, hbr⟩ := hfn
                subst g0 s4
                unfold fcallA at hf
                split at hf
                · cases hf
                rw [hG'] at hf
                simp only [progFuns] at hlf
                simp only [hlf, bind_all, bind_types] at hf
                have hp0 : ∀ w, lookup_var (env_vars (.Env [] [.Binding p w])) p = .Ok w :=
                  fun w => by simp [env_vars, lookup_var]
                have hp := hp0 (.ADTV c'' (erase_all (O.resolve_all (env_types E') [])) vs)
                have hcm : Constructor.Constructor c s fs ∈ instCtors R s := by
                  simp only [instCtors, List.mem_filter, beq_self_eq_true, and_true]
                  exact (Inox.Simplified.lookup_ctor_mem hlc0).1
                obtain ⟨s5, fs', hl', gs, hg, hgs⟩ :=
                  branches_sem hp (instCtors R s) body hbr hf (by simpa using hnd) c s fs hcm hκ
                simp only [Inox.Simplified.ctorsOf, hlc, Result.Ok.injEq,
                  Constructor.Constructor.injEq] at hl'
                obtain ⟨-, -, rfl⟩ := hl'
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                have hFG := guards_sem hO (Ps := R.program) (fs := Inox.Simplified.substParams
                    (tps4.zip Ts) fs) fields' [] [] vs gs (by simpa using hp)
                  (by simpa [Inox.Simplified.ctorsOf] using hlc) rfl (by simpa using hnodup) hg hgs
                  (params_len hO hTQ hpv')
                have hl1 : fs.length = fields'.length := by simpa using hl
                have hi := nfn_of_zip hl1 hfs
                obtain ⟨a, vr, d, e⟩ := upG_fields hO hTW hTQ hA (Q := .Program fns cs ss is eqs ft)
                  (up_typed hO hTW hTQ hM hCd hrep n)
                  (up_guarded hO hTW hTQ hM hA hG hCd hrep hrepG hcoll n) fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] []) hvs hl1
                  (fun f T hm => by
                    show O.resolve (bind_types tps4 args (env_types E)) T = _
                    rw [resolve_inst hO tps4 args (env_types E) T, hres])
                  hFG.1 hpv'
                simp only [upV, hpre, Option.map_some, Option.getD_some]
                refine and_from ?_ fun ht => ⟨?_, ?_, by simp only [contains_function]; exact e⟩
                · simp only [InputRead.program] at a ⊢
                  refine hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => ?_)
                  have ha := hqa.2 _ _ (hTW.det_params hO a)
                  simp only [Oracle.rhsWith, hlc0, hls4, herase, hres, ha, decide_true, Bool.true_and]
                  cases inv4 with
                  | none => rfl
                  | some f =>
                    simp only []
                    refine hqa.2 _ _ (hTW.detC_of_det (Oracle.Det.leaf fun qa _ => ?_))
                    obtain ⟨cs0, hcs0, hcst⟩ := hFG.2
                    obtain ⟨b, h1, h2⟩ := invTail_val (As := As) (G := G) (B := L.targs) (L := L)
                      hO hTQ hp (by simpa [Inox.Simplified.ctorsOf] using hlc)
                      (by simpa using hnodup) hpv' hlc0 hcs0
                    have hb : b = true := by
                      have := feval_andA_all (fuel := fuel - 1) hcst
                      rw [h1] at this
                      simpa using this
                    subst hb
                    obtain ⟨N, h2⟩ := h2 f rfl (erase_all Ts) args (env_types E)
                    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
                    exact ⟨N, .BoolV true, by simpa only [InputRead.program] using h2 qa N (by omega),
                      by simp [value_holds_with]⟩
                all_goals
                  have hT : erase_all (L.sortTargs j) = erase_all Ts := by
                    rw [← herase]
                    simp [Link.targs, hpre]
                  have hIT : L.instTargs R j = erase_all Ts := by
                    simp only [Link.instTargs, hsrt, hls4, hT]
                    cases tps4 with
                    | nil =>
                      cases Ts with
                      | nil => rfl
                      | cons => simp at hlen
                    | cons => rfl
                  have hn : noFnParams
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) := by
                    simpa only [Link.instSub, hsrt, hls4, hIT] using hi
                  have hK : (L.sig R).kinds c (erase_all Ts) = some (j,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        (L.fieldKind R j)) := by
                    simp only [Link.sig, Link.ctorKinds, hlc0, hnm, hκ, hsrt, hIT, tysEqB_refl, Option.isSome_some,
                      beq_self_eq_true, Bool.and_self, ite_true, Link.instFields, hls4, hT]
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO L.nm tps4 args (env_types E) fs,
                    hres] at vr d
                  simp only [hls4] at hpk
                  obtain ⟨vr, d⟩ := typKinds_up hO hTQ hA hcoll hpk hn hFG.1 hpv' vr d
                  rw [herase]
                · exact vk_adt_iff.mpr ⟨_, _, _, _, _, rfl, (by
                    show L.ctorAt R c (erase_all Ts) = _
                    rw [ctorAt_eq hlc0, hnm]; exact hκ), hK,
                    by rw [hrepG _ hm _ _ rfl _ _ _ _ hlc0]; exact vr⟩
                · exact .data hK d (hCd _ _ _ _ _ _ (herase ▸ ht))
              · cases hfn
            · cases hcc
          · cases hcc
        · cases h
      · cases h
    | _ => simp at h

end UpG

end Inox.Joined
