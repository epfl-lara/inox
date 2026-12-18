/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Up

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

/-- The kind of a predicate on `y`, a value of the Booleans if `kb` and of the integers otherwise:
`some true` for a Boolean, `some false` for an integer. -/
def pkind (kb : Bool) (y : Id) : Expr → Option Bool
  | .Variable z => if z = y then some kb else none
  | .IntegerLiteral _ => some false
  | .BooleanLiteral _ => some true
  | .Plus a b | .Minus a b =>
    if pkind kb y a == some false && pkind kb y b == some false then some false else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pkind kb y a == some false && pkind kb y b == some false then some true else none
  | .Not a => if pkind kb y a == some true then some true else none
  | .Times a b =>
    if pkind kb y a == some false && pkind kb y b == some false then some false else none
  | .Implies a b =>
    if pkind kb y a == some true && pkind kb y b == some true then some true else none
  | .Equals a b => match pkind kb y a, pkind kb y b with
    | some ka, some kb' => if ka == kb' then some true else none
    | _, _ => none
  | _ => none

/-- A value of the kind `κ`: a Boolean if `κ`, an integer otherwise. -/
def IsK : Bool → Value → Prop
  | true, w => ∃ c, w = .BoolV c
  | false, w => ∃ j, w = .IntV j

/-- A predicate on `y` of a kind, where `s` evaluates to a value of the kind of `y`, evaluates to
a value of its kind. -/
theorem pkind_eval {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env}
    {s : Expr} {w : Value} {kb : Bool} (hs : fevalA A G O Q fuel env s = .Ok w) (hw : IsK kb w)
    {y : Id} {p : Expr} (h : Inox.Typing.PureExpr y p) :
    ∀ κ, pkind kb y p = some κ → ∃ w', fevalA A G O Q fuel env (substVar y s p) = .Ok w' ∧ IsK κ w' := by
  induction h with
  | var => intro κ hk; simp [pkind] at hk; subst hk
           exact ⟨w, by simp [substVar, hs], hw⟩
  | int n => intro κ hk; simp only [pkind, Option.some.injEq] at hk; subst hk
             exact ⟨_, by simp [substVar, fevalA], n, rfl⟩
  | bool b => intro κ hk; simp only [pkind, Option.some.injEq] at hk; subst hk
              exact ⟨_, by simp [substVar, fevalA], b, rfl⟩
  | plus _ _ iha ihb | minus _ _ iha ihb =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨wa, ha, i, rfl⟩ := iha _ hc.1
      obtain ⟨wb, hb, j, rfl⟩ := ihb _ hc.2
      simp [substVar, fevalA, ha, hb, arith_plus, arith_minus, IsK]
    · cases hk
  | lt _ _ iha ihb | gt _ _ iha ihb | le _ _ iha ihb | ge _ _ iha ihb =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨wa, ha, i, rfl⟩ := iha _ hc.1
      obtain ⟨wb, hb, j, rfl⟩ := ihb _ hc.2
      simp [substVar, fevalA, ha, hb, arith_lt, arith_le, IsK] <;> omega
    · cases hk
  | not _ iha =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next hc =>
      simp only [beq_iff_eq] at hc
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨wa, ha, c, rfl⟩ := iha _ hc
      exact ⟨.BoolV (!c), by simp [substVar, fevalA, feval_boolA, ha], _, rfl⟩
    · cases hk
  | times _ _ iha ihb =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨wa, ha, i, rfl⟩ := iha _ hc.1
      obtain ⟨wb, hb, j, rfl⟩ := ihb _ hc.2
      simp [substVar, fevalA, ha, hb, arith_times, IsK]
    · cases hk
  | implies _ _ iha ihb =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at hk; subst hk
      obtain ⟨wa, ha, c, rfl⟩ := iha _ hc.1
      obtain ⟨wb, hb, d, rfl⟩ := ihb _ hc.2
      cases c
      · exact ⟨.BoolV true, by simp [substVar, fevalA, feval_boolA, ha], _, rfl⟩
      · exact ⟨.BoolV d, by simp [substVar, fevalA, feval_boolA, ha, hb], _, rfl⟩
    · cases hk
  | assume _ _ _ _ => intro κ hk; simp [pkind] at hk
  | eq _ _ _ iha ihb =>
    intro κ hk
    simp only [pkind] at hk
    split at hk
    · next ka kb' hka hkb =>
      split at hk
      · next hc =>
        simp only [beq_iff_eq] at hc; subst hc
        simp only [Option.some.injEq] at hk; subst hk
        obtain ⟨wa, ha, hwa⟩ := iha _ hka
        obtain ⟨wb, hb, hwb⟩ := ihb _ hkb
        cases ka
        · obtain ⟨i, rfl⟩ := hwa; obtain ⟨j, rfl⟩ := hwb
          refine ⟨.BoolV (decide (i = j)), ?_, _, rfl⟩
          simp [substVar, fevalA, ha, hb, hO.value_eq]
        · obtain ⟨i, rfl⟩ := hwa; obtain ⟨j, rfl⟩ := hwb
          refine ⟨.BoolV (decide (i = j)), ?_, _, rfl⟩
          simp [substVar, fevalA, ha, hb, hO.value_eq]
      · cases hk
    · cases hk

/-- Whether a type is that of the Booleans. -/
def isBoolT : Ty → Bool
  | .BooleanType => true
  | _ => false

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
selections of these from `p`: for a refinement of the integers or the Booleans by a predicate on
the value alone, the predicate at the selection; for a datatype type with refined type arguments,
the call of its typing function of `A` at the selection, of a datatype of Logos that is that of
the field; none for the other fields, which `fieldPair` matches with those of Logos. -/
def guardsOk (F : List FunDef) (A : List (Ty × Id × Id)) (M : List (Id × List Ty × Id)) (p : Id) :
    List Param → List Param → List Expr → Bool
  | [], [], cs => cs.isEmpty
  | .Param _ U :: fs, .Param f' T' :: fs', cs =>
    let sel := Expr.ADTSelector (.Variable p) f'
    match U with
    | .RefinementType y B q =>
      intOrBool B && Inox.Input.pureExprCheck y q && fieldPair F M B T' &&
      pkind (isBoolT B) y q == some true &&
      match cs with
      | c :: cs => exprEq 100 c (substVar y sel q) && guardsOk F A M p fs fs' cs
      | [] => false
    | U =>
      if hasRef U then
        match typFnOf A U, cs with
        | some (g, s'), .FunctionInvocation g' [] [a] :: cs =>
          g' == g && exprEq 100 a sel && tyEq 100 T' (.ADTType s' []) && guardsOk F A M p fs fs' cs
        | _, _ => false
      else fieldPair F M U T' && guardsOk F A M p fs fs' cs
  | _, _, _ => false

/-- Whether `e` is the literal `true`. -/
def isTrueE : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

/-- The body `e` of a typing function of `p` checks, for each constructor `c` of `cs` of the
input, at the type arguments of `σ`, with fields to check, whether `p` is of the constructor
that `κ` matches with `c`, and then the guards of its fields (`guardsOk`); it is `true` for the
others. -/
def branchesOk (F : List FunDef) (A : List (Ty × Id × Id)) (M : List (Id × List Ty × Id)) (L : Link) (Q : Program)
    (p : Id) (σ : List (Id × Ty)) : List Constructor → Expr → Bool
  | [], e => isTrueE e
  | .Constructor c _ fs :: cs, e =>
    match L.κ.lookup c with
    | some c' => match lookup_ctor (Inox.Simplified.ctorsOf Q) c' with
      | .Ok (.Constructor _ _ fs') =>
        let fs := Inox.Simplified.substParams σ fs
        if guardsOk F A M p fs fs' [] then branchesOk F A M L Q p σ cs e
        else match e with
          | .IfExpr (.IsConstructor (.Variable p') c'') g rest =>
            p' == p && c'' == c' && guardsOk F A M p fs fs' (conjsOf g) &&
              branchesOk F A M L Q p σ cs rest
          | _ => false
      | _ => false
    | none => false

/-- The functions of a program. -/
def progFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The names of parameters. -/
def paramNames (fs : List Param) : List Id := fs.map fun | .Param f _ => f

/-- The constructors of the sort `s` of the input. -/
def instCtors (R : InputRead) (s : Id) : List Constructor :=
  R.ctors.filter fun | .Constructor _ s1 _ => s1 == s

/-- Each typing function `g` of `A`, of the type `T` of the input, of the values of the datatype
`s'` of Logos, is that of `T`: `T` is an instance of a sort of the input, without invariant, at
type arguments of `argTys`, `s'` is a datatype of Logos without type parameters, each of whose
constructors `κ` matches with one of the sort, of as many fields, of distinct names, at type
arguments that are those of `T` without their refinements, and the body of `g` checks the fields
of the constructors of the sort (`branchesOk`), which `κ` matches with distinct constructors. -/
def typFnEntryOk (R : InputRead) (L : Link) (Q : Program) (M : List (Id × List Ty × Id))
    (A : List (Ty × Id × Id)) : Ty × Id × Id → Bool :=
  fun (T, g, s') => match T with
  | .ADTType s Ts => argTys Ts &&
    (match lookup_sort (Inox.Simplified.sortsOf Q) s' with
      | .Ok (.Sort s0 tps _ _) => s0 == s' && tps.isEmpty
      | _ => false) &&
    ((instCtors R s).filterMap fun | .Constructor c _ _ => L.κ.lookup c).Nodup &&
    (match lookup_fun (progFuns Q) g, lookup_sort R.sorts s with
    | .Ok (.FunDef g0 [] [p] _ _ body), .Ok (.Sort s0 tps none _) =>
      g0 == g && s0 == s && tps.length == Ts.length &&
        branchesOk R.funs A M L Q p (tps.zip Ts) (instCtors R s) body
    | _, _ => false) &&
    (Inox.Simplified.ctorsOf Q).all fun
      | .Constructor c'' s2 fs' => s2 != s' || match L.ctorPre c'' with
        | some c => L.κ.lookup c == some c'' &&
          tyEq 100 (.ADTType s (erase_all (L.targs R c''))) (.ADTType s (erase_all Ts)) &&
          (paramNames fs').Nodup &&
          match lookup_ctor R.ctors c with
          | .Ok (.Constructor c0 s0 fs) => c0 == c && s0 == s && fs.length == fs'.length &&
            (fs.zip fs').all fun | (.Param _ T, .Param _ _) => instTy T
          | _ => false
        | none => false
  | _ => false

/-- `typFnEntryOk` of each typing function of `A`. -/
def typFnOk (R : InputRead) (L : Link) (Q : Program) (M : List (Id × List Ty × Id))
    (A : List (Ty × Id × Id)) : Bool :=
  A.all (typFnEntryOk R L Q M A)

/-- What a field of the value `w` of Logos, of the type `T'` there, needs to be lowered from a
value of the type `U` of the input: the types are matched (`fieldPair`), or `U` is a refinement
of the integers or the Booleans by a predicate on the value alone that holds of `w`, whose base is
matched with `T'`, or `U` has a typing function of `A` that holds of `w`, of the datatype `T'`. -/
def FieldG (O : Oracle) (Ps Q : Program) (M : List (Id × List Ty × Id)) (A : List (Ty × Id × Id))
    (As : Asm) (G : Graph) (U T' : Ty) (w : Value) : Prop :=
  fieldPair (progFuns Ps) M U T' = true ∨
  (∃ y B q, U = .RefinementType y B q ∧ intOrBool B = true ∧ Inox.Input.pureExprCheck y q = true ∧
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
    rw [dif_neg (Ne.symm hn.1)]
    exact select_field_app pre vpre f T rest w vrest (by simpa using hl) hn.2
  | [], _ :: _, _, _, _, _, _, hl, _ | _ :: _, [], _, _, _, _, _, hl, _ => by simp at hl

theorem nodup_tail_names {pre : List Param} {f : Id} {T : Ty} {rest : List Param}
    (h : (paramNames (pre ++ .Param f T :: rest)).Nodup) :
    f ∉ paramNames pre ∧ (paramNames ((pre ++ [.Param f T]) ++ rest)).Nodup := by
  refine ⟨fun hm => ?_, by simpa using h⟩
  simp only [paramNames, List.map_append, List.map_cons] at h hm
  exact (List.nodup_append.mp h).2.2 _ hm _ (by simp) rfl

/-- The selection of the field `f'` from the value of `p` is the value of the field. -/
theorem feval_sel {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {p c' f' s2 : Id} {tps : List Ty} {T' : Ty} {pre rest : List Param} {vpre vrest : List Value}
    {w : Value} (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ w :: vrest)))
    (hc : lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ .Param f' T' :: rest)))
    (hpre : pre.length = vpre.length) (hn : f' ∉ paramNames pre) :
    fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w := by
  cases Q with
  | Program fns cs ss is eqs ft =>
  simp only [Inox.Simplified.ctorsOf] at hc
  simp only [fevalA, hp, hc]
  exact select_field_app pre vpre f' T' rest w vrest hpre hn

/-- The fields whose guards hold, at the selections from the value of `p`, are of `FieldG`. -/
theorem guards_sem {As : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {Ps Q : Program}
    {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {p : Id} {fuel : Int} {env : Env}
    {c' : Id} {tps : List Ty} {s2 : Id} :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (cs : List Expr),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk (progFuns Ps) A M p fs fs' cs = true →
      (∀ e ∈ cs, fevalA As G O Q fuel env e = .Ok (.BoolV true)) →
      fs'.length = vs.length →
      FieldsG O Ps Q M A As G fs fs' vs
  | [], [], _, _, [], _, _, _, _, _, _, _, _ => trivial
  | [], [], _, _, _ :: _, _, _, _, _, _, _, _, hl => by simp at hl
  | .Param x U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, hp, hc, hpre, hn, h, hcs, hl => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel := feval_sel (As := As) (G := G) (O := O) (fuel := fuel) hp hc hpre hnf
    have hrec := fun cs' (h' : guardsOk (progFuns Ps) A M p fs fs' cs' = true)
        (hcs' : ∀ e ∈ cs', fevalA As G O Q fuel env e = .Ok (.BoolV true)) =>
      guards_sem hO (Ps := Ps) fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs'
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' hcs' (by simpa using hl)
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hB, hq⟩, hfp⟩, -⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hct := hcs _ (List.Mem.head _)
        rw [feval_substVar hO (Q' := Ps) hsel (Inox.Input.pureExprCheck_sound hq) [] []] at hct
        exact ⟨.inr (.inl ⟨y, B, q, rfl, hB, hq, hfp, fuel, hct⟩),
          hrec cs' h fun e he => hcs e (List.mem_cons_of_mem _ he)⟩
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
          exact ⟨.inr (.inr ⟨_, _, hg, hT, fuel, _, hct⟩),
            hrec cs' h fun e he => hcs e (List.mem_cons_of_mem _ he)⟩
        · cases h
      · simp only [Bool.and_eq_true] at h
        exact ⟨.inl h.1, hrec cs h.2 hcs⟩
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
    {A : List (Ty × Id × Id)} {M : List (Id × List Ty × Id)} {L : Link} {p c' : Id}
    {σ : List (Id × Ty)} {tps : List Ty} {vs : List Value}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV c' tps vs)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOk F A M L Q p σ cs e = true →
      fevalA As G O Q fuel env e = .Ok (.BoolV true) →
      (cs.filterMap fun | .Constructor c _ _ => L.κ.lookup c).Nodup →
      ∀ c s fs, Constructor.Constructor c s fs ∈ cs → L.κ.lookup c = some c' →
      ∃ s2 fs', lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 fs') ∧
        ∃ gs, guardsOk F A M p (Inox.Simplified.substParams σ fs) fs' gs = true ∧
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
          L.κ.lookup c0 = some c' → c1' ≠ c' := by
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
              rw [dif_pos (by simp)] at he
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
              rw [dif_neg (by simpa using hne)] at he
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

theorem andA_total {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, Tot As G O Q env e) →
      ∃ b f0, ∀ f, f0 ≤ f → feval_andA As G O Q f env es = .Ok (.BoolV b)
  | [], _ => ⟨true, 0, fun f _ => by rw [feval_andA]⟩
  | e :: es, h => by
    obtain ⟨b, f0, he⟩ := h e (List.Mem.head _)
    obtain ⟨b', f1, hr⟩ := andA_total (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨b && b', max f0 f1, fun f hf => ?_⟩
    rw [feval_andA]
    simp only [feval_boolA, he f (by omega)]
    cases b <;> simp [hr f (by omega)]

theorem conjs_total {As : Asm} {G : Graph} {O : Oracle} {Q : Program} {env : Env} {g : Expr}
    (h : ∀ e ∈ conjsOf g, Tot As G O Q env e) : Tot As G O Q env g := by
  cases g with
  | And es =>
    obtain ⟨b, f0, hb⟩ := andA_total (As := As) (G := G) (O := O) (Q := Q) (env := env) h
    exact ⟨b, f0, fun f hf => by simp only [fevalA]; exact hb f hf⟩
  | _ => exact h _ (List.Mem.head _)

theorem fieldPair_prim {M : List (Id × List Ty × Id)} {B T' : Ty} (hB : intOrBool B = true)
    (h : fieldPair F M B T' = true) : T' = B := by
  cases B <;> cases T' <;> simp_all [intOrBool, fieldPair]

/-- The guards of the fields of a value, where the calls of typing functions at its fields have
Boolean values, have Boolean values. -/
theorem guards_total {As : Asm} {G : Graph} {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {M : List (Id × List Ty × Id)} {A : List (Ty × Id × Id)} {p : Id}
    {env : Env} {c' : Id} {tps : List Ty} {s2 : Id} :
    ∀ (fs fs' pre : List Param) (vpre vs : List Value) (cs : List Expr) (E : Env),
      lookup_var (env_vars env) p = .Ok (.ADTV c' tps (vpre ++ vs)) →
      lookup_ctor (Inox.Simplified.ctorsOf Q) c' = .Ok (.Constructor c' s2 (pre ++ fs')) →
      pre.length = vpre.length → (paramNames (pre ++ fs')).Nodup →
      guardsOk F A M p fs fs' cs = true →
      O.params_have_types Q E vs fs' = true →
      (∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
        ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) →
      ∀ e ∈ cs, Tot As G O Q env e
  | [], [], _, _, _, cs, _, _, _, _, _, h, _, _ => by
    simp only [guardsOk, List.isEmpty_iff] at h
    subst h
    simp
  | .Param x U :: fs, .Param f' T' :: fs', pre, vpre, w :: ws, cs, E, hp, hc, hpre, hn, h, ht,
      hih => by
    obtain ⟨hnf, hn'⟩ := nodup_tail_names hn
    have hsel : ∀ fuel, fevalA As G O Q fuel env (.ADTSelector (.Variable p) f') = .Ok w :=
      fun fuel => feval_sel hp hc hpre hnf
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf)
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hw, ht⟩ := ht
    have hrec := fun cs' (h' : guardsOk F A M p fs fs' cs' = true) =>
      guards_total hO hTQ fs fs' (pre ++ [.Param f' T']) (vpre ++ [w]) ws cs' _
        (by simpa using hp) (by simpa using hc) (by simp [hpre]) hn' h' ht
        (fun w' hw' => hih w' (List.mem_cons_of_mem _ hw'))
    simp only [guardsOk] at h
    split at h
    · next y B q =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hB, hq⟩, hfp⟩, hk⟩, h⟩ := h
      split at h
      · next c cs' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨he, h⟩ := h
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hT := fieldPair_prim hB hfp
        subst hT
        have hwk : IsK (isBoolT T') w := by
          (rw [(hTQ.so hO).has_type] at hw <;> try twf)
          cases T' <;> simp [intOrBool] at hB <;> cases w <;> simp at hw <;> simp [IsK, isBoolT]
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨w', hw', c, rfl⟩ := pkind_eval hO (hsel 0) hwk
            (Inox.Input.pureExprCheck_sound hq) true hk
          exact tot_of hO hw'
        · exact hrec cs' h e he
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
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨b, f0, hb⟩ := hih w (List.Mem.head _) _ g s' E (typFnOf_mem hg) hw
            exact ⟨b, f0, fun f hf => by simp only [fevalA, feval_listA, hsel]; exact hb f hf⟩
          · exact hrec cs' h e he
        · cases h
      · simp only [Bool.and_eq_true] at h
        exact hrec cs h.2
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _ => by
    simp [guardsOk] at h
  | .Param _ _ :: _, .Param _ _ :: _, _, _, [], _, _, _, _, _, _, _, ht, _ => by
    (rw [(hTQ.so hO).params_have_types] at ht <;> try twf); simp at ht

/-- The body of a typing function, at a value of a constructor of Logos whose fields are typed
and where the calls of typing functions at its fields have Boolean values, has a Boolean value. -/
theorem branches_total {As : Asm} {G : Graph} {O : Oracle} {Q : Program} (hO : O.Sound)
    (hTQ : O.TypingWF Q) {A : List (Ty × Id × Id)} {M : List (Id × List Ty × Id)} {L : Link}
    {p : Id} {σ : List (Id × Ty)} {env : Env} {cv : Id} {tps : List Ty} {vs : List Value}
    {sv : Id} {fsv : List Param} {E : Env}
    (hp : lookup_var (env_vars env) p = .Ok (.ADTV cv tps vs))
    (hl : lookup_ctor (Inox.Simplified.ctorsOf Q) cv = .Ok (.Constructor cv sv fsv))
    (hn : (paramNames fsv).Nodup) (ht : O.params_have_types Q E vs fsv = true)
    (hih : ∀ w ∈ vs, ∀ U g s'' E', (U, g, s'') ∈ A → O.has_type Q E' w (.ADTType s'' []) = true →
      ∃ b f0, ∀ f, f0 ≤ f → fcallA As G O Q f g [] (env_types env) [w] = .Ok (.BoolV b)) :
    ∀ (cs : List Constructor) (e : Expr), branchesOk F A M L Q p σ cs e = true →
      Tot As G O Q env e
  | [], e, h => by
    cases e with
    | BooleanLiteral b =>
      cases b
      · simp [branchesOk, isTrueE] at h
      · exact tot_of (f0 := 0) (b := true) hO (by simp [fevalA])
    | _ => simp [branchesOk, isTrueE] at h
  | .Constructor c1 s1 fs1 :: cs, e, h => by
    simp only [branchesOk] at h
    split at h
    · next c' hk1 =>
      split at h
      · next k1 s1' fs1' hl1 =>
        obtain ⟨_, _, _, hn1⟩ := Inox.Simplified.lookup_ctor_mem hl1
        cases hn1
        split at h
        · exact branches_total hO hTQ hp hl hn ht hih cs e h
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
              have hgt := guards_total (cs := conjsOf g) hO hTQ _ fsv [] [] vs E
                (by simpa using hp) (by simpa using hl) rfl (by simpa using hn) hg ht hih
              obtain ⟨b, f0, hb⟩ := conjs_total hgt
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dif_pos (by simp)]
                exact hb f hf⟩
            · obtain ⟨b, f0, hb⟩ := branches_total hO hTQ hp hl hn ht hih cs rest hr
              exact ⟨b, f0, fun f hf => by
                simp only [fevalA, feval_boolA, hp]
                rw [dif_neg (by simpa using hc)]
                exact hb f hf⟩
          · cases h
      · cases h
    · cases h

/-- The calls of the typing functions of `A` at values of their datatypes of Logos have Boolean
values. -/
theorem typing_total {As : Asm} {G : Graph} {O : Oracle} {R : InputRead} {L : Link}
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
      obtain ⟨⟨⟨⟨-, hsQ⟩, -⟩, hfn⟩, hcs⟩ := hc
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
              obtain ⟨⟨⟨-, -⟩, hnodup⟩, -⟩ := hcc
              split at hfn
              · rename_i g0 p _ _ body s4 tps4 eq4 hlf hls4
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
                obtain ⟨b, f0, hb⟩ := branches_total hO hTQ hp
                  (by simpa [Inox.Simplified.ctorsOf] using hlc) hnodup hpv'
                  (fun w hw U g s'' E' hm' ht' =>
                    typing_total hO hTQ hA hG n w (hvs w hw) U g s'' E' _ hm' ht')
                  (instCtors R s) body hbr
                refine ⟨b, max f0 0 + 1, fun f hf => ?_⟩
                unfold fcallA
                rw [dif_neg (by omega), hG']
                simp only [hlf, bind_all, bind_types]
                exact hb (f - 1) (by omega)
              · cases hfn
            · cases hcc
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp at hc

theorem zip_instTy {fs fs' : List Param}
    (h : ((fs.zip fs').all fun | (.Param _ T, .Param _ _) => instTy T) = true) :
    ((fs.zip fs').all fun
      | (.Param _ T, .Param _ T') => instTy T && (fun _ _ => true : Ty → Ty → Bool) T T') = true := by
  rw [List.all_eq_true] at h ⊢
  intro p hp
  have := h p hp
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := p
  simpa using this

theorem params_len {O : Oracle} (hO : O.Sound) {Q : Program} (hTQ : O.TypingWF Q) {E : Env} :
    ∀ {vs : List Value} {fs : List Param}, O.params_have_types Q E vs fs = true →
      fs.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by (rw [(hTQ.so hO).params_have_types] at h <;> try twf); simp at h
  | v :: vs, .Param f T :: fs, h => by
    (rw [(hTQ.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simpa using params_len hO hTQ h.2

section UpG
variable {O : Oracle} {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)}
  {C : Codes} {Cd : Id → Value → Prop} {A : List (Ty × Id × Id)} {As : Asm} {G : Graph}

/-- The induction hypothesis of `upG_field`: values of the query of smaller sizes, of the datatype
of Logos of a typing function of `A` that holds of them, are lowered from their `upV`, of the type
of the input of the typing function. -/
def UpIHG (O : Oracle) (R : InputRead) (L : Link) (A : List (Ty × Id × Id)) (As : Asm)
    (G : Graph) (C : Codes) (Cd : Id → Value → Prop) (Q : Program) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ s Ts g s' E E' args, (.ADTType s Ts, g, s') ∈ A →
    O.resolve_all (env_types E) args = Ts → O.has_type Q E' v (.ADTType s' []) = true →
    (∃ fuel tenv, fcallA As G O Q fuel g [] tenv [v] = .Ok (.BoolV true)) →
      O.has_type R.program E (upV L (L.targs R) v) (.ADTType s args) = true ∧
      VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
      Has (L.sig R).kinds Cd (fieldKindOfTy (.ADTType s args)) (upV L (L.targs R) v) ∧
      has_closure (upV L (L.targs R) v) = false

theorem upG_field (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true) {n : Nat}
    (ih : UpIH O R L M C Cd Q n) (ihg : UpIHG O R L A As G C Cd Q n) :
    ∀ (m : Nat) (T T' : Ty) (v : Value) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
      sizeOf v < n → FieldG O R.program Q M A As G (O.resolve (env_types E) T) T' v →
      O.has_type Q E' v T' = true →
        O.has_type R.program E (upV L (L.targs R) v) T = true ∧
          VR (fun c => L.κ.lookup c) C (upV L (L.targs R) v) v ∧
          Has (L.sig R).kinds Cd (fieldKindOfTy (O.resolve (env_types E) T)) (upV L (L.targs R) v) ∧
          has_closure (upV L (L.targs R) v) = false
  | 0, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, T', v, E, E', hm, hsz, hp, h => by
    rcases hp with hp | ⟨y, B, q, hU, hB, hq, hfp, fuel, hev⟩ | ⟨g, s', hg, rfl, hf⟩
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
              omega) hsz (.inr (.inl ⟨y, B, q, hU, hB, hq, hfp, fuel, hev⟩)) h
          refine ⟨?_, h2, (by rw [hO.resolve]; simp only [hl]; exact h3), h4⟩
          exact hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
          simp only [Oracle.rhsWith, hl, hqa.2 _ _ (hTW.det_has_type hO h1)])
        · cases hU
      | RefinementType y0 U p =>
        simp only [Ty.RefinementType.injEq] at hU
        obtain ⟨rfl, hU, rfl⟩ := hU
        subst hU
        obtain ⟨a, c, d, -⟩ := up_field hO hTW hTQ ih m U T' v E E'
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hsz hfp h
        have hprim : IsPrim v = true := by
          have key : ∀ T0, fieldPair R.funs M (O.resolve (env_types E) U) T0 = true →
              T0 = .IntegerType ∨ T0 = .BooleanType := by
            intro T0 hp
            revert hB hp
            cases O.resolve (env_types E) U <;> cases T0 <;> simp [intOrBool, fieldPair]
          (rw [(hTW.so hO).has_type] at h <;> try twf)
          rcases key _ hfp with rfl | rfl <;> cases v <;> simp_all [IsPrim]
        rw [upV_prim hprim] at a c d ⊢
        refine ⟨?_, c, (by rw [hO.resolve, fieldKindOfTy]; exact d),
          by revert hprim; cases v <;> simp [IsPrim, has_closure]⟩
        have hf' : eval O R.program true fuel (env_bind E y0 v) p = .Ok (.BoolV true) := by
          cases E with
          | Env t vs =>
          simp only [env_bind]
          rw [Inox.Typing.eval_pure hO (Q' := R.program) (Inox.Input.pureExprCheck_sound hq) fuel t []
            vs []]
          exact hev
        have hholds : O.Det (.holds R.program (env_bind E y0 v) p) true :=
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
          exact ⟨hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => by
          simp only [Oracle.rhsWith, hl, hqa.2 _ _ (hTW.det_has_type hO h1)]), h2, h3, h4⟩
      | ADTType s args =>
        obtain ⟨a, c, d, e⟩ := ihg v hsz s _ g s' E E' args hmem rfl h hf
        exact ⟨a, c, (by simpa only [fieldKindOfTy] using d), e⟩
      | _ => simp at hT

theorem upG_fields (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hA : typFnOk R L Q M A = true) {n : Nat}
    (ih : UpIH O R L M C Cd Q n) (ihg : UpIHG O R L A As G C Cd Q n) {σ : List (Id × Ty)} :
    ∀ (fs fs' : List Param) (vs : List Value) (E E' : Env), (∀ v ∈ vs, sizeOf v < n) →
      fs.length = fs'.length →
      (∀ f T, Param.Param f T ∈ fs → O.resolve (env_types E) T = Inox.Simplified.substTy σ T) →
      FieldsG O R.program Q M A As G (Inox.Simplified.substParams σ fs) fs' vs →
      O.params_have_types Q E' vs fs' = true →
        O.params_have_types R.program E (upVs L (L.targs R) vs) fs = true ∧
        VRs (fun c => L.κ.lookup c) C (upVs L (L.targs R) vs) vs ∧
        Has (L.sig R).kinds Cd (.tuple (fs.map (fieldKindIn O (env_types E))))
          (.TupleV (upVs L (L.targs R) vs)) ∧
        any_has_closure (upVs L (L.targs R) vs) = false
  | [], [], [], _, _, _, _, _, _, _ => by
    refine ⟨?_, .nil, .tupleNil, by simp [upVs, any_has_closure]⟩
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
      (env_bind E f (upV L (L.targs R) v)) (env_bind E' f' v) (fun w hw => hsz w (by simp [hw]))
      (by simpa using hl)
      (fun g U hm => by rw [Inox.Simplified.env_types_bind]; exact hr g U (by simp [hm])) hg.2 h.2
    rw [Inox.Simplified.env_types_bind] at d'
    refine ⟨?_, .cons c c', .tupleCons d d', by simp [upVs, any_has_closure, e, e']⟩
    simp only [upVs]
    exact hTW.params_cons_up hO a a'
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | [], _ :: _, _, _, _, _, hl, _, _, _ | _ :: _, [], _, _, _, _, hl, _, _, _ => by simp at hl

/-- A value of the datatype of Logos of a typing function of `A` that holds of it is lowered from
its `upV`, which is of the type of the input of the typing function, at type arguments that
resolve to those of the type. -/
theorem up_guarded (hO : O.Sound) {Q : Program} (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF Q) (hM : dataLinkCheck R L Q M = true) (hA : typFnOk R L Q M A = true)
    (hG : ∀ T g s', (T, g, s') ∈ A → G g = none) :
    ∀ n, UpIHG O R L A As G C Cd Q n
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hsz, s, Ts, g, s', E, E', args, hm, hres, h, ⟨fuel, tenv, hf⟩ => by
    have hc := List.all_eq_true.mp hA _ hm
    simp only [typFnEntryOk] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨-, hsQ⟩, hnd⟩, hfn⟩, hcs⟩ := hc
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
          · next c hpre =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcc
            obtain ⟨⟨⟨hκ, hE⟩, hnodup⟩, hcc⟩ := hcc
            have herase := Inox.Lowered.tyEq_eq _ _ _ hE
            simp only [Ty.ADTType.injEq, true_and] at herase
            split at hcc
            · next c0 s0 fs hlc0 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcc
              obtain ⟨⟨⟨hc0, hs0⟩, hl⟩, hfs⟩ := hcc
              subst c0 s0
              split at hfn
              · rename_i g0 p _ _ body s4 tps4 eq4 hlf hls4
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
                have hi := instTy_of_zip hl1 (zip_instTy hfs)
                obtain ⟨a, vr, d, e⟩ := upG_fields hO hTW hTQ hA (Q := .Program fns cs ss is eqs ft)
                  (up_typed hO hTW hTQ hM n) (up_guarded hO hTW hTQ hM hA hG n) fs fields' vs
                  (.Env (bind_types tps4 args (env_types E)) []) (.Env [] []) hvs hl1
                  (fun f T hm => by
                    show O.resolve (bind_types tps4 args (env_types E)) T = _
                    rw [resolve_inst hO tps4 args (env_types E) (hi f T hm), hres])
                  hFG hpv'
                simp only [upV, hpre, Option.getD_some]
                refine ⟨?_, .adt hκ vr, ?_, by simp only [has_closure]; exact e⟩
                · simp only [InputRead.program] at a ⊢
                  refine hTW.answer_of_step (q := .has_type _ _ _ _) (fun qa hqa => ?_)
                  have ha := hqa.2 _ _ (hTW.det_params hO a)
                  simp [Oracle.rhsWith, hlc0, hls4, herase, hres, ha]
                · have hT : erase_all (L.sortTargs s) = erase_all Ts := by
                    rw [← herase]
                    simp [Link.targs, Link.sortTargs, hpre, hlc0]
                    rfl
                  have hK : (L.sig R).kinds c = some (s, erase_all Ts,
                      (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs).map
                        fieldKindOf) := by
                    have hn : noFnParams
                        (Inox.Simplified.substParams (tps4.zip (erase_all Ts)) fs) :=
                      subst_nfn (by rw [← hT]; exact instTargs_nfn L s) hi
                    simp only [Link.sig, hκ, hlc0, Link.instTargs, Link.instFields, hls4, hT]
                    rw [← fieldKinds_nfn L R hn]
                    cases tps4 with
                    | nil =>
                      cases Ts with
                      | nil => rfl
                      | cons => simp at hlen
                    | cons => rfl
                  rw [show env_types (Env.Env (bind_types tps4 args (env_types E)) []) =
                      bind_types tps4 args (env_types E) from rfl,
                    fieldKinds_inst hO tps4 args (env_types E) fs fields' hl1 (zip_instTy hfs),
                    hres] at d
                  rw [herase]
                  exact .data hK d
              · cases hfn
            · cases hcc
          · cases hcc
        · cases h
      · cases h
    | _ => simp at h

end UpG

end Inox.Joined
