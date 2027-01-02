/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.Joined.TypedClosures
public import Inox.Joined.LamTREval.Base
public import Inox.Joined.TcESubst
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.BoolRes
import all Inox.Semantics

@[expose] public section

/-!
# Programs that assume nothing about function values

The assumptions of the functions of a program hold alike in related environments (`AsmsAlike`) where
the variables of each are of types whose related values are the same, whatever the types of the context:
where each is an operand of an operator of scalars, or an argument of a function at a parameter of such
a type (`asmsFixed`, `asmsAlike_of_fixed`). `asmsFixed` reads the constructors, the sorts and the
functions of the program only.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## Each assumption of an expression -/

mutual
/-- `t` holds of each proposition that `e` assumes, at any depth, but for the predicates in types. -/
def allAsmE (t : Expr → Bool) : Expr → Bool
  | .Assume a b => allAsmE t a && allAsmE t b
  | .Let _ a b => allAsmE t a && allAsmE t b
  | .Application a es => allAsmE t a && allAsmL t es
  | .Lambda _ a => allAsmE t a
  | .Forall _ a => allAsmE t a
  | .UninterpretedCall _ _ es => allAsmL t es
  | .FunctionInvocation _ _ es => allAsmL t es
  | .IfExpr a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .ADT _ _ es => allAsmL t es
  | .IsConstructor a _ => allAsmE t a
  | .ADTSelector a _ => allAsmE t a
  | .Equals a b => allAsmE t a && allAsmE t b
  | .And es => allAsmL t es
  | .Or es => allAsmL t es
  | .Implies a b => allAsmE t a && allAsmE t b
  | .Not a => allAsmE t a
  | .StringConcat a b => allAsmE t a && allAsmE t b
  | .SubString a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .StringLength a => allAsmE t a
  | .Plus a b => allAsmE t a && allAsmE t b
  | .Minus a b => allAsmE t a && allAsmE t b
  | .UMinus a => allAsmE t a
  | .Times a b => allAsmE t a && allAsmE t b
  | .Division a b => allAsmE t a && allAsmE t b
  | .Remainder a b => allAsmE t a && allAsmE t b
  | .Modulo a b => allAsmE t a && allAsmE t b
  | .LessThan a b => allAsmE t a && allAsmE t b
  | .GreaterThan a b => allAsmE t a && allAsmE t b
  | .LessEquals a b => allAsmE t a && allAsmE t b
  | .GreaterEquals a b => allAsmE t a && allAsmE t b
  | .BVNot a => allAsmE t a
  | .BVAnd a b => allAsmE t a && allAsmE t b
  | .BVOr a b => allAsmE t a && allAsmE t b
  | .BVXor a b => allAsmE t a && allAsmE t b
  | .BVShiftLeft a b => allAsmE t a && allAsmE t b
  | .BVAShiftRight a b => allAsmE t a && allAsmE t b
  | .BVLShiftRight a b => allAsmE t a && allAsmE t b
  | .BVNarrowingCast a _ => allAsmE t a
  | .BVWideningCast a _ => allAsmE t a
  | .BVUnsignedToSigned a => allAsmE t a
  | .BVSignedToUnsigned a => allAsmE t a
  | .BVToInt a => allAsmE t a
  | .IntToBV _ _ a => allAsmE t a
  | .FPEquals a b => allAsmE t a && allAsmE t b
  | .FPAdd a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .FPSub a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .FPUMinus a => allAsmE t a
  | .FPFMA a b c d => allAsmE t a && allAsmE t b && allAsmE t c && allAsmE t d
  | .FPMul a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .FPDiv a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .FPAbs a => allAsmE t a
  | .FPMax a b => allAsmE t a && allAsmE t b
  | .FPMin a b => allAsmE t a && allAsmE t b
  | .FPRound a b => allAsmE t a && allAsmE t b
  | .Sqrt a b => allAsmE t a && allAsmE t b
  | .FPCast _ _ a b => allAsmE t a && allAsmE t b
  | .FPFromBinary _ _ a => allAsmE t a
  | .FPToBV _ _ a b => allAsmE t a && allAsmE t b
  | .FPToReal a => allAsmE t a
  | .FPLessThan a b => allAsmE t a && allAsmE t b
  | .FPGreaterThan a b => allAsmE t a && allAsmE t b
  | .FPLessEquals a b => allAsmE t a && allAsmE t b
  | .FPGreaterEquals a b => allAsmE t a && allAsmE t b
  | .FPIsZero a => allAsmE t a
  | .FPIsInfinite a => allAsmE t a
  | .FPIsNaN a => allAsmE t a
  | .FPIsNegative a => allAsmE t a
  | .FPIsPositive a => allAsmE t a
  | .FPIsNormal a => allAsmE t a
  | .FPIsSubnormal a => allAsmE t a
  | .Tuple es => allAsmL t es
  | .TupleSelect a _ => allAsmE t a
  | .FiniteSet es _ => allAsmL t es
  | .SetAdd a b => allAsmE t a && allAsmE t b
  | .ElementOfSet a b => allAsmE t a && allAsmE t b
  | .SubsetOf a b => allAsmE t a && allAsmE t b
  | .SetIntersection a b => allAsmE t a && allAsmE t b
  | .SetUnion a b => allAsmE t a && allAsmE t b
  | .SetDifference a b => allAsmE t a && allAsmE t b
  | .FiniteBag es _ => allAsmP t es
  | .BagAdd a b => allAsmE t a && allAsmE t b
  | .MultiplicityInBag a b => allAsmE t a && allAsmE t b
  | .BagIntersection a b => allAsmE t a && allAsmE t b
  | .BagUnion a b => allAsmE t a && allAsmE t b
  | .BagDifference a b => allAsmE t a && allAsmE t b
  | .FiniteMap es a _ _ => allAsmP t es && allAsmE t a
  | .MapApply a b => allAsmE t a && allAsmE t b
  | .MapUpdated a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .MapMerge a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .PropAnd es => allAsmL t es
  | .PropOr es => allAsmL t es
  | .PropImplies a b => allAsmE t a && allAsmE t b
  | .PropNot a => allAsmE t a
  | .PropEquals a b => allAsmE t a && allAsmE t b
  | .PropIf a b c => allAsmE t a && allAsmE t b && allAsmE t c
  | .PropAssume a b => t a && allAsmE t a && allAsmE t b
  | .ExtEquals a b => allAsmE t a && allAsmE t b
  | .ExtElementOfSet a b => allAsmE t a && allAsmE t b
  | .ExtSubsetOf a b => allAsmE t a && allAsmE t b
  | _ => true

/-- `allAsmE` of each of the expressions. -/
def allAsmL (t : Expr → Bool) : List Expr → Bool
  | [] => true
  | e :: es => allAsmE t e && allAsmL t es

/-- `allAsmE` of each of the pairs. -/
def allAsmP (t : Expr → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => allAsmE t a && allAsmE t b && allAsmP t es
end

/-- What `t` holds of each assumption of holds of one. -/
theorem allAsm_lt {t : Expr → Bool} {q : Expr} : ∀ n : Nat,
    (∀ e, sizeOf e < n → allAsmE t e = true → assumesE q e = true → t q = true) ∧
    (∀ es, sizeOf es < n → allAsmL t es = true → assumesL q es = true → t q = true) ∧
    ∀ es, sizeOf es < n → allAsmP t es = true → assumesP q es = true → t q = true
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := allAsm_lt (t := t) (q := q) n
    refine ⟨fun e h h1 h2 => ?_, fun es h h1 h2 => ?_, fun es h h1 h2 => ?_⟩
    · cases e
      case PropAssume a b =>
        simp only [allAsmE, assumesE, Bool.and_eq_true, Bool.or_eq_true] at h1 h2
        simp at h
        rcases h2 with (h2 | h2) | h2
        · exact exprBeq_eq _ _ h2 ▸ h1.1.1
        · exact he _ (by omega) h1.1.2 h2
        · exact he _ (by omega) h1.2 h2
      all_goals first
        | (simp only [assumesE, Bool.false_eq_true] at h2; done)
        | (simp only [allAsmE, assumesE, Bool.and_eq_true, Bool.or_eq_true, and_assoc, or_assoc] at h1 h2
           simp at h
           first
             | exact he _ (by omega) h1 h2
             | exact hl _ (by omega) h1 h2
             | exact hp _ (by omega) h1 h2
             | (rcases h2 with h2 | h2 <;> first
                 | exact he _ (by omega) h1.1 h2 | exact he _ (by omega) h1.2 h2
                 | exact hl _ (by omega) h1.2 h2 | exact hp _ (by omega) h1.1 h2)
             | (rcases h2 with h2 | h2 | h2 <;> first
                 | exact he _ (by omega) h1.1 h2 | exact he _ (by omega) h1.2.1 h2
                 | exact he _ (by omega) h1.2.2 h2)
             | (rcases h2 with h2 | h2 | h2 | h2 <;> first
                 | exact he _ (by omega) h1.1 h2 | exact he _ (by omega) h1.2.1 h2
                 | exact he _ (by omega) h1.2.2.1 h2 | exact he _ (by omega) h1.2.2.2 h2))
    · rcases es with _ | ⟨e, es⟩
      · simp only [assumesL, Bool.false_eq_true] at h2
      · simp only [allAsmL, assumesL, Bool.and_eq_true, Bool.or_eq_true] at h1 h2
        simp at h
        rcases h2 with h2 | h2
        · exact he _ (by omega) h1.1 h2
        · exact hl _ (by omega) h1.2 h2
    · rcases es with _ | ⟨⟨a, b⟩, es⟩
      · simp only [assumesP, Bool.false_eq_true] at h2
      · simp only [allAsmP, assumesP, Bool.and_eq_true, Bool.or_eq_true] at h1 h2
        simp at h
        rcases h2 with (h2 | h2) | h2
        · exact he _ (by omega) h1.1.1 h2
        · exact he _ (by omega) h1.1.2 h2
        · exact hp _ (by omega) h1.2 h2

/-! ## Variables whose types an expression fixes -/

section
variable (cs : List Constructor) (ss : List ADTSort) (fs : List FunDef)

/-- The types of the parameters and of the result of `g` at the type arguments `tps`, if these have no
type parameters. -/
def callTys (g : Id) (tps : List Ty) : Option (List Ty × Ty) :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ tparams _ pts r _) =>
    if Inox.Local.tpFrees (erase_all tps) then
      some (erase_all (pts.map (esubst fun x => (tparams.zip tps).lookup x)),
        erase (esubst (fun x => (tparams.zip tps).lookup x) r))
    else none
  | _ => none

/-- The type `T` is one whose related values are the same. -/
def eqValTy (T : Ty) : Bool := eqTy ss (eqSorts cs ss false) false T

/-- `e` as a variable. -/
def var1 : Expr → List Id
  | .Variable x => [x]
  | _ => []

/-- The variables among the arguments `es` at parameters of the types `Ts` that `eqValTy` takes. -/
def argVars : List Ty → List Expr → List Id
  | T :: Ts, e :: es => (if eqValTy cs ss T then var1 e else []) ++ argVars Ts es
  | _, _ => []

/-- `e` is of a type that `eqValTy` takes, whatever its context. -/
def sameE : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _
  | .Plus _ _ | .Minus _ _ | .Times _ _ | .Division _ _ | .Remainder _ _ | .Modulo _ _ | .BVAnd _ _
  | .BVOr _ _ | .BVXor _ _ | .BVShiftLeft _ _ | .BVAShiftRight _ _ | .BVLShiftRight _ _
  | .FPMax _ _ | .FPMin _ _
  | .LessThan _ _ | .LessEquals _ _ | .GreaterThan _ _ | .GreaterEquals _ _ | .FPEquals _ _
  | .FPLessThan _ _ | .FPGreaterThan _ _ | .FPLessEquals _ _ | .FPGreaterEquals _ _ => true
  | .FunctionInvocation g tps _ => match callTys fs g tps with
    | some (_, U) => eqValTy cs ss U
    | none => false
  | _ => false

mutual
/-- Variables of `e` that are of types that `eqValTy` takes in each context where `e` type checks. -/
def fixedE : Expr → List Id
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .BVAnd a b
  | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPMax a b | .FPMin a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b
  | .FPGreaterEquals a b | .Implies a b =>
    (var1 a ++ var1 b) ++ (fixedE a ++ fixedE b)
  | .UMinus a | .BVNot a | .FPUMinus a | .FPAbs a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a | .Not a =>
    var1 a ++ fixedE a
  | .And es | .Or es => es.flatMap var1 ++ fixedL es
  | .IfExpr c _ _ => var1 c ++ fixedE c
  | .Equals a b =>
    ((if sameE cs ss fs b then var1 a else []) ++ (if sameE cs ss fs a then var1 b else [])) ++
      (fixedE a ++ fixedE b)
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => fixedE a
  | .Let _ v _ => fixedE v
  | .FunctionInvocation g tps es =>
    (match callTys fs g tps with
      | some (Ts, _) => argVars cs ss Ts es
      | none => []) ++ fixedL es
  | .UninterpretedCall _ _ es => fixedL es
  | .Application f es => fixedE f ++ fixedL es
  | _ => []

/-- `fixedE` of each expression. -/
def fixedL : List Expr → List Id
  | [] => []
  | e :: es => fixedE e ++ fixedL es
end

mutual
/-- `fixedE` of the operands of a proposition, which are Boolean. -/
def fixedP : Expr → List Id
  | .Forall ps b => (var1 b ++ (fixedE cs ss fs b ++ fixedP b)).filter fun z => !(param_ids ps).contains z
  | .PropAnd es | .PropOr es => fixedPs es
  | .PropNot a => var1 a ++ (fixedE cs ss fs a ++ fixedP a)
  | .PropImplies a b | .PropEquals a b =>
    (var1 a ++ (fixedE cs ss fs a ++ fixedP a)) ++ (var1 b ++ (fixedE cs ss fs b ++ fixedP b))
  | .PropIf c a b =>
    (var1 c ++ (fixedE cs ss fs c ++ fixedP c)) ++
      ((var1 a ++ (fixedE cs ss fs a ++ fixedP a)) ++ (var1 b ++ (fixedE cs ss fs b ++ fixedP b)))
  | _ => []

/-- `fixedP` of the operands `es`. -/
def fixedPs : List Expr → List Id
  | [] => []
  | e :: es => (var1 e ++ (fixedE cs ss fs e ++ fixedP e)) ++ fixedPs es
end
end

/-- The functions of the program assume propositions only whose variables are of types whose related
values are the same, wherever these propositions type check. -/
def asmsFixed : Program → Bool
  | .Program fs cs ss _ _ _ => fs.all fun
    | .FunDef _ _ _ _ _ b => allAsmE (fun p =>
        let F := fixedP cs ss fs p
        (fvE p).all fun z => F.contains z) b

/-- The invariant of a sort gives Booleans (`boolInv`), so that building a data value asks for no
assumption, or the sort has no type parameters and its related values are the same (`eqSorts`), so
that related data values ask for the same one. -/
def invFixed (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : ADTSort → Bool
  | .Sort s tps (some i) _ => boolInv fs i || (tps.isEmpty && decide (s ∈ eqSorts cs ss false))
  | _ => true

/-- The invariants of the sorts of the program are `invFixed`. -/
def invsFixed : Program → Bool
  | .Program fs cs ss _ _ _ => ss.all (invFixed fs cs ss)

theorem invFixed_lookup {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} :
    ∀ {l : List ADTSort}, l.all (invFixed fs cs ss) = true → ∀ {s s' : Id} {tps : List Id} {i : Id}
      {eq : Option Id}, lookup_sort l s = .Ok (.Sort s' tps (some i) eq) →
      boolInv fs i = true ∨ (tps = [] ∧ s ∈ eqSorts cs ss false)
  | [], _, _, _, _, _, _, hs => by simp [lookup_sort] at hs
  | srt :: rest, h, s, s', tps, i, eq, hs => by
    obtain ⟨t, a, b, c⟩ := srt
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [lookup_sort] at hs
    split at hs
    · next he => cases hs; subst he; simpa [invFixed] using h.1
    · exact invFixed_lookup h.2 hs

theorem invsFixed_lookup {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is eqs ft}
    (h : invsFixed (.Program fs cs ss is eqs ft) = true) {s s' : Id} {tps : List Id} {i : Id}
    {eq : Option Id} (hs : lookup_sort ss s = .Ok (.Sort s' tps (some i) eq)) :
    boolInv fs i = true ∨ (tps = [] ∧ s ∈ eqSorts cs ss false) :=
  invFixed_lookup h hs

/-- `asmsFixed`, and the invariants of the program are `invsFixed`: where this holds, the steps of
the simplifier keep what evaluation does, as related data values ask for the same assumptions. -/
def asmsInvsFixed (P : Program) : Bool := asmsFixed P && invsFixed P

/-! ## Their types -/

section
variable {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}

/-- The variable `z` is of a type that `eqValTy` takes in the context `Γ`. -/
def SameVar (P : Program) (Γ : List (Id × Ty)) (z : Id) : Prop :=
  ∃ T, ibVarTy Γ z = some T ∧ eqValTy (pCs P) (pSs P) (erase T) = true

theorem sameVar_var1 {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hT : eqValTy (pCs P) (pSs P) T = true) :
    ∀ z ∈ var1 e, SameVar P Γ z := by
  intro z hz
  cases e <;> simp only [var1, List.mem_singleton, List.not_mem_nil] at hz
  subst hz
  simp only [tcE, Option.map_eq_some_iff] at h
  obtain ⟨T', h1, rfl⟩ := h
  exact ⟨T', h1, hT⟩

theorem eqValTy_scalar {T : Ty} (h : scalarTy T = true) : eqValTy (pCs P) (pSs P) T = true :=
  scalarTy_eqTy h

theorem sc1_var {o : Option Ty} {T : Ty} (h : sc1 o = some T) : o = some T ∧ scalarTy T = true := by
  cases o with
  | none => simp [sc1] at h
  | some U =>
    simp only [sc1] at h
    split at h
    · next hU => cases h; exact ⟨rfl, hU⟩
    · cases h

theorem sc2_var {o o' : Option Ty} {T : Ty} (h : sc2 o o' = some T) :
    o = some T ∧ o' = some T ∧ scalarTy T = true := by
  cases o <;> cases o' <;> simp only [sc2, reduceCtorEq] at h
  split at h
  · next hU =>
    simp only [Bool.and_eq_true] at hU
    cases h
    exact ⟨rfl, congrArg some (ebeq_sound hU.2), hU.1⟩
  · cases h

theorem isTy_some {o : Option Ty} {U : Ty} (h : isTy U o = true) : o = some U := by
  cases o with
  | none => simp [isTy] at h
  | some T => exact congrArg some (ebeq_sound h)

/-- The instance of a call is of the types of `callTys`. -/
theorem callTys_inst (hGT : GTOk P GT) {g : Id} {tps Ts Vs : List Ty} {U W : Ty}
    (hc : callTys (progFuns P) g tps = some (Vs, W))
    (h : findInst GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) = some (Ts, U)) :
    erase_all Ts = Vs ∧ erase U = W := by
  obtain ⟨q, hq, hk, hK, hr⟩ := findK_spec h
  obtain ⟨nm, tparams, ids, pts, r, body, hf, -, ⟨h1, h2, -⟩, -⟩ := hGT.fn hq hk
  unfold callTys at hc
  rw [hf] at hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hfree =>
  cases hc
  rw [hr] at h1 h2
  have hK' : erase_all q.2.1 = erase_all tps := by
    rw [hK]
    clear * - hfree
    induction tps with
    | nil => rfl
    | cons t ts ih =>
      simp only [erase_all, Inox.Local.tpFrees, Bool.and_eq_true] at hfree
      simp only [List.map_cons, erase_all, ih hfree.2]
      congr 1
      show erase (Inox.Local.tsubst _ (erase t)) = _
      rw [Inox.Local.tsubst_free _ hfree.1, erase_erase]
  have key : ∀ T, erase (esubst (fun x => (tparams.zip q.2.1).lookup x) T) =
      erase (esubst (fun x => (tparams.zip tps).lookup x) T) := fun T => by
    rw [erase_esubst_zip, hK', ← erase_esubst_zip]
  refine ⟨h1.trans ?_, h2.trans (key r)⟩
  clear * - key
  induction pts with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, erase_all, key, ih]

theorem sameVar_args {Γ : List (Id × Ty)} : ∀ {Ts : List Ty} {es : List Expr} {As : List Ty},
    tcL (pCs P) (pSs P) GT σ Γ es = some As → As = Ts →
      ∀ z ∈ argVars (pCs P) (pSs P) Ts es, SameVar P Γ z
  | [], _, _, _, _, z, hz => by simp [argVars] at hz
  | _ :: _, [], _, _, _, z, hz => by simp [argVars] at hz
  | T :: Ts, e :: es, As, h, hA, z, hz => by
    simp only [tcL] at h
    split at h
    · next T' Ts' h1 h2 =>
      cases h
      cases hA
      simp only [argVars, List.mem_append] at hz
      rcases hz with hz | hz
      · split at hz
        · next hs => exact sameVar_var1 h1 hs z hz
        · cases hz
      · exact sameVar_args h2 rfl z hz
    · cases h

theorem eqValTy_sameE (hGT : GTOk P GT) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hs : sameE (pCs P) (pSs P) (progFuns P) e = true) (h : tcE (pCs P) (pSs P) GT σ Γ e = some T) :
    eqValTy (pCs P) (pSs P) T = true := by
  cases e <;> simp only [sameE, Bool.false_eq_true] at hs
  case FunctionInvocation g tps es =>
    split at hs
    · next Vs W hc =>
      simp only [tcE] at h
      split at h
      · next Ts U As h1 h2 =>
        split at h
        · cases h
          rw [(callTys_inst hGT hc h1).2]
          exact hs
        · cases h
      · cases h
    · cases hs
  all_goals
    simp only [tcE] at h
    first
      | (cases h; rfl)
      | exact eqValTy_scalar (sc2_var h).2.2
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl)

theorem fixed_lt (hGT : GTOk P GT) {Γ : List (Id × Ty)} : ∀ n : Nat,
    (∀ e, sizeOf e < n → ∀ {T}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
      ∀ z ∈ fixedE (pCs P) (pSs P) (progFuns P) e, SameVar P Γ z) ∧
    ∀ es, sizeOf es < n → ∀ {Ts}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      ∀ z ∈ fixedL (pCs P) (pSs P) (progFuns P) es, SameVar P Γ z
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl⟩ := fixed_lt hGT (Γ := Γ) n
    have two : ∀ {a b : Expr} {T U : Ty}, sizeOf a < n → sizeOf b < n →
        tcE (pCs P) (pSs P) GT σ Γ a = some T → tcE (pCs P) (pSs P) GT σ Γ b = some U →
        eqValTy (pCs P) (pSs P) T = true → eqValTy (pCs P) (pSs P) U = true →
        ∀ z ∈ (var1 a ++ var1 b) ++ (fixedE (pCs P) (pSs P) (progFuns P) a ++
          fixedE (pCs P) (pSs P) (progFuns P) b), SameVar P Γ z := by
      intro a b T U ha hb h1 h2 hT hU z hz
      simp only [List.mem_append] at hz
      rcases hz with (hz | hz) | hz | hz
      · exact sameVar_var1 h1 hT z hz
      · exact sameVar_var1 h2 hU z hz
      · exact he a ha h1 z hz
      · exact he b hb h2 z hz
    have one : ∀ {a : Expr} {T : Ty}, sizeOf a < n → tcE (pCs P) (pSs P) GT σ Γ a = some T →
        eqValTy (pCs P) (pSs P) T = true →
        ∀ z ∈ var1 a ++ fixedE (pCs P) (pSs P) (progFuns P) a, SameVar P Γ z := by
      intro a T ha h1 hT z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact sameVar_var1 h1 hT z hz
      · exact he a ha h1 z hz
    refine ⟨fun e hn T h z hz => ?_, fun es hn Ts h z hz => ?_⟩
    · cases e <;> simp only [fixedE, List.not_mem_nil] at hz <;> simp at hn
      case And es | Or es =>
        simp only [tcE] at h
        split at h
        swap
        · cases h
        next As hAs =>
        split at h
        swap
        · cases h
        next hB =>
        replace hz := List.mem_append.1 hz
        rcases hz with hz | hz
        · clear hn
          induction es generalizing As with
          | nil => simp at hz
          | cons e es ih =>
            simp only [tcL] at hAs
            split at hAs
            swap
            · cases hAs
            next T1 Ts1 h1 h2 =>
            cases hAs
            simp only [List.all_cons, Bool.and_eq_true] at hB
            simp only [List.flatMap_cons, List.mem_append] at hz
            rcases hz with hz | hz
            · exact sameVar_var1 h1 (ebeq_sound hB.1 ▸ rfl) z hz
            · exact ih _ h2 hB.2 hz
        · exact hl _ (by omega) hAs z hz
      case IfExpr c a b =>
        simp only [tcE] at h
        split at h
        · next hc => exact one (by omega) (isTy_some hc) rfl z hz
        · cases h
      case Implies a b =>
        simp only [tcE] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          exact two (by omega) (by omega) (isTy_some hc.1) (isTy_some hc.2) rfl rfl z hz
        · cases h
      case Not a =>
        simp only [tcE] at h
        split at h
        · next hc => exact one (by omega) hc rfl z hz
        · cases h
      case Equals a b =>
        simp only [tcE] at h
        split at h
        swap
        · cases h
        next T1 U1 h1 h2 =>
        split at h
        swap
        · cases h
        next hc =>
        simp only [Bool.and_eq_true] at hc
        have hUT := ebeq_sound hc.1
        subst hUT
        simp only [List.mem_append] at hz
        rcases hz with (hz | hz) | hz | hz
        · split at hz
          · next hs => exact sameVar_var1 h1 (eqValTy_sameE hGT hs h2) z hz
          · cases hz
        · split at hz
          · next hs => exact sameVar_var1 h2 (eqValTy_sameE hGT hs h1) z hz
          · cases hz
        · exact he a (by omega) h1 z hz
        · exact he b (by omega) h2 z hz
      case IsConstructor a c | ADTSelector a c | TupleSelect a c =>
        simp only [tcE] at h
        split at h
        · next hc => exact he _ (by omega) hc z hz
        · cases h
      case Let y v b =>
        simp only [tcE] at h
        split at h
        · next hc => exact he _ (by omega) hc z hz
        · cases h
      case FunctionInvocation g tps es =>
        simp only [tcE] at h
        split at h
        swap
        · cases h
        next Ts U As h1 h2 =>
        split at h
        swap
        · cases h
        next hT =>
        rcases List.mem_append.1 hz with hz | hz
        · split at hz
          · next Vs W hc =>
            exact sameVar_args h2 ((ebeqs_sound hT).trans (callTys_inst hGT hc h1).1) z hz
          · cases hz
        · exact hl _ (by omega) h2 z hz
      case UninterpretedCall g tps es =>
        simp only [tcE] at h
        split at h
        · next h1 h2 => exact hl _ (by omega) h2 z hz
        · cases h
      case Application f es =>
        simp only [tcE] at h
        split at h
        · next h1 h2 =>
          rcases List.mem_append.1 hz with hz | hz
          · exact he _ (by omega) h1 z hz
          · exact hl _ (by omega) h2 z hz
        · cases h
      all_goals
        simp only [tcE] at h
        first
          | (obtain ⟨h1, h2, h3⟩ := sc2_var h
             exact two (by omega) (by omega) h1 h2 (eqValTy_scalar h3) (eqValTy_scalar h3) z hz)
          | (obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
             obtain ⟨h1, h2, h3⟩ := sc2_var h
             exact two (by omega) (by omega) h1 h2 (eqValTy_scalar h3) (eqValTy_scalar h3) z hz)
          | (obtain ⟨h1, h3⟩ := sc1_var h
             exact one (by omega) h1 (eqValTy_scalar h3) z hz)
          | (obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
             obtain ⟨h1, h3⟩ := sc1_var h
             exact one (by omega) h1 (eqValTy_scalar h3) z hz)
    · rcases es with _ | ⟨e, es⟩
      · simp [fixedL] at hz
      · simp only [tcL] at h
        simp at hn
        split at h
        · next h1 h2 =>
          rcases List.mem_append.1 (by simpa only [fixedL] using hz) with hz | hz
          · exact he _ (by omega) h1 z hz
          · exact hl _ (by omega) h2 z hz
        · cases h

theorem sameVar_params {Γ : List (Id × Ty)} {ps : List Param} {z : Id}
    (h : SameVar P (paramCtx σ ps ++ Γ) z) (hz : (param_ids ps).contains z = false) : SameVar P Γ z := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, ?_, h2⟩
  have hn : z ∉ (paramCtx σ ps).map Prod.fst := fun hm => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
    have := (List.of_mem_zip hab).1
    rw [List.contains_iff_mem.2 this] at hz
    cases hz
  rw [← h1]
  generalize paramCtx σ ps = D at hn
  induction D with
  | nil => rfl
  | cons d D ih =>
    obtain ⟨y, T⟩ := d
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    simp only [List.cons_append, ibVarTy, hn.1, ↓reduceIte]
    exact ih hn.2

theorem fixedP_lt (hGT : GTOk P GT) : ∀ n : Nat,
    (∀ p, sizeOf p < n → ∀ {Γ}, propTc (pCs P) (pSs P) GT σ Γ p = true →
      ∀ z ∈ fixedP (pCs P) (pSs P) (progFuns P) p, SameVar P Γ z) ∧
    ∀ es, sizeOf es < n → ∀ {Γ}, opersTc (pCs P) (pSs P) GT σ Γ es = true →
      ∀ z ∈ fixedPs (pCs P) (pSs P) (progFuns P) es, SameVar P Γ z
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hp, hl⟩ := fixedP_lt hGT n
    have oper : ∀ {e : Expr} {Γ : List (Id × Ty)}, sizeOf e < n → operTc (pCs P) (pSs P) GT σ Γ e = true →
        ∀ z ∈ var1 e ++ (fixedE (pCs P) (pSs P) (progFuns P) e ++ fixedP (pCs P) (pSs P) (progFuns P) e),
          SameVar P Γ z := by
      intro e Γ hn h z hz
      rw [operTc, Bool.or_eq_true] at h
      simp only [List.mem_append] at hz
      rcases h with h | h
      · have h := isTy_some h
        rcases hz with hz | hz | hz
        · exact sameVar_var1 h rfl z hz
        · exact (fixed_lt hGT _).1 e (Nat.lt_succ_self _) h z hz
        · exfalso
          cases e <;> simp only [fixedP, List.not_mem_nil] at hz <;> simp only [tcE] at h <;>
            split at h <;> cases h
      · rcases hz with hz | hz | hz
        · exfalso
          cases e <;> simp only [var1, List.not_mem_nil] at hz
          simp only [propTc, Bool.false_eq_true] at h
        · exfalso
          cases e <;> simp only [propTc, Bool.false_eq_true] at h <;>
            simp only [fixedE, List.not_mem_nil] at hz
        · exact hp e hn h z hz
    refine ⟨fun p hn Γ h z hz => ?_, fun es hn Γ h z hz => ?_⟩
    · cases p <;> simp only [propTc, Bool.false_eq_true, Bool.and_eq_true] at h <;> simp at hn <;>
        simp only [fixedP, List.mem_append] at hz
      case Forall ps b =>
        obtain ⟨hz, hb⟩ := List.mem_filter.1 hz
        exact sameVar_params (oper (by omega) h.2 z hz) (by simpa using hb)
      case PropAnd es | PropOr es => exact hl _ (by omega) h z hz
      case PropNot a => exact oper (by omega) h z (by simpa only [List.mem_append] using hz)
      case PropImplies a b | PropEquals a b =>
        rcases hz with hz | hz
        · exact oper (by omega) h.1 z (by simpa only [List.mem_append] using hz)
        · exact oper (by omega) h.2 z (by simpa only [List.mem_append] using hz)
      case PropIf c a b =>
        rcases hz with hz | hz | hz
        · exact oper (by omega) h.1.1 z (by simpa only [List.mem_append] using hz)
        · exact oper (by omega) h.1.2 z (by simpa only [List.mem_append] using hz)
        · exact oper (by omega) h.2 z (by simpa only [List.mem_append] using hz)
    · rcases es with _ | ⟨e, es⟩
      · simp [fixedPs] at hz
      · simp at hn
        rw [opersTc, Bool.and_eq_true] at h
        rw [fixedPs] at hz
        rcases List.mem_append.1 hz with hz | hz
        · exact oper (by omega) h.1 z hz
        · exact hl _ (by omega) h.2 z hz

/-- `SameVar` of the free variables of a proposition whose assumption is that of a function, up to names. -/
theorem asmOk_sameVars (hF : asmsFixed P = true) (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {p : Expr}
    (h : AsmOk (progFuns P) (pCs P) (pSs P) GT p σ Γ) : ∀ z ∈ fvE p, SameVar P Γ z := by
  induction h with
  | @base p σ Γ hv hf ht =>
    obtain ⟨f, hm, hb⟩ := List.any_eq_true.1 hf
    have hF' : ∀ z ∈ fvE p, z ∈ fixedP (pCs P) (pSs P) (progFuns P) p := by
      obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
      obtain ⟨nm, tparams, ids, pts, r, b⟩ := f
      have := (allAsm_lt _).1 b (Nat.lt_succ_self _) (List.all_eq_true.1 hF _ hm) hb
      exact fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 this z hz)
    exact fun z hz => (fixedP_lt hGT _).1 p (Nat.lt_succ_self _) ht z (hF' z hz)
  | @step p q σ Γ σ' Γ' _ hs ih =>
    obtain ⟨ta, tb, ps, -, hp, hT⟩ := hs
    intro z hz
    obtain ⟨x, qs, hq, hm, hx⟩ := (Inox.QEquiv.cv_expr hp).2 z (fvE_complete p hz)
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    obtain ⟨T, h1, h2⟩ := ih x (fvE_sound q hx)
    have := hT x z (hm _ List.mem_cons_self)
    rw [h1, Option.map_some] at this
    obtain ⟨T', h3, h4⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨T', h3, h4 ▸ h2⟩

/-- The assumptions that `GT` gives a type check have variables of types that `eqValTy` takes, where the
functions of the program assume such propositions only. -/
theorem sameVars_of_fixed (hF : asmsFixed P = true) (hGT : GTOk P GT) {Γ : List (Id × Ty)} {p : Expr}
    (h : assumedAt GT σ Γ p = true) : ∀ z ∈ fvE p, SameVar P Γ z := by
  obtain ⟨⟨k, tps, Ts, U⟩, hq, hk⟩ := List.any_eq_true.1 h
  dsimp only at hk
  split at hk
  swap
  · cases hk
  next p' σ0 Γ0 =>
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨hp, -⟩, hc⟩ := hk
  obtain rfl := exprBeq_eq _ _ hp
  obtain ⟨-, ho⟩ := hGT _ hq
  intro z hz
  obtain ⟨T, h1, h2⟩ := asmOk_sameVars hF hGT ho z hz
  have := List.all_eq_true.1 hc z hz
  simp only [h1] at this
  cases h3 : ibVarTy Γ z with
  | none => simp [h3] at this
  | some T' =>
    simp only [h3] at this
    exact ⟨T', h3, ebeq_sound this ▸ h2⟩
end

/-- Related environments give variables of types that `eqValTy` takes the same values, so a term with such
variables captures the same environment from them. -/
theorem capture_sameVars {Ws : Oracle → Prop} {P : Program} {l : Leaf} {Γ : List (Id × Ty)}
    {vs1 vs2 : List Binding} (h : TEnvq Ws P l Γ vs1 vs2) {e : Expr} (he : ∀ z ∈ fvE e, SameVar P Γ z)
    (tys : List TypeBinding) : capture (.Env tys vs1) e = capture (.Env tys vs2) e := by
  simp only [capture]
  congr 1
  refine Inox.Canon.sort_trim_eq fun z hz => ?_
  obtain ⟨T, hT, hs⟩ := he z (fvE_sound e hz)
  rcases Inox.Canon.lookup_cases vs1 z with ⟨a, h1⟩ | h1
  · have hne := h.1 z T a hT h1
    rcases Inox.Canon.lookup_cases vs2 z with ⟨a', h2⟩ | h2
    · rw [h1, h2, tr_eq (h.2.1 z T a a' hT h1 h2) hs]
    · exact absurd h2 hne
  · rw [h1, h.2.2 z T hT h1]

/-- `asmsAlike_of_fixed`, for any leaf relation. -/
theorem asmAt_of_fixed {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (h : asmsFixed P = true) :
    AsmAt Ws O O P l := by
  intro GT hGT σ Γ p tys vs1 vs2 ha hE _ _ _ _ _ _ _ hA
  rw [← capture_sameVars hE (sameVars_of_fixed h hGT ha) tys]
  exact hA

/-- **Where the functions of a program assume nothing about function values** (`asmsFixed`), what they
assume holds alike in related environments, with any oracle. -/
theorem asmsAlike_of_fixed {O : Oracle} {P : Program} (h : asmsFixed P = true) : AsmsAlike O P where
  asms := fun _ _ _ _ _ _ _ _ _ => asmAt_of_fixed h

end Inox.Joined
