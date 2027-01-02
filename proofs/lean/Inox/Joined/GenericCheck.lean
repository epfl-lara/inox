/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GtOf
public import Inox.Joined.ProgramLams
public import Inox.Joined.Read
public import Inox.ExprEq
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The bodies of the functions of an input type check generically

`genericB R` checks that the bodies of the functions of the input `R` that have lambdas type check with
their type parameters for themselves (`GenericBodies`), under instances of the functions that they call
of the types that the input declares (`sigTable`), and of what they assume (`bodyTable`). It doesn't read the interpretations of the
uninterpreted functions, which are those of any input that `R` differs from in them alone where these
are of the types that `R` declares (`InputRead.SigsFit`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The calls of uninterpreted functions, at their type arguments, in the forms of `e` that `tcE`
reads. -/
def unintCallsE (e : Expr) : List (Id × List Ty) :=
  match e with
  | .Let _ v b | .Assume v b => unintCallsE v ++ unintCallsE b
  | .PropAssume _ b => unintCallsE b
  | .And es | .Or es => unintCallsL es
  | .IfExpr c t f => unintCallsE c ++ unintCallsE t ++ unintCallsE f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => unintCallsE a ++ unintCallsE b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => unintCallsE a ++ unintCallsE b ++ unintCallsE c
  | .FPFMA a b c d => unintCallsE a ++ unintCallsE b ++ unintCallsE c ++ unintCallsE d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => unintCallsE a
  | .Tuple es | .FiniteSet es _ => unintCallsL es
  | .FiniteBag ps _ => unintCallsP ps
  | .FiniteMap ps d _ _ => unintCallsP ps ++ unintCallsE d
  | .ADT _ _ args | .FunctionInvocation _ _ args => unintCallsL args
  | .Lambda _ b => unintCallsE b
  | .Application f args => unintCallsE f ++ unintCallsL args
  | .UninterpretedCall f tps args =>
    (f, erase_all (tps.map (esubst fun x => List.lookup x []))) :: unintCallsL args
  | _ => []
/-- `unintCallsE` of each expression. -/
def unintCallsL (es : List Expr) : List (Id × List Ty) :=
  match es with
  | [] => []
  | e :: rest => unintCallsE e ++ unintCallsL rest
/-- `unintCallsE` of each expression of each pair. -/
def unintCallsP (es : List ExprPair) : List (Id × List Ty) :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => unintCallsE a ++ unintCallsE b ++ unintCallsP rest
end

/-- The types that the input declares for an uninterpreted function. -/
def InputRead.declSig (R : InputRead) : USig := fun f =>
  match R.unintTys.find? (·.1 == f) with
  | some (_, tparams, .FunctionType Ts U) => (tparams, Ts, U)
  | some (_, tparams, .PiType ps U) => (tparams, param_types ps, U)
  | _ => ([], [], .UnitType)

/-- `S` gives the uninterpreted functions that the input declares the types that it declares, up to erasure, at
any type arguments. -/
def InputRead.SigAgree (R : InputRead) (S : USig) : Prop :=
  ∀ f, R.unintTys.any (·.1 == f) = true → ∀ us : List Ty, (R.declSig f).1.length = us.length →
    (S f).1.length = us.length ∧
      erase_all ((R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip us).lookup x)) =
        erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip us).lookup x)) ∧
      erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x) (R.declSig f).2.2) =
        erase (esubst (fun x => ((S f).1.zip us).lookup x) (S f).2.2)

theorem InputRead.SigAgree.of_eq {R : InputRead} {S : USig}
    (h : ∀ f, R.unintTys.any (·.1 == f) = true → S f = R.declSig f) : R.SigAgree S := fun f hf us hl => by
  rw [h f hf]; exact ⟨hl, rfl, rfl⟩

/-- Every uninterpreted function has one declaration, that of the input where it has one, and its
interpretations are of the types that it declares, at their type arguments. The results that the
declarations give the uninterpreted functions are of declared types, so the results of their
interpretations are too, at declared type arguments: `sigsFitB` checks this of the declarations of the
input, and it is a check on the certificate, not a restriction of the interpretations that the theorem is
about. -/
def InputRead.SigsFit (R : InputRead) : Prop :=
  ∃ S, SigsOk R.program S ∧ (∀ f, R.unintTys.any (·.1 == f) = true → S f = R.declSig f) ∧
    ∀ f, declared_type R.sorts (erase (S f).2.2) = true

/-- The instance of `g` at the type arguments `tps`, of the types that the input declares. -/
def sigFn (R : InputRead) (g : Id) (tps : List Ty) : Option (Callee × List Ty × List Ty × Ty) :=
  match lookup_fun R.funs g with
  | .Ok (.FunDef _ tparams _ pts r _) =>
    if tparams.length = tps.length then
      some (.DefinedFun g, tps, pts.map (esubst fun x => (tparams.zip tps).lookup x),
        esubst (fun x => (tparams.zip tps).lookup x) r)
    else none
  | _ => none

/-- The instance of the uninterpreted function `f` at `tps`, of the types that the input declares. -/
def sigUnint (R : InputRead) (f : Id) (tps : List Ty) : Option (Callee × List Ty × List Ty × Ty) :=
  if R.unintTys.any (·.1 == f) && decide ((R.declSig f).1.length = tps.length) then
    some (.UninterpretedFun f, tps,
      (R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip tps).lookup x),
      esubst (fun x => ((R.declSig f).1.zip tps).lookup x) (R.declSig f).2.2)
  else none

/-- The instances of the functions that `e` calls, of the types that the input declares. -/
def sigTable (R : InputRead) (e : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  ((tcCallsE R.ctors R.sorts [] e).filterMap fun c => sigFn R c.1 c.2) ++
    (unintCallsE e).filterMap fun c => sigUnint R c.1 c.2

/-- An instance of a function at its type arguments, with the types of its parameters and its result. -/
abbrev TInst := Callee × List Ty × List Ty × Ty

section
variable (cs : List Constructor) (ss : List ADTSort)

/-- What `e` assumes in its well-typed parts, each with its context. -/
def asmsIn (GT : List TInst) (σ : List (Id × Ty)) : Nat → List (Id × Ty) → Expr → List (List (Id × Ty) × Expr)
  | 0, _, _ => []
  | n + 1, Γ, e => ((valKids e).flatMap (asmsIn GT σ n Γ)) ++ match e with
    | .PropAssume p _ => [(Γ, p)]
    | .Let y a c => asmsIn GT σ n Γ a ++ match tcE cs ss GT σ Γ a with
      | some U => asmsIn GT σ n ((y, U) :: Γ) c
      | none => []
    | .Lambda ps b => asmsIn GT σ n ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b
    | _ => []

end

/-- The fuel of the checks of the lambdas and the assumptions of `e`: more than its depth, so that they never run out
(`shallow_lamFuel`). -/
def lamFuel (e : Expr) : Nat := exprDepth e + 1

/-- The instances of the functions that `e` calls, and of what it assumes, with its type parameters for themselves. -/
def bodyTable (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : Nat → List TInst
  | 0 => sigTable R e
  | n + 1 => sigTable R e ++ (asmsIn R.ctors R.sorts (bodyTable R Γ e n) [] (lamFuel e) Γ e).map fun a =>
      (.Assumption a.2 [] (a.1.map fun x => (x.1, erase x.2)), [], [], .BooleanType)

/-- `sigTable`, with the instances of what `e` assumes where `e` type checks only with these. -/
def genTable (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : List TInst :=
  if (tcE R.ctors R.sorts (sigTable R e) [] Γ e).isSome then sigTable R e else bodyTable R Γ e 4

/-- Whether the lambdas that evaluating `e` in the context `Γ` comes to, directly or in the bodies of
others, only capture variables of declared types, and `e` isn't too deep for the number. The types
of the variables that lets bind are read with the instances `GT`. -/
def lamsDeclB (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, .Lambda ps b => declared_params ss (lamFrees Γ ps b) &&
      lamsDeclB cs ss GT n (lamCtx ps (ctxL (lamFrees Γ ps b))) b
  | n + 1, Γ, .Let y a c => lamsDeclB cs ss GT n Γ a &&
      match tcE cs ss GT [] Γ a with
      | some U => lamsDeclB cs ss GT n ((y, U) :: Γ) c
      | none => false
  | n + 1, Γ, e => (valKids e).all (lamsDeclB cs ss GT n Γ)

/-- Whether `ok` holds of the bodies of the lambdas that evaluating `e` comes to, directly or in the bodies
of others, and `e` isn't too deep for the number. -/
def lamsOkB (ok : Expr → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .Lambda _ b => ok b && lamsOkB ok n b
  | n + 1, .Let _ a c => lamsOkB ok n a && lamsOkB ok n c
  | n + 1, e => (valKids e).all (lamsOkB ok n)

/-- The functions that `e` calls have results, and the fields that it selects have types, that mention only
their own type parameters (`fnFits`, `sigFits`, `selFits`), if the evaluation of `e` may come to a lambda. -/
def InputRead.opsClosed (R : InputRead) (e : Expr) : Bool :=
  !hasLam (lamFuel e) e || opsE (fnFits R.program) (fun f => R.unintTys.any (·.1 == f) && sigFits R.declSig f) (selFits R.program) e

/-- Whether `e` type checks generically in the context `Γ`, and its lambdas only capture variables of
declared types. -/
def genericAt (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  let GT := genTable R Γ e
  (tcE R.ctors R.sorts GT [] Γ e).isSome && lamsDeclB R.ctors R.sorts GT (lamFuel e) Γ e

/-- The bodies of the functions of the input that have lambdas type check generically, and the results
of its functions and the fields of its constructors mention only their own type parameters and
uninterpreted sorts. The results may be propositions. What the bodies of lambdas with lambdas in them call and select mentions no
uninterpreted sorts either. -/
def genericB (R : InputRead) : Bool :=
  closedTC R.program && (R.funs.all fun
    | .FunDef _ _ ids pts _ body => (!hasLam (lamFuel body) body ||
      (genericAt R (ids.zip (erase_all pts)) body && lamsOkB R.opsClosed (lamFuel body) body)))

theorem sigTable_ok {R : InputRead} {S : USig}
    (hS : R.SigAgree S) (e : Expr) :
    GTSig R.program S (sigTable R e) := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq
  · unfold sigFn at hc
    split at hc
    · next nm tparams ids pts r body hl =>
      split at hc
      · next hlen =>
        cases hc
        exact ⟨nm, tparams, ids, pts, r, body, hl, hlen, rfl, rfl⟩
      · cases hc
    · cases hc
  · unfold sigUnint at hc
    split at hc
    · next hlen =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      exact hS _ hlen.1 _ hlen.2
    · cases hc

theorem lamsOf_nil {P : Program} {S : USig} : ∀ (n : Nat) {m : Nat} {Γ : List (Id × Ty)} {e : Expr},
    hasLam n e = false → lamsOf P S m Γ e = []
  | 0, _, _, _, h => by cases h
  | _ + 1, 0, _, _, _ => rfl
  | n + 1, m + 1, Γ, e, h => by
    have hk : (valKids e).any (hasLam n) = false → (valKids e).flatMap (lamsOf P S m Γ) = [] := by
      intro h
      rw [List.flatMap_eq_nil_iff]
      intro a ha
      exact lamsOf_nil n (by simpa using List.any_eq_false.1 h a ha)
    cases e
    case Lambda => cases h
    case Let y a c =>
      simp only [hasLam, Bool.or_eq_false_iff] at h
      simp only [lamsOf, lamsOf_nil n h.1, lamsOf_nil n h.2, List.append_nil]
    all_goals exact hk h

theorem lamsDeclB_ok {R : InputRead} {S : USig} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTSig R.program S GT) : ∀ {n m : Nat} {Γ : List (Id × Ty)} {e : Expr},
    lamsDeclB R.ctors R.sorts GT n Γ e = true → ∀ t ∈ lamsOf R.program S m Γ e,
      declared_params R.sorts (lamFrees t.1 t.2.1 t.2.2) = true
  | 0, _, _, _, h => by cases h
  | _ + 1, 0, _, _, _ => fun _ h => by cases h
  | n + 1, m + 1, Γ, e, h => by
    have hk : (valKids e).all (lamsDeclB R.ctors R.sorts GT n Γ) = true →
        ∀ t ∈ (valKids e).flatMap (lamsOf R.program S m Γ),
          declared_params R.sorts (lamFrees t.1 t.2.1 t.2.2) = true := by
      intro h t ht
      obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
      exact lamsDeclB_ok hGT (List.all_eq_true.1 h a ha) t ht
    cases e
    case Lambda ps b =>
      simp only [lamsDeclB, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact h.1
      · exact lamsDeclB_ok hGT h.2 t ht
    case Let y a c =>
      simp only [lamsDeclB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · next U hU =>
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact lamsDeclB_ok hGT h1 t ht
        · rw [someTy_eq hGT hU] at ht
          exact lamsDeclB_ok hGT h2 t ht
      · cases h2
    all_goals exact hk h

theorem lamsOkB_ok {ok : Expr → Bool} {P : Program} {S : USig} : ∀ {n m : Nat} {Γ : List (Id × Ty)} {e : Expr},
    lamsOkB ok n e = true → ∀ t ∈ lamsOf P S m Γ e, ok t.2.2 = true
  | 0, _, _, _, h => by cases h
  | _ + 1, 0, _, _, _ => fun _ h => by cases h
  | n + 1, m + 1, Γ, e, h => by
    have hk : (valKids e).all (lamsOkB ok n) = true →
        ∀ t ∈ (valKids e).flatMap (lamsOf P S m Γ), ok t.2.2 = true := by
      intro h t ht
      obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
      exact lamsOkB_ok (List.all_eq_true.1 h a ha) t ht
    cases e
    case Lambda ps b =>
      simp only [lamsOkB, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact h.1
      · exact lamsOkB_ok h.2 t ht
    case Let y a c =>
      simp only [lamsOkB, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact lamsOkB_ok h.1 t ht
      · exact lamsOkB_ok h.2 t ht
    all_goals exact hk h

theorem bodyTable_sig {R : InputRead} {S : USig} {P : Program} (Γ : List (Id × Ty)) {e : Expr} (hT : GTSig P S (sigTable R e)) :
    ∀ n, GTSig P S (bodyTable R Γ e n)
  | 0 => hT
  | n + 1 => fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hT q hq
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      rfl

theorem genTable_ok {R : InputRead} {S : USig} (hS : R.SigAgree S) (Γ : List (Id × Ty)) (e : Expr) :
    GTSig R.program S (genTable R Γ e) := by
  unfold genTable
  split
  · exact sigTable_ok hS e
  · exact bodyTable_sig Γ (sigTable_ok hS e) 4

/-- What `genericAt` says of an expression. -/
theorem genericAt_ok {R : InputRead} {S : USig}
    (hS : R.SigAgree S) {Γ : List (Id × Ty)} {e : Expr}
    (h : genericAt R Γ e = true) : Generic R.program S Γ e ∧ ∀ t ∈ genLams R.program S Γ e,
      declared_params R.sorts (lamFrees t.1 t.2.1 t.2.2) = true := by
  simp only [genericAt, Bool.and_eq_true] at h
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h.1
  exact ⟨⟨_, T, genTable_ok hS Γ e, hT⟩, fun t ht =>
    lamsDeclB_ok (genTable_ok hS Γ e) h.2 t (mem_genLams.1 ht).2⟩

theorem genLams_declared {R : InputRead} {S : USig}
    (hS : R.SigAgree S) {Γ : List (Id × Ty)} {e : Expr} {n : Nat}
    (h : (!hasLam n e || genericAt R Γ e) = true) : ∀ t ∈ genLams R.program S Γ e,
      declared_params R.sorts (lamFrees t.1 t.2.1 t.2.2) = true := by
  intro t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · have he := (mem_genLams.1 ht).2
    rw [lamsAll, lamsOf_nil _ h] at he
    cases he
  · exact (genericAt_ok hS h).2 t ht

/-- The bodies of the functions of an input that `genericB` accepts type check generically, with the types of
uninterpreted functions that the input declares, where its interpretations declare the types of their lambdas. -/
theorem genericB_with {R : InputRead} (h : genericB R = true) (hS : R.SigsFit) (hI : InterpsWf R.program) :
    (∃ S, R.SigAgree S ∧ GenericWith R.program S) ∧
      closedTC R.program = true := by
  obtain ⟨S, h1, h2, -⟩ := hS
  have hsig : ∀ f, (R.unintTys.any (·.1 == f) && sigFits R.declSig f) = true → sigFits S f = true := by
    intro f hf
    rw [Bool.and_eq_true] at hf
    simpa only [sigFits, h2 f hf.1] using hf.2
  replace h2 := InputRead.SigAgree.of_eq h2
  rw [genericB, Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  refine ⟨?_, hc⟩
  refine ⟨S, h2, h1, fun g nm tparams ids pts r body hl hx => ?_, fun t ht => ?_⟩
  · obtain ⟨GT, σ, Γ, Δ, ps, b, hlam⟩ := hx
    have := List.all_eq_true.1 h _ (Inox.Bridge.lookup_fun_mem hl)
    simp only [hasLam_of_lamIn hlam, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact (genericAt_ok h2 this.1).1
  · rcases List.mem_append.1 ht with ht | ht
    swap
    · exact hI.lams S h1 t ht
    obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 ht
    obtain ⟨nm, tparams, ids, pts, r, body⟩ := d
    have := List.all_eq_true.1 h _ hd
    refine ⟨genLams_declared h2 (by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢; exact this.imp id (·.1)) t hm, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with this | this
    · have he := (mem_genLams.1 hm).2
      rw [lamsAll, lamsOf_nil _ this] at he
      cases he
    · rintro ⟨_, _, _, _, _, _, hx⟩
      have ho := lamsOkB_ok this.2 t (mem_genLams.1 hm).2
      simp only [InputRead.opsClosed, hasLam_of_lamIn hx, Bool.not_true, Bool.false_or] at ho
      exact opsE_mono (fun _ h => h) hsig (fun _ h => h) _ ho

/-- The bodies of the functions of an input that `genericB` accepts type check generically, where its interpretations declare
the types of their lambdas. -/
theorem genericB_ok {R : InputRead} (h : genericB R = true) (hS : R.SigsFit) (hI : InterpsWf R.program) :
    GenericBodies R.program ∧ closedTC R.program = true :=
  have ⟨⟨S, _, hG⟩, hc⟩ := genericB_with h hS hI
  ⟨⟨S, hG⟩, hc⟩

theorem genericB_interps (R : InputRead) (is : List Interpretation) :
    genericB { R with interps := is } = genericB R := rfl

/-- Whether the uninterpreted functions that the input declares have results of declared types, which mention
only their type parameters and uninterpreted sorts, and the instances `U` of uninterpreted functions, with the types of their
parameters and results, are of the types that it declares. -/
def sigsDeclB (R : InputRead) (U : List (Id × List Ty × List Ty × Ty)) : Bool :=
  (R.unintTys.all fun u => tpFree R.program (R.declSig u.1).1 (erase (R.declSig u.1).2.2) &&
    declared_type R.sorts (erase (R.declSig u.1).2.2)) &&
    U.all fun (f, us, ts, u) =>
      decide ((R.declSig f).1.length = us.length) &&
        ebeqs (erase_all ts) (erase_all ((R.declSig f).2.1.map
          (esubst fun x => ((R.declSig f).1.zip us).lookup x))) &&
        ebeq (erase u) (erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x)
          (R.declSig f).2.2))

/-- The input with interpretations of the instances `U` fits its declarations where `sigsDeclB` holds. -/
theorem sigsDeclB_ok {R : InputRead} {U : List (Id × List Ty × List Ty × Ty)} (h : sigsDeclB R U = true)
    {is : List Interpretation}
    (hU : ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ is →
      ∃ ts u, (f, us, ts, u) ∈ U ∧ erase_all pts = erase_all ts ∧ erase r = erase u) :
    InputRead.SigsFit { R with interps := is } := by
  simp only [sigsDeclB, Bool.and_eq_true, List.all_eq_true] at h
  have hu : ∀ f, (tpFree R.program (R.declSig f).1 (erase (R.declSig f).2.2) &&
      declared_type R.sorts (erase (R.declSig f).2.2)) = true := fun f => by
    by_cases hf : R.unintTys.any (·.1 == f) = true
    · obtain ⟨u, hu, he⟩ := List.any_eq_true.1 hf
      have := h.1 u hu
      rwa [eq_of_beq he, ← Bool.and_eq_true] at this
    · have : R.unintTys.find? (·.1 == f) = none := by
        rw [List.find?_eq_none]
        exact fun u hu he => hf (List.any_eq_true.2 ⟨u, hu, he⟩)
      simp [InputRead.declSig, this, erase, tpIn, declared_type]
  simp only [Bool.and_eq_true] at hu
  refine ⟨R.declSig, ⟨fun f => (hu f).1, fun f us qs pts r body hm => ?_⟩, fun _ _ => rfl,
    fun f => (hu f).2⟩
  obtain ⟨ts, u, hm, e1, e2⟩ := hU _ _ _ _ _ _ hm
  have := h.2 _ hm
  simp only [decide_eq_true_eq] at this
  exact ⟨this.1.1, e1.trans (ebeqs_sound this.1.2), e2.trans (ebeq_sound this.2)⟩

/-- The types of the uninterpreted functions: those that the input declares, and, for the others that the
instances `U` are of, those of `X`, such as the types that the checker gives to the functions that it adds. -/
def InputRead.sigWith (R : InputRead) (X : USig) (U : List (Id × List Ty × List Ty × Ty)) : USig := fun f =>
  if R.unintTys.any (·.1 == f) then R.declSig f else if U.any (·.1 == f) then X f else ([], [], .UnitType)

/-- `sigsDeclB`, where the instances `U` may also be of uninterpreted functions that the input doesn't declare,
at the types of `X`, which mention only their type parameters and whose results are of declared types. -/
def sigsDeclX (R : InputRead) (X : USig) (U : List (Id × List Ty × List Ty × Ty)) : Bool :=
  (R.unintTys.all fun u => tpFree R.program (R.declSig u.1).1 (erase (R.declSig u.1).2.2) &&
    declared_type R.sorts (erase (R.declSig u.1).2.2)) &&
    U.all fun (f, us, ts, u) =>
      tpFree R.program (R.sigWith X U f).1 (erase (R.sigWith X U f).2.2) &&
        declared_type R.sorts (erase (R.sigWith X U f).2.2) &&
        decide ((R.sigWith X U f).1.length = us.length) &&
        ebeqs (erase_all ts) (erase_all ((R.sigWith X U f).2.1.map
          (esubst fun x => ((R.sigWith X U f).1.zip us).lookup x))) &&
        ebeq (erase u) (erase (esubst (fun x => ((R.sigWith X U f).1.zip us).lookup x)
          (R.sigWith X U f).2.2))

/-- The input with interpretations of the instances `U` fits its declarations where `sigsDeclX` holds. -/
theorem sigsDeclX_ok {R : InputRead} {X : USig} {U : List (Id × List Ty × List Ty × Ty)}
    (h : sigsDeclX R X U = true) {is : List Interpretation}
    (hU : ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ is →
      ∃ ts u, (f, us, ts, u) ∈ U ∧ erase_all pts = erase_all ts ∧ erase r = erase u) :
    InputRead.SigsFit { R with interps := is } := by
  simp only [sigsDeclX, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hu : ∀ f, tpFree R.program (R.sigWith X U f).1 (erase (R.sigWith X U f).2.2) = true ∧
      declared_type R.sorts (erase (R.sigWith X U f).2.2) = true := fun f => by
    by_cases hf : R.unintTys.any (·.1 == f) = true
    · obtain ⟨u, hu, he⟩ := List.any_eq_true.1 hf
      have := h.1 u hu
      rw [eq_of_beq he] at this
      simp only [InputRead.sigWith, hf, ite_true]
      exact this
    · by_cases hg : U.any (·.1 == f) = true
      · obtain ⟨⟨g, us, ts, u⟩, hm, he⟩ := List.any_eq_true.1 hg
        have := h.2 _ hm
        rw [eq_of_beq he] at this
        exact ⟨this.1.1.1.1, this.1.1.1.2⟩
      · simp only [InputRead.sigWith, hf, hg, Bool.false_eq_true, ite_false]
        simp [erase, tpIn, declared_type]
  refine ⟨R.sigWith X U, ⟨fun f => (hu f).1, fun f us qs pts r body hm => ?_⟩,
    fun f hf => by show (if _ then _ else _) = _; exact ite_eq_left_of_eq_true _ _ (eq_true hf), fun f => (hu f).2⟩
  obtain ⟨ts, u, hm, e1, e2⟩ := hU _ _ _ _ _ _ hm
  have := h.2 _ hm
  exact ⟨this.1.1.2, e1.trans (ebeqs_sound this.1.2), e2.trans (ebeq_sound this.2)⟩

/-- `InputRead.SigsFit` with the interpretations `is`, where the input declares them all. -/
def sigsFitB (R : InputRead) (is : List Interpretation) : Bool :=
  sigsDeclB R (is.map fun | .Interpretation f us _ pts r _ => (f, us, pts, r))

theorem sigsFitB_ok {R : InputRead} {is : List Interpretation} (h : sigsFitB R is = true) :
    InputRead.SigsFit { R with interps := is } :=
  sigsDeclB_ok h fun _ _ _ _ _ _ hm => ⟨_, _, List.mem_map.2 ⟨_, hm, rfl⟩, rfl, rfl⟩

end Inox.Joined
