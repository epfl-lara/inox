/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Witnesses

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality}

/-! ## Universal quantifiers that hold -/

/-- Whether a witness of the type `T'` is of the type `T`. -/
def witTyEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | _, _ => false

theorem tup_hasV {D : List Data} {Ts : List Ty} (hT : ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType)
    (hf : (findTuple D (trTs D Ts)).isSome) {vs : List Value}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : HasV D (.TupleV vs) (.TupleType Ts) := by
  simp only [HasV, FragTy]
  have hF : ∀ {Us : List Ty}, (∀ U ∈ Us, U = .IntegerType ∨ U = .BooleanType) → FragTys D Us := by
    intro Us hU
    induction Us with
    | nil => trivial
    | cons U Us ih =>
      rcases hU U (by simp) with rfl | rfl <;>
        exact ⟨trivial, ih fun V hV => hU V (List.mem_cons_of_mem _ hV)⟩
  refine ⟨⟨hF hT, hf⟩, ?_⟩
  clear hF hf
  induction h with
  | nil => trivial
  | @cons v U vs Us h1 _ ih =>
    refine ⟨?_, ih fun V hV => hT V (List.mem_cons_of_mem _ hV)⟩
    rcases hT U (by simp) with rfl | rfl <;> cases v <;> simp_all [WitV.WitV0, HasV]

theorem witTyEq_eq {T' T : Ty} (h : witTyEq T' T = true) :
    T' = T ∧ (T = .IntegerType ∨ T = .BooleanType) := by
  unfold witTyEq at h
  split at h <;> simp_all

/-- A variable of the query of the type `T` witnesses a parameter of the type `T'` of tuples of
integers or Booleans, which Logos has a datatype of. -/
def witTupOk (D : List Data) : Ty → Ty → Bool
  | .TupleType Ts', .TupleType Ts => Ts'.length == Ts.length &&
      (Ts'.zip Ts).all (fun p => witTyEq p.1 p.2) &&
      Ts.all (fun T => T matches .IntegerType || T matches .BooleanType) &&
      (findTuple D (trTs D Ts)).isSome
  | _, _ => false

theorem witTupOk_spec {D : List Data} {T' T : Ty} (h : witTupOk D T' T = true) :
    T' = T ∧ ∃ Ts, T = .TupleType Ts ∧
      (∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType) ∧ (findTuple D (trTs D Ts)).isSome := by
  unfold witTupOk at h
  split at h
  · next Ts' Ts =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, h1⟩, h2⟩, h3⟩ := h
    have h1 : Ts' = Ts := Inox.Lowered.list_eq_of_all (fun _ _ h => (witTyEq_eq h).1) hl h1
    subst h1
    refine ⟨rfl, Ts', rfl, fun U hU => ?_, h3⟩
    have := h2 U hU
    cases U <;> simp_all
  · cases h


/-- `Γ` where the variables `ys` of the query, which a quantifier of the query binds, are
shadowed. -/
def shadow (Γ : Id → Option (Expr × LK)) (ys : List Id) : Id → Option (Expr × LK) := fun z =>
  match Γ z with
  | some (.Variable y, k) => if y ∈ ys then none else some (.Variable y, k)
  | some (.IntegerLiteral i, k) => some (.IntegerLiteral i, k)
  | _ => none

/-- The name and the type of a parameter. -/
def pparam : Param → Id × Ty
  | .Param x T => (x, T)

/-- The kind of the values of a parameter of a universal quantifier that a variable of the query
may stand for: the integers, the Booleans, or a sort without type arguments. -/
def uwitKind : Ty → Option LK
  | .ADTType s [] => some (.data s)
  | T => witKind T

/-- The kind of the values of a parameter of the type `T` of a universal quantifier of the input
that a variable of the query may stand for: those of `uwitKind`, or the wrappers that `W` gives
of a type parameter. -/
def pwitKind (W : Id → Option (Id × Id)) : Ty → Option LK
  | .TypeParameter a => (W a).map fun (c, _) => .wrap c
  | .ADTType s (_ :: _) => some (.data s)
  | T => uwitKind T

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T` of a
universal quantifier, where it may stand for it, with its kind. -/
def uwitVar (W : Id → Option (Id × Id)) (ω : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Id × LK) :=
  match ω.lookup x, pwitKind W T with
  | some y, some k => some (y, k)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a universal quantifier: each is the variable of the query
that stands for it, or isn't lowered. -/
def uwctx (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id)) (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (uwctx Γ W ω ps) x ((uwitVar W ω x T).map fun (y, k) => (.Variable y, k))

/-- Whether a variable of the query of the type `T'` may stand for a parameter of the type
parameter `T`: `T'` is the datatype that `W` gives of its wrappers. -/
def wrapTyOk (W : Id → Option (Id × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .TypeParameter a => match W a with
    | some (_, s) => s == s'
    | none => false
  | _, _ => false

/-- The integer that a value of a wrapper wraps. -/
def unwrapV : Value → Value
  | .ADTV _ _ [v] => v
  | v => v

/-- Whether a variable of the query of the sort `T'` may stand for a parameter of the sort `T`:
`M` matches them. -/
def dataTyOk (M : List (Id × List Ty × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .ADTType s Ts =>
    M.any fun (a, Us, b) => a == s && tyEq 100 (.ADTType s Ts) (.ADTType a Us) && b == s'
  | _, _ => false

/-- Whether a type that is looked up is that of a variable of the query that may stand for a
parameter of the type `T`: the same integers or Booleans, or a sort that `M` matches with it. -/
def tyOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (o : Option Ty) (T : Ty) :
    Bool :=
  match o with
  | some T' => witTyEq T' T || dataTyOk M T' T || wrapTyOk W T' T
  | none => false

/-- A value of the type `T`, of the integers or the Booleans. -/
def dflt : Ty → Value
  | .IntegerType => .IntV 0
  | _ => .BoolV false

/-- The values of the parameters `ps` of a quantifier of the input: the values of the input that
`up` gives of the variables of the query that `ω` matches with them, in `vars`, or defaults. -/
def pick (up : Value → Value) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value
  | [] => []
  | .Param x T :: ps =>
    (match uwitVar W ω x T with
      | some (y, k) => match lookup_var vars y with
        | .Ok v => if k matches .wrap _ then unwrapV v else up v
        | _ => dflt T
      | none => dflt T) :: pick up W ω vars ps

/-- Whether the parameter `p` of a quantifier of the input is of the integers, the Booleans or a
sort, and matched with a variable of `tps` that may stand for it, which a parameter of a sort
must be. -/
def pickOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) (p : Param) : Bool :=
  (pwitKind W (pparam p).2).isSome && match uwitVar W ω (pparam p).1 (pparam p).2 with
    | some (y, _) => tyOk M W (tps.lookup y) (pparam p).2
    | none => (witKind (pparam p).2).isSome

/-- The integer that `e` is where the variable `y` is `i`: a literal, or `y`. -/
def gTerm (y : Id) (i : Int) : Expr → Option Int
  | .Variable z => if z = y then some i else none
  | .IntegerLiteral n => some n
  | _ => none

/-- The Boolean that `e` is where the variable `y` is the integer `i`, where it is a literal or a
comparison of literals and `y`: what a refinement of the integers of a domain may be that
evaluates wherever its variable has a value. -/
def gPred (y : Id) (i : Int) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .LessThan a b => do pure (decide ((← gTerm y i a) < (← gTerm y i b)))
  | .GreaterThan a b => do pure (decide ((← gTerm y i b) < (← gTerm y i a)))
  | .LessEquals a b => do pure (decide ((← gTerm y i a) ≤ (← gTerm y i b)))
  | .GreaterEquals a b => do pure (decide ((← gTerm y i b) ≤ (← gTerm y i a)))
  | _ => none

theorem gTerm_isSome {y : Id} {i j : Int} (e : Expr) :
    (gTerm y i e).isSome = (gTerm y j e).isSome := by
  unfold gTerm
  split
  · next z => by_cases hz : z = y <;> simp [hz]
  · rfl
  · rfl

theorem gPred_some {y : Id} {i j : Int} (e : Expr) (h : (gPred y i e).isSome = true) :
    (gPred y j e).isSome = true := by
  unfold gPred at h ⊢
  split
  · rfl
  all_goals try (simp at h; done)
  all_goals
    rename_i a b
    have ha := gTerm_isSome (y := y) (i := i) (j := j) a
    have hb := gTerm_isSome (y := y) (i := i) (j := j) b
    cases h1 : gTerm y i a <;> cases h2 : gTerm y i b <;> simp [h1, h2] at h ha hb <;>
      cases h3 : gTerm y j a <;> cases h4 : gTerm y j b <;> simp_all

theorem gTerm_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {y : Id}
    {i : Int} (e : Expr) {u : Int} (h : gTerm y i e = some u) :
    feval G O P fuel (env_bind E y (.IntV i)) e = .Ok (.IntV u) := by
  unfold gTerm at h
  split at h
  · next z =>
    by_cases hz : z = y
    · subst hz
      simp only [if_true, Option.some.injEq] at h
      subst h
      cases E; simp [feval, env_bind, env_vars, lookup_var]
    · simp [hz] at h
  · cases h; simp only [feval]
  · cases h

theorem gPred_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {y : Id}
    {i : Int} (e : Expr) {c : Bool} (h : gPred y i e = some c) :
    feval G O P fuel (env_bind E y (.IntV i)) e = .Ok (.BoolV c) := by
  unfold gPred at h
  split at h
  · cases h; simp only [feval]
  all_goals try (cases h; done)
  all_goals
    rename_i a b
    cases ha : gTerm y i a <;> cases hb : gTerm y i b <;> simp [ha, hb] at h
    subst h
    simp only [feval, gTerm_eval a ha, gTerm_eval b hb, arith_lt, arith_le]
  all_goals (congr 2; simp only [← decide_not, Int.not_lt])

/-- The refinements of the integers that `T` is, innermost first, if it is one, with their
variables. -/
def refChain : Ty → Option (List (Id × Expr))
  | .IntegerType => some []
  | .RefinementType y U p => (refChain U).map (· ++ [(y, p)])
  | _ => none

/-- The refinements of `refChain`, of the parameter `x`, as `Inox` states them: their
conjunction. -/
def refGuard (x : Id) (ys : List (Id × Expr)) : Expr :=
  match ys.map fun (y, p) => Expr.Let y (.Variable x) p with
  | [g] => g
  | gs => .And gs

/-- An integer that the refinements of `refChain` hold of has their type. -/
theorem refChain_has {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {i : Int} :
    ∀ (T : Ty) {ys : List (Id × Expr)}, refChain T = some ys →
      (∀ y p, (y, p) ∈ ys → gPred y i p = some true) →
      O.has_type P env (.IntV i) T = true
  | .IntegerType, _, _, _ => by rw [hO.has_type]
  | .RefinementType y U p, ys, h, hp => by
    simp only [refChain, Option.map_eq_some_iff] at h
    obtain ⟨zs, hz, rfl⟩ := h
    rw [hO.has_type]
    simp only [Bool.and_eq_true]
    refine ⟨refChain_has hO U hz fun z q hq => hp z q (by simp [hq]), ?_⟩
    rw [hO.holds]
    simp only [decide_eq_true_eq]
    refine ⟨0, ?_⟩
    rw [← Inox.FMono.feval_none hO, gPred_eval p (hp y p (by simp))]
  | .BooleanType, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _ | .RealType, _, h, _
  | .StringType, _, h, _ | .BVType _ _, _, h, _ | .FPType _ _, _, h, _
  | .RoundingModeType, _, h, _ | .TypeParameter _, _, h, _ | .TupleType _, _, h, _
  | .SetType _, _, h, _ | .BagType _, _, h, _ | .MapType _ _, _, h, _
  | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .PropType, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [refChain] at h

theorem refGuards_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {x : Id}
    {i : Int} (hx : lookup_var (env_vars E) x = .Ok (.IntV i)) :
    ∀ (ys : List (Id × Expr)), (∀ y p, (y, p) ∈ ys → (gPred y 0 p).isSome = true) →
      ∃ c, feval_and G O P fuel E (ys.map fun (y, p) => Expr.Let y (.Variable x) p) =
        .Ok (.BoolV c) ∧ (c = true → ∀ y p, (y, p) ∈ ys → gPred y i p = some true)
  | [], _ => ⟨true, by rw [List.map_nil, feval_and], fun _ _ _ h => by simp at h⟩
  | (y, p) :: ys, hs => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (gPred_some (j := i) p (hs y p (by simp)))
    have hl : feval G O P fuel E (.Let y (.Variable x) p) = .Ok (.BoolV d) := by
      simp [feval, hx, gPred_eval p hd]
    obtain ⟨c, hc, hci⟩ := refGuards_eval (G := G) (O := O) (P := P) (fuel := fuel) hx ys
      fun z q hq => hs z q (by simp [hq])
    cases d with
    | false =>
      refine ⟨false, ?_, fun h => by cases h⟩
      simp only [List.map_cons]
      rw [feval_and]
      simp [feval_bool, hl]
    | true =>
      refine ⟨c, ?_, fun h z q hq => ?_⟩
      · simp only [List.map_cons]
        rw [feval_and]
        simp [feval_bool, hl, hc]
      · simp only [List.mem_cons, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩ | hq
        · exact hd
        · exact hci h z q hq

theorem refGuard_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {x : Id}
    {i : Int} (hx : lookup_var (env_vars E) x = .Ok (.IntV i)) (ys : List (Id × Expr))
    (hs : ∀ y p, (y, p) ∈ ys → (gPred y 0 p).isSome = true) :
    ∃ c, feval G O P fuel E (refGuard x ys) = .Ok (.BoolV c) ∧
      (c = true → ∀ y p, (y, p) ∈ ys → gPred y i p = some true) := by
  obtain ⟨c, hc, hci⟩ := refGuards_eval (G := G) (O := O) (P := P) (fuel := fuel) hx ys hs
  unfold refGuard
  split
  · next g hg =>
    match ys, hg with
    | [(y, p)], hg =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hg
      subst hg
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (gPred_some (j := i) p (hs y p (by simp)))
      have hl : feval G O P fuel E (.Let y (.Variable x) p) = .Ok (.BoolV d) := by
        simp [feval, hx, gPred_eval p hd]
      refine ⟨d, hl, fun h z q hq => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      subst h; exact hd
  · exact ⟨c, by simp only [feval]; exact hc, hci⟩


/-- Whether the parameter `x` of the type `T` of a quantifier of the input is of refinements of
the integers of `gPred`, whose conjunction is lowered to `g'`, as Inox guards the body of the
source of the quantifier by the refinements of its domain. -/
def refGuardOk (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) (g' : Expr) : Bool :=
  match refChain T with
  | some ys => !ys.isEmpty && ys.all (fun (y, p) => (gPred y 0 p).isSome) &&
      lowersCheck S 1000 Γ (refGuard x ys) g' .any
  | none => false

/-- Whether `e`, where it holds, is lowered to `b'`, which then holds, where the variables `tps`
of the query, which its quantifiers bind, are the parameters of the quantifiers of `e` that `ω`
matches with them. A quantifier of one parameter may also be lowered to `(=> true b')`, where
`b'` is its body at a variable of `tps`, as Inox lowers a quantifier to its instance at a
skolem, and a call of a function without type arguments to what its body is lowered to. A
quantifier over refinements of the integers may be lowered to a quantifier over the integers
whose body holds where the refinements do (`refGuardOk`), as Inox guards the source of an axiom
by the refinements of its domain. -/
def trueCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .any ||
    (match e, b' with
      | .Forall [.Param x _] _, .Implies (.BooleanLiteral true) b'' =>
        tps.any fun (k, _) => trueCheck S M ((x, k) :: ω) tps n Γ e b''
      | .FunctionInvocation f [] es, b' => match S.inl f with
        | some (ps, body) => S.tenv.isEmpty && ps.length == es.length &&
          trueCheck S M ω tps n (inlineCtx Γ ps es) body b'
        | none => false
      | .Forall [.Param x T] body, .Implies g' b'' => tps.any fun (k, _) =>
        pickOk M S.wraps ((x, k) :: ω) tps (.Param x .IntegerType) &&
          refGuardOk S (uwctx Γ S.wraps ((x, k) :: ω) [.Param x .IntegerType]) x T g' &&
          trueCheck S M ((x, k) :: ω) tps n (uwctx Γ S.wraps ((x, k) :: ω) [.Param x .IntegerType])
            body b''
      | _, _ => false) ||
    match e, b' with
    | .Forall ps body, b' =>
      ps.all (pickOk M S.wraps ω tps) && trueCheck S M ω tps n (uwctx Γ S.wraps ω ps) body b'
    | .Implies p q, .Or [na, b''] =>
      lowersCheck S 1000 Γ (.Not p) na .any && trueCheck S M ω tps n Γ q b''
    | .Or [a, q], .Or [a', b''] =>
      lowersCheck S 1000 Γ a a' .any && trueCheck S M ω tps n Γ q b''
    | _, _ => false

open Classical in
theorem forall_true {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr}
    (h : feval G O P fuel env (.Forall ps body) = .Ok (.BoolV true)) :
    ∀ vs, O.params_have_types P env vs ps = true →
      finstance G O P fuel env ps vs body = .Ok (.BoolV true) := by
  simp only [feval] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next hx =>
        intro vs hvs
        have := of_decide_eq_true hx vs
        simp only [hvs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
        exact this
      · cases h

open Classical in
theorem forall_of_all {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr}
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      finstance G O P fuel env ps vs body = .Ok (.BoolV true)) :
    feval G O P fuel env (.Forall ps body) = .Ok (.BoolV true) := by
  simp only [feval]
  split
  · next hx =>
    obtain ⟨vs, hvs⟩ := of_decide_eq_true hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    rw [h vs hvs.1] at hvs
    cases hvs.2
  · split
    · next hx =>
      obtain ⟨vs, hvs⟩ := of_decide_eq_true hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
      rw [h vs hvs.1] at hvs
      cases hvs.2
    · split
      · rfl
      · next hx =>
        exfalso
        apply hx
        apply decide_eq_true
        intro vs
        cases hp : O.params_have_types P env vs ps
        · rfl
        · simp [h vs hp]

theorem witV0_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.has_type Q E v T = true := by
  rw [hO.has_type]
  unfold WitV.WitV0 at h
  split at h <;> simp_all

theorem witV_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := by
  rw [hO.has_type]
  unfold WitV at h
  split at h
  · rfl
  · rfl
  · next vs Ts =>
    simp only
    induction h with
    | nil => rw [hO.have_types]
    | cons h1 _ ih =>
      rw [hO.have_types]
      simp only [Bool.and_eq_true]
      exact ⟨witV0_has hO h1, ih⟩
  · cases h

theorem has_witV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (witKind T).isSome = true) : WitV v T := by
  rw [hO.has_type] at h
  cases T <;> simp [witKind] at hk <;> cases v <;> simp_all [WitV]

theorem dflt_witV {T : Ty} (hk : (witKind T).isSome = true) : WitV (dflt T) T := by
  cases T <;> simp [witKind] at hk <;> simp [dflt, WitV]

/-- The default values of the components of a tuple that witnesses a parameter. -/
def dfltT : Ty → Value
  | .TupleType Ts => .TupleV (Ts.map dflt)
  | T => dflt T

theorem tup_dflt {Ts : List Ty} (hT : ∀ U ∈ Ts, U = .IntegerType ∨ U = .BooleanType) :
    List.Forall₂ WitV.WitV0 (Ts.map dflt) Ts := by
  induction Ts with
  | nil => exact .nil
  | cons U Us ih =>
    refine .cons ?_ (ih fun V hV => hT V (List.mem_cons_of_mem _ hV))
    rcases hT U (by simp) with rfl | rfl <;> simp [dflt, WitV.WitV0]

/-- A value of the type `T` of a variable of the query that a universal quantifier binds: of the
integers or the Booleans, or of a sort without type arguments that the program `Q` types it of. -/
def UWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ ∃ s', T = .ADTType s' [] ∧ ∃ E, O.has_type Q E v T = true

/-- The values of the input that `up` gives of values of the query: primitive values are
themselves, and a value of a sort of the program `P` of the query that `M` matches with a sort of
the input is lowered from one of that sort, of its kind. -/
structure UpOk (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (up : Value → Value) (M : List (Id × List Ty × Id)) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  data : ∀ v' s Ts s' E E', (s, Ts, s') ∈ M → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    O.has_type Ps E (up v') (.ADTType s Ts) = true ∧ VR S.ctors C (up v') v' ∧
      Has S.kinds Cd (fieldKindOfTy (.ADTType s Ts)) (up v')
  /-- a value of the query of the datatype of the wrappers of a type parameter wraps an
  integer -/
  wrap : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
    ∃ i, v' = .ADTV c [] [.IntV i]

/-- The values `vs` of the parameters `ps` are of the kinds of the variables of the query that
stand for them, in `vars`, and lowered to their values. -/
def UOk (K : Id → Option Id) (C : Codes) (T : Id → Option (Id × List Ty × List LK))
    (Cd : Id → Value → Prop) (W : Id → Option (Id × Id)) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value → Prop
  | .Param x U :: ps, v :: vs => (∀ y k, uwitVar W ω x U = some (y, k) → Has T Cd k v ∧
      ∃ v', VK K C k v v' ∧ lookup_var vars y = .Ok v') ∧ UOk K C T Cd W ω vars ps vs
  | _, _ => True

theorem pick_spec {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hU : UpOk O Ps Q S C Cd up M) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] → ps.all (pickOk M S.wraps ω tps) = true →
      O.params_have_types Ps E (pick up S.wraps ω vars ps) ps = true ∧
        UOk S.ctors C S.kinds Cd S.wraps ω vars ps (pick up S.wraps ω vars ps)
  | [], E, _, _ => by
    rw [hO.params_have_types]
    exact ⟨rfl, by simp [pick, UOk]⟩
  | .Param x T :: ps, E, hty, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    simp only [pickOk, pparam, Bool.and_eq_true] at hp
    obtain ⟨-, hw⟩ := hp
    -- the value of the parameter, of its type, and what it stands for
    have hhead : ∃ v, pick up S.wraps ω vars (.Param x T :: ps) = v :: pick up S.wraps ω vars ps ∧
        O.has_type Ps E v T = true ∧ ∀ y k, uwitVar S.wraps ω x T = some (y, k) →
          Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' ∧ lookup_var vars y = .Ok v' := by
      cases hv : uwitVar S.wraps ω x T with
      | none =>
        rw [hv] at hw
        exact ⟨dflt T, by simp [pick, hv], witV_has hO (dflt_witV hw), fun _ _ h => by cases h⟩
      | some yk =>
        obtain ⟨y, k⟩ := yk
        rw [hv] at hw
        have hvx := hv
        unfold uwitVar at hvx
        split at hvx
        · next y1 k1 hy1 hk1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hvx
          obtain ⟨rfl, rfl⟩ := hvx
          cases heq : tps.lookup y1 with
          | none => simp [tyOk, heq] at hw
          | some T' =>
          simp only [tyOk, heq, Bool.or_eq_true] at hw
          rcases hw with (hw | hw) | hw
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hw
            obtain ⟨v, hl, hwv⟩ := htps y1 T' heq (by rcases hT with rfl | rfl <;> rfl)
            have hwv' : WitV v T' := by
              rcases hwv with hwv | ⟨s', he, _⟩
              · exact hwv
              · rcases hT with rfl | rfl <;> cases he
            have hp : IsPrim v = true := by
              rcases hT with rfl | rfl <;> cases v <;> simp [WitV] at hwv' <;> rfl
            have hk : k1 = .int ∨ k1 = .prim := by
              rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;>
                simp [← hk1]
            refine ⟨v, ?_, witV_has hO hwv', fun y' k' h => ?_⟩
            · rcases hk with rfl | rfl <;> simp [pick, hv, hl, hU.prim v hp]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rcases hT with rfl | rfl <;> simp [pwitKind, uwitKind, witKind] at hk1 <;> subst hk1 <;>
              cases v <;> simp [WitV] at hwv'
            · exact ⟨.int _, _, vk_of_vr rfl (.prim rfl), hl⟩
            · exact ⟨.prim rfl, _, vk_of_vr rfl (.prim rfl), hl⟩
          · unfold dataTyOk at hw
            split at hw
            · next s' s Ts =>
              obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s' []) heq (by simp [uwitKind])
              rcases hwv with hwv | ⟨s'', he, E', ht⟩
              · cases v <;> simp [WitV] at hwv
              cases he
              have hm : (s, Ts, s') ∈ M := by
                simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
                obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := hw
                have := Inox.Lowered.tyEq_eq _ _ _ he
                simp only [Ty.ADTType.injEq] at this
                obtain ⟨-, rfl⟩ := this
                exact hm
              obtain ⟨a, b, c⟩ := hU.data v s Ts s' E E' hm hty ht
              have hk : k1 = fieldKindOfTy (.ADTType s Ts) := by
                cases Ts <;> simp [pwitKind, uwitKind, fieldKindOfTy] at hk1 ⊢ <;> exact hk1.symm
              subst hk
              have hnw : ¬ (fieldKindOfTy (.ADTType s Ts) matches .wrap _) := by
                cases Ts <;> simp [fieldKindOfTy]
              refine ⟨up v, by simp [pick, hv, hl, hnw], a, fun y' k' h => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, v, vk_of_vr (fieldKindOfTy_plain _) b, hl⟩
            · cases hw
          · unfold wrapTyOk at hw
            split at hw
            · next s' a =>
              cases hW : S.wraps a with
              | none => simp [hW] at hw
              | some cs =>
                obtain ⟨c, s0⟩ := cs
                simp only [hW, beq_iff_eq] at hw
                subst hw
                simp only [pwitKind, hW, Option.map_some, Option.some.injEq] at hk1
                subst hk1
                obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s0 []) heq (by simp [uwitKind])
                rcases hwv with hwv | ⟨s'', he, E', ht⟩
                · cases v <;> simp [WitV] at hwv
                cases he
                obtain ⟨i, rfl⟩ := hU.wrap _ a c s0 E' hW ht
                refine ⟨.IntV i, by simp [pick, hv, hl, unwrapV], ?_, fun y' k' h => ?_⟩
                · rw [hO.has_type]
                  simp [hty, lookup_type]
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.wrap i, _, ⟨i, [], rfl, rfl⟩, hl⟩
            · cases hw
        · cases hvx
    obtain ⟨v, hpick, hv, hl⟩ := hhead
    obtain ⟨ih1, ih2⟩ := pick_spec (E := env_bind E x v) hO hU htps
      (by cases E; simpa [env_bind, env_types] using hty) hr
    rw [hpick]
    refine ⟨?_, hl, ih2⟩
    rw [hO.params_have_types]
    simp only [Bool.and_eq_true]
    exact ⟨hv, ih1⟩

theorem envOk_uwctx {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {W : Id → Option (Id × Id)} {ω : List (Id × Id)} {env' : Env} {tys : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding},
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' →
    bind_all (param_ids ps) vs = .Ok bs → UOk K C T Cd W ω (env_vars env') ps vs →
    EnvOk G O P K C T Cd B (uwctx Γ W ω ps) (.Env tys (append_env bs vars)) env'
  | [], vs, bs, vars, h, hb, _ => by
    cases vs with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact h
    | cons _ _ => simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param x U :: ps, v :: vs, bs, vars, h, hb, hn => by
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      have ih := envOk_uwctx h hbs' hn.2
      intro z y k hz
      simp only [uwctx, bindCtx] at hz
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true] at hz
        obtain ⟨⟨y0, k0⟩, hw, he⟩ := Option.map_eq_some_iff.mp hz
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hk, v', hvk, hl⟩ := hn.1 y0 _ hw
        exact ⟨v, by simp [env_vars, append_env, lookup_var], hk, v', hvk,
          fun _ _ => by simp only [feval]; exact hl⟩
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

theorem pht_len {O : Oracle} {Q : Program} (hO : O.Sound) :
    ∀ {ps : List Param} {ws : List Value} {E : Env}, O.params_have_types Q E ws ps = true →
      (param_ids ps).length = ws.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, [], _, h => by rw [hO.params_have_types] at h; simp at h
  | .Param _ _ :: _, _ :: _, _, h => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp [param_ids, pht_len hO h.2]

theorem has_uwitV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (uwitKind T).isSome = true) : UWitV O Q v T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => exact .inr ⟨s, rfl, E, h⟩
    | cons _ _ => simp [uwitKind, witKind] at hk
  | _ => exact .inl (has_witV hO h (by simpa [uwitKind] using hk))

theorem tps_spec {O : Oracle} {Q : Program} (hO : O.Sound) (vars : List Binding) :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding} {E : Env},
      O.params_have_types Q E ws ps = true → bind_all (param_ids ps) ws = .Ok bs →
      ∀ y T, (ps.map pparam).lookup y = some T → (uwitKind T).isSome = true →
        ∃ v, lookup_var (append_env bs vars) y = .Ok v ∧ UWitV O Q v T
  | [], _, _, _, _, _, y, T, h, _ => by simp at h
  | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by rw [hO.params_have_types] at h; simp at h
  | .Param x U :: ps, w :: ws, bs, E, h, hb, y, T, hl, hk => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      simp only [Result.Ok.injEq] at hb
      subst hb
      by_cases hyx : y = x
      · subst hyx
        simp only [List.map_cons, pparam, List.lookup, beq_self_eq_true,
          Option.some.injEq] at hl
        subst hl
        exact ⟨w, by simp [append_env, lookup_var], has_uwitV hO h.1 hk⟩
      · have hl' : (ps.map pparam).lookup y = some T := by
          have hne : (y == x) = false := by simp [hyx]
          simp only [List.map_cons, pparam, List.lookup, hne] at hl
          exact hl
        obtain ⟨v, h1, h2⟩ := tps_spec hO vars h.2 hbs' y T hl' hk
        exact ⟨v, by simpa [append_env, lookup_var, hyx] using h1, h2⟩
    · cases hb
    · cases hb

theorem envOk_shadow {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)} {env : Env}
    {tys : List TypeBinding} {vars : List Binding} {ids : List Id} {ws : List Value}
    {bs : List Binding} (h : EnvOk G O P K C T Cd B Γ env (.Env tys vars))
    (hb : bind_all ids ws = .Ok bs) :
    EnvOk G O P K C T Cd B (shadow Γ ids) env (.Env tys (append_env bs vars)) := by
  intro z y k hz
  unfold shadow at hz
  split at hz
  · next y0 k0 hΓz =>
    split at hz
    · cases hz
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [feval, env_vars] at this ⊢
      rw [lookup_bind_not vars hb hy]
      exact this
  · next i k0 hΓz =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
    refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
    have := h4 f hf
    simp only [feval] at this ⊢
    exact this
  · cases hz

/-- Where `e` holds, what `trueCheck` lowers it to holds, where the variables of the query that
its quantifiers bind are of values of their types. -/
theorem true_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hS0 : S.tenv = []) (hNR : S.urefs = [])
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk O Ps P S C Cd up M)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
      trueCheck S M ω tps n Γ e b' = true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true) →
      ∀ f, max (max fuel 0 + 2) B ≤ f → feval G O P f env' b' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, h, _ => by simp [trueCheck] at h
  | n + 1, Γ, env, e, b', fuel, hty, hE, h, he => by
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨_, v', rv, hm⟩ :=
        lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat ((lowers_sound
            _ 1000).1 _ _ _
            _ h)
        B env env' hE fuel (Int.self_le_toNat fuel) _ he
      rw [vr_bool rv] at hm
      exact hm
    · split at h
      · next x T0 body0 b'' =>
        obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
        have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
          (ω := (x, k) :: ω) htps n Γ env _ b'' fuel hty hE hk he
        intro f hf
        simp [feval, feval_bool, e2 f hf]
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨h0, hl⟩, hb⟩ := h
          obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
          simp only [feval] at he
          split at he
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS he
            have hE' : EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' := by
              intro p y k' hp
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
                simp only [feval, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                simp only [feval, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [feval]⟩
              · cases hp
            have hty' : env_types (Env.Env (bind_types tparams [] (env_types env)) bs) = [] := by
              cases tparams <;> rfl
            intro f' hf'
            exact true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
              (ω := ω) htps n _ _ body _ (fuel - 1) hty' hE' hb hbody f' (by omega)
          · cases he
          · cases he
        · cases h
      · next x T body g' b'' _ =>
        obtain ⟨⟨k, T1⟩, -, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hpk, hg⟩, hb⟩ := h
        unfold refGuardOk at hg
        split at hg
        · next ys hys =>
          simp only [Bool.and_eq_true] at hg
          obtain ⟨⟨-, hall⟩, hlow⟩ := hg
          have hall' : ∀ y p, (y, p) ∈ ys → (gPred y 0 p).isSome = true :=
            fun y p hm => List.all_eq_true.mp hall (y, p) hm
          obtain ⟨v, hvd⟩ : ∃ v, pick up S.wraps ((x, k) :: ω) (env_vars env') [.Param x .IntegerType] = [v] :=
            ⟨_, rfl⟩
          obtain ⟨hp0, hn⟩ := pick_spec (E := env) (ω := (x, k) :: ω) hO hU htps hty
            (ps := [.Param x .IntegerType])
            (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hpk)
          rw [hvd] at hp0 hn
          rw [hO.params_have_types] at hp0
          simp only [Bool.and_eq_true] at hp0
          have hv := hp0.1
          rw [hO.has_type] at hv
          obtain ⟨i, rfl⟩ : ∃ i, v = .IntV i := by cases v <;> simp_all
          cases env with
          | Env tys vars =>
          have hbs : bind_all (param_ids [.Param x .IntegerType]) [.IntV i] =
              .Ok [.Binding x (.IntV i)] := by simp [param_ids, bind_all]
          have hE' := envOk_uwctx (ps := [.Param x .IntegerType]) hE hbs hn
          have hx : lookup_var (env_vars (.Env tys (append_env [.Binding x (.IntV i)] vars))) x =
              .Ok (.IntV i) := by simp [env_vars, append_env, lookup_var]
          obtain ⟨c, hc, hci⟩ := refGuard_eval (G := noGraph) (O := O) (P := Ps) (fuel := fuel)
            hx ys hall'
          obtain ⟨_, v', rv, hm⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hlow) B _ env' hE' fuel (Int.self_le_toNat fuel) _ hc
          rw [vr_bool rv] at hm
          cases c with
          | false =>
            intro f hf
            simp [feval, feval_bool, hm f hf]
          | true =>
            have hT : O.has_type Ps (.Env tys vars) (.IntV i) T = true :=
              refChain_has hO T hys (hci rfl)
            have hpT : O.params_have_types Ps (.Env tys vars) [.IntV i] [.Param x T] = true := by
              rw [hO.params_have_types]
              simp only [hT, Bool.true_and]
              rw [hO.params_have_types]
            obtain ⟨hbody, tys', vars', bs, he', hbs', hx'⟩ := finst_ok (forall_true he _ hpT)
            simp only [Env.Env.injEq] at he'
            obtain ⟨rfl, rfl⟩ := he'
            simp only [param_ids, bind_all, Result.Ok.injEq] at hbs'
            subst hbs'
            rw [hx'] at hbody
            have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU
              (ω := (x, k) :: ω) htps n _ _ body b'' fuel (by simpa [env_types] using hty) hE' hb hbody
            intro f hf
            simp [feval, feval_bool, hm f hf, e2 f hf]
        · cases hg
      · cases h
    · split at h
      · next _ ps body =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hall, hr⟩ := h
        obtain ⟨hp, hn⟩ := pick_spec (E := env) hO hU htps hty hall
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok (forall_true he _ hp)
        have hE' := envOk_uwctx (ω := ω) hE hbs hn
        rw [hx] at hb
        exact true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n _ _ body b'
            fuel
          (by simpa [env_types] using hty) hE' hr hb
      · next p q na b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        intro f hf
        simp only [feval] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ hna)
            B env env' hE fuel (Int.self_le_toNat fuel) _ (not_of (Lowered.eval_bool_ok hc))
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [dite_true] at he
            split at he
            · next d hd =>
              cases he
              have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n Γ
                  env q b'' fuel
                  hty hE hq
                (Lowered.eval_bool_ok hd) f hf
              simp only [feval]
              rw [feval_or, feval_or]
              simp [feval_bool, e1 f hf, e2]
            · cases he
            · cases he
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            simp only [feval]
            rw [feval_or]
            simp [feval_bool, e1 f hf]
        · cases he
        · cases he
      · next a q a' b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        intro f hf
        simp only [feval] at he
        rw [feval_or] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ ha)
            B env env' hE fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hc)
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [feval]
            rw [feval_or]
            simp [feval_bool, e1 f hf]
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            rw [feval_or] at he
            split at he
            · next d hd =>
              cases d with
              | true =>
                have e2 := true_sound hO hF hC hG hApp hUn hUnT hInl hRef hMerge hBase hS0 hNR hU htps n
                    Γ env q b'' fuel hty hE hq (Lowered.eval_bool_ok hd) f hf
                simp only [feval]
                rw [feval_or, feval_or]
                simp [feval_bool, e1 f hf, e2]
              | false =>
                simp only [Bool.false_eq_true, dite_false] at he
                rw [feval_or] at he
                cases he
            · cases he
            · cases he
        · cases he
        · cases he
      · cases h

/-- Whether the values of `e` are Booleans: a universal quantifier, or a call of a function
without type arguments that is inlined, whose body is one. -/
def boolShaped (S : LSig) : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .Forall _ _ => true
  | n + 1, .FunctionInvocation f [] es => match S.inl f with
    | some (ps, body) => S.tenv.isEmpty && ps.length == es.length && boolShaped S n body
    | none => false
  | _ + 1, _ => false

theorem forall_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr} {v : Value}
    (h : feval G O P fuel env (.Forall ps body) = .Ok v) : ∃ b, v = .BoolV b := by
  simp only [feval] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h

theorem boolShaped_bool {O : Oracle} {Ps : Program} {S : LSig}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps) :
    ∀ (n : Nat) (env : Env) (e : Expr) (fuel : Int) (v : Value), boolShaped S n e = true →
      feval noGraph O Ps fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, _, _, h, _ => by simp [boolShaped] at h
  | n + 1, env, e, fuel, v, h, he => by
    cases e with
    | Forall _ _ => exact forall_bool he
    | FunctionInvocation f tps es =>
      cases tps with
      | cons => simp [boolShaped] at h
      | nil =>
      simp only [boolShaped] at h
      cases hinl : S.inl f with
      | none => simp [hinl] at h
      | some pb =>
        obtain ⟨ps, body⟩ := pb
        simp only [hinl, Bool.and_eq_true] at h
        obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
        simp only [feval] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, -, hbody⟩ := fcall_inv rfl hFS he
          exact boolShaped_bool hInl n _ body _ v h.2 hbody
        · cases he
        · cases he
    | _ => simp [boolShaped] at h

/-- The variables that are conjuncts of `qs`. -/
def varConjs (qs : List Expr) : List Id := qs.filterMap fun
  | .Variable y => some y
  | _ => none

/-- Whether the constraint `q`, where it holds, is lowered to `q'`, which then holds, through the
`let`s of `Δ`: a variable `x` of `Δ`, bound to `a` where `Γx` lowers the variables, is lowered to
what `trueCheck` lowers `a` to where `x` holds, as where it is a conjunct, and an equality of two
of them, one of which holds, as the variables `K`, which are conjuncts, do, to the equality of
what `trueCheck` lowers them to. -/
def letsCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) :
    Nat → (Id → Option (Expr × LK)) → List (Id × (Id → Option (Expr × LK)) × Expr) →
      List Id → Expr → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, Γ, Δ, K, q, q' =>
    lowersCheck S 1000 Γ q q' .any ||
    match q, q' with
    | .Let x a b, q' =>
      letsCheck S M ω tps n (bindCtx Γ x none) ((x, Γ, a) :: Δ.filter (·.1 != x))
        (K.filter (· != x)) b q'
    | .And qs, .And qs' => qs.length == qs'.length &&
      (qs.zip qs').all fun (a, a') => letsCheck S M ω tps n Γ Δ (K ++ varConjs qs) a a'
    | .Variable x, q' => match Δ.find? (·.1 == x) with
      | some (_, Γx, a) => trueCheck S M ω tps 1000 Γx a q'
      | none => false
    | .Equals (.Variable x) (.Variable y), .Equals a' b' =>
      (K.contains x || K.contains y) && match Δ.find? (·.1 == x), Δ.find? (·.1 == y) with
        | some (_, Γx, ax), some (_, Γy, ay) =>
          boolShaped S 1000 ax && boolShaped S 1000 ay &&
            trueCheck S M ω tps 1000 Γx ax a' && trueCheck S M ω tps 1000 Γy ay b'
        | _, _ => false
    | _, _ => false

/-- The conjuncts of a conjunction. -/
def andArgs : Expr → Option (List Expr)
  | .And qs => some qs
  | _ => none

/-- Whether the constraint `q` of the input is lowered to the expression `q'` of the query where
it holds: as an expression (`lowersCheck`), as the assumption that it holds, `(assume q' true)`,
conjunct by conjunct, or, the negation of an implication, as the conjunction of its premise and
of the negation of its conclusion, or as a conjunction of what expressions that hold where it
does (`conjs`) are lowered to. A disjunction is lowered to a disjunction whose disjuncts before
the last are what those of `q` are lowered to, and whose last is lowered from the last of `q` where
it holds; anything that holds, a call of a function whose body is a quantifier among them, may be
lowered to a quantifier (`trueCheck`). The query may also assume what an expression of `T`, which
holds, is lowered to. -/
def holdsCheck (S : LSig) (Pi : Program) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (T : List Expr) (ω : List (Id × Id)) (X : List Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, q' =>
    lowersCheck S 1000 Γ q q' .any ||
    (andArgs q').any (fun qs' =>
      qs'.all fun a' => (conjs 1000 q).any fun a => holdsCheck S Pi M Γ T ω X n a a') ||
    match q, q' with
    | q, .Assume p (.BooleanLiteral true) => holdsCheck S Pi M Γ T ω X n q p
    | q, .Assume p b' =>
      holdsCheck S Pi M Γ T ω X n q b' && T.any fun e => lowersCheck S 1000 Γ e p .any
    | .And qs, .And qs' =>
      qs.length == qs'.length && (qs.zip qs').all fun (a, a') => holdsCheck S Pi M Γ T ω X n a a'
    | .Or [a], .Or [a'] => holdsCheck S Pi M Γ T ω X n a a'
    | .Or (a :: qs), .Or (a' :: qs') =>
      lowersCheck S 1000 Γ a a' .any && holdsCheck S Pi M Γ T ω X n (.Or qs) (.Or qs')
    | .Not (.Implies a b), .And [a', b'] =>
      holdsCheck S Pi M Γ T ω X n a a' && holdsCheck S Pi M Γ T ω X n (.Not b) b'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S 1000 Γ c c' .any && holdsCheck S Pi M Γ T ω X n a a' &&
        holdsCheck S Pi M Γ T ω X n b b'
    | q, .Forall ps' b' =>
      S.urefs.isEmpty && ps'.all (fun p => (uwitKind (pparam p).2).isSome) &&
        trueCheck S M ω (ps'.map pparam) 1000 (shadow Γ (param_ids ps')) q b'
    | .Not (.Forall ps body), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.Forall ps body)) &&
        falseCheck S Pi ω 1000 Γ (.Forall ps body) b'
    | .Not (.FunctionInvocation f [] es), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.FunctionInvocation f [] es)) && match S.inl f with
        | some (ps, body) =>
          ps.length == es.length && falseCheck S Pi ω 1000 (inlineCtx Γ ps es) body b'
        | none => false
    | .Let x a b, .And [.Equals a1 a2, b'] =>
      (Inox.Simplified.subst x a 1000 b).any (Inox.Lowered.exprEq 1000 · b) &&
        Inox.Lowered.exprEq 1000 a1 a2 &&
        (lowersCheck S 1000 Γ a a1 .int || lowersCheck S 1000 Γ a a1 .prim) &&
        holdsCheck S Pi M Γ T ω X n b b'
    | _, _ => false

/-- The quantifiers of the constraint `q`, and the calls of functions, whose negations
`holdsCheck` may find where `q` holds. -/
def topEx : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .And qs => qs.flatMap (topEx n)
  | n + 1, .Not (.Implies a b) => topEx n a ++ topEx n (.Not b)
  | n + 1, .IfExpr _ a b => topEx n a ++ topEx n b
  | n + 1, .Or qs => qs.flatMap (topEx n)
  | _ + 1, .Not (.Forall ps b) => [.Forall ps b]
  | _ + 1, .Not (.FunctionInvocation f tps es) => [.FunctionInvocation f tps es]
  | _ + 1, _ => []

/-- The quantifiers of the constraints of the input whose negations may hold. -/
def Link.exs (R : InputRead) : List Expr := R.final.flatMap (topEx 1000)

/-- The variables of the query that witness the parameters of those, with their types. -/
def Link.wkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs L.ω)

/-- Whether the variable `y` of the query, which witnesses a parameter of a sort, witnesses one
of a negated quantifier that is a constraint of the input, which then has a witness. -/
def adtWitOk (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.final.any fun
    | .Not (.Forall ps _) => (keysOf L.ω ps).any (·.1 == y)
    | _ => false

/-- Whether the variable `y` of the query is negated in `Qt`. -/
def negated (Qt : List Expr) (y : Id) : Bool :=
  Qt.any fun | .Not (.Variable z) => z == y | _ => false

/-- An expression of the query that no constraint of the input is lowered to, but that values of
the variables of the query make true whatever the values of those of the input: `true`, or a
Boolean variable of the query that is matched with no variable of the input, or its negation,
when the variable isn't also negated, in which case it is false. -/
def litOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) :
    Expr → Bool
  | .BooleanLiteral true => true
  | .Variable y => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) && !negated Qt y &&
    (Γt.lookup y matches some .BooleanType)
  | .Not (.Variable y) => L.pre y == none && (W.lookup y).isNone && Γt.any (·.1 == y) &&
    (Γt.lookup y matches some .BooleanType)
  | _ => false

/-- The variables of the query of the integers that are matched with no variable of the input,
which may be the skolems of quantifiers of the input that hold (`letsCheck`). -/
def skolemVars (L : Link) (Γt : List (Id × Ty)) : List (Id × Ty) :=
  Γt.filter fun (y, T) => L.pre y == none && (T matches .IntegerType)

/-- The expression `e` of the input with the constructors, the fields and the functions that `κ`,
`σ` and `φ` match, `n` deep, and without type arguments. -/
def renameE (κ σ φ : List (Id × Id)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := renameE κ σ φ n
    match e with
    | .IsConstructor a c => .IsConstructor (r a) ((κ.lookup c).getD c)
    | .ADT c _ es => .ADT ((κ.lookup c).getD c) [] (es.map r)
    | .ADTSelector a f => .ADTSelector (r a) ((σ.lookup f).getD f)
    | .FunctionInvocation f _ es => .FunctionInvocation ((φ.lookup f).getD f) [] (es.map r)
    | .IfExpr c a b => .IfExpr (r c) (r a) (r b)
    | .Not a => .Not (r a)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Implies a b => .Implies (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .Let x a b => .Let x (r a) (r b)
    | .Plus a b => .Plus (r a) (r b)
    | .Minus a b => .Minus (r a) (r b)
    | .Times a b => .Times (r a) (r b)
    | .LessThan a b => .LessThan (r a) (r b)
    | .GreaterThan a b => .GreaterThan (r a) (r b)
    | .LessEquals a b => .LessEquals (r a) (r b)
    | .GreaterEquals a b => .GreaterEquals (r a) (r b)
    | e => e

/-- The body of the function of the program of Logos that the function `s` of the query, which
no equation defines, is: that of the function of the input that is matched with it, with the
parameters named after those of `s` and the names that `L` matches (`renameE`). -/
def freeBody (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  match L.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ _ ps b) =>
      if ps.length == s.params.length then
        ((ps.zip s.params).foldlM (m := Option)
          (fun e (x, y, _) => Inox.Simplified.subst x (.Variable y) 1000 e)
          b).map (renameE L.κ L.σ L.φ 1000)
      else none
    | _ => none
  | none => none

/-- The bodies of the functions of the query that no equation defines. -/
def freeBodies (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  (freeSigs r).map fun s => ((freeBody R L s).getD (.BooleanLiteral true))

/-- The refinements of the fields of the constructors of Logos: those of the fields of the
constructors of the input that `κ` and `σ` match with them, at the type arguments of the values
that are lowered to them (`targs`). -/
def Link.refinements (L : Link) (R : InputRead) : List Refinement :=
  R.ctors.flatMap fun
    | .Constructor c s fs => match L.κ.lookup c with
      | some c' =>
        -- the fields at the type arguments of the values lowered to `c'`, whose refinements
        -- may come from the type arguments, as that of `head : A` at `A = {y | y > 0}`
        let tps := match lookup_sort R.sorts s with
          | .Ok (.Sort _ tps _ _) => tps
          | _ => []
        fs.filterMap fun
        | .Param f T => match Inox.Simplified.substTy (tps.zip (L.targs R c')) T with
          | .RefinementType y _ p => (L.σ.lookup f).map fun f' => (c', f', y, p)
          | _ => none
      | none => []

/-- The program of Logos, with the functions that no equation defines lowered from the input,
and the equality of functions of the input. -/
def linkProgram (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  programWithR (dataOf r) (L.refinements R) r.equations
    (freeDefs (freeSigs r) (freeBodies R r L)) R.funEq

/-- The function `f` of the input is lowered to the function `g` of `P`. -/
def funCheck (S : LSig) (fs P : List FunDef) (f g : Id) (ks : List LK) (k : LK) : Bool :=
  match lookup_fun fs f, lookup_fun P g with
  | .Ok (.FunDef f0 tp ps b), .Ok (.FunDef g0 tp' ps' b') =>
    f0 == f && g0 == g && tp'.isEmpty && decide ps'.Nodup &&
      ps.length == ks.length && ps'.length == ks.length &&
      lowersCheck (S.scope f tp) 1000 (paramsCtx ps ps' ks) b b' k
  | _, _ => false

/-- The fields `fs'` are those of `F` of the fields `fs`, position by position. -/
def fieldsOkB (F : Id → Option Id) : List Id → List Id → Bool
  | [], [] => true
  | f :: fs, f' :: fs' => F f == some f' && fieldsOkB F fs fs'
  | _, _ => false

theorem fieldsOk_of {F : Id → Option Id} : ∀ {fs fs' : List Id}, fieldsOkB F fs fs' = true →
    FieldsOk F fs fs'
  | [], [], _ => trivial
  | f :: fs, f' :: fs', h => by
    simp only [fieldsOkB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, fieldsOk_of h.2⟩
  | [], _ :: _, h => by simp [fieldsOkB] at h
  | _ :: _, [], h => by simp [fieldsOkB] at h

/-- The sort `s` of the sorts `ss` has no invariant. -/
def noInv (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort s0 _ none _) => s0 == s
  | _ => false

/-- The constructor `c` of the input is the constructor `c'` of `cs'`, with the fields of `S`
at the same positions, both of sorts without invariants. -/
def ctorCheck (S : LSig) (cs : List Constructor) (ss : List ADTSort) (cs' : List Constructor)
    (ss' : List ADTSort) (c c' : Id) : Bool :=
  match lookup_ctor cs c, lookup_ctor cs' c' with
  | .Ok (.Constructor c0 s fs), .Ok (.Constructor c1 s' fs') =>
    c0 == c && c1 == c' && noInv ss' s' &&
      fieldsOkB S.fields (fieldNames fs) (fieldNames fs')
  | _, _ => false

theorem fieldKinds_of {F : Id → Option (Id × LK)} {K : Param → LK} {s : Id} :
    ∀ {fs : List Param}, fs.all (fieldKindOk F K s) = true → FieldKinds F s fs (fs.map K)
  | [], _ => trivial
  | .Param f T :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨fieldKindOk_eq h.1, fieldKinds_of h.2⟩

theorem fieldKinds_subst {F : Id → Option (Id × LK)} {s : Id} (σ : List (Id × Ty)) :
    ∀ {fs : List Param} {ks : List LK},
      FieldKinds F s (Inox.Simplified.substParams σ fs) ks → FieldKinds F s fs ks
  | [], [], _ => trivial
  | .Param _ _ :: _, _ :: _, h => ⟨h.1, fieldKinds_subst σ h.2⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => h.elim

theorem fieldKinds_instFields {L : Link} {R : InputRead} {F : Id → Option (Id × LK)} {s : Id}
    {fs : List Param} {ks : List LK} (h : FieldKinds F s (L.instFields R s fs) ks) :
    FieldKinds F s fs ks := by
  unfold Link.instFields at h
  split at h
  · exact fieldKinds_subst _ h
  · exact h

theorem ctorOf_of {cs : List Constructor} {ss : List ADTSort} {c s : Id} {fs : List Param}
    {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fs)) (hs : noInv ss s = true) :
    CtorOf c fs (.Program fns cs ss is eqm ft) := by
  unfold noInv at hs
  split at hs
  · next s0 tps eq h =>
    simp only [beq_iff_eq] at hs
    subst hs
    exact ⟨s0, tps, eq, hc, h⟩
  · cases hs

/-- The uninterpreted functions that definitions call and the query calls, without type
parameters, have the functions of no parameters `υ` gives, distinct, which give integers, which
no equation defines and the lowering doesn't call otherwise, and the functions that `ψ` gives,
which `appCheck` checks. -/
def unintsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  decide (L.υ.map Prod.snd).Nodup &&
  L.υ.all fun (f, c) =>
    (R.unintTys.find? (·.1 == f)).any (fun (_, tps, _) => match L.θs.lookup f with
      | none => tps.isEmpty
      | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
    (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
    (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
    L.ψr.all (·.2 != c) &&
    (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType

/-- The link `L` without the variables that the query doesn't have, and without the constructors
and the uninterpreted functions that the check of their own entries refuses, which the input then
doesn't use: a witness names
every constructor and uninterpreted function of the input, which the constraints may not need. -/
def Link.prune (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  { L with
    ρ := L.ρ.filter fun (_, y) => Γt.any (·.1 == y)
    κ := L.κ.filter fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true
    υ := L.υ.filter fun (f, c) =>
      (R.unintTys.find? (·.1 == f)).any (fun (_, tps, _) => match L.θs.lookup f with
        | none => tps.isEmpty
        | some θ => θ.length == tps.length && (L.fieldFnTy R f).isNone) &&
      (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
      (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
      (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType }

/-- The functions of the equations that merge maps, with the functions that their bodies call. -/
def mergesOf (r : TermSteps) : List (Id × Id × Id) :=
  (r.equations.map funOf).filterMap fun fd => match fd with
    | .FunDef g _ _ _ => (Inox.MergeFn.mergeShape fd).map fun (h, c, _) => (g, h, c)

/-- The function `g` of the equations merges maps, with `h` and `c`: its body is
`Inox.MergeFn.mergeBody`, the keys are of a datatype of wrapped integers, `h` is a free function
of a code, a set and two maps to a map of their types, `c` a free function of no parameters of
an integer, and nothing else gives them graphs or bodies. -/
def mergeCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id × Id → Bool
  | (g, h, c) =>
  let D := dataOf r
  (sigsOf r.equations).any (·.name == g) &&
  (match lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) g with
   | .Ok (.FunDef g0 tps ps b) => g0 == g &&
     match Inox.MergeFn.mergeShape (.FunDef g0 tps ps b) with
     | some (h', c', p1, p2, p3, x, .ADTType k []) =>
       h' == h && c' == c && x != p1 && x != p2 && x != p3 && p1 != p2 && p1 != p3 && p2 != p3 &&
       D.all (fun d => d.name != k || d.ctors.all fun cf => cf.2 matches [(_, .IntegerType)]) &&
       (D.flatMap (ctorsOfDataR (L.refinements R))).all (fun
         | .Constructor _ s ps => s != k || ps matches [.Param _ .IntegerType]) &&
       (freeSigs r).any (fun s => s.name == h && match s.params.map Prod.snd, s.ret with
         | [.IntegerType, .SetType (.ADTType k1 []), .MapType (.ADTType k2 []) B1,
             .MapType (.ADTType k3 []) B2], .MapType (.ADTType k4 []) B3 =>
           k1 == k && k2 == k && k3 == k && k4 == k && Inox.Lowered.tyEq 100 B1 B3 &&
             Inox.Lowered.tyEq 100 B2 B3
         | _, _ => false)
     | _ => false
   | _ => false) &&
  (freeSigs r).any (fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType) &&
  h != c && (L.appTy R h).isNone && (L.appTy R c).isNone &&
  L.υ.all (fun p => p.2 != h && p.2 != c) && L.mg.all (·.2.1 != c) &&
  L.φ.all (fun p => p.2 != h && p.2 != c) &&
  (sigsOf r.equations).all (fun s => s.name != h && s.name != c)

/-- The free function `g` of the query is one that constant maps of keys of the type `K` and
values of the type `V` are lowered to calls of: a function of a value of `V` to a map of these
types, of the fragment, that nothing else gives a graph or a body. -/
def constCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Ty × Ty → Bool
  | (g, K, V) =>
  (freeSigs r).any (fun s => s.name == g &&
    (match s.params.map Prod.snd with
      | [V'] => Inox.Lowered.tyEq 100 V' V
      | _ => false) &&
    match s.ret with
    | .MapType K' V' => Inox.Lowered.tyEq 100 K' K && Inox.Lowered.tyEq 100 V' V
    | _ => false) &&
  (kind (dataOf r) (.MapType K V)).isSome && (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.2.1 != g && m.2.2 != g) && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The link that the checks are of: that of the certificate's lowering witness where it has
one, and the one that `pairs` finds otherwise, with the witnesses of the parameters of quantifiers
that the certificate gives (`readWitnesses`) in place of those that `pairs` finds. Any link will do for the theorem
(`no_input_solution`): a wrong one makes the checks fail. -/
def Link.choose (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) : Link :=
  -- the witnesses of the parameters of quantifiers that the certificate gives, before those that
  -- `pairs` finds
  let T := readWitnesses certificate checked
  let F := Link.found R r
  let F := { F with vars := T ++ F.vars.filter fun (x, _) => T.all (·.1 != x) }
  let L := match readLowering certificate checked with
    | some W => Link.prune R r (Link.ofWitness R r W F)
    | none => Link.ofNames R r F
  -- the free functions that Logos reads the constant arrays with
  let cs := (freeSigs r).filterMap fun s =>
    if (constFunNames checked).contains s.name then
      match s.params.map Prod.snd, s.ret with
      | [V], .MapType K _ => some (s.name, K, V)
      | _, _ => none
    else none
  -- the types of the datatypes of the variables of the query that witness parameters of sorts
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let μw := (L.wkeys R).filterMap fun (y, T) => match T, Γt.lookup y with
    | .ADTType s tps, some (.ADTType s' []) =>
      if L.μ.any (fun (U, _) => tyEq 100 U T) then none else some (.ADTType s tps, s')
    | _, _ => none
  -- the witnesses of parameters that are not variables of the query, as where the query leaves
  -- out the negated quantifier, are left out
  let gone := (L.wkeys R).filter fun (y, _) => !Γt.any (·.1 == y)
  let ω := L.ω.filter fun (_, y) => !gone.any (·.1 == y)
  { L with mg := mergesOf r, cs, μ := L.μ ++ μw, ω }

/-- The input is lowered to the program and the query that Logos reads from the certificate:
the equations define every function that the query calls, each expression of the query is what a
constraint is lowered to or one that the solver assumed of its own (`litOk`), the functions that
they call are lowered to those of the program, and each variable of the query is a variable of
the input of its type, matched with no other, or a Boolean. -/
def linkCheckAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  dataLinkCheck R L (linkProgram R r L) M &&
  ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name) ||
      L.cs.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret) &&
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2 || isConvTy p.2) &&
    Qt.all (fun q' => litOk L W Γt Qt q' ||
      R.final.any fun q => holdsCheck S R.sorted M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q' ||
        S.urefs.isEmpty && letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q q') &&
    L.φ.all (fun (f, _) => match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    Γt.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && T matches .IntegerType) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T ||
            convEq D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T
        | none => (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | _ => (T matches .BooleanType))) &&
    L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true) &&
    L.κ.all (fun (c, _) => match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true) &&
    L.κ.all (fun (c, _) => L.κ.all fun (d, _) => !(S.ctors c == S.ctors d) || c == d) &&
    L.σ.all (fun (f, _) => L.σ.all fun (g, _) => !(S.fields f == S.fields g) || f == g) &&
    L.κ.all (fun (c, _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s fs) =>
        (L.instFields R s fs).all (fieldKindOk S.fieldKinds (L.fieldKind R) s)
      | _ => true) &&
    dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ &&
    L.ψ.all (fun (x, g) => appCheck R r L x g) &&
    L.ψr.all (fun (x, g) => rappCheck R r L x g) &&
    unintsCheck R r L &&
    decide (W.map Prod.fst).Nodup &&
    W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y)) &&
    wrapLinkCheck L (linkProgram R r L) &&
    L.φ.all (fun (f, _) => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    L.mg.all (mergeCheck R r L) &&
    L.cs.all (constCheck R r L)

/-- The functions of `φ` whose bodies are lowered without assuming refinements of results of
calls, where those of `rf` are: those that remain where the others are left out, `n` times. -/
def Link.rfreeOf (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let rf := L.rf.filter fun f => match S.rfuns f with
      | some (g, ks, k) => funCheck S.base R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => false
    if rf.length == L.rf.length then rf else Link.rfreeOf R r n { L with rf }
/-- `L` where the lowering assumes the refinements of the results of calls of the uninterpreted
functions of `refsOf`. -/
def Link.withRefs (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let L0 := { L with ur := L.refsOf R, rf := L.φ.map Prod.fst }
  { L0 with rf := Link.rfreeOf R r (L.φ.length + 1) L0 }

theorem withRefs_refinements {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).refinements R = L.refinements R := rfl

theorem withRefs_ctors {R : InputRead} {r : TermSteps} (L : Link) :
    ((L.withRefs R r).sig R).ctors = (L.sig R).ctors := rfl

theorem withRefs_ur {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).ur = (L.withRefs R r).refsOf R := rfl

/-- `linkCheckAt` of the link `L`, or of it where the lowering assumes the refinements of results
of calls (`Link.withRefs`), which universal quantifiers can't be lowered with. -/
def linkCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckAt R r { L with ur := [] } || (!(L.refsOf R).isEmpty && linkCheckAt R r (L.withRefs R r))

end Inox.Joined
