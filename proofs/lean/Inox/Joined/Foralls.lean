/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Witnesses
import Inox.Subst
import Inox.Joined.PropKinds
import Inox.Joined.WitDefs
import Inox.Truth

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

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

/-- The kind of the values of a predicate of `PureExpr` on the integer `y`: `some true` where they
are Booleans, `some false` where they are integers, and `none` where they may be neither. -/
def pureKind (y : Id) : Expr → Option Bool
  | .Variable z => if z == y then some false else none
  | .IntegerLiteral _ => some false
  | .BooleanLiteral _ => some true
  | .Plus a b | .Minus a b =>
    if pureKind y a == some false && pureKind y b == some false then some false else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pureKind y a == some false && pureKind y b == some false then some true else none
  | .Not a => if pureKind y a == some true then some true else none
  | _ => none

/-- The refinements of a chain of refinements of the integers, innermost first. -/
def refChain : Ty → Option (List (Id × Expr))
  | .IntegerType => some []
  | .RefinementType y t p => (refChain t).map (· ++ [(y, p)])
  | _ => none

/-- Whether `e` is the literal `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h; split at h <;> first | rfl | cases h

/-- The conjuncts of a conjunction. -/
def chainAnds : Expr → List Expr
  | .And gs => gs
  | _ => []

/-- What the predicates of the refinements `rs` are lowered to, given the guard `g` of the
quantifier: `g` itself for one refinement, and the conjuncts of `g` otherwise. -/
def chainGuards {α : Type} (rs : List α) (g : Expr) : List Expr :=
  if rs.length = 1 then [g] else chainAnds g

/-- A predicate of `pureKind` on an integer has a value of its kind. -/
theorem pureKind_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {y : Id}
    {i : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV i)) :
    ∀ (e : Expr) (κ : Bool), pureKind y e = some κ → ∃ w, feval G O P fuel env e = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)
  | e, κ, h => by
    cases e with
    | Variable z =>
      simp only [pureKind] at h
      split at h
      · next hz =>
        cases h
        simp only [beq_iff_eq] at hz
        subst hz
        exact ⟨_, by simp only [fevalA, hy], by simp, fun _ => ⟨i, rfl⟩⟩
      · cases h
    | IntegerLiteral n =>
      simp only [pureKind, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], by simp, fun _ => ⟨n, rfl⟩⟩
    | BooleanLiteral b =>
      simp only [pureKind, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], fun _ => ⟨b, rfl⟩, by simp⟩
    | Plus a b | Minus a b =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKind_eval (G := G) (O := O) (P := P) (fuel := fuel) hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKind_eval (G := G) (O := O) (P := P) (fuel := fuel) hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, by simp, fun _ => ⟨_, rfl⟩⟩
      · cases h
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKind_eval (G := G) (O := O) (P := P) (fuel := fuel) hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKind_eval (G := G) (O := O) (P := P) (fuel := fuel) hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Not a =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [beq_iff_eq] at hc
        obtain ⟨wa, ha, ha', -⟩ := pureKind_eval (G := G) (O := O) (P := P) (fuel := fuel) hy a true hc
        obtain ⟨c, rfl⟩ := ha' rfl
        exact ⟨.BoolV (!c), by simp [fevalA, feval_boolA, ha], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | _ => simp [pureKind] at h

/-- Whether `e`, where it holds, is lowered to `b'`, which then holds, where the variables `tps`
of the query, which its quantifiers bind, are the parameters of the quantifiers of `e` that `ω`
matches with them. A quantifier of one parameter may also be lowered to `(=> true b')`, where
`b'` is its body at a variable of `tps`, as Inox lowers a quantifier to its instance at a
skolem, and a call of a function without type arguments to what its body is lowered to. -/
def trueCheck (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => lowersCheck S 1000 Γ e b' .prim ||
    (match e, b' with
      | .Forall [.Param x _] _, .Implies (.BooleanLiteral true) b'' =>
        tps.any fun (k, _) => trueCheck S M ((x, k) :: ω) tps n Γ e b''
      | .FunctionInvocation f [] es, b' => match S.inl f with
        | some (ps, body) => S.tenv.isEmpty && ps.length == es.length &&
          trueCheck S M ω tps n (inlineCtx Γ ps es) body b'
        | none => false
      | _, _ => false) ||
    (match e, b' with
    | .Forall ps body, b' =>
      ps.all (pickOk M S.wraps ω tps) && trueCheck S M ω tps n (uwctx Γ S.wraps ω ps) body b'
    | .Implies p q, .Or [na, b''] =>
      lowersCheck S 1000 Γ (.Not p) na .any && trueCheck S M ω tps n Γ q b''
    | .Or [a, q], .Or [a', b''] =>
      lowersCheck S 1000 Γ a a' .any && trueCheck S M ω tps n Γ q b''
    | _, _ => false) ||
    -- a quantifier over a refinement of the integers, lowered to one over the integers whose
    -- body is guarded by what the predicate of the refinement is lowered to
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, refChain T with
      | some k, some rs => pickOk M S.wraps ω tps (.Param x .IntegerType) && !rs.isEmpty &&
          (chainGuards rs g).length == rs.length &&
          (rs.zip (chainGuards rs g)).all (fun a => pureKind a.1.1 a.1.2 == some true &&
            lowersCheck S 1000 (uwctx Γ S.wraps ((a.1.1, k) :: ω) [.Param a.1.1 .IntegerType])
              a.1.2 a.2 .prim) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x .IntegerType]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over refinements of the integers by `true`, lowered to one over the integers
    -- without a guard
    match e with
    | .Forall [.Param x T] body =>
      match ω.lookup x, refChain T with
      | some _, some rs => pickOk M S.wraps ω tps (.Param x .IntegerType) &&
          rs.all (fun a => isTrueLit a.2) &&
          trueCheck S M ω tps n (uwctx Γ S.wraps ω [.Param x .IntegerType]) body b'
      | _, _ => false
    | _ => false

/-- An integer is of a chain of refinements of the integers where it satisfies each of their
predicates. -/
theorem refChain_has_type {O : Oracle} {Ps : Program} {env : Env} {i : Int} :
    ∀ (T : Ty) (rs : List (Id × Expr)), refChain T = some rs →
      (∀ a ∈ rs, O.Det (.holds Ps (env_bind env a.1 (.IntV i)) a.2) true) →
      O.Det (.has_type Ps env (.IntV i) T) true
  | T, rs, h, hall => by
    cases T with
    | IntegerType => exact Oracle.Det.int
    | RefinementType y t p =>
      simp only [refChain] at h
      cases ht : refChain t with
      | none => simp [ht] at h
      | some rs' =>
        simp only [ht, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := refChain_has_type t rs' ht fun a ha => hall a (List.mem_append_left _ ha)
        have hd := hall (y, p) (by simp)
        exact Oracle.Det.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa _ _ ih, hqa _ _ hd, Bool.and_self]
    | _ => simp [refChain] at h

/-- A conjunction of Boolean expressions that each eventually have a value eventually has their
conjunction as value. -/
theorem andA_eval {α : Type} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env}
    {Q : α → Prop} : ∀ (L : List (α × Expr)),
    (∀ a ∈ L, ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env a.2 = .Ok c) ∧ (c = true → Q a.1)) →
    ∃ c N, (∀ f, N ≤ f → feval_andA A G O P f env (L.map Prod.snd) = .Ok (.BoolV c)) ∧
      (c = true → ∀ a ∈ L, Q a.1)
  | [], _ => ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | a :: L, h => by
    obtain ⟨c, N, hc, hq⟩ := h a (by simp)
    cases c with
    | false => exact ⟨false, N, fun f hf => by rw [List.map_cons, feval_andA]; simp [hc f hf], by simp⟩
    | true =>
      obtain ⟨c', N', hc', hq'⟩ := andA_eval L fun b hb => h b (by simp [hb])
      refine ⟨c', max N N', fun f hf => ?_, fun h1 => ?_⟩
      · rw [List.map_cons, feval_andA]
        simp [hc f (by omega), hc' f (by omega)]
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hq rfl
        · exact hq' h1 b hb

/-- The guard of a quantifier over a chain of refinements eventually has a value, which is true
only where each of the guards of the refinements is. -/
theorem chainGuard_eval {α : Type} {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env}
    {Q : α → Prop} {rs : List α} {g : Expr} (hne : rs ≠ [])
    (hlen : (chainGuards rs g).length = rs.length)
    (h : ∀ a ∈ rs.zip (chainGuards rs g),
      ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env a.2 = .Ok c) ∧ (c = true → Q a.1)) :
    ∃ c N, (∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok c) ∧ (c = true → ∀ a ∈ rs, Q a) := by
  by_cases h1 : rs.length = 1
  · obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h1
    have hg : chainGuards [r] g = [g] := by simp [chainGuards]
    rw [hg] at h
    obtain ⟨c, N, hc, hq⟩ := h (r, g) (by simp)
    exact ⟨c, N, hc, fun h2 a ha => by simp at ha; subst ha; exact hq h2⟩
  · have hg : chainGuards rs g = chainAnds g := by simp [chainGuards, h1]
    rw [hg] at h hlen
    obtain ⟨c, N, hc, hq⟩ := andA_eval _ h
    have hsnd : (rs.zip (chainAnds g)).map Prod.snd = chainAnds g := List.map_snd_zip (by omega)
    have hfst : (rs.zip (chainAnds g)).map Prod.fst = rs := List.map_fst_zip (by omega)
    refine ⟨c, N, fun f hf => ?_, fun h2 a ha => ?_⟩
    · rw [hsnd] at hc
      cases g with
      | And gs => simp only [chainAnds] at hc; simp [feval_boolA, fevalA, hc f hf]
      | _ => simp [chainAnds] at hlen; exact absurd (List.length_eq_zero_iff.1 hlen.symm) hne
    · rw [← hfst] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact hq h2 b hb

/-- A quantifier that holds has instances, at values of the types of its parameters, that
hold. -/
theorem forall_true {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {ps : List Param} {body : Expr}
    (h : ftruth G O P fuel env (.Forall ps body) = .Ok true) :
    ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h
  exact ((Inox.FMono.asmC_true_iff hO).1 h).2

/-- A universal quantifier holds where its body does at the values of the types of its
parameters, where the typing of its parameters is determined. -/
theorem forall_of_all {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {env : Env} {ps : List Param} {body : Expr}
    (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true) (fuel : Int) :
    ftruth G O P fuel env (.Forall ps body) = .Ok true :=
  (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
    ((Inox.FMono.asmC_true_iff hO).2 ⟨hw, h⟩)

/-- A quantifier whose instances are total is two-valued: where each instance of its body, at
values of the types of its parameters, holds or fails, the quantifier holds or fails, where the
typing of its parameters is determined. -/
theorem forall_two_valued {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {env : Env} {ps : List Param} {body : Expr}
    (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m r, ftinstance G O P m env ps vs body = .Ok r) (fuel : Int) :
    ∃ r, ftruth G O P fuel env (.Forall ps body) = .Ok r := by
  by_cases hall : ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true
  · exact ⟨true, forall_of_all hO hw hall fuel⟩
  · simp only [not_forall] at hall
    obtain ⟨vs, hvs, hn⟩ := hall
    obtain ⟨m, r, hm⟩ := h vs hvs
    cases r with
    | true => exact absurd ⟨m, hm⟩ hn
    | false =>
      exact ⟨false, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
        ((Inox.FMono.asmC_false_iff hO).2 ⟨hw, vs, hvs, m, hm⟩)⟩

/-- The typing of values at parameters of the integers or the Booleans is determined. -/
theorem wf_params_wit {O : Oracle} {P : Program} :
    ∀ (ps : List Param) (env : Env) (vs : List Value),
      ps.all (fun p => (witKind (pparam p).2).isSome) = true →
      O.WF (.params_have_types P env vs ps)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | .Param x T :: ps, env, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, pparam] at h
    have h1 : O.Det (.has_type P env v T) (prim_has_type v T) := by
      cases T <;> simp [witKind] at h <;> exact Oracle.Det.leaf fun _ _ => rfl
    exact wf_params_cons h1 fun _ => wf_params_wit ps _ vs h.2

/-- Whether `T` is a sort of the query, without type arguments, whose typing `qd` says is
well-founded. -/
def qdTy (qd : Id → Bool) : Ty → Bool
  | .ADTType s [] => qd s
  | _ => false

/-- The typing of values of parameters of integers, Booleans or sorts whose typing is
well-founded is well-founded. -/
theorem wf_params_qd {O : Oracle} (hO : O.Sound) {P : Program} {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) :
    ∀ (ps : List Param) (env : Env) (vs : List Value),
      ps.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2) = true →
      O.WF (.params_have_types P env vs ps)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | .Param x T :: ps, env, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, pparam] at h
    have hw : O.WF (.has_type P env v T) := by
      rcases h.1 with hk | hq
      · cases T <;> simp [witKind] at hk <;> wf_leaf
      · cases T <;> simp only [qdTy, Bool.false_eq_true] at hq
        rename_i s args
        cases args with
        | nil => exact hQW s hq env v
        | cons _ _ => simp [qdTy] at hq
    exact wf_params_cons (hO.det_answer hw) fun _ => wf_params_qd hO hQW ps _ vs h.2

theorem feval_implies_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : feval G O P fuel env (.Implies a b) = .Ok v) :
    ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h; done))

theorem witV0_det {O : Oracle} {Q : Program} {E : Env} {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.Det (.has_type Q E v T) true := by
  unfold WitV.WitV0 at h
  split at h <;> exact Oracle.Det.leaf fun _ _ => by simp_all [Oracle.rhsWith]

theorem witV0_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : O.has_type Q E v T = true := hO.has_type_of_det (witV0_det h)

theorem witV_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (_hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := by
  refine hO.has_type_of_det ?_
  unfold WitV at h
  split at h
  · exact Oracle.Det.leaf fun _ _ => rfl
  · exact Oracle.Det.leaf fun _ _ => rfl
  · next vs Ts =>
    have hd : O.Det (.have_types Q E vs Ts) true := by
      induction h with
      | nil => exact Oracle.Det.have_types_nil
      | cons h1 _ ih => exact Oracle.Det.have_types_cons (witV0_det h1) ih
    exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hd
  · cases h

theorem has_witV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (witKind T).isSome = true) : WitV v T := by
  cases T <;> simp [witKind] at hk <;> (rw [hO.has_type] at h <;> try wf_leaf) <;> cases v <;>
    simp_all [WitV]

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
    {Cd : Id → Value → Prop} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hU : UpOk O Ps Q S C Cd up M) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] → ps.all (pickOk M S.wraps ω tps) = true →
      O.params_have_types Ps E (pick up S.wraps ω vars ps) ps = true ∧
        UOk S.ctors C S.kinds Cd S.wraps ω vars ps (pick up S.wraps ω vars ps)
  | [], E, _, _ => ⟨hO.params_of_det Oracle.Det.params_nil, by simp [pick, UOk]⟩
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
        exact ⟨dflt T, by simp [pick, hv], witV_has hO hTW (dflt_witV hw), fun _ _ h => by cases h⟩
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
            refine ⟨v, ?_, witV_has hO hTW hwv', fun y' k' h => ?_⟩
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
                · exact hO.has_type_of_det (Oracle.Det.leaf fun _ _ => by
                    simp [Oracle.rhsWith, hty, lookup_type])
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.wrap i, _, ⟨i, [], rfl, rfl⟩, hl⟩
            · cases hw
        · cases hvx
    obtain ⟨v, hpick, hv, hl⟩ := hhead
    obtain ⟨ih1, ih2⟩ := pick_spec (E := env_bind E x v) hO hTW hU htps
      (by cases E; simpa [env_bind, env_types] using hty) hr
    rw [hpick]
    refine ⟨?_, hl, ih2⟩
    exact hO.params_of_det (Oracle.Det.params_cons (hTW.det_has_type hO hv) (hTW.det_params hO ih1))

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
          fun _ _ => by simp only [fevalA]; exact hl⟩
      · simp only [hzx, ite_false] at hz
        obtain ⟨w, h1, h2, w', h3, h4⟩ := ih z y k hz
        refine ⟨w, ?_, h2, w', h3, h4⟩
        simp only [env_vars, append_env, lookup_var, hzx, dite_false] at h1 ⊢
        exact h1
    · cases hb
    · cases hb

theorem pht_len {O : Oracle} {Q : Program} (hO : O.Sound) :
    ∀ {ps : List Param} {ws : List Value} {E : Env}, O.params_have_types Q E ws ps = true →
      (param_ids ps).length = ws.length := fun h => by
  rw [Inox.Encoded.param_ids_length, Inox.Typing.params_have_types_length hO _ _ h]

theorem has_uwitV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (uwitKind T).isSome = true) : UWitV O Q v T := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil => exact .inr ⟨s, rfl, E, h⟩
    | cons _ _ => simp [uwitKind, witKind] at hk
  | _ => exact .inl (has_witV hO h (by simpa [uwitKind] using hk))

theorem tps_spec {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) (vars : List Binding) :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding} {E : Env},
      O.params_have_types Q E ws ps = true → bind_all (param_ids ps) ws = .Ok bs →
      ∀ y T, (ps.map pparam).lookup y = some T → (uwitKind T).isSome = true →
        ∃ v, lookup_var (append_env bs vars) y = .Ok v ∧ UWitV O Q v T
  | [], _, _, _, _, _, y, T, h, _ => by simp at h
  | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by (rw [hO.params_have_types] at h <;> try twf); simp at h
  | .Param x U :: ps, w :: ws, bs, E, h, hb, y, T, hl, hk => by
    (rw [hO.params_have_types] at h <;> try twf)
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
        obtain ⟨v, h1, h2⟩ := tps_spec hO hTW vars h.2 hbs' y T hl' hk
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
      simp only [fevalA, env_vars] at this ⊢
      rw [lookup_bind_not vars hb hy]
      exact this
  · next i k0 hΓz =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
    refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
    have := h4 f hf
    simp only [fevalA] at this ⊢
    exact this
  · cases hz

/-- Where `e` holds, what `trueCheck` lowers it to holds, where the variables of the query that
its quantifiers bind are of values of their types. -/
theorem true_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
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
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) (hNR : S.urefs = [])
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk O Ps P S C Cd up M)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
      trueCheck S M ω tps n Γ e b' = true →
      ftruth noGraph O Ps fuel env e = .Ok true →
      ∃ N : Int, ∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, h, _ => by simp [trueCheck] at h
  | n + 1, Γ, env, e, b', fuel, hty, hE, h, he => by
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
      obtain ⟨hh, v', rv, hm⟩ :=
        lowers_eval0U hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR fuel.toNat ((lowers_sound
            _ 1000).1 _ _ _
            _ h)
        B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vr_bool rv] at hm
      exact ⟨_, hm⟩
    · split at h
      · next x T0 body0 b'' =>
        obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
        obtain ⟨N, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR hU
          (ω := (x, k) :: ω) htps n Γ env _ b'' fuel hty hE hk he
        exact ⟨N, fun f hf => by simp [fevalA, feval_boolA, e2 f hf]⟩
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨h0, hl⟩, hb⟩ := h
          obtain ⟨tparams, hFS⟩ := hInl f ps body hinl
          obtain ⟨v, he, hvt⟩ := Inox.Closures.ftruth_vt he
          simp only [fevalA] at he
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
                simp only [fevalA, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval ps es hvs hbs p _ hx
                simp only [fevalA, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [fevalA]⟩
              · cases hp
            have hty' : env_types (Env.Env (bind_types tparams [] (env_types env)) bs) = [] := by
              cases tparams <;> rfl
            obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hbody hvt
            exact true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR hU
              (ω := ω) htps n _ _ body _ m hty' hE' hb hm
          · cases he
          · cases he
        · cases h
      · cases h
    · split at h
      · next _ ps body =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hall, hr⟩ := h
        obtain ⟨hp, hn⟩ := pick_spec (E := env) hO hTW hU htps hty hall
        obtain ⟨m, hm⟩ := forall_true hO he _ hp
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hm
        have hE' := envOk_uwctx (ω := ω) hE hbs hn
        rw [hx] at hb
        exact true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR hU htps n _ _ body b'
            m
          (by simpa [env_types] using hty) hE' hr hb
      · next p q na b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        have he := Inox.FMono.ftruth_bool he (fun _ hv => feval_implies_bool hv)
        simp only [fevalA] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ hna)
            B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ (not_of (Lowered.eval_bool_ok hc))
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            simp only [dite_true] at he
            split at he
            · next d hd =>
              cases he
              obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR hU htps n Γ
                  env q b'' fuel
                  hty hE hq
                (Inox.FMono.ftruth_of_bool (Lowered.eval_bool_ok hd))
              refine ⟨max (max (max fuel 0 + 2) B) N2, fun f hf => ?_⟩
              have e2 := e2 f (by omega)
              have e1 := e1 f (by omega)
              simp only [fevalA]
              rw [feval_orA, feval_orA]
              simp [feval_boolA, e1, e2]
            · cases he
            · cases he
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            refine ⟨max (max fuel 0 + 2) B, fun f hf => ?_⟩
            simp only [fevalA]
            rw [feval_orA]
            simp [feval_boolA, e1 f hf]
        · cases he
        · cases he
      · next a q a' b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        have he := Inox.FMono.ftruth_bool he (fun _ hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv)
        simp only [fevalA] at he
        rw [feval_orA] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, e1⟩ :=
            lowers_eval0U hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ ha)
            B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hc)
          rw [vr_bool r1] at e1
          cases c with
          | true =>
            refine ⟨max (max fuel 0 + 2) B, fun f hf => ?_⟩
            simp only [fevalA]
            rw [feval_orA]
            simp [feval_boolA, e1 f hf]
          | false =>
            simp only [Bool.false_eq_true, dite_false] at he
            rw [feval_orA] at he
            split at he
            · next d hd =>
              cases d with
              | true =>
                obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR hU htps n
                    Γ env q b'' fuel hty hE hq
                    (Inox.FMono.ftruth_of_bool (Lowered.eval_bool_ok hd))
                refine ⟨max (max (max fuel 0 + 2) B) N2, fun f hf => ?_⟩
                have e2 := e2 f (by omega)
                have e1 := e1 f (by omega)
                simp only [fevalA]
                rw [feval_orA, feval_orA]
                simp [feval_boolA, e1, e2]
              | false =>
                simp only [Bool.false_eq_true, dite_false] at he
                rw [feval_orA] at he
                cases he
            · cases he
            · cases he
        · cases he
        · cases he
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k rs hk hrs =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true] at h
          obtain ⟨⟨⟨⟨hpk, hne⟩, hlen⟩, hcomp⟩, hb⟩ := h
          have hux : uwitVar S.wraps ω x .IntegerType = some (k, .int) := by
            simp [uwitVar, hk, pwitKind, uwitKind, witKind]
          have hall1 : [Param.Param x .IntegerType].all (pickOk M S.wraps ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is an integer
          have hvi : ∃ i, v = .IntV i := by
            have hw : O.WF (.params_have_types Ps env [v] [.Param x .IntegerType]) :=
              Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
            rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at hp1
            have h1 := hp1.1
            rw [hO.has_type _ _ _ _ (by wf_leaf)] at h1
            cases v <;> simp [prim_has_type] at h1 ⊢
          obtain ⟨i, rfl⟩ := hvi
          obtain ⟨tys, vars0⟩ := env
          -- each predicate of the chain is lowered to a guard of the same value
          have hgs : ∀ a ∈ rs.zip (chainGuards rs g), ∃ c N,
              (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' a.2 = .Ok c) ∧
              (c = true → O.Det (.holds Ps (env_bind (Env.Env tys vars0) a.1.1 (.IntV i)) a.1.2)
                true) := by
            rintro ⟨⟨y, p⟩, gy⟩ ha
            obtain ⟨hκ, hlow⟩ := hcomp _ ha
            simp only [beq_iff_eq] at hκ hlow
            have huy : uwitVar S.wraps ((y, k) :: ω) y .IntegerType = some (k, .int) := by
              simp [uwitVar, pwitKind, uwitKind, witKind]
            have hall2 : [Param.Param y .IntegerType].all (pickOk M S.wraps ((y, k) :: ω) tps) =
                true := by
              simp only [pickOk, pparam, hux, Bool.and_eq_true] at hpk
              simp only [List.all_cons, List.all_nil, Bool.and_true, pickOk, pparam, huy,
                Bool.and_eq_true]
              exact hpk
            have hpick : pick up S.wraps ((y, k) :: ω) (env_vars env') [Param.Param y .IntegerType] =
                pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] := by
              simp only [pick, hux, huy]
            obtain ⟨-, hn2⟩ := pick_spec (E := Env.Env tys vars0) hO hTW hU htps hty hall2
            rw [hpick, hv] at hn2
            have hEy := envOk_uwctx (ω := (y, k) :: ω) (ps := [Param.Param y .IntegerType])
              (vs := [.IntV i]) (bs := [Binding.Binding y (.IntV i)]) hE
              (by simp [param_ids, bind_all]) hn2
            simp only [append_env] at hEy
            have htyy : env_types (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) = [] := by
              simpa [env_types] using hty
            obtain ⟨w, hev, hwb, -⟩ := pureKind_eval (G := noGraph) (O := O) (P := Ps)
              (fuel := fuel) (env := Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) (y := y)
              (i := i) (by simp [env_vars, lookup_var]) p true hκ
            obtain ⟨c, rfl⟩ := hwb rfl
            obtain ⟨-, v', rv, hm⟩ :=
              lowers_eval0U hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hNR
                fuel.toNat ((lowers_sound _ 1000).1 _ _ _ _ hlow) B _ env' hEy (.inl htyy) fuel
                (Int.self_le_toNat fuel) _ hev
            rw [vr_bool rv] at hm
            refine ⟨c, max (max fuel 0 + 2) B, fun f hf => by simp [feval_boolA, hm f hf],
              fun hc => ?_⟩
            subst hc
            obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO (Inox.FMono.ftruth_of_bool hev)
            exact hO.det_true hhw hhv
          obtain ⟨c, N1, hg1, hq⟩ := chainGuard_eval (Q := fun a : Id × Expr =>
              O.Det (.holds Ps (env_bind (Env.Env tys vars0) a.1 (.IntV i)) a.2) true)
            hne hlen hgs
          cases c with
          | false =>
            exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the parameter is of the chain of refinements, so the instance of the quantifier
            -- holds
            have hrt := refChain_has_type (env := Env.Env tys vars0) T rs hrs (hq rfl)
            have hpr : O.params_have_types Ps (Env.Env tys vars0) [.IntV i]
                [.Param x T] = true :=
              hO.det (Oracle.Det.params_cons hrt Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ hpr
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x .IntegerType]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge
              hBase hNT hS0 hNR hU htps n _ _ body b'' m (by simpa [env_types] using hty) hE' hb hb2
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body =>
        split at h
        · next k rs hk hrs =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hpk, htriv⟩, hb⟩ := h
          have hux : uwitVar S.wraps ω x .IntegerType = some (k, .int) := by
            simp [uwitVar, hk, pwitKind, uwitKind, witKind]
          have hall1 : [Param.Param x .IntegerType].all (pickOk M S.wraps ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps ω (env_vars env') [Param.Param x .IntegerType] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          have hvi : ∃ i, v = .IntV i := by
            have hw : O.WF (.params_have_types Ps env [v] [.Param x .IntegerType]) :=
              Oracle.WF.params_cons (by wf_leaf) (by wf_leaf)
            rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at hp1
            have h1 := hp1.1
            rw [hO.has_type _ _ _ _ (by wf_leaf)] at h1
            cases v <;> simp [prim_has_type] at h1 ⊢
          obtain ⟨i, rfl⟩ := hvi
          obtain ⟨tys, vars0⟩ := env
          -- the predicates are `true`, so the parameter is of the refinements
          have hrt := refChain_has_type (env := Env.Env tys vars0) (i := i) T rs hrs
            fun a ha => by
              obtain ⟨y, p⟩ := a
              have hp : p = .BooleanLiteral true := isTrueLit_eq (htriv _ ha)
              subst hp
              have hev : feval noGraph O Ps fuel
                  (Env.Env tys (Binding.Binding y (.IntV i) :: vars0)) (.BooleanLiteral true) =
                  .Ok (.BoolV true) := by simp [fevalA]
              obtain ⟨hhw, hhv⟩ := Inox.Truth.ftruth_holds hO (Inox.FMono.ftruth_of_bool hev)
              exact hO.det_true hhw hhv
          have hpr : O.params_have_types Ps (Env.Env tys vars0) [.IntV i]
              [.Param x T] = true :=
            hO.det (Oracle.Det.params_cons hrt Oracle.Det.params_nil)
          obtain ⟨m, hm2⟩ := forall_true hO he _ hpr
          obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
          cases heq
          have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x .IntegerType]) hE
            (by simpa [param_ids] using hbs) hn1
          rw [hx] at hb2
          exact true_sound hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge
            hBase hNT hS0 hNR hU htps n _ _ body b' m (by simpa [env_types] using hty) hE' hb hb2
        · cases h
      · cases h

/-- Whether the values of `e` are Booleans: a call of a function without type arguments that is
inlined, whose body is one. -/
def boolShaped (S : LSig) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .FunctionInvocation f [] es => match S.inl f with
    | some (ps, body) => S.tenv.isEmpty && ps.length == es.length && boolShaped S n body
    | none => false
  | _ + 1, _ => false

theorem boolShaped_bool {O : Oracle} {Ps : Program} {S : LSig}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps) :
    ∀ (n : Nat) (env : Env) (e : Expr) (fuel : Int) (v : Value), boolShaped S n e = true →
      feval noGraph O Ps fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, _, _, _, h, _ => by simp [boolShaped] at h
  | n + 1, env, e, fuel, v, h, he => by
    cases e with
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
        simp only [fevalA] at he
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
    lowersCheck S 1000 Γ q q' .prim ||
    match q, q' with
    | .Let x a b, q' =>
      letsCheck S M ω tps n (bindCtx Γ x none) ((x, Γ, a) :: Δ.filter (·.1 != x))
        (K.filter (· != x)) b q'
    | .And qs, .And qs' => qs.length == qs'.length &&
      (qs.zip qs').all fun (a, a') => letsCheck S M ω tps n Γ Δ (K ++ varConjs qs) a a'
    | .Variable x, q' => match Δ.find? (·.1 == x) with
      | some (_, Γx, a) => trueCheck S M ω tps 1000 Γx a q'
      | none => false
    | _, _ => false

/-- The conjuncts of a conjunction. -/
def andArgs : Expr → Option (List Expr)
  | .And qs => some qs
  | _ => none

/-- The parameters of the quantifier `q` of the input matched with those, `ps'`, of the
quantifier of the query that it is lowered to, in order. -/
def fwits : Expr → List Param → List (Id × Id)
  | .Forall ps _, ps' => (param_ids ps).zip (param_ids ps')
  | _, _ => []

/-- Whether the constraint `q` of the input is lowered to the expression `q'` of the query where
it holds: as an expression (`lowersCheck`), as the assumption that it holds, `(assume q' true)`,
conjunct by conjunct, or, the negation of an implication, as the conjunction of its premise and
of the negation of its conclusion, or as a conjunction of what expressions that hold where it
does (`conjs`) are lowered to. A disjunction is lowered to a disjunction whose disjuncts before
the last are what those of `q` are lowered to, and whose last is lowered from the last of `q` where
it holds; anything that holds, a call of a function whose body is a quantifier among them, may be
lowered to a quantifier (`trueCheck`). The query may also assume what an expression of `T`, which
holds, is lowered to. -/
def holdsCheck (S : LSig) (Pi : Program) (qd : Id → Bool) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (T : List Expr) (ω : List (Id × Id)) (X : List Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, q' =>
    lowersCheck S 1000 Γ q q' .prim ||
    (andArgs q').any (fun qs' =>
      qs'.all fun a' => (conjs 1000 q).any fun a => holdsCheck S Pi qd M Γ T ω X n a a') ||
    match q, q' with
    | q, .Assume p (.BooleanLiteral true) => holdsCheck S Pi qd M Γ T ω X n q p
    | q, .Assume p b' =>
      holdsCheck S Pi qd M Γ T ω X n q b' && T.any fun e => lowersCheck S 1000 Γ e p .prim
    | .And qs, .And qs' =>
      qs.length == qs'.length && (qs.zip qs').all fun (a, a') => holdsCheck S Pi qd M Γ T ω X n a a'
    | .Or [a], .Or [a'] => holdsCheck S Pi qd M Γ T ω X n a a'
    | .Or (a :: qs), .Or (a' :: qs') =>
      lowersCheck S 1000 Γ a a' .any && holdsCheck S Pi qd M Γ T ω X n (.Or qs) (.Or qs')
    | .Not (.Implies a b), .And [a', b'] =>
      holdsCheck S Pi qd M Γ T ω X n a a' && holdsCheck S Pi qd M Γ T ω X n (.Not b) b'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S 1000 Γ c c' .any && holdsCheck S Pi qd M Γ T ω X n a a' &&
        holdsCheck S Pi qd M Γ T ω X n b b'
    | q, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
      S.urefs.isEmpty && ps'.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2) &&
        trueCheck S M (fwits q ps' ++ ω) (ps'.map pparam) 1000 (shadow Γ (param_ids ps')) q b'
    | .PropNot (.Forall ps body), .Not b' =>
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
        holdsCheck S Pi qd M Γ T ω X n b b'
    | _, _ => false

/-- The quantifiers of the constraint `q`, and the calls of functions, whose negations
`holdsCheck` may find where `q` holds. -/
def topEx : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .And qs => qs.flatMap (topEx n)
  | n + 1, .Not (.Implies a b) => topEx n a ++ topEx n (.Not b)
  | n + 1, .IfExpr _ a b => topEx n a ++ topEx n b
  | n + 1, .Or qs => qs.flatMap (topEx n)
  | _ + 1, .PropNot (.Forall ps b) => [.Forall ps b]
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
    | .PropNot (.Forall ps _) => (keysOf L.ω ps).any (·.1 == y)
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

/-- An expression of the query that defines a Boolean variable `d` of its own as whether two
function values `a` and `b` differ at a point `w`, both variables of the query that are matched
with no variable of the input: the values of `d` and `w` make it true. -/
def witOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) : Expr → Bool
  | .Equals (.Variable d) (.Not (.Equals (.Application (.Variable a) [.Variable w])
      (.Application (.Variable b) [.Variable w']))) =>
    w == w' && L.pre d == none && (W.lookup d).isNone && (Γt.lookup d matches some .BooleanType) &&
      L.pre w == none && (W.lookup w).isNone && (Γt.lookup w).isSome &&
      Qt.all (fun q => match q with
        | .Variable z | .Not (.Variable z) => z != d && z != w
        | _ => true) &&
      (Γt.lookup a matches some (.FunctionType _ _)) && (Γt.lookup b matches some (.FunctionType _ _))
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
    (freeDefs (freeSigs r) (freeBodies R r L)) .NoFunctionEquality

/-- The sorts of the query whose typing is well-founded: those of Logos, where their fields are of
integers, Booleans or sorts, refined only by predicates of `PureExpr`, such as `y > 0`. -/
def qdOf (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Bool :=
  (L.refinements R).all (fun r => Inox.Input.pureExprCheck r.2.2.1 r.2.2.2) &&
    Inox.Bridge.simpleData (dataOf r) && (findData (dataOf r) s).isSome

/-- The body `b` is lowered to the body `b'` of the kind of the result `k`: a signed bit-vector
to the unsigned bits of its signed view. -/
def funBodyCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (b b' : Expr) : LK → Bool
  | .sbv w => lowersCheck S 1000 Γ b (.BVUnsignedToSigned b') (.bv true w)
  | k => lowersCheck S 1000 Γ b b' k

theorem funBodyCheck_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {b b' : Expr} {k : LK}
    (h : funBodyCheck S Γ b b' k = true) : Lowers S Γ b b' k := by
  cases k
  case sbv w => exact .sbvOf ((lowers_sound _ 1000).1 _ _ _ _ h)
  all_goals exact (lowers_sound _ 1000).1 _ _ _ _ h

/-- The function `f` of the input is lowered to the function `g` of `P`. -/
def funCheck (S : LSig) (fs P : List FunDef) (f g : Id) (ks : List LK) (k : LK) : Bool :=
  match lookup_fun fs f, lookup_fun P g with
  | .Ok (.FunDef f0 tp ps b), .Ok (.FunDef g0 tp' ps' b') =>
    f0 == f && g0 == g && tp'.isEmpty && decide ps'.Nodup &&
      ps.length == ks.length && ps'.length == ks.length &&
      funBodyCheck (S.scope f tp) (paramsCtx ps ps' ks) b b' k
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
    L.ψr.all (·.2 != c) && L.gt.all (·.1 != c) &&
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

/-- The comparison of floating-point numbers of an operation of SMT-LIB, by its name. -/
def fpCmpOf : String → Option Inox.Lowered.FpCmp
  | "eq" => some .eq
  | "lt" => some .lt
  | "gt" => some .gt
  | "leq" => some .le
  | "geq" => some .ge
  | _ => none

/-- The class of floating-point numbers of a test of SMT-LIB, by its name. -/
def fpClassOf : String → Option FPClass
  | "isZero" => some .ZeroClass
  | "isInfinite" => some .InfiniteClass
  | "isNaN" => some .NaNClass
  | "isNegative" => some .NegativeClass
  | "isPositive" => some .PositiveClass
  | "isNormal" => some .NormalClass
  | "isSubnormal" => some .SubnormalClass
  | _ => none

/-- The operation without a rounding mode on a floating-point number of an operation of SMT-LIB,
by its name. -/
def fpUnOf : String → Option Inox.Lowered.FpU
  | "neg" => some .neg
  | "abs" => some .abs
  | _ => none

/-- The operation without a rounding mode on two floating-point numbers of an operation of
SMT-LIB, by its name. -/
def fpBinOf : String → Option Inox.Lowered.FpB
  | "min" => some .min
  | "max" => some .max
  | _ => none

/-- The operation with a rounding mode on a floating-point number of an operation of SMT-LIB, by
its name. -/
def fpRUnOf : String → Option Inox.Lowered.FpRU
  | "sqrt" => some .sqrt
  | "roundToIntegral" => some .rti
  | _ => none

/-- The operation with a rounding mode on two floating-point numbers of an operation of SMT-LIB,
by its name. -/
def fpRBinOf : String → Option Inox.Lowered.FpRB
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .div
  | _ => none

/-- The operation on floating-point numbers that a function that the checker declares stands for,
by its name and its number of parameters (`Inox/Opaque.lean`): `inox.fp.lt!8!24!8!24` for `fp.lt`
on `Float32`, whose operands are all of one format, which the rounding mode adds nothing to, and
`inox.to_fp!11!53!8!24` for the conversion of a `Float32` to `Float64`, whose first two indices are
those of its result. -/
def fpFnOf (n : String) (arity : Nat) : Option Inox.Lowered.FpFn :=
  if n.startsWith "inox.fp." then
    match ((n.drop 8).toString.splitOn "!") with
    | [op, e, s] => match e.toInt?, s.toInt? with
      | some e, some s =>
        ((fpClassOf op).map fun c => .cls c e s).orElse fun _ =>
        ((fpUnOf op).map fun u => .un u e s).orElse fun _ =>
        ((fpRUnOf op).map fun u => .run u e s).orElse fun _ =>
        if op == "to_real" then some (.toReal e s) else none
      | _, _ => none
    | [op, w, e, s] =>
      -- the conversion to the bit-vectors of the width `w`
      match w.toInt?, e.toInt?, s.toInt? with
      | some w, some e, some s =>
        if op == "to_sbv" then some (.toBv true w e s)
        else if op == "to_ubv" then some (.toBv false w e s) else none
      | _, _, _ => none
    | [op, e, s, e', s'] =>
      if e == e' && s == s' then
        match e.toInt?, s.toInt? with
        | some e, some s =>
          ((fpCmpOf op).map fun c => .cmp c e s).orElse fun _ =>
          ((fpBinOf op).map fun o => .bin o e s).orElse fun _ =>
          (fpRBinOf op).map fun o => .rbin o e s
        | _, _ => none
      else none
    | [op, e, s, e', s', e'', s''] =>
      if op == "fma" && e == e' && s == s' && e == e'' && s == s'' then
        match e.toInt?, s.toInt? with
        | some e, some s => some (.fma e s)
        | _, _ => none
      else none
    | _ => none
  else if n.startsWith "inox.to_fp_unsigned!" then
    match ((n.drop 20).toString.splitOn "!") with
    | [e, s, w] => match e.toInt?, s.toInt?, ((w.drop 2).toString).toInt? with
      | some e, some s, some w' =>
        if w.startsWith "bv" && arity == 2 then some (.ofBv false w' e s) else none
      | _, _, _ => none
    | _ => none
  else if n.startsWith "inox.to_fp!" then
    match ((n.drop 11).toString.splitOn "!") with
    | [e, s, "Real"] => match e.toInt?, s.toInt? with
      | some e, some s => if arity == 2 then some (.ofReal e s) else none
      | _, _ => none
    | [e, s, w] => match e.toInt?, s.toInt?, ((w.drop 2).toString).toInt? with
      | some e, some s, some w' =>
        if !w.startsWith "bv" then none
        else if arity == 2 then some (.ofBv true w' e s)
        else if arity == 1 && w' == e + s then some (.fromBits e s)
        else none
      | _, _, _ => none
    | [e, s, e2, s2] => match e.toInt?, s.toInt?, e2.toInt?, s2.toInt? with
      | some e, some s, some e2, some s2 => if arity == 2 then some (.cast e s e2 s2) else none
      | _, _, _, _ => none
    | _ => none
  else none

/-- The free function `g` of the query is one that an operation `o` on floating-point numbers is
lowered to calls of: a function of the bit-vectors of the bits of its operands to the type of
its result (`Inox.Lowered.FpFn.params`, `Inox.Lowered.FpFn.ret`), that nothing else gives a graph
or a body. -/
def fpCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Inox.Lowered.FpFn → Bool
  | (g, o) =>
  (freeSigs r).any (fun s => s.name == g && !s.app && !s.fail &&
    (s.params.map Prod.snd).length == o.params.length &&
    ((s.params.map Prod.snd).zip o.params).all (fun p => Inox.Lowered.tyEq 100 p.1 p.2) &&
    Inox.Lowered.tyEq 100 s.ret o.ret) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.2.1 != g && m.2.2 != g) && L.cs.all (·.1 != g) &&
  (L.lm.lookup g).isNone && L.φ.all (·.2 != g) &&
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
  -- the free functions that Logos reads the operations on floating-point numbers with
  let fps := (freeSigs r).filterMap fun s =>
    (((fpFunNames checked).lookup s.name).bind (fpFnOf · s.params.length)).map (s.name, ·)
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
  -- the function variables whose applications call a function of Logos that applies typed
  -- function values (the reading with the hints) call the graph of their variable of the query
  let ψ := L.ψ.map fun (x, g) =>
    if (freeSigs r).any (fun s => s.name == g && s.app) then
      match L.ρ.lookup x with
      | some y => (x, fnGraph y)
      | none => (x, g)
    else (x, g)
  let L := { L with ψ }
  -- the graphs of the applications of typed function variables, which are no functions of Logos,
  -- of variables that the query has as function values (a variable that the query has as a code
  -- is applied through its dispatcher, even where the query doesn't apply it)
  let fnT := L.ψ.eraseDups.filterMap fun (x, h) =>
    if (sigsR r).any (·.name == h) ||
      (L.ρ.lookup x).any (fun y => (Γt.lookup y).any (!· matches .FunctionType _ _)) then none
    else match L.xTy R x with
      | some (.FunctionType Ts _) => some (h, Ts.length)
      | _ => none
  -- the closed lambdas that variables of the query name, applied through the graphs of their
  -- variables
  -- the graphs of the types of function values of parameters of typed function variables and
  -- of the lambdas, one for each type without refinements, which apply all their function values;
  -- the variables read as codes pass their function values as codes
  let gTys : List Ty := (L.ψ.flatMap fun (x, g) =>
      if (fnT.lookup g).isNone then [] else match L.xTy R x with
      | some (.FunctionType Ts _) => (Ts.filter (· matches .FunctionType _ _)).map plainTy
      | _ => []) ++ F.lams.filterMap fun (y, _, _) => Γt.lookup y
  let gTys := gTys.foldl (fun acc T =>
    if acc.any (fun U => tyEq 100 (erase U) (erase T)) then acc else acc ++ [T]) []
  let gt := gTys.zipIdx.map fun (T, i) => ("fnT$" ++ toString i, T)
  let fg := gt.map fun (h, T) => (erase T, h)
  let lm := F.lams.foldl (fun acc (y, ps, b) =>
    if L.lm.any (·.1 == y) || acc.any (·.1 == y) then acc
    else acc ++ [(y, ps, b, ((Γt.lookup y).bind (fnTyGraph fg)).getD (fnGraph y))]) []
  let fnT := fnT ++ gt.filterMap fun (h, T) => match T with
    | .FunctionType Ts _ => some (h, Ts.length)
    | _ => none
  { L with mg := mergesOf r, cs, μ := L.μ ++ μw, ω, fnT, lm := L.lm ++ lm, gt, fps }

/-- The function `s` of Logos applies the function values of a type (a dispatcher of the
reading with the hints for function values): the link answers it with no graph, its parameters
are a function value and its arguments, of plain types or function values, and its result is the
function values'.
The typing of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it a dispatcher
(`AppSig`). -/
def appSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := plainDatas (dataOf r)
  SD.all (plainData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As B :: As' => tysEqB As As' && tyEq 100 B s.ret &&
    As.all (fun A => plainQField SD A || A matches .FunctionType _ _)
  | _ => false

/-- The function `s` of Logos says where the applications of the function values of a type fail
(the reading with the hints for function values): the link answers it with no graph, it is of
Booleans, and its parameters are a function value and its arguments, of plain types or function
values. The typing
of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it say where
they fail (`FailSig`). -/
def failSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && !s.app &&
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := plainDatas (dataOf r)
  SD.all (plainData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As _ :: As' => tysEqB As As' &&
    As.all (fun A => plainQField SD A || A matches .FunctionType _ _)
  | _ => false

/-- The conjunct `e` of the query with the constants that name the closures of lambdas read as
calls, where `e` binds none of them, makes no closure and quantifies over nothing; otherwise `e`.
The graph answers these calls with the values that the query's variables have
(`Inox.Subst.feval_substC`). -/
def lamSub (L : Link) (e : Expr) : Expr :=
  if Inox.Subst.subOk (L.lm.map Prod.fst) e then Inox.Subst.substC (L.lm.map Prod.fst) e else e

/-- The variable `c` of the query that names the closures of a lambda is no function that the
graph or the query already has. -/
def lamFree (R : InputRead) (r : TermSteps) (L : Link) (c : Id) : Bool :=
  (match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | some (.FunctionType _ _) => true
    | _ => false) &&
  (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone && L.υ.all (·.2 != c) && L.mg.all (fun m => m.2.1 != c && m.2.2 != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c)

theorem lamFree_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id}
    (h : lamFree R r L c = true) :
    (∃ As B, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c =
      some (.FunctionType As B)) ∧ L.pre c = none ∧ (L.wkeys R).lookup c = none ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.2.1 ≠ c ∧ m.2.2 ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) := by
  simp only [lamFree, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7⟩
  split at hv
  · next As B hl => exact ⟨As, B, hl⟩
  · cases hv

/-- The graph `p.1` of `gt` applies the function values of the type `p.2`, of parameters of
`argL` and of a result that `resOk` reads as integers or Booleans: `fnT` gives it the number of
parameters of the type, and it is no function of Logos and no function that the link names
otherwise. -/
def gtCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
    Ts.all (argL S (L.instTargs R) L.τ) &&
    [Ty.IntegerType, .BooleanType].any (resOk (dataOf r) L.μ L.τ U) &&
    L.fnT.lookup p.1 == some Ts.length &&
    L.ψ.all (·.2 != p.1) && L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.2.1 != p.1 && m.2.2 != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (freeSigs r).all (·.name != p.1) && (L.lm.lookup p.1).isNone &&
    (L.gt.filter (·.1 == p.1)).length == 1
  | _ => false

theorem gtCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : ∃ Ts U, p.2 = .FunctionType Ts U ∧
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
    (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T) ∧
    (∃ s, resOk (dataOf r) L.μ L.τ U s = true) ∧ L.fnT.lookup p.1 = some Ts.length ∧
    (∀ q ∈ L.ψ, q.2 ≠ p.1) ∧ (∀ q ∈ L.ψr, q.2 ≠ p.1) ∧ (∀ q ∈ L.υ, q.2 ≠ p.1) ∧
    (∀ m ∈ L.mg, m.2.1 ≠ p.1 ∧ m.2.2 ≠ p.1) ∧ (∀ q ∈ L.cs, q.1 ≠ p.1) ∧
    (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    (∀ s ∈ freeSigs r, s.name ≠ p.1) ∧ L.lm.lookup p.1 = none ∧
    (L.gt.filter (·.1 == p.1)).length = 1 := by
  unfold gtCheck at h
  split at h
  · next Ts U hp =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hTs⟩, hres⟩, hfn⟩, hψ⟩, hψr⟩, hυ⟩, hmg⟩, hcs⟩, hφ⟩, he⟩, hf⟩,
      hlm⟩, hu⟩ := h
    obtain ⟨s, -, hs⟩ := List.any_eq_true.mp hres
    exact ⟨Ts, U, hp, List.all_eq_true.mpr hS, fun T hT => argL_spec (hTs T hT), ⟨s, hs⟩, hfn,
      hψ, hψr, hυ, hmg, hcs, hφ, he, hf, hlm, hu⟩
  · cases h

theorem lookup_of_unique {β : Type} : ∀ {l : List (Id × β)} {h : Id} {b : β}, (h, b) ∈ l →
    (l.filter (·.1 == h)).length = 1 → l.lookup h = some b
  | [], _, _, hm, _ => by cases hm
  | (k, c) :: l, h, b, hm, hu => by
    by_cases hk : k = h
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; rfl
      · simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons,
          Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq] at hu
        exact absurd rfl (hu _ hm)
    · have hkh : (h == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp only [List.lookup_cons, hkh]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact absurd rfl hk
      · simp only [List.filter_cons, show (k == h) = false from beq_eq_false_iff_ne.mpr hk] at hu
        exact lookup_of_unique hm (by simpa using hu)

/-- The graph that `fg` gives the function values of a type is one of `gt`, of a type with the
same erasure. -/
theorem fnTyGraph_gt {R : InputRead} {r : TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty} {h : Id}
    (hf : fnTyGraph L.fg T = some h) :
    ∃ T', L.appTy R h = some T' ∧ erase T' = erase T ∧ gtCheck R r L (h, T') = true := by
  unfold fnTyGraph Link.fg at hf
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hpe := List.find?_some hp
  obtain ⟨⟨h', T'⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hp)
  have he := Inox.Lowered.tyEq_eq _ _ _ hpe
  have hc := hgt _ hm
  obtain ⟨-, -, -, -, -, -, -, hψ, hψr, -, -, -, -, -, -, -, hu⟩ := gtCheck_spec hc
  refine ⟨T', ?_, he, hc⟩
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq hqe => hψ q hq (by simpa using hqe),
    List.find?_eq_none.mpr fun q hq hqe => hψr q hq (by simpa using hqe)]
  exact lookup_of_unique hm hu

theorem gtCheck_names {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧ (∀ s ∈ freeSigs r, s.name ≠ p.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hφ, he, hf, -, -⟩ := gtCheck_spec h
  exact ⟨hφ, he, hf⟩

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
  ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => if s.fail then failSigOk r L s else
    if s.app then appSigOk r L s else
    (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name) ||
      L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret) &&
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2 || isConvTy p.2) &&
    Qt.all (fun q' => litOk L W Γt Qt q' ||
      (R.final.any fun q =>
        holdsCheck S R.sorted (qdOf R r L) M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q (lamSub L q') ||
        S.urefs.isEmpty && letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q (lamSub L q')) ||
      (Inox.Bridge.hasFnEq D (sigsR r) Γt q' || evalShape true q') && R.extEq &&
      (R.query.any fun q => Inox.PropRead.isPropE q &&
        plowP S Γ (fun e e' =>
            holdsCheck S R.sorted (qdOf R r L) M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 e (lamSub L e'))
          (fkA R L D (sigsR r) Γt) (fkA R L D (sigsR r) Γt) 1000 q q') ||
      R.extEq && witDefOk R L W Γt Qt q') &&
    L.φ.all (fun (f, _) => match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true) &&
    Γt.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && (T matches .IntegerType &&
              (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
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
        | none => if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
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
    L.ψ.all (fun (x, g) => appCheckL R r L x g) &&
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
    (L.cs.all (constCheck R r L) && L.fps.all (fpCheck R r L)) &&
    invsBool R.funs R.sorts &&
    L.lm.all (fun p => lamFree R r L p.1) &&
    L.gt.all (gtCheck R r L) &&
    heldOk R.funs R.sorts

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

/-- The witnesses of the reached calls that two function values differ are those of definitions
of the query that the check takes, at the link `L`. -/
def witsAt (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  ((witsOf r (dataOf r) (sigsR r) Γt).filter (·.1.fail)).all (fun w =>
      Qt.any (witDefinesAt R L (L.wkeys R) Γt Qt w.2.1.1 w.2.2.1.1 w.2.2.2.2.1
        (w.2.2.2.1.map Prod.fst))) &&
    (wits0Of r (dataOf r) Γt).all fun w => Qt.any (witDefines R L (L.wkeys R) Γt Qt w.2.2.1)

/-- Whether the reached calls read the witnesses that two function values differ (`wit`): where
each is that of a definition of the query that the check takes, at the link and at the link with
the refinements of results, which `linkCheck` may hold of instead. -/
def witFlag (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  witsAt R r { L with ur := [] } && witsAt R r (L.withRefs R r)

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
