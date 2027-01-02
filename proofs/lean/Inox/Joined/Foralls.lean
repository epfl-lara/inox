/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FlatLets
public import Inox.Joined.TypedData
public import Inox.Joined.OntoTypes
public import Inox.FLocal
public import Inox.LocalTyping
public import Inox.Joined.Witnesses
public import Inox.Joined.LiftLams
public import Inox.Joined.Typings
public import Inox.Joined.TypingsKind
public import Inox.Joined.DataKinds
public import Inox.Joined.AlphaTypes
public import Inox.Joined.RefinedVars
public import Inox.Subst
public import Inox.Joined.PropKinds
public import Inox.Joined.DetKinds
public import Inox.Joined.FalseProps
public import Inox.Joined.DropGuards
public import Inox.Joined.TruthVars
public import Inox.Joined.Decided
public import Inox.Truth
public import Inox.Lowered.Conjuncts
public import Inox.Lowered.KindLike
public import Inox.ArgTyping
public import Inox.Lowered.Split
public import Inox.Lowered.InvPredMono
public import Inox.Rules.LamCheck
public import Inox.Joined.LamTR
public import Inox.Joined.LamInstances
public import Inox.Joined.LamNames
public import Inox.Joined.ScopedTyping
public import Inox.Joined.BodySteps
public import Inox.Joined.TruthSteps
public import Inox.Joined.InlineBody
public import Inox.Joined.PlainSorts
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.TypedTy
public import Inox.Joined.ArgKeys
public import Inox.Lowered.PartsLow
public import Inox.Joined.NoStuck
public import Inox.Bridge.Tautologies
public import Inox.Joined.PropQueryLink
public import Inox.Joined.PropTruth
public import Inox.BagInput.Typed
public import Inox.ErasedCheck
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {Gs : Graph}

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Universal quantifiers that hold -/

/-- Whether a witness of the type `T'` is of the type `T`. -/
def witTyEq (T' T : Ty) : Bool := keptTy T && Inox.Lowered.tyEq 100 T' T

theorem kept_has {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {v : Value}
    {T : Ty} (h : WitV.WitV0 v T) : Has K Cd (primK T) v :=
  (has_primOf ⟨h.1, rfl⟩ (primOf_iff.mpr h)).1

/-- The types of `keptTy` are of the bridge. -/
theorem kept_frag {D : List Data} {T : Ty} (h : keptTy T = true) : FragTy D T := by
  cases T <;> simp [keptTy] at h <;> try trivial
  rename_i s w
  cases s <;> simp_all [FragTy]

theorem real_hasV {D : List Data} {n d : Int} (h0 : 0 < d)
    (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) : HasV D (.RealV n d) .RealType := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  have hc : Nat.Coprime n.natAbs d.toNat := by unfold Nat.Coprime; exact_mod_cast hg
  refine ⟨⟨n, d.toNat, by omega, hc⟩, rfl, ?_⟩
  simp only
  omega

/-- The values of the types of `keptTy` are of these types in the bridge. -/
theorem kept_hasV {D : List Data} {v : Value} {T : Ty} (h : WitV.WitV0 v T) : HasV D v T := by
  obtain ⟨hk, h⟩ := h
  cases T <;> simp only [keptTy, Bool.false_eq_true] at hk <;> cases v <;>
    simp [prim_has_type] at h <;> try trivial
  · exact real_hasV h.1 h.2
  · exact valid_chars_mem h
  · obtain ⟨⟨rfl, rfl⟩, h0, h1⟩ := h
    rw [pow2_eq_pow] at h1
    rename_i s w b
    cases s
    · exact ⟨rfl, rfl, by simpa using hk, h0, h1⟩
    · simp at hk

theorem tup_hasV {D : List Data} {Ts : List Ty} (hT : ∀ U ∈ Ts, keptTy U = true)
    (hf : (findTuple D (trTs D Ts)).isSome) {vs : List Value}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : HasV D (.TupleV vs) (.TupleType Ts) := by
  simp only [HasV, FragTy]
  refine ⟨⟨fragTys_iff.mpr fun U hU => kept_frag (hT U hU), hf⟩, ?_⟩
  clear hf
  induction h with
  | nil => trivial
  | @cons v U vs Us h1 _ ih =>
    exact ⟨kept_hasV h1, ih fun V hV => hT V (List.mem_cons_of_mem _ hV)⟩

theorem witTyEq_eq {T' T : Ty} (h : witTyEq T' T = true) : T' = T ∧ keptTy T = true := by
  simp only [witTyEq, Bool.and_eq_true] at h
  exact ⟨Inox.Lowered.tyEq_eq _ _ _ h.2, h.1⟩

/-- A variable of the query of the type `T` witnesses a parameter of the type `T'` of tuples of
types of `keptTy`, which Logos has a datatype of. -/
def witTupOk (D : List Data) : Ty → Ty → Bool
  | .TupleType Ts', .TupleType Ts => Ts'.length == Ts.length &&
      (Ts'.zip Ts).all (fun p => witTyEq p.1 p.2) &&
      Ts.all keptTy &&
      (findTuple D (trTs D Ts)).isSome
  | _, _ => false

/-- The type `T'` of a witness of sets or maps of primitive values (`collWit`) is the type `T` of the
variable of the query. -/
def witCollOk (T' T : Ty) : Bool :=
  (match T' with | .SetType _ | .MapType _ _ => true | _ => false) && Inox.Lowered.tyEq 100 T' T

theorem witTupOk_spec {D : List Data} {T' T : Ty} (h : witTupOk D T' T = true) :
    T' = T ∧ ∃ Ts, T = .TupleType Ts ∧
      (∀ U ∈ Ts, keptTy U = true) ∧ (findTuple D (trTs D Ts)).isSome := by
  unfold witTupOk at h
  split at h
  · next Ts' Ts =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hl, h1⟩, h2⟩, h3⟩ := h
    have h1 : Ts' = Ts := Inox.Lowered.list_eq_of_all (fun _ _ h => (witTyEq_eq h).1) hl h1
    subst h1
    exact ⟨rfl, Ts', rfl, h2, h3⟩
  · cases h


/-- The kinds of the components of a tuple of types of `keptTy`. -/
def tupKinds : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match witKind T, tupKinds Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- Whether a variable of the query of the type `T'` of tuples of types of `keptTy` is of the
type `T`. -/
def witTupEq : Ty → Ty → Bool
  | .TupleType Ts', .TupleType Ts => Ts'.length == Ts.length &&
      (Ts'.zip Ts).all (fun p => witTyEq p.1 p.2)
  | _, _ => false

theorem zip_self_mem {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → (a, a) ∈ l.zip l
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (zip_self_mem h)

theorem witTupEq_spec {T' T : Ty} (h : witTupEq T' T = true) :
    T' = T ∧ ∃ Ts, T = .TupleType Ts ∧ ∀ U ∈ Ts, keptTy U = true := by
  unfold witTupEq at h
  split at h
  · next Ts' Ts =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hl, h1⟩ := h
    have h2 := h1
    have h1 : Ts' = Ts := Inox.Lowered.list_eq_of_all (fun _ _ h => (witTyEq_eq h).1) hl h1
    subst h1
    exact ⟨rfl, Ts', rfl, fun U hU => (witTyEq_eq (h2 (U, U) (zip_self_mem hU))).2⟩
  · cases h

theorem tupKinds_spec {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {K : CMap} {C : Codes} :
    ∀ {Ts : List Ty} {ks : List LK} {vs : List Value}, tupKinds Ts = some ks →
      List.Forall₂ WitV.WitV0 vs Ts → Has T Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs CT
  | [], ks, [], hk, _ => by
    simp only [tupKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [VKs]⟩
  | U :: Us, ks, v :: vs, hk, .cons h1 h2 => by
    simp only [tupKinds] at hk
    split at hk
    · next k ks' hk1 hk2 =>
      simp only [Option.some.injEq] at hk
      subst hk
      obtain ⟨b2, b3⟩ := tupKinds_spec (T := T) (Cd := Cd) (K := K) (C := C) hk2 h2
      have := witV0_kind (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) hk1 h1
      exact ⟨.tupleCons this.1 b2, by simp only [VKs]; exact ⟨this.2.1, b3⟩⟩
    · cases hk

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
may stand for: those of `witKind`, tuples of these, or a sort without type arguments. -/
def uwitKind (nm : Id → List Ty → Id) : Ty → Option LK
  | .ADTType s [] => some (.data (nm s []))
  | .TupleType Ts => (tupKinds Ts).map .tuple
  | T => witKind T

/-- The entry of a typing symbol of `S.typSyms` for the type `T` of the input. -/
def _root_.Inox.Lowered.LSig.symOf (S : LSig) (T : Ty) : Option (Ty × LK × Id × Ty) := S.typSyms.find? fun e => tyEq 100 e.1 T

/-- The kind of the values of the type `T` of the input whose quantifiers the query guards by a typing symbol of
`S.typSyms`. -/
def _root_.Inox.Lowered.LSig.symKind (S : LSig) (T : Ty) : Option LK := (S.symOf T).map (·.2.1)

/-- The type is one of a datatype without type arguments, or of sets, bags or maps, or of tuples but for those of
`tupKinds`: the values that the program of the query types at it are all that is known of a variable of it. -/
def dataLike : Ty → Bool
  | .ADTType _ [] | .SetType _ | .BagType _ | .MapType _ _ => true
  | .TupleType Ts => (tupKinds Ts).isNone
  | _ => false

/-- The type is one of sets, bags or maps, or of tuples but for those of `tupKinds`. -/
def symSort : Ty → Bool
  | .SetType _ | .BagType _ | .MapType _ _ => true
  | .TupleType Ts => (tupKinds Ts).isNone
  | _ => false

theorem symSort_dataLike {T : Ty} (h : symSort T = true) : dataLike T = true := by
  cases T <;> first | rfl | exact h | cases h

/-- The kind of the values of a parameter of the type `T` of a universal quantifier of the input
that a variable of the query may stand for: those of `uwitKind`, or the wrappers that `W` gives
of a type parameter. -/
def pwitKind (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) : Ty → Option LK
  | .TypeParameter a => (W a).map fun (c, _) => .wrap (a, c)
  | .ADTType s (T :: Ts) => some (.data (nm s (erase_all (T :: Ts))))
  | T => uwitKind nm T

theorem uwitKind_kept {nm : Id → List Ty → Id} {T : Ty} (h : keptTy T = true) :
    uwitKind nm T = witKind T := by
  cases T <;> simp [keptTy] at h <;> rfl

theorem pwitKind_kept {W : Id → Option (Id × Id)} {nm : Id → List Ty → Id} {T : Ty}
    (h : keptTy T = true) : pwitKind W nm T = witKind T := by
  cases T <;> simp [keptTy] at h <;> rfl

/-- The variable of the query that `ω` matches with the parameter `x` of the type `T` of a
universal quantifier, where it may stand for it, with its kind, which `X` gives for the types that `pwitKind`
gives none for. -/
def uwitVar (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) (X : Ty → Option LK) (ω : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Id × LK) :=
  match ω.lookup x, (pwitKind W nm T).or (X T) with
  | some y, some k => some (y, k)
  | _, _ => none

/-- `Γ` under the parameters `ps` of a universal quantifier: each is the variable of the query
that stands for it, or isn't lowered. -/
def uwctx (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) (X : Ty → Option LK)
    (ω : List (Id × Id)) :
    List Param → Id → Option (Expr × LK)
  | [] => Γ
  | .Param x T :: ps =>
    bindCtx (uwctx Γ W nm X ω ps) x ((uwitVar W nm X ω x T).map fun (y, k) => (.Variable y, k))

/-- Whether a variable of the query of the type `T'` may stand for a parameter of the type
parameter `T`: `T'` is the datatype that `W` gives of its wrappers. -/
def wrapTyOk (W : Id → Option (Id × Id)) : Ty → Ty → Bool
  | .ADTType s' [], .TypeParameter a => match W a with
    | some (_, s) => s == s'
    | none => false
  | _, _ => false

/-- The value of the type parameter `a` whose integer a value of its wrapper wraps. -/
def unwrapV (a : Id) : Value → Value
  | .ADTV _ _ [.IntV i] => .GenericV a i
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
  | some T' => witTyEq T' T || dataTyOk M T' T || wrapTyOk W T' T || witTupEq T' T
  | none => false

/-- A value of the type `T` of `keptTy`. -/
def dflt : Ty → Value
  | .IntegerType => .IntV 0
  | .RealType => .RealV 0 1
  | .StringType => .StringV []
  | .BVType s w => .BVV s w 0
  | _ => .BoolV false

/-- The values of the parameters `ps` of a quantifier of the input: the values of the input that
`up` gives of the variables of the query that `ω` matches with them, in `vars`, or defaults. -/
def pick (up : Value → Value) (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) (X : Ty → Option LK) (ω : List (Id × Id))
    (vars : List Binding) : List Param → List Value
  | [] => []
  | .Param x T :: ps =>
    (match uwitVar W nm X ω x T with
      | some (y, k) => match lookup_var vars y with
        | .Ok v => match k with
          | .wrap w => unwrapV w.1 v
          | _ => up v
        | _ => dflt T
      | none => dflt T) :: pick up W nm X ω vars ps

/-- Whether the parameter `p` of a quantifier of the input is of a type of `pwitKind`, and matched with a variable of `tps` that may stand for it, which a parameter of a sort
must be. -/
def pickOk (M : List (Id × List Ty × Id)) (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) (X : Ty → Option LK)
    (ω : List (Id × Id))
    (tps : List (Id × Ty)) (p : Param) : Bool :=
  (pwitKind W nm (pparam p).2).isSome && match uwitVar W nm X ω (pparam p).1 (pparam p).2 with
    | some (y, _) => tyOk M W (tps.lookup y) (pparam p).2
    | none => (witKind (pparam p).2).isSome

/-- Whether `e` is the literal `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h; split at h <;> first | rfl | cases h

/-- The variables that a predicate of a domain of tuples sees, in order: its name, the index of
its component, from one, and its type, without refinements. -/
abbrev Binds := List (Id × Nat × Ty)

/-- Whether a type is the Booleans. -/
def isBoolTy : Ty → Bool
  | .BooleanType => true
  | _ => false

/-- The bases of the components `cs` of a domain of tuples, from the index `i`, and the predicates
of their refinements, with the variables that they see: the names `names` of the components
before them, then their own variable. -/
def domParts (names : Binds) (i : Nat) : List (Option Id × Ty) →
    Option (List Ty × List (Binds × Expr))
  | [] => some ([], [])
  | (n, T) :: cs => match refChainB T with
    | some (b, rs) =>
      match domParts (match n with
          | some y => names ++ [(y, i, b)]
          | none => names) (i + 1) cs with
      | some (bs, parts) =>
        some (b :: bs, rs.map (fun r => (names ++ [(r.1, i, b)], r.2)) ++ parts)
      | none => none
    | none => none

/-- The bases of the components of a type of tuples, maybe dependent, whose components are
refinements of the types of `keptTy`, and the predicates of their refinements
(`domParts`). -/
def tupDom : Ty → Option (List Ty × List (Binds × Expr))
  | .TupleType Ts => domParts [] 1 (Ts.map fun T => (none, T))
  | .SigmaType ps U => domParts [] 1 (ps.map (fun | .Param y T => (some y, T)) ++ [(none, U)])
  | _ => none

/-- The index and the type of the variable `z` among `bs`, the last one of that name. -/
def bindOf (z : Id) : Binds → Option (Nat × Ty)
  | [] => none
  | (y, i, b) :: bs => match bindOf z bs with
    | some r => some r
    | none => if y == z then some (i, b) else none

/-- `Γ` where the variables `bs` are the selections of their components from the variable `k`
of the query. -/
def selCtx (Γ : Id → Option (Expr × LK)) (k : Id) : Binds → Id → Option (Expr × LK)
  | [] => Γ
  | (y, i, b) :: bs =>
    selCtx (bindCtx Γ y ((witKind b).map fun k' => (.TupleSelect (.Variable k) (i : Int), k')))
      k bs

/-- `env` where the variables `bs` are their components of `vs`. -/
def bindsEnv (env : Env) (vs : List Value) : Binds → Env
  | [] => env
  | (y, i, _) :: bs => bindsEnv (env_bind env y ((vs[i - 1]?).getD (.IntV 0))) vs bs

/-- Whether the variables `bs` are of components of the bases `Ts`, of their types. -/
def bindsOk (Ts : List Ty) (bs : Binds) : Bool :=
  bs.all fun (_, i, b) => 1 ≤ i && match Ts[i - 1]? with
    | some T => witTyEq T b
    | none => false

/-- The parameter of `ps` that the variable `x` is passed to, among the arguments `es`. -/
def paramOf (ps : List Id) (es : List Expr) (x : Id) : Option Id :=
  ps.find? fun p => match (ps.zip es).lookup p with
    | some (.Variable y) => y == x
    | _ => false

/-- The kind of the values of `e`, where its variables are of the kinds `kd` and the predicates
`as` hold: an expression of `pkind`, an assumption of one of `as`, or a call, without type
arguments, of a function whose arguments are of `pkind` and whose body is of a kind, where its
parameters are of the kinds of the arguments and those of `as` that are of its arguments
hold. -/
def evalsB (S : LSig) : Nat → (Id → Option ValK) → List Expr → Expr → Option ValK
  | 0, _, _, _ => none
  | n + 1, kd, as, e => match pkind kd e with
    | some κ => some κ
    | none => match e with
      | .Assume c b => if as.any (exprEq 1000 c) then evalsB S n kd as b else none
      | .FunctionInvocation f [] es => match S.inl f with
        | some (ps, body) =>
          if ps.length == es.length && es.all (fun e => (pkind kd e).isSome) then
            evalsB S n (fun p => ((ps.zip es).lookup p).bind (pkind kd))
              (as.filterMap (renV (paramOf ps es))) body
          else none
        | none => none
      | _ => none

/-- Whether the predicate `p` of a refinement, whose variables are of the kinds `kd`, where the
predicates `as` hold, is lowered to the guard `g`, of the same value: one that has a value
(`evalsB`) is lowered to what it is lowered to (`lowersCheck`), and an assumption `assume c b`,
which is `b` where `c` holds, to `(ite c' b' false)`, as the typings of the script define it. -/
def gcheck (S : LSig) (kd : Id → Option ValK) (Γ : Id → Option (Expr × LK)) (as : List Expr)
    (p g : Expr) : Bool :=
  (evalsB S 8 kd as p == some .bool && lowersCheck S 1000 Γ p g .prim) ||
  (match p, g with
  | .Assume c b, .IfExpr c' b' (.BooleanLiteral false) =>
    gcheck S kd Γ as c c' && gcheck S kd Γ (c :: as) b b'
  | _, _ => false) ||
  -- an assumption of one of `as`, which Inox asserts on its own, lowered to its body
  match p with
  | .Assume c b => as.any (exprEq 1000 c) && gcheck S kd Γ as b g
  | _ => false

/-- The predicate `p` of a refinement, of the variable `z`, as one of the variable `y`. -/
def renTo (y : Id) (zp : Id × Expr) : Option Expr :=
  renV (fun x => if x = zp.1 then some y else none) zp.2

/-- Whether the predicates of a chain of refinements of the type `b` are lowered to their guards
(`gcheck`), each where the predicates `pre` before it hold, of which their guards `pg` are, where
the guard of each may be checked only where these guards hold (`unwrapGuard`). -/
def chainCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (W : Id → Option (Id × Id))
    (ω : List (Id × Id)) (b : Ty)
    (k : Id) : List (Id × Expr) → List Expr → List ((Id × Expr) × Expr) → Bool
  | _, _, [] => true
  | pre, pg, ((y, p), gi) :: rest =>
    gcheck S (varK y b) (uwctx Γ W S.instOf S.symKind ((y, k) :: ω) [.Param y b]) (pre.filterMap (renTo y)) p
      (unwrapGuard pg gi) &&
    chainCheck S Γ W ω b k (pre ++ [(y, p)]) (pg ++ [gi]) rest

/-- The types `T'` and `T` are the same up to the names of their bound variables, and have no free
variables. -/
def pairNil (T' T : Ty) : Bool :=
  match Inox.Rules.pairTypeFuel 200 [] T' T with
  | some (some []) => true
  | _ => false

/-- The expressions whose values are Booleans, where they have one: a conjunct of a conjunction
of them gets stuck only where the conjunction does. -/
def boolHead : Expr → Bool
  | .BooleanLiteral _ | .Not _ | .And _ | .Or _ | .Implies _ _ | .LessThan _ _ | .GreaterThan _ _
  | .LessEquals _ _ | .GreaterEquals _ _ | .Equals _ _ => true
  | _ => false

/-- What `boolHead` or `bx` tells to be a Boolean is one, where it has a value. -/
def BoolsOk (bx : Expr → Bool) (Gs : Graph) (O : Oracle) (P : Program) : Prop :=
  ∀ e, bx e = true → ∀ (fuel : Int) (env : Env) (v : Value),
    feval Gs O P fuel env e = .Ok v → ∃ c, v = .BoolV c

theorem andA_boolV {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, feval_andA A G O P fuel env es = .Ok v → ∃ c, v = .BoolV c
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact andA_boolV h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem orA_boolV {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, feval_orA A G O P fuel env es = .Ok v → ∃ c, v = .BoolV c
  | [], v, h => by rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_orA] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact orA_boolV h
    · cases h
    · cases h

theorem boolHead_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {v : Value} (hh : boolHead e = true) (hv : fevalA A G O P fuel env e = .Ok v) :
    ∃ c, v = .BoolV c := by
  cases e <;> simp only [boolHead, Bool.false_eq_true] at hh <;> rw [fevalA] at hv
  case And => exact andA_boolV hv
  case Or => exact orA_boolV hv
  all_goals (repeat' split at hv) <;> first | (cases hv; exact ⟨_, rfl⟩) | cases hv

/-- The bodies of quantifiers that `trueCheck` may read at an instance as holding: those whose
instances never get stuck, as propositions, whose evaluation doesn't decide them. Under
`PartialFunctions`, a quantifier holds where its instances get stuck, so an instance of another
body may not hold where the quantifier does; Inox then states it as holding unless it fails
(`(or body fails)`), where `fails` is defined by the failures of the calls of its instance, which
the rules of the certificate state and this reading doesn't follow. -/
def instSafe (body : Expr) : Bool := Inox.FMono.propForm body

theorem instSafe_ns {G : Graph} {O : Oracle} {P : Program} {env : Env} {ps : List Param}
    {vs : List Value} {body : Expr} (hb : instSafe body = true) :
    (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
      ¬ ∃ m, finstance G O P m env ps vs body = .Stuck := by
  rintro ⟨bs, hbs⟩ ⟨m, hm⟩
  obtain ⟨tys, vars⟩ := env
  simp only [finstanceA, hbs] at hm
  rw [Inox.FMono.feval_propForm hb] at hm
  cases hm

mutual
/-- The type mentions no types of function values. -/
def noFnIn : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ | .TypeParameter _ => true
  | .ADTType _ args => noFnsIn args
  | .RefinementType _ T _ => noFnIn T
  | .TupleType Ts => noFnsIn Ts
  | _ => false
/-- `noFnIn` of each type. -/
def noFnsIn : List Ty → Bool
  | [] => true
  | T :: Ts => noFnIn T && noFnsIn Ts
end

/-- Typed values of comparable types are equal to themselves: the equalities of the quotients of
the program satisfy their laws (`valueEq_self_of_laws`). -/
def SelfEqs (O : Oracle) (P : Program) : Prop :=
  ∀ bs v T, O.has_type P (.Env [] bs) v T = true →
    Inox.Quotient.cmpT (Inox.Quotient.cmpSorts P) false (erase T) = true → ∃ m, O.value_eq P m v v = .Ok true

/-- The bodies `b` of quantifiers over `ps` that `nx` gives have no instance in `env` that gets stuck,
at values that Inox gives the types of the parameters (such as those of `noStuck`, which may call
recursive functions), the oracle has no opaque closures where `nx` says so, and typed values of comparable types are
equal to themselves where it says so (`SelfEqs`). -/
def NoStuckAt (nx : QInsts) (G : Graph) (O : Oracle) (P : Program) (env : Env) : Prop :=
  (∀ ps b vs, nx.ok ps b = true →
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
    ¬ ∃ m, finstance G O P m env ps vs b = .Stuck) ∧ (nx.fns = true → O.NoOpaque P) ∧
    (nx.selfEq = true → SelfEqs O P)

/-- No body. -/
def noNx : QInsts := ⟨fun _ _ => false, false, false⟩

theorem noStuckAt_none {G : Graph} {O : Oracle} {P : Program} {env : Env} :
    NoStuckAt noNx G O P env := ⟨fun _ _ _ h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h)⟩

/-- No body, where typed values of comparable types are equal to themselves if `se`. -/
def selfNx (se : Bool) : QInsts := ⟨fun _ _ => false, false, se⟩

theorem noStuckAt_self {G : Graph} {O : Oracle} {P : Program} {env : Env} {se : Bool}
    (h : se = true → SelfEqs O P) : NoStuckAt (selfNx se) G O P env :=
  ⟨fun _ _ _ h => (nomatch h), fun h => (nomatch h), h⟩

/-- `instSafe_ns`, or the body is one of `nx`, or the input is total. -/
theorem instOk_ns {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hC : Ctors Ps P S)
    {env : Env} {ps : List Param} {vs : List Value} {body : Expr} {nx : QInsts}
    (h : (S.total || instSafe body || nx.ok ps body) = true) (hNx : NoStuckAt nx G O Ps env)
    (hcap : O.params_have_types Ps (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) :
    partialFns Ps = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
      ¬ ∃ m, finstance G O Ps m env ps vs body = .Stuck := by
  intro hp
  cases ht : S.total
  · simp only [ht, Bool.false_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact instSafe_ns h
    · exact fun _ => hNx.1 ps body vs h hcap
  · rw [hC.totalP ht] at hp; cases hp

/-- The instances of a quantifier that `trueCheck` reads don't get stuck: the body can't, or the
instance at hand doesn't. -/
theorem instSk_ns {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hC : Ctors Ps P S)
    {env : Env} {ps : List Param} {vs : List Value} {body : Expr} {sk : Bool}
    {nx : QInsts}
    (h : (sk && S.quants || S.total || instSafe body || nx.ok ps body) = true) (hNx : NoStuckAt nx G O Ps env)
    (hcap : O.params_have_types Ps (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true)
    (hs : sk = true → S.isPartial = true → partialFns Ps = true → ∀ tys vars bs, env = .Env tys vars →
      bind_all (param_ids ps) vs = .Ok bs →
      ¬ ∃ m, feval G O Ps m (.Env tys (append_env bs vars)) body = .Stuck) :
    partialFns Ps = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
      ¬ ∃ m, finstance G O Ps m env ps vs body = .Stuck := by
  intro hp
  cases sk with
  | false => exact instOk_ns hC (by simpa using h) hNx hcap hp
  | true =>
    cases hq : S.quants with
    | false => exact instOk_ns hC (by simpa [hq] using h) hNx hcap hp
    | true =>
      rintro ⟨bs, hbs⟩ ⟨m, hm⟩
      obtain ⟨tys, vars⟩ := env
      simp only [finstanceA, hbs] at hm
      exact hs rfl (hC.part_of_quants hq hp) hp tys vars bs rfl hbs ⟨m, hm⟩

/-- The call of the typing function that a quantifier of the query is guarded with for the parameter `p` of the
quantifier of the input, of an instance of a datatype whose typing function `S.typFns` has, at the variable
of `tps` that `ω` matches with `p`. -/
def typDataGuard (S : LSig) (ω : List (Id × Id)) (tps : List (Id × Ty)) (p : Param) : Option Expr :=
  match ω.lookup (pparam p).1, typFnOf S.typFns (pparam p).2 with
  | some k, some (g, s') =>
    if (match tps.lookup k with
        | some T' => tyEq 100 T' (.ADTType s' [])
        | none => false) && ((pparam p).2 matches .ADTType _ _) then
      some (.FunctionInvocation g [] [.Variable k]) else none
  | _, _ => none

/-- The call of the typing symbol of `S.typSyms` that a quantifier of the query is guarded with for the parameter
`p` of the quantifier of the input, at the variable of `tps` that `ω` matches with `p`. -/
def typSymGuard (S : LSig) (ω : List (Id × Id)) (tps : List (Id × Ty)) (p : Param) : Option Expr :=
  match ω.lookup (pparam p).1, S.symOf (pparam p).2 with
  | some k, some (_, K, g, A) =>
    if (tps.lookup k).any (tyEq 100 · A) && symSort A && !(K matches .wrap _) &&
        (pwitKind S.wraps S.instOf (pparam p).2).isNone then
      some (.FunctionInvocation g [] [.Variable k]) else none
  | _, _ => none

/-- The call that a quantifier of the query is guarded with for the parameter `p` of the quantifier of the input: of a
typing function (`typDataGuard`) or of a typing symbol (`typSymGuard`). -/
def typGuard (S : LSig) (ω : List (Id × Id)) (tps : List (Id × Ty)) (p : Param) : Option Expr :=
  (typDataGuard S ω tps p).or (typSymGuard S ω tps p)

/-- The type of `e`, a variable of `tps` whose type is of `dataLike`, or a component of a tuple in one. -/
def tpsPart (tps : List (Id × Ty)) : Expr → Option Ty
  | .Variable k => (tps.lookup k).filter dataLike
  | .TupleSelect a i => match tpsPart tps a with
    | some (.TupleType Ts) => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | _ => none
  | _ => none

/-- `c` is a literal, or the call of a typing function of `S.typFns` or of a typing symbol of `S.typSyms` at a part
of a variable of `tps`: it has a Boolean value. -/
def typPartGuard (S : LSig) (tps : List (Id × Ty)) : Expr → Bool
  | .BooleanLiteral _ => true
  | .FunctionInvocation g [] [a] => (tpsPart tps a).any fun A =>
    S.typFns.any (fun t => t.2.1 == g && tyEq 100 A (.ADTType t.2.2 [])) ||
      S.typSyms.any (fun t => t.2.2.1 == g && tyEq 100 A t.2.2.2)
  | _ => false

/-- `c` is a guard of `typPartGuard`, or a conjunction of ones, `n` deep. -/
def typPartGuards (S : LSig) (tps : List (Id × Ty)) : Nat → Expr → Bool
  | n + 1, .And gs => gs.all (typPartGuards S tps n)
  | _, c => typPartGuard S tps c

/-- The parts of a quantifier and of the implication that the body of its counterpart in the query is. -/
def guardedParts : Expr → Expr → Option (List Param × Expr × Expr × Expr)
  | .Forall ps body, .Implies g b' => some (ps, body, g, b')
  | _, _ => none

theorem guardedParts_eq {e b' : Expr} {ps : List Param} {body g b'' : Expr}
    (h : guardedParts e b' = some (ps, body, g, b'')) : e = .Forall ps body ∧ b' = .Implies g b'' := by
  unfold guardedParts at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The guard `g` of a quantifier of the query guards each parameter of `ps` that no variable of the query may
stand for otherwise (`pickOk`) by the call of its typing function (`typGuard`), and nothing else. -/
def typGuarded (S : LSig) (M : List (Id × List Ty × Id)) (ω : List (Id × Id)) (tps : List (Id × Ty))
    (ps : List Param) (g : Expr) : Bool :=
  ps.all (fun p => pickOk M S.wraps S.instOf S.symKind ω tps p ||
    (typGuard S ω tps p).any fun c => (guardConjs g).any (Inox.Lowered.exprEq 100 · c)) &&
  (guardConjs g).all fun c => ps.any fun p => (typGuard S ω tps p).any (Inox.Lowered.exprEq 100 c ·)

/-- Whether `e`, where it holds, is lowered to `b'`, which then holds, where the variables `tps`
of the query, which its quantifiers bind, are the parameters of the quantifiers of `e` that `ω`
matches with them. A quantifier of one parameter may also be lowered to `(=> true b')`, where
`b'` is its body at a variable of `tps`, as Inox lowers a quantifier to its instance at a
skolem, and a call of a function without type arguments to what its body is lowered to. With `sk`,
`b'` holds unless it gets stuck, as an instance of a quantifier of the query may under
`PartialFunctions`: the bodies of the quantifiers of `e` may then get stuck, where what they are
lowered to does (`true_stuck`). A proposition may also be lowered as `Px` says. -/
def trueCheck (S : LSig) (sk : Bool) (Px : (Id → Option (Expr × LK)) → Expr → Expr → Bool)
    (M : List (Id × List Ty × Id)) (ω : List (Id × Id))
    (tps : List (Id × Ty)) (nx : QInsts) : Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, b' => (lowersCheck S 1000 Γ e b' .prim ||
    Inox.FMono.propForm e && Px Γ e b') ||
    (match e, b' with
      | .Forall [.Param x _] _, .Implies (.BooleanLiteral true) b'' =>
        tps.any fun (k, _) => trueCheck S sk Px M ((x, k) :: ω) tps nx n Γ e b''
      | .FunctionInvocation f [] es, b' => match S.inl f with
        | some (ps, body) => S.baseTy && ps.length == es.length &&
          (!sk || S.total || es.all fun a => totalB 1000 Γ a .any) &&
          trueCheck S sk Px M ω tps noNx n (inlineCtx Γ ps es) body b'
        | none => false
      | _, _ => false) ||
    (match e, b' with
    | .Forall ps body, b' =>
      (sk && S.quants || S.total || instSafe body || nx.ok ps body) && ps.all (pickOk M S.wraps S.instOf S.symKind ω tps) &&
        trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω ps) body b'
    | .Implies p q, .Or (na :: bs) =>
      lowersCheck S 1000 Γ (.Not p) na .any && trueCheck S sk Px M ω tps nx n Γ (.Or [q]) (.Or bs)
    | .Or [q], .Or [b''] => (!sk || S.total || lowersCheck S 1000 Γ q b'' .prim) &&
      trueCheck S sk Px M ω tps nx n Γ q b''
    | .Or [q], .Or bs => (!sk || S.total || lowersCheck S 1000 Γ q (.Or bs) .prim) &&
      trueCheck S sk Px M ω tps nx n Γ q (.Or bs)
    | .Or (a :: qs), .Or (a' :: bs) =>
      lowersCheck S 1000 Γ a a' .any && trueCheck S sk Px M ω tps nx n Γ (.Or qs) (.Or bs)
    | _, _ => false) ||
    -- a quantifier over refinements of a type of `keptTy`, lowered to one over that type whose
    -- body is guarded by what the predicate of the refinement is lowered to
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, refChainB T with
      | some k, some (b, rs) => (sk && S.quants || S.total || instSafe body || nx.ok [.Param x T] body) && pickOk M S.wraps S.instOf S.symKind ω tps (.Param x b) &&
          !rs.isEmpty && rs.all (fun a => truthOk S a.2) &&
          (chainGuards rs g).length == rs.length &&
          chainCheck S Γ S.wraps ω b k [] [] (rs.zip (chainGuards rs g)) &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x b]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over refinements of a type of `keptTy`, lowered to one over the type whose
    -- body is guarded by the typing symbol of its type
    (match e, b' with
    | .Forall [.Param x T] body, .Implies (.FunctionInvocation t [] [.Variable k']) b'' =>
      match ω.lookup x, S.tysI t with
      | some k, some T' => (sk && S.quants || S.total || instSafe body || nx.ok [.Param x T] body) && match refChainB T' with
        | some (b, _) => k' == k &&
          pairNil T' T && pickOk M S.wraps S.instOf S.symKind ω tps (.Param x b) &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x b]) body b''
        | none => false
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier with parameters of instances of datatypes with refined type arguments or invariants, or
    -- that hold values of quotients, lowered to one over their datatypes of Logos whose body is guarded by the
    -- calls of their typing functions
    (match guardedParts e b' with
    | some (ps, body, g, b'') =>
      (sk && S.quants || S.total || instSafe body || nx.ok ps body) && typGuarded S M ω tps ps g &&
        trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω ps) body b''
    | none => false) ||
    -- a quantifier whose body is guarded by typings of parts of its variables too, which its other guards entail
    (match e, b' with
    | .Forall ps body, .Implies g b'' => typPartGuards S tps 10 g &&
        trueCheck S sk Px M ω tps nx n Γ (.Forall ps body) b''
    | _, _ => false) ||
    -- a quantifier over a sort with an invariant, lowered to one over the datatype of the sort whose
    -- body is guarded by what the invariant is lowered to, where it always has a value
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, S.invSorts.find? (fun e => tyEq 100 e.1 T) with
      | some k, some (.ADTType s Ts, f, s') => (sk && S.quants || S.total || instSafe body) &&
          (match tps.lookup k with
            | some T' => tyEq 100 T' (.ADTType s' [])
            | none => false) &&
          isBoolK (dkind S S.shapes 100
            (fun z => if z = x then some (.data (S.instOf s (erase_all Ts))) else none)
            (fun z => if z = x then S.shapes (S.instOf s (erase_all Ts)) else none)
            (.FunctionInvocation f Ts [.Variable x])) &&
          truthOk S (.FunctionInvocation f Ts [.Variable x]) &&
          lowersCheck S 1000 (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x T])
            (.FunctionInvocation f Ts [.Variable x]) g .prim &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x T]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- a quantifier over refinements by `true`, lowered to one over the type that they refine
    -- without a guard
    (match e with
    | .Forall [.Param x T] body =>
      match ω.lookup x, refChainB T with
      | some _, some (b, rs) => (sk && S.quants || S.total || instSafe body || nx.ok [.Param x T] body) && pickOk M S.wraps S.instOf S.symKind ω tps (.Param x b) &&
          rs.all (fun a => isTrueLit a.2) &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x b]) body b'
      | _, _ => false
    | _ => false) ||
    -- a quantifier over a type of tuples, maybe dependent, of refinements of the integers or the
    -- Booleans, lowered to one over the tuples whose body is guarded by what the predicates of
    -- the refinements are lowered to, at the selections of the components
    (match e, b' with
    | .Forall [.Param x T] body, .Implies g b'' =>
      match ω.lookup x, tupDom T with
      | some k, some (bs, parts) =>
        (sk && S.quants || S.total || instSafe body || nx.ok [.Param x T] body) && pickOk M S.wraps S.instOf S.symKind ω tps (.Param x (.TupleType bs)) && !parts.isEmpty &&
          parts.all (fun a => truthOk S a.2) &&
          (chainGuards parts g).length == parts.length &&
          (parts.zip (chainGuards parts g)).all (fun a => bindsOk bs a.1.1 &&
            gcheck S (fun z => (bindOf z a.1.1).map fun q => valKOf q.2) (selCtx Γ k a.1.1) [] a.1.2 a.2) &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x (.TupleType bs)]) body b''
      | _, _ => false
    | _, _ => false) ||
    -- one whose predicates are `true`, lowered to one over the tuples without a guard
    (match e with
    | .Forall [.Param x T] body =>
      match ω.lookup x, tupDom T with
      | some _, some (bs, parts) =>
        (sk && S.quants || S.total || instSafe body || nx.ok [.Param x T] body) && pickOk M S.wraps S.instOf S.symKind ω tps (.Param x (.TupleType bs)) &&
          parts.all (fun a => isTrueLit a.2) &&
          trueCheck S sk Px M ω tps noNx n (uwctx Γ S.wraps S.instOf S.symKind ω [.Param x (.TupleType bs)]) body b'
      | _, _ => false
    | _ => false) ||
    -- a quantifier a parameter of which `ω` doesn't match, as one where it matches a variable
    -- of `tps`, at which it holds (one reached through the inlined body of a call)
    match e with
    | .Forall ps _ => match (param_ids ps).find? (fun x => (ω.lookup x).isNone) with
      | some x => tps.any fun (k, _) => trueCheck S sk Px M ((x, k) :: ω) tps nx n Γ e b'
      | none => false
    | _ => false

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

/-- A quantifier that holds has instances, at values that aren't determined not to be of the types of
its parameters, that hold, but for those that get stuck under `PartialFunctions`. -/
theorem forall_true_open {G : Graph} {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} {fuel : Int} {env : Env} {ps : List Param} {body : Expr}
    (h : ftruth G O P fuel env (.Forall ps body) = .Ok true) :
    ∀ vs, ¬O.DetC QEquiv.SQ
        (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) false →
      (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
        ¬ ∃ m, finstance G O P m env ps vs body = .Stuck) →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h
  refine fun vs hvs => (Inox.FLocal.asmC_true_iff hO).1 h vs fun ⟨β, hβ⟩ => ?_
  cases β with
  | true => exact hTW.detC _ _ hβ
  | false => exact absurd hβ hvs

/-- A quantifier that holds has instances, at values of the types of its parameters, that
hold, but for those that get stuck under `PartialFunctions`. -/
theorem forall_true {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {ps : List Param} {body : Expr}
    (h : ftruth G O P fuel env (.Forall ps body) = .Ok true) :
    ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
        ¬ ∃ m, finstance G O P m env ps vs body = .Stuck) →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h
  exact fun vs hvs => (Inox.FLocal.asmC_true_iff hO).1 h vs fun _ => hvs

/-- A universal quantifier holds where its body does at the values of the types of its
parameters, but for those where it gets stuck under `PartialFunctions`, where the typing of its
parameters is determined. -/
theorem forall_of_live {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {env : Env} {ps : List Param} {body : Expr}
    (hw : ∀ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps))
    (h : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
        ¬ ∃ m, finstance G O P m env ps vs body = .Stuck) →
      ∃ m, ftinstance G O P m env ps vs body = .Ok true) (fuel : Int) :
    ftruth G O P fuel env (.Forall ps body) = .Ok true :=
  (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
    ((Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => h vs (hvs (hw vs)) hns)

/-- Whether `T` is a sort of the query, without type arguments, whose typing `qd` says is
well-founded. -/
def qdTy (qd : Id → Bool) : Ty → Bool
  | .ADTType s [] => qd s
  | _ => false

/-- Whether `T` is a type of tuples of integers or Booleans. -/
def tupTy : Ty → Bool
  | .TupleType Ts => (tupKinds Ts).isSome
  | _ => false

theorem wf_tupTys {O : Oracle} {P : Program} :
    ∀ (Ts : List Ty) (env : Env) (vs : List Value), (tupKinds Ts).isSome = true →
      O.WF (.have_types P env vs Ts)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | T :: Ts, env, v :: vs, h => by
    simp only [tupKinds] at h
    split at h
    · next k ks hk1 hk2 =>
      have h1 : O.Det (.has_type P env v T) (prim_has_type v T) :=
        Oracle.Det.leaf fun qa _ => rhs_kept qa (witKind_spec hk1).1
      exact wf_have_types_cons h1 fun _ => wf_tupTys Ts env vs (by simp [hk2])
    · simp at h

theorem wf_tupTy {O : Oracle} {P : Program} {env : Env} {v : Value} {T : Ty}
    (hT : tupTy T = true) : O.WF (.has_type P env v T) := by
  cases T <;> simp only [tupTy, Bool.false_eq_true] at hT
  rename_i Ts
  cases v
  case TupleV vs =>
    have h := wf_tupTys (O := O) (P := P) Ts env vs hT
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      rw [h.agree hqa Oracle.consistent_detAnswer]
  all_goals wf_leaf

/-- Whether `T` is the sort of a typing symbol of `ss` (`LSig.typSyms`). -/
def symTy (ss : List (Ty × LK × Id × Ty)) (T : Ty) : Bool := ss.any fun e => tyEq 100 e.2.2.2 T

/-- The typing of values of parameters of integers, Booleans, sorts or types of typing symbols
`ss` whose typing is well-founded is well-founded. -/
theorem wf_params_qs {O : Oracle} (hO : O.Sound) {P : Program} {qd : Id → Bool}
    {ss : List (Ty × LK × Id × Ty)} (hSW : ∀ e ∈ ss, ∀ env v, O.WF (.has_type P env v e.2.2.2))
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) :
    ∀ (ps : List Param) (env : Env) (vs : List Value),
      ps.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2 ||
        tupTy (pparam p).2 || symTy ss (pparam p).2) = true →
      O.WF (.params_have_types P env vs ps)
  | [], _, [], _ | [], _, _ :: _, _ | _ :: _, _, [], _ => by wf_leaf
  | .Param x T :: ps, env, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, pparam] at h
    have hw : O.WF (.has_type P env v T) := by
      rcases h.1 with ((hk | hq) | ht) | hs
      · exact Oracle.WF.intro fun qa _ => by
          rw [rhs_kept qa (witKind_isSome.symm.trans hk),
            rhs_kept _ (witKind_isSome.symm.trans hk)]
      · cases T <;> simp only [qdTy, Bool.false_eq_true] at hq
        rename_i s args
        cases args with
        | nil => exact hQW s hq env v
        | cons _ _ => simp at hq
      · exact wf_tupTy ht
      · obtain ⟨e, he, hT⟩ := List.any_eq_true.mp hs
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        exact hT ▸ hSW e he env v
    exact wf_params_cons (hO.det_answer hw) fun _ => wf_params_qs hO hSW hQW ps _ vs h.2

/-- The typing of values of parameters of integers, Booleans or sorts whose typing is
well-founded is well-founded. -/
theorem wf_params_qd {O : Oracle} (hO : O.Sound) {P : Program} {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) (ps : List Param) (env : Env)
    (vs : List Value) (h : ps.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2 ||
      tupTy (pparam p).2) = true) : O.WF (.params_have_types P env vs ps) :=
  wf_params_qs hO (ss := []) (by simp) hQW ps env vs (by simpa [symTy] using h)

/-- A disjunction holds where its first disjunct does, or where it is false and the others
hold. -/
theorem or_cons_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true)) :
    feval G O P f env a = .Ok (.BoolV true) ∨
      (feval G O P f env a = .Ok (.BoolV false) ∧ feval G O P f env (.Or as) = .Ok (.BoolV true)) := by
  have h' : feval_or G O P f env (a :: as) = .Ok (.BoolV true) := by simpa only [fevalA] using h
  rw [feval_orA] at h'
  unfold feval_boolA at h'
  cases he : feval G O P f env a with
  | Ok v =>
    rw [he] at h'
    cases v
    case BoolV b =>
      cases b
      · exact .inr ⟨rfl, by simpa only [fevalA, Bool.false_eq_true, dite_false] using h'⟩
      · exact .inl rfl
    all_goals simp at h'
  | Stuck => rw [he] at h'; simp at h'
  | OutOfFuel => rw [he] at h'; simp at h'

theorem or_cons_of_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [fevalA]
  rw [feval_orA]
  simp [feval_boolA, h]

theorem or_cons_of_false {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV false))
    (hs : feval G O P f env (.Or as) = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [fevalA] at hs ⊢
  rw [feval_orA]
  simp [feval_boolA, h, hs]

theorem feval_implies_bool {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : feval G O P fuel env (.Implies a b) = .Ok v) :
    ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  repeat' (first | split at h | (cases h; exact ⟨_, rfl⟩) | (cases h))

theorem witV_typed {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := by
  refine hO.has_type_of_det ?_
  unfold WitV at h
  split at h
  · next vs Ts =>
    have hd : O.Det (.have_types Q E vs Ts) true := by
      induction h with
      | nil => exact Oracle.Det.have_types_nil
      | cons h1 _ ih => exact Oracle.Det.have_types_cons (witV0_det h1) ih
    exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hd
  · exact witV0_det h

theorem witV_has {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (_hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type Q E v T = true := witV_typed hO h

theorem has_witV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (witKind T).isSome = true) : WitV v T :=
  have hk := witKind_isSome.symm.trans hk
  (witV_kept hk).mpr (witV0_of_has hO hk h)

theorem dflt_witV0 {T : Ty} (hk : keptTy T = true) : WitV.WitV0 (dflt T) T := by
  refine ⟨hk, ?_⟩
  cases T <;> simp [keptTy] at hk <;> try rfl
  · have ha : Inox.Semantics.abs (0 : Int) = 0 := by decide
    have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
    have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
    simp [dflt, prim_has_type, ha, hg]
  · simp [dflt, prim_has_type, Inox.Steps.Drop.pow2_pos]

theorem dflt_witV {T : Ty} (hk : (witKind T).isSome = true) : WitV (dflt T) T :=
  have hk := witKind_isSome.symm.trans hk
  (witV_kept hk).mpr (dflt_witV0 hk)

/-- The default values of the components of a tuple that witnesses a parameter. -/
def dfltT : Ty → Value
  | .TupleType Ts => .TupleV (Ts.map dflt)
  | T => dflt T

theorem tup_dflt {Ts : List Ty} (hT : ∀ U ∈ Ts, keptTy U = true) :
    List.Forall₂ WitV.WitV0 (Ts.map dflt) Ts := by
  induction Ts with
  | nil => exact .nil
  | cons U Us ih =>
    exact .cons (dflt_witV0 (hT U (by simp))) (ih fun V hV => hT V (List.mem_cons_of_mem _ hV))

/-- A value of the type `T` of a variable of the query that a universal quantifier binds: of
`WitV`, or of a type of `dataLike` that the program `Q` types it of. -/
def UWitV (O : Oracle) (Q : Program) (v : Value) (T : Ty) : Prop :=
  WitV v T ∨ dataLike T = true ∧ ∃ E, O.has_type Q E v T = true

/-- The values of the input that `up` gives of values of the query: primitive values are
themselves, and a value of a sort of the program `P` of the query that `M` matches with a sort of
the input is lowered from one of that sort, of its kind. -/
structure UpOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (up : Value → Value) (M : List (Id × List Ty × Id))
    (CT : DCodes := DCodes.all) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  data : ∀ v' s Ts s' E E', (s, Ts, s') ∈ M → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    O.has_type Ps E (up v') (.ADTType s Ts) = true ∧
      Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') ∧
      VK S.cmap C (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') v' CT
  /-- a value of the query of the datatype of the wrappers of a type parameter wraps an
  integer -/
  wrap : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
    ∃ i, v' = .ADTV c [] [.IntV i]
  /-- tuples of primitive values are themselves -/
  tuple : ∀ vs, (∀ v ∈ vs, IsPrim v = true) → up (.TupleV vs) = .TupleV vs
  /-- the calls of the typing functions at values of their datatypes have Boolean values -/
  total : ∀ v' T g s' E tenv, (T, g, s') ∈ S.typFns → O.has_type P E v' (.ADTType s' []) = true →
    ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] tenv [v'] = .Ok (.BoolV b)
  /-- a value of the datatype of a typing function that holds of it is lowered from one of the
  type of the typing function -/
  guarded : ∀ v' T g s' E E', (T, g, s') ∈ S.typFns → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    (∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
    O.has_type Ps E (up v') T = true ∧
      Has S.kinds Cd (fieldKindOfTy S.instOf T) (up v') ∧ VK S.cmap C (fieldKindOfTy S.instOf T) (up v') v' CT
  /-- the program of the query types tuples as tuples of values that it types -/
  tuples : ∀ v Ts E, O.has_type P E v (.TupleType Ts) = true →
    ∃ vs, v = .TupleV vs ∧ List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts
  /-- the typing of the values of the sorts of the typing symbols is well-founded -/
  symWF : ∀ e ∈ S.typSyms, ∀ env v, O.WF (.has_type P env v e.2.2.2)
  /-- the calls of the typing symbols of `S.typSyms` at values of their sorts have Boolean values -/
  symTotal : ∀ v' T k g A E tenv, (T, k, g, A) ∈ S.typSyms → O.has_type P E v' A = true →
    ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] tenv [v'] = .Ok (.BoolV b)
  /-- a value of the sort of a typing symbol of `S.typSyms`, one of `symSort`, that holds of it is lowered from one of the type of
  the symbol -/
  symGuarded : ∀ v' T k g A E E', (T, k, g, A) ∈ S.typSyms → symSort A = true → env_types E = [] → O.has_type P E' v' A = true →
    (∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
    O.has_type Ps E (up v') T = true ∧ Has S.kinds Cd k (up v') ∧ VK S.cmap C k (up v') v' CT
  /-- a value of the query of the datatype of a sort with an invariant is lowered from one of the
  kind of the sort, and of the sort where the invariant evaluates to `true` at it -/
  inv : ∀ v' s Ts f s' E E', (.ADTType s Ts, f, s') ∈ S.invSorts → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    ((∃ m, fcall noGraph O Ps m f Ts [] [up v'] = .Ok (.BoolV true)) →
      O.has_type Ps E (up v') (.ADTType s Ts) = true) ∧
      Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') ∧
      VK S.cmap C (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') v' CT
  /-- `S.shapes` has all the constructors of the values of each instance of a datatype -/
  shapes : ShapesAll S Ps S.shapes
  /-- every integer stands for a function value of a type of `qfn` -/
  code : ∀ T g, S.qfn T = some g → ∀ E i, env_types E = [] → ∃ u,
    O.has_type Ps E u T = true ∧ Has S.kinds Cd (.code g) u ∧ VK S.cmap C (.code g) u (.IntV i) CT

/-- The values `vs` of the parameters `ps` are of the kinds of the variables of the query that
stand for them, in `vars`, and lowered to their values. -/
def UOk (K : CMap) (C : Codes) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (W : Id → Option (Id × Id)) (nm : Id → List Ty → Id) (X : Ty → Option LK) (ω : List (Id × Id))
    (vars : List Binding) (CT : DCodes) : List Param → List Value → Prop
  | .Param x U :: ps, v :: vs => (∀ y k, uwitVar W nm X ω x U = some (y, k) → Has T Cd k v ∧
      ∃ v', VK K C k v v' CT ∧ lookup_var vars y = .Ok v') ∧ UOk K C T Cd W nm X ω vars CT ps vs
  | _, _ => True

/-- The value `up` gives of the variable of the query that `ω` matches with the parameter is of the type of the
parameter, which its kind is lowered to the value of the variable at. -/
def PickG (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (up : Value → Value)
    (ω : List (Id × Id)) (vars : List Binding) (p : Param) : Prop :=
  ∃ k K v, uwitVar S.wraps S.instOf S.symKind ω (pparam p).1 (pparam p).2 = some (k, K) ∧
    (K matches .wrap _) = false ∧
    lookup_var vars k = .Ok v ∧ (∀ E, env_types E = [] → O.has_type Ps E (up v) (pparam p).2 = true) ∧
      Has S.kinds Cd K (up v) ∧ VK S.cmap C K (up v) v CT

theorem witV0s_prim : ∀ {vs : List Value} {Ts : List Ty}, List.Forall₂ WitV.WitV0 vs Ts →
    ∀ v ∈ vs, IsPrim v = true
  | _, _, .cons h _, _, .head _ => witV0_prim h
  | _, _, .cons _ hr, v, .tail _ hv => witV0s_prim hr v hv

/-- `pick` gives values of the types of the parameters, which the variables of the query stand for, where
these are guarded by the typings of the values (`PickG`) or may stand for any. -/
theorem pick_specG {G : Graph} {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hU : UpOk G O Ps Q S C Cd up M CT) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] →
      (∀ p ∈ ps, pickOk M S.wraps S.instOf S.symKind ω tps p = true ∨ PickG O Ps S C Cd CT up ω vars p) →
      O.params_have_types Ps E (pick up S.wraps S.instOf S.symKind ω vars ps) ps = true ∧
        UOk S.cmap C S.kinds Cd S.wraps S.instOf S.symKind ω vars CT ps (pick up S.wraps S.instOf S.symKind ω vars ps)
  | [], E, _, _ => ⟨hO.params_of_det Oracle.Det.params_nil, by simp [UOk]⟩
  | .Param x T :: ps, E, hty, h => by
    have hp := h _ (.head _)
    have hr := fun p hp => h p (.tail _ hp)
    -- the value of the parameter, of its type, and what it stands for
    have hhead : ∃ v, pick up S.wraps S.instOf S.symKind ω vars (.Param x T :: ps) = v :: pick up S.wraps S.instOf S.symKind ω vars ps ∧
        O.has_type Ps E v T = true ∧ ∀ y k, uwitVar S.wraps S.instOf S.symKind ω x T = some (y, k) →
          Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ lookup_var vars y = .Ok v' := by
      rcases hp with hp | ⟨k, K, v, hv, hm, hl, h1, h2, h3⟩
      swap
      · refine ⟨up v, ?_, h1 E hty, fun y' k' h => ?_⟩
        · simp only [pparam] at hv
          simp only [pick, hv, hl]
          cases K <;> first | rfl | simp at hm
        · simp only [pparam] at hv h2 h3
          rw [hv] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨h2, v, h3, hl⟩
      simp only [pickOk, pparam, Bool.and_eq_true] at hp
      obtain ⟨hpw, hw⟩ := hp
      cases hv : uwitVar S.wraps S.instOf S.symKind ω x T with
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
          obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hpw
          rw [hk0, Option.some_or, Option.some.injEq] at hk1
          subst hk1
          have hk1 := hk0
          cases heq : tps.lookup y1 with
          | none => simp [tyOk, heq] at hw
          | some T' =>
          simp only [tyOk, heq, Bool.or_eq_true] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hw
            rw [pwitKind_kept hT] at hk1
            obtain ⟨v, hl, hwv⟩ := htps y1 T' heq (by rw [uwitKind_kept hT, hk1]; simp)
            have hwv' : WitV v T' := by
              rcases hwv with hwv | ⟨hd, _⟩
              · exact hwv
              · cases T' <;> simp [dataLike, keptTy] at hd hT
            have hw0 := (witV_kept hT).mp hwv'
            have hp := witV0_prim hw0
            have hk := (witKind_spec hk1).2
            refine ⟨v, ?_, witV_has hO hTW hwv', fun y' k' h => ?_⟩
            · subst hk
              simp only [pick, hv, hl]
              cases T' <;> simp [primK, hU.prim v hp]
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2, -⟩ := witV0_kind (T := S.kinds) (Cd := Cd) (K := S.cmap) (C := C)
              (CT := CT) hk1 hw0
            exact ⟨h1, _, h2, hl⟩
          · unfold dataTyOk at hw
            split at hw
            · next s' s Ts =>
              obtain ⟨v, hl, hwv⟩ := htps y1 (.ADTType s' []) heq (by simp [uwitKind])
              rcases hwv with hwv | ⟨-, E', ht⟩
              · exact absurd hwv (by simp [WitV, WitV.WitV0, keptTy])
              have hm : (s, Ts, s') ∈ M := by
                simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
                obtain ⟨⟨a, Us, b⟩, hm, ⟨rfl, he⟩, rfl⟩ := hw
                have := Inox.Lowered.tyEq_eq _ _ _ he
                simp only [Ty.ADTType.injEq] at this
                obtain ⟨-, rfl⟩ := this
                exact hm
              obtain ⟨a, c, b⟩ := hU.data v s Ts s' E E' hm hty ht
              have hk : k0 = fieldKindOfTy S.instOf (.ADTType s Ts) := by
                cases Ts <;> simp [pwitKind, uwitKind, fieldKindOfTy] at hk1 ⊢ <;> exact hk1.symm
              subst hk
              refine ⟨up v, by simp [pick, hv, hl, fieldKindOfTy], a, fun y' k' h => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, v, b, hl⟩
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
                rcases hwv with hwv | ⟨-, E', ht⟩
                · exact absurd hwv (by simp [WitV, WitV.WitV0, keptTy])
                obtain ⟨i, rfl⟩ := hU.wrap _ a c s0 E' hW ht
                refine ⟨.GenericV a i, by simp [pick, hv, hl, unwrapV], ?_, fun y' k' h => ?_⟩
                · have hl : lookup_type (env_types E) a = none := by rw [hty]; rfl
                  exact hO.has_type_of_det (Oracle.Det.leaf fun qa _ => by
                    rw [Oracle.rhsWith_tparam_none qa hl]; simp)
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.wrap i, _, ⟨i, [], rfl, rfl⟩, hl⟩
            · cases hw
          · obtain ⟨rfl, Ts, rfl, hT⟩ := witTupEq_spec hw
            simp only [pwitKind, uwitKind, Option.map_eq_some_iff] at hk1
            obtain ⟨ks, hks, rfl⟩ := hk1
            obtain ⟨v, hl, hwv⟩ := htps y1 (.TupleType Ts) heq (by simp [uwitKind, hks])
            have hwv' : WitV v (.TupleType Ts) := by
              rcases hwv with hwv | ⟨hd, _⟩
              · exact hwv
              · simp [dataLike, hks] at hd
            have hhas := witV_has (Q := Ps) (E := E) hO hTW hwv'
            obtain ⟨vs, rfl, hwv'⟩ := witV_tuple hwv'
            obtain ⟨hH, hV⟩ := tupKinds_spec (T := S.kinds) (Cd := Cd) (K := S.cmap) (C := C)
              hks hwv'
            refine ⟨.TupleV vs, by simp [pick, hv, hl, hU.tuple vs (witV0s_prim hwv')], hhas, fun y' k' h => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hH, _, by simpa only [VK] using hV, hl⟩
        · cases hvx
    obtain ⟨v, hpick, hv, hl⟩ := hhead
    obtain ⟨ih1, ih2⟩ := pick_specG (E := env_bind E x v) hO hTW hU htps
      (by cases E; simpa [env_bind, env_types] using hty) hr
    rw [hpick]
    refine ⟨?_, hl, ih2⟩
    exact hTW.params_cons_up hO hv ih1

theorem pick_spec {G : Graph} {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hU : UpOk G O Ps Q S C Cd up M CT) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T) :
    ∀ {ps : List Param} {E : Env}, env_types E = [] → ps.all (pickOk M S.wraps S.instOf S.symKind ω tps) = true →
      O.params_have_types Ps E (pick up S.wraps S.instOf S.symKind ω vars ps) ps = true ∧
        UOk S.cmap C S.kinds Cd S.wraps S.instOf S.symKind ω vars CT ps (pick up S.wraps S.instOf S.symKind ω vars ps) := fun hE h =>
  pick_specG hO hTW hU htps hE fun p hp => .inl (List.all_eq_true.mp h p hp)

theorem envOk_uwctx {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)}
    {W : Id → Option (Id × Id)} {nm : Id → List Ty → Id} {X : Ty → Option LK} {ω : List (Id × Id)} {env' : Env}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs vars : List Binding},
    EnvOk G O P K C T Cd B Γ (.Env tys vars) env' CT →
    bind_all (param_ids ps) vs = .Ok bs → UOk K C T Cd W nm X ω (env_vars env') CT ps vs →
    EnvOk G O P K C T Cd B (uwctx Γ W nm X ω ps) (.Env tys (append_env bs vars)) env' CT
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

/-- The components of a tuple of integers or Booleans that the oracle types are values of their
types. -/
theorem tupWit_of {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.Answered) :
    ∀ {Ts : List Ty} {vs : List Value}, (tupKinds Ts).isSome = true →
      O.have_types Q E vs Ts = true → List.Forall₂ WitV.WitV0 vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h; simp at h
  | _ :: _, [], _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h; simp at h
  | T :: Ts, v :: vs, hk, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h
    simp only [Bool.and_eq_true] at h
    simp only [tupKinds] at hk
    split at hk
    · next k ks hk1 hk2 =>
      exact .cons (witV0_of_has hO (witKind_spec hk1).1 h.1) (tupWit_of hO hTW (by simp [hk2]) h.2)
    · simp at hk

theorem has_uwitV {O : Oracle} {Q : Program} {E : Env} (hO : O.Sound) (hTW : O.Answered)
    {nm : Id → List Ty → Id} {v : Value} {T : Ty}
    (h : O.has_type Q E v T = true) (hk : (dataLike T || (uwitKind nm T).isSome) = true) : UWitV O Q v T := by
  cases hd : dataLike T with
  | true => exact .inr ⟨hd, E, h⟩
  | false =>
  rw [hd, Bool.false_or] at hk
  cases T with
  | ADTType s args =>
    cases args with
    | nil => cases hd
    | cons _ _ => simp [uwitKind, witKind, keptTy] at hk
  | TupleType Ts =>
    simp only [uwitKind, Option.isSome_map] at hk
    refine .inl ?_
    have h' := h
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using h))] at h'
    cases v <;> simp at h'
    simp only [WitV]
    exact tupWit_of hO hTW hk h'
  | _ => exact .inl (has_witV hO h (by simpa [uwitKind] using hk))

theorem tps_spec {O : Oracle} (hO : O.Sound) (hTW : O.Answered) (vars : List Binding)
    {nm : Id → List Ty → Id} :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding} {E : Env},
      O.params_have_types Q E ws ps = true → bind_all (param_ids ps) ws = .Ok bs →
      ∀ y T, (ps.map pparam).lookup y = some T → (dataLike T || (uwitKind nm T).isSome) = true →
        ∃ v, lookup_var (append_env bs vars) y = .Ok v ∧ UWitV O Q v T
  | [], _, _, _, _, _, y, T, h, _ => by simp at h
  | .Param _ _ :: _, [], _, _, h, _, _, _, _, _ => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param x U :: ps, w :: ws, bs, E, h, hb, y, T, hl, hk => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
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
        exact ⟨w, by simp [append_env, lookup_var], has_uwitV hO hTW h.1 hk⟩
      · have hl' : (ps.map pparam).lookup y = some T := by
          have hne : (y == x) = false := by simp [hyx]
          simp only [List.map_cons, pparam, List.lookup, hne] at hl
          exact hl
        obtain ⟨v, h1, h2⟩ := tps_spec hO hTW vars h.2 hbs' y T hl' hk
        exact ⟨v, by simpa [append_env, lookup_var, hyx] using h1, h2⟩
    · cases hb
    · cases hb

theorem envOk_shadow {G : Graph} {O : Oracle} {P : Program} {K : CMap}
    {T : Id → List Ty → Option (Id × List LK)} {B : Int} {Γ : Id → Option (Expr × LK)} {env : Env}
    {tys : List TypeBinding} {vars : List Binding} {ids : List Id} {ws : List Value}
    {bs : List Binding} (h : EnvOk G O P K C T Cd B Γ env (.Env tys vars) CT)
    (hb : bind_all ids ws = .Ok bs) :
    EnvOk G O P K C T Cd B (shadow Γ ids) env (.Env tys (append_env bs vars)) CT := by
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

/-- Arguments of `pkind` have values, the same at each fuel. -/
theorem argValsK {O : Oracle} {Ps : Program} {env : Env} {kd : Id → Option ValK} (hO : O.Sound)
    (hy : ∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ κ.has w) :
    ∀ es : List Expr, es.all (fun e => (pkind kd e).isSome) = true →
      ∃ vs, vs.length = es.length ∧ ∀ f, 0 ≤ f → feval_list Gs O Ps f env es = .Ok vs
  | [], _ => ⟨[], rfl, fun f _ => by simp [feval_listA]⟩
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨vs, hl, hvs⟩ := argValsK (O := O) (Ps := Ps) hO hy es h.2
    obtain ⟨κ, hκ⟩ := h.1
    obtain ⟨w, hw, -⟩ := pkind_eval (A := asmC Gs O Ps) (G := Gs) (P := Ps) (fuel := 0)
      hO.toSoundRest e env kd κ hy hκ
    exact ⟨w :: vs, by simp [hl], fun f hf => by
      simp [feval_listA, (Inox.FMono.feval_mono_all hO hf _ _).ok hw, hvs f hf]⟩

theorem bind_all_len : ∀ (ps : List Id) (vs : List Value), ps.length = vs.length →
    ∃ bs, bind_all ps vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | p :: ps, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_len ps vs (by simpa using h)
    exact ⟨Binding.Binding p v :: bs, by simp [bind_all, hbs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem paramOf_spec {ps : List Id} {es : List Expr} {x p : Id} (h : paramOf ps es x = some p) :
    (ps.zip es).lookup p = some (.Variable x) := by
  have := List.find?_some h
  split at this
  · next y hy => simp only [beq_iff_eq] at this; subst this; exact hy
  · cases this

/-- An expression of `evalsB` has a value of its kind, at each fuel from some on, where its
variables are of their kinds and the predicates `as` hold. -/
theorem evalsB_eval {O : Oracle} {Ps : Program} {S : LSig} (hO : O.Sound)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hNi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none) :
    ∀ (n : Nat) (kd : Id → Option ValK) (as : List Expr) (env : Env) (e : Expr) (κ : ValK),
      evalsB S n kd as e = some κ →
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ κ.has w) →
      (∀ a ∈ as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true)) →
      ∃ fu w, (∀ f, fu ≤ f → feval Gs O Ps f env e = .Ok w) ∧ κ.has w
  | 0, _, _, _, _, _, h, _, _ => by simp [evalsB] at h
  | n + 1, kd, as, env, e, κ, h, hy, has => by
    unfold evalsB at h
    cases hk : pkind kd e with
    | some κ' =>
      simp only [hk, Option.some.injEq] at h
      subst h
      obtain ⟨w, hev, h1⟩ := pkind_eval (A := asmC Gs O Ps) (G := Gs) (P := Ps)
        (fuel := 0) hO.toSoundRest e env kd _ hy hk
      exact ⟨0, w, fun f hf => (Inox.FMono.feval_mono_all hO hf _ _).ok hev, h1⟩
    | none =>
      simp only [hk] at h
      cases e with
      | Assume c b =>
        simp only at h
        split at h
        · next hc =>
          obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hc
          obtain rfl := exprEq_eq _ _ _ heq
          obtain ⟨fa, hfa⟩ := has c ha
          obtain ⟨fu, w, hw, h1⟩ := evalsB_eval hO hInl hNi n kd as env b κ h hy has
          refine ⟨max fa fu, w, fun f hf => ?_, h1⟩
          have hc' := (Inox.FMono.feval_mono_all hO (show fa ≤ f by omega) _ _).ok hfa
          simp only [fevalA, feval_boolA, hc', hw f (by omega)]
          simp
        · cases h
      | FunctionInvocation f tps es =>
        cases tps
        case cons => simp at h
        simp only at h
        split at h
        · next ps body hinl =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
            obtain ⟨vs, hl, hvs⟩ := argValsK (O := O) (Ps := Ps) hO hy es hc.2
            obtain ⟨bs, hbs⟩ := bind_all_len ps vs (by omega)
            let envC := Env.Env (bind_types tparams [] (env_types env)) bs
            have hlk : ∀ p e, (ps.zip es).lookup p = some e → ∃ w,
                lookup_var (env_vars envC) p = .Ok w ∧ feval Gs O Ps 0 env e = .Ok w :=
              fun p e hp => zip_lookup_eval (fuel := 0) ps es (hvs 0 (Int.le_refl _)) hbs p e hp
            have hy' : ∀ z κ, ((ps.zip es).lookup z).bind (pkind kd) = some κ →
                ∃ w, lookup_var (env_vars envC) z = .Ok w ∧ κ.has w := by
              intro z κ hz
              simp only [Option.bind_eq_some_iff] at hz
              obtain ⟨e, he, hk⟩ := hz
              obtain ⟨w, h1, h2⟩ := hlk z e he
              obtain ⟨w', h2', h3⟩ := pkind_eval (A := asmC Gs O Ps) (G := Gs) (P := Ps)
                (fuel := 0) hO.toSoundRest e env kd κ hy hk
              rw [h2] at h2'
              cases h2'
              exact ⟨w, h1, h3⟩
            have hτ : ∀ x p, paramOf ps es x = some p →
                lookup_var (env_vars envC) p = lookup_var (env_vars env) x := by
              intro x p hp
              obtain ⟨w, h1, h2⟩ := hlk p _ (paramOf_spec hp)
              simp only [fevalA] at h2
              rw [h1, h2]
            have has' : ∀ a ∈ as.filterMap (renV (paramOf ps es)), ∃ fa,
                feval Gs O Ps fa envC a = .Ok (.BoolV true) := by
              intro a' ha'
              obtain ⟨a, ha, hr⟩ := List.mem_filterMap.mp ha'
              obtain ⟨fa, hfa⟩ := has a ha
              exact ⟨fa, by rw [renV_eval hτ a a' hr]; exact hfa⟩
            obtain ⟨fu, w, hw, h1⟩ := evalsB_eval hO hInl hNi n _ _ envC body κ h hy' has'
            refine ⟨max fu 0 + 1, w, fun f' hf => ?_, h1⟩
            simp only [fevalA, hvs f' (by omega)]
            rw [fcall_fun (hNi _ _ _ hinl) hFS (by omega) [] (env_types env) hbs]
            exact hw _ (by omega)
          · cases h
        · cases h
      | _ => simp at h

/-- A guard that `gcheck` relates to a predicate has a value, and where it is true, so is the
predicate. -/
theorem gcheck_eval {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S)
    {B : Int} {Γ : Id → Option (Expr × LK)} {env' : Env} {kd : Id → Option ValK} :
    ∀ (env : Env) (as : List Expr) (p g : Expr),
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ κ.has w) →
      EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → env_types env = [] →
      (∀ a ∈ as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true)) →
      gcheck S kd Γ as p g = true →
      ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
        (c = true → ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true))
  | env, as, p, g, hy, hE, hty, has, h => by
    unfold gcheck at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨hκ, hlow⟩ | h) | h
    · obtain ⟨fu, _, hw, c, rfl⟩ := evalsB_eval hO hInl hSrc.inl 8 kd as env p .bool hκ hy has
      have hev := hw (max fu 0) (le_max_left _ _)
      obtain ⟨-, v', rv, N0, hm⟩ :=
        lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
          (max fu 0).toNat ((lowers_sound _ 1000).1 _ _ _ _ hlow) B _ env' hE (by envty) (max fu 0)
          (Int.self_le_toNat _) _ hev
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨c, _, hm, fun hc => ⟨_, hc ▸ hev⟩⟩
    · split at h
      · next c b c' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨cc, N1, h1, hq1⟩ := gcheck_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS hS0 env as c c' hy hE hty has h.1
        cases cc with
        | false =>
          exact ⟨false, N1, fun f hf => by simp [fevalA, feval_boolA, h1 f hf], by simp⟩
        | true =>
          obtain ⟨f1, e1⟩ := hq1 rfl
          have has' : ∀ a ∈ c :: as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true) := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨f1, e1⟩
            · exact has a ha
          obtain ⟨cb, N2, h2, hq2⟩ := gcheck_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS hS0 env (c :: as) b b' hy hE hty has' h.2
          refine ⟨cb, max N1 N2, fun f hf => ?_, fun hc => ?_⟩
          · simp [fevalA, feval_boolA, h1 f (by omega), h2 f (by omega)]
          · obtain ⟨f2, e2⟩ := hq2 hc
            have e1' := (Inox.FMono.feval_mono_all hO (le_max_left f1 f2) _ _).ok e1
            have e2' := (Inox.FMono.feval_mono_all hO (le_max_right f1 f2) _ _).ok e2
            exact ⟨max f1 f2, by simp [fevalA, feval_boolA, e1', e2']⟩
      · simp at h
    · split at h
      · next c b =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hc, hb⟩ := h
        obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hc
        obtain rfl := exprEq_eq _ _ _ heq
        obtain ⟨fa, hfa⟩ := has c ha
        obtain ⟨cb, N, h2, hq2⟩ := gcheck_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS hS0 env as b g hy hE hty has hb
        refine ⟨cb, N, h2, fun hcb => ?_⟩
        obtain ⟨f2, e2⟩ := hq2 hcb
        have e1' := (Inox.FMono.feval_mono_all hO (le_max_left fa f2) _ _).ok hfa
        have e2' := (Inox.FMono.feval_mono_all hO (le_max_right fa f2) _ _).ok e2
        exact ⟨max fa f2, by simp [fevalA, feval_boolA, e1', e2']⟩
      · simp at h

/-- The guards of a chain of refinements that `chainCheck` relates to their
predicates eventually have a conjunction, which is true only where each of the predicates holds,
at the value `i` of the parameter, where each guard is related to its predicate as
`gcheck_eval` says (`hpart`). -/
theorem chainCheck_eval {S : LSig} {Γ : Id → Option (Expr × LK)} {W : Id → Option (Id × Id)}
    {ω : List (Id × Id)} {k : Id} {G : Graph} {O : Oracle} {P Ps : Program} {env' : Env}
    {tys : List TypeBinding} {vars0 : List Binding} {b : Ty} {v : Value} (hO : O.Sound)
    (hpart : ∀ (y : Id) (p g : Expr) (as : List Expr),
      gcheck S (varK y b) (uwctx Γ W S.instOf S.symKind ((y, k) :: ω) [.Param y b]) as p g = true →
      (∀ a ∈ as, ∃ fa, feval Gs O Ps fa
        (Env.Env tys (Binding.Binding y v :: vars0)) a = .Ok (.BoolV true)) →
      ∃ c N, (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok c) ∧
        (c = true → ∃ fu, feval Gs O Ps fu
          (Env.Env tys (Binding.Binding y v :: vars0)) p = .Ok (.BoolV true))) :
    ∀ (pre : List (Id × Expr)) (pg : List Expr) (zs : List ((Id × Expr) × Expr)),
      chainCheck S Γ W ω b k pre pg zs = true →
      (∀ a ∈ pre, ∃ fu, feval Gs O Ps fu
        (Env.Env tys (Binding.Binding a.1 v :: vars0)) a.2 = .Ok (.BoolV true)) →
      (∀ g ∈ pg, ∃ N, ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok true) →
      ∃ c N, (∀ f, N ≤ f →
          feval_andA (asmC G O P) G O P f env' (zs.map Prod.snd) = .Ok (.BoolV c)) ∧
        (c = true → ∀ a ∈ zs, ∃ fu, feval Gs O Ps fu
          (Env.Env tys (Binding.Binding a.1.1 v :: vars0)) a.1.2 = .Ok (.BoolV true))
  | _, _, [], _, _, _ => ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | pre, pg, ((y, p), gi) :: rest, h, hpre, hpg => by
    simp only [chainCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have has : ∀ a ∈ pre.filterMap (renTo y), ∃ fa, feval Gs O Ps fa
        (Env.Env tys (Binding.Binding y v :: vars0)) a = .Ok (.BoolV true) := by
      intro a ha
      obtain ⟨b, hb, hr⟩ := List.mem_filterMap.mp ha
      obtain ⟨fa, hfa⟩ := hpre b hb
      refine ⟨fa, ?_⟩
      rw [renV_eval (envR := Env.Env tys (Binding.Binding b.1 v :: vars0)) ?_ _ _ hr]
      · exact hfa
      · intro x q hq
        split at hq
        · next hx =>
          cases hq
          subst hx
          simp [env_vars, lookup_var]
        · cases hq
    obtain ⟨c1, N1, e1, hq1⟩ := hpart y p _ _ h1 has
    obtain ⟨N0, e0⟩ := unwrap_eval hpg gi
    cases c1 with
    | false =>
      exact ⟨false, max N0 N1, fun f hf => by
        rw [List.map_cons, feval_andA]
        simp [e0 f (by omega), e1 f (by omega)], by simp⟩
    | true =>
      obtain ⟨fu, hfu⟩ := hq1 rfl
      obtain ⟨c2, N2, e2, hq2⟩ := chainCheck_eval hO hpart (pre ++ [(y, p)]) (pg ++ [gi]) rest h2
        (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact hpre a ha
          · simp at ha; subst ha; exact ⟨fu, hfu⟩)
        (fun g hg => by
          rcases List.mem_append.mp hg with hg | hg
          · exact hpg g hg
          · simp at hg; subst hg
            exact ⟨max N0 N1, fun f hf => by rw [e0 f (by omega)]; exact e1 f (by omega)⟩)
      refine ⟨c2, max (max N0 N1) N2, fun f hf => ?_, fun hc a ha => ?_⟩
      · rw [List.map_cons, feval_andA]
        simp [e0 f (by omega), e1 f (by omega), e2 f (by omega)]
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨fu, hfu⟩
        · exact hq2 hc a ha

/-- A value of the base of a chain of refinements that satisfies each of their predicates is of
the chain. -/
theorem refChainB_has_type {O : Oracle} (hTW : O.Answered) {Ps : Program} {env : Env} {v : Value} :
    ∀ (T b : Ty) (rs : List (Id × Expr)), refChainB T = some (b, rs) → WitV.WitV0 v b →
      (∀ a ∈ rs, O.DetC QEquiv.SQ (.holds Ps (env_bind env a.1 v) a.2) true) →
      O.DetC QEquiv.SQ (.has_type Ps env v T) true
  | T, b, rs, h, hv, hall => by
    cases T with
    | RefinementType y t p =>
      simp only [refChainB] at h
      cases ht : refChainB t with
      | none => simp [ht] at h
      | some r =>
        obtain ⟨b', rs'⟩ := r
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := refChainB_has_type hTW t b' rs' ht hv fun a ha => hall a (List.mem_append_left _ ha)
        have hd := hall (y, p) (by simp)
        exact hTW.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa.2 _ _ ih, hqa.2 _ _ hd, Bool.and_self]
    | _ =>
      simp only [refChainB] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hTW.detC_of_det (witV0_det hv)
      · cases h

theorem bindsEnv_append {vs : List Value} :
    ∀ (a b : Binds) (env : Env), bindsEnv env vs (a ++ b) = bindsEnv (bindsEnv env vs a) vs b
  | [], _, _ => rfl
  | (y, i, c) :: a, b, env => by
    simp only [List.cons_append, bindsEnv]
    exact bindsEnv_append a b _

theorem bindsEnv_types {vs : List Value} :
    ∀ (bs : Binds) (env : Env), env_types (bindsEnv env vs bs) = env_types env
  | [], _ => rfl
  | (y, i, c) :: bs, env => by
    simp only [bindsEnv]
    rw [bindsEnv_types bs]
    cases env; rfl

theorem drop_cons_spec {full us : List Value} {v : Value} {i : Nat} (hi : 1 ≤ i)
    (hd : full.drop (i - 1) = v :: us) : full[i - 1]? = some v ∧ full.drop (i + 1 - 1) = us := by
  constructor
  · have := congrArg List.head? hd
    simpa [List.head?_drop] using this
  · have := congrArg List.tail hd
    simp only [List.tail_drop, List.tail_cons] at this
    rw [show i + 1 - 1 = i - 1 + 1 by omega]
    exact this

/-- The components of a tuple of the bases of a domain of tuples that satisfy the predicates of
their refinements are of their types. -/
theorem domParts_tuple {O : Oracle} (hTW : O.Answered) {Ps : Program} {env : Env} {full : List Value} :
    ∀ (Ts : List Ty) (i : Nat) (us : List Value) (bs : List Ty) (parts : List (Binds × Expr)),
      domParts [] i (Ts.map fun T => (none, T)) = some (bs, parts) → 1 ≤ i →
      full.drop (i - 1) = us → List.Forall₂ WitV.WitV0 us bs →
      (∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env full a.1) a.2) true) →
      O.DetC QEquiv.SQ (.have_types Ps env us Ts) true
  | [], i, us, bs, parts, h, _, _, hw, _ => by
    simp only [List.map_nil, domParts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hw
    exact hTW.detC_of_det Oracle.Det.have_types_nil
  | T :: Ts, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_cons, domParts] at h
    split at h
    · next b rs hT =>
      split at h
      · next bs' parts' hrest =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw with
        | @cons v b0 us' bs0 hv hw' =>
          obtain ⟨hfull, hd'⟩ := drop_cons_spec hi hd
          have h1 := refChainB_has_type (Ps := Ps) (env := env) hTW T b rs hT hv fun a ha => by
            have := hall ([] ++ [(a.1, i, b)], a.2)
              (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
            simpa [bindsEnv, hfull] using this
          have ih := domParts_tuple hTW Ts (i + 1) us' bs' parts' hrest
            (by omega) hd' hw' fun a ha => hall a (List.mem_append_right _ ha)
          exact hTW.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ ih, Bool.and_self]
      · cases h
    · cases h

/-- The components of a dependent tuple of the bases of a domain of tuples that satisfy the
predicates of their refinements are of their types. -/
theorem domParts_sigma {O : Oracle} (hTW : O.Answered) {Ps : Program} {env : Env} {full : List Value} (U : Ty) :
    ∀ (ps : List Param) (names : Binds) (i : Nat) (us : List Value) (bs : List Ty)
      (parts : List (Binds × Expr)),
      domParts names i (ps.map (fun | .Param y T => (some y, T)) ++ [(none, U)]) =
        some (bs, parts) → 1 ≤ i → full.drop (i - 1) = us → List.Forall₂ WitV.WitV0 us bs →
      (∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env full a.1) a.2) true) →
      O.DetC QEquiv.SQ (.sigma_has_type Ps (bindsEnv env full names) us ps U) true
  | [], names, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_nil, List.nil_append, domParts] at h
    split at h
    · next b rs hT =>
      simp only [Option.some.injEq, Prod.mk.injEq, List.append_nil] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hw with
      | @cons v b0 us' bs0 hv hw' =>
        cases hw'
        obtain ⟨hfull, -⟩ := drop_cons_spec hi hd
        have h1 := refChainB_has_type (Ps := Ps) (env := bindsEnv env full names) hTW U b rs hT hv
          fun a ha => by
            have := hall (names ++ [(a.1, i, b)], a.2) (List.mem_map.mpr ⟨a, ha, rfl⟩)
            simpa [bindsEnv_append, bindsEnv, hfull] using this
        exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1]
    · cases h
  | .Param y T :: ps, names, i, us, bs, parts, h, hi, hd, hw, hall => by
    simp only [List.map_cons, List.cons_append, domParts] at h
    split at h
    · next b rs hT =>
      split at h
      · next bs' parts' hrest =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hw with
        | @cons v b0 us' bs0 hv hw' =>
          obtain ⟨hfull, hd'⟩ := drop_cons_spec hi hd
          have h1 := refChainB_has_type (Ps := Ps) (env := bindsEnv env full names) hTW T b rs hT hv
            fun a ha => by
              have := hall (names ++ [(a.1, i, b)], a.2)
                (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
              simpa [bindsEnv_append, bindsEnv, hfull] using this
          have h2 := domParts_sigma hTW U ps (names ++ [(y, i, b)]) (i + 1) us' bs' parts'
            hrest (by omega) hd' hw' fun a ha => hall a (List.mem_append_right _ ha)
          simp only [bindsEnv_append, bindsEnv, hfull, Option.getD_some] at h2
          exact hTW.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]
      · cases h
    · cases h

/-- A tuple of the bases of a domain of tuples that satisfies the predicates of their refinements
is of the domain. -/
theorem tupDom_has_type {O : Oracle} (hTW : O.Answered) {Ps : Program} {env : Env} {T : Ty} {bs : List Ty}
    {parts : List (Binds × Expr)} {vs : List Value} (h : tupDom T = some (bs, parts))
    (hw : List.Forall₂ WitV.WitV0 vs bs)
    (hall : ∀ a ∈ parts, O.DetC QEquiv.SQ (.holds Ps (bindsEnv env vs a.1) a.2) true) :
    O.DetC QEquiv.SQ (.has_type Ps env (.TupleV vs) T) true := by
  cases T
  case TupleType Ts =>
    simp only [tupDom] at h
    have := domParts_tuple (O := O) (Ps := Ps) (env := env) (full := vs) hTW Ts 1 vs bs parts h
      le_rfl (by simp) hw hall
    exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ this]
  case SigmaType ps U =>
    simp only [tupDom] at h
    have := domParts_sigma (O := O) (Ps := Ps) (env := env) (full := vs) hTW U ps [] 1 vs bs parts h
      le_rfl (by simp) hw hall
    simp only [bindsEnv] at this
    exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ this]
  all_goals simp [tupDom] at h

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ (n : Nat) (b : β), l2[n]? = some b →
      ∃ a, l1[n]? = some a ∧ R a b
  | [], [], _, n, b, h => by simp at h
  | a :: l1, b' :: l2, .cons h1 h2, n, b, h => by
    cases n with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨a, rfl, h1⟩
    | succ m => simpa using forall₂_getElem? h2 m b (by simpa using h)

theorem nth_of_getElem? : ∀ (vs : List Value) (i : Nat) (v : Value), 1 ≤ i → vs[i - 1]? = some v →
    nth vs (i : Int) = .Ok v
  | [], _, _, _, h => by simp at h
  | w :: vs, i, v, hi, h => by
    unfold nth
    by_cases h1 : i = 1
    · subst h1; simp at h; simp [h]
    · have hne : ((i : Int) = 1) = False := by simp; omega
      simp only [hne, dite_false]
      have := nth_of_getElem? vs (i - 1) v (by omega) (by
        rw [show i - 1 = (i - 1 - 1) + 1 by omega] at h; simpa using h)
      rw [show ((i : Int) - 1) = ((i - 1 : Nat) : Int) by omega]
      exact this

theorem bindOf_mem {z : Id} : ∀ {bs : Binds} {i : Nat} {b : Ty}, bindOf z bs = some (i, b) →
    (z, i, b) ∈ bs
  | [], _, _, h => by simp [bindOf] at h
  | (y, j, c) :: bs, i, b, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r =>
      rw [hb] at h
      cases h
      exact List.mem_cons_of_mem _ (bindOf_mem hb)
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hyz
        exact List.mem_cons_self
      · cases h

theorem lookup_bindsEnv_none {vs : List Value} {z : Id} :
    ∀ (bs : Binds) (env : Env), bindOf z bs = none →
      lookup_var (env_vars (bindsEnv env vs bs)) z = lookup_var (env_vars env) z
  | [], _, _ => rfl
  | (y, j, c) :: bs, env, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r => rw [hb] at h; cases h
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · cases h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [bindsEnv]
        rw [lookup_bindsEnv_none bs _ hb]
        cases env
        simp [env_bind, env_vars, lookup_var, Ne.symm hyz]

theorem lookup_bindsEnv {vs : List Value} {z : Id} :
    ∀ (bs : Binds) (env : Env) (i : Nat) (b : Ty), bindOf z bs = some (i, b) →
      lookup_var (env_vars (bindsEnv env vs bs)) z = .Ok ((vs[i - 1]?).getD (.IntV 0))
  | [], _, _, _, h => by simp [bindOf] at h
  | (y, j, c) :: bs, env, i, b, h => by
    simp only [bindOf] at h
    cases hb : bindOf z bs with
    | some r =>
      rw [hb] at h
      cases h
      exact lookup_bindsEnv bs _ i b hb
    | none =>
      rw [hb] at h
      simp only at h
      split at h
      · next hyz =>
        simp only [beq_iff_eq] at hyz
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst hyz
        simp only [bindsEnv]
        rw [lookup_bindsEnv_none bs _ hb]
        cases env
        simp [env_bind, env_vars, lookup_var]
      · cases h

/-- The variables of a part of a domain of tuples are of their kinds. -/
theorem bindsEnv_kinds {vs : List Value} {Ts : List Ty} (hw : List.Forall₂ WitV.WitV0 vs Ts)
    {bs : Binds} (hok : bindsOk Ts bs = true) (env : Env) :
    ∀ z κ, ((bindOf z bs).map fun q => valKOf q.2) = some κ → ∃ w,
      lookup_var (env_vars (bindsEnv env vs bs)) z = .Ok w ∧ κ.has w := by
  intro z κ h
  obtain ⟨⟨i, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := bindOf_mem hb
  simp only [bindsOk, List.all_eq_true] at hok
  have hk := hok _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hi, hT⟩ := hk
  cases hTi : Ts[i - 1]? with
  | none => simp [hTi] at hT
  | some U =>
    obtain ⟨v, hv, hwv⟩ := forall₂_getElem? hw (i - 1) U hTi
    refine ⟨v, by rw [lookup_bindsEnv bs env i b hb, hv]; rfl, ?_⟩
    rw [hTi] at hT
    obtain ⟨rfl, -⟩ := witTyEq_eq hT
    exact kept_valK hwv

/-- The lowering context of a part of a domain of tuples relates its variables to the selections
of their components from the variable of the query. -/
theorem envOk_selCtx {G : Graph} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {B : Int} {env' : Env}
    {k : Id} {vs : List Value} {Ts : List Ty} (hw : List.Forall₂ WitV.WitV0 vs Ts)
    (hk : lookup_var (env_vars env') k = .Ok (.TupleV vs)) :
    ∀ (bs : Binds) (Γ : Id → Option (Expr × LK)) (env : Env), bindsOk Ts bs = true →
      EnvOk G O P K C T Cd B Γ env env' CT →
      EnvOk G O P K C T Cd B (selCtx Γ k bs) (bindsEnv env vs bs) env' CT
  | [], Γ, env, _, h => h
  | (y, i, b) :: bs, Γ, env, hok, h => by
    simp only [bindsOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hi, hT⟩, hrest⟩ := hok
    simp only [selCtx, bindsEnv]
    refine envOk_selCtx hw hk bs _ _ (by simpa [bindsOk] using hrest) ?_
    cases hTi : Ts[i - 1]? with
    | none => simp [hTi] at hT
    | some U =>
      obtain ⟨v, hv, hwv⟩ := forall₂_getElem? hw (i - 1) U hTi
      rw [hTi] at hT
      have he : ∀ fuel : Int, B ≤ fuel →
          feval G O P fuel env' (.TupleSelect (.Variable k) (i : Int)) = .Ok v := by
        intro fuel _
        simp only [fevalA, hk]
        exact nth_of_getElem? vs i v hi hv
      rw [hv]
      obtain ⟨rfl, hU⟩ := witTyEq_eq hT
      obtain ⟨k1, hk1⟩ := witKind_kept hU
      obtain ⟨h1, h2, -⟩ := witV0_kind (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT) hk1 hwv
      rw [hk1]
      exact envOk_letIn h h1 h2 he

/-- The components of a tuple of types of `keptTy` are lowered only to themselves. -/
theorem vks_prims {K : CMap} {C : Codes} :
    ∀ {Ts : List Ty} {ks : List LK} {vs vs' : List Value}, tupKinds Ts = some ks →
      List.Forall₂ WitV.WitV0 vs Ts → VKs K C ks vs vs' CT → vs' = vs
  | [], ks, [], vs', hk, _, h => by
    simp only [tupKinds, Option.some.injEq] at hk
    subst hk
    cases vs' with
    | nil => rfl
    | cons _ _ => simp [VKs] at h
  | U :: Us, ks, v :: vs, vs', hk, .cons h1 h2, h => by
    simp only [tupKinds] at hk
    split at hk
    · next k ks' hk1 hk2 =>
      simp only [Option.some.injEq] at hk
      subst hk
      cases vs' with
      | nil => simp [VKs] at h
      | cons v' vs' =>
        simp only [VKs] at h
        have hp : k.primLike = true := by
          rw [(witKind_spec hk1).2]; exact primK_primLike _
        rw [vk_primLike_eq hp h.1, vks_prims hk2 h2 h.2]
    · cases hk

/-- The value that `pick` gives a parameter of a type of tuples of integers or Booleans, which a
variable of the query of that type stands for, is the value of that variable. -/
theorem tup_pick {G : Graph} {O : Oracle} {Ps Q : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hTW : O.TypingWF Ps) (hU : UpOk G O Ps Q S C Cd up M CT) {ω : List (Id × Id)}
    {tps : List (Id × Ty)} {vars : List Binding}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var vars y = .Ok v ∧ UWitV O Q v T)
    {E : Env} (hty : env_types E = []) {x k : Id} {bs : List Ty} (hk : ω.lookup x = some k)
    (hpk : pickOk M S.wraps S.instOf S.symKind ω tps (.Param x (.TupleType bs)) = true) :
    ∃ vs ks, tupKinds bs = some ks ∧ List.Forall₂ WitV.WitV0 vs bs ∧
      uwitVar S.wraps S.instOf S.symKind ω x (.TupleType bs) = some (k, .tuple ks) ∧
      O.params_have_types Ps E [.TupleV vs] [.Param x (.TupleType bs)] = true ∧
      UOk S.cmap C S.kinds Cd S.wraps S.instOf S.symKind ω vars CT [.Param x (.TupleType bs)] [.TupleV vs] ∧
      lookup_var vars k = .Ok (.TupleV vs) := by
  have hall1 : [Param.Param x (.TupleType bs)].all (pickOk M S.wraps S.instOf S.symKind ω tps) = true := by
    simp [hpk]
  obtain ⟨hp1, hn1⟩ := pick_spec (E := E) hO hTW hU htps hty hall1
  obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps S.instOf S.symKind ω vars [Param.Param x (.TupleType bs)] = [v] :=
    ⟨_, rfl⟩
  rw [hv] at hp1 hn1
  have hpw := hpk
  simp only [pickOk, pparam, Bool.and_eq_true] at hpw
  have hks : (tupKinds bs).isSome = true := by
    simpa [pwitKind, uwitKind] using hpw.1
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hks
  have hux : uwitVar S.wraps S.instOf S.symKind ω x (.TupleType bs) = some (k, .tuple ks) := by
    simp [uwitVar, hk, pwitKind, uwitKind, hks]
  have hp1' := hp1
  rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (by simpa [Oracle.answer] using hp1)),
    Bool.and_eq_true] at hp1'
  have hwv := has_uwitV (nm := S.instOf) hO hTW hp1'.1 (by simp [uwitKind, hks])
  have hwv' : WitV v (.TupleType bs) := by
    rcases hwv with hwv | ⟨hd, _⟩
    · exact hwv
    · simp [dataLike, hks] at hd
  obtain ⟨vs, rfl, hwv'⟩ := witV_tuple hwv'
  obtain ⟨-, v', hvk, hl⟩ := hn1.1 k (.tuple ks) hux
  obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv hvk
  rw [vks_prims hks hwv' hvks] at hl
  exact ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩

theorem implies_stuck {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {g b : Expr} {N m : Int}
    (hg : ∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env g = .Ok true)
    (h : feval G O P m env b = .Stuck) : ∃ m', feval G O P m' env (.Implies g b) = .Stuck :=
  ⟨max m N, by
    rw [fevalA, hg _ (le_max_right _ _)]
    simp [feval_boolA, (Inox.FMono.feval_mono_all hO (le_max_left m N) _ _).stuck h]⟩

theorem or_head_stuck {G : Graph} {O : Oracle} {P : Program} {env : Env} {b : Expr}
    {bs : List Expr} {m : Int} (h : feval G O P m env b = .Stuck) :
    feval G O P m env (.Or (b :: bs)) = .Stuck := by
  simp only [fevalA]
  rw [feval_orA]
  simp [feval_boolA, h]

theorem or_tail_stuck {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {a : Expr} {bs : List Expr} {N m : Int}
    (ha : ∀ f, N ≤ f → feval G O P f env a = .Ok (.BoolV false))
    (h : feval G O P m env (.Or bs) = .Stuck) :
    ∃ m', feval G O P m' env (.Or (a :: bs)) = .Stuck := by
  have h' := (Inox.FMono.feval_mono_all hO (le_max_left m N) _ _).stuck h
  refine ⟨max m N, ?_⟩
  simp only [fevalA] at h' ⊢
  rw [feval_orA]
  simp [feval_boolA, ha _ (le_max_right _ _), h']

/-- A disjunction whose first disjunct is a Boolean or gets stuck, that gets stuck, as its first
disjunct on its own does or the first is false and the others do. -/
theorem or_stuck_cases {G : Graph} {O : Oracle} {P : Program} {env : Env} {a : Expr}
    {as : List Expr} {m : Int} (h : feval G O P m env (.Or (a :: as)) = .Stuck) :
    feval G O P m env (.Or [a]) = .Stuck ∨
      feval G O P m env a = .Ok (.BoolV false) ∧ feval G O P m env (.Or as) = .Stuck := by
  simp only [fevalA] at h ⊢
  rw [feval_orA] at h ⊢
  split at h
  · next c hc =>
    cases c with
    | true => simp at h
    | false => exact .inr ⟨Lowered.eval_bool_ok hc, by simpa using h⟩
  · next hc => exact .inl (by simp)
  · cases h

theorem or_single_stuck {G : Graph} {O : Oracle} {P : Program} {env : Env} {a : Expr}
    {as : List Expr} {m : Int} (h : feval G O P m env (.Or [a]) = .Stuck) :
    feval G O P m env (.Or (a :: as)) = .Stuck := by
  simp only [fevalA] at h ⊢
  rw [feval_orA] at h ⊢
  split at h
  · next c hc => cases c <;> simp [feval_orA] at h
  · next hc => simp
  · cases h

/-- A guard whose conjuncts have Boolean values has one, and its conjuncts say what they do where it holds. -/
theorem guardConjs_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env} {Q : Expr → Prop} (g : Expr)
    (h : ∀ c ∈ guardConjs g, ∃ b N, (∀ f, N ≤ f → feval_boolA A G O P f env c = .Ok b) ∧ (b = true → Q c)) :
    ∃ b N, (∀ f, N ≤ f → feval_boolA A G O P f env g = .Ok b) ∧ (b = true → ∀ c ∈ guardConjs g, Q c) := by
  unfold guardConjs at h ⊢
  split at h
  · next gs =>
    obtain ⟨b, N, h1, h2⟩ := andA_eval (A := A) (G := G) (O := O) (P := P) (env := env) (Q := Q) (gs.map fun c => (c, c))
      fun a ha => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        exact h c hc
    refine ⟨b, N, fun f hf => ?_, fun hb c hc => h2 hb (c, c) (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
    have := h1 f hf
    simp only [List.map_map, Function.comp_def, List.map_id'] at this
    simp only [feval_boolA, fevalA, this]
  · next hg =>
    obtain ⟨b, N, h1, h2⟩ := h g (.head _)
    exact ⟨b, N, h1, fun hb c hc => by cases List.mem_singleton.mp hc; exact h2 hb⟩

/-- The program types the values of `UWitV`. -/
theorem uwitV_typed {O : Oracle} (hO : O.Sound) {P : Program} {v : Value} {T : Ty} (h : UWitV O P v T) :
    ∃ E, O.has_type P E v T = true := by
  rcases h with h | ⟨-, h⟩
  · exact ⟨.Env [] [], witV_typed hO h⟩
  · exact h

/-- The call that guards a parameter (`typGuard`) has a Boolean value, and where it is true, the value of the variable
is lowered from one of the type of the parameter. -/
theorem typGuard_eval {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {up : Value → Value}
    {M : List (Id × List Ty × Id)} (hO : O.Sound) (hU : UpOk G O Ps P S C Cd up M CT) {ω : List (Id × Id)} {tps : List (Id × Ty)}
    {ps : List Param} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) {p : Param} {c : Expr}
    (h : typGuard S ω tps p = some c) :
    ∃ b N, (∀ f, N ≤ f → feval_bool G O P f env' c = .Ok b) ∧
      (b = true → ∀ q ∈ ps, typGuard S ω tps q = some c → PickG O Ps S C Cd CT up ω (env_vars env') q) := by
  have key : ∀ {q : Param}, typGuard S ω tps q = some c → ∃ k g v', c = .FunctionInvocation g [] [.Variable k] ∧
      lookup_var (env_vars env') k = .Ok v' ∧
      (∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] (env_types env') [v'] = .Ok (.BoolV b)) ∧
      ((∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
        PickG O Ps S C Cd CT up ω (env_vars env') q) := by
    intro q h
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · unfold typDataGuard at h
      split at h
      · next k g s' hk htf =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        obtain ⟨T', hlk, rfl⟩ : ∃ T', tps.lookup k = some T' ∧ T' = .ADTType s' [] := by
          cases hlk : tps.lookup k with
          | none => simp [hlk] at h1
          | some T' => simp only [hlk] at h1; exact ⟨T', rfl, Inox.Lowered.tyEq_eq _ _ _ h1⟩
        obtain ⟨v', hl, hwv⟩ := htps k _ hlk (by simp [uwitKind])
        rcases hwv with hwv | ⟨-, E', ht⟩
        · exact absurd hwv (by simp [WitV, WitV.WitV0, keptTy])
        have hmem := typFnOf_mem htf
        refine ⟨k, g, v', rfl, hl, hU.total v' _ g s' E' (env_types env') hmem ht, fun hg => ?_⟩
        have hty := fun E (hE : env_types E = []) => hU.guarded v' _ g s' E E' hmem hE ht hg
        refine ⟨k, _, v', ?_, ?_, hl, fun E hE => (hty E hE).1, (hty (.Env [] []) rfl).2⟩
        · revert h2
          cases (pparam q).2 with
          | ADTType s0 Ts => intro _; cases Ts <;> simp [uwitVar, hk, pwitKind, uwitKind, fieldKindOfTy, erase_all]
          | _ => intro h; simp at h
        · revert h2
          cases (pparam q).2 <;> intro h <;> first | rfl | simp at h
      · cases h
    · unfold typSymGuard at h
      split at h
      · next k T0 K g A hk hs =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Option.any_eq_true,
          Bool.not_eq_true', Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨⟨⟨A', hlk, hA⟩, hd⟩, hw⟩, hn⟩, rfl⟩ := h
        obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hA
        obtain ⟨v', hl, hwv⟩ := htps k _ hlk (by simp [symSort_dataLike hd])
        obtain ⟨E', ht⟩ := uwitV_typed hO hwv
        have hmem := List.mem_of_find?_eq_some hs
        have hT : T0 = (pparam q).2 := Inox.Lowered.tyEq_eq _ _ _
          (List.find?_some (p := fun e : Ty × LK × Id × Ty => tyEq 100 e.1 (pparam q).2) hs)
        subst hT
        refine ⟨k, g, v', rfl, hl, hU.symTotal v' _ K g _ E' (env_types env') hmem ht, fun hg => ?_⟩
        have hty := fun E (hE : env_types E = []) => hU.symGuarded v' _ K g _ E E' hmem hd hE ht hg
        refine ⟨k, K, v', ?_, hw, hl, fun E hE => (hty E hE).1, (hty (.Env [] []) rfl).2⟩
        simp [uwitVar, hk, hn, LSig.symKind, hs]
      · cases h
  obtain ⟨k, g, v', rfl, hl, ⟨b, f0, hb0⟩, -⟩ := key h
  refine ⟨b, f0, fun f hf => by simp [fevalA, feval_boolA, feval_listA, hl, hb0 f hf], ?_⟩
  rintro rfl q - hq
  obtain ⟨k1, g1, v1, he, hl1, -, hp⟩ := key hq
  cases he
  obtain rfl : v' = v1 := by rw [hl] at hl1; cases hl1; rfl
  exact hp ⟨f0, _, hb0 f0 (le_refl _)⟩

theorem nth_of_forall₂ {R : Value → Ty → Prop} : ∀ {vs : List Value} {Ts : List Ty}, List.Forall₂ R vs Ts →
    ∀ {i : Int} {T : Ty}, 1 ≤ i → Ts[(i - 1).toNat]? = some T → ∃ v, nth vs i = .Ok v ∧ R v T
  | _, _, .nil, i, T, _, h => by simp at h
  | v :: vs, T0 :: Ts, .cons h hr, i, T, hi, hT => by
    unfold nth
    by_cases h1 : i = 1
    · subst h1
      simp only [Int.sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at hT
      subst hT
      exact ⟨v, by simp, h⟩
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 2 := ⟨(i - 2).toNat, by omega⟩
      obtain ⟨w, hw, hR⟩ := nth_of_forall₂ hr (i := (n : Int) + 1) (T := T) (by omega) (by
        rw [show ((n : Int) + 2 - 1).toNat = n + 1 by omega, List.getElem?_cons_succ] at hT
        rw [show ((n : Int) + 1 - 1).toNat = n by omega]
        exact hT)
      exact ⟨w, by rw [dite_eq_right h1, show (n : Int) + 2 - 1 = n + 1 by omega]; exact hw, hR⟩

/-- A part of a variable of the query has a value, of the type of the part. -/
theorem tpsPart_eval {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {up : Value → Value}
    {M : List (Id × List Ty × Id)} (hO : O.Sound) (hU : UpOk G O Ps P S C Cd up M CT)
    {tps : List (Id × Ty)} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) : ∀ (e : Expr) {A : Ty}, tpsPart tps e = some A →
        ∃ v E, (∀ f, feval G O P f env' e = .Ok v) ∧ O.has_type P E v A = true
  | .Variable k, A, h => by
    obtain ⟨hl, hd⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨v, hv, hw⟩ := htps k A hl (by simp [hd])
    obtain ⟨E, ht⟩ := uwitV_typed hO hw
    exact ⟨v, E, fun f => by simp [fevalA, hv], ht⟩
  | .TupleSelect a i, A, h => by
    unfold tpsPart at h
    split at h
    · next Ts ha =>
      split at h
      · next hi =>
        obtain ⟨v, E, hv, ht⟩ := tpsPart_eval hO hU htps a ha
        obtain ⟨vs, rfl, hvs⟩ := hU.tuples v Ts E ht
        obtain ⟨w, hw, hwt⟩ := nth_of_forall₂ hvs hi h
        exact ⟨w, E, fun f => by simp [fevalA, hv, hw], hwt⟩
      · cases h
    · cases h

/-- The guards that `typPartGuard` accepts have Boolean values. -/
theorem typPartGuard_eval {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hU : UpOk G O Ps P S C Cd up M CT) {tps : List (Id × Ty)} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) {c : Expr} (h : typPartGuard S tps c = true) :
    ∃ b N, ∀ f, N ≤ f → feval_bool G O P f env' c = .Ok b := by
  unfold typPartGuard at h
  split at h
  · next b => exact ⟨b, 0, fun f _ => by simp [feval_boolA, fevalA]⟩
  · next g a =>
    obtain ⟨A, hA, h⟩ := (Option.any_eq_true ..).mp h
    obtain ⟨v, E, hv, ht⟩ := tpsPart_eval hO hU htps a hA
    obtain ⟨b, f0, hb⟩ : ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] (env_types env') [v] = .Ok (.BoolV b) := by
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨T, g', s'⟩, hm, rfl, hA⟩ | ⟨⟨T, K, g', A'⟩, hm, rfl, hA⟩
      · obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hA
        exact hU.total v T _ s' E _ hm ht
      · obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hA
        exact hU.symTotal v T K _ _ E _ hm ht
    exact ⟨b, f0, fun f hf => by simp [fevalA, feval_boolA, feval_listA, hv, hb f hf]⟩
  · cases h

/-- The guards that `typPartGuards` accepts have Boolean values. -/
theorem typPartGuards_eval {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hO : O.Sound)
    (hU : UpOk G O Ps P S C Cd up M CT) {tps : List (Id × Ty)} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ {n : Nat} {c : Expr}, typPartGuards S tps n c = true → ∃ b N, ∀ f, N ≤ f → feval_bool G O P f env' c = .Ok b
  | 0, _, h => typPartGuard_eval hO hU htps (by simpa only [typPartGuards] using h)
  | n + 1, c, h => by
    unfold typPartGuards at h
    split at h
    · next gs e =>
      cases e
      obtain ⟨b, N, h1, -⟩ := guardConjs_eval (G := G) (O := O) (P := P) (env := env') (.And gs) (Q := fun _ => True)
        fun c hc => let ⟨b, N, h⟩ := typPartGuards_eval hO hU htps (List.all_eq_true.mp h c hc); ⟨b, N, h, fun _ => trivial⟩
      exact ⟨b, N, h1⟩
    · exact typPartGuard_eval hO hU htps h

/-- Where `e` gets stuck, so does what `trueCheck` lowers it to with `sk`. -/
theorem true_stuck {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (hpf : partialFns Ps = true) (hSP : S.isPartial = true) (hSL : S.loose = false)
    {M : List (Id × List Ty × Id)}
    {Px : (Id → Option (Expr × LK)) → Expr → Expr → Bool} {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env} :
    ∀ {nx : QInsts} (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int),
      env_types env = [] → EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
      trueCheck S true Px M ω tps nx n Γ e b' = true →
      feval Gs O Ps fuel env e = .Stuck →
      ∃ m, feval G O P m env' b' = .Stuck
  | _, 0, _, _, _, _, _, _, _, h, _ => by simp [trueCheck] at h
  | nx, n + 1, Γ, env, e, b', fuel, hty, hE, h, he => by
    have low : ∀ {a a' : Expr} {k : LK} {fuel : Int}, Lowers S Γ a a' k →
        feval Gs O Ps fuel env a = .Stuck → ∃ m, feval G O P m env' a' = .Stuck :=
      fun hl hs => lowers_stuck0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
        hPS hpf hSP hSL hS0 hl hE (by envty) hs
    have hnt : S.total = false := by
      cases ht : S.total
      · rfl
      · rw [hC.totalP ht] at hpf; cases hpf
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with h | h
      · exact low ((lowers_sound _ 1000).1 _ _ _ _ h) he
      · rw [Inox.FMono.feval_propForm (Bool.and_eq_true_iff.mp h).1] at he; cases he
    · split at h
      · simp only [fevalA] at he; cases he
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_true, hnt, Bool.false_or,
            List.all_eq_true] at h
          obtain ⟨⟨⟨h0, hl⟩, ht⟩, hb⟩ := h
          obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
          simp only [fevalA] at he
          split at he
          · next vs hvs =>
            obtain ⟨-, hb0 | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv (hSrc.inl _ _ _ hinl) hFS he
            · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs])
              rw [hbs] at hb0; cases hb0
            · have hty0 : env_types (.Env (bind_types tparams [] (env_types env)) bs) = [] := by
                cases tparams <;> simp [env_types, bind_types]
              exact true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
                hPS hS0 hpf hSP hSL n _ _ body b' _ (by cases tparams <;> rfl) (envOk_inline hE hvs hbs) hb hbody
          · next hsl =>
            obtain ⟨a, ha, hsa⟩ := list_stuck hsl
            exact absurd hsa (total_not_stuck hO (envOk_all hE) (totalB_sound (ht a ha)) fuel)
          · cases he
        · cases h
      · cases h
    · split at h
      · simp only [fevalA] at he; cases he
      · next p q na bs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        have hna := (lowers_sound _ 1000).1 _ _ _ _ hna
        simp only [fevalA] at he
        split at he
        · next c hc =>
          cases c with
          | false => simp at he
          | true =>
            obtain ⟨_, _, r1, N1, e1⟩ :=
              lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
                hS0 fuel.toNat hna B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _
                (not_of (Lowered.eval_bool_ok hc))
            rw [any_prim r1 (by rfl)] at e1
            obtain ⟨m, hm⟩ := true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS hS0 hpf hSP hSL n Γ env (.Or [q]) (.Or bs) fuel hty hE hq (by
                simp only [dite_true] at he
                simp only [fevalA]
                rw [feval_orA]
                split at he
                · cases he
                · next hq => simp
                · cases he)
            exact or_tail_stuck hO e1 hm
        · next hc =>
          obtain ⟨m, hm⟩ := low (fuel := fuel) hna (by simp only [fevalA, hc])
          exact ⟨m, or_head_stuck hm⟩
        · cases he
      · next q b'' =>
        simp only [Bool.and_eq_true, Bool.not_true, hnt, Bool.false_or] at h
        exact low (.orCons (.weaken ((lowers_sound _ 1000).1 _ _ _ _ h.1) rfl) .orNil) he
      · next q bs _ =>
        simp only [Bool.and_eq_true, Bool.not_true, hnt, Bool.false_or] at h
        obtain ⟨m, hm⟩ :=
          low (.orCons (.weaken ((lowers_sound _ 1000).1 _ _ _ _ h.1) rfl) .orNil) he
        refine ⟨m, ?_⟩
        rcases or_stuck_cases hm with hm | ⟨-, hm⟩
        · rw [fevalA, feval_orA] at hm
          unfold feval_boolA at hm
          split at hm
          · next c hc =>
            split at hc
            · next v hv =>
              obtain ⟨b, rfl⟩ := Inox.Lowered.feval_or_bool _ (by simpa only [fevalA] using hv)
              cases b <;> simp_all [feval_orA]
            · cases hc
            · cases hc
          · next hc =>
            split at hc
            · next v hv =>
              obtain ⟨b, rfl⟩ := Inox.Lowered.feval_or_bool _ (by simpa only [fevalA] using hv)
              cases hc
            · next hv => exact hv
            · cases hc
          · cases hm
        · simp [fevalA, feval_orA] at hm
      · next a qs a' bs _ _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        have ha := (lowers_sound _ 1000).1 _ _ _ _ ha
        rcases or_stuck_cases he with hs | ⟨hf, hs⟩
        · obtain ⟨m, hm⟩ := low (.orCons ha .orNil) hs
          exact ⟨m, or_single_stuck hm⟩
        · obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
              hS0 fuel.toNat ha B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _ hf
          rw [any_prim r1 (by rfl)] at e1
          obtain ⟨m, hm⟩ := true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
            hBase hPS hS0 hpf hSP hSL n Γ env (.Or qs) (.Or bs) fuel hty hE hq hs
          exact or_tail_stuck hO e1 hm
      · cases h
    all_goals
      split at h
      · first
          | simp only [fevalA] at he; cases he
          | next hq =>
            obtain ⟨rfl, -⟩ := guardedParts_eq hq
            simp only [fevalA] at he; cases he
      · cases h

/-- Where `e` holds, what `trueCheck` lowers it to holds, where the variables of the query that
its quantifiers bind are of values of their types. -/
theorem true_sound {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S)
    (hTr : TruthOn Gs O Ps (truthOk S)) (hTI : ∀ t T b0 rs, S.tysI t = some T → refChainB T = some (b0, rs) → ∃ gt, G t = some gt ∧
      ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
        (b = true → O.has_type Ps (.Env [] []) v T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {sk : Bool} {Px : (Id → Option (Expr × LK)) → Expr → Expr → Bool}
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (hPx : ∀ Γ env e b' fuel, env_types env = [] → EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
      Px Γ e b' = true → ftruth Gs O Ps fuel env e = .Ok true →
      ∃ N : Int, ∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV true))
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (env : Env) (e b' : Expr) (fuel : Int)
      (nx : QInsts), NoStuckAt nx Gs O Ps env →
      env_types env = [] → EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
      trueCheck S sk Px M ω tps nx n Γ e b' = true →
      ftruth Gs O Ps fuel env e = .Ok true →
      (sk = true → partialFns Ps = true → S.loose = false ∧ ¬ ∃ m, feval G O P m env' b' = .Stuck) →
      ∃ N : Int, ∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [trueCheck] at h
  | n + 1, Γ, env, e, b', fuel, nx, hNx, hty, hE, h, he, hNS => by
    unfold trueCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with h | h
      swap
      · exact hPx Γ env e b' fuel hty hE (Bool.and_eq_true_iff.mp h).2 he
      obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
      obtain ⟨hh, v', rv, N0, hm⟩ :=
        lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat ((lowers_sound
            _ 1000).1 _ _ _
            _ h)
        B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨_, hm⟩
    · split at h
      · next x T0 body0 b'' =>
        obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
        obtain ⟨N, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx
          (ω := (x, k) :: ω) htps n Γ env _ b'' fuel nx hNx hty hE hk he
          fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO (N := 0)
            (fun f _ => by simp [feval_boolA, fevalA]) hm)⟩
        exact ⟨N, fun f hf => by simp [fevalA, feval_boolA, e2 f hf]⟩
      · next b0 f es =>
        split at h
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨h0, hl⟩, -⟩, hb⟩ := h
          obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
          obtain ⟨v, he, hvt⟩ := Inox.Closures.ftruth_vt he
          simp only [fevalA] at he
          split at he
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hinl) hFS he
            have hE' : EnvOk G O P S.cmap C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' CT :=
              envOk_inline hE hvs hbs
            have hty' : env_types (Env.Env (bind_types tparams [] (env_types env)) bs) = [] := by
              cases tparams <;> rfl
            obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hbody hvt
            exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx
              (ω := ω) htps n _ _ body _ m noNx noStuckAt_none hty' hE' hb hm hNS
          · cases he
          · cases he
        · cases h
      · cases h
    · split at h
      · next _ ps body =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsafe, hall⟩, hr⟩ := h
        obtain ⟨hp, hn⟩ := pick_spec (E := env) hO hTW hU htps hty hall
        obtain ⟨m, hm⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hp)
          (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hp) (by
            rintro rfl hSP hpf tys vars bs rfl hbs ⟨m, hm⟩
            exact (hNS rfl hpf).2 (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
              hpf hSP (hNS rfl hpf).1 n _ _ body b' m (by envty) (envOk_uwctx (ω := ω) hE hbs hn) hr hm)))
        obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hm
        have hE' := envOk_uwctx (ω := ω) hE hbs hn
        rw [hx] at hb
        exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'
            m noNx noStuckAt_none
          (by simpa [env_types] using hty) hE' hr hb hNS
      · next p q na bs =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hna, hq⟩ := h
        have he := Inox.FMono.ftruth_bool he (fun _ hv => feval_implies_bool hv)
        simp only [fevalA] at he
        split at he
        · next c hc =>
          obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
                ((lowers_sound _ 1000).1 _
                _ _ _ hna)
            B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _ (not_of (Lowered.eval_bool_ok hc))
          rw [any_prim r1 (by rfl)] at e1
          cases c with
          | true =>
            simp only [dite_true] at he
            split at he
            · next d hd =>
              cases he
              obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx htps
                n Γ env (.Or [q]) (.Or bs) fuel nx hNx hty hE hq
                (Inox.FMono.ftruth_of_bool (or_cons_of_true (Lowered.eval_bool_ok hd)))
                fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (or_tail_stuck hO e1 hm)⟩
              exact ⟨max N1 N2, fun f hf => or_cons_of_false (e1 f (by omega)) (e2 f (by omega))⟩
            · cases he
            · cases he
          | false => exact ⟨N1, fun f hf => or_cons_of_true (e1 f hf)⟩
        · cases he
        · cases he
      · next q b'' =>
        replace h := ((Bool.and_eq_true _ _).mp h).2
        rcases or_cons_true (Inox.FMono.ftruth_bool he (fun _ hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv)) with hq | ⟨-, hn⟩
        · obtain ⟨N, e⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx htps n Γ env q b'' fuel nx hNx hty hE h
            (Inox.FMono.ftruth_of_bool hq)
            fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨m, hm⟩ => (hNS hsk hpf).2 ⟨m, or_head_stuck hm⟩⟩
          exact ⟨N, fun f hf => or_cons_of_true (e f hf)⟩
        · simp [fevalA, feval_orA] at hn
      · next q bs _ =>
        replace h := ((Bool.and_eq_true _ _).mp h).2
        rcases or_cons_true (Inox.FMono.ftruth_bool he (fun _ hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv)) with hq | ⟨-, hn⟩
        · exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx htps n Γ env q (.Or bs) fuel nx hNx hty hE h
            (Inox.FMono.ftruth_of_bool hq) hNS
        · simp [fevalA, feval_orA] at hn
      · next a qs a' bs _ _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hq⟩ := h
        have key : ∀ c, feval Gs O Ps fuel env a = .Ok (.BoolV c) →
            ∃ N1 : Int, ∀ f, N1 ≤ f → feval G O P f env' a' = .Ok (.BoolV c) := by
          intro c hc
          obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ ha)
            B env env' hE (by envty) fuel (Int.self_le_toNat fuel) _ (hc)
          rw [any_prim r1 (by rfl)] at e1
          exact ⟨N1, e1⟩
        rcases or_cons_true (Inox.FMono.ftruth_bool he (fun _ hv => by
          simp only [fevalA] at hv; exact Inox.Lowered.feval_or_bool _ hv)) with ha1 | ⟨ha1, hqs⟩
        · obtain ⟨N1, e1⟩ := key _ ha1
          exact ⟨N1, fun f hf => or_cons_of_true (e1 f hf)⟩
        · obtain ⟨N1, e1⟩ := key _ ha1
          obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx htps n
            Γ env (.Or qs) (.Or bs) fuel nx hNx hty hE hq
            (Inox.FMono.ftruth_of_bool hqs)
            fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (or_tail_stuck hO e1 hm)⟩
          exact ⟨max N1 N2, fun f hf => or_cons_of_false (e1 f (by omega)) (e2 f (by omega))⟩
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k b0 rs hk hrs =>
          have hbk := refChainB_kept hrs
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨⟨⟨⟨hsafe, hpk⟩, hne⟩, hok⟩, hlen⟩, hcomp⟩, hb⟩ := h
          have hux : uwitVar S.wraps S.instOf S.symKind ω x b0 = some (k, primK b0) := by
            simp [uwitVar, hk, pwitKind_kept hbk, witKind, hbk]
          have hall1 : [Param.Param x b0].all (pickOk M S.wraps S.instOf S.symKind ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps S.instOf S.symKind ω (env_vars env') [Param.Param x b0] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is of the base of the refinements
          have hv0 : WitV.WitV0 v b0 := by
            obtain ⟨v', hv', ht'⟩ := one_param hO hTW hp1
            cases hv'
            exact witV0_of_has hO hbk ht'
          obtain ⟨tys, vars0⟩ := env
          -- each predicate of the chain is lowered to a guard of the same value, where those
          -- before it hold
          have hpart : ∀ (y : Id) (p gy : Expr) (as : List Expr),
              gcheck S (varK y b0)
                (uwctx Γ S.wraps S.instOf S.symKind ((y, k) :: ω) [.Param y b0]) as p gy = true →
              (∀ a ∈ as, ∃ fa, feval Gs O Ps fa
                (Env.Env tys (Binding.Binding y v :: vars0)) a = .Ok (.BoolV true)) →
              ∃ c N, (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' gy = .Ok c) ∧
                (c = true → ∃ fu, feval Gs O Ps fu
                  (Env.Env tys (Binding.Binding y v :: vars0)) p = .Ok (.BoolV true)) := by
            intro y p gy as hgc has
            have huy : uwitVar S.wraps S.instOf S.symKind ((y, k) :: ω) y b0 = some (k, primK b0) := by
              simp [uwitVar, pwitKind_kept hbk, witKind, hbk]
            have hall2 : [Param.Param y b0].all (pickOk M S.wraps S.instOf S.symKind ((y, k) :: ω) tps) =
                true := by
              simp only [pickOk, pparam, hux, Bool.and_eq_true] at hpk
              simp only [List.all_cons, List.all_nil, Bool.and_true, pickOk, pparam, huy,
                Bool.and_eq_true]
              exact hpk
            have hpick : pick up S.wraps S.instOf S.symKind ((y, k) :: ω) (env_vars env') [Param.Param y b0] =
                pick up S.wraps S.instOf S.symKind ω (env_vars env') [Param.Param x b0] := by
              simp only [pick, hux, huy]
            obtain ⟨-, hn2⟩ := pick_spec (E := Env.Env tys vars0) hO hTW hU htps hty hall2
            rw [hpick, hv] at hn2
            have hEy := envOk_uwctx (ω := (y, k) :: ω) (ps := [Param.Param y b0])
              (vs := [v]) (bs := [Binding.Binding y v]) hE
              (by simp [param_ids, bind_all]) hn2
            simp only [append_env] at hEy
            have htyy : env_types (Env.Env tys (Binding.Binding y v :: vars0)) = [] := by
              simpa [env_types] using hty
            obtain ⟨c, N, hm, hq⟩ := gcheck_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
              (Env.Env tys (Binding.Binding y v :: vars0)) as p gy
              (kd := varK y b0) (varK_has hv0) hEy htyy has hgc
            exact ⟨c, N, fun f hf => by simp [feval_boolA, hm f hf], hq⟩
          obtain ⟨c, N1, hand, hq0⟩ := chainCheck_eval hO hpart [] [] _ hcomp (by simp) (by simp)
          have hsnd : (rs.zip (chainGuards rs g)).map Prod.snd = chainGuards rs g :=
            List.map_snd_zip (by omega)
          have hfst : (rs.zip (chainGuards rs g)).map Prod.fst = rs :=
            List.map_fst_zip (by omega)
          rw [hsnd] at hand
          have hg1 : ∀ f, N1 ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok c := by
            intro f hf
            have ha := hand f hf
            by_cases h1 : rs.length = 1
            · rw [show chainGuards rs g = [g] by simp [chainGuards, h1], feval_andA] at ha
              split at ha
              · next b hb =>
                split at ha
                · next hbt =>
                  subst hbt
                  simp [feval_andA] at ha
                  rw [hb, ha]
                · next hbt =>
                  simp only [Result.Ok.injEq, Value.BoolV.injEq] at ha
                  subst ha
                  rw [hb]
                  simp only [Bool.not_eq_true] at hbt
                  rw [hbt]
              · cases ha
              · cases ha
            · rw [show chainGuards rs g = chainAnds g by simp [chainGuards, h1]] at ha hlen
              cases g with
              | And gs => simp only [chainAnds] at ha; simp [feval_boolA, fevalA, ha]
              | _ => simp [chainAnds] at hlen; exact absurd (List.length_eq_zero_iff.1 hlen.symm) hne
          have hq : c = true → ∀ a ∈ rs,
              O.DetC QEquiv.SQ (.holds Ps (env_bind (Env.Env tys vars0) a.1 v) a.2) true := by
            intro hc a ha
            rw [← hfst] at ha
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
            obtain ⟨fu, hev⟩ := hq0 hc b hb
            obtain ⟨hhw, hhv⟩ := hTr.holds hO hTW (List.all_eq_true.mp hok _ (List.of_mem_zip hb).1) hev
            exact hTW.det hO hhv
          cases c with
          | false =>
            exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the parameter is of the chain of refinements, so the instance of the quantifier
            -- holds
            have hrt := refChainB_has_type (env := Env.Env tys vars0) hTW T b0 rs hrs hv0 (hq rfl)
            have hpr : O.params_have_types Ps (Env.Env tys vars0) [v]
                [.Param x T] = true :=
              hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((let ⟨_, h⟩ := (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm)
                  implies_stuck hO hg1 h))))
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'' m noNx noStuckAt_none (by simpa [env_types] using hty) hE' hb hb2
              fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO hg1 hm)⟩
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body t k' b'' =>
        split at h
        · next k T' hk htI =>
          obtain ⟨hsafe, h⟩ := (Bool.and_eq_true _ _).mp h
          split at h
          swap
          · cases h
          next b0 rs hrs =>
          have hbk := refChainB_kept hrs
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hkk, hTT⟩, hpk⟩, hb⟩ := h
          subst k'
          have hpe : pair_type [] [] [] T' T = some [] := by
            unfold pairNil at hTT
            split at hTT
            · next h' => exact Inox.Rules.pairTypeFuel_eq h'
            · cases hTT
          have hux : uwitVar S.wraps S.instOf S.symKind ω x b0 = some (k, primK b0) := by
            simp [uwitVar, hk, pwitKind_kept hbk, witKind, hbk]
          have hall1 : [Param.Param x b0].all (pickOk M S.wraps S.instOf S.symKind ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps S.instOf S.symKind ω (env_vars env') [Param.Param x b0] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is of the base of the refinements
          have hv0 : WitV.WitV0 v b0 := by
            obtain ⟨v', hv', ht'⟩ := one_param hO hTW hp1
            cases hv'
            exact witV0_of_has hO hbk ht'
          -- the variable of the query has its value
          obtain ⟨-, v', rv, hl⟩ := hn1.1 k (primK b0) hux
          have hv' : v' = v := vk_primLike_eq (primK_primLike b0) rv
          rw [hv'] at hl
          obtain ⟨gt, hgt, hgtv⟩ := hTI t T' b0 rs htI hrs
          obtain ⟨c, hc, hcT⟩ := hgtv v hv0
          have hcall : ∀ f, 1 ≤ f →
              feval_boolA (asmC G O P) G O P f env' (.FunctionInvocation t [] [.Variable k]) =
                .Ok c := by
            intro f hf
            simp only [feval_boolA, fevalA, feval_listA, hl]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
            simp only [hc]
          cases c with
          | false =>
            exact ⟨1, fun f hf => by simp [fevalA, hcall f hf]⟩
          | true =>
            -- the typing symbol holds, so the parameter is of its type, whose refinements have
            -- no free variables, and the instance of the quantifier at it holds
            obtain ⟨tys, vars0⟩ := env
            simp only [env_types] at hty
            subst hty
            have hty1 : O.has_type Ps (.Env [] vars0) v T = true := by
              have := hTW.respecting _ _ (sq_has_type_alpha (P := Ps) (v := v)
                (tys := []) (v1 := []) (v2 := vars0) hpe)
              simp only [Oracle.answer] at this
              rw [← this]; exact hcT rfl
            have hpr : O.params_have_types Ps (Env.Env [] vars0) [v] [.Param x T] = true :=
              hTW.params_cons_up hO hty1 (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((let ⟨_, h⟩ := (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm)
                  implies_stuck hO hcall h))))
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'' m noNx noStuckAt_none (by simp [env_types]) hE' hb hb2
              fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO hcall hm)⟩
            exact ⟨max 1 N2, fun f hf => by
              simp [fevalA, hcall f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next ps body g b'' hq =>
        obtain ⟨rfl, rfl⟩ := guardedParts_eq hq
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hsafe, hg⟩, hb⟩ := h
        simp only [typGuarded, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
          Option.any_eq_true] at hg
        obtain ⟨hps, hgs⟩ := hg
        -- the guard has a value, and where it holds, the values of the guarded variables are lowered from ones of
        -- the types of the parameters
        obtain ⟨b, f0, hb0, htr⟩ := guardConjs_eval (G := G) (O := O) (P := P) (env := env') g
          (Q := fun c => ∀ p ∈ ps, typGuard S ω tps p = some c → PickG O Ps S C Cd CT up ω (env_vars env') p) (by
            intro c hc
            obtain ⟨p, hp, c', hc', he'⟩ := hgs c hc
            obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he'
            exact typGuard_eval hO hU htps hc')
        cases b with
        | false =>
          exact ⟨f0, fun f hf => by simp [fevalA, hb0 f hf]⟩
        | true =>
          have hpk : ∀ p ∈ ps, pickOk M S.wraps S.instOf S.symKind ω tps p = true ∨
              PickG O Ps S C Cd CT up ω (env_vars env') p := fun p hp => (hps p hp).imp_right fun ⟨c, hc, c', hm, he'⟩ => by
            obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he'
            exact htr rfl _ hm p hp hc
          obtain ⟨hp, hn⟩ := pick_specG (E := env) hO hTW hU htps hty hpk
          obtain ⟨m, hm⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hp)
            (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hp) (by
              rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
              cases heq
              exact (hNS rfl hpf).2 ((let ⟨_, h⟩ := (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                (envOk_uwctx (ω := ω) hE hbs hn) hb hm)
                implies_stuck hO (N := f0) hb0 h))))
          obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm
          cases heq
          have hE' := envOk_uwctx (ω := ω) hE hbs hn
          rw [hx] at hb2
          obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
            hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'' m noNx noStuckAt_none (by simpa [env_types] using hty) hE' hb hb2
            fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO (N := f0) hb0 hm)⟩
          exact ⟨max f0 N2, fun f hf => by
            simp only [fevalA, hb0 f (by omega)]
            simp [feval_boolA, e2 f (by omega)]⟩
      · cases h
    · split at h
      · next ps body g b'' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hg, hb⟩ := h
        obtain ⟨b, f0, hb0⟩ := typPartGuards_eval hO hU htps hg
        cases b with
        | false =>
          exact ⟨f0, fun f hf => by simp [fevalA, hb0 f hf]⟩
        | true =>
          obtain ⟨N, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr
            hTI hU hPx htps n Γ env _ b'' fuel nx hNx hty hE hb he
            fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO (N := f0) hb0 hm)⟩
          exact ⟨max f0 N, fun f hf => by
            simp only [fevalA, hb0 f (by omega)]
            simp [feval_boolA, e2 f (by omega)]⟩
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k s Ts f s' hk hfi =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨hsafe, htk⟩, hdk⟩, hok⟩, hg⟩, hb⟩ := h
          have hmem := List.mem_of_find?_eq_some hfi
          obtain rfl : Ty.ADTType s Ts = T := by
            have := List.find?_some hfi
            exact Inox.Lowered.tyEq_eq _ _ _ this
          -- the value of the variable of the query, of the datatype of the sort
          obtain ⟨T', hlk, hT'⟩ : ∃ T', tps.lookup k = some T' ∧ T' = .ADTType s' [] := by
            cases hlk : tps.lookup k with
            | none => simp [hlk] at htk
            | some T' => simp only [hlk] at htk; exact ⟨T', rfl, Inox.Lowered.tyEq_eq _ _ _ htk⟩
          subst hT'
          obtain ⟨v', hl, hwv⟩ := htps k _ hlk (by simp [uwitKind])
          rcases hwv with hwv | ⟨-, E', ht⟩
          · exact absurd hwv (by simp [WitV, WitV.WitV0, keptTy])
          obtain ⟨tys, vars0⟩ := env
          simp only [env_types] at hty
          subst hty
          obtain ⟨hinv, hhas, hvk⟩ := hU.inv v' s Ts f s' (.Env [] vars0) E' hmem rfl ht
          have hux : uwitVar S.wraps S.instOf S.symKind ω x (.ADTType s Ts) =
              some (k, fieldKindOfTy S.instOf (.ADTType s Ts)) := by
            cases Ts <;> simp [uwitVar, hk, pwitKind, uwitKind, fieldKindOfTy, erase_all]
          have hn1 : UOk S.cmap C S.kinds Cd S.wraps S.instOf S.symKind ω (env_vars env') CT
              [.Param x (.ADTType s Ts)] [up v'] := by
            simp only [UOk, and_true]
            intro y k1 h1
            rw [hux] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact ⟨hhas, v', hvk, hl⟩
          have hE1 := envOk_uwctx (ω := ω) (ps := [Param.Param x (.ADTType s Ts)])
            (bs := [Binding.Binding x (up v')]) hE (by simp [param_ids, bind_all]) hn1
          have hlx : lookup_var (env_vars (Env.Env [] (append_env [Binding.Binding x (up v')] vars0)))
              x = .Ok (up v') := by simp [env_vars, append_env, lookup_var]
          -- the invariant has a value, and what it is lowered to has the same
          obtain ⟨fu, w, hw, hkw⟩ := dkind_eval (Cd := Cd) hO hSrc.inl hC.kinds hU.shapes
            (fun f ps b h => let ⟨tp, h, _⟩ := hInl f ps b h; ⟨tp, h⟩) 100 _ _
            (Env.Env [] (append_env [Binding.Binding x (up v')] vars0)) _ _ (isBoolK_eq hdk)
            (fun z k1 hz => by
              split at hz
              · next h1 =>
                subst h1; cases hz
                exact ⟨_, hlx, by simpa only [fieldKindOfTy] using hhas⟩
              · cases hz)
            (fun z cs hz => by
              split at hz
              · next h1 =>
                subst h1
                simp only [fieldKindOfTy] at hhas
                generalize up v' = u at hhas hlx
                cases hhas with
                | data hc0 hr0 =>
                  exact ⟨_, hlx, _, _, _, rfl, hU.shapes _ _ hz _ _ _ hc0⟩
              · cases hz)
          cases hkw with
          | bool c =>
          have hw0 := hw (max fu 0) (le_max_left _ _)
          obtain ⟨_, _, r1, N1, e1⟩ :=
            lowers_eval0N hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
              hS0 (max fu 0).toNat (.weaken (k' := .any) ((lowers_sound _ 1000).1 _ _ _ _ hg) rfl) B _ env' hE1 (by envty)
              (max fu 0) (Int.self_le_toNat _) _ hw0
          rw [any_prim r1 (by rfl)] at e1
          have hg1 : ∀ f, N1 ≤ f → feval_boolA (asmC G O P) G O P f env' g = .Ok c :=
            fun f hf => by simp [feval_boolA, e1 f hf]
          cases c with
          | false => exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the invariant holds, so the value of the input is of the sort, and the instance of
            -- the quantifier at it holds
            have hw0 := hTr hok hw0
            have hty1 := hinv ⟨max fu 0, by
              simp only [fevalA, feval_listA, hlx] at hw0
              simpa only [env_types] using hw0⟩
            have hpr : O.params_have_types Ps (Env.Env [] vars0) [up v'] [.Param x (.ADTType s Ts)] =
                true := hTW.params_cons_up hO hty1 (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns (nx := noNx) hC (by simpa [noNx] using hsafe) noStuckAt_none ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((let ⟨_, h⟩ := (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x (.ADTType s Ts)]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm)
                  implies_stuck hO hg1 h))))
            obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x (.ADTType s Ts)]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'' m noNx noStuckAt_none (by simp [env_types]) hE' hb hb2
              fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO hg1 hm)⟩
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body =>
        split at h
        · next k b0 rs hk hrs =>
          have hbk := refChainB_kept hrs
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨⟨hsafe, hpk⟩, htriv⟩, hb⟩ := h
          have hux : uwitVar S.wraps S.instOf S.symKind ω x b0 = some (k, primK b0) := by
            simp [uwitVar, hk, pwitKind_kept hbk, witKind, hbk]
          have hall1 : [Param.Param x b0].all (pickOk M S.wraps S.instOf S.symKind ω tps) = true := by
            simp [hpk]
          obtain ⟨hp1, hn1⟩ := pick_spec (E := env) hO hTW hU htps hty hall1
          obtain ⟨v, hv⟩ : ∃ v, pick up S.wraps S.instOf S.symKind ω (env_vars env') [Param.Param x b0] =
              [v] := ⟨_, rfl⟩
          rw [hv] at hp1 hn1
          -- the value of the parameter is of the base of the refinements
          have hv0 : WitV.WitV0 v b0 := by
            obtain ⟨v', hv', ht'⟩ := one_param hO hTW hp1
            cases hv'
            exact witV0_of_has hO hbk ht'
          obtain ⟨tys, vars0⟩ := env
          -- the predicates are `true`, so the parameter is of the refinements
          have hrt := refChainB_has_type (env := Env.Env tys vars0) hTW T b0 rs hrs hv0
            fun a ha => by
              obtain ⟨y, p⟩ := a
              have hp : p = .BooleanLiteral true := isTrueLit_eq (htriv _ ha)
              subst hp
              have hev : feval Gs O Ps fuel
                  (Env.Env tys (Binding.Binding y v :: vars0)) (.BooleanLiteral true) =
                  .Ok (.BoolV true) := by simp [fevalA]
              obtain ⟨hhw, hhv⟩ := hTr.holds hO hTW (by simp [truthOk, heldE]) hev
              exact hTW.det hO hhv
          have hpr : O.params_have_types Ps (Env.Env tys vars0) [v]
              [.Param x T] = true :=
            hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
          obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm))))
          obtain ⟨hb2, tys', vars', bs, heq, hbs, hx⟩ := finst_ok hm2
          cases heq
          have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x b0]) hE
            (by simpa [param_ids] using hbs) hn1
          rw [hx] at hb2
          exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
            hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b' m noNx noStuckAt_none (by simpa [env_types] using hty) hE' hb hb2 hNS
        · cases h
      · cases h
    · split at h
      · next x T body g b'' =>
        split at h
        · next k bts parts hk hdom =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            List.all_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨hsafe, hpk⟩, hne⟩, hok⟩, hlen⟩, hcomp⟩, hb⟩ := h
          obtain ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩ :=
            tup_pick hO hTW hU htps hty hk hpk
          obtain ⟨tys, vars0⟩ := env
          -- each predicate is lowered to a guard of the same value
          have hgs : ∀ a ∈ parts.zip (chainGuards parts g), ∃ c N,
              (∀ f, N ≤ f → feval_boolA (asmC G O P) G O P f env' a.2 = .Ok c) ∧
              (c = true → O.DetC QEquiv.SQ (.holds Ps (bindsEnv (Env.Env tys vars0) vs a.1.1) a.1.2)
                true) := by
            rintro ⟨⟨bnd, p⟩, gy⟩ ha
            obtain ⟨hbok, hgc⟩ := hcomp _ ha
            have hEy := envOk_selCtx (G := G) (O := O) (P := P) (K := S.cmap) (C := C)
              (T := S.kinds) (Cd := Cd) (B := B) hwv' hl bnd Γ (Env.Env tys vars0) hbok hE
            have htyy : env_types (bindsEnv (Env.Env tys vars0) vs bnd) = [] := by
              rw [bindsEnv_types]; exact hty
            obtain ⟨c, N, hm, hq⟩ := gcheck_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
              _ [] p gy (bindsEnv_kinds hwv' hbok (Env.Env tys vars0)) hEy htyy (by simp) hgc
            refine ⟨c, N, fun f hf => by simp [feval_boolA, hm f hf], fun hc => ?_⟩
            obtain ⟨fu, hev⟩ := hq hc
            obtain ⟨hhw, hhv⟩ := hTr.holds hO hTW (hok _ (List.of_mem_zip ha).1) hev
            exact hTW.det hO hhv
          obtain ⟨c, N1, hg1, hq⟩ := chainGuard_eval (Q := fun a : Binds × Expr =>
              O.DetC QEquiv.SQ (.holds Ps (bindsEnv (Env.Env tys vars0) vs a.1) a.2) true)
            hne hlen hgs
          cases c with
          | false =>
            exact ⟨N1, fun f hf => by simp [fevalA, hg1 f hf]⟩
          | true =>
            -- the tuple is of the domain, so the instance of the quantifier holds
            have hrt := tupDom_has_type (O := O) (Ps := Ps) (env := Env.Env tys vars0) hTW hdom hwv'
              (hq rfl)
            have hpr : O.params_have_types Ps (Env.Env tys vars0) [.TupleV vs]
                [.Param x T] = true :=
              hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
            obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((let ⟨_, h⟩ := (true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bts)]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm)
                  implies_stuck hO hg1 h))))
            obtain ⟨hb2, tys', vars', bs', heq, hbs, hx⟩ := finst_ok hm2
            cases heq
            have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bts)]) hE
              (by simpa [param_ids] using hbs) hn1
            rw [hx] at hb2
            obtain ⟨N2, e2⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b'' m noNx noStuckAt_none (by simpa [env_types] using hty) hE' hb hb2
              fun hsk hpf => ⟨(hNS hsk hpf).1, fun ⟨_, hm⟩ => (hNS hsk hpf).2 (implies_stuck hO hg1 hm)⟩
            exact ⟨max N1 N2, fun f hf => by
              simp [fevalA, hg1 f (by omega), feval_boolA, e2 f (by omega)]⟩
        · cases h
      · cases h
    · split at h
      · next x T body =>
        split at h
        · next k bts parts hk hdom =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨⟨hsafe, hpk⟩, htriv⟩, hb⟩ := h
          obtain ⟨vs, ks, hks, hwv', hux, hp1, hn1, hl⟩ :=
            tup_pick hO hTW hU htps hty hk hpk
          obtain ⟨tys, vars0⟩ := env
          -- the predicates are `true`, so the tuple is of the domain
          have hrt := tupDom_has_type (O := O) (Ps := Ps) (env := Env.Env tys vars0) hTW hdom hwv'
            fun a ha => by
              obtain ⟨bnd, p⟩ := a
              have hp : p = .BooleanLiteral true := isTrueLit_eq (htriv _ ha)
              subst hp
              have hev : feval Gs O Ps fuel (bindsEnv (Env.Env tys vars0) vs bnd)
                  (.BooleanLiteral true) = .Ok (.BoolV true) := by simp [fevalA]
              obtain ⟨hhw, hhv⟩ := hTr.holds hO hTW (by simp [truthOk, heldE]) hev
              exact hTW.det hO hhv
          have hpr : O.params_have_types Ps (Env.Env tys vars0) [.TupleV vs]
              [.Param x T] = true :=
            hTW.params_cons_up hO (hTW.detC _ _ hrt) (hO.params_of_det Oracle.Det.params_nil)
          obtain ⟨m, hm2⟩ := forall_true hO he _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
              (instSk_ns hC hsafe hNx ((Inox.Local.pht_capture_iff hO hTW).2 hpr) (by
                rintro rfl hSP hpf tys vars bs heq hbs ⟨m, hm⟩
                cases heq
                exact (hNS rfl hpf).2 ((true_stuck hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hpf hSP (hNS rfl hpf).1 n _ _ body _ m (by envty)
                  (envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bts)]) hE
                    (by simpa [param_ids] using hbs) hn1) hb hm))))
          obtain ⟨hb2, tys', vars', bs', heq, hbs, hx⟩ := finst_ok hm2
          cases heq
          have hE' := envOk_uwctx (ω := ω) (ps := [Param.Param x (.TupleType bts)]) hE
            (by simpa [param_ids] using hbs) hn1
          rw [hx] at hb2
          exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
            hBase hPS hS0 hTr hTI hU hPx htps n _ _ body b' m noNx noStuckAt_none (by simpa [env_types] using hty) hE' hb hb2 hNS
        · cases h
      · cases h
    · split at h
      · split at h
        · next x _ =>
          obtain ⟨⟨k, T1⟩, -, hk⟩ := List.any_eq_true.mp h
          exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU hPx
            (ω := (x, k) :: ω) htps n Γ env _ b' fuel nx hNx hty hE hk he hNS
        · cases h
      · cases h


/-- Whether the values of `e` are Booleans: a call of a function without type arguments that is
inlined, whose body is one. -/
def boolShaped (S : LSig) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .FunctionInvocation f [] es => match S.inl f with
    | some (ps, body) => S.baseTy && ps.length == es.length && boolShaped S n body
    | none => false
  | _ + 1, _ => false

theorem boolShaped_bool {O : Oracle} {Ps : Program} {S : LSig}
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hNi : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none) :
    ∀ (n : Nat) (env : Env) (e : Expr) (fuel : Int) (v : Value), boolShaped S n e = true →
      feval Gs O Ps fuel env e = .Ok v → ∃ b, v = .BoolV b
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
        obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
        simp only [fevalA] at he
        split at he
        · next vs hvs =>
          obtain ⟨-, bs, -, hbody⟩ := fcall_inv (hNi _ _ _ hinl) hFS he
          exact boolShaped_bool hInl hNi n _ body _ v h.2 hbody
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
      | some (_, Γx, a) => trueCheck S false (fun _ _ _ => false) M ω tps noNx 1000 Γx a q'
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

/-- The conjunction of `es`, the only one of them where there is one. -/
def andOf : List Expr → Expr
  | [e] => e
  | es => .And es

/-- The quantifiers over `ps` that hold where that of the conjunction of `pre ++ bs` does: for each
conjunct of `bs`, that of its implication from those before it, as an instance where one of these
gets stuck is skipped. -/
def andFrom (ps : List Param) : List Expr → List Expr → List Expr
  | _, [] => []
  | pre, b :: bs => .Forall ps (.Implies (andOf pre) b) :: andFrom ps (pre ++ [b]) bs

/-- The quantifiers over `ps` that hold where that of the conjunction of `bs` does: that of the first
conjunct where it is a Boolean (`boolHead`, or `bx`), and those of `andFrom` for the others. -/
def andSplits (bx : Expr → Bool) (ps : List Param) : List Expr → List Expr
  | [] => []
  | b :: bs => (if boolHead b || bx b then [.Forall ps b] else []) ++ andFrom ps [b] bs

/-- Whether the call of the function `f` without type parameters at `es`, one of `X`, where it is
false, is lowered to `b'`, which is then false, as the body of the function is (`falseCheck`). -/
def falseCallCheck (S : LSig) (Pi : Program) (τok : TypGuards) (Γ : Id → Option (Expr × LK))
    (cg : Wits) (ω : List (Id × Id)) (X : List Expr) (f : Id) (es : List Expr)
    (b' : Expr) : Bool :=
  X.any (Inox.Lowered.exprEq 1000 (.FunctionInvocation f [] es)) && match S.inl f with
    | some (ps, body) =>
      ps.length == es.length && falseCheck S Pi τok cg ω 1000 (inlineCtx Γ ps es) body b'
    | none => false

/-- The Boolean that evaluates to the truth of the proposition `p`, a Boolean or a conjunction of
Booleans, as `boolHead` or `bx` tell. -/
def boolOfP (bx : Expr → Bool) : Expr → Option Expr
  | .PropAnd [p] => if boolHead p || bx p then some p else none
  | .PropAnd ps => if ps.all (fun p => boolHead p || bx p) then some (.And ps) else none
  | p => if boolHead p || bx p then some p else none

/-- The quantifier `q` over an implication of propositions as one over an implication of Booleans, with
the parameters of the quantifier that the conclusion is, if it is one, which the premise doesn't
read (`pullQ_holds`). -/
def pullQ (bx : Expr → Bool) : Expr → Option Expr
  | .Forall ps (.PropImplies p (.Forall qs b)) => (boolOfP bx p).bind fun p' =>
    if (boolHead b || bx b) && (param_ids (ps ++ qs)).Nodup &&
      (param_ids qs).all (fun y => !occurs_free y p') then some (.Forall (ps ++ qs) (.Implies p' b))
    else none
  | .Forall ps (.PropImplies p b) => (boolOfP bx p).bind fun p' =>
    if boolHead b || bx b then some (.Forall ps (.Implies p' b)) else none
  | _ => none

/-- The values of sorts with an equality of their own that `paramsInhabited` takes: the equality
evaluates on the fields (`eqEvB`), and, for a value that is to be the same as itself (`r`), the
values of comparable types are equal to themselves (`se`) and the sort at its type arguments is
comparable. -/
def selfQe (se : Bool) (Pi : Program) (r : Bool) (s : Id) (tps Fs : List Ty) : Bool :=
  eqEvB Pi s tps Fs && (!r || se && Inox.Quotient.cmpT (Inox.Quotient.cmpSorts Pi) false (.ADTType s tps))

/-- The parameters `ps` have values of their types (`inhabited`), at some depth up to 20: under
partial functions (`pt`), a function type has the functions that return on no argument, and the
values may be of sorts with an equality of their own (`selfQe`). -/
def paramsInhabited (nf pt se : Bool) (Pi : Program) (ps : List Param) : Bool :=
  (List.range 20).any fun n => ps.all fun | .Param _ T => inhabitedR nf pt (pCs Pi) (pSs Pi) (selfQe se Pi) n [] false T

/-- The parts of the body of the quantifier `q` (`conjs`) that mention none of its parameters,
which hold where `q` does: its parameters have values (`paramsInhabited`), and, where functions
are total, no instance of the quantifier is skipped (`closedQ_holds`). The quantifier is then
miniscoped, as Inox does it, which moves the conjuncts that don't read the parameters out of it. -/
def closedQ (total : Bool) (nx : QInsts) (Pi : Program) : Expr → List Expr
  | .Forall ps b =>
    if paramsInhabited nx.fns (!total) nx.selfEq Pi ps && (total || nx.ok ps b) then
      (conjs 1000 b).filter fun a => (param_ids ps).all fun x => !occurs_free x a
    else []
  | _ => []

/-- Whether the constraint `q` of the input is lowered to the expression `q'` of the query where
it holds: as an expression (`lowersCheck`), as the assumption that it holds, `(assume q' true)`,
conjunct by conjunct, or, the negation of an implication, as the conjunction of its premise and
of the negation of its conclusion, or as a conjunction of what expressions that hold where it
does (`conjs`) are lowered to. A disjunction is lowered to a disjunction whose disjuncts before
the last are what those of `q` are lowered to, and whose last is lowered from the last of `q` where
it holds; anything that holds, a call of a function whose body is a quantifier among them, may be
lowered to a quantifier (`trueCheck`). A let is lowered as its body where its variable is its
value (`substL`), where that body is read as an expression. The query may also assume what an expression that holds is
lowered to: one of `T`, or a part of `q` (`conjs`), a quantifier among them, or the conjunction of
what several of these are. -/
def holdsCheck (S : LSig) (bx : Expr → Bool) (nx : QInsts) (Pi : Program) (qd : Id → Bool) (τok : TypGuards)
    (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (T : List Expr) (cg : Wits) (ω : List (Id × Id)) (X : List Expr) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, q' =>
    lowersCheck S 1000 Γ q q' .prim ||
    (andArgs q').any (fun qs' =>
      qs'.all fun a' => (conjs 1000 q).any fun a => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a a') ||
    ((conjs 1000 q).length != 1 || nestedQ q) &&
      (conjs 1000 q).any (fun a => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a q') ||
    (pullQ bx q).any (fun q1 => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n q1 q') ||
    -- a proposition as the assumption of what it is lowered to: the quantifiers of both skip the
    -- instances that get stuck under partial functions
    (q' matches .PropAssume _ (.BooleanLiteral true)) &&
      lowersCheck S 1000 Γ (.PropAssume q (.BooleanLiteral true)) q' .prim ||
    (closedQ S.total nx Pi q).any (fun a => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a q') ||
    -- `true`, which holds whatever `q`
    (q' matches .BooleanLiteral true) ||
    -- a let, where it holds, as its body where the variable is the value: the value then has one,
    -- which the substituted body takes wherever it reads the variable, whatever the order
    (match q with
      | .Let x a b => (Inox.Simplified.substL x a 1000 b).any fun b1 =>
        !Inox.FMono.propForm b1 && holdsCheck S bx nx Pi qd τok M Γ T cg ω X n b1 q'
      | _ => false) ||
    match q, q' with
    | q, .Assume p (.BooleanLiteral true) => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n q p
    | q, .Assume p b' =>
      holdsCheck S bx nx Pi qd τok M Γ T cg ω X n q b' &&
        ((T ++ conjs 1000 q).any (fun e => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n e p) ||
          (andArgs p).any fun ps => ps.all fun p' =>
            (T ++ conjs 1000 q).any fun e => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n e p')
    | .And qs, .And qs' =>
      qs.length == qs'.length && (qs.zip qs').all fun (a, a') => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a a'
    | .Or [a], .Or [a'] => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a a'
    | .Or (a :: qs), .Or (a' :: qs') =>
      lowersCheck S 1000 Γ a a' .any && holdsCheck S bx nx Pi qd τok M Γ T cg ω X n (.Or qs) (.Or qs')
    | .Not (.Implies a b), .And [a', b'] =>
      holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a a' && holdsCheck S bx nx Pi qd τok M Γ T cg ω X n (.Not b) b'
    | .IfExpr c a b, .IfExpr c' a' b' =>
      lowersCheck S 1000 Γ c c' .any && holdsCheck S bx nx Pi qd τok M Γ T cg ω X n a a' &&
        holdsCheck S bx nx Pi qd τok M Γ T cg ω X n b b'
    | q, .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
      ps'.all (fun p => (witKind (pparam p).2).isSome || qdTy qd (pparam p).2 ||
        tupTy (pparam p).2 || symTy S.typSyms (pparam p).2) &&
        [false, true].any fun sk => (!sk || !S.loose) &&
          trueCheck S sk (fun _ _ _ => false) M (fwits q ps' ++ ω) (ps'.map pparam) nx 1000 (shadow Γ (param_ids ps')) q b'
    | .PropNot (.Forall ps body), .Not b' =>
      X.any (Inox.Lowered.exprEq 1000 (.Forall ps body)) &&
        falseCheck S Pi τok cg ω 1000 Γ (.Forall ps body) b'
    | .Not (.FunctionInvocation f [] es), .Not b' | .PropNot (.FunctionInvocation f [] es), .Not b' =>
      falseCallCheck S Pi τok Γ cg ω X f es b'
    | .Let x a b, .And [.Equals a1 a2, b'] =>
      (Inox.Simplified.subst x a 1000 b).any (Inox.Lowered.exprEq 1000 · b) &&
        Inox.Lowered.exprEq 1000 a1 a2 &&
        (lowersCheck S 1000 Γ a a1 .int || lowersCheck S 1000 Γ a a1 .prim) &&
        holdsCheck S bx nx Pi qd τok M Γ T cg ω X n b b'
    -- a quantifier of a conjunction, as the conjunction of the quantifiers of its conjuncts where
    -- no instance gets stuck, else as quantifiers of each conjunct where those before it hold: the
    -- instances where an earlier conjunct gets stuck are skipped under `PartialFunctions`, where a
    -- later one may fail
    | .Forall ps (.And bs), .And qs' =>
      S.total && bs.length == qs'.length &&
        (bs.zip qs').all (fun (b, a') => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n (.Forall ps b) a') ||
      qs'.all fun a' => (andSplits bx ps bs).any fun e => holdsCheck S bx nx Pi qd τok M Γ T cg ω X n e a'
    | _, _ => false


/-- The datatypes of the elements of the parameters that variables of the query witness: those of
`elemData` whose values Inox types as `OfTy` does. -/
def Link.witData (L : Link) (R : InputRead) (s : Id) : Bool :=
  L.elemData R s && tcvTy R.sorts (tcvSorts R.ctors R.sorts) (.ADTType s [])

/-- The datatypes of the elements of the parameters of quantifiers, which typing symbols guard, and
variables of the query witness: those of `witData`, and those, at type arguments, that are lowered along the types of their fields. -/
def Link.witDs (L : Link) (R : InputRead) : Insts :=
  { L.ins R with has := L.witData R, rich := L.richAt R }

omit [Inox.Bridge.FunTyping] in
theorem witKinds_base : ∀ Ts : List Ty, witKinds (Ts.map baseTy) = witKinds Ts
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, witKinds, baseTy_baseTy, witKinds_base Ts]

omit [Inox.Bridge.FunTyping] in
/-- The type of the variable that witnesses a parameter has a kind where that of the parameter
does. -/
theorem witKindT_witTy {T : Ty} (h : (witKindT T).isSome = true) :
    (witKindT (witTy T)).isSome = true := by
  unfold witTy
  split
  · simpa only [witKindT, witKinds_base] using h
  · next y A U =>
    simp only [witKindT, Option.isSome_map] at h ⊢
    have := witKinds_base [A, U]
    simp only [List.map_cons, List.map_nil] at this
    rwa [this]
  · simpa only [witKindT, collWit, baseTy_baseTy] using h
  · simpa only [witKindT, collWit, baseTy_baseTy] using h
  · exact h

/-- The sorts, at their type arguments, whose witnesses of quantifiers are of the kind of the sort
(`wctxK`): those of `dsorts`, and those of `fnSort`, at closed type arguments, which under total
functions are without refinements, unless the function values of the fields of datatypes needn't
terminate (`InputRead.looseArgs`). -/
def Link.witDK (L : Link) (R : InputRead) (s : Id) (tps : List Ty) : Option Id :=
  let i := L.nm s (erase_all tps)
  if L.instIs R i s tps && (L.dataKind R i ||
    L.fnSort R i && tps.all (closedIn 100 []) &&
      (!R.total || R.looseArgs || tysEqB (erase_all tps) tps))
  then some i else none

/-- The types of the variables of the query that witness the parameters of the quantifiers in the
bodies of the functions that the input calls at type arguments: their values are of these types in an
environment of these type arguments, which refinements may mention. -/
def Link.polyWits (L : Link) (R : InputRead) : List Ty :=
  (Link.exs R).flatMap fun
    | e@(.FunctionInvocation _ (_ :: _) _) =>
      (witKeysC R.funs {} L.ω e ++ witKeysC R.funs {} L.ωg e).map (·.2)
    | _ => []

/-- The datatypes whose values are lowered along the types of their fields (`Link.rich`), and so are
those of the variables of the query that witness them, unless these are of `polyWits`. -/
def Link.witRich (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s tps =>
    let i := L.nm s (erase_all tps)
    L.rich i && (L.polyWits R).all fun
      | .ADTType s' tps' => L.nm s' (erase_all tps') != i
      | _ => true
  | _ => false

/-- What the variables of the query that witness parameters of quantifiers are: the functions of
`wg` apply those of function types, those of the other types of elements are lowered by
`lowC`, at the kinds of `ekOf`, and those of the types with function values inside, and of the
datatypes of `witRich`, along the type, at the kinds of `Link.gk`. -/
def Link.wits (L : Link) (R : InputRead) : Wits where
  fns := L.wg R
  ek T := if (witKindT T).isSome && !L.witRich R T then none
    else (ekOf L.τ (L.witDs R) T).or (L.gk R T)
  ek_wit U h hA := by
    have hw : L.witRich R (witTy U) = false := by
      have : ∀ s tps, witTy U ≠ .ADTType s tps := fun s tps he => by
        unfold witTy at he
        split at he <;> first | exact hA _ _ he | cases he
      cases hT : witTy U <;> first | rfl | exact absurd hT (this _ _)
    have hu : L.witRich R U = false := by cases U <;> first | rfl | exact absurd rfl (hA _ _)
    exact ⟨by simp [h, hu], by simp [witKindT_witTy h, hw]⟩
  ek_fn As B := by simp [ekOf, Link.gk, isFnTy]
  ek_pi ps B := by simp [ekOf, Link.gk, isFnTy]
  dk := L.witDK R
  free := true

/-- `lowC` lowers the values of the type `T'` of elements to values of the type `T`. -/
def witElOk (D : List Data) (L : Link) (T' T : Ty) : Bool :=
  Inox.Lowered.tyEq 100 (lowTy L.τs L.μ T') T &&
    ekTyOk D L.τ L.τs L.μ T'

/-- The witnesses of the other datatypes, at closed type arguments, aren't lowered along their types. -/
theorem wits_ek_notRich {L : Link} {R : InputRead} {s : Id} {tps : List Ty}
    (hcl : closedTys tps = true) (h : (!L.rich (L.nm s (erase_all tps))) = true) :
    (L.wits R).ek (.ADTType s tps) = none := by
  simp only [Bool.not_eq_true'] at h
  simp [Link.wits, Link.witRich, h, witKindT, ewitKind, hcl]

/-- Nor are the witnesses in the bodies of the functions that the input calls at type arguments. -/
theorem wits_ek_poly {L : Link} {R : InputRead} {e : Expr} {f : Id} {Ts : List Ty} {es : List Expr}
    {ω : List (Id × Id)} (hω : ω = L.ω ∨ ω = L.ωg) (he : e ∈ Link.exs R)
    (hf : e = .FunctionInvocation f Ts es) (hT : Ts ≠ []) {y s : Id} {tps : List Ty}
    (hk : (y, .ADTType s tps) ∈ witKeysC R.funs (L.wits R) ω e) (hcl : closedTys tps = true) :
    (L.wits R).ek (.ADTType s tps) = none := by
  subst hf
  obtain _ | ⟨T, Ts⟩ := Ts
  · exact absurd rfl hT
  have hk' : (y, .ADTType s tps) ∈ witKeysC R.funs {} ω (.FunctionInvocation f (T :: Ts) es) := by
    simpa only [witKeysC, reduceCtorEq, ite_false] using hk
  have hm : .ADTType s tps ∈ L.polyWits R := by
    refine List.mem_flatMap.mpr ⟨_, he, List.mem_map.mpr
      ⟨(y, .ADTType s tps), List.mem_append.mpr ?_, rfl⟩⟩
    rcases hω with rfl | rfl
    · exact .inl hk'
    · exact .inr hk'
  have hr : L.witRich R (.ADTType s tps) = false := by
    simp only [Link.witRich, Bool.and_eq_false_iff]
    refine .inr (Bool.eq_false_iff.mpr fun h => ?_)
    simpa using List.all_eq_true.mp h _ hm
  simp [Link.wits, hr, witKindT, ewitKind, hcl]

/-- The variables of the query that witness the parameters of those, with their types. -/
def Link.wkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs (L.wits R) L.ω)

/-- The quantifiers whose negations are conjuncts of `q`, `n` deep: those that are false where
`q` holds. -/
def conjNegs : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, q => match q with
    | .PropAnd qs => qs.flatMap (conjNegs n)
    | .PropNot (.Forall ps b) => [.Forall ps b]
    | _ => []

theorem conjNegs_topEx : ∀ {n : Nat} {q e : Expr}, e ∈ conjNegs n q → e ∈ topEx n q
  | 0, _, _, h => by simp [conjNegs] at h
  | n + 1, q, e, h => by
    simp only [conjNegs] at h
    split at h
    · next qs =>
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
      simp only [topEx]
      exact List.mem_flatMap.mpr ⟨a, ha, conjNegs_topEx he⟩
    · next ps b =>
      simp only [List.mem_singleton] at h
      subst h
      simp [topEx]
    · simp at h

/-- The names of the witnesses that the query leaves out (`ωg`), with their types. -/
def Link.gkeys (L : Link) (R : InputRead) : List (Id × Ty) :=
  (Link.exs R).flatMap (witKeysC R.funs (L.wits R) L.ωg)

/-- Whether the variable `y` of the query, which witnesses a parameter of a sort, witnesses one
of a negated quantifier that is a conjunct of a constraint of the input, which then has a
witness. -/
def adtWitOk (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.final.any fun q => (conjNegs 1000 q).any fun
    | .Forall ps _ => (keysOf (L.wits R) L.ω ps ++ moreKeys (L.wits R) L.ω ps).any (·.1 == y)
    | _ => false

/-- Whether a variable of the query that witnesses a parameter of the type `T` has a value where the
quantifier holds, and so has no witness: any value of the type, which the program has one of
(`inhabTyP`). The types of `keptTy` have values without it (`dfltW`). -/
def Link.dfltOk (L : Link) (R : InputRead) (T : Ty) : Bool :=
  !keptTy T && (((L.wits R).ek T).isSome || (witKindT T).isSome && Inox.Lowered.tyEq 100 (witTy T) T ||
    (T matches .FunctionType _ _ | .PiType _ _)) &&
    Inox.Steps.InhabProg.inhabTyP R.ctors R.sorts [] 100 T

/-- Whether the variable `y` of the query, which witnesses a parameter of a quantifier, has a value of
the type of the parameter whether the quantifier holds or not: the quantifier doesn't (`adtWitOk`), or
the type has a value (`Link.dfltOk`). -/
def witOk (R : InputRead) (L : Link) (y : Id) : Bool :=
  adtWitOk R L y || (L.wkeys R).any fun (z, T) => z == y && L.dfltOk R T

/-- The variable `y` of the query is the element or the rest of a set of `L.sw`. -/
def Link.swPart (L : Link) (y : Id) : Bool := L.sw.any fun t => t.2.2.1 == y || t.2.2.2 == y

/-- Whether the variable `y` of the query is negated in `Qt`. -/
def negated (Qt : List Expr) (y : Id) : Bool :=
  Qt.any fun | .Not (.Variable z) => z == y | _ => false

/-- An expression of the query that no constraint of the input is lowered to, but that values of
the variables of the query make true whatever the values of those of the input: `true`, or a
Boolean variable of the query that is matched with no variable of the input, or its negation,
when the variable isn't also negated, in which case it is false, or a variable of the query equal
to itself, but for sets of function values, or a disjunction whose first member is `true`, such as the
one that names a lambda that the solver makes (`madeClauses`), whatever the type of the lambda, or
another expression equal to itself, or a conjunction of them (`reflQ`), which hold in the reading of
the bridge whatever their values. -/
def litOk (L : Link) (W : List (Id × Ty)) (Γt : List (Id × Ty)) (Qt : List Expr) :
    Expr → Bool
  | .BooleanLiteral true => true
  | .Variable y => L.pre y == none && (W.lookup y).isNone && !L.swPart y && Γt.any (·.1 == y) &&
    !negated Qt y && (Γt.lookup y matches some .BooleanType)
  | .Not (.Variable y) => L.pre y == none && (W.lookup y).isNone && !L.swPart y && Γt.any (·.1 == y) &&
    (Γt.lookup y matches some .BooleanType)
  | .Equals (.Variable y) (.Variable y') => y == y' && match Γt.lookup y with
    | some (.SetType (.FunctionType _ _)) | none => false
    | some _ => true
  | .Or (.BooleanLiteral true :: _) => true
  | e => Inox.Bridge.reflQ e

/-- The variables of the query of the integers that are matched with no variable of the input,
which may be the skolems of quantifiers of the input that hold (`letsCheck`). -/
def skolemVars (L : Link) (Γt : List (Id × Ty)) : List (Id × Ty) :=
  Γt.filter fun (y, T) => L.pre y == none && (T matches .IntegerType)

/-- The expression `e` of the input with the constructors, the fields and the functions that `κ`,
`σ` and `φ` match, `n` deep, and without type arguments. -/
def renameE (fs : List FunDef) (κ σ : Id → Option Id)
    (φ : Id → List Ty → Option Id) (d : Nat) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := renameE fs κ σ φ d n
    match e with
    | .IsConstructor a c => .IsConstructor (r a) ((κ c).getD c)
    | .ADT c _ es => .ADT ((κ c).getD c) [] (es.map r)
    | .ADTSelector a f => .ADTSelector (r a) ((σ f).getD f)
    | .FunctionInvocation f tps es =>
      let call := .FunctionInvocation ((φ f tps).getD f) [] (es.map r)
      -- a function of the input that no function of Logos is matched with is inlined, as the
      -- lowering checks inline it (`Inox.Lowered.LSig.inl`), `d` deep
      -- at the instance of the call: its type parameters replaced by its type arguments
      match d, φ f tps, lookup_fun fs f with
      | d + 1, none, .Ok (.FunDef _ tparams ps _ _ b) =>
        if ps.length == es.length then
          let b := Inox.TypeSubst.esubst (fun x => (tparams.zip tps).lookup x) b
          match (ps.zip es).foldlM (m := Option)
              (fun e (x, a) => Inox.Simplified.subst x a 1000 e) b with
          | some b' => renameE fs κ σ φ d n b'
          | none => call
        else call
      | _, _, _ => call
    | .Assume a b => .Assume (r a) (r b)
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
parameters named after those of `s` and the names that `L` matches (`renameE`), and the
functions that no function of Logos is matched with inlined. -/
def freeBodyRen (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  match L.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ _ ps _ _ b) =>
      if ps.length == s.params.length then
        ((ps.zip s.params).foldlM (m := Option)
          (fun e (x, y, _) => Inox.Simplified.subst x (.Variable y) 1000 e)
          b).map (renameE R.funs (L.ctorAt R · []) (fun f => (L.σ.find? (·.1.2 == f)).map (·.2))
              (fun f tps => (L.nameAt f (if L.plainFn f then none else some tps)).bind (L.φ.lookup ·)) 8 1000)
      else none
    | _ => none
  | none => none

/-- The body of a function of the input without the checks of the refinements of its result,
`let y = b in assume(p, y)` (`readInput`), which the functions of the certificate leave out. -/
def peelResultRefs : Expr → Expr
  | .Let y a (.Assume p (.Variable y')) => if y = y' then peelResultRefs a else .Let y a (.Assume p (.Variable y'))
  | .Let y a (.PropAssume p (.Variable y')) =>
    if y = y' then peelResultRefs a else .Let y a (.PropAssume p (.Variable y'))
  | b => b

/-- The program's variables that no parameter of a function is, where no parameter is a signed
bit-vector, whose context entry isn't a variable. -/
def paramsFresh (ps' : List Id) (ks : List LK) (x' : Id) : Bool :=
  ks.all (fun k => !(k matches .sbv _)) && !ps'.contains x'

/-- The expression `e`, a lowering, with the types `h` gives for those of the elements of its finite sets and of
the keys and values of its finite maps, `n` deep: the lowering keeps the types of datatypes of the input. -/
def retypeE (h : Ty → Ty) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := retypeE h n
    match e with
    | .FiniteSet es T => .FiniteSet (es.map r) (h T)
    | .FiniteMap ps d K V => .FiniteMap (ps.map fun | .ExprPair a b => .ExprPair (r a) (r b)) (r d) (h K) (h V)
    | .IsConstructor a c => .IsConstructor (r a) c
    | .ADT c tps es => .ADT c tps (es.map r)
    | .ADTSelector a f => .ADTSelector (r a) f
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map r)
    | .Tuple es => .Tuple (es.map r)
    | .TupleSelect a i => .TupleSelect (r a) i
    | .Assume a b => .Assume (r a) (r b)
    | .IfExpr c a b => .IfExpr (r c) (r a) (r b)
    | .Let x a b => .Let x (r a) (r b)
    | .Not a => .Not (r a)
    | .And es => .And (es.map r)
    | .Or es => .Or (es.map r)
    | .Implies a b => .Implies (r a) (r b)
    | .Equals a b => .Equals (r a) (r b)
    | .Plus a b => .Plus (r a) (r b)
    | .Minus a b => .Minus (r a) (r b)
    | .Times a b => .Times (r a) (r b)
    | .LessThan a b => .LessThan (r a) (r b)
    | .GreaterThan a b => .GreaterThan (r a) (r b)
    | .LessEquals a b => .LessEquals (r a) (r b)
    | .GreaterEquals a b => .GreaterEquals (r a) (r b)
    | .SetAdd a b => .SetAdd (r a) (r b)
    | .ElementOfSet a b => .ElementOfSet (r a) (r b)
    | .SubsetOf a b => .SubsetOf (r a) (r b)
    | .SetUnion a b => .SetUnion (r a) (r b)
    | .SetIntersection a b => .SetIntersection (r a) (r b)
    | .SetDifference a b => .SetDifference (r a) (r b)
    | .MapApply a b => .MapApply (r a) (r b)
    | .MapUpdated m a b => .MapUpdated (r m) (r a) (r b)
    | e => e

/-- What the lets of the bodies of the functions of the input are put in place with (`flatLets`). -/
def flatSig (S : LSig) (R : InputRead) : FlatSig where
  cs := R.ctors
  K := S.tab
  ne c := (sort_equality R.sorted c).isNone
  ni c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor c0 s _) => match lookup_sort R.sorts s with
      | .Ok (.Sort s0 _ none _) => decide (c0 = c) && decide (s0 = s)
      | _ => false
    | _ => false
  sel := S.quotf

/-- The body `b` of a function of the input, of the parameters `ps` of the kinds `ks`, with the lets in
place whose values it evaluates first (`flatLets`). -/
def flatBody (S : LSig) (R : InputRead) (ps : List Id) (ks : List LK) (b : Expr) : Expr :=
  flatLets (flatSig S R) 1000 (ps.zip ks, []) b

theorem flatBody_to {O : Oracle} {Gs : Graph} (hO : O.Sound) {S : LSig} [hSel : S.Selects Gs]
    {R : InputRead} {Θ : List (Id × Ty)} {ps : List Id} {ks : List LK} {k : LK} {b b1 : Expr}
    (h : BodyTo Gs O R.program S Θ ps ks k b b1) :
    BodyTo Gs O R.program S Θ ps ks k b (flatBody S R ps ks b1) :=
  flatLets_to (F := flatSig S R) (fns := R.funs) (ss := R.sorts) (is := R.interps) hO rfl (fun c hc => by
    have h : sort_equality R.sorted c = none := Option.isNone_iff_eq_none.mp hc
    exact h) (fun c hc => by
    simp only [flatSig] at hc
    split at hc
    · next c0 s fs hl =>
      split at hc
      · next s0 tps eq hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨fs, _, tps, eq, hl, hs⟩
      · cases hc
    · cases hc) hSel.none 1000 h

/-- The body of the function of the program of Logos that the function `s` of the query, which
no equation defines, is: the body of `freeBodyRen` where the body of the function of the input is
lowered to it, and otherwise the lowering of that body (`lower`), with its lets inlined and its
lambdas named by the constants of the link. Neither depends on the refinements of the results of
calls of the link (`Link.ur`, `Link.rf`), which the lowering doesn't read. -/
def freeBody (R : InputRead) (L : Link) (s : Sig) : Option Expr :=
  let L0 : Link := { L with ur := [], rf := [] }
  match L0.φ.find? (·.2 == s.name) with
  | some (f, _) => match lookup_fun R.funs (L0.fn f), (L0.sig R).funs (L0.fn f) (L0.θs.lookup f) with
    | .Ok (.FunDef _ tp ps _ _ b), some (_, ks, k) =>
      if ps.length == s.params.length && ks.length == ps.length then
        let S := (L0.sig R).scope (L0.θs.lookup f) tp
        -- the constants name the lambdas with the types of the instance in place
        let σ := Inox.TypeSubst.instS S.tenv
        let lc : List Param → Expr → Option Id := fun ps b =>
          let ps := Inox.TypeSubst.psubst σ ps
          let b := Inox.TypeSubst.esubst σ b
          ((L0.lm ++ L0.lc ++ L0.lf).find? fun m =>
            Inox.Lowered.paramsEq 1000 m.2.1 ps && Inox.Lowered.exprEq 1000 m.2.2.1 b).map (·.1)
        let Γ := paramsCtx ps (s.params.map Prod.fst) ks
        -- the body with the checks of its result, else without them (`peelResultRefs`)
        let lowAt (b : Expr) : Option Expr := match k with
          | .sbv w => match atK (lower S lc 1000 Γ b) (.bv true w) with
            | some (.BVUnsignedToSigned b') => some b'
            | _ => none
          | k => atK (lower S lc 1000 Γ b) k
        -- the body with the check of its result as a let of a variable that no parameter is
        -- (`letLetCheck`), else with the check inlined, else without it
        let ps' := s.params.map Prod.fst
        let y' : Id := match b with
          | .Let y _ _ => if ps'.contains y then y ++ "$r" else y
          | _ => ""
        let lowLet : Option Expr := match b, k with
          | .Let _ _ _, .sbv _ => none
          | .Let y a c, _ =>
            if paramsFresh ps' ks y' then do
              let a' ← atK (lower S lc 1000 Γ a) k
              let c' ← atK (lower S lc 1000 (bindCtx Γ y (some (.Variable y', k))) c) k
              pure (.Let y' a' c')
            else none
          | _, _ => none
        let low : Option Expr := (lowLet <|> lowAt b <|>
          (if S.isPartial then lowAt (flatBody (L0.sig R) R ps ks b) else lowAt (peelResultRefs b))).map
            (retypeE (lowTy L.τs L.μ) 1000)
        match freeBodyRen R L0 s with
        | some b' =>
          let ok := match k with
            | .sbv w => lowersCheck S 1000 Γ b (.BVUnsignedToSigned b') (.bv true w) ||
                lowersCheck S 1000 Γ (peelResultRefs b) (.BVUnsignedToSigned b') (.bv true w)
            | k => lowersCheck S 1000 Γ b b' k || lowersCheck S 1000 Γ (peelResultRefs b) b' k
          if ok then some b' else low <|> some b'
        | none => low
      else freeBodyRen R L0 s
    | _, _ => freeBodyRen R L0 s
  | none => none

mutual
/-- A literal of the type `T`, where `ds` gives values of the datatypes. -/
def literalOf (ds : List (Id × Expr)) : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral true)
  | .RealType => some (.FractionLiteral 0 1)
  | .StringType => some (.StringLiteral [])
  | .BVType s w => some (.BVLiteral s w 0)
  | .ADTType d [] => ds.lookup d
  | .SetType A => some (.FiniteSet [] A)
  | .TupleType Ts => (literalsOf ds Ts).map .Tuple
  | _ => none

/-- Literals of the types `Ts`. -/
def literalsOf (ds : List (Id × Expr)) : List Ty → Option (List Expr)
  | [] => some []
  | T :: Ts => do pure ((← literalOf ds T) :: (← literalsOf ds Ts))
end

/-- Values of the datatypes `D`, each of the first constructor whose fields have values already. A
round finds the values of the datatypes that need only those of the rounds before it, so that as
many rounds as there are datatypes find them all. -/
def dataLiterals (D : List Data) : List (Id × Expr) :=
  D.foldl (fun ds _ => D.foldl (fun ds d =>
    if (ds.lookup d.name).isSome then ds else
      match d.ctors.findSome? fun (c, fs) =>
          (literalsOf ds (fs.map Prod.snd)).map (Expr.ADT c []) with
      | some v => (d.name, v) :: ds
      | none => ds) ds) []

/-- The body of the free function `s` that the input gives none: its first parameter of the datatype
of its result where that is one, as the class functions of quotients have, and otherwise a literal of
its result type, or a call of itself where its result type has no literal in the fragment (maps). -/
def dfltBody (ds : List (Id × Expr)) (s : Sig) : Expr :=
  match s.ret with
  | T@(.ADTType _ _) => match s.params.find? (Inox.Lowered.tyEq 100 T ·.2) with
    | some (x, _) => .Variable x
    | none => (literalOf ds s.ret).getD (.FunctionInvocation s.name [] (s.params.map (.Variable ·.1)))
  | _ => (literalOf ds s.ret).getD (.FunctionInvocation s.name [] (s.params.map (.Variable ·.1)))

/-- A call of the function `s` of its own parameters: the body of the functions that say where the calls of
others have no value (`Sig.noVal`), which the model interprets, as evaluation gives them no value. -/
def selfCall (s : Sig) : Expr := .FunctionInvocation s.name [] (s.params.map (.Variable ·.1))

/-- The function `s` that no equation defines says where a function that merges maps (`Link.mg`) fails:
it is a predicate of the parameters of such a function. -/
def mergeFails (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && L.mg.any fun m => (freeSigs r).any fun h =>
    h.name == m.h && h.params.length == s.params.length &&
      (h.params.zip s.params).all fun (p, q) => tyBeq p.2 q.2

/-- `mergeFails`, which reads the lists of `StepsOnce` from `O`. -/
def mergeFailsO (O : StepsOnce) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && L.mg.any fun m => O.free.any fun h =>
    h.name == m.h && h.params.length == s.params.length &&
      (h.params.zip s.params).all fun (p, q) => tyBeq p.2 q.2

/-- `mergeFails`, which reads the lists of `StepsOnce` once. -/
def mergeFailsOnce (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  mergeFailsO (stepsOnce r) L s

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem mergeFails_eq_once : @mergeFails = @mergeFailsOnce := rfl

/-- The bodies of the functions of the query that no equation defines. -/
def freeBodies (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  let ds := dataLiterals (dataOf r)
  (freeSigs r).map fun s => if s.noVal.isSome then selfCall s else (freeBody R L s).getD
    (if mergeFails r L s then .BooleanLiteral false else dfltBody ds s)

/-- `freeBodies`, which reads the lists of `StepsOnce` from `O`. -/
def freeBodiesO (O : StepsOnce) (R : InputRead) (L : Link) : List Expr :=
  let ds := dataLiterals O.data
  O.free.map fun s => if s.noVal.isSome then selfCall s else (freeBody R L s).getD
    (if mergeFailsO O L s then .BooleanLiteral false else dfltBody ds s)

/-- `freeBodies`, which reads the lists of `StepsOnce` once. -/
def freeBodiesOnce (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  freeBodiesO (stepsOnce r) R L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem freeBodies_eq_once : @freeBodies = @freeBodiesOnce := rfl

/-- The variable of the lowering of an invariant. -/
def invVar : Id := "inv$x"

/-- The context of the lowering of an invariant: its variable, of the kind `k`. -/
def invGamma (k : LK) : Id → Option (Expr × LK) := fun z =>
  if z = invVar then some (.Variable invVar, k) else none

/-- The kind of the values of the sort `s` of the input: that of the datatype of the sort where
the values of the sort are of it (`dsorts`, without type arguments), and otherwise any kind. -/
def invKind (R : InputRead) (L : Link) (s : Id) : LK :=
  if (L.sig R).dsorts s [] then .data ((L.sig R).instOf s []) else .any

/-- The function of Logos that holds of the lowerings of the values of the sort `s` of the input:
the function that the invariant of the sort is lowered to, of a parameter of a kind that the
values of the sort are of (`kd`) and a result of a primitive kind, where it is total in the
equations of the certificate (`totalFns`) and of a parameter of a type that `ok` accepts for the sort. -/
def invLowFnW (kd : Id → LK) (ok : Id → Ty → Bool) (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Option Id :=
  match lookup_sort (boolSorts R.funs R.sorts) s with
  | .Ok (.Sort _ [] (some i) _) => match (L.sig R).funs i none with
    | some (g, [k1], k0) =>
      if Sub (kd s) k1 && Sub k0 .prim && (Inox.Bridge.totalFns (dataOf r) (funEqs r)).contains g &&
          ((sigsR r).find? (·.name == g)).any (fun sg => match sg.params.map Prod.snd with
            | [B] => ok s B
            | _ => false)
      then some g else none
    | _ => none
  | _ => none

/-- The function of `invLowFnW` of a parameter of the type that the sort is lowered to. -/
def invLowFn (R : InputRead) (r : TermSteps) (L : Link) : Id → Option Id :=
  invLowFnW (invKind R L) (fun s B => fieldTyOk L.μ (.ADTType s []) B) R r L

/-- The function of `invLowFnW` of a parameter of the type that `lowTy` gives the sort, for the sorts
whose values are lowered along the types of their fields. -/
def invLowFnA (R : InputRead) (r : TermSteps) (L : Link) : Id → Option Id :=
  invLowFnW (fun s => .data (L.nmE s [])) (fun s B => Inox.Lowered.tyEq 100 (lowTy L.τs L.μ (.ADTType s [])) B) R r L

/-- The types whose values are lowered to values that are the same to a predicate. -/
def selfTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType false _ | .ADTType _ _ => true
  | .RefinementType _ T _ => selfTy T
  | _ => false

/-- Whether the refinement of a field by the predicate `p` on the values `y` of the type `U`, whose
chain of refinements has the conjunction `q` of predicates, is one that the constructors of Logos have
(`refPos`, `refSelf`): of a type of `selfTy`, by predicates on the value alone. The values that the input
is lowered to are typed without the others, which only hold of fewer values. -/
def refKept (F : List FunDef) (y : Id) (U : Ty) (p q : Expr) : Bool :=
  selfTy U && (Inox.Lowered.exprEq 100 p q && Inox.Input.pureExprCheck y p || chainPure F y U p)

/-- The refinement that a field of the type `T` has in Logos, as a variable for its value and a
predicate: that of a chain of refinements is the conjunction of their predicates, with their
assumptions as conjunctions, where the constructors of Logos can have it, and that of a field of a sort
with an invariant holds of its values. -/
def Link.fieldRef (L : Link) (R : InputRead) : Ty → Option (Id × Expr)
  | .RefinementType y U p =>
    let q := normTop (chainPred R.funs y U p)
    if refKept R.funs y U p q then some (y, q) else none
  | .ADTType s' [] => if L.iv.contains s' then match lookup_sort R.sorts s' with
    | .Ok (.Sort _ [] (some inv) _) =>
      (L.φ.lookup inv).map fun g => ("inv$y", .FunctionInvocation g [] [.Variable "inv$y"])
    | _ => none else none
  | _ => none

/-- The refinements of the fields of the constructors of Logos: those of the fields of the
constructors of the input that `κ` and `σ` match with them, at the type arguments of the values
that are lowered to them (`targs`). Where values at several type arguments, of other refinements, are
lowered to one constructor, its fields have the refinements that those at all of them have. -/
def Link.refinements (L : Link) (R : InputRead) : List Refinement :=
  (L.instIds R).flatMap fun i => R.ctors.flatMap fun
    | .Constructor c s fs => if s != L.srt i then [] else match L.κ.lookup (c, i) with
      | some c' =>
        -- the fields at the type arguments of the values lowered to `c'`, whose refinements
        -- may come from the type arguments, as that of `head : A` at `A = {y | y > 0}`
        let tps := match lookup_sort R.sorts s with
          | .Ok (.Sort _ tps _ _) => tps
          | _ => []
        let others := ((L.μ.filterMap fun (T, _) => match T with
          | .ADTType s1 Us => if s1 == s then some Us else none
          | _ => none) ++ (L.kd ++ L.kf).filterMap fun (s1, Us) => if s1 == s then some Us else none).filter
            fun Us => !Us.isEmpty && L.κ.lookup (c, L.nm s (erase_all Us)) == some c'
        fs.filterMap fun
        | .Param f T =>
          ((L.fieldRef R (Inox.Simplified.substTy (tps.zip (L.targs c')) T)).bind fun (y, q) =>
            if others.all fun Us =>
                (L.fieldRef R (Inox.Simplified.substTy (tps.zip Us) T)).any fun (y1, q1) =>
                  y1 == y && Inox.Lowered.exprEq 1000 q1 q
            then (L.σ.lookup (i, f)).map fun f' => (c', f', y, q) else none)
      | none => []

/-- The program of Logos, with the functions that no equation defines lowered from the input,
and the equality of functions of the input. -/
def linkProgram (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  programWithR (dataOf r) (L.refinements R) r.equations
    (freeDefs (freeSigs r) (freeBodies R r L)) .NoFunctionEquality

/-- `linkProgram`, which reads the lists of `StepsOnce` from `O`. -/
def linkProgramO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  programWithR O.data (L.refinements R) r.equations
    (freeDefs O.free (freeBodiesO O R L)) .NoFunctionEquality

/-- `linkProgram`, which reads the lists of `StepsOnce` once. -/
def linkProgramOnce (R : InputRead) (r : TermSteps) (L : Link) : Program :=
  linkProgramO (stepsOnce r) R r L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem linkProgram_eq_once : @linkProgram = @linkProgramOnce := rfl

/-- The fields of the datatype `d` of the query are refined by `Rf` only by predicates of `PureExpr`,
such as `y > 0`. -/
def pureData (Rf : List Refinement) (d : Data) : Bool :=
  d.ctors.all fun c => Rf.all fun q =>
    q.1 != c.1 || Inox.Input.pureExprCheck q.2.2.1 q.2.2.2

/-- The datatypes of `pureData` whose fields, as those of the datatypes they reach, are of integers,
Booleans, strings, reals, bit vectors, such datatypes, and tuples, sets and maps of these. -/
def wfNames (Rf : List Refinement) (D : List Data) : List Id :=
  Inox.Bridge.fieldNames (D.filter (pureData Rf))

/-- The datatypes of `ns` have fields of `fieldTyN ns` and are of `pureData`, so their typing is
well-founded (`has_type_wf_r`). -/
def wfDatas (Rf : List Refinement) (D : List Data) (ns : List Id) : Bool :=
  Inox.Bridge.fieldDataN ns D && D.all fun d => !ns.contains d.name || pureData Rf d

/-- The sorts of the query whose typing is well-founded: those of `wfNames`. -/
def qdOf (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Bool :=
  let ns := wfNames (L.refinements R) (dataOf r)
  wfDatas (L.refinements R) (dataOf r) ns && ns.contains s && (findData (dataOf r) s).isSome


/-- Where its body without the checks of the refinements of its result is lowered to `b'`, so is
the body: where the checks hold, the body has the value of the body without them. -/
theorem lowers_of_peelResultRefs {S : LSig} (hnp : S.isPartial = false)
    {Γ : Id → Option (Expr × LK)} {b' : Expr} {k : LK} :
    ∀ {b : Expr}, Lowers S Γ (peelResultRefs b) b' k → Lowers S Γ b b' k
  | b, h => by
    unfold peelResultRefs at h
    split at h
    · rename_i y a p y'
      by_cases hy : y = y'
      · subst hy
        simp only [ite_true] at h
        exact .letIn (lowers_of_peelResultRefs hnp h) (.dropAssume hnp (.var (by simp [bindCtx])))
          (fun h => absurd (LSig.strict_partial h) (by rw [show (S.at []).isPartial = false from hnp]; simp))
      · simpa [hy] using h
    · rename_i y a p y'
      by_cases hy : y = y'
      · subst hy
        simp only [ite_true] at h
        exact .letIn (lowers_of_peelResultRefs hnp h) (.dropPropAssume (.inl hnp) (.var (by simp [bindCtx])))
          (fun h => absurd (LSig.strict_partial h) (by rw [show (S.at []).isPartial = false from hnp]; simp))
      · simpa [hy] using h
    · exact h

/-- The variables of the program that the context `Γ` of a function's parameters doesn't
mention, which a let of the program may bind: `x'` where `fresh x'`. -/
def CtxFresh (Γ : Id → Option (Expr × LK)) (fresh : Id → Bool) : Prop :=
  ∀ x', fresh x' = true → ∀ z e kz, Γ z = some (e, kz) → ∃ w, e = .Variable w ∧ w ≠ x'

/-- The body of a function of the input lowered to the body of its function in the program, both
checking their results: lets of the result whose values are lowered at a kind, or are such bodies
themselves where the type of the result is refined several times, the program's variable a fresh one, and
whose bodies, the checks, are lowered. -/
def letLetCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (fresh : Id → Bool) :
    Expr → Expr → LK → Bool
  | .Let x a c, .Let x' a' c', k =>
    fresh x' && (k :: (kindOf S Γ a).toList ++ [LK.bool, .prim, .int, .any]).any fun ka =>
      (lowersCheck S 1000 Γ a a' ka || letLetCheck S Γ fresh a a' ka) &&
        lowersCheck S 1000 (bindCtx Γ x (some (.Variable x', ka))) c c' k
  | _, _, _ => false

theorem letLetCheck_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {fresh : Id → Bool}
    {b b' : Expr} {k : LK} (hfr : CtxFresh Γ fresh) (h : letLetCheck S Γ fresh b b' k = true) :
    Lowers S Γ b b' k := by
  fun_induction letLetCheck S Γ fresh b b' k with
  | case1 x a c x' a' c' k ih =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨hf, ka, -, ha, hc⟩ := h
    have hc := (lowers_sound _ 1000).1 _ _ _ _ hc
    rcases ha with ha | ha
    · exact .letLet (hfr x' hf) ((lowers_sound _ 1000).1 _ _ _ _ ha) hc
    · have ha := ih ka ha
      unfold Lowers at ha
      exact .letLet (hfr x' hf) ha hc
  | case2 => cases h

/-- The body `b` is lowered to the body `b'` of the kind of the result `k`: a signed bit-vector
to the unsigned bits of its signed view. -/
def funBodyCheck (S : LSig) (Γ : Id → Option (Expr × LK)) (b b' : Expr) (k : LK)
    (fresh : Id → Bool := fun _ => false) : Bool :=
  match k with
  | .sbv w => lowersCheck S 1000 Γ b (.BVUnsignedToSigned b') (.bv true w) ||
      (!S.isPartial && lowersCheck S 1000 Γ (peelResultRefs b) (.BVUnsignedToSigned b') (.bv true w))
  | k => lowersCheck S 1000 Γ b b' k ||
      (!S.isPartial && lowersCheck S 1000 Γ (peelResultRefs b) b' k) ||
      letLetCheck S Γ fresh b b' k

/-- The body of a function of the input lowers to that of its function in the program, with the
checks of its result where the program has them too, else without them. -/
theorem funBodyCheck_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {b b' : Expr} {k : LK}
    {fresh : Id → Bool} (h : funBodyCheck S Γ b b' k fresh = true) (hfr : CtxFresh Γ fresh) :
    Lowers S Γ b b' k := by
  unfold funBodyCheck at h
  cases k
  case sbv w =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact .sbvOf ((lowers_sound _ 1000).1 _ _ _ _ h)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact lowers_of_peelResultRefs h.1 (.sbvOf ((lowers_sound _ 1000).1 _ _ _ _ h.2))
  all_goals
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (lowers_sound _ 1000).1 _ _ _ _ h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact lowers_of_peelResultRefs h.1 ((lowers_sound _ 1000).1 _ _ _ _ h.2)
    · exact letLetCheck_sound hfr h

theorem paramsCtx_fresh (ps ps' : List Id) (ks : List LK) :
    CtxFresh (paramsCtx ps ps' ks) (paramsFresh ps' ks) := by
  intro x' hf z e kz hz
  simp only [paramsFresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at hf
  obtain ⟨hks, hx⟩ := hf
  simp only [paramsCtx, Option.map_eq_some_iff] at hz
  obtain ⟨⟨y, ky⟩, hl, he⟩ := hz
  have hm := Inox.Lowered.mem_of_lookup hl
  have hm' := List.of_mem_zip hm
  have hyk := List.of_mem_zip hm'.2
  cases ky with
  | sbv w => have := hks _ hyk.2; simp at this
  | _ =>
    simp only [paramEntry, Prod.mk.injEq] at he
    exact ⟨y, he.1.symm, fun hy => hx y hyk.1 hy.symm⟩

/-- The function `f` of the input is lowered to the function `g` of `P`: its body is, or what the
steps of its simplification make of it (`bodySimp`), also with the guards of its lambdas
(`bodySimpG`), where the input has no quotients. Next to quotients, it is what the steps make of it
where these only rearrange it (`SameBody.sameBody`), a proposition into a proposition. Under partial
functions, it is also either with the lets in place whose values it evaluates first (`flatBody`). -/
def funCheck (S : LSig) (R : InputRead) (P : List FunDef) (f : Id) (o : Option (List Ty))
    (g : Id) (ks : List LK) (k : LK) : Bool :=
  match lookup_fun R.funs f, lookup_fun P g with
  | .Ok (.FunDef f0 tp ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ b') =>
    f0 == f && g0 == g && tp'.isEmpty && decide ps'.Nodup &&
      ps.length == ks.length && ps'.length == ks.length &&
      (funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks) b b' k (paramsFresh ps' ks) ||
        !S.hasQuots && (funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks)
          (bodySimp R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv R.simps ps ks b) b' k (paramsFresh ps' ks) ||
          funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks)
          (bodySimpG R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv R.simps ps ks b) b' k (paramsFresh ps' ks)) ||
        -- the calls of functions that the query has no function for, as their bodies
        !S.hasQuots && funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks)
          (inlBody R.funs R.ctors R.sorts (fun h => (S.funs h none).isSome || (S.gfuns h).isSome) ps
            (bodySimp R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv R.simps ps ks b))
          b' k (paramsFresh ps' ks) ||
        -- next to quotients, the simplified body where it only rearranges the body, also with the
        -- calls of functions that the query has no function for as their bodies, but for those that
        -- read representations (`selFn`), which the graph of the input answers, and without the
        -- lets of the variables that these calls are given
        S.hasQuots && (
          let b1 := bodySimp R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv R.simps ps ks b
          SameBody.sameBody ps b b1 &&
            (funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks) b1 b' k (paramsFresh ps' ks) || (
              let b2 := inlBody R.funs R.ctors R.sorts
                (fun h => (S.funs h none).isSome || (S.gfuns h).isSome || selFn R.funs h) ps b1
              funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks) b2 b' k (paramsFresh ps' ks) ||
                funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks) (SameBody.norm 1000 ps b2) b' k
                  (paramsFresh ps' ks)))) ||
        -- under partial functions, with the lets in place whose values it evaluates first
        S.isPartial && (
          let b1 := bodySimp R.funs R.ctors R.sorts R.total S.isPartial S.tab (S.scope o tp).tenv R.simps ps ks b
          let low (b : Expr) : Bool := funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks)
            (flatBody S R ps ks b) b' k (paramsFresh ps' ks)
          low b || (!S.hasQuots || SameBody.sameBody ps b b1) && low b1))
  | _, _ => false

theorem funCheck_sound {O : Oracle} {Gs : Graph} (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {S : LSig} [S.Selects Gs] {R : InputRead}
    {P : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    {f g : Id} {o : Option (List Ty)} {ks : List LK} {k : LK} (h : funCheck S R P f o g ks k = true)
    (hQ : S.hasQuots = false → Gs = noGraph) (hGc : ∀ f, selFn R.funs f = false → Gs.call f = none) :
    ∃ tparams params params' body body1 body',
      FunIn f tparams params body R.program ∧
        FunIn g [] params' body' (.Program P cs ss is eqm ft) ∧ params'.Nodup ∧
        params.length = ks.length ∧ params'.length = ks.length ∧
        BodyTo Gs O R.program S (S.scope o tparams).tenv params ks k body body1 ∧
        Lowers (S.scope o tparams) (paramsCtx params params' ks) body1 body' k := by
  have hft : R.total = true → (if R.total then FunctionTypes.TotalFunctions else .PartialFunctions) =
      .TotalFunctions := fun h => by rw [h]; rfl
  unfold funCheck at h
  split at h
  · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, (((hl | ⟨hq, hl | hl⟩) | ⟨hq, hl⟩) | ⟨-, hs, hl | hl | hl⟩) |
      ⟨-, hl | ⟨hq, hl⟩⟩⟩ := h
    · exact ⟨tp, ps, ps', b, b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, .refl,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · cases hQ (by simpa using hq)
      exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2,
        bodySimp_to hO hRsp hTW hft S _ R.simps ps ks k b,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · cases hQ (by simpa using hq)
      exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2,
        bodySimpG_to hO hRsp hTW hft S _ R.simps ps ks k b,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · cases hQ (by simpa using hq)
      exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2,
        inlBody_to hO ⟨_, _, _, rfl⟩ _ (fun _ _ => rfl) (bodySimp_to hO hRsp hTW hft S _ R.simps ps ks k b),
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, sameBody_to hs,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2,
        inlBody_to hO ⟨_, _, _, rfl⟩ _
          (fun f hf => hGc f (by simp only [Bool.or_eq_false_iff] at hf; exact hf.2))
          (sameBody_to hs),
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2,
        normBody_to (inlBody_to hO ⟨_, _, _, rfl⟩ _
          (fun f hf => hGc f (by simp only [Bool.or_eq_false_iff] at hf; exact hf.2))
          (sameBody_to hs)),
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · exact ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, flatBody_to hO .refl,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · refine ⟨tp, ps, ps', b, _, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, flatBody_to hO ?_,
        funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
      rcases hq with hq | hs
      · cases hQ (by simpa using hq)
        exact bodySimp_to hO hRsp hTW hft S _ R.simps ps ks k b
      · exact sameBody_to hs
  · cases h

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

/-- Under partial functions, the constructor `c` of the sort `s` of the input has its invariant
in `S.invs`, or its sort has none: a construction of it that `S` lowers without its invariant
never gets stuck on one. -/
def ctorInvOk (S : LSig) (ss : List ADTSort) (c s : Id) : Bool :=
  !S.isPartial || (S.invs c).isSome || noInv ss s

/-- The constructor `c` of the input is the constructor `c'` of `cs'`, with the fields of the
instance `i` in `S` at the same positions, `c'` of a sort without invariants, and `c` with its invariant in `S`
under partial functions where its sort has one (`ctorInvOk`). -/
def ctorCheck (S : LSig) (cs : List Constructor) (ss : List ADTSort) (cs' : List Constructor)
    (ss' : List ADTSort) (i c c' : Id) : Bool :=
  match lookup_ctor cs c, lookup_ctor cs' c' with
  | .Ok (.Constructor c0 s fs), .Ok (.Constructor c1 s' fs') =>
    c0 == c && c1 == c' && (noInv ss' s' && ctorInvOk S ss c s) &&
      fieldsOkB (S.fields i) (fieldNames fs) (fieldNames fs')
  | _, _ => false

/-- The constructors `o` and `o'` of the query are the same, or they are of different datatypes of
`D`. -/
def ctorsApart (D : List Data) (o o' : Option Id) : Bool :=
  o == o' || !((o.bind (findCtor D)).map (·.1.name) == (o'.bind (findCtor D)).map (·.1.name))

theorem ctorsApart_spec {D : List Data} {c c' : Id} {r r' : Data × Nat × List (Id × Ty)}
    (h : ctorsApart D (some c) (some c') = true) (hc : findCtor D c = some r)
    (hc' : findCtor D c' = some r') (hn : r.1.name = r'.1.name) : c = c' := by
  simpa [ctorsApart, hc, hc', hn] using h

/-- Under partial functions, a constructor that `ctorCheck` accepts and without an invariant in
`S` is of a sort without an invariant in the input. -/
theorem ctorCheck_ctorOf {S : LSig} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    {cs' : List Constructor} {ss' : List ADTSort} {i c c' : Id}
    (h : ctorCheck S cs ss cs' ss' i c c' = true) (hp : S.isPartial = true)
    (hi : S.invs c = none) : ∃ fs, Inox.Lowered.CtorOf c fs (.Program fns cs ss is eqm ft) := by
  unfold ctorCheck at h
  split at h
  · next c0 s fs c1 s' fs' h1 h2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, -⟩, -, hio⟩, -⟩ := h
    simp only [ctorInvOk, hp, hi, Bool.not_true, Option.isSome_none, Bool.false_or] at hio
    unfold noInv at hio
    split at hio
    · next s0 tps eq hs =>
      simp only [beq_iff_eq] at hio
      subst hio
      exact ⟨fs, s0, tps, eq, h1, hs⟩
    · cases hio
  · cases h

theorem fieldKinds_of {F : Id → Option LK} {K : Param → LK} :
    ∀ {fs : List Param}, fs.all (fieldKindOk F K) = true → FieldKinds F fs (fs.map K)
  | [], _ => trivial
  | .Param f T :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨fieldKindOk_eq h.1, fieldKinds_of h.2⟩

theorem fieldKinds_subst {F : Id → Option LK} (σ : List (Id × Ty)) :
    ∀ {fs : List Param} {ks : List LK},
      FieldKinds F (Inox.Simplified.substParams σ fs) ks → FieldKinds F fs ks
  | [], [], _ => trivial
  | .Param _ _ :: _, _ :: _, h => ⟨h.1, fieldKinds_subst σ h.2⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => h.elim

theorem fieldKinds_instFields {L : Link} {R : InputRead} {F : Id → Option LK} {s : Id}
    {fs : List Param} {ks : List LK} (h : FieldKinds F (L.instFields R s fs) ks) :
    FieldKinds F fs ks := by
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

/-- The constructor `c` of the program of Logos that variables of tuples of the input are lowered
to constructions of (`Link.td`) has the fields `fs`, distinct, and its datatype no invariant. -/
def tdCtorCheck (cs : List Constructor) (ss : List ADTSort) (c : Id) (fs : List Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor c1 s ps) =>
    c1 == c && noInv ss s && fieldNames ps == fs && decide fs.Nodup
  | _ => false

theorem tdCtorCheck_sound {cs : List Constructor} {ss : List ADTSort} {c : Id} {fs : List Id}
    {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
    (h : tdCtorCheck cs ss c fs = true) :
    ∃ ps, CtorOf c ps (.Program fns cs ss is eqm ft) ∧ fieldNames ps = fs ∧ fs.Nodup := by
  unfold tdCtorCheck at h
  split at h
  · next c1 s ps hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hs⟩, hf⟩, hn⟩ := h
    exact ⟨ps, ctorOf_of hc hs, hf, hn⟩
  · cases h

/-- The sort of the query that the values of a scalar type (`basicTy`) are lowered to: itself, or
the unsigned bit-vectors that signed ones, characters, floating-point numbers and rounding modes
are encoded as. The unit type has none, whose refinements say nothing. -/
def scalarSort : Ty → Option Ty
  | .IntegerType => some .IntegerType
  | .BooleanType => some .BooleanType
  | .RealType => some .RealType
  | .StringType => some .StringType
  | .BVType _ w => some (.BVType false w)
  | .CharType => some (.BVType false 16)
  | .FPType e s => if 0 < e + s then some (.BVType false (e + s)) else none
  | .RoundingModeType => some (.BVType false 3)
  | _ => none

mutual
/-- The sort of the query that the values of the type `T` are lowered to, for primitive types, type
parameters that `τ` wraps, datatypes that `M` matches, and refinements, tuples and dependent
tuples of such types, where the values of the sort have no two SMT values: its datatypes are of `Q`. -/
def parSort (D : List Data) (Q : List Id) (M : List (Ty × Id)) (τ : List (Id × Id)) :
    Ty → Option Ty
  | .RefinementType _ T _ => parSort D Q M τ T
  | .TupleType Ts => match parSorts D Q M τ Ts with
    | some As => if (findTuple D (trTs D As)).isSome then some (.TupleType As) else none
    | none => none
  | .SigmaType ps U => match parSortps D Q M τ ps, parSort D Q M τ U with
    | some As, some B =>
      if (findTuple D (trTs D (As ++ [B]))).isSome then some (.TupleType (As ++ [B])) else none
    | _, _ => none
  | .TypeParameter a => match τ.lookup a with
    | some c => match findCtor D c with
      | some (d, _, _) => if wrapOk D c d.name && Q.contains d.name then some (.ADTType d.name [])
        else none
      | none => none
    | none => none
  | .ADTType s Us => match M.find? fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s Us) with
    | some (_, s') => if Q.contains s' then some (.ADTType s' []) else none
    | none => none
  | T => match scalarSort T with
    | some A => if plainQField Q A then some A else none
    | none => none
/-- `parSort` of each type. -/
def parSorts (D : List Data) (Q : List Id) (M : List (Ty × Id)) (τ : List (Id × Id)) :
    List Ty → Option (List Ty)
  | [] => some []
  | T :: Ts => match parSort D Q M τ T, parSorts D Q M τ Ts with
    | some A, some As => some (A :: As)
    | _, _ => none
/-- `parSort` of the type of each parameter. -/
def parSortps (D : List Data) (Q : List Id) (M : List (Ty × Id)) (τ : List (Id × Id)) :
    List Param → Option (List Ty)
  | [] => some []
  | .Param _ T :: ps => match parSort D Q M τ T, parSortps D Q M τ ps with
    | some A, some As => some (A :: As)
    | _, _ => none
end

theorem parSortps_append {D : List Data} {Q : List Id} {M : List (Ty × Id)} {τ : List (Id × Id)}
    {U B : Ty} (hB : parSort D Q M τ U = some B) : ∀ {ps : List Param} {As : List Ty},
      parSortps D Q M τ ps = some As → parSorts D Q M τ (param_types ps ++ [U]) = some (As ++ [B])
  | [], _, h => by
    simp only [parSortps, Option.some.injEq] at h
    subst h; simp [param_types, parSorts, hB]
  | .Param _ T :: ps, _, h => by
    simp only [parSortps] at h
    split at h
    · next A As' h1 h2 =>
      cases h
      simp only [param_types, List.cons_append, parSorts, h1, parSortps_append hB h2]
    · cases h

theorem parSort_sigma {D : List Data} {Q : List Id} {M : List (Ty × Id)} {τ : List (Id × Id)}
    {ps : List Param} {U B : Ty} (h : parSort D Q M τ (.SigmaType ps U) = some B) :
    parSort D Q M τ (.TupleType (param_types ps ++ [U])) = some B := by
  simp only [parSort] at h
  split at h
  · next As C h1 h2 => simpa only [parSort, parSortps_append h2 h1] using h
  · cases h

/-- The instances of datatypes of the link, each at its type and at any, with the datatypes of the
query that their values are lowered to with the stored types of the query (`rkEnt`). -/
def Link.rkInsts (L : Link) (R : InputRead) (D : List Data) : List (Id × Option Ty × Id) :=
  let M := (L.κ.map (·.1.2)).eraseDups.flatMap fun i =>
    match (L.κ.find? (·.1.2 == i)).bind fun x => findCtor D x.2 with
    | some (d, _, _) => [(i, some (.ADTType (L.srt i) (L.instTargs R i)), d.name), (i, none, d.name)]
    | none => []
  rkFix R.ctors R.sorts (L.sig R).cmap (L.instTargs R) D (M.length + 1) M

/-- The function values that the arguments of a parameter of the type `T` of `Link.decDeep` hold have
codes (`Link.argN`), and the lowerings of the arguments, at the kind of the parameter, are of the type
`A` of the query with the stored types of `A` (`rk`). -/
def deepSort (R : InputRead) (r : TermSteps) (L : Link) (T A : Ty) : Bool :=
  L.argN R T && qArg (plainDatas (dataOf r)) A && (kind (dataOf r) A).isSome &&
    rk (dataOf r) (rkIn (L.rkInsts R (dataOf r))) (argK L.τ (L.ds R) (L.cg R) T) (some (erase T)) A &&
    finFreeD (dataOf r) A && (argK L.τ (L.ds R) (L.cg R) T).tabFree && L.kindsTabFree R

/-- The key types of the type `A` of the typing symbol `t` are of the kinds of keys of its kind
(`tagsB`). -/
def Link.symTags (L : Link) (R : InputRead) (r : TermSteps) (t : Id) (A : Ty) : Bool :=
  match L.tys.find? (·.1 == t) with
  | some (_, k, _) => tagsB (L.sig R) (keysCDatas (dataOf r)) k A && k.tabFree
  | none => true

/-- The typing symbol of a parameter of the type `T` of `Link.decDeep` says that the lowered argument is
of a type of `deepSort`, whose key types are of the kinds of keys of the kind of the symbol
(`Link.symTags`). -/
def deepParOk (R : InputRead) (r : TermSteps) (L : Link) (T : Ty) : Bool :=
  !L.decDeep R T || match L.paramSym R T with
    | some (some t) => (L.mng R t).ty.any fun A => deepSort R r L T A && L.symTags R r t A
    | _ => true

/-- The parameters of the uninterpreted functions whose refinements the lowering guards have sorts in
the query (`parSort`), whose values their typing symbols decide, if the link has any, or are function values that the link
applies, or sets or maps of `collTy`, or hold function values (`deepParOk`). -/
def guardSortsOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  R.total || (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) &&
    (L.tys.isEmpty || L.ur.all fun (f, _) => match L.unintTyOf R f with
      | some (.PiType ps _) => (param_types ps).all fun T => deepParOk R r L T &&
          (L.freePar R T || L.fnPar R T || collTy R.stepGt R.ctors R.sorts T || L.decDeep R T ||
            (parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T).isSome)
      | _ => true) &&
    L.υ.all fun (f, _) => match L.uguardOf R f, L.unintTyOf R f with
      | some _, some (.PiType ps _) =>
        if !(param_types ps).all (argAsIs (L.argTyped R) R.ctors R.sorts) &&
            L.tys.any (fun t => L.restypOf R f t.1) then
          (param_types ps).all fun T => deepParOk R r L T &&
            (L.freePar R T || L.fnPar R T || collTy R.stepGt R.ctors R.sorts T || L.decDeep R T ||
              (parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T).isSome)
        else true
      | _, _ => true

/-- The uninterpreted functions that definitions call and the query calls, without type
parameters, have the functions of no parameters `υ` gives, distinct, which give integers, which
no equation defines and the lowering doesn't call otherwise, and the functions that `ψ` gives,
which `appCheck` checks, and the guards of their refinements are of `guardSortsOk`. -/
def unintsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (decide (L.υ.map Prod.snd).Nodup && guardSortsOk R r L) &&
  L.υ.all fun (f, c) =>
    (R.unintTys.find? (·.1 == L.fn f)).any (fun (_, tps, T) => (match L.θs.lookup f with
      | none => tps.isEmpty && L.fn f == f
      | some θ => θ.length == tps.length && (R.fvTy f).isNone && (L.fieldFnTy R f).isNone) &&
      R.fnOk (tyAt (tps.zip ((L.θs.lookup f).getD [])) T)) &&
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
    -- the functions of the query that neither an equation defines nor are free functions with
    -- bodies (those that only facts of evaluated calls mention) aren't linked
    φ := L.φ.filter fun (_, g) => (sigsOf r.equations).any (·.name == g) ||
      (freeSigs r).any fun s => s.name == g && !s.app && !s.fail
    κ := L.κ.filter fun ((c, i), _) => match L.κ.lookup (c, i) with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) i c c'
      | none => true
    υ := L.υ.filter fun (f, c) =>
      (R.unintTys.find? (·.1 == L.fn f)).any (fun (_, tps, T) => (match L.θs.lookup f with
        | none => tps.isEmpty && L.fn f == f
        | some θ => θ.length == tps.length && (R.fvTy f).isNone && (L.fieldFnTy R f).isNone) &&
        R.fnOk (tyAt (tps.zip ((L.θs.lookup f).getD [])) T)) &&
      (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
      (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
      (freeSigs r).any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType }

/-- `Link.prune`, which reads the lists of `StepsOnce` from `O`. -/
def Link.pruneO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) O.sigs r.query
  { L with
    ρ := L.ρ.filter fun (_, y) => Γt.any (·.1 == y)
    -- the functions of the query that neither an equation defines nor are free functions with
    -- bodies (those that only facts of evaluated calls mention) aren't linked
    φ := L.φ.filter fun (_, g) => (sigsOf r.equations).any (·.name == g) ||
      O.free.any fun s => s.name == g && !s.app && !s.fail
    κ := L.κ.filter fun ((c, i), _) => match L.κ.lookup (c, i) with
      | some c' => ctorCheck S R.ctors R.sorts (O.data.flatMap (ctorsOfDataR (L.refinements R)))
          (O.data.map fun d => .Sort d.name [] none none) i c c'
      | none => true
    υ := L.υ.filter fun (f, c) =>
      (R.unintTys.find? (·.1 == L.fn f)).any (fun (_, tps, T) => (match L.θs.lookup f with
        | none => tps.isEmpty && L.fn f == f
        | some θ => θ.length == tps.length && (R.fvTy f).isNone && (L.fieldFnTy R f).isNone) &&
        R.fnOk (tyAt (tps.zip ((L.θs.lookup f).getD [])) T)) &&
      (R.vars.lookup f).isNone && (L.ψ.lookup f).isSome &&
      (sigsOf r.equations).all (·.name != c) && L.φ.all (·.2 != c) && L.ψ.all (·.2 != c) &&
      O.free.any fun s => s.name == c && s.params.isEmpty && s.ret matches .IntegerType }

/-- `Link.prune`, which reads the lists of `StepsOnce` once. -/
def Link.pruneOnce (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  Link.pruneO (stepsOnce r) R r L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.prune_eq_once : @Link.prune = @Link.pruneOnce := rfl

/-- The functions of the equations that merge maps, with the free functions that their bodies call
and the key and value types of the maps they merge. -/
def mergesOf (r : TermSteps) : List MergeEntry :=
  (r.equations.map funOf).filterMap fun fd => match fd with
    | .FunDef g _ _ _ _ b => (Inox.MergeFn.mergeHead none b).bind fun (h, c, keyTy) =>
      match (freeSigs r).find? (·.name == h) with
      | some s => match s.ret with
        | .MapType _ valTy => some { g, h, c, keyTy, valTy }
        | _ => none
      | none => none

/-- The function `m` that merges maps, with the type of the input whose typing its body assumes of the
code of `m.c`, by the typing symbols of the link. -/
def Link.typeMerge (L : Link) (r : TermSteps) (m : MergeEntry) : MergeEntry :=
  let ts := match lookup_fun (r.equations.map funOf) m.g with
    | .Ok (.FunDef _ _ _ _ _ b) => Inox.MergeFn.mergeTypings b
    | _ => []
  { m with cty := (L.tys.find? (ts.contains ·.1)).map (·.2.2) }

/-- Whether a lowered type `K` is a valid key type of a map-merge function: a primitive key type
(integers, Booleans, reals, bit-vectors) or a nullary datatype whose constructors each take a
single integer field in both `D` and `cs`. -/
def mergeKeyCheck (D : List Data) (cs : List Constructor) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ => true
  | .ADTType k [] =>
    D.all (fun d => d.name != k || d.ctors.all fun cf => cf.2 matches [(_, .IntegerType)]) &&
    cs.all (fun | .Constructor _ s ps => s != k || ps matches [.Param _ .IntegerType])
  | _ => false

/-- The functions of the query of one parameter that hold of every value, as nothing defines them and
the input has no function for them: the typing symbols but for those of `Link.typSyms`. -/
def typingSyms (r : TermSteps) (L : Link) : List Id :=
  ((freeSigs r).filter fun s => L.typSyms.all (·.2.2.1 != s.name) && s.noVal.isNone && !mergeFails r L s && !s.app &&
    !s.fail && s.params.length == 1 && (s.ret matches .BooleanType) &&
    L.φ.all (·.2 != s.name) && L.ψ.all (·.2 != s.name) && L.ψr.all (·.2 != s.name) && L.wa.all (·.1 != s.name) &&
    L.quots.all fun Q => Q.abs.all (·.2.2 != s.name)).map (·.name)

/-- The function `m.g` of the equations merges maps, with `m.h` and `m.c`: its body is of
`Inox.MergeFn.mergeBodyOk` over key type `m.keyTy`, assuming only typings that hold of `m.c` (next to
quotients, the typing symbols hold of every value, and where the oracle may have opaque closures, as `R.exact` says, none), `m.keyTy` passes `mergeKeyCheck`, `m.h` is a
free function of a code, a set and two maps of keys `m.keyTy` and values `m.valTy` to a map of
their types, `m.c` is a free function of no parameters of an integer, and nothing else gives them
graphs or bodies. -/
def mergeCheck (R : InputRead) (r : TermSteps) (L : Link) (m : MergeEntry) : Bool :=
  let D := dataOf r
  (sigsOf r.equations).any (·.name == m.g) &&
  (match lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) m.g with
   | .Ok (.FunDef g0 tps ps _ _ b) => g0 == m.g && tps.isEmpty &&
     match ps with
     | [p1, p2, p3] =>
       Inox.MergeFn.mergeBodyOk (fun t => !R.exact && L.mergeTyped R m.c t || L.quots.isSome && (typingSyms r L).contains t)
         m.h m.c m.keyTy
         [(p1, .ks), (p2, .m1), (p3, .m2)] b &&
       mergeKeyCheck D (D.flatMap (ctorsOfDataR (L.refinements R))) m.keyTy &&
       (freeSigs r).any (fun s => s.name == m.h && match s.params.map Prod.snd, s.ret with
         | [.IntegerType, .SetType K1, .MapType K2 B1, .MapType K3 B2], .MapType K4 B3 =>
           Inox.Lowered.tyEq 100 K1 m.keyTy && Inox.Lowered.tyEq 100 K2 m.keyTy &&
             Inox.Lowered.tyEq 100 K3 m.keyTy && Inox.Lowered.tyEq 100 K4 m.keyTy &&
             Inox.Lowered.tyEq 100 B1 m.valTy && Inox.Lowered.tyEq 100 B2 m.valTy &&
             Inox.Lowered.tyEq 100 B3 m.valTy
         | _, _ => false)
     | _ => false
   | _ => false) &&
  (freeSigs r).any (fun s => s.name == m.c && s.params.isEmpty && s.ret matches .IntegerType) &&
  m.h != m.c && (L.appTy R m.h).isNone && (L.appTy R m.c).isNone &&
  L.υ.all (fun p => p.2 != m.h && p.2 != m.c) && L.mg.all (·.h != m.c) &&
  L.φ.all (fun p => p.2 != m.h && p.2 != m.c) &&
  (sigsOf r.equations).all (fun s => s.name != m.h && s.name != m.c)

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
  L.mg.all (fun m => m.h != g && m.c != g) && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The function type `T'` is `T` with contracts on its parameters, whose arguments are all ones of the
parameters of `T`: those of `domCheck`, or of types without functions whose datatypes are of `erasedSorts`. A
function value of `T` is one of `T'` (`typed_of_widerFn`). -/
def widerFnTy (R : InputRead) (T' T : Ty) : Bool :=
  match T' with
  | .FunctionType As U => tyEq 100 (erase T') T && freeFnTy R.total U &&
      As.all fun A => domCheck R.total A ||
        Inox.Encoded.noFunCheck (Inox.Encoded.erasedSorts (Inox.Encoded.bareProg R.program)).contains A
  | _ => freeFnTy R.total T' && tyEq 100 (erase T') T

/-- The typing symbol `g` of the link holds of the variable `q` of the query, a function value:
`q` is the lowering of a variable of the input of a closed type of function values, to its code
(`.code`) or to a closure (`.fn`), and `g` is the typing symbol, at a kind of such values (`symKind`), of
that type, or of one that only adds contracts to its parameters (`widerFnTy`): a query may have one symbol
for the typings of functions whose types differ in the refinements of their parameters
(`Link.withUnintTys`), and a value of the type without these refinements is of the type with them. -/
def fnTypedAsm (R : InputRead) (L : Link) (g q : Id) : Bool :=
  R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => isFnTy (R.tyOf x T) && closedIn 100 [] (R.tyOf x T) &&
      (match L.ctx R x, L.tys.find? (·.1 == g) with
        | some (.Variable q', k), some (_, k', T') =>
          q' == q && symKind k' k &&
            (tyAlpha T' (R.tyOf x T) || widerFnTy R T' (R.tyOf x T)) &&
            L.fnKindOk R T' k
        | _, _ => false)
    | none => false

/-- The variables of the query that typing symbols of the link type: `(q, g)` where the input
variable `x`, whose type `R.tyOf x T` is no function type, is the variable `q` of the query at the kind
`k` (`Link.ctx`), and the first entry of `g` in `tys` is `(g, k', T')`, where `T'` is the type of `x`
with its refinements, which mentions no variable, up to the names that it binds (`tyAlpha`), at a kind
`k'` that relates values as `k` does (`symKind`); or, where it is a
closed type of function values, `g` is the first typing symbol of the link of that type that holds
of the lowering `q` of `x` (`fnTypedAsm`). -/
def Link.typedVars (L : Link) (R : InputRead) : List (Id × Id) :=
  R.vars.filterMap fun (x, _) =>
    match R.vars.lookup x, L.ctx R x with
    | some T, some (.Variable q, k) =>
      if isFnTy (R.tyOf x T) then (L.tys.find? fun t => fnTypedAsm R L t.1 q).map fun t => (q, t.1)
      else
      match L.tys.find? (fun t => symKind t.2.1 k && tyAlpha t.2.2 (R.tyOf x T)) with
      | some (g, _, _) =>
        match L.tys.find? (·.1 == g) with
        | some (_, k', T') =>
          if symKind k' k && tyAlpha T' (R.tyOf x T) &&
              closedIn 100 [] (R.tyOf x T) && L.fnKindOk R T' k then some (q, g) else none
        | none => none
      | none => none
    | _, _ => none

/-- A type without the refinements of the elements of its sets and maps, as the link lowers
its values (`smKind`, `lowerQ`). -/
def stripRefs : Ty → Ty
  | .RefinementType _ U _ => stripRefs U
  | T => T

mutual
/-- The kind of the values of a sort of tuples of the query, of primitive values and of such tuples,
which are lowered to themselves. -/
def tupPrim : Ty → Option LK
  | .RealType => some .real
  | .TupleType Ts => (tupPrims Ts).map .tuple
  | T => (collPrim T).map PK.lk
/-- `tupPrim` of each type. -/
def tupPrims : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match tupPrim T, tupPrims Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

mutual
/-- The sorts of tuples in a sort of `tupPrim` are datatypes of the query. -/
def tupFrag (D : List Data) : Ty → Bool
  | .TupleType Ts => tupFrags D Ts && (findTuple D (trTs D Ts)).isSome
  | _ => true
/-- `tupFrag` of each type. -/
def tupFrags (D : List Data) : List Ty → Bool
  | [] => true
  | T :: Ts => tupFrag D T && tupFrags D Ts
end

/-- The sort of Logos of the values of a type `T` of tuples of primitive values, with refinements or
as dependent pairs, and the kind of these values: `T` without them. -/
def guardedTup (T : Ty) : Option (Ty × LK) :=
  match erase T with
  | .TupleType Ts => (tupPrim (.TupleType Ts)).map fun k => (.TupleType Ts, k)
  | _ => none

/-- `A` is the sort of the values of the type `T` of tuples (`guardedTup`), a datatype of the
query. -/
def tupSym (D : List Data) (T A : Ty) : Bool :=
  match guardedTup T with
  | some (T', _) => Inox.Lowered.tyEq 100 T' A && tupFrag D A
  | none => false

/-- `k` is the kind of the type `T` of elements (`ekOf`). -/
def ekIs (τ : List (Id × Id)) (ds : Insts) (T : Ty) (k : LK) : Bool :=
  (ekOf τ ds T).any (k.eqB ·)

theorem ekIs_eq {τ : List (Id × Id)} {ds : Insts} {T : Ty} {k : LK}
    (h : ekIs τ ds T k = true) : ekOf τ ds T = some k := by
  unfold ekIs at h
  cases hk : ekOf τ ds T with
  | none => simp [hk] at h
  | some k' => rw [hk] at h; rw [LK.eqB_eq _ _ h]

/-- The kind of a typing symbol of the type `T`, which is of no type parameter: that of the sets and maps
of the query (`smKind`), and for rounding modes and floating-point numbers that of their codes and
bits, which the predicates of refinements of these are lowered at. -/
def symTyKind (τ : List (Id × Id)) (ds : Insts) (T : Ty) : LK :=
  (smKind τ ds (baseTy T)).getD (match baseTy T with
    | .RoundingModeType => .rm
    | .FPType e s => .fp e s
    | _ => kindOfTy T)

/-- A typing symbol of the kind of the wrapper `c` of a type parameter, whose parameter is the
datatype `s` of `c`, which wraps the integers (`wrapOk`) and whose field has no refinement. -/
def wrapSymOk (R : InputRead) (r : TermSteps) (L : Link) (k : LK) (A : Ty) : Bool :=
  match k, A with
  | .wrap (_, c), .ADTType s [] => wrapOk (dataOf r) c s && (L.refinements R).all (·.1 != c)
  | _, _ => false

/-- The datatypes of Logos whose values have no maps, where the semantics' types of the datatypes that
are lowered along the types of their fields are of `HasTyOk`: the values of these types are then of the
types of the link. -/
def Link.mapFree (L : Link) (R : InputRead) (r : TermSteps) : List Id :=
  if hasTyFieldsB R.program && L.kd.all fun (s, tps) => HasTyOk R.sorts (.ADTType s tps) &&
      eqCovB R.program (.ADTType s (erase_all tps)) then
    mapFreeNames (dataOf r)
  else []

/-- `A` is the sort that the values of the type `T` of elements are lowered to, where the
wrappers of the type parameters have no refinements, nor have the datatypes of the keys and the
values of maps, nor those lowered along the types of their fields whose values may have maps: a value
of this sort that a typing symbol of `T` holds of has the SMT value of one that the program of the
query types (`ek_guard`). A type of tuples of primitive values has the sort of `tupSym`. -/
def elemSym (R : InputRead) (r : TermSteps) (L : Link) (T A : Ty) : Bool :=
  (ekOf L.τ (L.ds R) T).isSome && Inox.Lowered.tyEq 100 (lowTy L.τs L.μ T) A &&
  ekTyOk (dataOf r) L.τ L.τs L.μ T && (guardedTup T).isNone &&
  (let Rf := L.refinements R
  let ns := plainNames (dataOf r) Rf
  let ms := L.mapFree R r
  L.τ.all (fun p => Rf.all (·.1 != p.2)) && plainFields (dataOf r) Rf ns &&
    mapFreeD (dataOf r) ms && mapsPlain L.τs L.μ ns ms T)

/-- `A` is a sort of the values of types that are no tuples of primitive values, all of whose values the
program of the query types: its datatypes reach no refined field (`plainNames`). The codes of function
values are any integers. -/
def plainSym (R : InputRead) (r : TermSteps) (L : Link) (T A : Ty) : Bool :=
  (guardedTup T).isNone &&
  (let Rf := L.refinements R
  let ns := plainNames (dataOf r) Rf
  plainFields (dataOf r) Rf ns && foInB ns A)

mutual
/-- The type is one of function values, or of sets, maps or tuples of such values. -/
def holdsFn : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ | .SetType T => holdsFn T
  | .MapType A B => holdsFn A || holdsFn B
  | .TupleType Ts => holdsFns Ts
  | _ => false
/-- `holdsFn` of one of the types. -/
def holdsFns : List Ty → Bool
  | [] => false
  | T :: Ts => holdsFn T || holdsFns Ts
end

/-- The types whose typing symbols only guard the refinements of the results of uninterpreted
functions (`Link.uguardOf`): the primitive types but the integers, the Booleans and the reals, the
tuples whose components are not all primitive (`guardedTup`), the sets and maps that hold function
values, and refinements of these. -/
def parOnly (T : Ty) : Bool :=
  (guardedTup T).isNone && match baseTy T with
  | .StringType | .BVType _ _ | .CharType | .UnitType | .FPType _ _ | .RoundingModeType
  | .TupleType _ => true
  | .SetType A => holdsFn A
  | .MapType A B => holdsFn A || holdsFn B
  | _ => false

/-- The typing symbol `g` of the link is a free function of the query of one parameter to the
Booleans, which is of the sort of `tupSym` for a type of tuples of primitive values at a plain kind. No
other table of the graph answers it, and no function of the input or equation of the query is: the graph
answers it with the typing of its type (`typingGraph`). -/
def tysCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × LK × Ty → Bool
  | (g, k, T) =>
  (freeSigs r).all (fun s => s.name != g ||
    s.params.length == 1 && (s.ret matches .BooleanType) && !s.app && !s.fail &&
      (!k.plain || (guardedTup T).isNone || match s.params.map Prod.snd with
        | [A] => tupSym (dataOf r) T A
        | _ => false)) &&
  (freeSigs r).any (·.name == g) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) && L.fps.all (·.1 != g) &&
  (L.lm.lookup g).isNone && (L.lc.lookup g).isNone && (L.lf.lookup g).isNone &&
  L.φ.all (·.2 != g) &&
  r.equations.all (fun e => (sigOf e).name != g) &&
  (match L.symTy R T with
    | some A => (freeSigs r).all fun s => s.name != g || tysEqB (s.params.map Prod.snd) [A]
    | none => true)

/-- `A` is the sort of a map over keys of a kind of tables (`tabElemK`), whose datatypes reach no refined
field (`plainFields`) and whose keys and values are first-order (`mapsPlain`): the program of the query
types all its values. -/
def tabSym (R : InputRead) (r : TermSteps) (L : Link) (T A : Ty) : Bool :=
  (tabElemK L.τ (L.ds R) T).isSome && Inox.Lowered.tyEq 100 (lowTy L.τs L.μ T) A &&
  (let Rf := L.refinements R
  let ns := plainNames (dataOf r) Rf
  plainFields (dataOf r) Rf ns && mapsPlain L.τs L.μ ns (L.mapFree R r) T)

/-- The entry `(T, s')` of a map of types of datatypes to datatypes of `D`, as `dataMapOk` checks it: the
constructors of its sort are matched with those of `s'`, of fields that `M` lowers. -/
def dataEntryOk (cs : List Constructor) (ss : List ADTSort) (K : Id → List Ty → Option Id) (D : List Data)
    (M : List (Ty × Id)) (e : Ty × Id) : Bool :=
  match e with
  | (T, s') => match T with
    | .ADTType s tps => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c (erase_all tps) with
          | some c' => match findCtor D c' with
            | some (d, _, fs') =>
              d.name == s' && (fieldsMatch M (Inox.Simplified.substParams (tparams.zip tps) fs) fs' &&
                fs.all fun
                  | .Param _ T => Inox.Lowered.tyEq 100 (erase (Inox.Simplified.substTy (tparams.zip tps) T))
                      (erase (esubst (fun x => (tparams.zip tps).lookup x) T)))
            | none => false
          | none => false
      | _ => false
    | .RefinementType x (.ADTType s tps) (.BooleanLiteral true) =>
      x == "" && !M.any fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s tps)
    | _ => false

theorem dataMapOk_entries {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option Id}
    {D : List Data} {M : List (Ty × Id)} (h : ∀ e ∈ M, dataEntryOk cs ss K D M e = true) :
    dataMapOk cs ss K D M = true :=
  List.all_eq_true.mpr h

/-- The types of datatypes of the input that the lowering matches with datatypes of the query, those with
function values in their fields too, whose fields are lowered to those of the query with the refinements
that these have: any lowering of a value of such a type is typed in the program of the query. -/
def Link.refData (L : Link) (R : InputRead) (r : TermSteps) : List (Ty × Id) :=
  let K := (L.sig R).ctors
  let Rf := L.refinements R
  let I := invLowFn R r L
  filterFix (fun S e => dataEntryOk R.ctors R.sorts K (dataOf r) S e &&
    refCtorsCheck R.funs R.ctors R.sorts K (dataOf r) Rf I [e]) (L.μ.length + 1)
    (L.μ.map fun p => (unRich p.1, p.2))

theorem Link.refData_spec (L : Link) (R : InputRead) (r : TermSteps) :
    dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refData R r) = true ∧
      RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L)
        (L.refData R r) := by
  have h := filterFix_all (ok := fun S e => dataEntryOk R.ctors R.sorts (L.sig R).ctors (dataOf r) S e &&
    refCtorsCheck R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) [e])
    (n := L.μ.length + 1) (S := L.μ.map fun p => (unRich p.1, p.2)) (by simp)
  have h' := fun e he => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h e he)
  exact ⟨dataMapOk_entries fun e he => (h' e he).1, fun s Ts s' hm =>
    refCtors_of (K := (L.sig R).cmap) (h' _ hm).2 s Ts s' (List.mem_singleton.mpr rfl)⟩

/-- The values of the sort of the parameter of the typing symbol `g` that it holds of are typed in the
program of the query: the sort lowers its type at a plain kind (`fieldTyOk`), or is that of the
integers of the codes for a type of functions, or of a set or a map at its kind (`elemSym`), of tuples
of primitive values (`tupSym`), of a wrapper of a type parameter, of values with function values
inside, at their kind, without refined fields (`plainSym`), of a map over keys of a kind of tables
(`tabSym`), or of a datatype that may have both refined fields and function values (`Link.refData`). -/
def symSortOk (R : InputRead) (r : TermSteps) (L : Link) : Id × LK × Ty → Bool
  | (g, k, T) => (freeSigs r).all fun s => s.name != g || match s.params.map Prod.snd with
    | [A] => k.plain && (fieldTyOk L.μ T A || isFnTy T && (A matches .IntegerType)) ||
      ekIs L.τ (L.ds R) T k && elemSym R r L T A ||
      k.plain && tupSym (dataOf r) T A ||
      wrapSymOk R r L k A ||
      ((L.gk R T).or (L.fk R T)).any (k.eqB ·) && (plainSym R r L T A || tupSym (dataOf r) T A) ||
      (tabElemK L.τ (L.ds R) T).any (k.eqB ·) && tabSym R r L T A ||
      k.plain && fieldTyOk (L.refData R r) T A
    | _ => false

/-- The typing symbols of the link that guard the quantifiers of the query (`GuardsOk`): the values
that such a symbol holds of are typed in the program of the query (`symSortOk`). This leaves out the
symbols at kinds of closures (`LK.noFn`), as the typing of a closure there would ask for that of its
body, and those of types with refinements inside that the sorts of the query don't have. -/
def Link.guardSyms (L : Link) (R : InputRead) (r : TermSteps) : List Id :=
  (L.tys.map (·.1)).filter fun g => (L.tys.find? (·.1 == g)).any fun t =>
    t.2.1.noFn && symSortOk R r L t

/-- What the link checks of a function `f` of the input whose calls are lowered to calls of the
free function `g` of the query, which the graph answers by the evaluation of the uninterpreted
function that the body of `f` calls (`gfInfo`), or by the graph of the applications of the closure
that calls `f` (`giInfo`, `giCheck`): the free functions of the query named `g` are of the types of
`f` (at its lowering, for the latter), no other table of the graph answers `g`, and `g` is no
function of the input and no equation of the query. -/
def gfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id → Bool
  | (f, g) =>
  (match gfInfo R f with
    | some (_, Ts, U) => (freeSigs r).all (fun s => s.name != g ||
        !s.app && !s.fail && tysEqB (s.params.map Prod.snd) Ts && tyEq 100 s.ret (baseTy U))
    | none => (match giInfo R f with
      | some (_, Ts, U) => (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) &&
        (freeSigs r).all (fun s => s.name != g || !s.app && !s.fail &&
          qArgsT (dataOf r) (foDatas (dataOf r)) Ts (s.params.map Prod.snd) &&
          resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret)
      | none => false) && L.nf.all (·.1 != g) && L.uk.all (·.2.2 != g)) &&
  (L.appTy R g).isNone && L.υ.all (·.2 != g) &&
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) && L.fps.all (·.1 != g) &&
  (L.lm.lookup g).isNone && (L.lc.lookup g).isNone && (L.lf.lookup g).isNone &&
  L.tysAll.all (·.1 != g) &&
  L.φ.all (·.2 != g) && r.equations.all (fun e => (sigOf e).name != g)

/-- The lambda of the parameters `ps`, of the types `Ts`, that calls the function `f` on them. -/
def giLam (f : Id) (ps : List Id) (Ts : List Ty) : Expr :=
  .Lambda (ps.zipWith .Param Ts) (.FunctionInvocation f [] (ps.map .Variable))

/-- What the link checks of a function `f` of the input whose calls are lowered to calls of a free
function of the query that the graph answers by the lowering of the values of the calls (`Link.gf`,
`giGraph`), next to what `gfCheck` checks: `f` has no type parameters, the lambda of its parameters
that calls it type-checks, with the same results in environments of values of one class where the
classes go by results, its parameters are of types of arguments of function values that the link
lowers (`waCheck`), and its result of a type that the query reads (`resOk`), which holds no function
values that the link applies (`Link.compGs`). -/
def giCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (f : Id) : Bool :=
  L.plainFn f &&
  match giInfo R f with
  | some (ps, Ts, U) =>
    (let e := giLam f ps Ts
     let gt := instL (lamGtU R e)
     lamClosedIn [] [] e &&
     (!L.qt || sameB (defsProg R.funs R.ctors R.sorts) gt (keptFns R) (ctxL []) e) &&
     (match tcE R.ctors R.sorts gt [] (ctxL []) e with
      | some T => ebeq T (erase (.FunctionType Ts U))
      | none => false) &&
     lamsPure R.ctors R.sorts gt [] (ctxL []) (.Lambda [] e) && lamsPure R.ctors R.sorts gt [] (ctxL []) e) &&
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T) &&
    (!L.qt || perTys R.program (erase_all Ts)) &&
    (.IntegerType :: resTys (dataOf r) L.μ L.τs U).any (resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U) &&
    (L.compGs R U).isEmpty
  | none => false

/-- The functions of the input of `Link.gf` whose bodies call no uninterpreted function (`gfInfo`) are
those that `giCheck` accepts. -/
def giOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  L.gf.all fun p => (gfInfo R p.1).isSome || giCheck R r L p.1

/-- What the link checks of a free function `f` of the query that the graph answers by whether the
applications of the codes that the function `g` applies fail: the parameters of `f` are a code and
arguments of types whose values the query compares by their terms, of any function values that
`g` applies, and nothing else answers `f`, which is no function of the input or of an equation. -/
def nfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id → Bool
  | (f, g) =>
  let SD := foDatas (dataOf r)
  SD.all (foData (dataOf r) SD) &&
  (L.appTy R g matches some (.FunctionType _ _)) &&
  (freeSigs r).all (fun s => s.name != f ||
    !s.app && !s.fail && (s.ret matches .BooleanType) && match s.params.map Prod.snd with
      | .IntegerType :: Ts => qArgsT (dataOf r) SD (match L.appTy R g with
          | some (.FunctionType Tg _) => Tg
          | _ => []) Ts
      | _ => false) &&
  (L.appTy R f).isNone && L.υ.all (·.2 != f) &&
  L.mg.all (fun m => m.h != f && m.c != f) && L.cs.all (·.1 != f) && L.fps.all (·.1 != f) &&
  (L.lm.lookup f).isNone && (L.lc.lookup f).isNone && (L.lf.lookup f).isNone &&
  L.tysAll.all (·.1 != f) && L.gf.all (·.2 != f) &&
  L.φ.all (·.2 != f) && r.equations.all (fun e => (sigOf e).name != f)

/-- What the link checks of an uninterpreted function without parameters, or an instance `h` of one,
whose calls are lowered to calls of the function `c` of no parameters of the query (`Link.uk`): `h`
has a type, at which `ψ` applies its interpretation by `g`, `c` is of the type of the results of these
applications, and nothing else answers `c`, which is no function of the input or of an equation. -/
def ukCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × Id × Id → Bool
  | (h, g, c) =>
  (R.unintTys.find? (·.1 == L.fn h)).any (fun (_, tps, T) => (match L.θs.lookup h with
      | none => tps.isEmpty && L.fn h == h
      | some θ => θ.length == tps.length && (R.fvTy h).isNone && (L.fieldFnTy R h).isNone) &&
      R.fnOk (tyAt (tps.zip ((L.θs.lookup h).getD [])) T)) &&
  (R.vars.lookup h).isNone && L.ψ.lookup h == some g &&
  (match L.appTy R g with
    | some (.FunctionType _ U) => (freeSigs r).all fun s => s.name != c ||
        !s.app && !s.fail && s.params.isEmpty && L.resTo R r g U s.ret
    | _ => false) &&
  (L.appTy R c).isNone && L.υ.all (·.2 != c) &&
  L.mg.all (fun m => m.h != c && m.c != c) && L.cs.all (·.1 != c) && L.fps.all (·.1 != c) &&
  (L.lm.lookup c).isNone && (L.lc.lookup c).isNone && (L.lf.lookup c).isNone &&
  L.tysAll.all (·.1 != c) && L.gf.all (·.2 != c) && L.nf.all (·.1 != c) &&
  L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c)

/-- `nfCheck`, which reads the lists of `StepsOnce` from `O`. -/
def nfCheckO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) : Id × Id → Bool
  | (f, g) =>
  let SD := O.fo
  SD.all (foData O.data SD) &&
  (L.appTy R g matches some (.FunctionType _ _)) &&
  O.free.all (fun s => s.name != f ||
    !s.app && !s.fail && (s.ret matches .BooleanType) && match s.params.map Prod.snd with
      | .IntegerType :: Ts => qArgsT O.data SD (match L.appTy R g with
          | some (.FunctionType Tg _) => Tg
          | _ => []) Ts
      | _ => false) &&
  (L.appTy R f).isNone && L.υ.all (·.2 != f) &&
  L.mg.all (fun m => m.h != f && m.c != f) && L.cs.all (·.1 != f) && L.fps.all (·.1 != f) &&
  (L.lm.lookup f).isNone && (L.lc.lookup f).isNone && (L.lf.lookup f).isNone &&
  L.tysAll.all (·.1 != f) && L.gf.all (·.2 != f) &&
  L.φ.all (·.2 != f) && r.equations.all (fun e => (sigOf e).name != f)

/-- `nfCheck`, which reads the lists of `StepsOnce` once. -/
def nfCheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Id × Id → Bool :=
  nfCheckO (stepsOnce r) R r L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem nfCheck_eq_once : @nfCheck = @nfCheckOnce := rfl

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
  L.mg.all (fun m => m.h != g && m.c != g) && L.cs.all (·.1 != g) &&
  (L.lm.lookup g).isNone && L.φ.all (·.2 != g) &&
  (sigsOf r.equations).all (·.name != g)

/-- The instances of datatypes of the input that its quantifiers and those of the types `Ts` are over, with
those of the fields of their constructors at these type arguments, `n` deep. -/
def typCands (R : InputRead) (Ts : List Ty) : List Ty :=
  let keep (U : Ty) : Bool := U matches .ADTType _ _
  let add (acc : List Ty) (U : Ty) : List Ty :=
    if acc.any (tyEq 100 U) then acc else acc ++ [U]
  let base := (((R.final ++ R.query).flatMap (qParams 1000)).map Prod.snd ++ Ts).filter keep
  (List.range 8).foldl (fun acc _ => (acc.flatMap fun
      | .ADTType s Ts => match lookup_sort R.sorts s with
        | .Ok (.Sort _ tps _ _) => (instCtors R s).flatMap fun
          | .Constructor _ _ fs => fs.filterMap fun
            | .Param _ U =>
              let U' := Inox.Simplified.substTy (tps.zip Ts) U
              if keep U' then some U' else none
        | _ => []
      | _ => []).foldl add acc) (base.foldl add [])

/-- The typing functions of the certificate, with their datatypes of Logos: the functions of
the equations of the names `ns` that Logos reads them with (`typingFunNames`), of one parameter
of a datatype. -/
def typingSigs (r : TermSteps) (ns : List String) : List (Id × Id) :=
  (sigsOf r.equations).filterMap fun sg =>
    if ns.contains sg.name then match sg.params with
      | [(_, .ADTType s' [])] => some (sg.name, s')
      | _ => none
    else none

/-- The link `L` with the sorts of the input whose values those of their datatypes of Logos are lowered
from (`dataLinkCheck`), without the others of `μ` (`exPairs`), and those with an invariant that guards
the quantifiers over them (`invSortOk`). -/
def Link.withInvSorts (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let Q := linkProgram R r L
  let N : List (Id × List Ty × Id) := L.sortPairs
  let good : List (Id × List Ty × Id) :=
    filterFix (fun S q => dataEntry R L Q S q && (invFnOf R q.1).isNone) (N.length + 1) N
  let inv : Id × List Ty × Id → Option (Ty × Id × Id) := fun (s, Ts, s') =>
    match invFnOf R s with
    | some f =>
      if invSortOk R L Q good (.ADTType s Ts, f, s') then some (.ADTType s Ts, f, s') else none
    | none => none
  { L with
    exPairs := (N.map fun q => q.2.2).filter fun s' => !good.any fun q => q.2.2 == s'
    invSorts := N.filterMap inv }

/-- `shapes` of the signature of a link has the constructors of the input, of each sort. -/
theorem shapesAll_link (R : InputRead) (L : Link) :
    ShapesAll (L.sig R) R.program (L.sig R).shapes := by
  intro i cs h c tps ks hk fs hfs
  obtain ⟨s, hl⟩ : ∃ s, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) := hfs
  simp only [Link.sig, Link.ctorKinds, hl] at hk
  split at hk
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Link.sig, Option.some.injEq] at h
    subst h
    obtain ⟨hm, -⟩ := Inox.Simplified.lookup_ctor_mem hl
    exact List.mem_filterMap.mpr ⟨_, hm, by simp [hc.1.2]⟩
  · cases hk

/-- The quantifiers in `e`, `n` deep, but for those inside of lambdas. -/
def bodyForalls : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => (ps, b) :: bodyForalls n b
    | .ADT _ _ es | .FunctionInvocation _ _ es | .And es | .Or es | .PropAnd es | .PropOr es =>
      es.flatMap (bodyForalls n)
    | .Let _ a b | .Assume a b | .Implies a b | .PropImplies a b | .PropEquals a b | .PropAssume a b =>
      bodyForalls n a ++ bodyForalls n b
    | .Not a | .PropNot a | .ADTSelector a _ | .IsConstructor a _ => bodyForalls n a
    | .IfExpr c a b | .PropIf c a b => bodyForalls n c ++ bodyForalls n a ++ bodyForalls n b
    | e => match operands e with
      | some (_, es) => es.flatMap (bodyForalls n)
      | none => []

/-- The types of the parameters of the quantifiers in the bodies of the functions of the input, at the
type arguments that the link has their instances at, and of those in the bodies of the quantifiers of its
constraints. -/
def Link.bodyQuants (L : Link) (R : InputRead) : List Ty :=
  let tys := R.funs.flatMap fun
    | .FunDef f tparams _ _ _ b =>
      let Θs := [] :: L.θs.filterMap fun (h, tps) =>
        if L.fn h == f then some (tparams.zip tps) else none
      let Ts := (bodyForalls 100 b).flatMap fun q => param_types q.1
      Θs.flatMap fun Θ => Ts.map (Inox.Lowered.tyAt Θ)
  let nested := R.queryProps.flatMap fun q => (bodyForalls 100 q).flatMap fun p =>
    (bodyForalls 100 p.2).flatMap fun p => param_types p.1
  (tys ++ nested).foldl (fun acc T => if acc.any (Inox.Lowered.tyEq 100 · T) then acc else T :: acc) []

/-- The typing functions of the link `L`: the instances of `typCands`, also of the quantifiers in bodies
(`Link.bodyQuants`), with the typing functions
of their datatypes of Logos whose bodies are theirs (`typFnEntryOk`), with their own calls and
those of the fields of the previous round, `8` rounds. -/
def chooseTypFns (R : InputRead) (r : TermSteps) (ns : List String) (L : Link) :
    List (Ty × Id × Id) :=
  let Q := linkProgram R r L
  let M := keptPairs R L Q L.sortPairs
  let A0 := (typingSigs r ns).flatMap fun (g, s') => (typCands R (L.bodyQuants R)).map fun T => (T, g, s')
  (List.range 8).foldl (fun A _ => A0.filter fun e => typFnEntryOk R L Q M (e :: A) e) []

/-- The types of the parameters of function values of a type. -/
def fnParamTys : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | _ => []

/-- The expression of the input that lowers to the body `e` of a lambda of the query that isn't of the
input, such as a function value that the solver tells two others apart by, where it is one of
literals, tuples, equalities and conditionals: `rn` gives the variables of the input for those of the
query. The body assumes `false` where the lambda has no value. -/
def probeBody (rn : Id → Id) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e => match e with
    | .Assume (.BooleanLiteral false) _ => some .Error
    | .IfExpr c a b => do
      some (.IfExpr (← probeBody rn n c) (← probeBody rn n a) (← probeBody rn n b))
    | .Equals a b => do some (.Equals (← probeBody rn n a) (← probeBody rn n b))
    | .Not a => do some (.Not (← probeBody rn n a))
    | .And es => do some (.And (← es.mapM (probeBody rn n)))
    | .Or es => do some (.Or (← es.mapM (probeBody rn n)))
    | .Tuple es => do some (.Tuple (← es.mapM (probeBody rn n)))
    | .Variable x => some (.Variable (rn x))
    | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _ => some e
    | _ => none

/-- A name without its index: `x` for `x!11`. -/
def idBase (x : Id) : String := (x.splitOn "!").headD x

/-- The parameters `xs` with the variables of the query that witness the parameters of the first
run of entries of `ω` with the same names, up to their indices, in the same order. -/
def windowOf (xs : List Id) : List (Id × Id) → List (Id × Id)
  | [] => []
  | ω@(_ :: rest) =>
    let w := ω.take xs.length
    if w.length == xs.length && (xs.zip w).all (fun (x, y, _) => idBase x == idBase y) then
      xs.zip (w.map (·.2))
    else windowOf xs rest

/-- The parameters of the quantifiers that are the bodies of the functions whose calls the
constraints negate, with the variables of the query that witness them: where `ω` names none of
them, those that witness the parameters of a quantifier of the certificate with the same names up
to their indices, which the simplification renames. -/
def negWits (R : InputRead) (ω : List (Id × Id)) : List (Id × Id) :=
  (Link.exs R).flatMap fun
    | .FunctionInvocation f _ _ => match lookup_fun R.funs f with
      | .Ok (.FunDef _ _ _ _ _ (.Forall qs _)) =>
        if (param_ids qs).all (fun x => (ω.lookup x).isNone) then windowOf (param_ids qs) ω
        else []
      | _ => []
    | _ => []

/-- The types of the parameters of the quantifiers of `e`, within `n` levels. -/
def quantTys : Nat → Expr → List Ty
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => ps.map (fun | .Param _ T => T) ++ quantTys n b
    | .PropAnd es | .PropOr es | .And es | .Or es => es.flatMap (quantTys n)
    | .PropNot a | .Not a => quantTys n a
    | .PropImplies a b | .Implies a b | .PropAssume a b | .Assume a b | .PropEquals a b =>
      quantTys n a ++ quantTys n b
    | .PropIf c a b | .IfExpr c a b => quantTys n c ++ quantTys n a ++ quantTys n b
    | _ => []

/-- The value of `e` may be that of the variable `x`: it is `x`, or a conditional with such a branch. -/
def mayBeVar (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .IfExpr _ a b => mayBeVar x a || mayBeVar x b
  | _ => false

/-- An equality of the variable `x` may make `e` hold, or not hold (`!pos`), within `n` levels. -/
def holdsByEq (x : Id) : Nat → Bool → Expr → Bool
  | 0, _, _ => false
  | n + 1, pos, e => match e with
    | .Equals a b | .ExtEquals a b => pos && (mayBeVar x a || mayBeVar x b)
    | .PropNot a | .Not a => holdsByEq x n (!pos) a
    | .PropAnd es | .PropOr es | .And es | .Or es => es.any (holdsByEq x n pos)
    | .PropImplies a b | .Implies a b | .PropAssume a b | .Assume a b =>
      holdsByEq x n (!pos) a || holdsByEq x n pos b
    | .PropIf c a b | .IfExpr c a b =>
      holdsByEq x n true c || holdsByEq x n false c || holdsByEq x n pos a || holdsByEq x n pos b
    | .PropEquals a b => holdsByEq x n true a || holdsByEq x n false a || holdsByEq x n true b ||
      holdsByEq x n false b
    | .Let _ _ b | .Forall _ b => holdsByEq x n pos b
    | _ => false

/-- The types of the parameters of the quantifiers of `e`, which holds (`pos`) or doesn't, within `n`
levels, that the query leaves without a guard: those that have to hold where an equality of the
parameter makes their body hold are guarded by the type (`Lowering.Tables.typingGuard`). -/
def openTys : Nat → Bool → Expr → List Ty
  | 0, _, _ => []
  | n + 1, pos, e => match e with
    | .Forall ps b => (ps.filterMap fun
        | .Param x T => if pos && holdsByEq x 100 true b then none else some T) ++ openTys n pos b
    | .PropAnd es | .PropOr es | .And es | .Or es => es.flatMap (openTys n pos)
    | .PropNot a | .Not a => openTys n (!pos) a
    | .PropImplies a b | .Implies a b | .PropAssume a b | .Assume a b =>
      openTys n (!pos) a ++ openTys n pos b
    -- the operands of an equality of propositions or of Booleans hold or don't, either way
    | .PropEquals a b | .Equals a b =>
      openTys n true a ++ openTys n false a ++ openTys n true b ++ openTys n false b
    | .PropIf c a b | .IfExpr c a b =>
      openTys n true c ++ openTys n false c ++ openTys n pos a ++ openTys n pos b
    | _ => []

/-- The types of functions inside the maps and the datatypes of the type, `n` deep, whose codes in the
values of its sort a typing symbol may say nothing of (`rightTy`), and all those inside of it where
`inside` holds. -/
def partFnTys (R : InputRead) : Nat → Bool → Ty → List Ty
  | 0, _, _ => []
  | n + 1, inside, T => match T with
    | .RefinementType _ T _ | .SetType T => partFnTys R n inside T
    | .TupleType Ts => Ts.flatMap (partFnTys R n inside)
    | .SigmaType ps U => (param_types ps ++ [U]).flatMap (partFnTys R n inside)
    | .MapType A B => partFnTys R n true A ++ partFnTys R n true B
    | .ADTType s Us => R.ctors.flatMap fun
      | .Constructor c s0 _ => if s0 == s then
          (fieldsAt R.ctors R.sorts s Us c).flatMap (partFnTys R n true) else []
    | .FunctionType Ts U => if inside then [erase (.FunctionType Ts U)] else []
    | .PiType ps U => if inside then [erase (.PiType ps U)] else []
    | _ => []

/-- The types of the parameters of the quantifiers in the bodies of the functions of the input that the
query leaves without a guard, as `openTys` has them of the constraints. -/
def bodyOpenTys (R : InputRead) : List Ty :=
  R.funs.flatMap fun
    | .FunDef _ _ _ _ _ b => (bodyForalls 100 b).flatMap fun (ps, b) => ps.filterMap fun
      | .Param x T => if holdsByEq x 100 true b then none else some T

/-- The types of functions without refinements over which the quantifiers of the constraints and of the
bodies of functions quantify without a guard (`openTys`), or inside the types over which they do (`partFnTys`; all of them where the type has no
refinements, as the query then has no guard for it), each once, that have a default function value
(`Link.qf`): where functions are total, as the classes go by results (`Link.qt`), those of the
values that the semantics tells. -/
def quantFnTys [ByResults] (R : InputRead) : List Ty :=
  if R.total && !ByResults.on then [] else
  ((R.final.flatMap (openTys 20 true) ++ bodyOpenTys R).flatMap fun T =>
      T :: partFnTys R 5 (tyEq 100 (erase T) T) T).foldl (fun acc T =>
    if (T matches .FunctionType _ _) && tyEq 100 (erase T) T &&
      (if R.total then toldTy R.loosePats true true R.ctors R.sorts (erase T) else typedPart R.ctors R.sorts (erase T)) &&
      (dfltV R.ctors R.sorts (erase T)).isSome && !acc.any (tyEq 100 · T) then acc ++ [T] else acc) []

/-- The types that `T` is made of, `T` first. -/
partial def subTys (T : Ty) : List Ty :=
  T :: match T with
  | .RefinementType _ B _ => subTys B
  | .FunctionType Ts U => (Ts ++ [U]).flatMap subTys
  | .TupleType Ts | .ADTType _ Ts => Ts.flatMap subTys
  | .PiType ps U | .SigmaType ps U => (ps.flatMap fun | .Param _ A => subTys A) ++ subTys U
  | .SetType A | .BagType A => subTys A
  | .MapType A B => subTys A ++ subTys B
  | _ => []

/-- The unfolded typings of sets in the expression `e` of the query, within `n` levels of
assumptions and conjunctions: `(ite (= q ∅) true (assume (= q (∪ {e} rest)) b))`, as the variable `q`
of the set, its element `e` and its rest `rest`. -/
def sdOf : Nat → Expr → List (Id × Id × Id)
  | 0, _ => []
  | n + 1, e => match e with
    | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
          (.Variable rest))) _) => if q' == q then [(q, e, rest)] else []
    | .Assume a b => sdOf n a ++ sdOf n b
    | .And es => es.flatMap (sdOf n)
    | _ => []

/-- The unfolded typings of sets in `e`, `n` deep: the variable of the set, and those of its element
and of its rest. -/
def setUnfolds : Nat → Expr → List (Id × Id × Id)
  | 0, _ => []
  | n + 1, e => (match e with
    | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
          (.Variable rest))) _) => if q' == q then [(q, e, rest)] else []
    | _ => []) ++ ((Inox.Halts.subs e).getD []).attach.flatMap fun ⟨a, _⟩ => setUnfolds n a

/-- The parts `L.sw` of the sets that witness parameters of quantifiers (`Link.wkeys`), of the unfolded
typings `us` of the query, each with the type of the set: the first unfolding of each set, whose parts
are no set nor part of another. -/
def swOf (wk : List (Id × Ty)) (us : List (Id × Id × Id)) : List (Id × Ty × Id × Id) :=
  us.foldl (fun acc (q, e, rest) =>
    if e == rest || e == q || rest == q || (wk.lookup e).isSome || (wk.lookup rest).isSome ||
      acc.any (fun t => t.1 == q || t.1 == e || t.1 == rest || t.2.2.1 == q || t.2.2.2 == q ||
        t.2.2.1 == e || t.2.2.2 == e || t.2.2.1 == rest || t.2.2.2 == rest) then acc else
    match wk.lookup q with
    | some (.SetType U) => acc ++ [(q, .SetType U, e, rest)]
    | _ => acc) []

mutual
/-- The type of the input that a type of the query stands for: the sorts of the query that `μ`
gives to types of the input are those types. -/
def unTyμ (μ : List (Ty × Id)) : Ty → Ty
  | .ADTType s [] => match μ.find? (·.2 == s) with
    | some (T, _) => T
    | none => .ADTType s []
  | .FunctionType Ts U => .FunctionType (unTysμ μ Ts) (unTyμ μ U)
  | .TupleType Ts => .TupleType (unTysμ μ Ts)
  | T => T

/-- `unTyμ` of each type. -/
def unTysμ (μ : List (Ty × Id)) : List Ty → List Ty
  | [] => []
  | T :: Ts => unTyμ μ T :: unTysμ μ Ts
end


/-- The calls of functions in `e`, with their type arguments at the instance `Θ` of the type
parameters, `n` deep. -/
def callInsts (Θ : List (Id × Ty)) : Nat → Expr → List (Id × List Ty)
  | 0, _ => []
  | n + 1, e =>
    let inst (T : Ty) : Ty := tyAt Θ T
    let go (es : List Expr) : List (Id × List Ty) := es.flatMap (callInsts Θ n)
    match e with
    | .FunctionInvocation f tps es => (f, tps.map inst) :: go es
    | .UninterpretedCall _ _ es => go es
    | .Let _ v b => go [v, b]
    | .Lambda _ b => go [b]
    | .Forall _ b => go [b]
    | .Application g es => go (g :: es)
    | .ADT _ _ es => go es
    | .IsConstructor a _ => go [a]
    | .ADTSelector a _ => go [a]
    | .TupleSelect a _ => go [a]
    | .MapApply m k => go [m, k]
    | .MapUpdated m k v => go [m, k, v]
    | .ElementOfSet a b => go [a, b]
    | .SetAdd a b => go [a, b]
    | .SetUnion a b => go [a, b]
    | .SubsetOf a b => go [a, b]
    | .PropAnd es => go es
    | .PropOr es => go es
    | .PropNot a => go [a]
    | .PropImplies a b => go [a, b]
    | .PropIf a b c => go [a, b, c]
    | .PropEquals a b => go [a, b]
    | .PropAssume a b => go [a, b]
    | e => match operands e with
      | some (_, es) => go es
      | none => []

/-- The instances of the functions of the input with type parameters that the query calls them
at, through the bodies of the functions it calls, `n` times: each function that all its calls call
at the same closed types and type parameters of the input. They are only candidates, which the check of the lowering
checks. -/
@[irreducible] def funInsts (R : InputRead) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, θs => θs
  | n + 1, θs =>
    let cs := R.query.flatMap (callInsts [] 10000) ++ θs.flatMap fun (f, θ) =>
      match lookup_fun R.funs f with
      | .Ok (.FunDef _ tps _ _ _ b) => callInsts (tps.zip θ) 10000 b
      | _ => []
    let θs' := (cs.map (·.1)).eraseDups.filterMap fun f =>
      match cs.filter (·.1 == f) with
      | (_, θ) :: rest =>
        match lookup_fun R.funs f with
        | .Ok (.FunDef _ tps _ _ _ _) =>
          if !θ.isEmpty && θ.length == tps.length && θ.all (fun T => closedTy T || T matches .TypeParameter _) &&
              rest.all (fun (_, θ') => Inox.Lowered.tysEqB θ' θ) then some (f, θ) else none
        | _ => none
      | [] => none
    funInsts R n θs'

/-- The graphs of the link may apply function values of the type `T`: their parameters are of
`argL`, or of types of function values that a graph of the link applies, and the query reads
their result (`resOk`). -/
def Link.graphTy (L : Link) (R : InputRead) (r : TermSteps) : Ty → Bool
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
    Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T) &&
    (resTys (dataOf r) L.μ L.τs U).any (resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U)
  | _ => false

/-- The parameters and the bindings of `e`, in the context `Γ` of the types of its variables, each
with its type, that of a let being the one that its value checks at. -/
def bindersIn (R : InputRead) : Nat → List (Id × Ty) → Expr → List (Id × Ty)
  | 0, _, _ => []
  | n + 1, Γ, e =>
    let params (ps : List Param) := ps.map fun | .Param x T => (x, erase T)
    let all (es : List Expr) : List (Id × Ty) := es.flatMap (bindersIn R n Γ)
    match e with
    | .Lambda ps b | .Forall ps b => params ps ++ bindersIn R n (params ps ++ Γ) b
    | .Let x a b =>
      let xT := match tcE R.ctors R.sorts (instL (lamGtU R a)) [] Γ a with
        | some T => [(x, erase T)]
        | none => []
      bindersIn R n Γ a ++ xT ++ bindersIn R n (xT ++ Γ) b
    | .PropAssume a b | .PropImplies a b | .PropEquals a b => all [a, b]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => bindersIn R n Γ a
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es
    | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match operands e with
      | some (_, es) => all es
      | none => []

/-- The lambdas of `e`, `n` deep, with lets around them (`bodySimpG`), with these lets. -/
def guardsIn : Nat → Expr → List (List (Id × Expr) × List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) := es.flatMap (guardsIn n)
    let here := match letsOf e with
      | (d :: ds, .Lambda ps b) => [(d :: ds, ps, b)]
      | _ => []
    here ++ match e with
    | .Lambda _ b | .Forall _ b => guardsIn n b
    | .Let _ a b | .PropAssume a b | .PropImplies a b | .PropEquals a b => all [a, b]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => guardsIn n a
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es
    | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match Inox.Lowered.kids e with
      | some (_, es) => all es
      | none => []

/-- The lambdas of the bodies of the functions of `φ` with the lets that pin the variables that
they capture to the values that the conditions of their places give (`bodySimpG`), with these
lets. -/
def bodyGuards (L : Link) (R : InputRead) : List (List (Id × Expr) × List Param × Expr) :=
  L.φ.flatMap fun (f, _) =>
    let S := L.sig R
    match lookup_fun R.funs (L.fn f), S.funs (L.fn f) (L.θs.lookup f) with
    | .Ok (.FunDef _ tp ps _ _ b), some (_, ks, _) =>
      let S := S.scope (L.θs.lookup f) tp
      guardsIn 1000 (bodySimpG R.funs R.ctors R.sorts R.total S.isPartial S.tab S.tenv R.simps ps ks b)
    | _, _ => []

/-- The lambdas of the bodies of the functions of `φ`, with the types of the instance in place of the
type parameters of the function, with names of their own and the variables of the bodies that they capture, with the types of these: the lowering
of these bodies calls the graphs of these names, at the values of these variables, for the codes of
their closures. -/
def bodyLams (L : Link) (R : InputRead) : List (Id × List Param × Expr × List (Id × Ty)) :=
  let lams := L.φ.flatMap fun (f, _) => match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ tps ps pts _ b) =>
      let σ := Inox.TypeSubst.instS (tps.zip ((L.θs.lookup f).getD []))
      let b := Inox.TypeSubst.esubst σ b
      let Γ := ps.zip (erase_all (Inox.TypeSubst.dsubsts σ pts))
      let Γ := Γ ++ bindersIn R 1000 Γ b
      (lamsIn 1000 b).filterMap fun (ps, b) =>
        let xs := Γ.filter fun (x, _) => occurs_free x (.Lambda ps b)
        if lamClosedIn (xs.map Prod.fst) ps b then some (ps, b, xs) else none
    | _ => []
  let lams := lams.foldl (fun acc (ps, b, xs) =>
    if acc.any fun (ps', b', _) => Inox.Lowered.paramsEq 1000 ps' ps && exprEq 1000 b' b then acc
    else acc ++ [(ps, b, xs)]) []
  lams.zipIdx.map fun ((ps, b, xs), i) => ("lamB$" ++ toString i, ps, b, xs)

/-- The calls in `e`, `n` deep, with their type arguments and their arguments. -/
def callsWith : Nat → Expr → List (Id × List Ty × List Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List (Id × List Ty × List Expr) := es.flatMap (callsWith n)
    match e with
    | .FunctionInvocation f tps es => (f, tps, es) :: all es
    | .Lambda _ b | .Forall _ b => callsWith n b
    | .Let _ a b | .PropAssume a b | .PropImplies a b | .PropEquals a b => all [a, b]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => callsWith n a
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .ADT _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match operands e with
      | some (_, es) => all es
      | none => []

/-- The variables that `e` applies function values to, `n` deep. -/
def appliedTo : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List Id := es.flatMap (appliedTo n)
    match e with
    | .Application f es => es.filterMap (fun | .Variable x => some x | _ => none) ++ all (f :: es)
    | .Lambda _ b | .Forall _ b => appliedTo n b
    | .Let _ a b | .PropAssume a b | .PropImplies a b | .PropEquals a b => all [a, b]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => appliedTo n a
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .ADT _ _ es | .UninterpretedCall _ _ es
    | .FunctionInvocation _ _ es => all es
    | e => match operands e with
      | some (_, es) => all es
      | none => []

/-- The variables that the lambdas of the link may capture, with those of the query that have their
values: the witnesses of `ω` and `ωg`, and the variables of the input of the query, of the
variables `Γt`. -/
def Link.capVars (L : Link) (Γt : List (Id × Ty)) : List (Id × Id) :=
  let caps := L.ω ++ L.ωg
  caps ++ L.ρ.filter fun (x, y) => caps.all (·.1 != x) && Γt.any (·.1 == y)

/-- The type of the lambda of the parameters `ps` and the body `b`, whose captures are variables of
the query, or those that `caps` gives with their types, as it type checks: without refinements in
its result. With `any`, the captures may be of types that the link has no kinds for yet, such as
tuples of functions whose graphs it finds after those of the lambdas. -/
def Link.lamTy [ByResults] (L : Link) (R : InputRead) (r : TermSteps) (ps : List Param) (b : Expr)
    (caps : Option (List (Id × Ty)) := none) (any : Bool := false) : Option Ty :=
  let keys := L.wkeys R ++ L.gkeys R
  let known := L.capVars (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
  let capTy (x : Id) : Ty := match L.ψ.lookup x with
    | none => ((known.lookup x).bind fun y =>
        (keys.lookup y).or (if L.pre y == some x then R.vars.lookup x else none)).getD .IntegerType
    | some g => ((L.appTy R g).filter fun
        | .FunctionType _ _ => true
        | _ => false).getD .IntegerType
  let Ts := param_types ps
  let xs := caps.getD ((known.filter fun (x, _) => occurs_free x (.Lambda ps b)).map
    fun (x, _) => (x, capTy x))
  if !lamClosedIn (xs.map Prod.fst) ps b ||
    xs.any (fun (x, T) => (L.ψ.lookup x).isNone && !(T matches .IntegerType) && !any && !L.capTy R T &&
      !(caps.isSome && L.graphTy R r T)) then none else
  (tcE R.ctors R.sorts (instL (lamGtU R b)) [] ((param_ids ps).zip (erase_all Ts) ++
    xs.map fun (x, T) => (x, erase T)) b).map (.FunctionType Ts ·)

/-- The graphs of their own of the lambdas `lams` named by integers that no function variable of
the input compares (those not in `known`), one for each type without refinements, which only they
apply, with the entries of `lc` that compare these lambdas through them: the lambdas that
`lcCheck` accepts, whose graphs `waCheck` accepts (in `Link.na`, where the link doesn't lower the
arguments or the results). A lambda whose type one of the functions `apps` applies is compared
through it, so that it can be passed where its codes are taken. A lambda comes with the variables that it captures, with their types,
where these are not variables of the query. -/
@[irreducible] def lamCodeGraphs [ByResults] (R : InputRead) (r : TermSteps) (L : Link)
    (apps : List (Id × Ty)) (lams : List (Id × List Param × Expr × Option (List (Id × Ty))))
    (known : List Id) : List (Id × List Param × Expr × Id) × List (Id × Ty) :=
  lams.foldl (fun (acc, wc) (y, ps, b, caps) =>
    if known.contains y || acc.any (·.1 == y) then (acc, wc)
    else match L.lamTy R r ps b caps true with
      | none => (acc, wc)
      | some T => match (apps ++ wc).find? (fun (_, U) => tyEq 100 (erase U) (erase T)) with
        | some (g, _) => (acc ++ [(y, ps, b, g)], wc)
        | none =>
          let g := "lamC$" ++ toString wc.length
          (acc ++ [(y, ps, b, g)], wc ++ [(g, T)])) ([], [])

/-- The types of function values among the parameters of the types `Ts`, and among theirs, `n` deep,
those of the parameters of a type before it, and those of the components of tuples. -/
def argFns : Nat → List Ty → List Ty
  | n + 1, Ts => Ts.flatMap fun
    | .FunctionType As B => argFns n As ++ [erase (.FunctionType As B)]
    | .TupleType Us => argFns n Us
    | .RefinementType _ T _ => argFns n [T]
    | _ => []
  | 0, _ => []

/-- The graphs of their own of the types of the parameters of function values of the functions
of `φ`, at their instances, of the function values that `cg` applies, and of theirs, and of the
types of `qf`, that no graph of `L` applies (`fnTyGraph`), one for each type without refinements. -/
@[irreducible] def paramCodeGraphs (R : InputRead) (L : Link) : List (Id × Ty) :=
  let Ts := (L.φ.flatMap fun (f, _) =>
      match lookup_fun R.funs (L.fn f) with
      | .Ok (.FunDef _ tps _ pts _ _) =>
        argFns 20 (pts.map (Inox.Joined.tyAt (tps.zip ((L.θs.lookup f).getD []))))
      | _ => []) ++ argFns 20 L.qf ++
    (L.cg R).flatMap fun
      | (.FunctionType As _, _) => argFns 20 As
      | _ => []
  Ts.foldl (fun acc T =>
    if (fnTyGraph (L.fg ++ L.cg R ++ L.wgT R) T).isSome || acc.any (fun (_, U) => tyEq 100 U T)
    then acc else acc ++ [("lamP$" ++ toString acc.length, T)]) []

/-- The types of the results of the function values of the type `T` that are function values, those of
their results after them. -/
def resFns : Nat → Ty → List Ty
  | n + 1, .FunctionType _ U => if isFnTy U then U :: resFns n U else []
  | _, _ => []

/-- The types of function values of the components of values of the type `T`, at any nesting of
tuples. -/
def compFns : Nat → Ty → List Ty
  | n + 1, .TupleType Ts => Ts.flatMap fun
    | .FunctionType As B => [.FunctionType As B]
    | T => compFns n T
  | n + 1, .RefinementType _ T _ => compFns n T
  | _, _ => []

/-- The types of function values of the components of the results of the function values of the type
`T`, those of their results after them. -/
def resCompFns : Nat → Ty → List Ty
  | n + 1, .FunctionType _ U => (compFns 20 U).flatMap (fun T => erase T :: resCompFns n T) ++
      if isFnTy U then resCompFns n U else []
  | _, _ => []

/-- The function that applies the codes of the function values of the type `T`: a function of `wa` or
of `ψ` that applies no typed function variables. -/
def Link.codeApp (L : Link) (R : InputRead) (T : Ty) : Option Id :=
  (L.wa.map (·.1) ++ L.ψ.map (·.2)).find? fun g =>
    (L.fnT.lookup g).isNone && (L.appTy R g).any (tyEq 100 · T)

/-- The functions of `ψ` that the query calls with integer results, where `ψr` matches none with
their function values, such as those whose results the query only applies through a function, or
compares. -/
def resOwnFns (r : TermSteps) (L : Link) : List Id :=
  (L.ψ.filter fun (x, g) => (L.ψr.lookup x).isNone && (L.fnT.lookup g).isNone &&
    (freeSigs r).any fun s => s.name == g && (s.ret matches .IntegerType)).map (·.2)

/-- `resOwnFns`, which reads the lists of `StepsOnce` from `O`. -/
def resOwnFnsO (O : StepsOnce) (L : Link) : List Id :=
  (L.ψ.filter fun (x, g) => (L.ψr.lookup x).isNone && (L.fnT.lookup g).isNone &&
    O.free.any fun s => s.name == g && (s.ret matches .IntegerType)).map (·.2)

/-- `resOwnFns`, which reads the lists of `StepsOnce` once. -/
def resOwnFnsOnce (r : TermSteps) (L : Link) : List Id :=
  resOwnFnsO (stepsOnce r) L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem resOwnFns_eq_once : @resOwnFns = @resOwnFnsOnce := rfl

/-- The graphs of their own of the types of the results, in turn function values, of the function
values that the functions of `resOwnFns`, `ψr` and `wa` apply, that no function of `L` applies. -/
def resCodeGraphs (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Ty) :=
  ((resOwnFns r L ++ L.ψr.map (·.2) ++ L.wa.map (·.1)).flatMap fun g =>
      ((L.appTy R g).map (resFns 20)).getD []).foldl (fun acc T =>
    if (fnRes L.fg T).isSome || (L.codeApp R T).isSome || acc.any (tyEq 100 ·.2 T) then acc
    else acc ++ [("res$" ++ toString acc.length, T)]) []

/-- `resCodeGraphs`, which reads the lists of `StepsOnce` from `O`. -/
def resCodeGraphsO (O : StepsOnce) (R : InputRead) (L : Link) : List (Id × Ty) :=
  ((resOwnFnsO O L ++ L.ψr.map (·.2) ++ L.wa.map (·.1)).flatMap fun g =>
      ((L.appTy R g).map (resFns 20)).getD []).foldl (fun acc T =>
    if (fnRes L.fg T).isSome || (L.codeApp R T).isSome || acc.any (tyEq 100 ·.2 T) then acc
    else acc ++ [("res$" ++ toString acc.length, T)]) []

/-- `resCodeGraphs`, which reads the lists of `StepsOnce` once. -/
def resCodeGraphsOnce (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Ty) :=
  resCodeGraphsO (stepsOnce r) R L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem resCodeGraphs_eq_once : @resCodeGraphs = @resCodeGraphsOnce := rfl

/-- The graphs of their own of the types of the components, in turn function values, of the results of
function values, that no function of `cg` applies, one for each type without refinements. -/
@[irreducible] def compCodeGraphs (R : InputRead) (L : Link) : List (Id × Ty) :=
  ((L.ψ.map (·.2) ++ L.ψr.map (·.2) ++ L.gt.map (·.1) ++ L.wa.map (·.1)).flatMap fun g =>
      ((L.appTy R g).map (resCompFns 20)).getD []).foldl (fun acc T =>
    if (fnTyGraph (L.cg R) T).isSome || acc.any (tyEq 100 ·.2 T) then acc
    else acc ++ [("comp$" ++ toString acc.length, T)]) []

/-- The functions that apply the results of the function values of `ψr` and `wa`, and of those of `ψ`
that the query applies by their codes, by their codes (`Link.wr`), and those of the functions of `resOwnFns`. -/
def resCodes (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Id) :=
  (resOwnFns r L ++ L.ψr.map (·.2) ++ L.wa.map (·.1) ++ ((L.ψ.map (·.2)).filter fun g =>
      (L.fnT.lookup g).isNone && ((freeSigs r).any (·.name == g) || L.uk.any (·.2.1 == g)))).filterMap fun g => match L.appTy R g with
    | some (.FunctionType _ U) =>
      if isFnTy U && (fnRes L.fg U).isNone then (L.codeApp R U).map (g, ·) else none
    | _ => none

/-- `resCodes`, which reads the lists of `StepsOnce` from `O`. -/
def resCodesO (O : StepsOnce) (R : InputRead) (L : Link) : List (Id × Id) :=
  (resOwnFnsO O L ++ L.ψr.map (·.2) ++ L.wa.map (·.1) ++ ((L.ψ.map (·.2)).filter fun g =>
      (L.fnT.lookup g).isNone && (O.free.any (·.name == g) || L.uk.any (·.2.1 == g)))).filterMap fun g => match L.appTy R g with
    | some (.FunctionType _ U) =>
      if isFnTy U && (fnRes L.fg U).isNone then (L.codeApp R U).map (g, ·) else none
    | _ => none

/-- `resCodes`, which reads the lists of `StepsOnce` once. -/
def resCodesOnce (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Id) :=
  resCodesO (stepsOnce r) R L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem resCodes_eq_once : @resCodes = @resCodesOnce := rfl

/-- The types of function values that are held in the sets, maps, tuples and datatypes that `T` is
made of, without refinements. -/
partial def heldFns (T : Ty) : List Ty :=
  let held (U : Ty) : List Ty :=
    (match erase U with | .FunctionType As B => [.FunctionType As B] | _ => []) ++ heldFns U
  match T with
  | .RefinementType _ B _ => heldFns B
  | .TupleType Ts | .ADTType _ Ts => Ts.flatMap held
  | .SetType E | .BagType E => held E
  | .MapType A B => held A ++ held B
  | .FunctionType Ts U => (U :: Ts).flatMap heldFns
  | .PiType ps U => (U :: param_types ps).flatMap heldFns
  | .SigmaType ps U => (param_types ps ++ [U]).flatMap held
  | _ => []

/-- The graphs of their own of the types of the function values that are held in the values of the
variables of the input and of the fields of the datatypes of `kf` (`heldFns`), that no graph of `L`
applies, one for each type: the query may pass such a function value without applying it. -/
def heldCodeGraphs (R : InputRead) (L : Link) : List (Id × Ty) :=
  ((R.vars.map (·.2) ++ L.kf.flatMap fun (s, tps) => R.ctors.flatMap fun
      | .Constructor c s' _ => if s' == s then fieldsAt R.ctors R.sorts s tps c else []).flatMap
    heldFns).foldl (fun acc T =>
      if (fnTyGraph (L.fg ++ L.cg R ++ L.wgT R) T).isSome || acc.any (tyEq 100 ·.2 T) then acc
      else acc ++ [("held$" ++ toString acc.length, T)]) []

/-- The graphs of their own of the types of the fields of function values of the sorts of the
input, at the type arguments of the instances that are matched, that no graph of `L` applies, one
for each type without refinements, where the query has the function values of fields as codes. -/
@[irreducible] def fieldOwnGraphs (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Id) :=
  if !r.fns.fields.isEmpty then [] else
  let fs := (L.instIds R).flatMap fun i => R.ctors.flatMap fun
    | .Constructor _ s fs => if s == L.srt i then fs.map (L.fieldKey i <| paramName ·) else []
  (fs.foldl (fun (acc : List (Id × Id × Ty)) f =>
    if (L.ψ.lookup f).isSome || acc.any (·.1 == f) then acc else
    match L.fieldFnTy R f with
    | some T =>
      if !tyEq 100 T (erase T) || (fnTyGraph (L.fg ++ L.cg R ++ L.wgT R) T).isSome then acc else
      match acc.find? (fun (_, _, U) => tyEq 100 U T) with
      | some (_, g, _) => acc ++ [(f, g, T)]
      | none => acc ++ [(f, "app$" ++ f, T)]
    | none => acc) []).map fun (f, g, _) => (f, g)

/-- The functions of `wa` that apply the function values of the types of the fields of the sorts of the
input, at the type arguments of the instances that are matched, that `ψ` doesn't apply: each becomes the
function of the applications of these fields, as those of `ψ` are, and is one of `wa` no more, so that the
fields hold its codes. -/
@[irreducible] def fieldAppGraphs (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Id) :=
  if !r.fns.fields.isEmpty then [] else
  let fs := (L.instIds R).flatMap fun i => R.ctors.flatMap fun
    | .Constructor _ s fs => if s == L.srt i then fs.map (L.fieldKey i <| paramName ·) else []
  fs.foldl (fun acc f =>
    if (L.ψ.lookup f).isSome || acc.any (·.1 == f) then acc else
    match (L.fieldFnTy R f).bind fun T => L.wa.find? fun p => (L.appTy R p.1).any (tyEq 100 T) with
    | some (g, _) =>
      let L' := { L with ψ := L.ψ ++ acc ++ [(f, g)], wa := L.wa.filter (·.1 != g) }
      if appCheck R r L' f g then acc ++ [(f, g)] else acc
    | none => acc) []

/-- The graphs that apply the function values of the fields of the sorts of the input, at the type
arguments of the instances that are matched, of types without refinements that a graph may apply
(`Link.graphTy`), or whose graph no function of the query is, that `ψ` doesn't apply: those of `cg` and
`wg` of the type of the field (`fnTyGraph`). -/
@[irreducible] def fieldCodeGraphs (R : InputRead) (r : TermSteps) (L : Link) : List (Id × Id) :=
  (L.instIds R).foldl (fun acc i => R.ctors.foldl (fun acc c => match c with
    | .Constructor _ s fs => if s != L.srt i then acc else fs.foldl (fun ψf p => match p with
      | .Param f0 _ =>
        let f := L.fieldKey i f0
        if (L.ψ.lookup f).isSome || ψf.any (·.1 == f) then ψf else
        match L.fieldFnTy R f with
        | some (.FunctionType As B) =>
          let T := erase (.FunctionType As B)
          -- `appCheck` compares the type of the field with that of the graph
          let same (U : Ty) : Bool := tyEq 100 (.FunctionType As B) U
          -- the results that are function values themselves are codes that a graph applies
          let codes := L.cg R ++ L.wgT R
          let fnRes := (B matches .FunctionType _ _) &&
            As.all (fun A => L.argC R A || fnArg L.fg A || fnArg (L.cg R) A) &&
            (fnTyGraph L.fg B).isNone && (fnTyGraph codes B).isSome
          if !same T || (fnTyGraph L.fg T).isSome then ψf else
          match fnTyGraph codes T with
          | some g =>
            -- no function of the query applies those of types that it has no values of, such as
            -- function values of parameters of a datatype that it doesn't declare
            if !(L.graphTy R r T || fnRes) && (sigsR r).any (·.name == g) then ψf else
            -- the link lowers no result of a function that the query doesn't call (`Link.na`)
            if !(L.appTy R g).any same || !fnRes &&
              !resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo B B &&
              (sigsR r).any (·.name == g) then ψf else ψf ++ [(f, g)]
          | none => ψf
        | _ => ψf) acc) acc) []

/-- The types of function values among the parameters and the result of the type of function values
`T`, and among theirs, `n` deep. -/
def fnParts1 : Nat → Ty → List Ty
  | n + 1, .FunctionType Ts U =>
    ((U :: Ts).filter (· matches .FunctionType _ _)).flatMap fun T => plainTy T :: fnParts1 n T
  | _, _ => []

/-- `T` is a type of function values of parameters that `ok` accepts or that are of such types,
`n` deep. -/
def graphTy1 (ok : Ty → Bool) : Nat → Ty → Bool
  | n + 1, .FunctionType Ts _ => Ts.all fun T => ok T || graphTy1 ok n T
  | _, _ => false

/-- The function `s` of the query, if it is `g`, is a function that the applications of the
function values of the type `.FunctionType Ts U` call (the reading without the hints for function
values, where the query applies `g`): no dispatcher or function that says where applications
fail, whose parameters are the code of the function value and its arguments, of types whose
values that are the same SMT values are the same up to the equality of the semantics, whose result is of the type of the results of
the function values (`resOk`), and that applies function values of kinds (`funKinds`). The
model gives it the graph of the applications (`appGraph`), as to the functions of `ψ`. -/
def waFree (R : InputRead) (r : TermSteps) (L : Link) (Ts : List Ty) (U : Ty) (g : Id)
    (s : Sig) : Bool :=
  s.name != g || !s.app && !s.fail && L.resTo R r g U s.ret &&
    (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) &&
    (match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (qArgF (dataOf r) (foDatas (dataOf r)))
      | _ => false) &&
    (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) (.FunctionType Ts U)).isSome

/-- `waFree`, which reads the lists of `StepsOnce` from `O`. -/
def waFreeO (O : StepsOnce) (R : InputRead) (L : Link) (Ts : List Ty) (U : Ty) (g : Id)
    (s : Sig) : Bool :=
  s.name != g || !s.app && !s.fail && L.resToO O R g U s.ret &&
    (O.fo).all (foData O.data (O.fo)) &&
    (match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (qArgF O.data (O.fo))
      | _ => false) &&
    (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) (.FunctionType Ts U)).isSome

/-- `waFree`, which reads the lists of `StepsOnce` once. -/
def waFreeOnce (R : InputRead) (r : TermSteps) (L : Link) (Ts : List Ty) (U : Ty) (g : Id)
    (s : Sig) : Bool :=
  waFreeO (stepsOnce r) R L Ts U g s

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem waFree_eq_once : @waFree = @waFreeOnce := rfl

/-- The function `p.1` that the certificate states applies the function values of the type `p.2`
does as the functions of `ψ` do (`appCheck`), of parameters of `Link.graphTy` and of a result that is a
type of the query or of function values whose codes a function applies (`Link.resTo`): it
is a function of the query whose parameters are the code of the function value and its
arguments, and no function that the link names otherwise. Where `Link.na` has it, it is of any type
of function values and no function of the query. Next to quotients the link checks the arguments of each
dispatcher itself (`Inox.Joined.dispArgOk`). -/
def waCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    (if L.na.contains p.1 then (freeSigs r).all (·.name != p.1) else
      (L.quots.isSome || (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      (.IntegerType :: resTys (dataOf r) L.μ L.τs U).any (L.resTo R r p.1 U) &&
      (freeSigs r).all (waFree R r L Ts U p.1)) &&
    L.ψ.all (·.2 != p.1) && L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (L.lm.lookup p.1).isNone && (L.gt.lookup p.1).isNone && (L.fnT.lookup p.1).isNone
  | _ => false

/-- `waCheck`, which reads the lists of `StepsOnce` from `O`. -/
def waCheckO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    (if L.na.contains p.1 then O.free.all (·.name != p.1) else
      (L.quots.isSome || (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      (.IntegerType :: resTys O.data L.μ L.τs U).any (L.resToO O R p.1 U) &&
      O.free.all (waFreeO O R L Ts U p.1)) &&
    L.ψ.all (·.2 != p.1) && L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (L.lm.lookup p.1).isNone && (L.gt.lookup p.1).isNone && (L.fnT.lookup p.1).isNone
  | _ => false

/-- `waCheck`, which reads the lists of `StepsOnce` once. -/
def waCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  waCheckO (stepsOnce r) R r L p

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem waCheck_eq_once : @waCheck = @waCheckOnce := rfl

/-- The graph `p.1` of `gt` applies the function values of the type `p.2`, of parameters of
`argL`, or function values that graphs of `gt` apply, and of a result that `resOk` reads as a type
of the query, or function values that a graph of `gt` applies, unless `Link.na` has it: `fnT` gives
it the number of parameters of the type, and it is no function of Logos and no function that the link names
otherwise, but for the function variables of the type, whose applications it may be too. Next to quotients the
link checks the arguments of each dispatcher itself (`Inox.Joined.dispArgOk`). -/
def gtCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    (L.na.contains p.1 || (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
      Ts.all (fun T => L.argC R T || fnArg L.fg T)) &&
      ((fnRes L.fg U).isSome ||
        (resTys (dataOf r) L.μ L.τs U).any
          (resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U))) &&
    L.fnT.lookup p.1 == some Ts.length &&
    L.ψ.all (fun q => q.2 != p.1 || (L.xTy R q.1).any (tyEq 100 · p.2)) &&
    L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    (freeSigs r).all (·.name != p.1) && (L.lm.lookup p.1).isNone &&
    (L.gt.filter (·.1 == p.1)).length == 1
  | _ => false

/-- `gtCheck`, which reads the lists of `StepsOnce` from `O`. -/
def gtCheckO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  match p.2 with
  | .FunctionType Ts U =>
    let S := L.plainSorts R
    (L.na.contains p.1 || (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
      Ts.all (fun T => L.argC R T || fnArg L.fg T)) &&
      ((fnRes L.fg U).isSome ||
        (resTys O.data L.μ L.τs U).any
          (resOk O.data L.μ L.τ L.τs (L.ds R) R.fo U))) &&
    L.fnT.lookup p.1 == some Ts.length &&
    L.ψ.all (fun q => q.2 != p.1 || (L.xTy R q.1).any (tyEq 100 · p.2)) &&
    L.ψr.all (·.2 != p.1) && L.υ.all (·.2 != p.1) &&
    L.mg.all (fun m => m.h != p.1 && m.c != p.1) && L.cs.all (·.1 != p.1) &&
    L.φ.all (·.2 != p.1) && r.equations.all (fun e => (sigOf e).name != p.1) &&
    O.free.all (·.name != p.1) && (L.lm.lookup p.1).isNone &&
    (L.gt.filter (·.1 == p.1)).length == 1
  | _ => false

/-- `gtCheck`, which reads the lists of `StepsOnce` once. -/
def gtCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Ty) : Bool :=
  gtCheckO (stepsOnce r) R r L p

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem gtCheck_eq_once : @gtCheck = @gtCheckOnce := rfl

/-- The types of the parameters of the uninterpreted functions of refined results, without type
parameters, whose typing symbols guard the refinements (`Link.uguardOf`): those of whose values
Inox doesn't type all. And the types that these results refine, of `parOnly`, whose typing symbols
the refinements are assumed with (`Link.rtypOf`). -/
def InputRead.guardTys (R : InputRead) : List Ty :=
  if R.total then [] else R.unintTys.flatMap fun u => match u with
    | (_, [], .PiType ps U@(.RefinementType _ _ _)) =>
      ((param_types ps).filter fun T => !freeArg R.ctors R.sorts T) ++
        [baseTy U].filter parOnly
    | _ => []

/-- The constructors of the instances of the sorts of the parameters and results of the function
values that the certificate states functions of the query apply, with those of Logos: these may be of
no variable of the input, as those of a lambda that is only passed to a function. -/
def appliedInsts (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) :
    List (Id × List Ty × Id) :=
  (readApps certificate checked R).flatMap fun (g, T) =>
    match T, (freeSigs r).find? (·.name == g) with
    | .FunctionType Ts U, some s =>
      ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).flatMap fun (T, T') =>
        (dataPairs 100 T T').flatMap fun (T, s') => match T with
          | .ADTType s tps@(_ :: _) => ((sortPairs R.ctors (dataOf r) s s').take 1).map
              fun (c, c') => (c, tps, c')
          | _ => []
    | _, _ => []

/-- `e` is what Inox lowers an error to: an assumption that never holds, of some value of the sort that
the type of the error is lowered to. -/
def isFail : Expr → Bool
  | .Assume (.BooleanLiteral false) _ => true
  | _ => false

/-- The conditional whose branches are `a` and `b`, where a branch that only fails (`isFail`) is an
error, which has the type of the other branch: the value that it assumes may have none of the types of
the input that are lowered to its sort. -/
def iteFails (c a b : Expr) : Expr :=
  if isFail a && !isFail b then .IfExpr c .Error b
  else if isFail b && !isFail a then .IfExpr c a .Error else .IfExpr c a b

/-- The expression of the input that the expression `e` of the query may be the lowering of: its
variables are those that the link matches with those of `e`, and the functions that it calls are
those that the link lowers to the functions that `e` calls, at the type arguments of the instance,
where `pre` and `ctx` are those of the link and `fns` gives the function of the input and the type
arguments (`Link.callOf`), `cs` the constructor and `flds` the field (`Link.ctorOf`, `Link.fieldOf`). `lams` gives the lambdas that constants of the
query name, for which there is no variable of the input, and `apps` tells the functions of the query
that apply function values. The literals of bit-vectors are signed if
`sg` holds: the query has the bits only. It is only a candidate, which `capExprB` checks. -/
def unlink (sg : Bool) (pre : Id → Option Id) (ctx : Id → Option (Expr × LK))
    (fns cs : Id → Option (Id × List Ty)) (flds : Id → Option Id)
    (lams : Id → Option Expr) (apps : Id → Bool) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let re := unlink sg pre ctx fns cs flds lams apps n
    let var (y : Id) : Expr := match pre y with
      | some x => .Variable x
      | none => (lams y).getD (.Variable y)
    match e with
    | .Variable y => var y
    | .BVUnsignedToSigned (.Variable y) => match (pre y).bind ctx with
      | some (.BVUnsignedToSigned _, _) | some (_, .sbv _) => var y
      | _ => .BVUnsignedToSigned (var y)
    | .Tuple es => .Tuple (es.map re)
    | .TupleSelect a i => .TupleSelect (re a) i
    | .Plus a b => .Plus (re a) (re b)
    | .Minus a b => .Minus (re a) (re b)
    | .Times a b => .Times (re a) (re b)
    | .UMinus a => .UMinus (re a)
    | .LessThan a b => .LessThan (re a) (re b)
    | .GreaterThan a b => .GreaterThan (re a) (re b)
    | .LessEquals a b => .LessEquals (re a) (re b)
    | .GreaterEquals a b => .GreaterEquals (re a) (re b)
    | .Equals a b => .Equals (re a) (re b)
    | .Not a => .Not (re a)
    | .And es => .And (es.map re)
    | .Or es => .Or (es.map re)
    | .IfExpr c a b => iteFails (re c) (re a) (re b)
    | .BVLiteral s w x => .BVLiteral (s || sg) w x
    | .StringConcat a b => .StringConcat (re a) (re b)
    | .StringLength a => .StringLength (re a)
    | .SubString a b c => .SubString (re a) (re b) (re c)
    | .SetAdd s a => .SetAdd (re s) (re a)
    | .FiniteSet es T => .FiniteSet (es.map re) T
    | .ElementOfSet a s => .ElementOfSet (re a) (re s)
    | .SubsetOf a b => .SubsetOf (re a) (re b)
    | .SetUnion a b => .SetUnion (re a) (re b)
    | .SetIntersection a b => .SetIntersection (re a) (re b)
    | .SetDifference a b => .SetDifference (re a) (re b)
    | .FiniteMap [] d A B => .FiniteMap [] (re d) A B
    | .MapApply m k => .MapApply (re m) (re k)
    | .MapUpdated m k v => .MapUpdated (re m) (re k) (re v)
    | .FunctionInvocation g _ es =>
      match fns g with
      | some (f, θ) => .FunctionInvocation f θ (es.map re)
      | none => match es with
        | [] => (lams g).getD e
        | a :: as => if apps g then .Application (re a) (as.map re) else e
    | .Application f es => .Application (re f) (es.map re)
    | .Assume a b => .Assume (re a) (re b)
    | .ADT c _ es => match cs c with
      | some (c0, θ) => .ADT c0 θ (es.map re)
      | none => e
    | .IsConstructor a c => .IsConstructor (re a) (((cs c).map Prod.fst).getD c)
    | .ADTSelector a f => .ADTSelector (re a) ((flds f).getD f)
    | e => e

/-- The function of the input that is lowered to the function `g` of the query, with the type
arguments of its instance. -/
def Link.callOf (L : Link) (g : Id) : Option (Id × List Ty) :=
  (L.φ.find? (·.2 == g)).map fun (h, _) => (L.fn h, (L.θs.lookup h).getD [])

/-- The constructor of the input that is lowered to the constructor `c` of the query, with the type
arguments of its instance. -/
def Link.ctorOf (R : InputRead) (L : Link) (c : Id) : Option (Id × List Ty) :=
  (L.κ.find? (·.2 == c)).map fun ((c0, i), _) => (c0, L.instTargs R i)

/-- The field of the input that is lowered to the field `f` of the query. -/
def Link.fieldOf (L : Link) (f : Id) : Option Id :=
  (L.σ.find? (·.2 == f)).map (·.1.2)

/-- The lambda that the constant `c` of the query names, where its applications are those of the body of
an equation of `eqs`, those of the certificate (`lamEqs`): the solver builds functions of its own to
tell the lambdas of the input apart, which are none of its lambdas. Its body is what the body of the
equation may be the lowering of (`unlink`), with those of the constants that it names, `n` deep, and
`apps` gives the types of the function values that functions of the query apply. -/
def solverLam (R : InputRead) (eqs : List Equation) (L : Link) (apps : List (Id × Ty)) :
    Nat → Id → Option (List Param × Expr)
  | 0, _ => none
  | n + 1, c => do
    let e ← eqs.find? fun e => (sigOf e).params.head?.any (·.1 == c)
    let (_, C) ← (sigOf e).params.head?
    let xs := (sigOf e).params.tail.map Prod.fst
    match (match C with
      | .FunctionType _ _ => some (unTyμ L.μ C)
      | _ => apps.lookup (sigOf e).name) with
    | some (.FunctionType Ts _) =>
      if Ts.length != xs.length then none else
      let b := unlink false L.pre (L.ctx R) L.callOf (L.ctorOf R) L.fieldOf
        (fun y => (solverLam R eqs L apps n y).map fun (ps, b) => .Lambda ps b)
        (apps.lookup · |>.isSome) 1000 (Inox.Bridge.bodyOf e)
      some ((xs.zip Ts).map fun (x, T) => .Param x T, b)
    | _ => none

/-- The fields of function values of the datatypes that the link matches (`Link.fieldKey`), with their
types. -/
def fnFieldsOf (L : Link) (R : InputRead) : List (Id × Ty) :=
  ((L.instIds R).filter fun i => L.μ.any fun
    | (.ADTType s Us, _) | (.RefinementType _ (.ADTType s Us) _, _) => L.nm s Us == i
    | _ => false).flatMap fun i => R.ctors.flatMap fun
    | .Constructor _ s fs => if s != L.srt i then [] else fs.filterMap fun
      | .Param f T => if isFnTy (L.instArrow R i T) then
          some (L.fieldKey i f, fnFieldTy (L.instArrow R i T)) else none

/-- The expression `e` of the query without the premises that are calls of one argument, as the typings of the variables of the
quantifiers that the solver negates, `n` deep. -/
def dropPremises : Nat → Expr → Expr
  | n + 1, .Implies (.FunctionInvocation _ _ [_]) b | n + 1, .Implies (.IfExpr _ _ _) b => dropPremises n b
  | n + 1, .Implies a b => .Implies a (dropPremises n b)
  | n + 1, .Not a => .Not (dropPremises n a)
  | n + 1, .And es => .And (es.map (dropPremises n))
  | n + 1, .Or es => .Or (es.map (dropPremises n))
  | n + 1, .Assume p b => .Assume p (dropPremises n b)
  | _, e => e

/-- The constants of the query that `pairs` matches with lambdas of the input where the query has the typings of variables of
the input as premises (`dropPremises`): of those of the quantifiers that its constraints negate. -/
def guardedLams (R : InputRead) (r : TermSteps) : List (Id × List Param × Expr) :=
  let Rf := R.final.filter fun q => !trueFirst q && (failOf q).isNone
  let Qc := ofConstraints Rf.length ((queryOf r.tuples (Inox.Bridge.appIds r) r.query).filter (!trueFirst ·))
  (Rf.zip Qc).flatMap fun (q, q') => (pairs 1000 q (dropPremises 100 q')).lams

/-- The expression of the input that the term `u` of the query may have the value of (`unlink`), where the constants that
`ds` defines and that the link relates to no variable stand for their definitions, `n` deep. -/
def termExpr (R : InputRead) (L : Link) (tups : List SmtEval.native_String)
    (ds : List (SmtEval.native_String × Eo.Term × Eo.Term)) (n : Nat) (u : Smtm.SmtTerm) : Expr :=
  let e := n.fold (init := Inox.Bridge.backG tups {} [] u) fun _ _ e =>
    match (fvE e).eraseDups.filterMap fun z => if (L.pre z).isSome then none else
        (ds.lookup (nm z)).map fun d => (z, Inox.Bridge.backG tups {} [] (__eo_to_smt d.2)) with
    | [] => e
    | σ => (substExE σ e).getD e
  unlink false L.pre (L.ctx R) L.callOf (L.ctorOf R) L.fieldOf (fun _ => none) (fun _ => false) 1000 e

/-- The lambdas of `lifted`, of the bodies of functions, at the values that they capture where the certificate defines
constants as the calls of the functions that lift them: with these constants, and with the expressions of the values
(`termExpr`) in the places of the variables that they capture. -/
def liftedAt (R : InputRead) (r : TermSteps) (L : Link) (lifted : List Lifted) : List (Id × List Param × Expr) :=
  if lifted.isEmpty then [] else
  let tups := ((dataOf r).filter (·.tuple)).map fun d => nm d.name
  let defs := namedDefs r
  r.fresh.filterMap fun
    | .define k rhs => do
      let (y, _) ← asConst (__eo_to_smt k)
      let us ← callArgs rhs
      let f ← headOf (__eo_to_smt rhs)
      let (_, ds, ps, b, xs) ← lifted.find? fun l => nm l.1 == f
      if us.length != xs.length then failure
      let b ← substExE ((xs.zip us).map fun ((x, _), u) => (x, termExpr R L tups defs 20 (__eo_to_smt u))) (letsE ds b)
      some (idOf y, ps, b)
    | _ => none

/-- The link that the checks are of: that of the certificate's lowering witness where it has
one, and the one that `pairs` finds otherwise, with the witnesses of the parameters of quantifiers
that the certificate gives (`readWitnesses`) in place of those that `pairs` finds. Any link will do for the theorem
(`no_input_solution_rules`): a wrong one makes the checks fail. With `bodyL`, the lambdas of the
bodies of the functions have names of their own (`bodyLams`), and with `rich` the types of
`richQTys` have the kinds of their fields. `own` names variables of the query of variables of the input that
the certificate names none for. -/
def Link.chooseWith [ByResults] (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps)
    (bodyL : Bool) (rich : Bool := false) (own : List (Id × Id) := []) (bare : Bool := false) : Link :=
  -- the witnesses of the parameters of quantifiers that the certificate gives, before those that
  -- `pairs` finds
  -- the lists that the checks read of the certificate, read once
  let O := stepsOnce r
  let eqsL := lamEqsO O r
  let T := readWitnesses certificate checked
  -- the bodies of the functions are matched after the steps of their simplifications, if these hold
  -- without the kinds of the parameters
  let simp : List Id → Expr → Expr := fun ps b =>
    bodySimp R.funs R.ctors R.sorts R.total (!R.total) ⟨fun _ _ => none, fun _ => [], fun _ => none, fun _ => none⟩ [] R.simps ps [] b
  let F := Link.found R r simp
  let F : Names := { F with lams := F.lams ++ (guardedLams R r).filter fun (c, _) => F.lams.all (·.1 != c) }
  -- (a parameter of a quantifier that the input has a variable for the counterexample of has no witness)
  let failed (p : Id × Id) : Bool := own.any (·.1 == failName p.1)
  let T := own ++ T.filter (!failed ·)
  let F : Names := { F with vars := T ++ F.vars.filter fun p => T.all (·.1 != p.1) && !failed p, rich }
  let F := { F with cinsts := F.cinsts ++ appliedInsts certificate checked R r }
  -- the functions that the certificate states apply the function values of a type and that no
  -- variable of the input is applied by, as where only the arguments of a witness are of the type:
  -- the types of datatypes and the wrappers of type parameters that the values of this type have are
  -- those of a variable that this function applies
  let apps : List (Id × Ty) := (readApps certificate checked R).filter fun (g, _) =>
    F.apps.all (·.2 != g) && O.free.any (·.name == g)
  let apps : List (Id × Id × Ty) := apps.map fun (g, T) => ("app@" ++ g, g, T)
  let R' : InputRead := { R with vars := R.vars ++ apps.map fun (x, _, T) => (x, T) }
  let F' : Names := { F with apps := F.apps ++ apps.map fun (x, g, _) => (x, g) }
  -- the instances of the functions with type parameters that the certificate states, after those that
  -- the calls are matched at
  let I := readInsts certificate checked R
  let F' : Names := { F' with finsts := F'.finsts ++ I }
  let withInsts (fs : List (Id × Id)) : List (Id × Id) :=
    fs ++ (I.map fun (f, _, g) => (f, g)).filter fun p => fs.all (·.2 != p.2)
  let L : Link := match readLowering certificate checked with
    | some W => Link.pruneO O R r (Link.ofWitness R' r { W with funs := withInsts W.funs, vars := W.vars.filter (!failed ·) } F' bare)
    | none => Link.ofNames R' r F' bare
  let L : Link := { L with ψ := L.ψ.filter fun (x, _) => apps.all (·.1 != x) }
  -- a function value isn't applied by the function that the certificate states applies those of another
  -- type, but by the one that it states applies those of its type, if any: the matching pairs `(f 0)` with an
  -- application of the lambda `g ↦ g(0)` to `f`, which the solver makes of it
  let stated := readApps certificate checked R
  let L : Link := { L with ψ := L.ψ.filterMap fun (x, g) => match stated.lookup g, L.xTy R x with
    | some T, some U =>
      if tyEq 100 (erase T) (erase U) then some (x, g) else
        (stated.find? fun p => tyEq 100 (erase p.2) (erase U)).map fun p => (x, p.1)
    | _, _ => some (x, g) }
  -- the instances of the functions with type parameters that the lowering lowers them at, also those
  -- that no call of the query is matched at, as only bodies call them
  let L : Link := { L with θs := L.θs ++ (funInsts R (R.funs.length + 1) []).filter fun ((f, _) : Id × List Ty) =>
    L.θs.isEmpty || (L.θs.lookup f).isNone && L.φ.any (·.1 == f) }
  -- the functions that the bodies of those that only the certificate's witness matches lift lambdas to
  let F : Names := if L.φ.all fun (f, g) => F.funs.contains (L.fn f, g) then F else
    let N := funPairs R (r.equations.map funOf) simp (R.funs.length + 1)
      { funs := L.φ.map fun (f, g) => (L.fn f, g),
        finsts := L.φ.map fun (f, g) => (L.fn f, (L.θs.lookup f).getD [], g) }
    { F with lfs := F.lfs ++ N.lfs.filter fun (c, _) => F.lfs.all (·.1 != c) }
  -- the free functions that Logos reads the constant arrays with
  let cs := O.free.filterMap fun s =>
    if (constFunNames checked).contains s.name then
      match s.params.map Prod.snd, s.ret with
      | [V], .MapType K _ => some (s.name, K, V)
      | _, _ => none
    else none
  -- the free functions that Logos reads the operations on floating-point numbers with
  let fps := O.free.filterMap fun s =>
    (((fpFunNames checked).lookup s.name).bind (fpFnOf · s.params.length)).map (s.name, ·)
  -- the types of the datatypes of the variables of the query that witness parameters of sorts
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) O.sigs r.query
  let μw := (L.wkeys R).filterMap fun (y, T) => match T, Γt.lookup y with
    | .ADTType s tps, some (.ADTType s' []) =>
      if L.μ.any (fun (U, _) => tyEq 100 U T || tyEq 100 U (richTy T)) then none
      else some (.ADTType s tps, s')
    | _, _ => none
  -- the witnesses of parameters that are not variables of the query, as where the query leaves
  -- out the negated quantifier, are left out
  let gone := (L.wkeys R).filter fun (y, _) => !Γt.any (·.1 == y)
  let ω := L.ω.filter fun (_, y) => !gone.any (·.1 == y)
  -- and the parameters of the bodies of the functions whose calls are negated
  let ω := ω ++ negWits R ω
  -- the integer witnesses that the query leaves out, which lambdas may capture
  let ωg := L.ω.filter fun (_, y) => gone.any fun (y', T) => y' == y && T matches .IntegerType
  -- the function variables whose applications call a function of Logos that applies typed
  -- function values (the reading with the hints) call the graph of their variable of the query
  let ψ := L.ψ.map fun (x, g) =>
    if O.free.any (fun s => s.name == g && s.app) then
      match L.ρ.lookup x with
      | some y => (x, fnGraph y)
      | none => (x, g)
    else (x, g)
  -- the function variables that the query passes or compares as codes but doesn't apply are applied
  -- through the graph of another function variable of their type that it has as a code, if there is
  -- one, and otherwise through graphs of their own, which no function of the query is, one for each
  -- type, so that codes that the query compares are of one graph and the parameters of their types
  -- take their codes (`cg`). Where the certificate states the function that applies the function values of their
  -- type, or the query applies a field of the type, this is the graph: lambdas may pass the variable on to
  -- where the function is of others
  let coded := L.ρ.filter fun (_, y) => Γt.lookup y matches some .IntegerType
  let graphAt (T : Ty) : Option Id :=
    let same := coded.filter fun (x, _) => (R.vars.lookup x).any (tyEq 100 T)
    (same.findSome? fun (x, _) => ψ.lookup x) <|>
      (stated.find? fun (g, U) => tyEq 100 (erase U) (erase T) && O.free.any (·.name == g)).map (·.1) <|>
      -- but one that applies the function values of a variable of another type, which the query has as integers too
      (ψ.find? fun (f, g) => ((L.fieldFnTy R f).any fun U => tyEq 100 (erase U) (erase T)) &&
        !ψ.any fun (x, g') => g' == g &&
          (R.vars.lookup x).any fun U => !tyEq 100 (erase U) (erase T)).map (·.2) <|>
      same.head?.map fun (x, _) => "app$" ++ x
  let ψ := ψ ++ L.ρ.filterMap fun (x, y) =>
    if ψ.any (·.1 == x) then none else
    match R.vars.lookup x, Γt.lookup y with
    | some T, some .IntegerType => if isFunArrow T then (graphAt T).map (x, ·) else none
    -- those that the query has as function values are applied through the graphs of their
    -- variables, also where it only passes or compares them
    | some T, some (.FunctionType _ _) =>
      if isFunArrow T then some (x, fnGraph y) else none
    | _, _ => none
  -- so are the fields of function values that the query doesn't apply, where only lambdas do. The query
  -- has function values as integers whatever their types are, so that a function of the sorts of the
  -- field that applies the function values of a variable of another type is none of the field
  let ψ := ψ.filter fun (f, g) => (L.fieldFnTy R f).all fun T => !ψ.any fun (x, g') =>
    g' == g && (R.vars.lookup x).any fun U => !tyEq 100 (erase U) (erase T)
  let ψ := (fnFieldsOf L R).foldl (fun (ψ : List (Id × Id)) (f, T) =>
    if ψ.any (·.1 == f) then ψ else
    match ψ.find? fun (x, _) => (coded.any (·.1 == x) || (L.fieldFnTy R x).isSome) &&
        (L.xTy R x).any fun U => tyEq 100 (erase U) (erase T) with
    | some (_, g) => ψ ++ [(f, g)]
    -- the query may apply such a field only where it checks the type of its results
    | none => match stated.find? fun (g, U) => tyEq 100 (erase U) (erase T) && O.free.any (·.name == g) with
      | some (g, _) => ψ ++ [(f, g)]
      | none => ψ ++ [(f, "app$" ++ f)]) ψ
  -- a parameter of a quantifier that a variable of the query witnesses is no function variable of
  -- the input, even where the matching pairs its applications with those of the function that
  -- applies its witness: that function applies the code of the witness (`wa`)
  let ψ := ψ.filter fun (x, _) => R.vars.any (·.1 == x) || !ω.any (·.1 == x)
  -- an uninterpreted function of the input that the link doesn't match with the code of its
  -- interpretation (`υ`) has no dispatcher, as no call of it is lowered: so where that code is the
  -- value of the variable that the function is read as at the type parameters of the input
  let ψ := ψ.filter fun (x, _) => R.vars.any (·.1 == x) || L.υ.any (·.1 == x) || R.unintTys.all (·.1 != x)
  -- the results of a function value that are applied as the function values of a variable are, as
  -- in `p = v(2)`, are of the function of that variable (`resCodes`)
  let ψr := L.ψr.filter fun (x, g) => (R.vars.any (·.1 == x) || !ω.any (·.1 == x)) &&
    !ψ.any (·.2 == g)
  let L := { L with ψ, ψr }
  -- the lambdas of the bodies of lambdas that the query names (`innerLams`), and
  -- the functions that the solver builds itself, which the query names as lambdas (`solverLam`)
  let named (y : Id) : Bool := Γt.any (·.1 == y) && (L.pre y).isNone
  let F : Names := { F with lams := innerLams eqsL named 100 F.lams }
  let made := if r.lambdas.isEmpty then [] else
    let apps := readApps certificate checked R
    let eqs := eqsL
    Γt.filterMap fun (y, _) => if (L.pre y).isSome || F.lams.any (·.1 == y) then none else
      (solverLam R eqs L apps 100 y).bind fun (ps, b) => if (L.lamTy R r ps b).isSome then some (y, ps, b) else none
  let F : Names := { F with lams := innerLams eqsL named 100 (F.lams ++ made) }
  -- and those of the operations of their bodies that the certificate has no equation of
  let ops := if r.lambdas.isEmpty then [] else
    (unstatedOps eqsL named (readApps certificate checked R) F.lams).filter fun (_, ps, b) => (L.lamTy R r ps b none true).isSome
  -- where the oracle admits only closures of lambdas that are encodings, the lambdas are those before the
  -- simplification, as the bodies of their applications are checked with its steps
  let F : Names := { F with lams := (F.lams ++ ops).map fun (y, ps, b) => (y, ps, beforeSimps R ps b) }
  -- the lambdas that the query names by integers (the codes of their closures), and the
  -- function variables that the query has as integers and doesn't apply, which are compared
  -- with them through the graphs of their variables of the query
  -- (a variable of the query that is one of the input names no lambda: the steps of the
  -- simplification make `h` of `x ↦ h(x)`)
  let lamsC := F.lams.filter fun (y, _, _) => (Γt.lookup y matches some .IntegerType) && (L.pre y).isNone
  let lamsF := F.lams.filter fun (y, _, _) => !(Γt.lookup y matches some .IntegerType)
  -- the lambdas of the bodies of functions that the certificate lifts to functions of Logos of the
  -- parameters that they capture, with these parameters and their types, and with the lets around
  -- them at the front of their bodies
  let paramOf (y : Id) : Option (Id × Ty) := L.φ.findSome? fun (f, g) =>
    match lookup_fun R.funs (L.fn f), r.equations.find? fun e => (sigOf e).name == g with
    -- at the instance of the function, where it has type parameters
    | .Ok (.FunDef _ tps ps pts _ _), some e =>
      let θ := tps.zip ((L.θs.lookup f).getD [])
      (((sigOf e).params.map Prod.fst).zip (ps.zip (pts.map fun T => erase (esubst (fun a => θ.lookup a) T)))).lookup y
    | _, _ => none
  -- those of the quantifiers of the constraints capture parameters of these, and variables of the input
  let bound := (R.final.flatMap (qParams 1000)).map fun (x, T) => (x, erase T)
  let ofQuery (y : Id) : Option (Id × Ty) :=
    (((F.vars ++ L.ρ).filterMap fun (x, y') => if y' == y then some x else none) ++ [y]).findSome? fun x =>
      ((bound.lookup x).or (if L.ρ.lookup x == some y then R.vars.lookup x else none)).map (x, ·)
  -- and, with those of their bodies, the variables of these that they capture (`nestedLams`)
  let lifts (fs : List (Id × List (Id × Expr) × List Param × Expr × List Id)) (ls : List Lifted) : List Lifted :=
    nestedLams R r O.sigs L 100 (fs.foldl (fun acc (c, ds, ps, b, ys) =>
      if acc.any (·.1 == c) then acc
      else match ys.mapM fun y => (paramOf y).or (ofQuery y) with
        | some xs => acc ++ [(c, ds, ps, b, xs)]
        | none => acc) ls)
  -- those that a constraint of a lambda of the solver names, at values of its variables, come after those of the bodies
  -- of the lambdas and of the functions of the input (`atCaptures`)
  let lifted := lifts F.lfs (queryLifted R r L F.lams)
  let lifted := match madeLifts R r with
    | [] => lifted
    | ms => lifts ms lifted
  let lifted := lifted.filter fun (c, _) => O.free.any fun s =>
    s.name == c && !s.app && !s.fail && (s.ret matches .IntegerType)
  -- a lambda of the body of a function that captures variables that its lifted function doesn't
  -- take is under the lets that pin these variables (`bodySimpG`)
  let guards := bodyGuards L R
  let lifted := lifted.map fun (c, ds, ps, b, xs) =>
    if !ds.isEmpty then (c, ds, ps, b, xs) else
    match guards.find? fun (ds', ps', b') => Inox.Lowered.paramsEq 1000 ps' ps && exprEq 1000 b' b &&
        ds'.all fun d => !xs.any (·.1 == d.1) with
    | some (ds', _, _) => (c, ds', ps, b, xs)
    | none => (c, ds, ps, b, xs)
  -- the solver's lambdas for the operations of these lambdas that the certificate has no equation of are the query's
  -- own, at what the lambdas capture where it names them
  let lamsC := if r.lambdas.isEmpty then lamsC else
    lamsC ++ (unstatedOps eqsL named (readApps certificate checked R) (F.lams ++ liftedAt R r L lifted)).filter
      fun (y, ps, b) => (Γt.lookup y matches some .IntegerType) && !lamsC.any (·.1 == y) &&
        (fvE b).all (fun x => (param_ids ps).contains x || R.vars.any (·.1 == x)) && (L.lamTy R r ps b none true).isSome
  let lifted := atInstances R r L lifted
  let lamsL : List (Id × List Param × Expr × List (Id × Ty)) := lifted.map fun (c, ds, ps, b, xs) =>
    (c, ps, letsE ds b, xs)
  let ψc := if lamsC.isEmpty && lamsL.isEmpty then [] else R.vars.filterMap fun (x, T) =>
    if isFunArrow T && (L.ψ.lookup x).isNone then
      (L.ρ.lookup x).bind fun y =>
        if Γt.lookup y matches some .IntegerType then some (x, fnGraph y) else none
    else none
  let L : Link := { L with ψ := L.ψ ++ ψc }
  -- the graphs of the applications of typed function variables, which are no functions of Logos,
  -- of variables that the query has as function values (a variable that the query has as a code
  -- is applied through its dispatcher, even where the query doesn't apply it)
  -- (the fields of function values, which no typed function variable is, are left out)
  let fnT : List (Id × Nat) := L.ψ.eraseDups.filterMap fun (x, h) =>
    if O.sigs.any (·.name == h) || !R.vars.any (·.1 == x) ||
      (L.ρ.lookup x).any (fun y => (Γt.lookup y).any (!· matches .FunctionType _ _)) then none
    else match L.xTy R x with
      | some (.FunctionType Ts _) => some (h, Ts.length)
      | _ => none
  -- the closed lambdas that variables of the query name, applied through the graphs of their
  -- variables
  -- the graphs of the types of function values of parameters of typed function variables, of the
  -- lambdas and of the parameters of functions, one for each type without refinements, which apply all their function values;
  -- the variables read as codes pass their function values as codes
  -- the type of a lambda, which is that of the variable that names it, where it type checks with
  -- its captures as they are known here
  let lamTys : List (Id × Ty) := lamsF.filterMap fun (y, ps, b) =>
    ((L.lamTy R r ps b).or ((Γt.lookup y).map (unTyμ L.μ))).map (y, ·)
  let gTys : List Ty := (L.ψ.flatMap fun (x, g) =>
      if (fnT.lookup g).isNone then [] else ((L.xTy R x).map (fnParts1 20)).getD []) ++
    (lamTys.map (·.2) ++
    -- and of the parameters of the functions that the equations of the query define
    ((sigsOf r.equations).flatMap (·.params.map fun p => unTyμ L.μ p.2)).filter
      (graphTy1 (L.argC R) 20)).flatMap fun T => T :: fnParts1 20 T
  let gTys := gTys.foldl (fun acc T =>
    if acc.any (fun U => tyEq 100 (erase U) (erase T)) then acc else acc ++ [T]) []
  let gt : List (Id × Ty) := gTys.zipIdx.map fun (T, i) => ("fnT$" ++ toString i, T)
  let fg := gt.map fun (h, T) => (erase T, h)
  -- the typed function variables of one type are applied through one graph, that of the type where
  -- there is one, so that they may be passed where the function values of the type are taken, and
  -- those that are equal have equal function values
  let fnT0 := fnT
  let L : Link := { L with
    ψ := L.ψ.map fun (x, h) => (x, if (fnT0.lookup h).isNone then h else match L.xTy R x with
      | none => h
      | some T => match gt.find? (tyEq 100 ·.2 T) with
        | some (h', _) => h'
        | none => ((L.ψ.find? fun (x', h') => (fnT0.lookup h').isSome &&
            (L.xTy R x').any (tyEq 100 · T)).map (·.2)).getD h),
    -- the results of typed function variables that are function values are applied through the
    -- graph of their type
    ψr := L.ψr.filter fun (x, _) => !((L.ψ.lookup x).any fun h => (fnT0.lookup h).isSome) }
  let fnT := fnT.filter (fun (h, _) => L.ψ.any (·.2 == h)) ++ gt.filterMap fun (h, T) => match T with
    | .FunctionType Ts _ => some (h, Ts.length)
    | _ => none
  -- the closures of a lambda are applied through the graph of a typed function variable of its
  -- type, where there is one, so that their function values are equal where they are
  -- extensionally
  let fnVarGraph (y : Id) : Option Id := (lamTys.lookup y).bind fun T =>
    (L.ψ.find? fun (x, g) => (fnT.lookup g).isSome &&
      (L.xTy R x).any fun U => tyEq 100 (erase U) (erase T)).map (·.2)
  let lm := lamsF.foldl (fun acc (y, ps, b) =>
    if L.lm.any (·.1 == y) || acc.any (·.1 == y) then acc
    else acc ++ [(y, ps, b, (fnVarGraph y).getD
      (((lamTys.lookup y).bind (fnTyGraph fg)).getD (fnGraph y)))]) []
  -- the functions that the certificate states apply function values, which nothing else owns: not those
  -- that functions that merge maps constrain, which the graph answers with the merge
  let mhs := (mergesOf r).map (·.h)
  let wa := (readApps certificate checked R).filter fun (g, _) => !mhs.contains g &&
    L.ψ.all (·.2 != g) && L.ψr.all (·.2 != g) && gt.all (·.1 != g) &&
    O.free.all (fun s => s.name != g || !s.app && !s.fail)
  -- nor those that the query doesn't have, as where every application is gone, of a type whose
  -- function values a graph of `ψ` applies: function values of one type are codes of one graph
  let wa := wa.filter fun (g, T) => O.free.any (·.name == g) || !L.ψ.any fun (x, h) =>
    (fnT.lookup h).isNone && (L.xTy R x).any fun U => tyEq 100 (erase U) (erase T)
  -- those that apply the function values of fields are functions of the applications of the fields
  let ψa := fieldAppGraphs R r { L with ω, ωg, fnT, gt, wa }
  let wa := wa.filter fun (g, _) => ψa.all (·.2 != g)
  let L : Link := { L with ψ := L.ψ ++ ψa }
  -- the fields of function values of types that nothing applies are applied through graphs of
  -- their own, which no function of the query is, so that their values are codes
  let own := (fieldOwnGraphs R r { L with ω, ωg, fnT, gt, wa }).filter fun (x, g) =>
    appCheckO O R r { L with ω, ωg, fnT, gt, wa, ψ := L.ψ ++ [(x, g)] } x g
  let L : Link := { L with ψ := L.ψ ++ own }
  -- the lambdas that capture parameters of false quantifiers, which the call of their variable
  -- takes the witnesses of
  -- the lambdas named by integers are compared through the graph of a function variable of
  -- their parameters' types that the query has as integers, or, where the input has none, as
  -- where the lambda is only passed to a function, through a function that the certificate
  -- states applies function values of their parameters' types
  -- the functions that apply the function values of parameters as those of `ps` by their codes,
  -- those that apply the results of function variables (`ψr`) too, which the lambdas that are such
  -- results are compared through
  let appsOf (ps : List Param) : List (Id × Ty) :=
    ((L.ψ.filterMap fun (x, g) => if (fnT.lookup g).isSome then none else (L.xTy R x).map (g, ·)) ++
      wa ++ L.ψr.filterMap fun (x, g) => ((L.xTy R x).bind resTyOf).map (g, ·)).filter fun (_, U) =>
        tysEqB (erase_all (param_types ps)) (erase_all (fnParamTys U))
  -- where the certificate has the body of the lambda, it has the function that applies it
  let eqApp (y : Id) (ps : List Param) : Option Id := r.lambdas.findSome? fun e =>
    if (sigOf e).params.head?.any (·.1 == y) then
      ((appsOf ps).find? (·.1 == (sigOf e).name)).map (·.1) else none
  -- the function that applies the function values of the type of a lambda, where its type is known:
  -- others may apply function values of the same parameters and of other results
  let appsR : List (Id × Ty) := L.ψr.filterMap fun (x, g) => ((L.xTy R x).bind resTyOf).map fun U => (g, U)
  let resApp (ps : List Param) (b : Expr) : Option Id :=
    let cs : List (Id × Ty) := appsOf ps ++ appsR
    ({ L with ω, ωg, fnT, gt, wa }.lamTy R r ps b none true).bind fun T =>
      (cs.find? fun (p : Id × Ty) => tyEq 100 (erase p.2) (erase T)).map fun (p : Id × Ty) => p.1
  let lc := lamsC.foldl (fun acc (y, ps, b) =>
    if L.lc.any (·.1 == y) || acc.any (·.1 == y) then acc
    else if let some g := (eqApp y ps).or (resApp ps b) then acc ++ [(y, ps, b, g)]
    else
    -- those of the type of the lambda, where the types of what it captures give one
    let T := ({ L with ω, ωg, fnT, gt } : Link).lamTy R r ps b none true
    let ofTy (U : Ty) : Bool := tysEqB (erase_all (param_types ps)) (erase_all (fnParamTys U)) &&
      T.all fun T => tyEq 100 (erase T) (erase U)
    match L.ψ.find? (fun (x, g) => (fnT.lookup g).isNone && (L.xTy R x).any ofTy) with
      | some (_, g) => acc ++ [(y, ps, b, g)]
      | none => match wa.find? (fun (_, U) => ofTy U) with
        | some (g, _) => acc ++ [(y, ps, b, g)]
        | none => match L.ψr.find? (fun (x, _) => ((L.xTy R x).bind resTyOf).any ofTy) with
          | some (_, g) => acc ++ [(y, ps, b, g)]
          | none => acc) []
  -- the lambdas that the query names by integers and that aren't of the input, by the function that
  -- their equation applies them by, which gives the types of their parameters (`probeBody`)
  let lcP := eqsL.foldl (fun acc e => match (sigOf e).params with
    | (y, .IntegerType) :: xs =>
      if !(Γt.lookup y matches some .IntegerType) || (L.pre y).isSome || (lamsC ++ acc.map fun q => (q.1, q.2.1, q.2.2.1)).any (·.1 == y) ||
        (L.lm ++ lm ++ L.lc ++ lc ++ L.lf).any (·.1 == y) || lifted.any (·.1 == y) then acc else
      match ((L.ψ.filterMap fun (x, g) => if (fnT.lookup g).isSome then none else (L.xTy R x).map (g, ·)) ++
          wa).lookup (sigOf e).name with
      | some U@(.FunctionType Ts _) =>
        let ps := (xs.zip Ts).map fun ((x, _), T) => Param.Param x T
        match probeBody (fun x => (L.pre x).getD x) 100 (Inox.Bridge.bodyOf e) with
        | some b => if xs.length == Ts.length &&
            lamWfB R ((fvE (.Lambda ps b)).filterMap fun x => (R.vars.lookup x).map (x, ·)) (.Lambda ps b) U
          then acc ++ [(y, ps, b, (sigOf e).name)] else acc
        | none => acc
      | _ => acc
    | _ => acc) []
  let lc := lc ++ lcP
  -- the lambdas named by integers that no such function variable compares are compared through
  -- graphs of their own, one for each type without refinements, which only they apply
  -- the lambdas without captures of the bodies of functions without type parameters are
  -- compared in the same way, under names of their own
  let same (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
    Inox.Lowered.paramsEq 1000 ps' ps && exprEq 1000 b' b
  -- the lifted lambdas are compared as those that the query names by integers, by the function of
  -- their type where there is one: others may apply function values of other results
  let lfL := lamsL.filterMap fun (c, ps, b, xs) =>
    if L.lf.any (·.1 == c) then none else
    let T := ({ L with ω, ωg, fnT, gt } : Link).lamTy R r ps b (some xs) true
    (((appsOf ps).find? fun (_, U) => lamWfB R xs (.Lambda ps b) U).or
      ((appsOf ps).find? fun (_, U) => T.all fun T => tyEq 100 (erase T) (erase U))).map
      fun (g, _) => (c, ps, b, g)
  let lamsB : List (Id × List Param × Expr × List (Id × Ty)) :=
    lamsL ++ (if bodyL then bodyLams L R else []).filter fun (_, ps, b, _) =>
      (L.lm ++ lm ++ L.lc ++ lc).all (fun m => !same ps b m.2.1 m.2.2.1) &&
        lamsL.all fun m => !same ps b m.2.1 m.2.2.1
  let (lc', wc) := lamCodeGraphs R r { L with ω, ωg, fnT, gt } wa
    (lamsC.map (fun (y, ps, b) => (y, ps, b, none)) ++
      lamsB.map fun (y, ps, b, xs) => (y, ps, b, some xs))
    (L.lc.map (·.1) ++ lc.map (·.1) ++ (L.lf ++ lfL).map (·.1))
  -- the lambdas of the bodies of functions are named by functions of Logos of their own, of the
  -- variables of the bodies that they capture, which the query doesn't have
  let lfB := lc'.filter fun (y, _) => lamsB.any (·.1 == y)
  let lc := lc ++ lc'.filter fun (y, _) => !lamsB.any (·.1 == y)
  let wa := wa ++ wc
  -- the types of functions over which the constraints quantify
  let L := { L with
    qf := quantFnTys R, jf := (quantFnTys R).filter (!ByResults.full ·), qt := ByResults.on }
  -- the parameters of function values of the functions of the link, at their instances, of a
  -- type that no graph applies, are codes that graphs of their own apply
  let wa := wa ++ paramCodeGraphs R { L with ω, ωg, fnT, gt, wa }
  -- the fields of function values of the sorts, at their instances, are codes that the graph of
  -- their type applies
  -- the results of the function values that these functions apply, where they are function values
  -- themselves, are codes that a function of their type applies
  let wa := wa ++ resCodeGraphsO O R { L with ω, ωg, fnT, gt, wa }
  -- and so are the function values inside of these results
  let wa := wa ++ compCodeGraphs R { L with ω, ωg, fnT, gt, wa }
  let fcs := fieldCodeGraphs R r { L with ω, ωg, fnT, gt, wa }
  let L := { L with ψ := L.ψ ++ fcs }
  -- the graphs that `ψ` matches with fields are none of `wa`, whose function values nothing else
  -- applies (`waCheck`)
  let wa := wa.filter fun p => fcs.all (·.2 != p.1)
  -- the function values that sets, maps, tuples and datatypes hold are codes that graphs of their
  -- own apply where the query applies none of their type
  let wa := wa ++ heldCodeGraphs R { L with ω, ωg, fnT, gt, wa }
  -- which the fields of their types are matched with too
  let fcs := fieldCodeGraphs R r { L with ω, ωg, fnT, gt, wa }
  let L := { L with ψ := L.ψ ++ fcs }
  let wa := wa.filter fun p => fcs.all (·.2 != p.1)
  let lf := (lfL ++ lfB).map fun (c, ps, b, g) =>
    (c, ps, ((lifted.lookup c).map fun (_, _, b, _) => b).getD b, g)
  let ld : List (Id × List (Id × Expr)) := lf.filterMap fun (c, _) => (lifted.lookup c).bind fun (ds, _) =>
    if ds.isEmpty then none else some (c, ds)
  -- the variables that the lambdas capture: witnesses and variables of the input, or those of the
  -- body that has the lambda
  let caps := { L with ω, ωg }.capVars Γt
  let la : List (Id × List (Id × Id)) := (L.lm ++ lm ++ L.lc ++ lc ++ L.lf ++ lf).filterMap fun (y, ps, b, _) =>
    let xs := match lamsB.lookup y with
      | some (_, _, xs) => xs.map fun (x, _) => (x, x)
      | none => caps.filter fun (x, _) => occurs_free x (.Lambda ps b)
    if xs.isEmpty then none else some (y, xs)
  -- the types of the captured witnesses of other types than the integers, and of the variables of the
  -- bodies that have the lambdas, at the instances of their functions
  let keys := let L := { L with ω, ωg, wa }; L.wkeys R ++ L.gkeys R
  let lt : List ((Id × Id) × Ty) := la.flatMap fun (c, xs) => match lamsB.lookup c with
    | some (_, _, ts) => ts.filterMap fun (x, T) => match T with
      | .IntegerType => none
      | T => some ((c, x), T)
    | none => xs.filterMap fun (x, y) => if (L.ψ.lookup x).isSome then none else
        match (keys.lookup y).or (if L.pre y == some x then R.vars.lookup x else none) with
        | some .IntegerType | none => none
        | some T => some ((c, x), T)
  -- the parameters of function values of the functions of the input, lowered to the closures
  -- that apply their codes through the graph of their type
  let fpk := L.φ.filterMap fun (f, g) => (O.sigs.find? (·.name == g)).bind fun s =>
    let ps := s.params.zipIdx.filterMap fun ((_, T), i) => match T with
      | .FunctionType As B => (fnTyGraph fg (.FunctionType As B)).map fun h => (i, LK.fn h As.length)
      | _ => none
    if ps.isEmpty then none else some (f, ps)
  let L := { L with mg := mergesOf r, cs, μ := L.μ ++ μw, ω, fnT, lm := L.lm ++ lm, lc := L.lc ++ lc, lf := L.lf ++ lf, ld := L.ld ++ ld, la, lt, gt, fps, wa, ωg, fpk }
  -- of the lambdas of the bodies of functions, those are kept whose captured variables have the
  -- types of `lt` or are codes of the graphs of the link
  let capOk (c x : Id) : Bool := match L.capG R c x with
    | some g => (L.fnT.lookup g).isNone && (L.appTy R g matches some (.FunctionType _ _))
    | none => (L.lt.lookup (c, x)).all (L.capTy R)
  let lfOk (y : Id) : Bool := match lamsB.lookup y with
    | some (_, _, xs) => xs.all fun p => capOk y p.1
    | none => true
  let L : Link := { L with lf := L.lf.filter fun q => lfOk q.1 }
  -- the parameters of the functions of the input that these lambdas capture are of the kinds of
  -- their types, at which the lambdas take them, as are those of a type parameter that the functions
  -- apply function values to
  let capKinds (f : Id) : List (Nat × LK) := match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ tps ps pts _ b) => (ps.zip pts).zipIdx.filterMap fun ((x, T0), i) =>
      let T := erase (esubst (fun a => (tps.zip ((L.θs.lookup f).getD [])).lookup a) T0)
      if !(T matches .IntegerType) && ((L.lf.any fun q => (L.capG R q.1 x).isNone &&
          (((lamsB.lookup q.1).bind fun m => m.2.2.lookup x).any (tyEq 100 · T))) ||
          (T0 matches .TypeParameter _) && !(T matches .TypeParameter _) && (appliedTo 1000 b).contains x) then
        some (i, argK L.τ (L.ds R) (L.cg R) T) else none
    | _ => []
  -- so are the parameters that the functions pass on to these, as arguments of their calls
  let calls := L.φ.map fun (f, _) => match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ tps ps _ _ b) =>
      let Θ := tps.zip ((L.θs.lookup f).getD [])
      (f, (callsWith 1000 b).filterMap fun (g, tys, es) =>
        ((L.fkey g (tys.map (Inox.Lowered.tyAt Θ))).or (if L.plainFn g then some g else none)).map fun h =>
          (h, es.map fun | .Variable x => ps.idxOf? x | _ => none))
    | _ => (f, [])
  let passK (K : List (Id × List (Nat × LK))) : List (Id × List (Nat × LK)) := K.map fun (f, ks) =>
    (f, ((calls.lookup f).getD []).foldl (fun ks (h, is) =>
      ((K.lookup h).getD []).foldl (fun ks (i, k) => match is[i]?.join with
        | some j => if (ks.lookup j).isSome then ks else ks ++ [(j, k)]
        | none => ks) ks) ks)
  let capKs := L.φ.map fun (f, _) => (f, capKinds f)
  let capKs := if capKs.all (·.2.isEmpty) then capKs else
    (List.range L.φ.length).foldl (fun K _ => passK K) capKs
  -- the parameters of tuples, sets and maps that hold function values are of the kinds of their
  -- types at the instance, whose function values are codes that the functions of the link apply
  let deepKinds (f : Id) : List (Nat × LK) := match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ tps _ pts _ _) => pts.zipIdx.filterMap fun (T, i) =>
      let T := esubst (fun a => (tps.zip ((L.θs.lookup f).getD [])).lookup a) T
      match T with
      | .TupleType _ | .SetType _ | .MapType _ _ =>
        if noFnIn T then none else some (i, argK L.τ (L.ds R) (L.cg R) T)
      | _ => none
    | _ => []
  let L : Link := { L with fpk := (L.φ.map Prod.fst).eraseDups.filterMap fun f =>
    let ps := (L.fpk.lookup f).getD [] ++ (capKs.lookup f).getD [] ++ deepKinds f
    if ps.isEmpty then none else some (f, ps) }
  -- the parameters and the results of tuples that Logos passes as values of a datatype of one
  -- constructor, as it encodes tuples, are of the kinds of the constructions of their components by it
  -- (the result at the position after the parameters, `Link.fpResult`)
  let tupdKs (h g : Id) : List (Nat × LK) := match ((sigsR r).find? (·.name == g)), R.sigs.lookup (L.fn h) with
    | some sg, some (ks, k) =>
      let tupd : LK → Ty → Option LK := fun
        | .tuple ks, .ADTType s [] => (findData (dataOf r) s).bind fun d => match d.ctors with
          | [(c, _)] => some (LK.tupd c ks)
          | _ => none
        | _, _ => none
      ((L.fpKinds h (L.kindsAt R h ks k).1).zip sg.params).zipIdx.filterMap (fun ((k, (_, T)), i) =>
        (tupd k T).map (i, ·)) ++
        ((tupd (L.kindsAt R h ks k).2 sg.ret).map (ks.length, ·)).toList
    | _, _ => []
  let L : Link := { L with fpk := (L.φ.map Prod.fst).eraseDups.filterMap fun f =>
    let ps := ((L.φ.lookup f).map (tupdKs f ·)).getD [] ++ (L.fpk.lookup f).getD []
    if ps.isEmpty then none else some (f, ps) }
  -- and their constructors are those of tuples lowered to datatypes (`Link.td`), under names that no
  -- variable of the query has
  let tdc := (L.fpk.flatMap fun (_, ps) => ps.filterMap fun
    | (_, .tupd c _) => if L.td.any (·.2.1 == c) then none else some c
    | _ => none).eraseDups
  let L : Link := { L with td := L.td ++ tdc.map fun c =>
    ("tupd@" ++ c, c, fieldsOf ((dataOf r).flatMap ctorsOfData) c) }
  -- the lifted lambdas take these parameters as the functions do
  let tdOfParam (x : Id) : Option Id := L.φ.findSome? fun (f, _) => match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ _ ps _ _ _) => (ps.idxOf? x).bind fun i =>
      ((L.fpk.lookup f).bind (·.lookup i)).bind fun
        | .tupd c _ => some c
        | _ => none
    | _ => none
  let L : Link := { L with ltd := (L.lt.filterMap fun ((c, x), T) =>
    if !(T matches .TupleType _) then none
    else if L.lf.any (·.1 == c) then (tdOfParam x).map (x, ·)
    -- the variables of the input that the lambdas of the query capture
    else if L.lc.any (·.1 == c) then ((L.ρ.lookup x).bind fun y => L.td.lookup y).map fun p => (x, p.1)
    else none).eraseDups }
  -- the lambdas that the query names by one constant, up to the names of the variables that they
  -- bind, or once simplified
  -- (those that functions lift at the types of the instance of the function that has them)
  let lfs := F.lfs.filterMap fun (y, ds, ps, b, _) => if ds.isEmpty then some (y, ps, b) else none
  let lfs := lfs ++ (atInstances R r L (lfs.map fun (y, ps, b) => (y, [], ps, b, []))).map
    fun (y, _, ps, b, _) => (y, ps, b)
  -- a lambda with several of these in its body, as one that a call returns that captures a function
  -- value, has each with names of its own
  let all := L.lm ++ (L.lc ++ L.lf)
  let inner := if L.lf.isEmpty then [] else (all.flatMap fun (_, _, b, _) => lamsIn 1000 b).filter fun (ps, b) =>
    all.all fun m => !same ps b m.2.1 m.2.2.1
  let again := inner.filterMap fun (ps, b) =>
    (L.lf.find? fun m => (L.ld.lookup m.1).isNone && Inox.Alpha.lamAlpha ps b m.2.1 m.2.2.1).map fun m => (m.1, ps, b)
  let lr := (F.lams ++ lfs ++ again).foldl (init := []) fun acc (y, ps, b) =>
    if acc.any (fun m => m.1 == y && Inox.Lowered.paramsEq 1000 m.2.1 ps && exprEq 1000 m.2.2 b) then acc
    else acc ++ [(y, ps, b)]
  let lr := lr.filter fun (y, ps, b) =>
    (L.lm ++ (L.lc ++ L.lf)).all (fun m => m.1 != y ||
      !(Inox.Lowered.paramsEq 1000 m.2.1 ps && exprEq 1000 m.2.2.1 b)) &&
    lrNamed R L (y, ps, b)
  let L : Link := { L with lr := L.lr ++ lr }
  -- the other lambdas of the input that are these up to the names of the variables that they bind, as those in the bodies
  -- of the lambdas that the query names, which the solver takes the same constant for
  let named := (L.lm ++ (L.lc ++ L.lf)).filter fun m => (L.ld.lookup m.1).isNone &&
    (L.lc.any (·.1 == m.1) || R.sorts.all fun | .Sort _ _ _ eq => eq.isNone)
  let bodies := R.query ++ (L.lm ++ (L.lc ++ L.lf)).map (·.2.2.1)
  let same := if named.isEmpty then [] else (bodies.flatMap (lamsIn 1000)).foldl (init := []) fun acc (ps, b) =>
    named.foldl (init := acc) fun acc (y, ps0, b0, _) =>
      if Inox.Alpha.lamAlpha ps b ps0 b0 &&
        !((ps0, b0) :: ((L.lr ++ acc).filter (·.1 == y)).map Prod.snd).any (fun q =>
          Inox.Lowered.paramsEq 1000 q.1 ps && exprEq 1000 q.2 b) && lrNamed R L (y, ps, b)
      then acc ++ [(y, ps, b)] else acc
  let L : Link := { L with lr := L.lr ++ same }
  let L : Link := { L with wr := resCodesO O R L }
  -- the uninterpreted functions without parameters whose constants are of their types
  let uk := L.uk.filter fun (h, g, c) => L.ψ.lookup h == some g && match L.appTy R g with
    | some (.FunctionType _ U) => O.free.any fun s => s.name == c && !s.app && !s.fail &&
        s.params.isEmpty && L.resToO O R g U s.ret
    | _ => false
  let L : Link := { L with uk, ψ := L.ψ.filter fun (h, g) => !L.uk.any (·.2.1 == g) || uk.any (·.1 == h) }
  -- the graphs that the query doesn't call, of types that the link doesn't lower
  let L : Link := { L with na :=
    ((L.ψ.filter fun (x, g) => !appCheckLO O R r L x g).map (·.2) ++
      (L.gt.filter (!gtCheckO O R r L ·)).map (·.1) ++
      (L.wa.filter (!waCheckO O R r L ·)).map (·.1)).filter fun g => O.sigs.all (·.name != g) }
  -- the datatypes of Logos of instances guarded by typing functions are matched with their
  -- instances without refinements, as their fields have none
  let ns := typingFunNames checked
  let ts := (typingSigs r ns).map Prod.snd
  let eraseI (T : Ty) : Ty := match T with
    | .RefinementType x (.ADTType s tps) b => .RefinementType x (.ADTType s (erase_all tps)) b
    | T => erase T
  let eraseAt := fun ((s, tps) : Id × List Ty) =>
    if L.μ.any fun p => ts.contains p.2 && tyEq 100 (unRich p.1) (.ADTType s tps) then
      (s, erase_all tps) else (s, tps)
  let kd := L.kd.map eraseAt
  let kf := L.kf.map eraseAt
  -- (but the types of the variables, and of the parameters of the quantifiers, of the input are those too)
  let μ := ((L.μ.map fun (T, s') => if ts.contains s' then (eraseI T, s') else (T, s')) ++
      L.μ.filter fun (T, s') => ts.contains s' && !tyEq 100 (erase T) T &&
        (R.vars ++ R.final.flatMap (qParams 1000)).any fun q => tyEq 100 q.2 T).foldl
    (fun acc (T, s') => if acc.any (fun (U, s'') => s'' == s' && tyEq 100 U T) then acc
      else acc ++ [(T, s')]) []
  let L := { L with μ, kd, kf }
  -- the datatypes with function values in their fields whose function values the query applies at
  -- their types
  let kf := filterFix (fun S (p : Id × List Ty) => ({ L with kf := S } : Link).kfOkAt R p.1 p.2)
    (L.kf.length + 1) L.kf
  let L := { L with kf }
  let L := L.withInvSorts R r
  let L := { L with typFns := chooseTypFns R r ns L }
  -- the sorts whose invariants refine the fields of their sort: those whose invariants are
  -- lowered to total functions of Logos, but for the sorts that a typing function states the
  -- invariants of, whose guards only match fields without refinements (`guardsOk`)
  let typed (s : Id) := L.typFns.any fun t => match t.1 with
    | .ADTType s' _ => s' == s
    | _ => false
  let L := { L with iv := R.sorts.filterMap fun (d : ADTSort) => match d with
    | .Sort s [] (some _) _ => if (invLowFn R r L s).isSome && !typed s then some s else none
    | _ => none }
  -- the typing symbols of the query, with the types of the input that they are the typings of,
  -- which the graph answers by the typing of these types (`typingGraph`)
  let kindAt (g : Id) (T : Ty) : LK := match wrapTy L.τ T with
    | some c => .wrap c
    | none => match O.free.find? (·.name == g) with
      -- the function values of the reading with the hints for them, at any graph (`LK.like`)
      | some { params := [(_, .FunctionType As _)], .. } => .fn "" As.length
      | _ => if isFnTy T && (fnTyGraph (L.cg R) T).isSome then .code ((fnTyGraph (L.cg R) T).getD "")
        else if (L.decTy R T || L.decDeep R T) && R.guardTys.any (tyEq 100 · T) then L.parKind R T
        else ((ekOf L.τ (L.ds R) T).or ((L.gk R T).or (L.fk R T))).getD (symTyKind L.τ (L.ds R) T)
  let tys := (typingSymbolNames checked).filterMap fun (g, n) => do
    let txt ← Inox.typingSymbolType n
    let .ok s := Logos.Sexp.Parser.sexp.run txt | none
    let T ← R.sortTy s
    -- the type of a variable, a field or a parameter of a quantifier of the input, or one they
    -- are made of, that is the same up to the names of its refinements and parameters
    -- (`alphaTy`), which the name of the symbol doesn't keep
    let cands := R.guardTys ++ (R.vars.map (fun (x, U) => R.tyOf x U) ++
      R.ctors.flatMap (fun (c : Constructor) => match c with
        | .Constructor _ _ fs => fs.map fun (p : Param) => match p with | .Param _ U => U) ++
      R.final.flatMap (quantTys 20)).flatMap subTys
    let T := (cands.find? fun U => (alphaTy 100 0 U).any (tyEq 100 · T)).getD T
    pure (g, kindAt g T, T)
  -- the invariants that may be propositions, such as quantifiers, where the query has no equations
  -- for their functions: these are typing symbols of the sorts, whose values have the invariants
  let invs := L.φ.filterMap fun (h, g) => do
    let .Sort s _ _ _ ← R.sorts.find? fun | .Sort _ _ inv _ => inv == some (L.fn h)
    if boolInv R.funs (L.fn h) || r.equations.any (fun e => (sigOf e).name == g) then none
    let T : Ty := .ADTType s ((L.θs.lookup h).getD [])
    pure (g, kindAt g T, T)
  let L := { L with φ := L.φ.filter fun (_, g) => !invs.any (·.1 == g) }
  let L := { L with tys := (tys ++ invs).filter (tysCheck R r L) }
  -- the element and the rest of the unfolded typings of the sets of the input in the query
  let sd := ((queryOf r.tuples (appIds r) r.query).flatMap (sdOf 8)).filterMap fun (q, e, rest) =>
    (R.vars.find? fun (x, _) => match L.ctx R x with
      | some (.Variable q', _) => q' == q
      | _ => false).map fun (x, _) => (x, e, rest)
  let L : Link := { L with sd := sd.foldl (fun acc t =>
      if acc.any (fun u => u.2.1 == t.2.1 || u.2.2 == t.2.2) then acc else acc ++ [t]) [] }
  -- the element and the rest of the unfolded typings of the sets that witness parameters of
  -- quantifiers, and of their elements that are sets
  -- (those that the facts split a set into too, `(=> g (= s (set.union (set.insert e empty) rest)))`,
  -- where the query keeps the set and names its rest only, as that of a counterexample)
  let splitIds := (splitsOf r.facts).filterMap fun (s, e, rest, _) =>
    match asConst (__eo_to_smt s), asConst (__eo_to_smt e), asConst (__eo_to_smt rest) with
    | some (a, _), some (b, _), some (c, _) => some (idOf a, idOf b, idOf c)
    | _, _, _ => none
  let L : Link := { L with sw := (swOf (L.wkeys R) ((queryOf r.tuples (appIds r) r.query).flatMap
    (setUnfolds 40) ++ splitIds)).filter fun t => !L.sd.any fun u => u.2.1 == t.2.2.1 || u.2.2 == t.2.2.2 }
  -- the functions of the input whose bodies call uninterpreted functions, matched with free
  -- functions of the query: the graph answers the calls of these by the evaluation of the
  -- uninterpreted functions (`gfCheck`), as the query has no code of their interpretations
  let gf := L.φ.filter fun (f, g) => (gfInfo R f).isSome && L.plainFn f &&
    O.free.any (·.name == g) && r.equations.all (fun e => (sigOf e).name != g)
  let L := { L with gf, φ := L.φ.filter fun (_, g) => !gf.any (·.2 == g) }
  -- the functions that say where the applications of codes fail
  let nf := (r.fns.codeFails.map fun p => (idOf p.1, idOf p.2)).filter fun p =>
    nfCheckO O R r L p && O.free.any (·.name == p.1)
  let L := { L with nf }
  -- the functions of the input, matched with free functions of the query that no equation
  -- defines, whose bodies the query can't say: the graph answers their calls by the lowering of
  -- their values (`giCheck`), so that their bodies aren't lowered
  let gi := L.φ.filter fun (f, g) => (gfInfo R f).isNone && O.free.any (·.name == g) &&
    r.equations.all (fun e => (sigOf e).name != g) && L.nf.all (·.1 != g) && L.uk.all (·.2.2 != g) &&
    (O.free.find? (·.name == g)).any (fun s => !(freeBody R L s).any fun b =>
        (kind (dataOf r) s.ret).isSome && infer (dataOf r) (sigsR r) s.params (splitRefs b).2 == kind (dataOf r) s.ret) && giCheck R r L f
  { L with gf := L.gf ++ gi, φ := L.φ.filter fun (_, g) => !gi.any (·.2 == g) }

/-- The function `s` of Logos applies the function values of a type (a dispatcher of the
reading with the hints for function values): the link answers it with no graph, its parameters
are a function value and its arguments, of plain types or function values, and its result is the
function values'.
The typing of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it a dispatcher
(`AppSig`). -/
def appSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := foDatas (dataOf r)
  SD.all (foData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As B :: As' => tysEqB As As' && tyEq 100 B s.ret &&
    As.all (fun A => qArgF (dataOf r) SD A || A matches .FunctionType _ _)
  | _ => false

/-- `appSigOk`, which reads the lists of `StepsOnce` from `O`. -/
def appSigOkO (O : StepsOnce) (L : Link) (s : Sig) : Bool :=
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := O.fo
  SD.all (foData O.data SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As B :: As' => tysEqB As As' && tyEq 100 B s.ret &&
    As.all (fun A => qArgF O.data SD A || A matches .FunctionType _ _)
  | _ => false

/-- `appSigOk`, which reads the lists of `StepsOnce` once. -/
def appSigOkOnce (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  appSigOkO (stepsOnce r) L s

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem appSigOk_eq_once : @appSigOk = @appSigOkOnce := rfl

/-- The function `s` of Logos says where the applications of the function values of a type fail
(the reading with the hints for function values): the link answers it with no graph, it is of
Booleans, and its parameters are a function value and its arguments, of plain types or function
values. The typing
of function values that the link theorem picks (`mkTyping`, `linkHs`) then makes it say where
they fail (`FailSig`). -/
def failSigOk (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && !s.app &&
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := foDatas (dataOf r)
  SD.all (foData (dataOf r) SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As _ :: As' => tysEqB As As' &&
    As.all (fun A => qArgF (dataOf r) SD A || A matches .FunctionType _ _)
  | _ => false

/-- `failSigOk`, which reads the lists of `StepsOnce` from `O`. -/
def failSigOkO (O : StepsOnce) (L : Link) (s : Sig) : Bool :=
  (s.ret matches .BooleanType) && !s.app &&
  !(L.ψ.any (·.2 == s.name)) && !(L.ψr.any (·.2 == s.name)) && !(L.υ.any (·.2 == s.name)) &&
  !(L.mg.any (fun m => m.h == s.name || m.c == s.name)) && !(L.cs.any (·.1 == s.name)) &&
  !(L.fps.any (·.1 == s.name)) &&
  let SD := O.fo
  SD.all (foData O.data SD) &&
  match s.params.map Prod.snd with
  | .FunctionType As _ :: As' => tysEqB As As' &&
    As.all (fun A => qArgF O.data SD A || A matches .FunctionType _ _)
  | _ => false

/-- `failSigOk`, which reads the lists of `StepsOnce` once. -/
def failSigOkOnce (r : TermSteps) (L : Link) (s : Sig) : Bool :=
  failSigOkO (stepsOnce r) L s

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem failSigOk_eq_once : @failSigOk = @failSigOkOnce := rfl

/-- A variable `p.1` that the lambda `c` of the link captures, which the variable `p.2` of the query
passes: a witness or a variable of the input of its type (`Link.ltTy`), a witness of a parameter of
function values that the query passes as its code (`witFnKind`), where the quantifier has a witness or
every integer is a code of the type (`Link.qfn`), or a function variable of the input of `laTy`,
which the query has as its code or as a closure. -/
def laCheck (R : InputRead) (r : TermSteps) (L : Link) (c : Id) (p : Id × Id) : Bool :=
  match L.ψ.lookup p.1 with
  | none =>
    let is (T : Option Ty) : Bool := T.any (Inox.Lowered.tyEq 1000 · (L.ltTy c p.1))
    (L.capG R c p.1).isNone && (L.laTy R c p.1).isSome &&
    ((L.pre p.2).isNone && (is ((L.wkeys R).lookup p.2) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome ||
      L.ωg.any (·.2 == p.2) && is ((L.gkeys R).lookup p.2)) ||
    L.pre p.2 == some p.1 && is (R.vars.lookup p.1) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome) ||
    (L.laTy R c p.1).isSome && (L.pre p.2).isNone && is ((L.wkeys R).lookup p.2) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome &&
      (match L.capG R c p.1, witFnKind (L.wits R) (L.ltTy c p.1) with
        | some g, some (.code g') => g == g' && (L.fnT.lookup g).isNone &&
          (witOk R L p.2 || L.qfn R (L.ltTy c p.1) == some g)
        | _, _ => false)
  | some _ => (L.laTy R c p.1).isSome && L.pre p.2 == some p.1 && (R.vars.lookup p.1).any isFunArrow &&
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome

/-- `laCheck`. -/
def LaOk (R : InputRead) (r : TermSteps) (L : Link) (c : Id) (p : Id × Id) : Prop :=
  L.capG R c p.1 = none ∧ (L.laTy R c p.1).isSome = true ∧
    (L.pre p.2 = none ∧ ((L.pre p.2 = none ∧ (L.wkeys R).lookup p.2 = some (L.ltTy c p.1) ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
      (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some (L.ltTy c p.1)) ∨
    L.pre p.2 = some p.1 ∧ R.vars.lookup p.1 = some (L.ltTy c p.1) ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
  (∃ g Ts U, L.ψ.lookup p.1 = none ∧ L.capG R c p.1 = some g ∧ L.fnT.lookup g = none ∧
    L.appTy R g = some (.FunctionType Ts U) ∧ L.laTy R c p.1 = some (.FunctionType Ts U) ∧
    L.pre p.2 = none ∧ (L.wkeys R).lookup p.2 = some (L.ltTy c p.1) ∧
    witFnKind (L.wits R) (L.ltTy c p.1) = some (.code g) ∧
    (witOk R L p.2 = true ∨ L.qfn R (L.ltTy c p.1) = some g) ∧
    ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
  ∃ g Ts U, L.ψ.lookup p.1 = some g ∧ L.appTy R g = some (.FunctionType Ts U) ∧
    L.laTy R c p.1 = some (.FunctionType Ts U) ∧ L.pre p.2 = some p.1 ∧
    (∃ T, R.vars.lookup p.1 = some T ∧ isFunArrow T = true) ∧
    ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T

theorem laCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {p : Id × Id}
    (h : laCheck R r L c p = true) : LaOk R r L c p := by
  unfold laCheck at h
  split at h
  · next hn =>
    have hT : ∀ {o : Option Ty}, o.any (Inox.Lowered.tyEq 1000 · (L.ltTy c p.1)) = true →
        o = some (L.ltTy c p.1) := fun {o} h => by
      obtain ⟨T, rfl, hT⟩ := (Option.any_eq_true _ _).mp h
      rw [Inox.Lowered.tyEq_eq _ _ _ hT]
    rcases Bool.or_eq_true_iff.mp h with h | h
    rotate_left
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨⟨⟨hl, hp⟩, hw⟩, hv⟩, h⟩ := h
      split at h
      · next g g' hg hk =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
        obtain ⟨⟨rfl, hf⟩, hd⟩ := h
        obtain ⟨T, hT0⟩ := Option.isSome_iff_exists.mp hl
        have hT0' := hT0
        simp only [Link.laTy, hg] at hT0'
        split at hT0'
        · next Ts U hA =>
          cases hT0'
          exact .inr (.inl ⟨g, Ts, U, hn, hg, hf, hA, hT0, hp, hT hw, hk, hd,
            Option.isSome_iff_exists.mp hv⟩)
        · cases hT0'
      · cases h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq,
      List.any_eq_true] at h
    obtain ⟨⟨hn, hl⟩, ⟨hp, ⟨hw, hv⟩ | ⟨hg, hw⟩⟩ | ⟨⟨hp, hw⟩, hv⟩⟩ := h
    · exact .inl ⟨hn, hl, .inl ⟨hp, .inl ⟨hp, hT hw, Option.isSome_iff_exists.mp hv⟩⟩⟩
    · exact .inl ⟨hn, hl, .inl ⟨hp, .inr ⟨hg, hT hw⟩⟩⟩
    · exact .inl ⟨hn, hl, .inr ⟨hp, hT hw, Option.isSome_iff_exists.mp hv⟩⟩
  · next g hg =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq, Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨T0, hT0⟩, hpre⟩, T, hT, hfT⟩, T', hT'⟩ := h
    have hT0' := hT0
    simp only [Link.laTy, Link.capG_some hg] at hT0'
    rcases hA : L.appTy R g with _ | A
    · simp [hA] at hT0'
    · cases A <;> simp only [hA] at hT0' <;> cases hT0'
      rename_i Ts U
      exact .inr (.inr ⟨g, Ts, U, hg, hA, hT0, hpre, ⟨T, hT, hfT⟩, T', hT'⟩)

/-- The variable `c` of the query that names the closures of a lambda is no function that the
graph or the query already has. -/
def lamFree (R : InputRead) (r : TermSteps) (L : Link) (c : Id) : Bool :=
  (match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | some (.FunctionType _ _) => true
    | _ => false) &&
  (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone && L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c) &&
    -- the call takes the values of distinct variables of the input
    ((L.la.lookup c).getD []).all (laCheck R r L c) &&
    decide (((L.la.lookup c).getD []).map Prod.fst).Nodup

theorem lamFree_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id}
    (h : lamFree R r L c = true) :
    (∃ As B, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c =
      some (.FunctionType As B)) ∧ L.pre c = none ∧ (L.wkeys R).lookup c = none ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup := by
  simp only [lamFree, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7, fun p hp => laCheck_spec (h8 p hp), h9⟩
  split at hv
  · next As B hl => exact ⟨As, B, hl⟩
  · cases hv

/-- The variable of the query of the type `T` witnesses a parameter of the function values of
the type `T'`: it is an integer, the code of the closure, which the function of `cg` of the type
applies (`witFnKind`). -/
def witFnTyOk (cg : Wits) (T' T : Ty) : Bool :=
  (T matches .IntegerType) && (witFnKind cg T').isSome

/-- The variable `y` of the query, of the type `T`, may witness a parameter of the type `T'`: one of a
type of elements that `Link.wits` gives a kind has a witness (`witOk`), which is lowered to a value
of `T`; the others are of the type of the parameter, of the datatype that it is lowered to, or codes of
function values. -/
def witTyOk (D : List Data) (R : InputRead) (L : Link) (y : Id) (T' T : Ty) : Bool :=
  if ((L.wits R).ek T').isSome then witElOk D L T' T && witOk R L y
  else witTyEq T' T || (fieldTyOk L.μ T' T && witOk R L y) || witTupOk D T' T ||
    witFnTyOk (L.wits R) T' T || (witCollOk T' T && witOk R L y)

theorem witTyOk_cases {D : List Data} {R : InputRead} {L : Link} {y : Id} {T' T : Ty}
    (h : witTyOk D R L y T' T = true) :
    ((L.wits R).ek T' = none ∧ (witTyEq T' T || (fieldTyOk L.μ T' T && witOk R L y) ||
      witTupOk D T' T || witFnTyOk (L.wits R) T' T || (witCollOk T' T && witOk R L y)) = true) ∨
    ∃ k, (L.wits R).ek T' = some k ∧ lowTy L.τs L.μ T' = T ∧
      ekTyOk D L.τ L.τs L.μ T' = true ∧
      witOk R L y = true := by
  unfold witTyOk at h
  split at h
  · next hk =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    simp only [witElOk, Bool.and_eq_true] at h
    exact .inr ⟨k, hk, Inox.Lowered.tyEq_eq _ _ _ h.1.1, h.1.2, h.2⟩
  · next hk => exact .inl ⟨by simpa using hk, h⟩

theorem Link.wits_ek {R : InputRead} {L : Link} {T : Ty} {k : LK} (h : (L.wits R).ek T = some k) :
    ekOf L.τ (L.witDs R) T = some k ∨ (ekOf L.τ (L.witDs R) T = none ∧ L.gk R T = some k) := by
  simp only [Link.wits] at h
  split at h
  · cases h
  · exact Option.or_eq_some_iff.mp h

theorem waFree_spec {R : InputRead} {r : TermSteps} {L : Link} {Ts : List Ty} {U : Ty} {g : Id}
    {s : Sig} (h : waFree R r L Ts U g s = true) (hn : s.name = g) :
    s.app = false ∧ s.fail = false ∧ L.resTo R r g U s.ret = true ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      (∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
        ∀ T ∈ Ts', qArgF (dataOf r) (foDatas (dataOf r)) T = true) ∧
      (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) (.FunctionType Ts U)).isSome = true := by
  unfold waFree at h
  simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨ha, hf⟩, hr⟩, hSD⟩, hp⟩, hk⟩ := h
  refine ⟨ha, hf, hr, hSD, ?_, hk⟩
  split at hp
  · next Ts' hps => exact ⟨Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
  · cases hp

theorem gtCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : ∃ Ts U, p.2 = .FunctionType Ts U ∧
    (L.na.contains p.1 = false → L.quots = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true) ∧
      ((fnRes L.fg U).isSome = true ∨
        ∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true)) ∧
    L.fnT.lookup p.1 = some Ts.length ∧
    (∀ q ∈ L.ψ, q.2 = p.1 → L.xTy R q.1 = some p.2) ∧ (∀ q ∈ L.ψr, q.2 ≠ p.1) ∧
    (∀ q ∈ L.υ, q.2 ≠ p.1) ∧
    (∀ m ∈ L.mg, m.h ≠ p.1 ∧ m.c ≠ p.1) ∧ (∀ q ∈ L.cs, q.1 ≠ p.1) ∧
    (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    (∀ s ∈ freeSigs r, s.name ≠ p.1) ∧ L.lm.lookup p.1 = none ∧
    (L.gt.filter (·.1 == p.1)).length = 1 := by
  unfold gtCheck at h
  split at h
  · next Ts U hp =>
    simp only [Bool.and_eq_true, Bool.or_eq_true (L.na.contains _), List.all_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hna, hfn⟩, hψ⟩, hψr⟩, hυ⟩, hmg⟩, hcs⟩, hφ⟩, he⟩, hf⟩,
      hlm⟩, hu⟩ := h
    exact ⟨Ts, U, hp, fun hn hq => by
        obtain ⟨hST, hres⟩ := hna.resolve_left (by rw [hn]; decide)
        obtain ⟨hS, hTs⟩ := (Bool.or_eq_true _ _ ▸ hST).resolve_left (by simp [hq]) |> Bool.and_eq_true_iff.mp
        exact ⟨hS, fun T hT => (Bool.or_eq_true_iff.mp (List.all_eq_true.mp hTs T hT)),
          (Bool.or_eq_true_iff.mp hres).imp id fun h =>
            let ⟨s, _, hs⟩ := List.any_eq_true.mp h; ⟨s, hs⟩⟩,
      hfn,
      fun q hq hqe => by
        have hx := (Bool.or_eq_true_iff.mp (hψ q hq)).resolve_left (by simp [hqe])
        cases hT : L.xTy R q.1 with
        | none => simp [hT] at hx
        | some T =>
          simp only [hT, Option.any_some] at hx
          rw [Inox.Lowered.tyEq_eq _ _ _ hx],
      hψr, hυ, hmg, hcs, hφ, he, hf, hlm, hu⟩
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
  obtain ⟨-, -, -, -, -, hψ, hψr, -, -, -, -, -, -, -, hu⟩ := gtCheck_spec hc
  refine ⟨T', ?_, he, hc⟩
  unfold Link.appTy
  cases hf : L.ψ.find? (·.2 == h') with
  | some q => exact hψ q (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)
  | none =>
    rw [List.find?_eq_none.mpr fun q hq hqe => hψr q hq (by simpa using hqe)]
    simp only [lookup_of_unique hm hu]

theorem gtCheck_names {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : gtCheck R r L p = true) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧ (∀ s ∈ freeSigs r, s.name ≠ p.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hφ, he, hf, -, -⟩ := gtCheck_spec h
  exact ⟨hφ, he, hf⟩

theorem waCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : waCheck R r L p = true) : ∃ Ts U, p.2 = .FunctionType Ts U ∧
    (L.na.contains p.1 = false → L.quots = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) ∧
      ∃ s, L.resTo R r p.1 U s = true) ∧
    (∀ s ∈ freeSigs r, s.name = p.1 →
      L.na.contains p.1 = false ∧ waFree R r L Ts U p.1 s = true) ∧
    (∀ q ∈ L.ψ, q.2 ≠ p.1) ∧ (∀ q ∈ L.ψr, q.2 ≠ p.1) ∧ (∀ q ∈ L.υ, q.2 ≠ p.1) ∧
    (∀ m ∈ L.mg, m.h ≠ p.1 ∧ m.c ≠ p.1) ∧ (∀ q ∈ L.cs, q.1 ≠ p.1) ∧
    (∀ q ∈ L.φ, q.2 ≠ p.1) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    L.lm.lookup p.1 = none ∧ L.gt.lookup p.1 = none ∧ L.fnT.lookup p.1 = none := by
  unfold waCheck at h
  split at h
  · next Ts U hp =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hna, hψ⟩, hψr⟩, hυ⟩, hmg⟩, hcs⟩, hφ⟩, he⟩, hlm⟩, hgt⟩, hfn⟩ := h
    have all {α : Type} {l : List α} {f : α → Id} (h : l.all (fun q => f q != p.1) = true) :
        ∀ q ∈ l, f q ≠ p.1 := fun q hq => bne_iff_ne.mp (List.all_eq_true.mp h q hq)
    refine ⟨Ts, U, hp, fun hn hnq => ?_, fun s hs hsn => ?_,
      all hψ, all hψr, all hυ, fun m hm => ?_, all hcs, all hφ, all he,
      Option.isNone_iff_eq_none.mp hlm, Option.isNone_iff_eq_none.mp hgt,
      Option.isNone_iff_eq_none.mp hfn⟩
    rotate_right
    · simpa using List.all_eq_true.mp hmg m hm
    swap
    · split at hna
      · exact absurd hsn (by simpa using List.all_eq_true.mp hna s hs)
      · next hn =>
        exact ⟨by simpa using hn, List.all_eq_true.mp (Bool.and_eq_true_iff.mp hna).2 s hs⟩
    rw [hn] at hna
    simp only [hnq, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hna
    obtain ⟨⟨⟨hS, hTs⟩, hres⟩, -⟩ := hna
    replace hTs := List.all_eq_true.mp hTs
    obtain ⟨s, -, hs⟩ := List.any_eq_true.mp hres
    refine ⟨hS, ?_, s, hs⟩
    intro T hT
    have h := hTs T hT
    simp only [Bool.or_eq_true] at h
    rcases h with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr h1)
  · cases h

theorem waCheck_names {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Ty}
    (h : waCheck R r L p = true) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    ∀ s ∈ freeSigs r, s.name = p.1 → s.app = false ∧ s.fail = false := by
  obtain ⟨Ts, U, -, -, hf, -, -, -, -, -, hφ, he, -, -, -⟩ := waCheck_spec h
  exact ⟨hφ, he, fun s hs hn =>
    ⟨(waFree_spec (hf s hs hn).2 hn).1, (waFree_spec (hf s hs hn).2 hn).2.1⟩⟩

/-- The graphs of `gt` and the functions of `wa` are no functions that the link names
otherwise, and no dispatchers or functions that say where applications fail. -/
theorem gtwa_names {R : InputRead} {r : TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    {p : Id × Ty} (hp : p ∈ L.gt ++ L.wa) : (∀ q ∈ L.φ, q.2 ≠ p.1) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ p.1) ∧
    ∀ s ∈ freeSigs r, s.name = p.1 → s.app = false ∧ s.fail = false := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h1, h2, h3⟩ := gtCheck_names (hgt p hp)
    exact ⟨h1, h2, fun s hs hn => absurd hn (h3 s hs)⟩
  · exact waCheck_names (hwa p hp)

/-- A key of a list of pairs has a value in it. -/
private theorem wa_lookup_of_mem :
    ∀ {l : List (Id × Ty)} {p : Id × Ty}, p ∈ l → ∃ b, l.lookup p.1 = some b ∧ (p.1, b) ∈ l
  | (a, b) :: l, p, h => by
    by_cases hp : p.1 = a
    · refine ⟨b, ?_, ?_⟩
      · simp [List.lookup, hp]
      · rw [hp]; exact List.mem_cons_self
    · have h' : p ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [h]) hp
        · exact h
      obtain ⟨b', hb, hm⟩ := wa_lookup_of_mem h'
      refine ⟨b', ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup]
      split
      · next he => exact absurd (beq_iff_eq.mp he) hp
      · exact hb

/-- The function `p.1` of `wa` applies the function values of the type of its first entry,
which `waCheck` checks too. -/
theorem wa_appTy {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {p : Id × Ty} (hp : p ∈ L.wa) :
    ∃ T, L.appTy R p.1 = some T ∧ (p.1, T) ∈ L.wa := by
  obtain ⟨-, -, -, -, -, hψ, hψr, -, -, -, -, -, -, hgt, -⟩ := waCheck_spec (hwa p hp)
  obtain ⟨T, hT, hm⟩ := wa_lookup_of_mem hp
  refine ⟨T, ?_, hm⟩
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq hqe => hψ q hq (by simpa using hqe),
    List.find?_eq_none.mpr fun q hq hqe => hψr q hq (by simpa using hqe)]
  simp only [hgt, hT]

/-- A function of `wa` that is a function of the query applies function values of kinds. -/
theorem wa_apps {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {p : Id × Ty} (hp : p ∈ L.wa) {s : Sig}
    (hs : s ∈ freeSigs r) (hn : s.name = p.1) : ((L.sig R).apps p.1).isSome = true := by
  obtain ⟨T, hT, hm⟩ := wa_appTy hwa hp
  obtain ⟨Ts, U, hTU, -, hf, -⟩ := waCheck_spec (hwa _ hm)
  simp only at hTU
  subst hTU
  obtain ⟨-, -, -, -, -, hk⟩ := waFree_spec (hf s hs hn).2 hn
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  rw [sig_apps (hf s hs hn).1, hT]
  simp [hk]

/-- No function of `wa` is the function of an interpretation of `υ`. -/
theorem wa_not_unint {R : InputRead} {r : TermSteps} {L : Link}
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id} (hm : (f, c) ∈ L.υ) :
    ∀ p ∈ L.wa, p.1 ≠ c := by
  intro p hp he
  obtain ⟨-, -, -, -, -, -, -, hυ, -⟩ := waCheck_spec (hwa p hp)
  exact hυ _ hm he.symm
/-- The code of the lambda `ps ↦ b` that the link names. -/
def Link.lamCode (L : Link) (ps : List Param) (b : Expr) : Option Id :=
  let is (ps' : List Param) (b' : Expr) :=
    Inox.Lowered.paramsEq 1000 ps' ps && Inox.Lowered.exprEq 1000 b' b
  (((L.lm ++ L.lc).find? fun m => is m.2.1 m.2.2.1).map (·.1)).or
    ((L.lr.find? fun m => is m.2.1 m.2.2).map (·.1))

/-- An expression under the assumptions that it is printed with. -/
def assumedBody : Expr → Expr
  | .Assume _ a => assumedBody a
  | e => e

/-- The names of the parameters of a quantifier that an expression of the query assumes
(`passume (forall …) true`). A conjunction stands for a quantifier that the query splits at its
conjuncts, whose names `splitRf` reads off each of them: no names are given to the lowerings of
`lowerHolds`, which then don't apply. -/
def quantNames : Expr → Option (List Id)
  | .PropAssume (.Forall ps _) _ => some (param_ids ps)
  | .And _ => some []
  | _ => none

/-- The expression of the query `q'` at the position of the operand `e` of the constraint `c` of
the input. -/
def Link.operand (c q' : Expr) (e : Expr) : Option Expr :=
  let pairs := match c, assumedBody q' with
    | .PropAnd es, .And qs => es.zip qs
    | c, q => [(c, q)]
  (pairs.find? fun p => Inox.Lowered.exprEq 1000 p.1 e).map Prod.snd

/-- The names that the expression `q'` of the query gives to the parameters of the quantifiers
of the operands of the constraint `c` of the input, at the same positions: the certificate's
names, which the lowering takes as data, since any names do. -/
def Link.binders (c q' : Expr) (e : Expr) : Option (List Id) :=
  (Link.operand c q' e).bind quantNames

/-- The predicate `p` of a refinement, whose variables are of the kinds `kd`, where the predicates
`as` hold, lowered to a guard: where it has a value (`evalsB`), its lowering, and an assumption
`assume c b` as `(ite c' b' false)`. -/
def lowerPred (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat) (kd : Id → Option ValK)
    (Γ : Id → Option (Expr × LK)) : List Expr → Expr → Option Expr
  | as, .Assume c b => do
    let c' ← lowerPred S lc n kd Γ as c
    let b' ← lowerPred S lc n kd Γ (c :: as) b
    pure (.IfExpr c' b' (.BooleanLiteral false))
  | as, p => if evalsB S 8 kd as p == some .bool then atK (lower S lc n Γ p) .prim else none

/-- The predicates `rs` of a chain of refinements of the type `b`, lowered to guards at the
variable `x'` of the query (`lowerPred`), each where the predicates `pre` before it hold. -/
def chainPreds (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (x' : Id) (b : Ty) :
    List (Id × Expr) → List (Id × Expr) → Option (List Expr)
  | _, [] => some []
  | pre, (y, p) :: rest => do
    let g ← lowerPred S lc n (varK y b) (forallCtx Γ y x' (primK b)) (pre.filterMap (renTo y)) p
    let gs ← chainPreds S lc n Γ x' b (pre ++ [(y, p)]) rest
    pure (g :: gs)

/-- The bodies of the quantifiers of the expression of the query, with the names of the parameters of
each: the body itself, and what it says under its guard, where it has one. -/
def queryBodies : Nat → Expr → List (List Id × Expr)
  | n + 1, .And es => es.flatMap (queryBodies n)
  | n + 1, .Not e => queryBodies n e
  | n + 1, .Assume g e | n + 1, .PropAssume g e => queryBodies n g ++ queryBodies n e
  | _, .Forall ps (.Implies g b) => [(param_ids ps, .Implies g b), (param_ids ps, b)]
  | _, .Forall ps b => [(param_ids ps, b)]
  | _, _ => []

/-- The lowering of the body `b` of a quantifier: the first of the expressions `bs` of the query that
`lowersCheck` accepts for it, as one that assumes the typings of the calls of `b`, or else what `lower`
gives. -/
def lowerBody (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat) (Γ : Id → Option (Expr × LK))
    (bs : List Expr) (b : Expr) : Option Expr :=
  (bs.find? (lowersCheck S n Γ b · .prim)).or (atK (lower S lc n Γ b) .prim)

/-- The bodies that the query gives (`queryBodies`) quantifiers over parameters of the names `xs`. -/
def bodiesOf (bs : List (List Id × Expr)) (xs : List Id) : List Expr :=
  (bs.filter (·.1 == xs)).map Prod.snd

/-- A quantifier of the input over a chain of refinements of a type of `keptTy`, lowered to the
quantifier of the query over that type, with the name `x'`, whose Boolean body is guarded by
the predicates of the chain (`chainPreds`). The query may give the body (`lowerBody`). -/
def lowerForallR (S : LSig) (lc : List Param → Expr → Option Id) (bs : List (List Id × Expr)) (n : Nat)
    (Γ : Id → Option (Expr × LK)) : List Param → Expr → List Id → Option Expr
  | [.Param x T], e, [x'] =>
    if S.baseTy && !S.loose && S.quants then
      match refChainB T with
      | some (b, rs) => if rs.isEmpty || !rs.all (fun a => truthOk S a.2) then none else do
        let gs ← chainPreds S lc n Γ x' b [] rs
        let e' ← lowerBody S lc n (forallCtx Γ x x' (primK b)) (bodiesOf bs [x']) e
        pure (.Forall [.Param x' b] (.Implies (andOfE gs) e'))
      | none => none
    else none
  | _, _, _ => none

/-- The call of a typing symbol of a guard at a variable, as the variable and the symbol. -/
def guardCall : Expr → Option (Id × Id)
  | .FunctionInvocation g [] [.Variable x] => some (x, g)
  | _ => none

/-- The calls of typing symbols at variables that guard the bodies of the quantifiers of an
expression of the query: `(forall … (=> g b))`, where `g` is a call or a conjunction of calls. -/
def guardCalls : Nat → Expr → List (Id × Id)
  | n + 1, .And es => es.flatMap (guardCalls n)
  | n + 1, .Not e => guardCalls n e
  | n + 1, .Assume g e | n + 1, .PropAssume g e => guardCalls n g ++ guardCalls n e
  | _, .Forall _ (.Implies (.And gs) _) | _, .Forall _ (.PropImplies (.And gs) _) => gs.filterMap guardCall
  | _, .Forall _ (.Implies g _) | _, .Forall _ (.PropImplies g _) => (guardCall g).toList
  | _, _ => []

/-- The typing symbol `g` of `tys` is one of the type `T`, up to the names of its variables, at a kind
without function values. -/
def tyGuard (tys : List (Id × LK × Ty)) (T : Ty) (g : Id) : Bool :=
  match tys.find? (·.1 == g) with
  | some (_, k, T') => k.noFn && k.plain && tyAlpha T' T
  | _ => false

/-- The sort of a parameter of a type `T` of function values whose values a typing symbol guards, the
integers, and the kind of these values: codes that the dispatcher of the function values of `T`
applies (`LSig.gfn`), or that nothing applies, where there is none. -/
def guardedFn (S : LSig) (T : Ty) : Option (Ty × LK) :=
  if isFnTy T then some (.IntegerType, ((S.gfn T).map LK.code).getD .any) else none

/-- The sort and the kind of the values of the type `T` that the typing symbol `g` of `tys` guards,
where it is one of `T` up to the names of the variables that it binds (`tyAlpha`), at the kind of its
values: those that `ge` gives for `T`, where the symbol is of `T` or `ge` gives the same sort for its
type, or else, for a closed type of the symbol, such as another occurrence of a dependent tuple, those
that `ge` gives for it. -/
def elemGuard (tys : List (Id × LK × Ty)) (T : Ty) (ge : Ty → Option (Ty × LK)) (g : Id) :
    Option (Ty × LK) :=
  match tys.find? (·.1 == g) with
  | some (_, k, T') =>
    if tyAlpha T' T then
      match ge T with
      | some (A, k') =>
        if k.eqB k' && (Inox.Lowered.tyEq 100 T' T ||
            (ge T').any fun (A', _) => Inox.Lowered.tyEq 100 A' A) then some (A, k') else none
      | none => if closedIn 100 [] T' then (ge T').filter fun (_, k') => k.eqB k' else none
    else none
  | none => none

/-- The first typing symbol of `γ` for `x` that guards the values of `T` (`elemGuard`), with their
sort and kind. -/
def elemGuardOf (tys : List (Id × LK × Ty)) (T : Ty) (ge : Ty → Option (Ty × LK)) (x : Id) :
    List (Id × Id) → Option (Id × Ty × LK)
  | [] => none
  | (y, g) :: γ =>
    match y == x, elemGuard tys T ge g with
    | true, some (A, k) => some (g, A, k)
    | _, _ => elemGuardOf tys T ge x γ

theorem elemGuardOf_spec {tys : List (Id × LK × Ty)} {T : Ty} {ge : Ty → Option (Ty × LK)} {x : Id} :
    ∀ {γ : List (Id × Id)} {g : Id} {A : Ty} {k : LK},
      elemGuardOf tys T ge x γ = some (g, A, k) → elemGuard tys T ge g = some (A, k)
  | (y, g') :: γ, g, A, k, h => by
    simp only [elemGuardOf] at h
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact he
    · exact elemGuardOf_spec h

/-- The parameter of the type `T` of a quantifier of the input, under the name `x`, as the query
has it, with its kind and the typing symbol that guards it: at the sort that `T` is lowered to
(`ge`, for the types of elements, or `guardedTup`, for dependent tuples, or `guardedFn`, for function
values), guarded, where `γ` has a typing symbol of `T` for `x`, or without a guard, as `dataParam` has
it, or at the sort that `fe` gives, where all its values are what values of `T` are lowered to. -/
def guardedParam (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Param × LK × Option Id) :=
  match elemGuardOf tys T ge x γ with
  | some (g, T', k) => if closedIn 100 [] T then some (.Param x T', k, some g) else none
  | none =>
  match γ.find? fun e => e.1 == x && tyGuard tys T e.2 with
  | some (_, g) =>
    if closedIn 100 [] T then
      ((guardedTup T).or (guardedFn S T)).map fun (T', k) => (.Param x T', k, some g)
    else none
  | none => ((dataParam S.wraps S.qfn M S.instOf x T).or
      ((fe T).map fun (T', k) => (.Param x T', k))).map fun (p, k) => (p, k, none)

/-- `guardedParam` of each parameter. -/
def guardedParams (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) :
    List Param → List Id → Option (List Param × List LK × List (Option Id))
  | [], [] => some ([], [], [])
  | .Param _ T :: ps, x :: xs =>
    match guardedParam S M tys ge fe γ x T, guardedParams S M tys ge fe γ ps xs with
    | some (p, k, g), some (ps', ks, gs) => some (p :: ps', k :: ks, g :: gs)
    | _, _ => none
  | _, _ => none

/-- The types are the same up to the names of the variables they bind, and pair each free variable
with itself, one that `U` mentions. -/
def tyAlphaV (T U : Ty) : Bool :=
  Inox.Lowered.tyEq 100 T U || match Inox.Alpha.pairT 100 [] T U with
    | some ps => ps.all fun | .IdPair x y => x == y && occurs_free_type x U
    | none => false

/-- The typing symbol `g` is one of `tysD`, of the types that mention variables (`Link.tysD`), and of
none of `tys`: one of the type `T` of function values, which mentions the variables `vs` only and no
path of them, nor any of the variables `bad` (those that the quantifier binds), and is the type
of the symbol up to the names of the variables it binds (`tyAlphaV`), at a kind without function
values. -/
def depGuard (tys : List (Id × LK × Ty)) (tysD : List (Id × LK × Ty × List (Id × Expr)))
    (vs bad : List Id) (T : Ty) (g : Id) : Bool :=
  (tys.find? (·.1 == g)).isNone && match tysD.find? (·.1 == g) with
  | some (_, k, T', δ) => δ.isEmpty && k.noFn && k.plain && tyAlphaV T' T &&
      isFnTy T && closedIn 100 vs T && bad.all fun x => !occurs_free_type x T
  | none => false

/-- A parameter of a type of function values that mentions the variables `vs` and none of `bad`,
guarded by a typing symbol of `tysD` (`depGuard`), or else `guardedParam` (which would take such a
parameter without a guard). -/
def guardedParamD (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (tysD : List (Id × LK × Ty × List (Id × Expr))) (vs bad : List Id)
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) (x : Id) (T : Ty) :
    Option (Param × LK × Option Id) :=
  match γ.find? fun e => e.1 == x && depGuard tys tysD vs bad T e.2 with
  | some (_, g) => match tysD.find? (·.1 == g) with
    | some (_, _, T', _) => (guardedFn S T').map fun (U, k) => (.Param x U, k, some g)
    | none => none
  | none => guardedParam S M tys ge fe γ x T

/-- `guardedParamD` of each parameter. -/
def guardedParamsD (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (tysD : List (Id × LK × Ty × List (Id × Expr))) (vs bad : List Id)
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) :
    List Param → List Id → Option (List Param × List LK × List (Option Id))
  | [], [] => some ([], [], [])
  | .Param _ T :: ps, x :: xs =>
    match guardedParamD S M tys tysD vs bad ge fe γ x T, guardedParamsD S M tys tysD vs bad ge fe γ ps xs with
    | some (p, k, g), some (ps', ks, gs) => some (p :: ps', k :: ks, g :: gs)
    | _, _ => none
  | _, _ => none

/-- Without typing symbols of types that mention variables, `guardedParamD` is `guardedParam`. -/
theorem guardedParamD_nil (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (vs bad : List Id) (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) (x : Id) (T : Ty) :
    guardedParamD S M tys [] vs bad ge fe γ x T = guardedParam S M tys ge fe γ x T := by
  have h : γ.find? (fun e => e.1 == x && depGuard tys [] vs bad T e.2) = none :=
    List.find?_eq_none.mpr fun e _ => by simp [depGuard]
  simp only [guardedParamD, h]

/-- Without typing symbols of types that mention variables, `guardedParamsD` is `guardedParams`. -/
theorem guardedParamsD_nil (S : LSig) (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (vs bad : List Id) (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id)) :
    ∀ (ps : List Param) (xs : List Id),
      guardedParamsD S M tys [] vs bad ge fe γ ps xs = guardedParams S M tys ge fe γ ps xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .Param _ _ :: _, [] => rfl
  | .Param _ T :: ps, x :: xs => by
    simp only [guardedParamsD, guardedParams, guardedParamD_nil, guardedParamsD_nil S M tys vs bad ge fe γ ps xs]

/-- A quantifier of the input lowered to one of the query whose body is guarded by the calls of
the typing symbols of the types of its parameters, `(forall (x y …) (=> (and (tx x) (ty y)) b'))`,
as Inox states a quantifier over refinements, or over datatypes with refined fields or
invariants (`lowerForallR` guards one over a refinement of the integers by its predicates instead).
The parameters without a typing symbol in the query (`γ`) are those that `lowerForallD` allows, and
those of the types that `fe` gives a sort, such as tuples of function values. The query may give the
body (`lowerBody`). -/
def lowerForallG (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (tys : List (Id × LK × Ty)) (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id))
    (bs : List (List Id × Expr)) (n : Nat) (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  if S.baseTy && !S.loose && S.quants then
    match guardedParams S M tys ge fe γ ps xs with
    | some (ps', ks, gs) =>
      if !decide (param_ids ps').Nodup then none
      else (lowerBody S lc n (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
          (bodiesOf bs (param_ids ps')) b).map
        fun b' => .Forall ps' (underGuards (guardsE (param_ids ps') gs) b')
    | none => none
  else none

/-- `lowerForallG` whose parameters may also be of types of function values that mention the
variables `vs` of the input, guarded by typing symbols of `tysD` (`guardedParamsD`): the lowering of
the quantifiers at the top level of the input. -/
def lowerForallGD (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (tys : List (Id × LK × Ty)) (tysD : List (Id × LK × Ty × List (Id × Expr))) (vs : List Id)
    (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id))
    (bs : List (List Id × Expr)) (n : Nat) (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  if S.baseTy && !S.loose && S.quants then
    match guardedParamsD S M tys tysD vs (param_ids ps) ge fe γ ps xs with
    | some (ps', ks, gs) =>
      if !decide (param_ids ps').Nodup then none
      else (lowerBody S lc n (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
          (bodiesOf bs (param_ids ps')) b).map
        fun b' => .Forall ps' (underGuards (guardsE (param_ids ps') gs) b')
    | none => none
  else none

theorem lowerForallGD_nil (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (tys : List (Id × LK × Ty)) (vs : List Id) (ge fe : Ty → Option (Ty × LK)) (γ : List (Id × Id))
    (bs : List (List Id × Expr)) (n : Nat) :
    lowerForallGD S lc M tys [] vs ge fe γ bs n = lowerForallG S lc M tys ge fe γ bs n := by
  funext Γ ps b xs
  simp only [lowerForallGD, lowerForallG, guardedParamsD_nil]

/-- The lowering of a quantifier by `rf`, or else by `rf'`. -/
def orRf (rf rf' : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (Γ : Id → Option (Expr × LK)) (qs : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  (rf Γ qs b xs).or (rf' Γ qs b xs)

/-- The pairs of datatypes of the input and sorts of Logos that the lowering of a quantifier
may take for one another (`lowerForallD`): those of the link, where their data agree, whose sorts
have a well-founded typing in the program of Logos (`qdOf`). -/
def lowM (R : InputRead) (r : TermSteps) (L : Link) : List (Id × List Ty × Id) :=
  (keptPairs R L (linkProgram R r L) L.sortPairs).filter
    fun (_, _, s') => qdOf R r L s'

/-- The constraints of the input that the query assumes: the first, and the others that are
Booleans. The query needn't assume the others, which are propositions. -/
def lowerInputs (R : InputRead) : List Expr :=
  match R.final with
  | [] => []
  | c :: cs => c :: cs.filter (boolExpr R.funs)

theorem lowerInputs_head (R : InputRead) : (lowerInputs R).head? = R.final.head? := by
  unfold lowerInputs; split <;> simp_all

theorem lowerInputs_tail {R : InputRead} {p : Expr} (h : p ∈ (lowerInputs R).tail) :
    p ∈ R.final.tail ∧ boolExpr R.funs p = true := by
  unfold lowerInputs at h
  split at h
  · simp at h
  · next c cs hf => rw [hf]; simpa using List.mem_filter.mp h

/-- The quantifiers that the lowering of the constraints lowers besides those of `lowerHolds`:
those over chains of refinements (`lowerForallR`), and those that the query `q'` splits at their
conjuncts (`splitRf`), whose guards are those that `q'` has. -/
def lowerRf (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) :
    (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr :=
  splitRf (L.sig R) L.lamCode M (lowerForallR (L.sig R) L.lamCode [] 1000) (boolExpr R.funs) 1000
    (Link.operand (R.final.headD (.BooleanLiteral true)) q')
    (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q))

/-- The calls of functions whose body is a quantifier, lowered at the instance and in the
environment of the call (`callRc`): over datatypes, over refinements (`lowerForallR`), or split at
the conjuncts of the body, with the operand of the query at the call. -/
def lowerRc (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) :
    LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr :=
  callRc L.lamCode M (fun S => lowerForallR S L.lamCode [] 1000) (boolExpr R.funs) 1000
    (Link.operand (R.final.headD (.BooleanLiteral true)) q')
    (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q))

/-- The expression `q'` of the query is the conjunct that the constraints of the input are
lowered to, under the typings of its variables (`lowerC`), where the operands of the first
constraint are Booleans or calls of functions whose bodies are quantifiers, and the other
constraints that are Booleans are assumptions (`lowerInputs`). -/
def lowerOk (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) : Bool :=
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) with
    | some c' => Inox.Lowered.exprEq 1000 c' (lamSub L q')
    | none => false

/-- The call `g` of a typing symbol of the link at the variable `w`. -/
def symGuard (L : Link) (w : Id) : Expr → Bool
  | .FunctionInvocation g [] [.Variable w'] => w' == w && (L.tys.find? (·.1 == g)).isSome
  | _ => false

/-- The call of a typing symbol of the link at one of the variables `ws`, or a conjunction of such
calls. -/
def symGuards (L : Link) (ws : List Id) : Expr → Bool
  | .And gs => gs.all fun g => ws.any (symGuard L · g)
  | g => ws.any (symGuard L · g)

/-- An expression whose value, if any, is a Boolean. -/
def boolHeadQ : Expr → Bool
  | .Equals _ _ | .Not _ | .Implies _ _ => true
  | _ => false

/-- The conjunct `q` of the query is the lowering `c` of the input up to the guards of its
quantifiers: `c` itself, a conjunction of conjuncts that are those of `c` up to their guards, or
the assumption of a quantifier whose body, of a Boolean value, is guarded in `q` by calls of
typing symbols of the link at its parameters. -/
def weakOk (L : Link) : Nat → Expr → Expr → Bool
  | 0, c, q => Inox.Lowered.exprEq 1000 c q
  | n + 1, c, q => Inox.Lowered.exprEq 1000 c q || match c, q with
    | .And cs, .And qs => cs.length == qs.length && (cs.zip qs).all fun (c, q) => weakOk L n c q
    | .PropAssume (.Forall ps b) t, .PropAssume (.Forall ps' (.Implies g b')) t' =>
      Inox.Lowered.exprEq 1000 (.PropAssume (.Forall ps b) t) (.PropAssume (.Forall ps' b') t') && boolHeadQ b &&
        symGuards L (param_ids ps) g
    | _, _ => false

/-- The values of `f` at `keys`. -/
def tabOf {α : Type} (keys : List Id) (f : Id → α) : List (Id × α) := keys.map fun x => (x, f x)

/-- `f`, with its values in the table `tab` read there. -/
def tabAt {α : Type} (tab : List (Id × α)) (f : Id → α) (x : Id) : α :=
  match tab.lookup x with
  | some a => a
  | none => f x

theorem tabAt_eq {α : Type} (keys : List Id) (f : Id → α) : tabAt (tabOf keys f) f = f := by
  funext x
  unfold tabAt
  split
  · next a h =>
    obtain ⟨y, -, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup h)
    cases he
    rfl
  · rfl

/-- `Link.ctx`, computed once for each variable of the input. -/
def Link.ctxTab (L : Link) (R : InputRead) : List (Id × Option (Expr × LK)) :=
  tabOf (R.vars.map Prod.fst) (L.ctx R)

/-- `Link.ctxTab`, which computes the lists of the sorts once for all variables. -/
def Link.ctxTabOnce (L : Link) (R : InputRead) : List (Id × Option (Expr × LK)) :=
  L.ctxAll R (R.vars.map Prod.fst)

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.ctxTab_eq_once : @Link.ctxTab = @Link.ctxTabOnce := rfl

/-- The conjunct `q'` of the query is what the constraints `cs` of the input are lowered to under
the typings `gs` (`lowerC`), up to the guards of its quantifiers (`weakOk`), with the quantifiers
that `rft` lowers at the top level, and `rfm` in the bodies of the functions that are called. -/
def lowerConsWBy (rft rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (gs cs : List Expr) (q' : Expr) :
    Bool :=
  let c := cs.headD (.BooleanLiteral true)
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M
      (splitRf (L.sig R) L.lamCode M (rft (L.sig R)) (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => weakOk L 4 e (lamSub L q)))
      (callRc L.lamCode M rfm (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => weakOk L 4 e (lamSub L q)))
      (Link.binders c q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs cs with
  | some c' => weakOk L 4 c' (lamSub L q')
  | none => false

/-- `lowerConsWBy`, which computes the context of the variables of the input once. -/
def lowerConsWOnce (rft rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (R : InputRead) (L : Link) (M : List (Id × List Ty × Id)) (gs cs : List Expr) (q' : Expr) :
    Bool :=
  let c := cs.headD (.BooleanLiteral true)
  let tab := L.ctxTab R
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M
      (splitRf (L.sig R) L.lamCode M (rft (L.sig R)) (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => weakOk L 4 e (lamSub L q)))
      (callRc L.lamCode M rfm (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => weakOk L 4 e (lamSub L q)))
      (Link.binders c q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (tabAt tab (L.ctx R)) gs cs with
  | some c' => weakOk L 4 c' (lamSub L q')
  | none => false

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem lowerConsWBy_eq_once : @lowerConsWBy = @lowerConsWOnce := by
  funext rft rfm R L M gs cs q'
  simp only [lowerConsWBy, lowerConsWOnce, Link.ctxTab, tabAt_eq]

/-- The instances of the list `l` of datatypes at type arguments that `chk` accepts, given the others that
it does: the largest set of them that it accepts with itself. -/
def instFix (l : List (Id × List Ty)) (chk : (Id → List Ty → Bool) → Id → List Ty → Bool) :
    Id → List Ty → Bool :=
  let mem := fun (l : List (Id × List Ty)) s tps =>
    l.any fun p => p.1 == s && Inox.Lowered.tysEqB p.2 tps
  mem (filterFix (fun l p => chk (mem l) p.1 p.2) (l.length + 1) l)

/-- The types of the fields of every constructor of the datatype `s` at the type arguments `tps`
are of `ok`. -/
def ctorFieldsAll (R : InputRead) (s : Id) (tps : List Ty) (ok : List Ty → Bool) : Bool :=
  R.ctors.all fun | .Constructor c s0 _ => s0 != s || ok (fieldsAt R.ctors R.sorts s tps c)

/-- The datatypes of the list `l`, at type arguments, that are lowered along the types of their fields,
with the codes of the function values of the types that `cg` gives a function, whose values in the query
are all what a value of the input is lowered to: the types of their fields are of `ontoTy`, with types of
functions of `fn`, and the constructors of the datatype of the query are those of their constructors. The names of
these instances are of `ok`. -/
def Link.ontoIn (L : Link) (R : InputRead) (r : TermSteps) (l : List (Id × List Ty)) (ok : Id → Bool)
    (cg : Ty → Option Id) (fn : Ty → Bool) : Id → List Ty → Bool :=
  instFix l fun dk s tps => ok (L.nmE s tps) && ctorFieldsAll R s tps (ontoTys L.τs dk fn
        (foA (L.sig R).eqSorts L.τ (fun s tps => l.any fun p => p.1 == s && Inox.Lowered.tysEqB p.2 tps)
          L.nmE cg)) &&
    (dataOf r).all fun d => d.name != lowData L.μ s tps || d.ctors.all fun p =>
      R.ctors.any fun | .Constructor c _ _ => (match lookup_ctor R.ctors c with
          | .Ok (.Constructor c0 s0 _) => c0 == c && s0 == s
          | _ => false) && (L.sig R).ctors c (erase_all tps) == some p.1

/-- `Link.ontoIn` of the datatypes without function values in their fields, where the lowering keeps
the equality of the datatypes of `kd` (`Link.kdEq`). -/
def Link.ontoKd (L : Link) (R : InputRead) (r : TermSteps) (s : Id) (tps : List Ty) : Bool :=
  L.kdOk R && L.kdEq R && L.ontoIn R r L.kd (fun _ => true) (fun _ => none) (fun _ => false) s tps

/-- Every integer stands for a function value of the type `T` (`Link.qfn`). -/
def Link.ontoFn (L : Link) (R : InputRead) (T : Ty) : Bool := (L.qfn R (erase T)).isSome

/-- `Link.ontoIn` of the datatypes that may have function values in their fields, whose values are of one class where
they are lowered to equal values. -/
def Link.ontoKf (L : Link) (R : InputRead) (r : TermSteps) (s : Id) (tps : List Ty) : Bool :=
  L.kfOk R && L.ontoIn R r L.kf (L.clS R) (L.cgFn R) (L.ontoFn R) s tps

/-- The datatypes of the list `l`, at type arguments, that are lowered along the types of their fields,
with those of the function values that `cg` gives a function, whose values in the query are what the values
of the input are lowered to that are lowered to a value of their normal form: the types of their fields are
of `rightTy`, given the datatypes of `dk`, whose values are all what a value is lowered to. -/
def Link.rightIn (L : Link) (R : InputRead) (l : List (Id × List Ty))
    (dk : Id → List Ty → Bool) (cg : Ty → Option Id) (fn : Ty → Bool) : Id → List Ty → Bool :=
  let ky := foA (L.sig R).eqSorts L.τ (fun s tps => l.any fun p => p.1 == s && Inox.Lowered.tysEqB p.2 tps)
    L.nmE cg
  instFix l fun dr s tps => ctorFieldsAll R s tps (rightTys (ontoTy L.τs dk fn ky) ky dr)

/-- `Link.rightIn` of the datatypes without function values in their fields. -/
def Link.rightKd (L : Link) (R : InputRead) (r : TermSteps) (s : Id) (tps : List Ty) : Bool :=
  L.kdOk R && L.rightIn R L.kd (L.ontoKd R r) (fun _ => none) (fun _ => false) s tps

/-- `Link.rightIn` of the datatypes that may have function values in their fields. -/
def Link.rightKf (L : Link) (R : InputRead) (r : TermSteps) (s : Id) (tps : List Ty) : Bool :=
  L.kfOk R && L.rightIn R L.kf (L.ontoKf R r) (L.cgFn R) (L.ontoFn R) s tps

/-- The datatypes, at type arguments, whose values in the query are all what a value of the input is
lowered to: those of `ontoKd`, and those of `elemData` that `lowM` pairs with a datatype of the query. -/
def Link.ontoData (L : Link) (R : InputRead) (r : TermSteps) (s : Id) (tps : List Ty) : Bool :=
  L.ontoKd R r s tps || tps.isEmpty && L.elemData R s && (lowM R r L).any fun (s0, Ts, s') =>
    s0 == s && Ts.isEmpty && s' == lowData L.μ s []

/-- The values of the type that `T` is lowered to (`lowTy`) are typed by the program of the
query with an answer, as its datatypes have fields refined only by predicates of `PureExpr`. -/
def Link.sortTyped (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Bool :=
  let D := dataOf r
  let A := lowTy L.τs L.μ T
  ekTyOk D L.τ L.τs L.μ T && Inox.Bridge.fieldTyN (wfNames (L.refinements R) D) A &&
    wfDatas (L.refinements R) D (wfNames (L.refinements R) D) && foDataCheck D

/-- `Link.sortTyped`, where the typing symbol of `T` says that the value it finds is of the type that `T`
is lowered to. -/
def Link.guardSort (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Bool :=
  L.sortTyped R r T && (L.symTy R T).any (Inox.Lowered.tyEq 100 · (lowTy L.τs L.μ T))

/-- The datatypes of `kf`, at type arguments, whose values of type-checked closures Inox types where
functions are partial (`typedDt`). -/
def Link.typedKf (L : Link) (R : InputRead) : Id → List Ty → Bool :=
  instFix L.kf (typedDt R.ctors R.sorts)

/-- Inox types the values of type-checked closures of the type `T`, which is without refinements: where
functions are partial, or the type has no function values; or, where functions are total, those that
the classes by results speak of (`toldTy`). -/
def Link.typesTcv (L : Link) (R : InputRead) (T : Ty) : Bool :=
  Inox.Lowered.tyEq 100 (erase T) T && (!R.total && typedIn R.ctors R.sorts (L.typedKf R) T ||
    totalTy R.ctors R.sorts T || L.qt && toldTy R.loosePats true true R.ctors R.sorts T)

/-- The sort of a parameter of a type `T` that needs no guard, and the kind of its values: those of the
type that `T` is lowered to are all what a value of the input is lowered to (`ontoTy`), one that Inox
types (`Link.typesTcv`). -/
def Link.freeElem (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Option (Ty × LK) :=
  if L.typesTcv R T &&
      L.sortTyped R r T && ontoTy L.τs (L.ontoKf R r) (L.ontoFn R)
        (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)) T
  then (L.fnK R T).map fun k => (lowTy L.τs L.μ T, k) else none

/-- The typing functions of `Link.typFnsK` are those whose fields match by their kinds (`typFnEntryK`, with the
types that need no guard of `Link.freeElem`), defined by equations of the certificate, of distinct datatypes of
Logos, none of which is one of the pairs of sorts, of the typing functions of `typFns` or of the sorts with
invariants that guard their quantifiers (`invSorts`). -/
def typFnsKOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let Q := linkProgram R r L
  let M := keptPairs R L Q L.sortPairs
  L.typFnsK.all (typFnEntryK R L Q (L.freeElem R r) (L.typFns ++ L.typFnsK)) &&
    decide ((L.typFnsK.map (·.2.2)).Nodup) &&
    L.typFnsK.all fun (_, g, s') => r.equations.any (fun e => (sigOf e).name == g) &&
      !M.any (·.2.2 == s') && !L.typFns.any (·.2.2 == s') && !L.invSorts.any (·.2.2 == s')

/-- The link with the typing functions of `Link.typFnsK`: those of the certificate (`typingFunNames`) at the
datatypes of the quantifiers of the input that `typFnOk` doesn't accept and whose fields match by their kinds
(`typFnEntryK`), one for each datatype of Logos. Their sorts are not those whose invariants refine their
fields (`Link.iv`), nor those whose quantifiers the invariants guard (`Link.invSorts`). -/
def Link.withTypFnsK (L : Link) (R : InputRead) (r : TermSteps) (ns : List String) : Link :=
  let Q := linkProgram R r L
  let M := keptPairs R L Q L.sortPairs
  let A0 := ((typingSigs r ns).flatMap fun (g, s') =>
      (typCands R (L.bodyQuants R)).map fun T => (T, g, s')).filter fun e =>
    !L.typFns.any (·.2.1 == e.2.1) && !M.any (·.2.2 == e.2.2) && !L.typFns.any (·.2.2 == e.2.2)
  let free := L.freeElem R r
  let K := (List.range 8).foldl
    (fun A _ => A0.filter fun e => typFnEntryK R L Q free (L.typFns ++ e :: A) e) []
  let K := K.foldl (fun acc e => if acc.any (·.2.2 == e.2.2) then acc else acc ++ [e]) []
  let typed (s : Id) := K.any (fun t => match t.1 with
    | .ADTType s' _ => s' == s
    | _ => false)
  let iv := L.iv.filter fun s => !typed s
  let invSorts := L.invSorts.filter fun t => !K.any (·.2.2 == t.2.2)
  { L with typFnsK := K, iv := iv, invSorts := invSorts }

/-- The typing functions of the link are those of their instances (`typFnOk`), or next to quotients those that
`Inox.Certify.typFnsQuotCheck` accepts, defined by equations of the certificate, and the typing symbols and the free functions answered by
uninterpreted functions of the link are those that `tysCheck`, `gfCheck` and `ukCheck` accept. Away from quotients,
the typing functions of `typFnsK` are those of `typFnsKOk`. -/
def typFnsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  (L.quots.isSome && L.typFnsK.isEmpty ||
      L.typSyms.isEmpty && typFnOk R L (linkProgram R r L) M L.typFns && typFnsKOk R r L) &&
    ((L.typFns.all (fun (_, g, _) => r.equations.any fun e => (sigOf e).name == g) &&
        L.invSorts.all (invSortOk R L (linkProgram R r L) M)) &&
      (L.tysAll.all (tysCheck R r L) &&
        (decide (L.gf.map Prod.snd).Nodup && L.gf.all (gfCheck R r L) &&
          (decide (L.nf.map Prod.fst).Nodup && L.nf.all (nfCheck R r L) &&
            (decide (L.uk.map (·.2.2)).Nodup && L.uk.all (ukCheck R r L))))))

/-- The datatypes of `kf`, at type arguments, that are lowered along the types of their fields to datatypes
of the query without refined fields, as are those inside of them: the program of the query types all that
their values are lowered to, whatever the functions that the invariants are lowered to return. -/
def Link.freeKf (L : Link) (R : InputRead) : Id → List Ty → Bool :=
  instFix L.kf fun dk s tps =>
    ctorFieldsAll R s tps (fun Ts => (kAs L.τ dk L.nmE (L.cgFn R) Ts).isSome) &&
      R.ctors.all fun | .Constructor c s0 _ => s0 != s ||
        (L.refinements R).all (·.1 != ((L.sig R).ctors c (erase_all tps)).getD c)

/-- The kind of the values of a type `T` that Inox types, along the type: of type-checked closures
(`InputRead.clTy`) of the functions that the link types (`Link.innerTy`), of the classes of values where
these go by results (as for `Link.gk`, here also for the types of function values). -/
def Link.qk (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  if R.clTy T && L.innerTy R T T && (!L.qt ||
      foTy R.sorts (foSorts R.ctors R.sorts) (erase T) && foKeys R.ctors R.sorts (erase T) ||
      Inox.Lowered.tyEq 100 (erase T) T && toldTy R.loosePats true true R.ctors R.sorts T)
  then L.fnK R T else none

/-- The type of the parameters and the kind of their values, for a quantifier in the body of a function
over the type `T`: those of `Link.freeElem`, where the values of `T` are all lowered to ones that the
program of the query types (`Link.freeKf`). -/
def Link.qtyElem (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Option (Ty × LK) :=
  if (kA L.τ (L.freeKf R) L.nmE (L.cgFn R) T).isSome && (L.qk R T).isSome then L.freeElem R r T else none

/-- `Link.sortTyped` and `Link.guardSort` at a map of `tabElemK`, whose type is of `tabTyOk`. -/
def Link.tabSort (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Bool :=
  let D := dataOf r
  let A := lowTy L.τs L.μ T
  tabTyOk D L.τ L.τs L.μ T && Inox.Bridge.fieldTyN (wfNames (L.refinements R) D) A &&
    wfDatas (L.refinements R) D (wfNames (L.refinements R) D) && foDataCheck D &&
    (L.symTy R T).any (Inox.Lowered.tyEq 100 · A)

/-- The keys of a map of `tabElemK` are first-order, and its values are all what values of the input
are lowered to, have no maps over Booleans or bit-vectors (`finFreeD`) and have parts as `rightTy`
says. The keys of a table need not all be what keys are lowered to: those that no key is lowered to
(`LK.tabExtra`) are read by no lookup of the map. -/
def Link.tabRight (L : Link) (R : InputRead) (r : TermSteps) (ky : Ty → Bool) : Ty → Bool
  | .MapType A B =>
    ky A && ontoTy L.τs (L.ontoData R r) (fun _ => false) ky B &&
      rightTy (ontoTy L.τs (L.ontoData R r) (fun _ => false) ky) ky (L.rightKd R r) B &&
      finFreeD (dataOf r) (lowTy L.τs L.μ B)
  | _ => false

/-- `Link.guardElem` at a map over keys of a kind of tables (`tabElemK`), whose type is of `tabTyOk`
and whose keys and values are given by values of the input (`Link.tabRight`). -/
def Link.guardTab (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Option (Ty × LK) :=
  match tabElemK L.τ (L.witDs R) T with
  | some k =>
    let ky := foA (L.sig R).eqSorts L.τ (L.witDs R).dom (L.witDs R).nm fun _ => none
    if L.tabSort R r T && (L.tabRight R r ky T &&
        tagsB (L.sig R) (keysCDatas (dataOf r)) k (lowTy L.τs L.μ T))
    then some (lowTy L.τs L.μ T, k) else none
  | none => none

/-- `Link.guardElem` at a type whose values are lowered along the type (`Link.gk`). -/
def Link.guardFn (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Option (Ty × LK) :=
  match L.gk R T with
  | some k =>
    let ky := foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)
    if L.guardSort R r T && (rightTy (ontoTy L.τs (L.ontoKf R r) (L.ontoFn R) ky) ky (L.rightKf R r) T &&
        (tagsB (L.sig R) (keysCDatas (dataOf r)) k (lowTy L.τs L.μ T) &&
          finFreeD (dataOf r) (lowTy L.τs L.μ T)))
    then some (lowTy L.τs L.μ T, k) else none
  | none => none

/-- The sort of a parameter of a type `T` whose values a typing symbol guards, and the kind of these
values: the type that `T` is lowered to, for a type of elements (`ekOf`), for a map over keys of a kind
of tables (`Link.guardTab`), and for one whose values are
lowered along the type (`Link.gk`). The parts of the values of the sort that the symbol says nothing
of are all what a value of the input is lowered to, or given by those that it is about (`rightTy`).
The key types of the sort are of the kinds of keys of the kind (`tagsB`), which the symbol needs to
say that the value it finds is of the sort. -/
def Link.guardElem (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) : Option (Ty × LK) :=
  match ekOf L.τ (L.witDs R) T with
  | some k =>
    let ky := foA (L.sig R).eqSorts L.τ (L.witDs R).dom (L.witDs R).nm fun _ => none
    if L.guardSort R r T && (rightTy (ontoTy L.τs (L.ontoData R r) (fun _ => false) ky) ky (L.rightKd R r) T &&
        (tagsB (L.sig R) (keysCDatas (dataOf r)) k (lowTy L.τs L.μ T) &&
          finFreeD (dataOf r) (lowTy L.τs L.μ T)))
    then some (lowTy L.τs L.μ T, k) else none
  | none => (L.guardTab R r T).or (L.guardFn R r T)

/-- `Link.qtyElem` for a type `T` without refinements whose values the typing symbol `g` guards in the
query (`guardedParam`): the symbol is one of `T` up to the names of the variables that it binds, at the
kind of the values of `T`. -/
def Link.qtyGuard (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) (g : Id) : Option (Ty × LK) :=
  if (kA L.τ (L.freeKf R) L.nmE (L.cgFn R) T).isSome &&
      Inox.Lowered.tyEq 100 (erase T) T && L.sortTyped R r T then
    match guardedParam (L.sig R) (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r) [(g, g)] g T,
        L.tys.find? (·.1 == g), L.qk R T with
    | some (.Param _ T', k, some g'), some (_, k1, T1), some k2 =>
      if g' == g && Inox.Lowered.tyEq 100 T' (lowTy L.τs L.μ T) && k1.eqB k && k2.eqB k && tyAlpha T1 T
      then some (T', k) else none
    | _, _, _ => none
  else none

/-- The type `T` without refinements of the typing symbol `g`, the sort of its values in the query and their
kind, where the symbol says of every value of the sort whether it is what a value of `T` is lowered to
(`guardedParam`). -/
def Link.guardTy (L : Link) (R : InputRead) (r : TermSteps) (g : Id) : Option (Ty × Ty × LK) :=
  match L.tys.find? (·.1 == g) with
  | some (_, _, T) =>
    if Inox.Lowered.tyEq 100 (erase T) T then
      match guardedParam (L.sig R) (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r) [(g, g)] g T with
      | some (.Param _ T', k, some g') => if g' == g then some (T, T', k) else none
      | _ => none
    else none
  | none => none

/-- `Link.qtyElem` for a type `T` whose values the typing function `g` of the query (`Link.typFns`) holds
of: it holds of what a value of `T` is lowered to, and of no other value of the datatype of the query. -/
def Link.qtyTypFn (L : Link) (R : InputRead) (r : TermSteps) (T : Ty) (g : Id) : Option (Ty × LK) :=
  if (kA L.τ (L.freeKf R) L.nmE (L.cgFn R) T).isSome &&
      Inox.Lowered.tyEq 100 (erase T) T && L.sortTyped R r T then
    match typFnOf L.typFns T, L.qk R T with
    | some (g', s'), some k =>
      if g' == g && Inox.Lowered.tyEq 100 (.ADTType s' []) (lowTy L.τs L.μ T) &&
          k.eqB (fieldKindOfTy (L.sig R).instOf T)
      then some (.ADTType s' [], k) else none
    | _, _ => none
  else none

/-- Whether the entry `p` of `Link.qe` is that of `Link.qtyElem`, or where it has a typing symbol of
`Link.qtyGuard` or `Link.qtyTypFn`. -/
def Link.qtyOk (R : InputRead) (r : TermSteps) (L : Link) (p : Ty × Ty × LK × Option Id) : Bool :=
  match (match p.2.2.2 with | none => L.qtyElem R r p.1 | some g => (L.qtyGuard R r p.1 g).or (L.qtyTypFn R r p.1 g)) with
  | some (T', k) => Inox.Lowered.tyEq 100 T' p.2.1 && k.eqB p.2.2.1
  | none => false

/-- The datatypes inside of the values of the types `Ts`, at their type arguments, `n` deep, other than
those of `acc`: function values are left out. -/
def datasIn (R : InputRead) : Nat → List (Id × List Ty) → List Ty → List (Id × List Ty)
  | 0, acc, _ | _ + 1, acc, [] => acc
  | n + 1, acc, Ts =>
    let new := (Ts.flatMap (typeDatas 100)).foldl (fun new T => match T with
      | .ADTType s tps =>
        if (acc ++ new).any (fun q => tyEq 100 (.ADTType q.1 q.2) T) then new else new ++ [(s, tps)]
      | _ => new) []
    datasIn R n (acc ++ new) ((new.flatMap fun (s, tps) => R.ctors.flatMap fun
      | .Constructor c s0 _ => if s0 == s then fieldsAt R.ctors R.sorts s tps c else []).filter
        (!isFnTy ·))

/-- The types of the quantifiers in the constraints, after their simplifications, other than those of
`Link.bodyQuants`. -/
def Link.finalQuants (L : Link) (R : InputRead) : List Ty :=
  let Tb := L.bodyQuants R
  let tys := R.final.flatMap fun q => (bodyForalls 100 q).flatMap fun q => param_types q.1
  tys.foldl (fun acc T => if (Tb ++ acc).any (Inox.Lowered.tyEq 100 · T) then acc else acc ++ [T]) []

/-- The link with the types of the quantifiers in the bodies of functions that it pairs with types of
the query. The datatypes inside of these are lowered along the types of their fields, as those with
function values inside are. The types of the quantifiers inside of the constraints are paired too, where
their values already are (`Link.qtyElem`). -/
def Link.withQuantTys (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let Ts := (L.bodyQuants R).filter (!Inox.Lowered.keptTy ·)
  let Tc := (L.finalQuants R).filter (!Inox.Lowered.keptTy ·)
  if Ts.isEmpty && Tc.isEmpty then L else
  let L := if Ts.isEmpty then L else
    let kf := datasIn R 100 L.kf (Ts.filter (!isFnTy ·))
    let kf := filterFix (fun S (p : Id × List Ty) => ({ L with kf := S } : Link).kfOkAt R p.1 p.2)
      (kf.length + 1) kf
    { L with kf }
  let qc := Tc.filterMap fun T => (L.qtyElem R r T).map fun p => (T, p.1, p.2, none)
  if Ts.isEmpty then
    { L with qe := L.qe ++ qc.filter fun q => !L.qe.any fun p => Inox.Lowered.tyEq 100 p.1 q.1 }
  else { L with qe := Ts.filterMap (fun T => (L.qtyElem R r T).map fun p => (T, p.1, p.2, none)) ++ qc }

/-- The functions that the bodies of the quantifiers in the equations and the expressions of the query start
by assuming of a parameter. -/
def quantGuards (r : TermSteps) : List Id :=
  ((r.equations.map bodyOf ++ queryEv r).flatMap fun e => (bodyForalls 100 e).flatMap fun
    | (_, .Implies c _) | (_, .PropImplies c _) => (match c with | .And es => es | c => [c]).filterMap fun
      | Expr.FunctionInvocation g [] [.Variable _] => some g
      | _ => none
    | _ => []).eraseDups

/-- The link with the types of the quantifiers in the bodies of functions whose values a typing symbol or
typing function of the query guards (`quantGuards`), also where all the values of the type are lowerings of values of the
input (`Link.withQuantTys`). -/
def Link.withQuantGuards (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let gs := quantGuards r
  if gs.isEmpty then L else
  let qe := (L.bodyQuants R).filterMap fun T => if Inox.Lowered.keptTy T then none else
    (L.tys.map (·.1) ++ L.typFns.map (·.2.1)).findSome? fun g =>
      if gs.contains g then ((L.qtyGuard R r T g).or (L.qtyTypFn R r T g)).map fun p =>
        (T, p.1, p.2, some g) else none
  { L with qe := qe ++ L.qe.filter fun p => !qe.any fun q => Inox.Lowered.tyEq 100 q.1 p.1 }

/-- `lowerConsWBy` with quantifiers over refinements guarded by their predicates (`lowerForallR`),
or by the typing symbols of the types of their parameters that the query guards them by
(`lowerForallG`, and at the top level `lowerForallGD`, which also takes those of types that mention
variables of the input). -/
def lowerConsW (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id))
    (gs cs : List Expr) (q' : Expr) : Bool :=
  let bs := queryBodies 100 (lamSub L q')
  lowerConsWBy (fun S => lowerForallR S L.lamCode bs 1000) (fun S => lowerForallR S L.lamCode bs 1000)
      R L M gs cs q' ||
    (let γ := guardCalls 100 q'
     lowerConsWBy
      (fun S => orRf
        (lowerForallGD S L.lamCode M L.tys L.tysD (R.vars.map Prod.fst) (L.guardElem R r) (L.freeElem R r) γ
          bs 1000)
        (lowerForallR S L.lamCode bs 1000))
      (fun S => orRf
        (lowerForallG S L.lamCode M L.tys (L.guardElem R r) (L.freeElem R r) γ bs 1000)
        (lowerForallR S L.lamCode bs 1000)) R L M gs cs q')

/-- `lowerOk` up to the guards of the quantifiers of the query: `lowerConsW` of the constraints of
the input under its typings. -/
def lowerOkW (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id)) (q' : Expr) :
    Bool :=
  lowerConsW R r L M (typings R) (lowerInputs R) q'

/-- The expression `q'` of the query is what the quantifier `e` of the input is lowered to, or the
call `e` of a function whose body is a quantifier, where it holds: `lowerConsW` of it alone. -/
def lowerQuant (R : InputRead) (r : TermSteps) (L : Link) (M : List (Id × List Ty × Id))
    (e q' : Expr) : Bool :=
  (match e with
    | .Forall _ _ | .FunctionInvocation _ _ _ => true
    | _ => false) && lowerConsW R r L M [] [e] q'

/-- The conjunct `c` is the predicate of one of the refinements of the type `T` (`refsOf`), with
its variable bound to the lowering of `es`, lowered (`lowersCheck`): where `es` has a value of
`T`, the predicates of all its refinements hold of it. -/
def refTypingOk (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK))
    (es : Expr) (T : Ty) (c : Expr) : Bool :=
  match Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es with
  | some (e', k) => (refsOf 100 T).any fun r =>
    lowersCheck (L.sig R) 1000 (bindCtx (fun _ => none) r.1 (some (e', k))) r.2.2 c .prim
  | none => false

/-- The type of a field of the declared type `U` of a datatype at the type arguments that `σ`
binds to its type parameters: the type argument of a type parameter, or itself where it is an uninterpreted
sort, which `σ` doesn't bind, `U` itself where the
datatype has no type arguments, or `U` with its type parameters replaced by their type arguments
where it is plain over the sorts of `ok` (`Inox.Local.plainTy`) or the type arguments mention no
variable, also in the predicates of its refinements. -/
def fieldTyAt (ok : Id → Bool) (σ : List (Id × Ty)) : Ty → Option Ty
  | .TypeParameter a => some ((σ.lookup a).getD (.TypeParameter a))
  | U => if σ.isEmpty then some U
    else if Inox.Local.plainTy ok (fun a => (σ.lookup a).isSome) U then
      some (Inox.Local.tsubst (fun a => σ.lookup a) U)
    else if σ.all (fun p => closedIn 100 [] p.2) then
      some (Inox.TypeSubst.dsubst (fun a => σ.lookup a) U)
    else none

/-- The sorts of the input without invariants whose fields are plain over them, up to `n` rounds
of removing those whose fields are not. -/
def plainSortsN (cs : List Constructor) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S => plainSortsN cs n (S.filter fun s => cs.all fun
      | .Constructor _ s' fs => s' != s || Inox.Local.plainPs (S.contains ·) fs)

/-- The sorts over which the types of the fields of the unfolded typings may be plain: those that
`plainSortsCheck` accepts, or none. -/
def plainOk (R : InputRead) : Id → Bool :=
  let S := plainSortsN R.ctors R.sorts.length
    (R.sorts.filterMap fun | .Sort s _ inv _ => if inv.isNone then some s else none)
  if Inox.Local.plainSortsCheck R.sorted S then (S.contains ·) else fun _ => false

mutual
/-- The types whose values, as `OfTy` gives them, are made of primitive values, tuples and
constructions of the sorts of `S` alone, where the type parameters of `bd` are of such types: they
hold no function values, sets, bags, maps nor propositions, so that a value of the query that one of
them is lowered to is equal to itself. -/
def structTy (S : List Id) (bd : Id → Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .RoundingModeType | .FPType _ _ | .BVType _ _ => true
  | .TypeParameter a => bd a
  | .RefinementType _ T _ => structTy S bd T
  | .TupleType Ts => structTys S bd Ts
  | .ADTType s Ts => S.contains s && structTys S bd Ts
  | _ => false
/-- `structTy` of each type. -/
def structTys (S : List Id) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => structTy S bd T && structTys S bd Ts
end

/-- The fields of the constructors of the sort `s` are of `structTy` given `S` and the type
parameters of the sort. -/
def structSort (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => cs.all fun
    | .Constructor _ s' fs => s' != s || structTys S (tparams.contains ·) (param_types fs)
  | _ => false

/-- Removes, `n` times, the sorts of `S` that `structSort` doesn't hold of given `S`. -/
def structSortsN (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S => structSortsN cs ss n (S.filter (structSort cs ss S))

/-- The sorts whose fields are of `structTy` given them, or none. -/
def structSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := structSortsN cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if S.all (structSort cs ss S) then S else []

theorem structSorts_spec (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ structSorts cs ss, structSort cs ss (structSorts cs ss) s = true := by
  intro s hs
  unfold structSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

/-- The assumption `c` of the query is the equality of the lowering of `es` with itself, where `es`
is of a datatype `T` whose sort has an equality of its own, as the typing of a free value of such a
sort says that it is its own class: `T` is of `structTy`, and the types of the fields of the
constructors of the input are those that Inox types as `OfTy` does (`Inox.BagInput.ctorsTyOk`). -/
def ownEqTypingOk (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (es : Expr) (T : Ty)
    (c : Expr) : Bool :=
  match c, T with
  | .Equals a b, .ADTType s _ =>
    (match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ _ (some _)) => true
      | _ => false) &&
    Inox.BagInput.ctorsTyOk R.ctors R.sorts && Inox.BagInput.closedOk R.sorts true T &&
    structTy (structSorts R.ctors R.sorts) (fun _ => false) T &&
    (match Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es with
      | some (e'', _) => Inox.Lowered.exprEq 1000 e'' a && Inox.Lowered.exprEq 1000 e'' b
      | none => false)
  | _, _ => false

/-- The assumption `c` of the query is the call of the typing function of `Link.typFns` of the type
`T`, a closed type of a datatype, at the lowering of `es`, at the kind of the values of `T`
(`fieldKindOfTy`), where the fields of the types of the typing functions are of `simpleTy`
(`typFnsSimple`). -/
def typFnLeafOk (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (es : Expr) (T : Ty)
    (c : Expr) : Bool :=
  match c, T with
  | .FunctionInvocation g [] [e'], .ADTType s Ts =>
    closedIn 100 [] T && typFnsSimple R L.typFns &&
      (match Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es, typFnOf L.typFns T with
        | some (e'', k), some (g0, _) =>
          g0 == g && Inox.Lowered.exprEq 1000 e'' e' && LK.eqB k (.data (L.nm s (erase_all Ts)))
        | _, _ => false)
  | _, _ => false

/-- The assumption `c` of the query is one of the typing of the lowering of `es`, an expression of
the input of the type `T`: the call of the typing symbol of `T`, a closed type, or, where `T` is
`{z: B | p}` with `p` a pure predicate on `z` (`pureExprCheck`), `p` at `es`, lowered, or the
predicate of one of the refinements of `T` (`refTypingOk`), or, where `T` is a datatype with an
invariant, the call of the invariant at `es`, lowered, or, where its sort has an equality of its own,
the equality of the lowering with itself (`ownEqTypingOk`), or the call of the typing function of
`T` (`typFnLeafOk`). -/
def leafTypingOk (R : InputRead) (L : Link) (tv : Id → Bool) (Γ : Id → Option (Expr × LK))
    (es : Expr) (T : Ty) (c : Expr) : Bool :=
  ((match c with
    | .FunctionInvocation g [] [e'] =>
      closedIn 100 [] T &&
      (match Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es, L.tys.find? (·.1 == g) with
        | some (e'', k), some (_, k', T') => Inox.Lowered.exprEq 1000 e'' e' && symKind k' k &&
          tyAlpha T' T && L.fnKindOk R T' k
        | _, _ => false)
    | _ => false) ||
  (match T with
  | .RefinementType z B p =>
    npTy true B && Inox.Input.pureExprCheck z p &&
      (Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ
        (substVar z es p)) .any).any (Inox.Lowered.exprEq 1000 · c)
  | _ => false) ||
  refTypingOk R L Γ es T c ||
  (match T with
  | .ADTType s' tps' => match lookup_sort (boolSorts R.funs R.sorts) s' with
    | .Ok (.Sort _ _ (some f) _) =>
      (Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ
        (.FunctionInvocation f tps' [es])) .any).any (Inox.Lowered.exprEq 1000 · c)
    | _ => false
  | _ => false)) ||
  -- the inhabitation of a type parameter, which a Boolean of the query that the link makes true
  -- stands for (`trueVar`)
  (match c, T with
  | .Variable y, .TypeParameter _ => tv y
  | _, _ => false) ||
  ownEqTypingOk R L Γ es T c ||
  typFnLeafOk R L Γ es T c

/-- A value of the constructor `cI` at the type arguments `θ` that is lowered at the kind `k` is
lowered to the constructor of this instance: `k` is the kind of the instance, or the datatype has
one instance alone. -/
def instKind (R : InputRead) (L : Link) (k : LK) (cI : Id) (θ : List Ty) : Bool :=
  match k with
  | .data i => match (L.sig R).kinds cI θ with
    | some (j, _) => i == j
    | none => false
  | _ => ((L.sig R).ctors1 cI).isSome

/-- The value of the condition `g` of the query where the value of the expression `es` of the
input is a construction of the constructor `cI` at the type arguments `θ`: `g` is a literal, or
tests the constructor of the lowering of `es`. -/
def testAt (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK))
    (es : Expr) (cI : Id) (θ : List Ty) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .IsConstructor y' c' =>
    match Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es, (L.sig R).ctors cI θ with
    | some (e, k), some c'' =>
      if Inox.Lowered.exprEq 1000 e y' && Sub k .any && instKind R L k cI θ then
        some (c'' == c')
      else none
    | _, _ => none
  | _ => none

/-- The dispatcher `g` takes one code for each function value: the query quantifies over no function
values of its type. -/
def Link.oneAt (L : Link) (R : InputRead) (g : Id) : Bool := !L.jfTy (erase (L.dTy R g))

/-- The datatypes of the input that hold function values of the dispatchers of `oneAt` only. -/
def Link.oneList (L : Link) (R : InputRead) : List Id :=
  L.keptList R (Inox.Lowered.Own.codesIn (L.oneAt R))

/-- The function values inside the values of the kind `k` have one code each. -/
def Link.oneK (L : Link) (R : InputRead) (k : LK) : Bool :=
  Inox.Lowered.Own.codesIn (L.oneAt R) (L.oneList R).contains k

/-- The query compares the values that a value of the kind `k` is lowered to in two places as equal: they are one
value (`Link.detK`), or sets, maps, datatypes and tuples whose function values have one code each. -/
def Link.oneLow (L : Link) (R : InputRead) (k : LK) : Bool :=
  L.detK R k || L.oneK R k && clK (L.sig R).eqSorts (L.sig R).clSorts k

/-- The conditions `g` and `g'` of the query say of the value of the path of the definition that it is
empty, and what its parts make it, where the kinds of the parts are of `clK`, with function values
inside: the path, and the variables of the definition, are lowered to the sides of the equations, as
`chk` finds it. What one value is lowered to in two places is equal where each function value inside
has one code at its dispatcher, which `one` says of its kind. -/
def partLowOf (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK))
    (chk : Expr → Expr → LK → Bool) (one : LK → Bool) (d : PartDef) (g g' : Expr) : Bool :=
  match d, g, g' with
  | .set p e rest _, .Equals q (.FiniteSet [] _), .Equals q' (.SetUnion s r) =>
    match Γ rest, Inox.Lowered.Own.oneElem s with
    | some (_, .mset A ke), some e' =>
      one ke && clK (L.sig R).eqSorts (L.sig R).clSorts ke && chk p q (.mset A ke) &&
        chk p q' (.mset A ke) && chk (.Variable rest) r (.mset A ke) && chk (.Variable e) e' ke
    | _, _ => false
  | .map p k v d rest _ _, .Equals q (.FiniteMap [] δ _ _), .Equals q' (.MapUpdated r k' v') =>
    match Γ rest with
    | some (_, .mmap A B kk kw) =>
      one (.mmap A B kk kw) && clK (L.sig R).eqSorts (L.sig R).clSorts (.mmap A B kk kw) &&
        chk p q (.mmap A B kk kw) && chk p q' (.mmap A B kk kw) &&
        chk (.Variable rest) r (.mmap A B kk kw) && chk (.Variable k) k' kk &&
        chk (.Variable v) v' kw && chk (.Variable d) δ kw
    | _ => false
  | _, _, _ => false

/-- The variable `e` of the input is lowered to `q`, of the kind `k`, by the context. -/
def ctxLow (Γ : Id → Option (Expr × LK)) (e q : Expr) (k : LK) : Bool :=
  match e with
  | .Variable x => (Γ x).any fun (q', k') => Inox.Lowered.exprEq 1000 q' q && k'.eqB k
  | _ => false

/-- `partLowOf` of the lowerings of any path, where the query quantifies over no function values of
the types of those inside (`Link.oneK`), and of a path that is a variable, whatever the query
quantifies over: the values of the variables are lowered to the codes of the function values
themselves, of which each has one. -/
def partLow (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (d : PartDef) (g g' : Expr) :
    Bool :=
  partLowOf R L Γ (lowersCheck (L.sig R) 1000 Γ) (L.oneK R) d g g' ||
    partLowOf R L Γ (ctxLow Γ) (fun _ => true) d g g'

/-- The conditions `g` and `g'` of the query say of the value of the path of the definition that it is
empty, and what its parts make it: they are the lowerings of the equations of the input, where the
values of its type can be compared, or those of `partLow`. -/
def partEqs (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (d : PartDef) (g g' : Expr) :
    Bool :=
  (foTy R.sorts (foSorts R.ctors R.sorts) (erase d.ty) &&
    keyCTy (keySorts R.ctors R.sorts) true (erase d.ty) && match d with
    | .set p e rest U =>
      lowersCheck (L.sig R) 1000 Γ (.Equals p (.FiniteSet [] U)) g .prim &&
      lowersCheck (L.sig R) 1000 Γ (.Equals p
        (.SetUnion (.SetAdd (.FiniteSet [] U) (.Variable e)) (.Variable rest))) g' .prim
    | .map p k v d rest K V =>
      lowersCheck (L.sig R) 1000 Γ (.Equals p (.FiniteMap [] (.Variable d) K V)) g .prim &&
      lowersCheck (L.sig R) 1000 Γ (.Equals p
        (.MapUpdated (.Variable rest) (.Variable k) (.Variable v))) g' .prim) ||
  partLow R L Γ d g g'

/-- The assumption `a` of the query is the typing of a set or a map of the type `T` of the input
unfolded at the parts of the definition `d`: it is empty, or it is made of the parts, whose
typings are those that `rec` accepts of the expressions and the types that it is given. -/
def partGuard (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK))
    (rec : Expr → Ty → Expr → Bool) (T : Ty) (d : PartDef) (a : Expr) : Bool :=
  match d, T with
  | .set p e rest U, .SetType W => match a with
    | .IfExpr g (.BooleanLiteral true) (.Assume g' b) =>
      partEqs R L Γ (.set p e rest U) g g' &&
      (conjsOf b).all fun c => rec (.Variable e) W c || rec (.Variable rest) T c
    | _ => false
  | .map p k v d rest K V, .MapType A B => rec (.Variable d) B a || match a with
    | .IfExpr g (.BooleanLiteral true) (.Assume g' b) =>
      partEqs R L Γ (.map p k v d rest K V) g g' &&
      (conjsOf b).all fun c => rec (.Variable k) A c || rec (.Variable v) B c ||
        rec (.Variable rest) T c
    | _ => false
  | _, _ => false

/-- The number of fields that the path `es` selects, one of another. -/
def fieldSels : Expr → Nat
  | .ADTSelector a _ => fieldSels a + 1
  | .TupleSelect a _ => fieldSels a
  | _ => 0

/-- A bound of the number of fields that an expression in `e` selects one of another, `n` deep: 1000
for the expressions that bind variables. -/
def fieldDepth : Nat → Expr → Nat
  | 0, _ => 1000
  | n + 1, e =>
    let all (es : List Expr) : Nat := es.foldl (fun m a => max m (fieldDepth n a)) 0
    match e with
    | .ADTSelector a _ => fieldDepth n a + 1
    | .Variable _ | .BooleanLiteral _ | .IntegerLiteral _ => 0
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | .Forall _ b | .Lambda _ b => fieldDepth n b
    | .And es | .Or es | .PropAnd es | .PropOr es => all es
    | .Not a | .PropNot a => fieldDepth n a
    | .Implies a b | .PropImplies a b | .PropEquals a b | .PropAssume a b | .Assume a b
    | .Equals a b | .Let _ a b => all [a, b]
    | .IfExpr c a b | .PropIf c a b => all [c, a, b]
    | e => match Inox.Halts.subs e with
      | some es => all es
      | none => 1000

/-- The expression `e'` has the subexpression `e`, or one with binders, or is more than `n` levels
deep. -/
def hasSub (e : Expr) : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e' => Inox.Lowered.exprEq 1000 e e' || match e' with
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => hasSub e n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => es.any (hasSub e n)
    | .Variable _ | .BooleanLiteral _ | .IntegerLiteral _ => false
    | e' => match kids e' with
      | some (_, es) => es.any (hasSub e n)
      | none => true

/-- `a` has a variable as a branch of a conditional or as a conjunct, to the depth `n`: such as the
inhabitation of a type parameter (`trueVar`), which the typing of a part of this type is. -/
def boolLeaf : Nat → Expr → Bool
  | 0, _ => false
  | _ + 1, .Variable _ => true
  | n + 1, .And as => as.any (boolLeaf n)
  | n + 1, .IfExpr _ a b => boolLeaf n a || boolLeaf n b
  | _ + 1, _ => false

/-- The assumption `a` of the query may be about the value of the expression `es` of the input: it is
a literal, it has a variable of `boolLeaf`, or it has the lowering of `es`, as the typings of its parts
have. The paths to the parts of a value of a recursive datatype are not followed further than those that `a` has. -/
def aboutPath (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (es a : Expr) : Bool :=
  match a, Inox.Lowered.lower (L.sig R) L.lamCode 1000 Γ es with
  | .BooleanLiteral _, _ => true
  | _, some (e, _) => hasSub e 100 a || boolLeaf 100 a
  | _, none => true

/-- The assumption `a` of the query is a conjunction, or a conditional on the test of the constructor of
`κ` at the expression `es` of the input. As the typing of a value of the type `T` at `es`, it is read as
such (`unfTypingOk`), and not as the typing of a part of the value: each of its conjuncts would be, and
no typing of a part tests the constructor of the value. Reading it as both would take time exponential in
the depth to which the typing is unfolded. -/
def splitsHere (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (es : Expr) (T : Ty)
    (κ : Option (Id × List Param)) : Expr → Bool
  | .And _ => true
  | .IfExpr g _ _ => match κ, T with
    | some (cI, _), .ADTType _ tps => (testAt R L Γ es cI (erase_all tps) g).isSome
    | _, _ => false
  | _ => false

/-- The assumption `a` of the query holds where the value of the expression `es` of the input is
of the type `T`, and a construction of the constructor and of the fields of `κ` where there is
one: `a` is the typing of `T` unfolded, to any depth. It is a typing of `leafTypingOk`, a
conjunction of such assumptions, or one of the typing of the type that `T` refines, of a component
where `T` is a tuple type, and, where `T` is a datatype, it is one for each constructor of the
datatype: the branch that is taken where the value is of this constructor (`testAt`), or the
typing of a field, at the type arguments of `T` (`fieldTyAt`). Fields are only tried down to the
depth at which `a` selects them (`fieldDepth`): the paths into a recursive datatype are exponentially
many. Where `T` is a type of sets or maps and `es` the path of a definition of `ps`, it is one
unfolded at its parts (`partGuard`). -/
def unfTypingOk (R : InputRead) (L : Link) (tv : Id → Bool) (Γ : Id → Option (Expr × LK)) (ps : List PartDef) :
    Nat → Expr → Ty → Option (Id × List Param) → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, es, T, κ, a => aboutPath R L Γ es a && (
    leafTypingOk R L tv Γ es T a ||
    (match a with
      | .BooleanLiteral b => b
      | .And as => as.all (unfTypingOk R L tv Γ ps n es T κ)
      | .IfExpr g a1 a2 => match κ, T with
        | some (cI, _), .ADTType _ tps => match testAt R L Γ es cI (erase_all tps) g with
          | some b => unfTypingOk R L tv Γ ps n es T κ (if b then a1 else a2)
          | none => false
        | _, _ => false
      | _ => false) ||
    (!splitsHere R L Γ es T κ a && match T, κ with
      | .RefinementType _ B _, _ => unfTypingOk R L tv Γ ps n es B κ a
      | .TupleType Ts, _ => (List.range Ts.length).any fun i => match Ts[i]? with
        | some U => unfTypingOk R L tv Γ ps n (.TupleSelect es (i + 1)) U none a
        | none => false
      | .SigmaType Ps U, _ => (List.range (Ps.length + 1)).any fun i =>
        match (param_types Ps ++ [U])[i]? with
        | some V => unfTypingOk R L tv Γ ps n (.TupleSelect es (1 + i)) V none a
        | none => false
      | .ADTType s _, none => R.ctors.all fun
        | .Constructor cI s' fs => s' != s || unfTypingOk R L tv Γ ps n es T (some (cI, fs)) a
      | .ADTType s tps, some (_, fs) => decide (fieldSels es ≤ fieldDepth 1000 a) && fs.any fun
        | .Param sel _ => match (fieldTy fs sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps)) with
          | some U => unfTypingOk R L tv Γ ps n (.ADTSelector es sel) U none a
          | none => false
      | _, _ => false) ||
    ps.any (fun d => Inox.Lowered.exprEq 1000 d.path es &&
      partGuard R L Γ (fun e U c => unfTypingOk R L tv Γ ps n e U none c) T d a))

/-- The Boolean variable `y` of the query that the link makes true: matched with no variable of the
input, witnessing nothing, standing for the truth of no quantifier (`Link.tv`) and negated nowhere
in the query, such as the inhabitation of a type parameter of the input (`tp_is_empty`). -/
def trueVar (R : InputRead) (r : TermSteps) (L : Link) (y : Id) : Bool :=
((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) &&
    L.pre y == none && ((L.wkeys R).lookup y).isNone && (L.tv.lookup y).isNone && !L.swPart y &&
    !negated (queryOf r.tuples (appIds r) r.query) y

/-- The conjunct `c` is the predicate of one of the refinements of the type `T` (`refsOf`), with
its variable bound to the expression `e'` of the query, of the kind `k`, lowered
(`lowersCheck`). -/
def refTypingAt (R : InputRead) (L : Link) (e' : Expr) (k : LK) (T : Ty) (c : Expr) : Bool :=
  (refsOf 100 T).any fun r => lowersCheck (L.sig R) 1000 (bindCtx (fun _ => none) r.1 (some (e', k))) r.2.2 c .prim

/-- The type `U` is that of the integers, refined. -/
def intRefTy : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .IntegerType => true
  | n + 1, .RefinementType _ B _ => intRefTy n B
  | _ + 1, _ => false

/-- The typing of a variable `x` of the input of a set of integers, refined, unfolded at its
element `e` and its rest `rest` that `L.sd` names for it, and that the variables of the query
`Γs` type: `(ite (= x' ∅) true (assume (= x' (∪ {e} rest)) b))`, where `x'` is the lowering of
`x`, and each conjunct of `b` is the predicate of a refinement of the type of the elements at `e`
(`refTypingAt`), or the call of the typing symbol of the type of `x` on `rest`. -/
def setTypingAsm (R : InputRead) (L : Link) (Γs : List (Id × Ty)) : Expr → Bool
  | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
      (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
        (.Variable rest))) b) =>
    q' == q && e != rest &&
    (Γs.lookup e matches some .IntegerType) && (Γs.lookup rest matches some (.SetType .IntegerType)) &&
    L.pre e == none && L.pre rest == none && ((L.wkeys R).lookup e).isNone &&
    ((L.wkeys R).lookup rest).isNone && (L.lc.lookup e).isNone && (L.lm.lookup rest).isNone &&
    match L.sd.find? (·.2.1 == e), L.sd.find? (·.2.2 == rest) with
    | some (x, _, rest0), some (x', _, _) => rest0 == rest && x' == x &&
      match R.vars.lookup x with
      | some T => match R.tyOf x T with
        | .SetType U => intRefTy 100 U &&
          (match L.ctx R x with
            | some (.Variable q0, .mset (some .IntegerType) .int) => q0 == q
            | _ => false) &&
          (conjsOf b).all fun c => refTypingAt R L (.Variable e) .int U c ||
            (match c with
              | .FunctionInvocation g [] [.Variable rest'] => rest' == rest &&
                (match L.tys.find? (·.1 == g) with
                  | some (_, .mset (some .IntegerType) .int, T') => Inox.Lowered.tyEq 100 T' (.SetType U)
                  | _ => false)
              | _ => false)
        | _ => false
      | none => false
    | _, _ => false
  | _ => false

/-! ### The parts of the sets that witness parameters of quantifiers -/

/-- The assumption `a` of the query is the typing of a set of the type `T` of the input, of elements
of any type, that the variable `y` of the query, of the kind `k`, has the value of, unfolded at the
parts that `L.sw` names for `y`: `(ite (= y ∅) true (assume (= y (∪ {e} rest)) b))`, where each
conjunct of `b` is a typing of `leafTypingOk` of the type of the elements at `e`, or of `T` at `rest`,
as variables of the input that are lowered to themselves. The value of `e` is one of those of the set,
and that of `rest` is the set itself (`swVal`), so that `y` is `{e} ∪ rest`. The three are variables of
the query (`qv`). -/
def swTyping (R : InputRead) (L : Link) (tv qv : Id → Bool) (Γ : Id → Option (Expr × LK)) (y : Id)
    (k : LK) (T : Ty) (a : Expr) : Bool :=
  match a, k, T with
  | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
      (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
        (.Variable rest))) b), .mset _ ke, .SetType U =>
    q == y && q' == y && e != rest && e != y && rest != y && qv y && qv e && qv rest &&
    L.pre e == none && L.pre rest == none && ((L.wkeys R).lookup e).isNone &&
    ((L.wkeys R).lookup rest).isNone &&
    L.sw.any (fun t => t.1 == y && t.2.2.1 == e && t.2.2.2 == rest) &&
    (conjsOf b).all fun c =>
      leafTypingOk R L tv (bindCtx Γ e (some (.Variable e, ke))) (.Variable e) U c ||
      leafTypingOk R L tv (bindCtx Γ rest (some (.Variable rest, k))) (.Variable rest) T c
  -- the unfolding that names the rest only, `(ite (= y ∅) true b)`, as that of a counterexample
  | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true) b, .mset _ _, .SetType _ =>
    q == y && L.sw.any fun t => t.1 == y && t.2.2.1 != t.2.2.2 && t.2.2.2 != y &&
      qv y && qv t.2.2.2 && L.pre t.2.2.2 == none && ((L.wkeys R).lookup t.2.2.2).isNone &&
      (conjsOf b).all fun c =>
        leafTypingOk R L tv (bindCtx Γ t.2.2.2 (some (.Variable t.2.2.2, k))) (.Variable t.2.2.2) T c
  | _, _, _ => false

/-- A value of the type `T` of the query: the default of a type of `keptTy`, or a tuple of them. -/
def qDflt : Ty → Option Value
  | .TupleType Ts => if Ts.all keptTy then some (.TupleV (Ts.map dflt)) else none
  | T => if keptTy T then some (dflt T) else none


/-- `T` where it mentions no variable (`closedIn`). -/
def pathClosedTy (T : Ty) : Option Ty := if closedIn 100 [] T then some T else none

/-- The sort `s` has as many type parameters as there are types in `tps`. -/
def sortArgsOk (ss : List ADTSort) (s : Id) (tps : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == tps.length
  | _ => false

/-- The type of the field `sel` of the values of the sort `s` at the type arguments `tps`: that
of each of its constructors, at these type arguments (`fieldTyAt`), where they all have the field
at one type. -/
def pathSelTy (R : InputRead) (s : Id) (tps : List Ty) (sel : Id) : Option Ty :=
  let tyOf : Constructor → Option Ty := fun
    | .Constructor _ _ fs => (fieldTy fs sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps))
  match R.ctors.findSome? (fun | k@(.Constructor _ s' _) => if s' == s then tyOf k else none) with
  | some T =>
    if R.ctors.all (fun
        | k@(.Constructor _ s' _) => s' != s || (tyOf k).any (Inox.Lowered.tyEq 1000 · T)) &&
        sortArgsOk R.sorts s tps then
      some T else none
  | none => none

/-- The types of the components of a type of tuples, dependent or not. -/
def partTys : Ty → Option (List Ty)
  | .TupleType ts => some ts
  | .SigmaType ps U => some (param_types ps ++ [U])
  | _ => none

/-- The first `j` of the parameters `ps` of a dependent tuple, whose first is its component `k`,
with the selections of their values from the tuple `a`: the last parameter is the first. -/
def sigDeps (a : Expr) : Nat → Int → List Param → List (Id × Expr)
  | j + 1, k, .Param x _ :: ps => sigDeps a j (k + 1) ps ++ [(x, .TupleSelect a k)]
  | _, _, _ => []

/-- The parameters that the type of the component `i` of the tuple `a` of the type `T` may mention,
with the selections of their values: those of the components before it in a dependent tuple. -/
def compDeps (a : Expr) (i : Int) : Ty → List (Id × Expr)
  | .SigmaType ps _ => sigDeps a (i - 1).toNat 1 ps
  | _ => []

/-- The type of a path of the input, an expression `p` that selects components of a variable of
the input, of tuples, dependent or not, and of values of datatypes, refined or not, within `n`
steps: that of the variable (`InputRead.tyOf`) or of the component. The type may mention the
variables of the input, and the parameters of the dependent tuples that `p` selects from, given
with the paths of their values. The type of a datatype whose fields `p` selects mentions none. -/
def depTy (R : InputRead) : Nat → Expr → Option (Ty × List (Id × Expr))
  | 0, _ => none
  | n + 1, p => match p with
    | .Variable x => (R.vars.lookup x).map fun T0 => (R.tyOf x T0, [])
    | .TupleSelect a i => match depTy R n a with
      | some (T, δ) => match partTys (stripRefs T) with
        | some ts =>
          if 1 ≤ i then (ts[(i - 1).toNat]?).map fun U => (U, compDeps a i (stripRefs T) ++ δ)
          else none
        | none => none
      | none => none
    | .ADTSelector a sel => match (depTy R n a).bind fun t => pathClosedTy (stripRefs t.1) with
      | some (.ADTType s tps) => ((pathSelTy R s tps sel).bind pathClosedTy).map fun T => (T, [])
      | _ => none
    | _ => none

/-- The type of a path of the input (`depTy`), where it mentions no variable. -/
def pathTy (R : InputRead) (n : Nat) (p : Expr) : Option Ty :=
  (depTy R n p).bind fun t => pathClosedTy t.1

/-- The selections of the components of the path `p` of the input. -/
def pathSels (R : InputRead) (p : Expr) : List Expr :=
  match (depTy R 1000 p).map fun t => stripRefs t.1 with
  | some (.ADTType s _) => R.ctors.flatMap fun
    | .Constructor _ s' fs => if s' == s then fs.map fun | .Param f _ => .ADTSelector p f else []
  | some T => match partTys T with
    | some ts => (List.range ts.length).map fun i => .TupleSelect p (i + 1)
    | none => []
  | none => []

/-- The paths of the input from the path `p`: `p` and those that select components of it, within `n`
selections. -/
def pathsFrom (R : InputRead) : Nat → Expr → List Expr
  | 0, p => [p]
  | n + 1, p => p :: (pathSels R p).flatMap (pathsFrom R n)

/-- The expression `e` selects components of a variable of `xs`. -/
def pathOn (xs : List Id) : Expr → Bool
  | .Variable x => xs.contains x
  | .TupleSelect a _ | .ADTSelector a _ => pathOn xs a
  | _ => false

/-- The expression `e` with the paths of `δ` in place of their variables, the first ones first. -/
def depSubst : List (Id × Expr) → Expr → Option Expr
  | [], e => some e
  | (x, p) :: δ, e => (Inox.Simplified.subst x p 1000 e).bind (depSubst δ)

/-- The variables of `δ` are none of the input, and their values are paths of the input that have
types (`depTy`): `depSubst` gives an expression over the variables of the input. -/
def depsOn (R : InputRead) (δ : List (Id × Expr)) : Bool :=
  δ.all fun d => !(R.vars.map Prod.fst).contains d.1 && pathOn (R.vars.map Prod.fst) d.2 &&
    (depTy R 1000 d.2).isSome

/-- The refinements of the types of the paths of the input (`pathsFrom`, within three selections)
hold of their values: the predicates, which are Booleans, with the path in place of their variable, and,
in the type of a component of a dependent tuple, with the paths of the components before it in place of
the parameters that the type mentions (`depTy`). -/
def pathTypings (R : InputRead) : List Expr :=
  R.vars.flatMap fun (x, _) => (pathsFrom R 3 (.Variable x)).flatMap fun p =>
    match depTy R 1000 p with
    | some (T, δ) =>
      if pathOn (R.vars.map Prod.fst) p && depsOn R δ && (refsOf 100 T).all fun r =>
          boolExpr R.funs r.2.2 then
        (refsOf 100 T).filterMap fun r =>
          (Inox.Simplified.subst r.1 p 1000 r.2.2).bind (depSubst δ)
      else []
    | none => []

/-- The expressions that hold where the constraints of the input do: the typings of its variables
(`typings`) and of their components (`pathTypings`), and the constraints. -/
def InputRead.heldFacts (R : InputRead) : List Expr := typings R ++ pathTypings R ++ R.final

/-- The path `p` is lowered, where `Γ` gives the variables, to the expression `e` of the query, of a
kind that `ok` accepts. -/
def pathLowers (L : Link) (S : Inox.Lowered.LSig) (Γ : Id → Option (Expr × LK)) (ok : LK → Bool)
    (p e : Expr) : Bool :=
  match Inox.Lowered.lower S L.lamCode 1000 Γ p with
  | some (e', k) => Inox.Lowered.exprEq 1000 e' e && ok k
  | none => false

/-- The paths of the input that are lowered, where `Γ` gives its variables, to the expression `e` of
the query: the variables, and, where `e` is a selection, those of the components of the paths that
what it selects from is the lowering of, within `n` selections. -/
def pathsTo (R : InputRead) (L : Link) (S : Inox.Lowered.LSig) (Γ : Id → Option (Expr × LK)) :
    Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => ((R.vars.map fun (x, _) => Expr.Variable x) ++ (match e with
    | .ADTSelector a _ | .TupleSelect a _ => (pathsTo R L S Γ n a).flatMap (pathSels R)
    | _ => [])).filter fun p => pathLowers L S Γ (fun _ => true) p e

/-- The expression `e` of the query is the lowering, where `Γ` gives the variables of `R`, of a path
of them of the type of the typing symbol `g`, of a kind that `ok` accepts for this type, whose call
at `e` then holds. -/
def pathTypedIn (R : InputRead) (ok : Ty → LK → Bool) (L : Link) (S : Inox.Lowered.LSig)
    (Γ : Id → Option (Expr × LK)) (g : Id) (e : Expr) : Bool :=
  match L.tys.find? (·.1 == g) with
  | some (_, k, T) => (pathsTo R L S Γ 1000 e).any fun p =>
    (pathTy R 1000 p).any (Inox.Lowered.tyEq 1000 · T) &&
      pathLowers L S Γ (fun k' => symKind k k' && ok T k') p e
  | none => false

/-- `pathTypedIn` of the paths of the input. -/
def pathTypedAsm (R : InputRead) (L : Link) (g : Id) (e : Expr) : Bool :=
  pathTypedIn R (L.fnKindOk R) L (L.sig R) (L.ctx R) g e

/-- The input whose only variable is `y`, of the type `T`. -/
def InputRead.only (R : InputRead) (y : Id) (T : Ty) : InputRead :=
  { R with vars := [(y, T)], funTys := [] }

/-- What gives the variables of the input, and `y`, a variable of the query that witnesses a
parameter of a quantifier of the type `T`, as itself. -/
def Link.witCtx (L : Link) (R : InputRead) (y : Id) (T : Ty) : Id → Option (Expr × LK) :=
  wctxK (L.witDK R) (L.ctx R) (L.wits R) [(y, y)] [.Param y T]

/-- The variables and the paths of their values of `a` and of `b` are the same. -/
def depsEq : List (Id × Expr) → List (Id × Expr) → Bool
  | [], [] => true
  | (x, e) :: a, (y, f) :: b => x == y && Inox.Lowered.exprEq 1000 e f && depsEq a b
  | _, _ => false

/-- The expression `e` of the query is the lowering, where `Γ` gives the variables of `R`, of a path
of them whose type mentions variables, that of the typing symbol `g` (`Link.tysD`), of a kind that
`ok` accepts for this type. -/
def depTypedIn (R : InputRead) (ok : Ty → LK → Bool) (L : Link) (S : Inox.Lowered.LSig)
    (Γ : Id → Option (Expr × LK)) (g : Id) (e : Expr) : Bool :=
  (L.tys.find? (·.1 == g)).isNone && match L.tysD.find? (·.1 == g) with
  | some (_, k, T, δ) => (pathsTo R L S Γ 1000 e).any fun p =>
    (depTy R 1000 p).any (fun t => Inox.Lowered.tyEq 1000 t.1 T && depsEq t.2 δ) &&
      pathLowers L S Γ (fun k' => symKind k k' && ok T k') p e
  | none => false

/-- The type `T` mentions variables of the input and those that `δ` gives paths of the input. -/
def depsScoped (R : InputRead) (T : Ty) (δ : List (Id × Expr)) : Bool :=
  (δ.all fun d => pathOn (R.vars.map Prod.fst) d.2) &&
    (Inox.Joined.fvT T).all fun x => (δ.map Prod.fst ++ R.vars.map Prod.fst).contains x

/-- `depTypedIn` of the paths of the input: the call of the typing symbol `g` at `e` holds where the
graph reads its type at the values of the input (`Link.inBs`). -/
def depTypedAsm (R : InputRead) (L : Link) (g : Id) (e : Expr) : Bool :=
  (L.tysD.find? (·.1 == g)).any (fun t => depsScoped R t.2.2.1 t.2.2.2) &&
    depTypedIn R (L.fnKindOk R) L (L.sig R) (L.ctx R) g e

/-- `pathTypedIn` of the paths of a variable `y` of the query that witnesses a parameter, of closed
type, of a negated quantifier that is a conjunct of a constraint of the input (`adtWitOk`): the
witness is then a value of that type. The type of the path, such as that of a component of a
dependent tuple, may mention the components before it (`depTypedIn`), which the graph then reads in
the witness (`Link.inBs`). -/
def witTypedAsm (R : InputRead) (L : Link) (g : Id) (e : Expr) : Bool :=
  (L.wkeys R).any fun (y, T) => adtWitOk R L y && closedIn 100 [] T &&
    (pathTypedIn (R.only y T) (L.fnKindOk R) L (L.sig R) (L.witCtx R y T) g e ||
      (R.vars.lookup y).isNone &&
        depTypedIn (R.only y T) (L.fnKindOk R) L (L.sig R) (L.witCtx R y T) g e)

/-- Whether an expression of the query holds where a variable of the input, in a context, has a value
of a type: it is the typing of the variable, unfolded (`unfTypingOk`), one that holds of a witness
of the query (`witTypedAsm`), or the typing of a set that the variable of the query of the variable
has the value of, unfolded at the parts of the set (`swTyping`). -/
def typGuards (R : InputRead) (r : TermSteps) (L : Link) : TypGuards :=
  fun Γ x T a => unfTypingOk R L (trueVar R r L) Γ [] 40 (.Variable x) T none a || (match a with
    | .FunctionInvocation g [] [e] => witTypedAsm R L g e
    | _ => false) || (match Γ x with
    | some (.Variable y, k) => swTyping R L (trueVar R r L)
        (fun z => (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z)) Γ y k T a
    | _ => false)

/-- The typing symbol `g` of the link holds of the variable `q` of the query: `q` is the lowering of
a variable of the input, and `g` is the typing symbol of its type with refinements that the
constraints of the input state (`refinedTy`), which mention no other variable. -/
def refTypedAsm (R : InputRead) (L : Link) (g q : Id) : Bool :=
  R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => closedIn 100 [] (R.tyOf x T) &&
      (match L.ctx R x, L.tys.find? (·.1 == g) with
        | some (.Variable q', k), some (_, k', T') =>
          q' == q && symKind k' k && L.fnKindOk R T' k &&
            (refinedTy (R.query.flatMap (conjs 1000)) x (R.tyOf x T) T').any (closedIn 100 [])
        | _, _ => false)
    | none => false

/-- An assumption of the query that holds where its variables are the lowerings of those of a
solution of the input: the call of a typing symbol on a variable that it types
(`Link.typedVars`, `fnTypedAsm`, `refTypedAsm`) or on the lowering of a path of the input, or of a witness, of its
type (`pathTypedAsm`, `depTypedAsm`, `witTypedAsm`), the typing of a variable of the input of a
closed type, unfolded to any depth (`unfTypingOk`), or that of a variable of a set
(`setTypingAsm`). -/
def typedAsm (R : InputRead) (L : Link) (Γs : List (Id × Ty)) (a : Expr) : Bool :=
  (match a with
    | .FunctionInvocation g [] [.Variable q] =>
      (L.typedVars R).contains (q, g) || fnTypedAsm R L g q || refTypedAsm R L g q
    | _ => false) ||
  (match a with
    | .FunctionInvocation g [] [e] =>
      pathTypedAsm R L g e || witTypedAsm R L g e || depTypedAsm R L g e
    | _ => false) ||
  (R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => closedIn 100 [] (R.tyOf x T) &&
      unfTypingOk R L (fun _ => false) (L.ctx R) L.parts 40 (.Variable x) (R.tyOf x T) none a
    | none => false) ||
  setTypingAsm R L Γs a

/-- `typedAsm`, which computes the context of the variables of the input once. -/
def typedAsmOnce (R : InputRead) (L : Link) (Γs : List (Id × Ty)) (a : Expr) : Bool :=
  (match a with
    | .FunctionInvocation g [] [.Variable q] =>
      (L.typedVars R).contains (q, g) || fnTypedAsm R L g q || refTypedAsm R L g q
    | _ => false) ||
  (match a with
    | .FunctionInvocation g [] [e] =>
      pathTypedAsm R L g e || witTypedAsm R L g e || depTypedAsm R L g e
    | _ => false) ||
  (let tab := L.ctxTab R
  R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => closedIn 100 [] (R.tyOf x T) &&
      unfTypingOk R L (fun _ => false) (tabAt tab (L.ctx R)) L.parts 40 (.Variable x) (R.tyOf x T) none a
    | none => false) ||
  setTypingAsm R L Γs a

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem typedAsm_eq_once : @typedAsm = @typedAsmOnce := by
  funext R L Γs a
  simp only [typedAsm, typedAsmOnce, Link.ctxTab, tabAt_eq]

/-- `typedAsm`, given how the link lowers the variables of the input (`Link.ctx`). -/
def typedAsmGiven (Γ : Id → Option (Expr × LK)) (R : InputRead) (L : Link) (Γs : List (Id × Ty)) (a : Expr) : Bool :=
  (match a with
    | .FunctionInvocation g [] [.Variable q] =>
      (L.typedVars R).contains (q, g) || fnTypedAsm R L g q || refTypedAsm R L g q
    | _ => false) ||
  (match a with
    | .FunctionInvocation g [] [e] =>
      pathTypedAsm R L g e || witTypedAsm R L g e || depTypedAsm R L g e
    | _ => false) ||
  (R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => closedIn 100 [] (R.tyOf x T) &&
      unfTypingOk R L (fun _ => false) Γ L.parts 40 (.Variable x) (R.tyOf x T) none a
    | none => false) ||
  setTypingAsm R L Γs a

/-- The expression `q'` of the query is accepted by `ok` under assumptions that hold, those of
`hd`, within `n` of them: an assumption that holds, or the conjunction of one with
another assumption `c`, `(assume (and a c) b)`, which holds where `(assume c b)` does. -/
def typedAsmsOk (hd ok : Expr → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .Assume a b => hd a && (ok b || typedAsmsOk hd ok n b) ||
    (match a with
      | .And [a1, c] => hd a1 && (ok (.Assume c b) || typedAsmsOk hd ok n (.Assume c b))
      | _ => false)
  | _ + 1, _ => false

/-- The equality of a variable of `Γs` with itself, at a first-order type of `P` whose values
are type-checked closures where they are typed (`tcvTy`): the semantics compares such values by
their normal forms, so it holds wherever the variable has a value of its type. -/
def reflGuard (P : Program) (Γs : List (Id × Ty)) : Expr → Bool
  | .Equals (.Variable x) (.Variable y) => x == y && match Γs.lookup x with
    | some T => foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) &&
        foKeys (pCs P) (pSs P) (erase T) && tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T)
    | none => false
  | _ => false

/-- The condition `g'` of an assumption of the query is an assumption of the typings of the
variables (`typedAsm`), or is entailed (`holdsCheck`) by a typing or a final constraint of the
input, so it is true where the input holds, or is the equality of a variable of the query with
itself (`reflGuard`). -/
def guardOk (R : InputRead) (r : TermSteps) (L : Link) (g' : Expr) : Bool :=
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) g' ||
  R.heldFacts.any (fun e =>
    holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M (L.ctx R) R.heldFacts
      (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L g')) ||
  reflGuard (linkProgram R r L) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) g'

/-- `guardOk`, given what it reads of the certificate and of the link whatever the condition `g'` is. -/
def guardOkGiven (P : Program) (Γ : Id → Option (Expr × LK)) (Γt : List (Id × Ty)) (M : List (Id × List Ty × Id))
    (Hs Xs : List Expr) (R : InputRead) (r : TermSteps) (L : Link) (g' : Expr) : Bool :=
  typedAsmGiven Γ R L Γt g' ||
  Hs.any (fun e =>
    holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M Γ Hs
      (L.wits R) L.ω Xs 1000 e (lamSub L g')) ||
  reflGuard P Γt g'

/-- `ok` of a condition, or of the branch of a conditional on `true`, or of each conjunct of a
conjunction, within `n` of them. -/
def heldN (ok : Expr → Bool) : Nat → Expr → Bool
  | 0, g' => ok g'
  | n + 1, g' => ok g' || match g' with
    | .IfExpr (.BooleanLiteral true) a _ => heldN ok n a
    | .And gs => gs.all (heldN ok n)
    | _ => false

/-- `guardOk` of a condition, or of its parts within `n` of them (`heldN`). -/
def guardOkN (R : InputRead) (r : TermSteps) (L : Link) : Nat → Expr → Bool := heldN (guardOk R r L)

/-- The assumptions of the expression `q'` of the query, and their conjuncts. -/
def asmParts (q' : Expr) : List Expr :=
  (asmConds 100 q').flatMap fun
    | .And gs => .And gs :: gs
    | g => [g]

/-- `f` of the expressions `es`. -/
def memoOf (es : List Expr) (f : Expr → Bool) : List (Expr × Bool) := es.map fun e => (e, f e)

/-- `f`, with its values in the table `tab` read there. -/
def memoAt (tab : List (Expr × Bool)) (f : Expr → Bool) (e : Expr) : Bool :=
  match tab.find? fun p => Inox.Lowered.exprEq 1000 p.1 e with
  | some p => p.2
  | none => f e

theorem memoAt_eq (es : List Expr) (f : Expr → Bool) : memoAt (memoOf es f) f = f := by
  funext e
  unfold memoAt
  split
  · next p h =>
    obtain ⟨y, -, he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have h1 : Inox.Lowered.exprEq 1000 p.1 e = true := by simpa using List.find?_some h
    have h2 := Inox.Lowered.exprEq_eq _ _ _ h1
    subst he
    exact congrArg f h2
  · rfl

/-- The quantifier `e` of the input holds (`b`), or fails, where its constraints hold (`signs`). -/
def InputRead.decides (R : InputRead) (b : Bool) (e : Expr) : Bool :=
  R.queryProps.any fun q => (signs 1000 true q).any fun x => x.1 == b && exprEq 1000 x.2 e

/-- The quantifier of the input whose truth the Boolean variable `y` of the query stands for
(`Link.tv`), where nothing else gives the variable its value: it is matched with no variable of the
input, witnesses nothing, and a literal of the query about it says what the constraints say of the
quantifier (`InputRead.decides`). -/
def Link.truth (L : Link) (R : InputRead) (r : TermSteps) (y : Id) : Option Expr :=
  (L.tv.lookup y).filter fun e =>
    L.pre y == none && ((L.wkeys R).lookup y).isNone &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches
        some .BooleanType) &&
      (queryOf r.tuples (appIds r) r.query).all fun
        | .Variable z => z != y || R.decides true e
        | .Not (.Variable z) => z != y || R.decides false e
        | _ => true

/-- The expression `e'` of the query is the variable that stands for the truth of the quantifier
`e` of the input (`Link.truth`). -/
def truthVarOf (R : InputRead) (r : TermSteps) (L : Link) (e e' : Expr) : Bool :=
  match e' with
  | .Variable y => (L.truth R r y).any (exprEq 1000 e)
  | _ => false

/-- The parameter of a quantifier of the query is none of its variables `Γt`, nor one that the link
names. -/
def freshP (L : Link) (Γt : List (Id × Ty)) (p : Id × Ty) : Bool :=
  (Γt.lookup p.1).isNone && (L.pre p.1).isNone && (L.lm.lookup p.1).isNone &&
    (L.lc.lookup p.1).isNone && !L.ω.any (·.2 == p.1) && match lamSub L (.Variable p.1) with | .Variable _ => true | _ => false

/-- The proposition `e` of the input, where it holds, is lowered to `b'`, which then holds, under the
quantifier of the query over the parameters `tps`, where `Γ` lowers the variables (`plowP`): its
Boolean expressions by `lowersCheck`, and its extensional equalities by the integers of their sides
(`fkR`). The parameters are none of the variables of the query, and `b'` has a value. -/
def quantBody [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (tps : List (Id × Ty))
    (Γ : Id → Option (Expr × LK)) (e b' : Expr) : Bool :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let D := dataOf r
  let Fk := fun neg (c : LetCtx) a a' k =>
    R.extEq && fkR S R L false neg D (sigsR r) (tps ++ Γt) c.Γ c.Δ a a' k
  let H := fun (c : LetCtx) e e' => lowersCheck S 1000 c.Γ e (lamSub L e') .prim
  tps.all (freshP L Γt) &&
  !Inox.Bridge.hasFnEq D (sigsR r) (tps ++ Γt) b' && evalShape true b' &&
  plowP S (letCtx S D (sigsR r) (tps ++ Γt)) H H (boolExpr R.funs) (fun _ => false) (Fk false) (Fk true)
    1000 ⟨Γ, fun _ => none, false⟩ e b'

/-- The quantifier `e` of the input over a proposition with extensional equalities is lowered to `e'`,
which holds where `e` does: a quantifier of the query, whose body the one of `e` is lowered to
(`trueCheck`, `quantBody`), or one over the values that those of `e` are lowered to
(`guardedParams`), among them the integers for function values, whose body is what the one of `e` is
lowered to, under the typing symbols of the types of the parameters that the query guards it by. -/
def quantP [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (e e' : Expr) : Bool :=
  let S := L.sig R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  match e' with
  | .PropAssume (.Forall ps' b') (.BooleanLiteral true) =>
    let tps := ps'.map pparam
    ps'.all (fun p => (witKind (pparam p).2).isSome || qdTy (qdOf R r L) (pparam p).2 ||
      tupTy (pparam p).2) &&
      ([false, true].any fun sk => (!sk || !S.loose) &&
        trueCheck S sk (quantBody R r L tps) M (fwits e ps' ++ L.ω) tps (nsQ R) 1000
          (shadow (L.ctx R) (param_ids ps')) e b') ||
    match e with
    | .Forall ps b => Inox.FMono.propForm b &&
      match guardedParams S (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r)
          (guardCalls 100 e') ps (param_ids ps') with
      | some (ps'', ks, gs) => paramsEq 1000 ps'' ps' && decide (param_ids ps').Nodup &&
        let ge := guardsE (param_ids ps') gs
        let Γ := forallsCtx (L.ctx R) (param_ids ps) (param_ids ps') ks
        if ge.isEmpty then quantBody R r L tps Γ b b' else match b' with
          | .Implies g b'' => exprEq 1000 g (andOfE ge) && quantBody R r L tps Γ b b''
          | _ => false
      | none => false
    | _ => false
  | _ => false

/-- The context under a quantifier of the parameters `ps`, which the query has under the names `xs'`, at
the kinds `ks`: the parameters are of their types, those that `dt` tells (`declTy`), but for those of
function values, whose kinds tell their types. -/
def LetCtx.under (dt : List (Id × Ty) → (Id → Option Ty) → Id → Option Ty) (c : LetCtx) (ps : List Param) (xs' : List Id) (ks : List LK) :
    LetCtx :=
  ⟨forallsCtx c.Γ (param_ids ps) xs' ks,
    fun x => (dt (declParams ps) c.Δ x).filter fun T => (((declParams ps).lookup x).isNone || !isFnTy T),
    false⟩

/-- The conclusion of an implication (Boolean or propositional), or the expression itself. -/
def concl : Expr → Expr
  | .Implies _ b | .PropImplies _ b => b
  | b => b

/-- The typings of `tysD` that a quantifier in the context `c` may be guarded by: those of the
quantifiers outside of all bindings, where the variables of the input have their values. -/
def LetCtx.depTys (c : LetCtx) (tysD : List (Id × LK × Ty × List (Id × Expr))) :
    List (Id × LK × Ty × List (Id × Expr)) :=
  if c.top then tysD else []

/-- The parameter of the type `T` of a quantifier of the input, under the name `x`, as the query
has it where the quantifier fails, with its kind: of the same type where `T` is kept (`keptTy`), and
of the datatype `s'` that `W` wraps the integers of a type parameter in, with the constructor `c`.
Each value of `T` is lowered to a value of the query of this type (`down_params`). -/
def downParam (W : Id → Option (Id × Id)) (x : Id) : Ty → Option (Param × LK)
  | .TypeParameter a => (W a).map fun (c, s') => (.Param x (.ADTType s' []), .wrap (a, c))
  | T => if keptTy T then some (.Param x T, primK T) else none

/-- `downParam` of each parameter. -/
def downParams (W : Id → Option (Id × Id)) : List Param → List Id → Option (List Param × List LK)
  | [], [] => some ([], [])
  | .Param _ T :: ps, x :: xs => match downParam W x T, downParams W ps xs with
    | some (p, k), some (ps', ks) => some (p :: ps', k :: ks)
    | _, _ => none
  | _, _ => none

/-- The constructor `c` of the program `P` is of the datatype `s'`, of one field of integers, and
`s'` has no type parameters nor invariant: each integer wrapped by `c` is a value of `s'`. -/
def wrapHas (P : Program) (c s' : Id) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    (match lookup_ctor cs c with
      | .Ok (.Constructor _ s2 [.Param _ .IntegerType]) => s2 == s'
      | _ => false) &&
    (match lookup_sort ss s' with
      | .Ok (.Sort _ [] none _) => true
      | _ => false)

/-- The kinds of the parameters of `downParams` at which each value of the input is lowered to a
value of the query: the wrappers of type parameters are values of their datatypes in the program `Pq`
of the query (`wrapHas`). -/
def downK (W : Id → Option (Id × Id)) (Pq : Program) : LK → Bool
  | .wrap (a, c) => (W a).any fun (c0, s') => c0 == c && wrapHas Pq c s'
  | _ => true

/-- The quantifier `e` of the input, in the context `c`, where it fails, is lowered to the quantifier
`e'` of the query, which then fails. Its parameters have names that none of the variables `Γt` of the query
has, and are those of `downParams`, at the kinds of which each value of the input is lowered to a value of
the query (`downK`), or of the types that the link pairs with those of the input (`quantKsAt`), whose guards
in the query hold of what the values of the input are lowered to. Its body is lowered by `low` to what fails
where it does, in the context of the parameters, or by `lowB` where the guards make a Boolean of it. -/
def lowerForallN (S : LSig) (Pq : Program) (Γt : List (Id × Ty))
    (dt : List (Id × Ty) → (Id → Option Ty) → Id → Option Ty)
    (lowB : (Id → Option (Expr × LK)) → Expr → Expr → Bool) (low : LetCtx → Expr → Expr → Bool)
    (c : LetCtx) : Expr → Expr → Bool
  | .Forall ps b, .Forall ps' b' =>
    decide (param_ids ps').Nodup && (param_ids ps').all (fun x => (Γt.lookup x).isNone) &&
      ((match downParams S.wraps ps (param_ids ps') with
        | some (qs', ks) => paramsEq 1000 qs' ps' && ks.all (downK S.wraps Pq) &&
            low (c.under dt ps (param_ids ps') ks) b b'
        | none => false) ||
      match quantKsAt S.qtys [] ps ps' with
        | some (ks, gs) =>
          if (guardsE (param_ids ps') gs).isEmpty then low (c.under dt ps (param_ids ps') ks) b b'
          else match b' with
            | .Implies g b'' => exprEq 1000 g (andOfE (guardsE (param_ids ps') gs)) &&
                lowB (c.under dt ps (param_ids ps') ks).Γ b b''
            | .PropImplies g b'' => exprEq 1000 g (andOfE (guardsE (param_ids ps') gs)) &&
                low (c.under dt ps (param_ids ps') ks) b b''
            | _ => false
        | none => false)
  | _, _ => false

/-- The body `b` of a quantifier under the guards `gs`: a Boolean implication for a Boolean body
(`underGuards`), and a propositional implication when `b` is a proposition. -/
def underGuardsP (gs : List Expr) (b : Expr) : Expr :=
  if gs.isEmpty then b
  else if Inox.FMono.propForm b then .PropImplies (andOfE gs) b
  else .Implies (andOfE gs) b

/-- Strips pairs of propositional negations (`PropNot`). -/
def stripPropNotNot : Nat → Expr → Expr
  | n + 1, .PropNot (.PropNot a) => stripPropNotNot n a
  | _, e => e

/-- Extracts the universal quantifier premise `q1` and conclusion `r` from an input proposition
equivalent to `q1 ∨ r` (an implication `(¬q1) ==> r` or a disjunction `q1 ∨ r`, unwrapping pairs
of propositional negations). -/
def impDisj? : Expr → Option (Expr × Expr)
  | .PropImplies l r =>
    match stripPropNotNot 100 l with
    | .PropNot a => match stripPropNotNot 100 a with
      | .Forall ts bt => some (.Forall ts bt, r)
      | _ => none
    | _ => none
  | .PropOr [l, r] =>
    match stripPropNotNot 100 l with
    | .Forall ts bt => some (.Forall ts bt, r)
    | _ => none
  | _ => none

/-- Extracts `(q1', r', isProp)` from a query disjunction whose first disjunct is a universal
quantifier `q1'` (directly in `PropOr`, or assumed as `PropAssume q1' true` in `Or`). -/
def disjBody? : Expr → Option (Expr × Expr × Bool)
  | .PropOr [.Forall ts' bt', r']
  | .PropImplies (.BooleanLiteral true) (.PropOr [.Forall ts' bt', r']) =>
    some (.Forall ts' bt', r', true)
  | .Or [.PropAssume (.Forall ts' bt') (.BooleanLiteral true), r']
  | .Implies (.BooleanLiteral true) (.Or [.PropAssume (.Forall ts' bt') (.BooleanLiteral true), r']) =>
    some (.Forall ts' bt', r', false)
  | _ => none

/-- Whether no variable of `xs` occurs free in `e`. -/
def noFreeIn (xs : List Id) (e : Expr) : Bool :=
  xs.all fun x => !occurs_free x e

mutual
/-- Collects candidate bindings for variables in `xs` by matching strict subterms of `p` against
`t`. -/
def matchVars (xs : List Id) : Expr → Expr → List (Id × Expr)
  | .Variable y, t => if xs.contains y then [(y, t)] else []
  | .Application f as, .Application f' as' => matchVars xs f f' ++ matchVarsL xs as as'
  | .FunctionInvocation _ _ as, .FunctionInvocation _ _ as' => matchVarsL xs as as'
  | .Equals a b, .Equals a' b' => matchVars xs a a' ++ matchVars xs b b'
  | .Not a, .Not a' => matchVars xs a a'
  | .ADT _ _ as, .ADT _ _ as' => matchVarsL xs as as'
  | .IsConstructor a _, .IsConstructor a' _ => matchVars xs a a'
  | .ADTSelector a _, .ADTSelector a' _ => matchVars xs a a'
  | .Tuple as, .Tuple as' => matchVarsL xs as as'
  | .TupleSelect a _, .TupleSelect a' _ => matchVars xs a a'
  | .ElementOfSet a s, .ElementOfSet a' s' => matchVars xs a a' ++ matchVars xs s s'
  | .SubsetOf a b, .SubsetOf a' b' => matchVars xs a a' ++ matchVars xs b b'
  | .MapApply m k, .MapApply m' k' => matchVars xs m m' ++ matchVars xs k k'
  | .MapUpdated m k v, .MapUpdated m' k' v' =>
    matchVars xs m m' ++ matchVars xs k k' ++ matchVars xs v v'
  | _, _ => []

/-- `matchVars` across aligned argument lists. -/
def matchVarsL (xs : List Id) : List Expr → List Expr → List (Id × Expr)
  | a :: as, b :: bs => matchVars xs a b ++ matchVarsL xs as bs
  | _, _ => []
end

mutual
/-- Whether `r'` is obtained from `c'` by replacing each variable in `σ` with its expression,
recursing strictly through constructors that `feval` evaluates eagerly in all operands. -/
def substMatch (σ : List (Id × Expr)) : Expr → Expr → Bool
  | .Variable y, t => match σ.lookup y with
    | some w => Inox.Lowered.exprEq 1000 w t
    | none => match t with | .Variable z => y == z | _ => false
  | .Application f as, .Application f' as' => substMatch σ f f' && substMatchL σ as as'
  | .FunctionInvocation f tps as, .FunctionInvocation f' tps' as' =>
    f == f' && Inox.Lowered.tysEqB tps tps' &&
      (σ.map Prod.fst).all (fun x => !occurs_free_types x tps) && substMatchL σ as as'
  | .Equals a b, .Equals a' b' => substMatch σ a a' && substMatch σ b b'
  | .Not a, .Not a' => substMatch σ a a'
  | .ADT c tps as, .ADT c' tps' as' =>
    c == c' && Inox.Lowered.tysEqB tps tps' &&
      (σ.map Prod.fst).all (fun x => !occurs_free_types x tps) && substMatchL σ as as'
  | .IsConstructor a c, .IsConstructor a' c' => c == c' && substMatch σ a a'
  | .ADTSelector a s, .ADTSelector a' s' => s == s' && substMatch σ a a'
  | .Tuple as, .Tuple as' => substMatchL σ as as'
  | .TupleSelect a i, .TupleSelect a' i' => i == i' && substMatch σ a a'
  | .ElementOfSet a s, .ElementOfSet a' s' => substMatch σ a a' && substMatch σ s s'
  | .SubsetOf a b, .SubsetOf a' b' => substMatch σ a a' && substMatch σ b b'
  | .MapApply m k, .MapApply m' k' => substMatch σ m m' && substMatch σ k k'
  | .MapUpdated m k v, .MapUpdated m' k' v' =>
    substMatch σ m m' && substMatch σ k k' && substMatch σ v v'
  | a, b => Inox.Lowered.exprEq 1000 a b && noFreeIn (σ.map Prod.fst) a

/-- `substMatch` across aligned argument lists. -/
def substMatchL (σ : List (Id × Expr)) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => substMatch σ a b && substMatchL σ as bs
  | _, _ => false
end

/-- Extracts a strict-position substitution `σ` witnessing `c0[σ] = r'` for the distinct
parameters `ts'`, with each witness expression free of `param_ids ts'` and every parameter
occurring free in `c0`. -/
def witnessSubst (ts' : List Param) (c0 r' : Expr) : Option (List (Id × Expr)) :=
  let xs := param_ids ts'
  let raw := matchVars xs c0 r'
  let σ := xs.filterMap fun x => (raw.lookup x).map (x, ·)
  if decide xs.Nodup && decide (σ.map Prod.fst = xs) &&
      σ.all (fun p => noFreeIn xs p.2 && occurs_free p.1 c0) &&
      substMatch σ c0 r' then
    some σ
  else none

mutual
/-- Whether `T` is a query bridge type whose `HasV` values directly satisfy `O.has_type` (and
conversely) under `PlainData D ns P` with `witPlainFields` (primitives, unrefined datatypes in
`ns` whose fields are also `witPlainB`, and registered tuples of them). -/
def witPlainB (D : List Data) (ns : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType _ w => decide (0 < w)
  | .ADTType s [] => ns.contains s && (findData D s).isSome
  | .TupleType Ts => witPlainBs D ns Ts && (findTuple D (trTs D Ts)).isSome
  | _ => false

/-- `witPlainB` across a list of tuple component types. -/
def witPlainBs (D : List Data) (ns : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => witPlainB D ns T && witPlainBs D ns Ts
end

/-- The fields of the constructors `Rf` doesn't refine, of the datatypes of `ns`, are all of
`witPlainB D ns` types. -/
def witPlainFields (D : List Data) (Rf : List Refinement) (ns : List Id) : Bool :=
  D.all fun d => !ns.contains d.name ||
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => witPlainB D ns f.2

/-- The datatypes of `D` whose values reach no refined field and whose fields are all of
`witPlainB D` types. -/
def witPlainNames (D : List Data) (Rf : List Refinement) : List Id :=
  (fun ns => (D.filter fun d => ns.contains d.name &&
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => witPlainB D ns f.2).map
      (·.name))^[D.length + 1] (D.map (·.name))

/-- Whether each witness expression in `σ` is well-typed at its corresponding parameter type in
`ts'` within query context `Γq`, and each parameter type is directly typed from `HasV` under
`PlainData D ns P` with `witPlainFields`. -/
def witParamTyOk (D : List Data) (Sq : List Sig) (ns : List Id) (Γq : List (Id × Ty)) :
    List Param → List (Id × Expr) → Bool
  | [], [] => true
  | .Param x T' :: ts', (y, w') :: σ =>
    x == y && witPlainB D ns T' &&
      (match Inox.Bridge.infer D Sq Γq w' with
      | some k => Inox.Lowered.tyEq 1000 k.ty T'
      | none => false) &&
      witParamTyOk D Sq ns Γq ts' σ
  | _, _ => false

/-- The body `bt'` of a negated-existential quantifier as `.Not c0` or `.PropNot c0`. -/
def negBody? : Expr → Option Expr
  | .Not c0 | .PropNot c0 => some c0
  | _ => none

/-- The quantifier `e` of the input, whose body is a proposition, is lowered to the assumption `e'`
of a quantifier of the query, over the sorts that the types of its parameters are lowered to, under the guards that
`guardedParamsD` gives (`lowerForallG`), where the body is lowered to a Boolean expression that holds where
it does (`plow`, in the context under the parameters, with the quantifiers of fewer levels). The
parameters have names that no other variable of the query has. Where the query states the body as a
proposition (`underGuardsP`), the body is lowered to it by `plowQ`, at its truth. The body may
also be lowered to a disjunction (`PropOr` or `Or`) whose first disjunct is the lowered quantifier
premise and whose second is the lowered conclusion witnessed by a strict substitution
(`witnessSubst`). Outside of all bindings, a parameter of
a type of function values that mentions the variables `vs` of the input may be guarded by a typing symbol of
`tysD` (`LetCtx.depTys`), where no parameter is a variable of the types of these. A body that is not a
proposition may get stuck, under `PartialFunctions`: `plowS` then says that the body of the query gets
stuck where it does. -/
def lowerForallP (S : LSig) (dt : List (Id × Ty) → (Id → Option Ty) → Id → Option Ty)
    (M : List (Id × List Ty × Id)) (tys : List (Id × LK × Ty))
    (tysD : List (Id × LK × Ty × List (Id × Expr))) (vs : List Id)
    (ge fe : Ty → Option (Ty × LK)) (D : List Data) (Rf : List Refinement)
    (Sq : List Sig) (Γt : List (Id × Ty))
    (plow plowQ : (LetCtx → Expr → Expr → Bool) → LetCtx → Expr → Expr → Bool)
    (plowS : LetCtx → Expr → Expr → Bool) :
    Nat → LetCtx → Expr → Expr → Bool
  | n + 1, c, .Forall ps b, .PropAssume (.Forall ps' e') (.BooleanLiteral true) =>
      match guardedParamsD S M tys (c.depTys tysD) vs (param_ids ps) ge fe (guardCalls 100 (.Forall ps' e')) ps
          (param_ids ps') with
      | some (qs', ks, gs) =>
        let g := guardsE (param_ids qs') gs
        let b' := if g.isEmpty then e' else concl e'
        let recCheck := lowerForallP S dt M tys tysD vs ge fe D Rf Sq Γt plow plowQ plowS n
        let c' := c.under dt ps (param_ids qs') ks
        let ns := witPlainNames D Rf
        (Inox.FMono.propForm b || plowS c' b b') &&
        decide (param_ids qs').Nodup && (param_ids qs').all (fun x => (Γt.lookup x).isNone) &&
          ((Inox.Lowered.exprEq 1000 (.Forall ps' e') (.Forall qs' (underGuards g b')) &&
            !Inox.Bridge.hasFnEq D Sq Γt b' && evalShape true b' && plow recCheck c' b b') ||
          -- a body that the query states as a proposition, such as a disjunction of propositions
          (Inox.Lowered.exprEq 1000 (.Forall ps' e') (.Forall qs' (underGuardsP g b')) &&
            Inox.FMono.propForm b' && plowQ recCheck c' b b') ||
          (Inox.Lowered.exprEq 1000 (.Forall ps' e') (.Forall qs' (underGuardsP g b')) &&
            witPlainFields D Rf ns &&
            (qs'.map pparam).all (fun p => witPlainB D ns p.2) &&
            match impDisj? b, disjBody? b' with
            | some (q1, r), some (.Forall ts' bt', r', _) =>
              match negBody? bt' with
              | some c0 =>
                match witnessSubst ts' c0 r' with
                | some σ =>
                  witParamTyOk D Sq ns (qs'.map pparam ++ Γt) ts' σ &&
                    !Inox.Bridge.hasFnEq D Sq Γt r' && evalShape true r' &&
                    recCheck c' q1 (.PropAssume (.Forall ts' bt') (.BooleanLiteral true)) &&
                    plow recCheck c' r r'
                | none => false
              | none => false
            | _, _ => false))
      | none => false
  | _, _, _, _ => false

/-- Whether the proposition `q`, in the context `c` of the parameters of quantifiers, is lowered to `q'`,
which holds where `q` does (`plowP`): its Boolean expressions by `lowersCheck`, and its quantifiers by
`A`. -/
def plowIn [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (A : LetCtx → Expr → Expr → Bool) (c : LetCtx)
    (q q' : Expr) : Bool :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let D := dataOf r
  let Fk := fun neg (c : LetCtx) a a' k => R.extEq && fkR S R L false neg D (sigsR r) Γt c.Γ c.Δ a a' k
  plowP S (letCtx S D (sigsR r) Γt)
    (fun c e e' => lowersCheck S 1000 c.Γ e (lamSub L e') .prim || A c e e')
    (fun c e e' => lowersCheck S 1000 c.Γ e (lamSub L e') .prim)
    (boolExpr R.funs) (fun _ => false) (Fk false) (Fk true) 1000 c q q'

/-- The quantifier `e` of the query with the constants that name the closures of lambdas read as calls
(`Inox.Subst.subOkP`), as `lamSub` reads them in the expressions of the query that have values. -/
def lamSubP (L : Link) (e : Expr) : Expr :=
  if Inox.Subst.subOkP (L.lmArgsW false) e then Inox.Subst.substC (L.lmArgsW false) e else e

/-- The leaves of the lowering of the bodies of the quantifiers that the query states as propositions
(`plowT`), in the context `c`, at the truth `pos`: Boolean expressions, lowered as the others
(`lowersCheck`), at either truth, as the quantifiers are whose bodies it lowers, the quantifiers that
`A` lowers, where they hold, and those that
`lowerForallN` lowers, where they fail, whose bodies are lowered in the same way, `n` deep. -/
def qLeaf (R : InputRead) (r : TermSteps) (L : Link) (A : LetCtx → Expr → Expr → Bool) :
    Nat → LetCtx → Bool → Expr → Expr → Bool
  | n, c, pos, e, e' =>
    lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim ||
      match e' with
      | .Forall _ _ =>
        lowersCheck (L.sig R) 1000 c.Γ e (lamSubP L e') (Inox.Lowered.propK e) ||
        if pos then A c e (.PropAssume e' (.BooleanLiteral true))
        else match n with
          | 0 => false
          | n + 1 => lowerForallN (L.sig R) (linkProgram R r L)
              (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (declTy R.program)
              (fun Γ b b' => lowersCheck (L.sig R) 1000 Γ b (lamSub L b') .prim)
              (fun c b b' => plowT (qLeaf R r L A n) 1000 c false b b') c e e'
      | _ => false

/-- The body `q` of a quantifier of the input, in the context `c` of its parameters, lowered to the
body `q'` of a quantifier of the query that is a proposition, which holds where `q` does (`plowT`, of
the leaves `qLeaf`). -/
def plowQIn (R : InputRead) (r : TermSteps) (L : Link) (A : LetCtx → Expr → Expr → Bool) (c : LetCtx)
    (q q' : Expr) : Bool :=
  plowT (qLeaf R r L A 5) 1000 c true q q'

/-- `lowerForallP` of the quantifiers of the link, whose bodies `plowIn` lowers, or `plowQIn` where
the query states them as propositions, and whose Boolean bodies are lowered to what gets stuck where they
do by `lowersCheck`, with a signature that lowers partial functions and no loose definitions. -/
def quantProp [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : LetCtx) (e e' : Expr) : Bool :=
  lowerForallP (L.sig R) (declTy R.program) (lowM R r L) L.tys L.tysD (R.vars.map Prod.fst)
    (L.guardElem R r) (L.freeElem R r) (dataOf r) (L.refinements R) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (plowIn R r L) (plowQIn R r L)
    (fun c q q' => (L.sig R).isPartial && !(L.sig R).loose &&
      lowersCheck (L.sig R) 1000 c.Γ q (lamSub L q') .prim) 5 c e e'

/-- The literal `true`, which the query has under the typing of a variable that nothing else in it
mentions, or for a quantifier that it needs no instance of. -/
def trueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

/-- The predicates of the input, with the functions of the query that the link lowers them to and
the kinds of their parameters: the functions of `φ` of Boolean results, and those of `tp`. Their
bodies are lowered as bodies (`PolLow.blow`: propositions under assumptions, conditionals,
calls...). -/
def Link.predPairs (R : InputRead) (L : Link) : List (Id × Id × List LK) :=
  L.φ.filterMap (fun (f, _) => match (L.sig R).funs (L.fn f) (L.θs.lookup f) with
    | some (g, ks, _) => match lookup_fun R.funs (L.fn f) with
      | .Ok (.FunDef _ _ _ _ ret _) => if erase ret matches .BooleanType then some (L.fn f, g, ks) else none
      | _ => none
    | none => none) ++
  L.tp.filterMap fun (h, g) => match R.sigs.lookup (L.fn h), lookup_fun R.funs (L.fn h) with
    | some (ks, k), .Ok (.FunDef _ _ _ _ _ _) => some (L.fn h, g, L.fpKinds h (L.kindsAt R h ks k).1)
    | _, _ => none

/-- The leaves of the lowering of the propositions of the input to those of the query: expressions
lowered as Booleans, or as propositions of the same truth (`propK`), at both polarities. -/
def pqLeaf (S : LSig) (γ : QCtx) (_ : Bool) (e e' : Expr) : Bool :=
  lowersCheck S 1000 γ.2 e e' (Inox.Lowered.propK e)

/-- The functions of the input whose calls the lowering of propositions unfolds into their bodies:
those that no predicate of the query is linked to (`Link.predPairs`). -/
def Link.pqUfs (R : InputRead) (L : Link) : List Id :=
  R.funs.filterMap fun d => match d with
    | .FunDef f _ _ _ _ _ => if (L.predPairs R).any (·.1 == f) then none else some f

/-- The calls of `Link.pqUfs` unfolded into their bodies, in the context of their arguments. -/
def Link.pqU (R : InputRead) (L : Link) : QCtx → Expr → Option (QCtx × Expr) :=
  unfoldQ ((L.sig R).at []) L.lamCode R.funs (L.pqUfs R)

/-- The lowering of the propositions of the input to propositions of the query of the link, with
the calls of the predicates of `Link.predPairs`, where no condition of an assumption of the query
is said to hold of its own. The bodies of calls are in environments of any types, so no type
parameter is taken for the type that the signature gives it. -/
def Link.pqLow0 (R : InputRead) (L : Link) : PolLow QCtx :=
  qLowB ((L.sig R).at []) (L.predPairs R) (pqLeaf ((L.sig R).at [])) (fun _ _ => false) (L.pqU R)

/-- What the lowering of the predicates of the input takes for their bodies where it doesn't lower these
as they are: the bodies after their steps, which keep their truth (`predSimp`). -/
def Link.predSb (R : InputRead) (L : Link) : List Id → List LK → Expr → Expr :=
  predSimp R.funs R.ctors R.sorts R.total (L.sig R).tab R.simps

/-- The predicates of the input that the link pairs with predicates of the query
(`Link.predPairs`) are lowered to them (`predPairOk`), whose equations the query has. -/
def Link.predsOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.predPairs R).all fun p => predPairOk (L.pqLow0 R) (L.predSb R) R.funs
    (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) p &&
    r.equations.any fun e => (sigOf e).name == p.2.1

/-- Whether the values of `e` are Booleans: by the heads (`Inox.Lowered.boolHead`) of what it gives
under its assumptions and its lets, and in the branches of its conditionals. -/
def boolBody : Expr → Bool
  | .PropAssume _ b | .Assume _ b | .Let _ _ b => boolBody b
  | .IfExpr _ a b => boolBody a && boolBody b
  | e => boolHead e

theorem boolBody_bool {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {e : Expr} {v : Value} (hb : boolBody e = true) (h : fevalA Am G O Q fuel env e = .Ok v) :
    ∃ b, v = .BoolV b := by
  revert hb
  fun_induction boolBody e generalizing env v with
  | case1 p b ih =>
    intro hb
    rw [fevalA] at h
    split at h
    · exact ih h hb
    · cases h
    · cases h
  | case2 p b ih =>
    intro hb
    rw [fevalA] at h
    split at h
    · split at h
      · exact ih h hb
      · cases h
    · cases h
    · cases h
  | case3 x a b ih =>
    intro hb
    rw [fevalA] at h
    split at h
    · exact ih h hb
    · cases h
    · cases h
  | case4 c a b iha ihb =>
    intro hb
    simp only [Bool.and_eq_true] at hb
    rw [fevalA] at h
    split at h
    · split at h
      · exact iha h hb.1
      · exact ihb h hb.2
    · cases h
    · cases h
  | case5 e => exact fun hb => boolHead_bool hb h

/-- Whether the values of the expression `e'` of the query are Booleans: by its head, or as a call
of a function that an equation of the query defines, whose body gives Booleans (`boolBody`) in the
functions `Pqs` of the query. -/
def boolQ (r : TermSteps) (Pqs : List FunDef) (e' : Expr) : Bool :=
  boolHead e' || match e' with
    | .FunctionInvocation g _ _ => r.equations.any (fun e => (sigOf e).name == g) &&
      match lookup_fun Pqs g with
      | .Ok (.FunDef _ _ _ _ _ b) => boolBody b
      | _ => false
    | _ => false

/-- **The values of an expression of `boolQ` are Booleans**, in a program of the equations of the query
whose functions no graph answers. -/
theorem boolQ_bool {Am : Asm} {G : Graph} {O : Oracle} {r : TermSteps} {D : List Data}
    {Rf : List Refinement} {extra : List FunDef} {fe : FunctionEquality}
    (hG : ∀ e ∈ r.equations, G.call (sigOf e).name = none) {fuel : Int} {env : Env} {e' : Expr}
    {v : Value} (h : boolQ r (r.equations.map funOf ++ extra) e' = true)
    (hv : fevalA Am G O (programWithR D Rf r.equations extra fe) fuel env e' = .Ok v) :
    ∃ b, v = .BoolV b := by
  unfold boolQ at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact boolHead_bool h hv
  cases e' with
  | FunctionInvocation g tps args =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨e, he, hn⟩, hb⟩ := h
    have hg : G g = none := by rw [← hn]; exact hG e he
    cases hl : lookup_fun (r.equations.map funOf ++ extra) g with
    | Ok fd =>
      obtain ⟨_, tparams, params, _, _, b0⟩ := fd
      rw [hl] at hb
      rw [fevalA] at hv
      split at hv
      · next vs _ =>
        unfold fcallA at hv
        split at hv
        · cases hv
        · simp only [hg, programWithR, hl] at hv
          split at hv
          · exact boolBody_bool hb hv
          · cases hv
          · cases hv
      · cases hv
      · cases hv
    | Stuck => rw [hl] at hb; cases hb
    | OutOfFuel => rw [hl] at hb; cases hb
  | _ => simp at h

/-- `boolQ` in the functions of the query of the link, for a call only of a function that the link pairs
with a predicate of the input for its truth (`Link.tp`), which the other calls are not lowered to. -/
def boolLow (R : InputRead) (r : TermSteps) (L : Link) (e' : Expr) : Bool :=
  boolHead e' || match e' with
    | .FunctionInvocation g _ _ => L.tp.any (·.2 == g) &&
      boolQ r (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) e'
    | _ => false

theorem boolLow_boolQ {R : InputRead} {r : TermSteps} {L : Link} {e' : Expr} (h : boolLow R r L e' = true) :
    boolQ r (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) e' = true := by
  unfold boolLow at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · simp [boolQ, h]
  · split at h
    · exact (Bool.and_eq_true_iff.mp h).2
    · cases h

/-- A proposition of the input lowered, in the context `Γ`, to a Boolean expression of the query
that holds where it does (`b`), or fails where it fails, by the lowering of propositions that
unfolds the calls of functions of the input and lowers those of its predicates to those of the
query (`Link.pqLow0`). -/
def callLow (R : InputRead) (r : TermSteps) (L : Link) (Γ : Id → Option (Expr × LK)) (b : Bool)
    (e e' : Expr) : Bool :=
  boolLow R r L e' && L.predsOk R r && (L.pqLow0 R).low 1000 (false, Γ) b e e'

/-- The conjuncts `gs'` of the query are the conditions `cs` of the assumptions in the arguments of
the call `q` of the input, lowered as Booleans, and then the call without them (`stripCall`), whose
assumption is lowered to that of the last conjunct. -/
def condsArgs (S : LSig) (Γ : Id → Option (Expr × LK)) (q : Expr) :
    List Expr → List Expr → Bool
  | [], [g] => lowersCheck S 1000 Γ (.PropAssume (stripCall q) (.BooleanLiteral true))
      (.Assume g (.BooleanLiteral true)) .prim
  | c :: cs, g :: gs => lowersCheck S 1000 Γ c g .prim && condsArgs S Γ q cs gs
  | _, _ => false

/-- A call of the input whose arguments are under assumptions lowered to the conjunction of their
conditions and of the call without them (`condsArgs`): the conditions that the query hoists out of
the arguments, which hold where the call has a value. -/
def condsLow (S : LSig) (Γ : Id → Option (Expr × LK)) (q q' : Expr) : Bool :=
  match q' with
  | .And gs => !(callConds q).isEmpty && condsArgs S Γ q (callConds q) gs
  | _ => false

/-- Whether the variable `y` of the query, which witnesses a parameter of the type `T`, has a value of `T`
in every solution (`instVals`): a type that mentions no variable, of `keptTy` or `Link.dfltOk`. The
propositions that `y` witnesses a parameter in are quantifiers, and no calls of functions at type
arguments. -/
def Link.instKey (L : Link) (R : InputRead) (y : Id) (T : Ty) : Bool :=
  closedIn 100 [] T && (keptTy T || L.dfltOk R T) && (Link.exs R).all fun
    | .Forall _ _ => true
    | e => !(witKeysC R.funs (L.wits R) L.ω e).any (·.1 == y)

/-- Whether the parameters `ps` of a quantifier have values of their types whatever the solution: those of the
variables of the query that witness them (`Link.instKey`), or any for the others. -/
def Link.instPs (L : Link) (R : InputRead) (ps : List Param) : Bool :=
  ps.all fun | .Param x U => match witVar (L.wits R) L.ω x U with
    | some (y, _) => Inox.Lowered.tyEq 100 (witKeyTy (baseTy U)) U && L.instKey R y U
    | none => closedIn 100 [] U && Inox.Steps.InhabProg.inhabTyP R.ctors R.sorts [] 100 U

/-- Whether the quantifier `e` of the input, where it holds, is lowered to `e'` as its instance at the
variables of the query that witness its parameters, which have values where it holds too (`Link.instPs`).
The values of datatypes are at the kinds of their sorts where the query needs these (`wctxD`).
No instance is skipped: functions are total, or none gets stuck (`nsQ`). The instance may be guarded by the
typings of the parameters (`typedGuardsOk`). -/
def instHeld (R : InputRead) (r : TermSteps) (L : Link) (e e' : Expr) : Bool :=
  match e with
  | .Forall ps b => (Link.exs R).any (exprEq 1000 (.Forall ps b)) && (R.total || (nsQ R).ok ps b) && L.instPs R ps &&
      [wctx (L.ctx R) (L.wits R) L.ω ps, wctxD (L.sig R) (L.ctx R) (L.wits R) L.ω ps].any (fun Γ' =>
       let low := fun b' => lowersCheck (L.sig R) 1000 Γ' b (lamSub L b') .prim
       low e' || match e' with
        | .Implies (.BooleanLiteral true) b' => low b'
        | .Implies τ b' => typedGuardsOk (typGuards R r L) Γ' ps τ && low b'
        | _ => false)
  | _ => false

/-- No quantifier of `e` has variables of the query as its witnesses (`wits`): it isn't a quantifier, nor has ones as
operands. -/
def noWits : Expr → Bool
  | .Forall _ _ | .Not (.Not _) | .PropImplies _ _ | .PropOr _ | .PropAnd _ => false
  | _ => true

theorem wits_noWits {Gs : Graph} {O : Oracle} {P : Program} {cg : Wits} {ω : List (Id × Id)} {env : Env} {e : Expr}
    (h : noWits e = true) : wits Gs O P cg ω env e = [] := by
  unfold wits
  split <;> first | rfl | simp [noWits] at h

theorem witKeys_noWits {cg : Wits} {ω : List (Id × Id)} {e : Expr} (h : noWits e = true) : witKeys cg ω e = [] := by
  unfold witKeys
  split <;> first | rfl | simp [noWits] at h

/-- `h` of `e` and `e'`, or, of a conjunction of propositions and one of the query, `h` of each pair of their
operands, `n` deep: where each operand holds, the conjunction of the query is true. -/
def andLow (h : Expr → Expr → Bool) : Nat → Expr → Expr → Bool
  | 0, e, e' => h e e'
  | n + 1, e, e' => h e e' || match e, e' with
    | .PropAnd ps, .And ps' => ps.length == ps'.length && (ps.zip ps').all fun q => andLow h n q.1 q.2
    | _, _ => false

/-- What the constraints say of the failure of the quantifier `e` (`failOf`). -/
def InputRead.failsOf (R : InputRead) (e : Expr) : List Expr :=
  R.queryProps.filterMap fun q => (failOf q).bind fun p => if exprEq 1000 p.1 e then some p.2 else none

theorem failsOf_mem {R : InputRead} {e p : Expr} (h : p ∈ R.failsOf e) :
    .PropOr [e, p, .BooleanLiteral false] ∈ R.queryProps := by
  obtain ⟨q, hq, h⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨e', p'⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next he =>
    cases h
    cases exprEq_eq _ _ _ he
    unfold failOf at hf
    split at hf
    · cases hf; exact hq
    · cases hf
  · cases h

/-- What the constraints say of the failure of a quantifier that fails holds. -/
theorem failsOf_true {R : InputRead} {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {f : Int} {e p : Expr}
    (hq : ∀ q ∈ R.queryProps, ∃ n, ftruth noGraph O P n env q = .Ok true)
    (he : ftruth noGraph O P f env e = .Ok false) (hp : p ∈ R.failsOf e) :
    ∃ n, ftruth noGraph O P n env p = .Ok true := by
  obtain ⟨n, hn⟩ := hq _ (failsOf_mem hp)
  exact ⟨max f n, or_second ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f n) e _).ok he)
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_right f n) _ _).ok hn)⟩

/-- What fails where the quantifier or its body `b` (`openQs`) does: what the negation of `b` is lowered to the negation of (`h`). -/
def openedFails (h : Expr → Expr → Bool) (e e' : Expr) : Bool :=
  match e with
  | .PropOr [.Forall _ _, b] => h (.PropNot b) (.Not e')
  | _ => false

theorem feval_of_not {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {a : Expr}
    (h : feval G O P m env (.Not a) = .Ok (.BoolV true)) : feval G O P m env a = .Ok (.BoolV false) := by
  rw [fevalA, feval_boolA] at h
  split at h
  · next ab hab =>
    cases ab
    · split at hab
      · split at hab
        · next hv => cases hab; exact hv
        · cases hab
      · cases hab
      · cases hab
    · simp at h
  all_goals cases h

theorem openedFails_ok {h : Expr → Expr → Bool} {e e' : Expr} (he : openedFails h e e' = true) {G : Graph} {O : Oracle} {P : Program}
    {n : Int} {env : Env} (hf : ftruth G O P n env e = .Ok false) :
    ∃ b, h (.PropNot b) (.Not e') = true ∧ ftruth G O P n env (.PropNot b) = .Ok true := by
  unfold openedFails at he
  split at he
  · next ps b =>
    refine ⟨b, he, ?_⟩
    rw [ftruthA, ftruth_anyA] at hf
    split at hf
    · next c hc =>
      cases c
      · simp only [Bool.false_eq_true, ↓reduceDIte] at hf
        rw [ftruth_anyA] at hf
        split at hf
        · next d hd =>
          cases d
          · rw [ftruthA, hd]; rfl
          · simp at hf
        · cases hf
        · cases hf
      · simp at hf
    · cases hf
    · cases hf
  · cases he

/-- Whether the proposition `q` of the input is lowered to `q'`, which holds where `q` does
(`plowP`): its Boolean expressions as the other constraints are (`holdsCheck`), its quantifiers
that hold as those of the first constraint (`lowerQuant`), or by their bodies as propositions
(`quantP`), or as their instances at the variables that witness their parameters (`instHeld`), its negated
quantifiers at their witnesses (`falseQ`), those that a variable of the query stands for the truth
of as that variable (`truthVarOf`), those that fail as what the constraints say fails then
(`InputRead.failsOf`), or what follows them (`openedFails`), those whose bodies are propositions by `quantProp`, and Boolean
expressions under bindings, where the constraints of the input say nothing of the variables, by
`lowersCheck`. -/
def plowR [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q q' : Expr) : Bool :=
  let S := L.sig R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let D := dataOf r
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  let Fk := fun neg (c : LetCtx) a a' k => R.extEq && fkR S R L false neg D (sigsR r) Γt c.Γ c.Δ a a' k
  plowP S (letCtx S D (sigsR r) Γt) (fun c => andLow (fun e e' => (trueLit e' || if c.top then
        holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M (L.ctx R) R.heldFacts (L.wits R)
          L.ω (Link.exs R) 1000 e (lamSub L e') || lowerQuant R r L (lowM R r L) e e' ||
          truthVarOf R r L e e' || quantP R r L e e' || quantProp R r L c e e' || instHeld R r L e e' ||
          (match e with
            | .PropNot e0 => (R.failsOf e0).any fun p =>
              holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M (L.ctx R) R.heldFacts (L.wits R)
                L.ω (Link.exs R) 1000 p (lamSub L e')
            | _ => false)
      else lowersCheck S 1000 c.Γ e (lamSub L e') .prim || quantProp R r L c e e') ||
      callLow R r L c.Γ true e e' || condsLow S c.Γ e e') 4)
    (fun c e e' => c.top && openedFails (fun e e' => holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
        M (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e')) e e' ||
      lowersCheck S 1000 c.Γ e (lamSub L e') .prim || c.top && truthVarOf R r L e e' ||
      c.top && ((Link.exs R).any (exprEq 1000 e) || noWits e) &&
      falseQ S R L D (sigsR r) Γt (typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
      (L.gkeys R).all (fun (y, _) => !occurs_free y e') || callLow R r L c.Γ false e e')
    (boolExpr R.funs) (guardOkN R r L 4) (Fk false) (Fk true) 1000 ⟨L.ctx R, R.declTys, true⟩ q q'

/-- The expression `q'` of the query is what the proposition `q` of the input is lowered to
(`plowR`), and it has an equality of function values, or it evaluates to what the proposition does
(`evalShape`). -/
def plowTo [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q q' : Expr) : Bool :=
  (Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' || evalShape true q') &&
  plowR R r L q q'

/-- The expression `q'` of the query is what a proposition of the input is lowered to
(`plowTo`). -/
def plowOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  R.queryProps.any fun q => Inox.PropRead.isPropE q && plowTo R r L q q'

/-- A bound of the number of fields that a proposition selects one of another: that of its
operands, through the connectives of propositions, `n` deep. -/
def fieldDepthP : Nat → Expr → Nat
  | 0, _ => 1000
  | n + 1, e => match e with
    | .PropAnd es | .PropOr es => es.foldl (fun m a => max m (fieldDepthP n a)) 0
    | .PropNot a => fieldDepthP n a
    | .PropImplies a b | .PropEquals a b | .PropAssume a b => max (fieldDepthP n a) (fieldDepthP n b)
    | .PropIf c a b => max (fieldDepthP n c) (max (fieldDepthP n a) (fieldDepthP n b))
    | e => fieldDepth 1000 e

/-- The proposition `a` of the query is what the call of the invariant of the datatype of the type
`T` on the expression `es` of the input is lowered to (`Link.pqLow0`), in the context `Γ`, not at
the top of the query. The invariant may give a Boolean or a proposition: either way it holds of the
values of the datatype (`inv_call_truth`), and its call is lowered as a proposition. -/
def invLeafP (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (es : Expr) (T : Ty)
    (a : Expr) : Bool :=
  match T with
  | .ADTType s tps => match lookup_sort R.sorts s with
    | .Ok (.Sort _ _ (some f) _) =>
      (L.pqLow0 R).low 1000 (false, Γ) true (.FunctionInvocation f tps [es]) a
    | _ => false
  | _ => false

/-- The proposition `a` of the query holds where the value of the expression `es` of the input is
of the type `T`, and a construction of the constructor and of the fields of `κ` where there is
one: `a` is the typing of `T` unfolded, to any depth, written with propositions. It is an
expression that `unfTypingOk` accepts, the lowering of the call of the invariant of the datatype
of `T` (`invLeafP`), a conjunction of such propositions, or one of the typing of the type that `T`
refines, of a component where `T` is a tuple type, and, where `T` is a datatype, it is one for each
constructor of the datatype: the branch that is taken where the value is of this constructor
(`testAt`), or the typing of a field, at the type arguments of `T` (`fieldTyAt`). As in
`unfTypingOk`, fields are only tried down to the depth at which `a` selects them
(`fieldDepthP`). -/
def typingP (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) :
    Nat → Expr → Ty → Option (Id × List Param) → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, es, T, κ, a =>
    (!Inox.FMono.propForm a && unfTypingOk R L (fun _ => false) Γ [] 40 es T κ a) || invLeafP R L Γ es T a ||
    (match a with
      | .PropAnd as => as.all (typingP R L Γ n es T κ)
      | .PropIf g a1 a2 => match κ, T with
        | some (cI, _), .ADTType _ tps => match testAt R L Γ es cI (erase_all tps) g with
          | some b => typingP R L Γ n es T κ (if b then a1 else a2)
          | none => false
        | _, _ => false
      | _ => false) ||
    (match T, κ with
      | .RefinementType _ B _, _ => typingP R L Γ n es B κ a
      | .TupleType Ts, _ => (List.range Ts.length).any fun i => match Ts[i]? with
        | some U => typingP R L Γ n (.TupleSelect es (i + 1)) U none a
        | none => false
      | .SigmaType Ps U, _ => (List.range (Ps.length + 1)).any fun i =>
        match (param_types Ps ++ [U])[i]? with
        | some V => typingP R L Γ n (.TupleSelect es (1 + i)) V none a
        | none => false
      | .ADTType s _, none => R.ctors.all fun
        | .Constructor cI s' fs => s' != s || typingP R L Γ n es T (some (cI, fs)) a
      | .ADTType s tps, some (_, fs) => decide (fieldSels es ≤ fieldDepthP 1000 a) && fs.any fun
        | .Param sel _ => match (fieldTy fs sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps)) with
          | some U => typingP R L Γ n (.ADTSelector es sel) U none a
          | none => false
      | _, _ => false)

/-- The conditions of the assumptions of the query that hold at its top (`Link.pqLow`): the
typings of the variables of the input, of closed types, unfolded and written with propositions
(`typingP`), such as the refinement typing of a variable of a datatype with an invariant, which
says that the invariant holds of the variable and of its fields. -/
def Link.guardQ (R : InputRead) (L : Link) (γ : QCtx) (p' : Expr) : Bool :=
  γ.1 && R.vars.any fun (x, _) => match R.vars.lookup x with
    | some T => closedIn 100 [] (R.tyOf x T) && typingP R L γ.2 40 (.Variable x) (R.tyOf x T) none p'
    | none => false

/-- A quantifier, or the negation of one. -/
def quantLit : Expr → Bool
  | .Forall _ _ | .PropNot (.Forall _ _) => true
  | _ => false

/-- The function `f` of the input has one parameter and a proposition for its body, whose calls
give that proposition, without getting stuck. -/
def propBody1 (Ps : List FunDef) (f : Id) : Bool :=
  match lookup_fun Ps f with
  | .Ok (.FunDef f0 _ [_] _ _ b) => f0 == f && Inox.FMono.propForm b
  | _ => false

/-- The body `e` of an invariant of one parameter `x`, under the tests `ts` of the constructor of `x`
that hold there, gives a Boolean or a proposition without getting stuck where `x` is a construction:
it is a literal, a proposition, a call of a function of one parameter whose body is a proposition
(`propBody1`) on `x` or on `x` assumed to be of a constructor that a test of `ts` says it is, or a
conditional on a test of the constructor of `x` between such bodies, as the invariant of a datatype
whose invariant holds of one constructor is. -/
def invBody (fs : List FunDef) (x : Id) : List Id → Nat → Expr → Bool
  | _, 0, _ => false
  | ts, n + 1, e => match e with
    | .BooleanLiteral _ => true
    | .IfExpr (.IsConstructor (.Variable y) c) a b =>
      y == x && invBody fs x (c :: ts) n a && invBody fs x ts n b
    | .FunctionInvocation g [] [a] => propBody1 fs g && match a with
      | .Variable y => y == x
      | .Assume (.IsConstructor (.Variable y) c) (.Variable z) => y == x && z == x && ts.contains c
      | _ => false
    | e => Inox.FMono.propForm e

/-- The function `f` of the input has one parameter and a body of `invBody`, whose calls give a
Boolean or a proposition without getting stuck. -/
def invBody1 (Ps : List FunDef) (f : Id) : Bool :=
  match lookup_fun Ps f with
  | .Ok (.FunDef f0 _ [x] _ _ b) => f0 == f && invBody Ps x [] 100 b
  | _ => false

/-- The invariants of constructors that the link lowers to predicates of the query at the top of the
query (`adtInvProp`): those whose functions, of one parameter and a body that gives a Boolean or a
proposition (`invBody1`), the link pairs with predicates of the query (`Link.predPairs`), with the
kind of their parameter. -/
def Link.invPreds (R : InputRead) (L : Link) (c : Id) : Option (Id × LK) :=
  match (L.sig R).invFn c with
  | some f =>
    if invBody1 R.funs f then
      match (L.predPairs R).find? (·.1 == f) with
      | some (_, g, [kp]) => some (g, kp)
      | _ => none
    else none
  | none => none

/-- The signature of the link where the invariants of `Link.invPreds` are lowered to the
predicates of the query that the link pairs them with. The predicates themselves are lowered with
`Link.sig`, so that their soundness gives that of these invariants. -/
def Link.sigP (R : InputRead) (L : Link) : LSig := (L.sig R).withInvPred (L.invPreds R)

/-- The leaves of the lowering of a constraint: those of `pqLeaf`, the quantifiers that hold or fail
at its top, lowered as those of the other constraints are (`plowTo`), such as a quantifier that fails
at the witnesses that the query names, and the calls of the predicates of the input at its top whose
arguments are lowered with the invariants of `Link.invPreds` (`Link.sigP`). -/
def Link.topLeaf [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (γ : QCtx) (b : Bool) (e e' : Expr) :
    Bool :=
  pqLeaf ((L.sig R).at []) γ b e e' ||
    γ.1 && b && quantLit e && !Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e' && plowTo R r L e e' ||
    γ.1 && predCallLow ((L.sigP R).at []) (L.predPairs R) γ e e'

/-- The lowering of the propositions of the input to propositions of the query of the link, with
the calls of the predicates of `Link.predPairs`, the quantifiers of the constraints (`Link.topLeaf`), and
the conditions of the assumptions of the query that hold at its top (`Link.guardQ`). -/
def Link.pqLow [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : PolLow QCtx :=
  qLowB ((L.sig R).at []) (L.predPairs R) (L.topLeaf R r) (L.guardQ R) (L.pqU R)

/-- The lemmas of the link, with the kinds of their parameters. -/
def Link.lemPairs (R : InputRead) (L : Link) : List (Id × Id × List LK) :=
  L.lem.filterMap fun (f, g) => (R.sigs.lookup f).map fun (ks, _) => (f, g, ks)

/-- The lowering of the bodies of the lemmas of the input to the conditions of those of the query:
that of the propositions of the input (`Link.pqLow0`), with the signature without lemmas. -/
def Link.lemLow (R : InputRead) (L : Link) : PolLow QCtx :=
  qLowB (L.sig R).lemSig (L.predPairs R) (pqLeaf (L.sig R).lemSig) (fun _ _ => false)
    (unfoldQ (L.sig R).lemSig L.lamCode R.funs (L.pqUfs R))

/-- The lemmas of the link are lowered to those of the query (`lemmaPairOk`), which equations
define, and so are the predicates that their bodies call, with `Link.lemLow`. -/
def lemsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  L.lem.isEmpty || (L.lemPairs R).all (fun p => lemmaPairOk (L.lemLow R) R.funs Pqs p &&
    r.equations.any fun e => (sigOf e).name == p.2.1) &&
  (L.lemPairs R).all (fun p => (R.sigs.lookup p.1).isSome && L.plainFn p.1) &&
  (L.predPairs R).all (fun p => predPairOk (L.lemLow R) (L.predSb R) R.funs Pqs p &&
    r.equations.any fun e => (sigOf e).name == p.2.1)

/-- The link with the functions of `φ` that are lemmas (`lemmaPairOk`) as lemmas (`Link.lem`). -/
def Link.withLemmas (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let lem := L.φ.filter fun (f, g) => L.plainFn f && match R.sigs.lookup f with
    | some (ks, _) => lemmaPairOk (L.lemLow R) R.funs (r.equations.map funOf) (f, g, ks)
    | none => false
  if lem.isEmpty then L else { L with lem, φ := L.φ.filter fun (f, _) => !lem.any (·.1 == f) }

/-- The link with the functions of `φ` whose bodies aren't lowered to those of the functions of
the query they are paired with (`funCheck`) paired with them only for their truth (`Link.tp`): the
link is then checked with no call of them lowered as a value, and their bodies lowered as
propositions (`predPairOk`), so that a function also called as a value keeps the check of its
body. -/
def Link.withTruthPreds (R : InputRead) (r : TermSteps) (L : Link) : Link :=
  let S := L.sig R
  let Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  let tp := L.φ.filter fun (f, g) => (r.equations.any fun e => (sigOf e).name == g) &&
    match S.funs (L.fn f) (L.θs.lookup f), lookup_fun R.funs (L.fn f) with
    | some (g, ks, k), .Ok (.FunDef _ _ _ _ _ _) => !funCheck S R Pqs (L.fn f) (L.θs.lookup f) g ks k
    | _, _ => false
  if tp.isEmpty then L else { L with tp, φ := L.φ.filter fun p => !tp.contains p }

/-- `qLowB` reads its leaves and its conditions only in the contexts `P` it is given, which its lowerings of
propositions and of bodies keep, unfolded calls included. -/
theorem qLowB_low_blow_congr {S : LSig} {prs : List (Id × Id × List LK)}
    {leaf leaf' : QCtx → Bool → Expr → Expr → Bool} {Gq Gq' : QCtx → Expr → Bool}
    {U : QCtx → Expr → Option (QCtx × Expr)} (P : QCtx → Prop)
    (hU : ∀ γ e q, P γ → U γ e = some q → P q.1)
    (hf : ∀ γ b e e', P γ → leaf γ b e e' = leaf' γ b e e')
    (h : ∀ γ p', P γ → Gq γ p' = Gq' γ p') :
    ∀ n γ, P γ →
      (∀ b e e', (qLowB S prs leaf Gq U).low n γ b e e' = (qLowB S prs leaf' Gq' U).low n γ b e e') ∧
      (∀ b e e', (qLowB S prs leaf Gq U).blow n γ b e e' =
        (qLowB S prs leaf' Gq' U).blow n γ b e e') := by
  intro n
  induction n with
  | zero =>
    exact fun _ _ => ⟨fun b e e' => by simp only [PolLow.low.eq_1],
      fun b e e' => by simp only [PolLow.blow.eq_1]⟩
  | succ n ih =>
    intro γ hγ
    obtain ⟨ih1, ih2⟩ := ih γ hγ
    have hl : ∀ b es es', (qLowB S prs leaf Gq U).lows n γ b es es' =
        (qLowB S prs leaf' Gq' U).lows n γ b es es' := by
      intro b es
      induction es with
      | nil => intro es'; cases es' <;> simp only [PolLow.lows]
      | cons e es ihs => intro es'; cases es' <;> simp only [PolLow.lows, ih1, ihs]
    refine ⟨fun b e e' => ?_, fun b e e' => ?_⟩
    · rw [PolLow.low.eq_def, PolLow.low.eq_def]
      simp only [qLowB, qLow] at ih1 hl ⊢
      rcases hq : U γ e with _ | q
      · simp only [ih1, hl, h γ _ hγ, hf γ _ _ _ hγ]
      · have := (ih q.1 (hU γ e q hγ hq)).2
        simp only [qLowB, qLow] at this
        simp only [ih1, hl, h γ _ hγ, hf γ _ _ _ hγ, this]
    · rw [PolLow.blow.eq_def, PolLow.blow.eq_def]
      simp only [qLowB, qLow] at ih1 ih2 ⊢
      rcases hq : U γ e with _ | q
      · simp only [ih1, ih2, h γ _ hγ, hf γ _ _ _ hγ]
      · have := (ih q.1 (hU γ e q hγ hq)).2
        simp only [qLowB, qLow] at this
        simp only [ih1, ih2, h γ _ hγ, hf γ _ _ _ hγ, this]

/-- The unfolded calls of `Link.pqU` are read away from the top of the query. -/
theorem pqU_inner (R : InputRead) (L : Link) :
    ∀ (γ : QCtx) e q, L.pqU R γ e = some q → q.1.1 = false := by
  intro γ e q hq
  unfold Link.pqU unfoldQ at hq
  split at hq
  · split at hq
    · split at hq
      · split at hq
        · cases hq; rfl
        · cases hq
      · cases hq
    · cases hq
  · cases hq

theorem pqLow_blow_inner [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Γ : Id → Option (Expr × LK)) (n : Nat) :
    (∀ b e e', (L.pqLow R r).low n (false, Γ) b e e' = (L.pqLow0 R).low n (false, Γ) b e e') ∧
    (∀ b e e', (L.pqLow R r).blow n (false, Γ) b e e' = (L.pqLow0 R).blow n (false, Γ) b e e') :=
  qLowB_low_blow_congr (fun γ => γ.1 = false) (fun γ e q _ hq => pqU_inner R L γ e q hq)
    (fun γ _ _ _ hγ => by simp only [Link.topLeaf, hγ, Bool.false_and, Bool.or_false])
    (fun γ _ hγ => by simp only [Link.guardQ, hγ, Bool.false_and]) n (false, Γ) rfl

/-- Away from the top of the query, `Link.pqLow` is `Link.pqLow0`. -/
theorem pqLow_inner [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Γ : Id → Option (Expr × LK)) :
    ∀ n b e e', (L.pqLow R r).low n (false, Γ) b e e' = (L.pqLow0 R).low n (false, Γ) b e e' :=
  fun n => (pqLow_blow_inner R r L Γ n).1

/-- Away from the top of the query, `Link.pqLow` lowers bodies as `Link.pqLow0` does. -/
theorem pqBlow_inner [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (Γ : Id → Option (Expr × LK)) :
    ∀ n b e e', (L.pqLow R r).blow n (false, Γ) b e e' = (L.pqLow0 R).blow n (false, Γ) b e e' :=
  fun n => (pqLow_blow_inner R r L Γ n).2

/-- The predicates that `Link.pqLow` links are those that `Link.pqLow0` does. -/
theorem predPairOk_pqLow [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (sb : List Id → List LK → Expr → Expr) (Ps Pqs : List FunDef) (p : Id × Id × List LK) :
    predPairOk (L.pqLow R r) sb Ps Pqs p = predPairOk (L.pqLow0 R) sb Ps Pqs p := by
  unfold predPairOk
  simp only [pqBlow_inner]

/-- The dispatcher of the variable `y` of the query, where the link names a function value of the
input by it: a variable or a lambda, named by its closure or by its code. -/
def Link.sideFn (L : Link) (y : Id) : Option Id :=
  match L.pre y with
  | some x => L.ψ.lookup x
  | none => (L.lm.lookup y <|> L.lc.lookup y).map (·.2.2)

/-- The constant `c` names the closures of the lambda `e`, with the lets around it, of the kind
`k` (`LSig.NamesLam`). -/
def sideLam (S : LSig) (c : Id) (e : Expr) (k : LK) : Bool :=
  (S.lamOf c e).any (·.eqB k)

theorem sideLam_spec {S : LSig} {c : Id} {e : Expr} {k : LK} (h : sideLam S c e k = true) :
    S.NamesLam c e k := by
  obtain ⟨k0, hl, hk⟩ := (Option.any_eq_true _ _).mp h
  obtain rfl := LK.eqB_eq _ _ hk
  exact LSig.lamOf_spec hl

/-- The kind of the function values that a variable of the query has for the dispatcher `h`: closures
of `n` parameters, where the query applies function values (`app`), or codes. -/
def sideKind (app : Bool) (h : Id) (n : Nat) : LK := if app then .fn h n else .code h

theorem sideKind_cases (app : Bool) (h : Id) (n : Nat) :
    sideKind app h n = .code h ∨ ∃ m, sideKind app h n = .fn h m := by
  cases app
  · exact .inl rfl
  · exact .inr ⟨n, rfl⟩

/-- The value of the variable `y` of the query, to which the expression `e` is lowered at the kind
`k` of the dispatcher `h` (`sideKind`), has the code of the value of `e`: where the query quantifies over the function values
of the type of `h` (`Link.jf`), an integer that is no code stands for one of them too, and `y` is the
variable of the query for a variable of the input, or the call of the constant of a lambda. -/
def sideCode (R : InputRead) (L : Link) (h : Id) (k : LK) (e : Expr) (y : Id) : Bool :=
  !L.jfTy (erase ((L.appTy R h).getD .UnitType)) || match e, lamSub L (.Variable y) with
  | .Variable x, _ =>
    L.pre y == some x && L.ψ.lookup x == some h && (R.vars.lookup x).any isFunArrow
  | e, .FunctionInvocation c [] args =>
    sideLam (L.sig R) c e k && capsEq (L.sig R) c (L.ctx R) args ((L.sig R).lamArgs c)
  | _, _ => false

/-- The expression `e` of the input is lowered to the variable `y` of the query at the kind `k` of the
dispatcher `h` (`sideKind`). -/
def sideLow (R : InputRead) (r : TermSteps) (L : Link) (h : Id) (k : LK) (e : Expr) (y : Id) :
    Bool :=
  fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y && sideCode R L h k e y &&
    lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L (.Variable y)) k

/-- The expression `e` of the input is lowered to the expression `e'` of the query at the kind `k` of the
dispatcher `h` (`sideKind`): `e'` is a variable (`sideLow`), or `k` is the kind of codes, and the values of
`e'` are codes (`codeShape`). -/
def sideLowE [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (h : Id) (k : LK) (e e' : Expr) : Bool :=
  match e' with
  | .Variable y => sideLow R r L h k e y
  | _ => (match k with | .code _ => true | _ => false) &&
    codeShape R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (L.dTy R h) e' &&
      lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L e') k

/-- The expression `q'` of the query says that what a variable of the input of `Link.lets` is lowered to equals what the
expression that the variable has the value of is lowered to: the code of a function value of the dispatcher that applies
it, or a value of a kind whose values are lowered to equal ones (`Link.oneLow`), as those of the datatypes, sets and
maps that hold function values. -/
def letDefOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  match q' with
  | .Equals a b => L.lets.any fun (x, e) => match L.ctx R x with
    | some (_, k) =>
      (match k with
        | .code h => sideLowE R r L h k (.Variable x) a && sideLowE R r L h k e b
        | _ => false) ||
      L.oneLow R k && lowersCheck (L.sig R) 1000 (L.ctx R) (.Variable x) (lamSub L a) k &&
        lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L b) k
    | _ => false
  | _ => false

/-- The expression `q'` of the query is a proposition or a call of a predicate under assumptions, not of `QTy`, that a
proposition of the input is lowered to where it holds (`Link.pqLow`), where the predicates of the
input that the lowering calls are lowered to predicates that equations of the query define
(`predPairOk`). -/
def pqOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  qchain q' &&
    (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      q').isNone &&
    (L.predPairs R).all (fun p => predPairOk (L.pqLow R r) (L.predSb R) R.funs
      (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) p &&
      r.equations.any fun e => (sigOf e).name == p.2.1) &&
    R.queryProps.any fun q => (L.pqLow R r).low 1000 (true, L.ctx R) true q q'

/-- The expression `q'` of the query says what follows from the truth of the quantifier `e`, which
the variable `y` stands for: where `y` is true, what `e` is lowered to (`lowerQuant`), or where `y`
is false, what the negation of `e` entails (`holdsCheck`), such as the negation of the body of `e`
at a counterexample, or what they are lowered to as propositions (`plowTo`). The input may also say what fails where `e` does
(`InputRead.failsOf`), which then holds. -/
def truthDef [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (y : Id) (e q' : Expr) : Bool :=
  match q' with
  | .Implies (.Variable z) q1 => z == y &&
    (lowerQuant R r L (lowM R r L) e q1 || plowTo R r L e q1)
  | .Implies (.Not (.Variable z)) q1 => z == y &&
    let M := keptPairs R L (linkProgram R r L) L.sortPairs
    (.PropNot e :: R.failsOf e).any fun e1 =>
      holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M (L.ctx R) R.heldFacts (L.wits R)
        L.ω (Link.exs R) 1000 e1 (lamSub L q1) ||
      plowTo R r L e1 q1
  | _ => false

/-- The variable of an implication of the query on a variable or on the negation of one. -/
def condVar : Expr → Option Id
  | .Implies (.Variable y) _ | .Implies (.Not (.Variable y)) _ => some y
  | _ => none

/-- The quantifiers of the input that hold or fail where its constraints hold (`dets`). -/
def InputRead.dets (R : InputRead) : List Expr :=
  R.queryProps.flatMap (Inox.Joined.dets 1000 (some true))

/-- Whether the expressions are the same up to the names of the variables that they bind: the input
may repeat a quantifier under other names for its parameters. -/
def sameBound (e e' : Expr) : Bool :=
  match Inox.Alpha.pairE 1000 [] e e' with
  | some prs => prs.all fun | .IdPair x y => x == y
  | none => false

/-- The expression `q'` of the query says what follows where a variable is true, not where it is
false (`condVar`). -/
def condPos : Expr → Bool
  | .Implies (.Variable _) _ => true
  | _ => false

/-- The variable `y` of the query for the truth of a quantifier is true only where the quantifier
holds: the query says what follows there. Otherwise it is false only where the quantifier fails. -/
def truthPos (r : TermSteps) (y : Id) : Bool :=
  (queryOf r.tuples (appIds r) r.query).any fun q => condPos q && condVar q == some y

/-- The expression `q'` of the query says what follows from the truth of a quantifier that a
variable of the query stands for (`truthDef`). Either the quantifier holds or fails where the
constraints of the input hold, or anyway (`InputRead.decided`), or the variable has the value for which `q'` says something only
where the quantifier holds, or only where it fails (`truthPos`). -/
def truthDefOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  match condVar q' with
  | some y => match L.truth R r y with
    | some e => (R.dets.any (sameBound · e) || truthPos r y == condPos q' || R.decided e) && truthDef R r L y e q'
    | none => false
  | none => false

/-- The link with the variables of the query that stand for the truth of quantifiers of the input:
each with a quantifier that all that the query says of its variable follows from (`truthDefOk`). -/
def Link.withTruths [ByResults] (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let Qt := queryOf r.tuples (appIds r) r.query
  let ys := (Qt.filterMap condVar).eraseDups.filter fun y => (L.pre y).isNone
  if ys.isEmpty then L else
  let D := R.dets
  let Q := D ++ R.queryProps.flatMap (propQs 1000)
  { L with tv := ys.filterMap fun y =>
      (Q.find? fun e => let det := D.any (sameBound · e)
        let dec := Thunk.mk fun _ => R.decided e
        (Qt.filter (condVar · == some y)).all fun q =>
          (det || truthPos r y == condPos q || dec.get) && truthDef R r L y e q).map (y, ·) }

/-- The conjuncts of a condition. -/
def condsOf : Expr → List Expr
  | .And es => es
  | a => [a]

/-- The conjunction of the expressions `es`: `none` where there are none, the expression where
there is one. -/
def restOf : List Expr → Option Expr
  | [] => none
  | [x] => some x
  | x :: y :: l => some (.And (x :: y :: l))

/-- The condition `a` without its conjuncts that `hd` accepts: `none` where none is left. -/
def guardRest (hd : Expr → Bool) : Expr → Option Expr
  | .And es => restOf (es.filter fun e => !hd e)
  | a => if hd a then none else some a

/-- The expression `q` of the query without the conjuncts that `hd` accepts of the conditions of
its assumptions, at most `n` deep. The condition of a negated implication is dropped where all of
its conjuncts are accepted. -/
def guardStrip (hd : Expr → Bool) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Assume a b => match guardRest hd a with
      | none => guardStrip hd n b
      | some a' => .Assume a' (guardStrip hd n b)
    | .Not (.Implies a b) => match guardRest hd a with
      | none => .Not (guardStrip hd n b)
      | some _ => .Not (.Implies a (guardStrip hd n b))
    | e => e

/-- How many assumptions and negated implications `guardStrip` goes through in `q`, at most `n`: at
a greater depth it gives the same expression. -/
def guardDepth : Nat → Expr → Nat
  | 0, _ => 0
  | n + 1, .Assume _ b => guardDepth n b + 1
  | n + 1, .Not (.Implies _ b) => guardDepth n b + 1
  | _, _ => 0

/-- The expression `q'` of the query is accepted by `ok` without the conditions of its assumptions
and of its negated implications that hold, those of `hd`, down to some depth (`guardStrip`), of those
that it has (`guardDepth`). -/
def strippedOk (hd ok : Expr → Bool) (q' : Expr) : Bool :=
  (List.range (max 1 (guardDepth 101 q'))).any fun k => ok (guardStrip hd (k + 1) q')

/-- The expression `e` is a Boolean variable of the query that nothing gives a value, and that the
model of the query makes true: it is matched with no variable of the input, witnesses nothing, stands for
the truth of no quantifier (`Link.truth`), and the query doesn't have its negation (`negated`). The
query has such a variable for whether a type has a value. -/
def freeTrue (R : InputRead) (r : TermSteps) (L : Link) (Γs : List (Id × Ty)) : Expr → Bool
  | .Variable y => L.pre y == none && ((L.wkeys R).lookup y).isNone && !L.swPart y &&
    (Γs.lookup y matches some .BooleanType) && (L.truth R r y).isNone &&
      !negated (queryOf r.tuples (appIds r) r.query) y
  | _ => false

/-- The conditions of the assumptions anywhere in the expression `q'` of the query, outside its
binders, that `hd` says hold, and the premises of implications that do (`freeTrue`). -/
def heldConds (R : InputRead) (r : TermSteps) (L : Link) (Γs : List (Id × Ty)) (hd : Expr → Bool) (q' : Expr) :
    List Expr :=
  (asmConds 100 q').filter hd ++
    (impConds 100 q').filter (freeTrue R r L Γs)

/-- The conditions of the assumptions in the bodies of the quantifiers that the expression `q'` of the
query assumes that are typings of variables which `typedAsm` says hold. -/
def heldQuants (R : InputRead) (L : Link) (Γs : List (Id × Ty)) (q' : Expr) : List Expr :=
  (quantConds 100 q').filter fun e => typedAsm R L Γs e &&
    (e matches .FunctionInvocation _ [] [.Variable _])

/-- The expression `q'` of the query, which has no equality of function values, is accepted by `ok`
without its assumptions that `hd` says hold, nor its premises that hold (`heldConds`), wherever
they are outside of its binders, or also in the quantifiers that it assumes (`heldQuants`). -/
def droppedOk (R : InputRead) (r : TermSteps) (L : Link) (Γs : List (Id × Ty)) (hd ok : Expr → Bool)
    (q' : Expr) : Bool :=
  let gs := heldConds R r L Γs hd q'
  let hs := heldQuants R L Γs q'
  let dropped (q : Expr) : Bool :=
    !Inox.Bridge.hasFnEq (dataOf r) (sigsR r) Γs (dropG gs 100 q) && ok (dropG gs 100 q)
  !gs.isEmpty && dropped q' || !hs.isEmpty && dropped (dropQ hs 100 q')

/-- The ways an expression `q'` of the query may come from the input that `linkCheckAt` accepts:
the conjunct that the constraints are lowered to (`lowerOk`), a literal of the solver (`litOk`),
a conjunct that a constraint entails (`holdsCheck`, `letsCheck`), a proposition (`plowOk`), what
follows from the truth of a quantifier (`truthDefOk`), or the conjunct that the constraints are lowered to under
assumptions that hold (`guardOkN`), such as those of the typings of the variables (`typedAsmsOk`,
`strippedOk`, `droppedOk`), or a conjunct that a
constraint entails, what a proposition is lowered to or `true`, under such assumptions, or a
proposition of the query that one of the input is lowered to (`pqOk`), or what a let binds its variable to
(`letDefOk`), or what holds whatever the values of the variables (`tautOk`). -/
def qArms [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let W := L.wkeys R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  truthDefOk R r L q' || lowerOk R L (lowM R r L) q' || litOk L W Γt Qt q' ||
    (R.finals.any fun q =>
      holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M Γ R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q') ||
      letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q (lamSub L q')) ||
    plowOk R r L q' ||
    (let ok := fun b => trueLit b || lowerOkW R r L (lowM R r L) b || (R.finals.any fun q =>
      holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M Γ R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q
        (lamSub L b)) || plowOk R r L b
    (typedAsmsOk (guardOkN R r L 3) ok 4 q' || strippedOk (guardOkN R r L 3) ok q' ||
      droppedOk R r L Γt (guardOkN R r L 3) ok q')) ||
    pqOk R r L q' || letDefOk R r L q' || tautOk (dataOf r) (sigsR r) Γt q'

/-- `lowerOk`, given the first constraint `c` after its simplification, the typings `gs` and the constraints
`Is` that it lowers. -/
def lowerOkGiven (c : Expr) (gs Is : List Expr) (R : InputRead) (L : Link) (M : List (Id × List Ty × Id))
    (q' : Expr) : Bool :=
  match Inox.Lowered.lowerC (L.sig R) L.lamCode M
      (splitRf (L.sig R) L.lamCode M (lowerForallR (L.sig R) L.lamCode [] 1000) (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q)))
      (callRc L.lamCode M (fun S => lowerForallR S L.lamCode [] 1000) (boolExpr R.funs) 1000
        (Link.operand c q') (fun e q => Inox.Lowered.exprEq 1000 e (lamSub L q)))
      (Link.binders c q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs Is with
    | some c' => Inox.Lowered.exprEq 1000 c' (lamSub L q')
    | none => false

/-- `qArms`, given what it reads of the certificate and of the link whatever the expression `q'` is, of the
constraints after their simplifications among it. -/
def qArmsGiven [ByResults] (Γ : Id → Option (Expr × LK)) (Γt : List (Id × Ty)) (Qt : List Expr)
    (W : List (Id × Ty)) (M N : List (Id × List Ty × Id)) (Hs Xs : List Expr)
    (c : Expr) (gs Is Fs : List Expr) (Ps : Thunk (List Expr)) (P : Program)
    (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  let S := L.sig R
  let plow (b : Expr) : Bool := Ps.get.any fun q => Inox.PropRead.isPropE q && plowTo R r L q b
  truthDefOk R r L q' || lowerOkGiven c gs Is R L N q' || litOk L W Γt Qt q' ||
    (Fs.any fun q =>
      holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M Γ Hs (L.wits R) L.ω Xs 1000 q (lamSub L q') ||
      letsCheck S M L.ω (skolemVars L Γt) 1000 Γ [] [] q (lamSub L q')) ||
    plow q' ||
    (let ok := fun b => trueLit b || lowerConsW R r L N gs Is b || (Fs.any fun q =>
      holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M Γ Hs (L.wits R) L.ω Xs 1000 q
        (lamSub L b)) || plow b
    let hd := heldN (guardOkGiven P Γ Γt M Hs Xs R r L) 3
    let tab := memoOf (asmParts q') hd
    (typedAsmsOk (memoAt tab hd) ok 4 q' || strippedOk (memoAt tab hd) ok q' ||
      droppedOk R r L Γt (memoAt tab hd) ok q')) ||
    pqOk R r L q' || letDefOk R r L q' || tautOk (dataOf r) (sigsR r) Γt q'

omit [Inox.Bridge.FunTyping] in
theorem qArmsGiven_eq [ByResults] (R : InputRead) (r : TermSteps) (L : Link) :
    qArmsGiven (L.ctx R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) (L.wkeys R) (keptPairs R L (linkProgram R r L) L.sortPairs)
      (lowM R r L) R.heldFacts (Link.exs R) (R.final.headD (.BooleanLiteral true)) (typings R)
      (match R.final with
        | [] => []
        | c :: cs => c :: cs.filter (boolExpr R.funs))
      (R.final ++ if R.total then [] else R.final.filterMap fun q =>
        (relaxStep R.ctors 1000 q).map fun _ => relax R.ctors R.sorts 100 q)
      (.mk fun _ => R.queryProps) (linkProgram R r L) R r L = qArms R r L := by
  funext q'
  have hg : guardOkGiven (linkProgram R r L) (L.ctx R)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (keptPairs R L (linkProgram R r L) L.sortPairs) R.heldFacts (Link.exs R) R r L = guardOk R r L := rfl
  unfold qArmsGiven qArms guardOkN
  simp only [hg, memoAt_eq]
  rfl

/-- Whether a table of the link `L` names the function `g`: the graph of the link model
(`appGraph`) answers the calls of no other function. -/
def Link.answers (L : Link) (g : Id) : Bool :=
  L.typSyms.any (·.2.2.1 == g) || (L.ψ.any (·.2 == g) || L.ψr.any (·.2 == g) || L.υ.any (·.2 == g) ||
    L.mg.any (fun m => m.h == g || m.c == g) || L.cs.any (·.1 == g) || L.fps.any (·.1 == g) ||
    (L.gt ++ L.wa).any (·.1 == g) || (L.lm ++ L.lc ++ L.lf).any (·.1 == g) ||
    L.tysAll.any (·.1 == g) || L.own g)

/-- The tables of the link say that the graph always answers the function `g`: it gives the constant
maps of a type, or the typing of the values of a type. -/
def Link.total (L : Link) (g : Id) : Bool :=
  L.cs.any (·.1 == g) || L.tysAll.any (·.1 == g)

/-- The calls of the function `s` of the query that no equation defines can't get stuck, as `s` is
marked: the graph always answers it (`Link.total`), or it is a function that the link lowers from
the input, with the body `b`, which can't get stuck, and whose result has no checks, or it is one of
`nf`, which the arm shows to never get stuck. -/
def safeFree (r : TermSteps) (L : Link) (s : Sig) (b : Expr) (nf : Id → Bool := fun _ => false) : Bool :=
  nf s.name || L.total s.name || !s.app && !s.fail && !L.answers s.name && (splitRefs b).1.isEmpty &&
    (kind (dataOf r) s.ret).isSome &&
    infer (dataOf r) (sigsR r) s.params (splitRefs b).2 == kind (dataOf r) s.ret &&
    safeB (dataOf r) (sigsR r) s.params (splitRefs b).2

/-- `safeFree`, which reads the lists of `StepsOnce` from `O`. -/
def safeFreeO (O : StepsOnce) (L : Link) (s : Sig) (b : Expr) (nf : Id → Bool := fun _ => false) : Bool :=
  nf s.name || L.total s.name || !s.app && !s.fail && !L.answers s.name && (splitRefs b).1.isEmpty &&
    (kind O.data s.ret).isSome &&
    infer O.data O.sigs s.params (splitRefs b).2 == kind O.data s.ret &&
    safeB O.data O.sigs s.params (splitRefs b).2

/-- `safeFree`, which reads the lists of `StepsOnce` once. -/
def safeFreeOnce (r : TermSteps) (L : Link) (s : Sig) (b : Expr) (nf : Id → Bool := fun _ => false) : Bool :=
  safeFreeO (stepsOnce r) L s b nf

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem safeFree_eq_once : @safeFree = @safeFreeOnce := rfl

/-- The variable `y` of the query, of the type `T`, is a part of a set of `L.sw`: its element, of the
type of the elements of the set in the query, which the semantics compares by SMT values
(`eqTyCheck`) and which has a default value (`qDflt`), or its rest, of the type of the set. The set is a
variable of the query of a witness of `W` that no variable of the input is lowered to, of the type of
sets of the query that `L.sw` gives it, and no part of a set. The variable `y` names no lambda, stands for the truth of no
quantifier and is no part of a set of integers of `L.sd`, which give other variables their values. -/
def Link.swVarOk (L : Link) (D : List Data) (W Γt : List (Id × Ty)) (y : Id) (T : Ty) : Bool :=
  (L.lc.lookup y).isNone && (L.lm.lookup y).isNone && (L.tv.lookup y).isNone &&
  L.sd.all (fun u => u.2.1 != y && u.2.2 != y) &&
  match L.sw.filter (fun t => t.2.2.1 == y || t.2.2.2 == y) with
  | [(p, Tp, e, rest)] => L.pre p == none && (W.lookup p).isSome && !L.swPart p && match Γt.lookup p with
    | some (.SetType A) => if y == e then Inox.Lowered.tyEq 100 Tp (.SetType A) &&
        Inox.Lowered.tyEq 100 T A && eqTyCheck D A && (qDflt A).isSome
      else y == rest && Inox.Lowered.tyEq 100 T (.SetType A) && eqTyCheck D A
    | _ => false
  | _ => false

/-- `linkCheckWith` where only the variables `Γq` of the query need to come from the input or to be ones
that the model gives values. The functions of `nf` may be marked to never get stuck, whatever their bodies. -/
def linkCheckOn (Γq : List (Id × Ty)) (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (nf : Id → Bool := fun _ => false) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  dataLinkCheck R L (linkProgram R r L) M &&
  ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (!s.safe || safeFree r L s b nf) &&
    if s.fail then failSigOk r L s else
    if s.app then appSigOk r L s else
    (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
      L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) || L.lf.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params (splitRefs b).2 == kind D s.ret) &&
    R.vars.all (fun p => (isPrimTy p.2 || isDataTy p.2 || isFunArrow p.2 ||
      (smKind L.τ (L.ds R) p.2).isSome || isTupTy p.2 || isConvTy p.2 || (L.fk R p.2).isSome) &&
      ((L.fk R p.2).isNone || Inox.Lowered.tyEq 1000 (erase (R.tyOf p.1 p.2)) (erase p.2) &&
        L.innerTy R (R.tyOf p.1 p.2) p.2)) &&
    Qt.all qOk &&
    L.φ.all (fun (f, _) => match S.funs (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true) &&
    Γq.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => match L.td.lookup y with
            | some (c, _) => L.tdOk R D c T' T || L.tdFnOk R D c T' T
            | none => primEq T' T || fieldTyOk L.μ T' T ||
              (isFunArrow T' && (T matches .IntegerType &&
                (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
              (match wrapTy L.τ T', T with
                | some w, .ADTType s [] => wrapOk D w.2 s
                | _, _ => false) ||
              smTyOk D L.τ L.τs (L.ds R) L.μ T' T || tupTyOk D L.μ T' T ||
              convEq D L.μ T' T || fnTyOk D L.τ L.τs (L.fk R) L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyOk D R L y T' T
        | none => if L.swPart y then L.swVarOk D W Γq y T else
          if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | some (.SetType .IntegerType) => L.sd.any (·.2.2 == y) && (T matches .SetType .IntegerType)
          | _ => (T matches .BooleanType))) &&
    L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γq.any (·.1 == y)
        | none => true
      | _ => true) &&
    L.κ.all (fun ((c, i), _) => match L.κ.lookup (c, i) with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) i c c'
      | none => true) &&
    L.κ.all (fun (p, _) => L.κ.all fun (q, _) =>
      (!(L.κ.lookup p == L.κ.lookup q) || p.1 == q.1) &&
        (p.1 != q.1 || ctorsApart (dataOf r) (L.κ.lookup p) (L.κ.lookup q))) &&
    L.σ.all (fun ((i, f), _) => L.σ.all fun ((j, g), _) =>
      !(i == j && S.fields i f == S.fields i g) || f == g) &&
    L.κ.all (fun ((c, i), _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R i fs).all (fieldKindOk (S.fieldKinds i) (L.fieldKind R i))
      | _ => true) &&
    dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ &&
    (richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kd &&
      richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kf) &&
    L.ψ.all (fun (x, g) => appCheckL R r L x g) &&
    L.ψr.all (fun (x, g) => rappCheck R r L x g) &&
    unintsCheck R r L &&
    decide (W.map Prod.fst).Nodup &&
    W.all (fun (y, _) => L.pre y == none && Γq.any (·.1 == y)) &&
    wrapLinkCheck L (linkProgram R r L) &&
    L.φ.all (fun (f, _) => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true) &&
    L.mg.all (mergeCheck R r L) &&
    L.cs.all (constCheck R r L) &&
    L.fps.all (fpCheck R r L) &&
    L.lm.all (fun p => lamFree R r L p.1) &&
    L.gt.all (gtCheck R r L) &&
    L.wa.all (waCheck R r L) &&
    ((L.quots.isNone || heldOk R.funs R.ctors R.sorts && readInvsOk R.funs R.ctors R.sorts) && typFnsCheck R r L) &&
    (decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all (fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y)) &&
      L.td.all fun (_, c, fs) => tdCtorCheck ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
        ((dataOf r).map fun d => .Sort d.name [] none none) c fs &&
          (L.refinements R).all (·.1 != c))

/-- `linkCheckOn`, which reads the lists of `StepsOnce` from `O`. -/
def linkCheckOnO (O : StepsOnce) (Γq : List (Id × Ty)) (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (nf : Id → Bool := fun _ => false) : Bool :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) O.sigs r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := O.data
  let W := L.wkeys R
  let B := freeBodiesO O R L
  let P := linkProgramO O R r L
  let E := r.equations.map funOf ++ freeDefs O.free B
  let M := keptPairs R L P L.sortPairs
  dataLinkCheck R L P M &&
  (O.free.zip B).all (fun (s, b) => (!s.safe || safeFreeO O L s b nf) &&
    if s.fail then failSigOkO O L s else
    if s.app then appSigOkO O L s else
    (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
      L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) || L.lf.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D O.sigs s.params (splitRefs b).2 == kind D s.ret) &&
    R.vars.all (fun p => (isPrimTy p.2 || isDataTy p.2 || isFunArrow p.2 ||
      (smKind L.τ (L.ds R) p.2).isSome || isTupTy p.2 || isConvTy p.2 || (L.fk R p.2).isSome) &&
      ((L.fk R p.2).isNone || Inox.Lowered.tyEq 1000 (erase (R.tyOf p.1 p.2)) (erase p.2) &&
        L.innerTy R (R.tyOf p.1 p.2) p.2)) &&
    Qt.all qOk &&
    L.φ.all (fun (f, _) => match S.funs (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S R
          E (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true) &&
    Γq.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => match L.td.lookup y with
            | some (c, _) => L.tdOk R D c T' T || L.tdFnOk R D c T' T
            | none => primEq T' T || fieldTyOk L.μ T' T ||
              (isFunArrow T' && (T matches .IntegerType &&
                (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
              (match wrapTy L.τ T', T with
                | some w, .ADTType s [] => wrapOk D w.2 s
                | _, _ => false) ||
              smTyOk D L.τ L.τs (L.ds R) L.μ T' T || tupTyOk D L.μ T' T ||
              convEq D L.μ T' T || fnTyOk D L.τ L.τs (L.fk R) L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyOk D R L y T' T
        | none => if L.swPart y then L.swVarOk D W Γq y T else
          if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | some (.SetType .IntegerType) => L.sd.any (·.2.2 == y) && (T matches .SetType .IntegerType)
          | _ => (T matches .BooleanType))) &&
    L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γq.any (·.1 == y)
        | none => true
      | _ => true) &&
    L.κ.all (fun ((c, i), _) => match L.κ.lookup (c, i) with
      | some c' => ctorCheck S R.ctors R.sorts (O.data.flatMap (ctorsOfDataR (L.refinements R)))
          (O.data.map fun d => .Sort d.name [] none none) i c c'
      | none => true) &&
    L.κ.all (fun (p, _) => L.κ.all fun (q, _) =>
      (!(L.κ.lookup p == L.κ.lookup q) || p.1 == q.1) &&
        (p.1 != q.1 || ctorsApart O.data (L.κ.lookup p) (L.κ.lookup q))) &&
    L.σ.all (fun ((i, f), _) => L.σ.all fun ((j, g), _) =>
      !(i == j && S.fields i f == S.fields i g) || f == g) &&
    L.κ.all (fun ((c, i), _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R i fs).all (fieldKindOk (S.fieldKinds i) (L.fieldKind R i))
      | _ => true) &&
    dataMapOk R.ctors R.sorts S.ctors O.data L.μ &&
    (richMapOk R.ctors R.sorts S.ctors O.data L.τ L.τs L.μ L.kd &&
      richMapOk R.ctors R.sorts S.ctors O.data L.τ L.τs L.μ L.kf) &&
    L.ψ.all (fun (x, g) => appCheckLO O R r L x g) &&
    L.ψr.all (fun (x, g) => rappCheckO O R r L x g) &&
    unintsCheck R r L &&
    decide (W.map Prod.fst).Nodup &&
    W.all (fun (y, _) => L.pre y == none && Γq.any (·.1 == y)) &&
    wrapLinkCheck L P &&
    L.φ.all (fun (f, _) => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R
          E (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true) &&
    L.mg.all (mergeCheck R r L) &&
    L.cs.all (constCheck R r L) &&
    L.fps.all (fpCheck R r L) &&
    L.lm.all (fun p => lamFree R r L p.1) &&
    L.gt.all (gtCheckO O R r L) &&
    L.wa.all (waCheckO O R r L) &&
    ((L.quots.isNone || heldOk R.funs R.ctors R.sorts && readInvsOk R.funs R.ctors R.sorts) && typFnsCheck R r L) &&
    (decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all (fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y)) &&
      L.td.all fun (_, c, fs) => tdCtorCheck (O.data.flatMap (ctorsOfDataR (L.refinements R)))
        (O.data.map fun d => .Sort d.name [] none none) c fs &&
          (L.refinements R).all (·.1 != c))

/-- `linkCheckOn`, which reads the lists of `StepsOnce` once. -/
def linkCheckOnOnce (Γq : List (Id × Ty)) (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (nf : Id → Bool := fun _ => false) : Bool :=
  linkCheckOnO (stepsOnce r) Γq qOk R r L nf

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem linkCheckOn_eq_once : @linkCheckOn = @linkCheckOnOnce := rfl

/-- The input is lowered to the program and the query that Logos reads from the certificate:
the equations define every function that the query calls, each expression of the query is
accepted by `qOk`, the functions that they call are lowered to those of the program, and each
variable of the query is a variable of the input of its type, matched with no other, or a
Boolean. -/
abbrev linkCheckWith (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckOn (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) qOk R r L

/-- `linkCheckWith` where each expression of the query comes from the input in one of the ways
of `qArms`. -/
def linkCheckAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith (qArms R r L) R r L

/-- `linkCheckAt`, which reads the certificate and the link once for all the expressions of the query. -/
def linkCheckOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let tab := L.ctxTab R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  let N := lowM R r L
  let fin := R.final
  let gs := typings R
  let Hs := gs ++ pathTypings R ++ fin
  let Xs := Link.exsOf R.funs fin
  let W := Xs.flatMap (witKeysC R.funs (L.wits R) L.ω)
  let Fs := fin ++ if R.total then [] else fin.filterMap fun q =>
    (relaxStep R.ctors 1000 q).map fun _ => relax R.ctors R.sorts 100 q
  let Is := match fin with
    | [] => []
    | c :: cs => c :: cs.filter (boolExpr R.funs)
  linkCheckWith (qArmsGiven (tabAt tab (L.ctx R)) Γt Qt W M N Hs Xs (fin.headD (.BooleanLiteral true)) gs Is Fs
    (.mk fun _ => R.queryProps) (linkProgram R r L) R r L) R r L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem linkCheckAt_eq_once : @linkCheckAt = @linkCheckOnce := by
  funext _ R r L
  unfold linkCheckAt linkCheckOnce linkCheckWith linkCheckOn
  simp only [Link.ctxTab, tabAt_eq]
  exact congrArg (fun q => linkCheckOn _ q R r L) (qArmsGiven_eq R r L).symm

/-- The functions of `φ` whose bodies are lowered without assuming refinements of results of
calls, where those of `rf` are: those that remain where the others are left out, `n` times. -/
def Link.rfreeOf (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let rf := L.rf.filter fun f => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => false
    if rf.length == L.rf.length then rf else Link.rfreeOf R r n { L with rf }

/-- `Link.rfreeOf`, which reads the lists of `StepsOnce` from `O` and has the functions `es` of the
equations, and reads the bodies of the others once for all functions of `rf`. -/
def Link.rfreeOfO (O : StepsOnce) (R : InputRead) (es : List FunDef) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let ds := Thunk.mk fun _ => es ++ freeDefs O.free (freeBodiesO O R L)
    let rf := L.rf.filter fun f => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R ds.get (L.fn f) (L.θs.lookup f) g ks k
      | none => false
    if rf.length == L.rf.length then rf else Link.rfreeOfO O R es n { L with rf }

/-- `Link.rfreeOf`, which reads the lists of `StepsOnce` once. -/
def Link.rfreeOfOnce (R : InputRead) (r : TermSteps) (n : Nat) (L : Link) : List Id :=
  Link.rfreeOfO (stepsOnce r) R (r.equations.map funOf) n L

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.rfreeOf_eq_once : @Link.rfreeOf = @Link.rfreeOfOnce := by
  funext R r n L
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [Link.rfreeOf, ih]
    rfl

/-- The function `h` of `φ` is lowered by the checks of the calls of the invariants
(`Inox.Lowered.LSig.invB`) to a function that the query doesn't answer with the representations of
quotients (`Quots.ans`). -/
def Link.invFunOk (L : Link) (R : InputRead) (r : TermSteps) (h : Id) : Bool :=
  match (L.sig R).invFuns (L.fn h) (L.θs.lookup h) with
  | some (g, ks, k) => funCheck (L.sig R).invB R
      (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn h)
      (L.θs.lookup h) g ks k && !L.quots.any (·.ans.contains g)
  | none => false

/-- The functions of `φ` that the checks of the calls of the invariants lower, where those of `ri`
are: those that remain where the others are left out, `n` times. -/
def Link.rinvOf (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.ri
  | n + 1, L =>
    let ri := L.ri.filter (L.invFunOk R r)
    if ri.length == L.ri.length then ri else Link.rinvOf R r n { L with ri }

/-- Each function of `φ` that the checks of the calls of the invariants lower is lowered by them
(`Link.invFunOk`). -/
def invFunsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  L.φ.all fun (h, _) => ((L.sig R).invFuns (L.fn h) (L.θs.lookup h)).isNone || L.invFunOk R r h

/-- `L` where the lowering assumes the refinements of the results of calls of the uninterpreted
functions of `refsOf`. -/
def Link.withRefs (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let L0 := { L with ur := L.refsOf R, rf := L.φ.map Prod.fst }
  { L0 with rf := Link.rfreeOf R r (L.φ.length + 1) L0 }

/-- The variables `ys` of the query are matched by `Γ` with variables of the input of the same names,
whose values are lowered to theirs at the kinds `ks`: a variable of signed bit-vectors is read as the signed
view of that of the query, whose values are the bits. -/
def witArgsOk (Γ : Id → Option (Expr × LK)) : List LK → List Id → Bool
  | [], [] => true
  | k :: ks, y :: ys => (match Γ y with
      | some (.Variable y', k') => y' == y && Sub k' k
      | some (.BVUnsignedToSigned (.Variable y'), .bv true w) => y' == y && Sub (.sbv w) k
      | _ => false) && witArgsOk Γ ks ys
  | _, _ => false

/-- The type of two function values of `Link.dw` says that each has values where the other has them: it is a refinement
of the type of functions. -/
def hasTy : Ty → Bool
  | .RefinementType _ _ _ => true
  | _ => false

/-- The dispatcher of the function values that `t` applies, one of which is `a`: `t` itself where it
applies codes, and that of the variable `a` where it applies closures. -/
def Link.sideApp (L : Link) (t : Sig) (a : Expr) : Option Id :=
  if t.app then match a with
    | .Variable y => L.sideFn y
    | _ => none
  else some t.name

/-- The graph answers the applications of function values of the result type `U` with values of the
type `T'` of Logos: they are lowered as `resOk` says, or they are the codes of function values. -/
def Link.ansTy (L : Link) (R : InputRead) (r : TermSteps) (U T' : Ty) : Bool :=
  resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' ||
    ((T' matches .IntegerType) && (U matches .FunctionType _ _) && (fnRes L.fg U).isNone)

/-- The results of the kind `k` and the type `U` of the input, of the type `T'` of Logos, are of one
class where they are lowered to one SMT value: the semantics compares them as the query does, or the
classes are known from the lowerings. -/
def Link.injTy (L : Link) (R : InputRead) (r : TermSteps) (k : LK) (U T' : Ty) : Bool :=
  let S := L.sig R
  eqTyCheck (dataOf r) T' &&
    (eqLK S.eqSorts S.clSorts k && foTy R.sorts (foSorts R.ctors R.sorts) U &&
        foKeys R.ctors R.sorts U ||
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) && L.classOk R k U &&
        finFreeD (dataOf r) T')

/-- A witness that the function values of the expressions `a` and `b` of the query differ, applied by `t`
to the variables `ws`: two expressions `f` and `g` of the input are lowered to `a` and `b`
(`sideLowE`), and the link reads the arguments from variables of the input
whose values are arguments where the applications of `f` and `g` differ if `f` and `g` do
(`Link.dw`): the values of `a` and `b` are the closures that apply `f` and `g` through one function of the graph, or
their codes for this function, which the query calls (`sideKind`), of parameters of the kinds of the arguments and of results whose
classes are known from their SMT values (`Link.injTy`). The conditions
under which the function values exist (`sideGuard`) are lowered to each other. If `has`, each of `f` and `g` has
values where the other has them (`hasTy`). -/
def diffWitOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (has : Bool) (t : Sig) (a b : Expr) (ws : List Id) : Bool :=
  let S := L.sig R
  let D := dataOf r
  match L.sideApp t a with
  | some h =>
    match S.apps h, L.appTy R h with
    | some (ks, k), some (.FunctionType Ts U) =>
      (t.app || t.name == h && !t.prop) &&
        L.injTy R r k (erase U) t.ret && L.ansTy R r U t.ret &&
        witArgsOk (L.ctx R) ks ws &&
        L.dw.any fun p => p.2.2.1 == ws &&
          tyEq 100 (erase p.2.2.2) (erase (.FunctionType Ts U)) && (!has || hasTy p.2.2.2) &&
          sideLowE R r L h (sideKind t.app h ks.length) p.1 a &&
          sideLowE R r L h (sideKind t.app h ks.length) p.2.1 b &&
          lowersCheck S 1000 (L.ctx R) (sideGuard (ctorGuard R.ctors) p.1 p.2.1)
            (lamSub L (sideGuard (dataGuard D) a b)) .prim
    | _, _ => false
  | none => false

/-- `diffWitOk` of a witness with failures whose definition is a step. -/
def witFOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (w : WitF) : Bool :=
  diffWitOk R r L false w.2.1 (.Variable w.2.2.1.1) (.Variable w.2.2.2.1.1) (w.2.2.2.2.map Prod.fst)

/-- `diffWitOk` of a witness of any two expressions of the query, at the link without and with the
refinements of the results of calls. If `has`, each function value has values where the other has them. -/
def witTOk [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (has : Bool) (w : WitT) : Bool :=
  diffWitOk R r { L with ur := [] } has w.app w.a w.b (w.ws.map Prod.fst) &&
    diffWitOk R r (L.withRefs R r) has w.app w.a w.b (w.ws.map Prod.fst)

theorem withRefs_refinements {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).refinements R = L.refinements R := rfl

theorem withRefs_ctors {R : InputRead} {r : TermSteps} (L : Link) :
    ((L.withRefs R r).sig R).ctors = (L.sig R).ctors := rfl

section
variable {R : InputRead} {L : Link} {ur : List (Id × List Id × Id × Expr)} {rf : List Id}

mutual
theorem argN_refs : ∀ T : Ty, ({ L with ur := ur, rf := rf } : Link).argN R T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_refs T]
  | .TupleType Ts => by simp only [Link.argN, argNs_refs Ts]
  | .SetType E => by simp only [Link.argN, argN_refs E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_refs B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl

theorem argNs_refs : ∀ Ts : List Ty, ({ L with ur := ur, rf := rf } : Link).argNs R Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_refs T, argNs_refs Ts]
end

theorem refPar_refs : ({ L with ur := ur, rf := rf } : Link).refPar R = L.refPar R := by
  funext T
  simp only [Link.refPar, Link.argC, argN_refs]
  rfl

theorem refsOf_refs : ({ L with ur := ur, rf := rf } : Link).refsOf R = L.refsOf R := by
  unfold Link.refsOf
  simp only [refPar_refs]
  rfl

end

theorem withRefs_ur {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).ur = (L.withRefs R r).refsOf R := refsOf_refs.symm

/-- `linkCheckAt` of the link `L`, or of it where the lowering assumes the refinements of results
of calls (`Link.withRefs`), which universal quantifiers can't be lowered with, for an input without
quotients. -/
def linkCheck [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.quots.isNone && giOk R r L) && (lemsCheck R r { L with ur := [] } && linkCheckAt R r { L with ur := [] } ||
    (!(L.refsOf R).isEmpty && (lemsCheck R r (L.withRefs R r) && linkCheckAt R r (L.withRefs R r))))

theorem linkCheck_noQuots [ByResults] {R : InputRead} {r : TermSteps} {L : Link} (h : linkCheck R r L = true) :
    L.quots = none :=
  Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem linkCheck_giOk [ByResults] {R : InputRead} {r : TermSteps} {L : Link} (h : linkCheck R r L = true) :
    giOk R r L = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- The arguments of the calls of the function `g` of one parameter in the conditions of the
expression `e` of the query, `n` deep. -/
def callArgs (g : Id) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .FunctionInvocation g' [] [s] => if g' == g then [s] else callArgs g n s
    | .Assume a b | .Implies a b => callArgs g n a ++ callArgs g n b
    | .And es | .Or es => es.flatMap (callArgs g n)
    | .Not a => callArgs g n a
    | .IfExpr c a b => callArgs g n c ++ callArgs g n a ++ callArgs g n b
    | _ => []

/-- The link with types for the typing symbols of the query whose names give no type, or one that
mentions variables: that of a path of the input, or of a witness, whose lowering the query calls
the symbol at (`pathTypedAsm`, `witTypedAsm`, `depTypedAsm`), or, where there is none, the type of
the name, as it is where it mentions variables of the input only, which then have the values that the
input gives them (`Link.tysD`). The functions that merge maps then have the types whose typings they
assume (`Link.typeMerge`). -/
def Link.withPathTys (L : Link) (checked : Checked) (R : InputRead) (r : TermSteps) : Link :=
  let Qt := queryOf r.tuples (appIds r) r.query
  let kindAt (T : Ty) : LK := match wrapTy L.τ T with
    | some c => .wrap c
    | none => ((ekOf L.τ (L.ds R) T).or ((L.gk R T).or (L.fk R T))).getD (kindOfTy T)
  -- the function values of a path are of the kind that the path is lowered at
  let kindOf (p : Expr) (T : Ty) : LK := if !isFnTy T then kindAt T else
    match Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) p with
    | some (_, k) => k
    | none => kindAt T
  let found : List (Id × LK × Ty × List (Id × Expr)) :=
    ((typingSymbolNames checked).filter fun (g, _) =>
      !L.tys.any fun t => t.1 == g && closedIn 100 [] t.2.2).filterMap fun (g, _) =>
    (Qt.flatMap (callArgs g 1000)).findSome? fun e =>
      (((pathsTo R L (L.sig R) (L.ctx R) 1000 e).findSome? fun p =>
          (depTy R 1000 p).map fun t => (kindOf p t.1, t.1, t.2)) <|>
        ((L.wkeys R).filter fun (y, T) => adtWitOk R L y && closedIn 100 [] T).findSome? fun (y, T) =>
          (pathsTo (R.only y T) L (L.sig R) (L.witCtx R y T) 1000 e).findSome? fun p =>
            (depTy (R.only y T) 1000 p).map fun t => (kindAt t.1, t.1, t.2)).map (g, ·)
  let found := found.filter fun t => tysCheck R r L (t.1, t.2.1, t.2.2.1)
  let (tys, tysD) := found.partition fun t => closedIn 100 [] t.2.2.1
  let (inp, named) := (L.tys.filter fun t => !found.any (·.1 == t.1)).partition fun t =>
    !closedIn 100 [] t.2.2 && closedIn 100 (R.vars.map Prod.fst) t.2.2
  let L : Link := { L with
    tys := named ++ tys.map fun t => (t.1, t.2.1, t.2.2.1)
    tysD := tysD ++ inp.map fun t => (t.1, t.2.1, t.2.2, []) }
  { L with mg := L.mg.map (L.typeMerge r) }

/-- The link with the types of the query of the parameters of the typing symbols of the types of
`Link.decDeep`, where they are of `deepSort` (`Link.symTy`). -/
def Link.withDeepTys (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let parOf (g : Id) : Option (List Ty) := ((freeSigs r).find? (·.name == g)).map (·.params.map Prod.snd)
  let sy := L.tys.filterMap fun (g, _, T) => if L.decDeep R T || (L.gk R T).isSome then match parOf g with
      | some [A] => if (L.decDeep R T && deepSort R r L T A ||
          !L.decDeep R T && Inox.Lowered.tyEq 100 A (lowTy L.τs L.μ T)) && L.tys.all fun (g', _, T') =>
          !tyBeq T T' || (parOf g').any (tysEqB [A]) then some (T, A) else none
      | _ => none
    else none
  { L with sy }

/-- The link where the fields of function values of the instances of the datatypes that no
function of the query applies (`Link.ψ`) are applied by the function of `Link.wa` of their type,
such as that of the elements of a list of functions, which `Link.ψ` has then in place of
`Link.wa`. -/
def Link.withFieldApps (L : Link) (R : InputRead) : Link :=
  let fields := (L.instIds R).flatMap fun i => R.ctors.flatMap fun
    | .Constructor _ s fs => if s == L.srt i then fs.map (L.fieldKey i <| paramName ·) else []
  let ms := fields.filterMap fun f => if (L.ψ.lookup f).isSome then none else
    (L.fieldFnTy R f).bind fun T => (L.wa.find? fun p => tyEq 100 p.2 T).map (f, ·.1)
  { L with ψ := L.ψ ++ ms, wa := L.wa.filter fun p => ms.all (·.2 != p.1) }

/-- The link where the results of the applications of curried function values, which the query applies
only where calls return them, are applied by the function of `Link.wa` of their type, which `Link.ψr`
has then in place of `Link.wa`. -/
def Link.withResultApps (L : Link) (R : InputRead) : Link :=
  let ms := L.ψ.filterMap fun (x, _) => if (L.ψr.lookup x).isSome then none else match L.xTy R x with
    | some (.FunctionType _ T@(.FunctionType _ _)) => (L.wa.find? fun p => tyEq 100 p.2 T).map (x, ·.1)
    | _ => none
  { L with ψr := L.ψr ++ ms, wa := L.wa.filter fun p => ms.all (·.2 != p.1) }

/-- The link where the results of the applications of curried function values are applied by a function
of `Link.wa`, and no longer by `Link.ψr`, where another function of `Link.wa` applies the function
values of their type: the function of the query takes its place, so that these results and the other
function values of the type are codes that the same function applies, also where they are arguments. -/
def Link.withResultCodes (L : Link) (R : InputRead) : Link :=
  let ms := L.ψr.filterMap fun (x, g) => match L.xTy R x with
    | some (.FunctionType _ T@(.FunctionType _ _)) =>
      (L.wa.find? fun p => "lamP$".isPrefixOf p.1 && tyEq 100 p.2 (erase T)).map fun p => (p.1, x, g)
    | _ => none
  let gs := ms.map (·.2.2)
  { L with
    ψr := L.ψr.filter fun p => !gs.contains p.2
    wa := L.wa.map fun p => match ms.lookup p.1 with
      | some (_, g) => (g, p.2)
      | none => p
    wr := L.wr.map fun p => match ms.lookup p.2 with
      | some (_, g) => (p.1, g)
      | none => p }

/-- The datatypes `Ts`, and those in the types of their fields, `n` fields deep: each with the refinements of its
type arguments (`typeDatasClosure` has one for all those that are the same without them). -/
def fieldDatas (R : InputRead) : Nat → List Ty → List Ty
  | 0, Ts => Ts
  | n + 1, Ts =>
    let more := Ts.flatMap fun
      | .ADTType s tps => match lookup_sort R.sorts s with
        | .Ok (.Sort _ tparams _ _) => R.ctors.flatMap fun
          | .Constructor _ s1 fs => if s1 != s then [] else
            (param_types (Inox.Simplified.substParams (tparams.zip tps) fs)).flatMap (typeDatas 100)
        | _ => []
      | _ => []
    let all := more.foldl (fun acc T => if acc.any (tyEq 100 T) then acc else acc ++ [T]) Ts
    if all.length == Ts.length then Ts else fieldDatas R n all

/-- The link where the datatypes of the typing symbols that differ from those of `Link.kf` only in the names
of the variables of the refinements of their type arguments are lowered as these are, along the types
of their fields: the symbols that guard the parameters of quantifiers have names of their own there. So
are the datatypes that the sets, maps and tuples of these types hold, and those of the fields of these
datatypes (`fieldDatas`). -/
def Link.withAlphaTys (L : Link) (R : InputRead) : Link :=
  let datas (T : Ty) : List Ty := if isFnTy T then [] else typeDatas 100 T
  let new := ((fieldDatas R 10 (L.tys.flatMap fun (_, _, T) => datas T)).filterMap fun T => match T with
    | .ADTType s tps => if L.kf.any fun q => tyEq 100 (.ADTType q.1 q.2) T then none else
        (L.kf.find? fun q => tyAlpha T (.ADTType q.1 q.2)).bind fun q =>
          (L.μ.find? fun p => tyEq 100 p.1 (richTy (.ADTType q.1 q.2))).map fun p =>
            (s, tps, p.2, L.kd.any fun q' => tyEq 100 (.ADTType q'.1 q'.2) (.ADTType q.1 q.2))
    | _ => none).foldl (fun acc e =>
      if acc.any fun e' => tyEq 100 (.ADTType e'.1 e'.2.1) (.ADTType e.1 e.2.1) then acc
      else acc ++ [e]) []
  if new.isEmpty then L else
  let L' : Link := { L with
    μ := L.μ ++ new.map fun (s, tps, s', _) => (richTy (.ADTType s tps), s')
    kf := L.kf ++ new.map fun (s, tps, _) => (s, tps)
    kd := L.kd ++ new.filterMap fun (s, tps, _, d) => if d then some (s, tps) else none }
  { L' with tys := L.tys.map fun (g, k, T) =>
      if (datas T).any fun U => new.any fun e => tyEq 100 (.ADTType e.1 e.2.1) U then
        (g, ((ekOf L'.τ (L'.ds R) T).or ((L'.gk R T).or (L'.fk R T))).getD k, T)
      else (g, k, T) }

/-- The link where the typing symbols of the types of the uninterpreted functions without their
refinements are those of the types with them, where the functions needn't terminate outside of the
refinements of their parameters (`totalFnTy`), also where these functions are read as variables: Inox
names the typing of such a function without the refinements, also where functions are total, and the
interpretation is of the type with them only (`Link.utypOf`). -/
def Link.withUnintTys (L : Link) (R : InputRead) : Link :=
  if !R.total then L else
  let Ts := L.ψ.filterMap fun (f, _) =>
    ((L.unintTyOf R f).or ((R.vars.lookup f).map (R.tyOf f))).filter fun T => isFnTy T && !totalFnTy R.detTy T
  { L with tys := L.tys.map fun (g, k, T) =>
      (g, k, if k matches .any | .code _ then (Ts.find? fun U => tyEq 100 (erase U) T).getD T else T) }

/-- The instances `S` of functions, and those of the functions that their bodies call at them, `n` calls deep. -/
def usedInsts (R : InputRead) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, S => S
  | n + 1, S =>
    let new := S.flatMap fun p => match lookup_fun R.funs p.1 with
      | .Ok (.FunDef _ xs _ _ _ body) => callInsts (xs.zip p.2) 10000 body
      | _ => []
    let S' := new.foldl (fun acc p =>
      if acc.any fun q => q.1 == p.1 && Inox.Lowered.tysEqB q.2 p.2 then acc else acc ++ [p]) S
    if S'.length == S.length then S else usedInsts R n S'

/-- The instances of the invariants and of the equalities of the datatypes in `Ts` and in their fields. -/
def invInsts (R : InputRead) (Ts : List Ty) : List (Id × List Ty) :=
  (fieldDatas R 10 (Ts.flatMap (typeDatas 100))).flatMap fun
    | .ADTType s Us => match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ inv eq) => (inv.toList ++ eq.toList).map (·, Us)
      | _ => []
    | _ => []

/-- The link where the functions that the input has at type arguments that differ only in their refinements, as the
invariants of datatypes at `Int` and at a refinement of it, are of none of these instances, if the function of the
query is their lowering whatever the type arguments are (`funCheck`): the solver has the same sorts for such
type arguments, and one function for these instances. -/
def Link.untwin (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let own := L.θs.filter fun (h, _) => (L.fi.lookup h).isNone && !(R.unintTys.any (·.1 == h))
  if own.isEmpty || !hasRich R then L else
  let cs := R.query.flatMap (callInsts [] 10000)
  let is := usedInsts R 20 (cs ++ invInsts R (R.vars.map (·.2) ++ cs.flatMap (·.2)))
  let twin := own.filter fun (h, θ) => is.any fun (f, θ') => f == h &&
    !Inox.Lowered.tysEqB θ' θ && Inox.Lowered.tysEqB (erase_all θ') (erase_all θ)
  if twin.isEmpty then L else
  let without (hs : List (Id × List Ty)) : Link :=
    { L with θs := L.θs.filter fun (h, _) => !hs.any (·.1 == h) }
  let L' := without twin
  let S := L'.sig R
  let E := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L')
  without <| twin.filter fun (h, _) => match S.funs h none with
    | some (g, ks, k) => funCheck S R E h none g ks k
    | none => false

/-- The link of `Link.chooseWith`, with names of their own for the lambdas of
the bodies of functions where the link with them links, and otherwise without them; and with types
for the typing symbols whose names give none (`Link.withPathTys`), with types of the query for the typing symbols of the
types of sets, maps and tuples that hold function values (`Link.withDeepTys`), with the typing symbols
that guard the quantifiers in the bodies of functions (`Link.withQuantGuards`), and then with the variables for the
truth of quantifiers (`Link.withTruths`), which these symbols may guard too. The typing symbols of
uninterpreted functions have the types with refinements (`Link.withUnintTys`) where the link links with
them. The fields that no
function applies, and the results of curried function values that it applies only where calls return
them, have that of their type (`Link.withFieldApps`, `Link.withResultApps`) where the link links with
it, and so are the results that are codes as the other function values of their type
(`Link.withResultCodes`). The types of typing symbols may name the variables of refinements in their own way
(`Link.withAlphaTys`). The functions that are lemmas (`Link.withLemmas`) are lemmas where the link
with them links. -/
def Link.chooseAs [ByResults] (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps)
    (rich : Bool) (own : List (Id × Id) := []) (bare : Bool := false) : Link :=
  let L := (((((((Link.chooseWith certificate checked R r true rich own bare).untwin R r).withQuantTys R r).withPathTys
    checked R r).withAlphaTys R).withDeepTys R r).withQuantGuards R r).withTruths R r
  let U := L.withUnintTys R
  let L := if (U.tys.zip L.tys).any (fun (t, t') => !tyEq 100 t.2.2 t'.2.2) && linkCheck R r U then U else L
  let F := (L.withFieldApps R).withResultApps R
  let C := L.withResultCodes R
  let X := if (F.ψ.length != L.ψ.length || F.ψr.length != L.ψr.length) && linkCheck R r F then F else
    if C.ψr.length != L.ψr.length && !linkCheck R r L && linkCheck R r C then C else
    if L.lf.any (fun p => "lamB$".isPrefixOf p.1) && !linkCheck R r L then
      (((((((Link.chooseWith certificate checked R r false rich own bare).untwin R r).withQuantTys R r).withPathTys
        checked R r).withAlphaTys R).withDeepTys R r).withQuantGuards R r).withTruths R r
    else L
  let W := X.withLemmas R r
  let W := if !W.lem.isEmpty && linkCheck R r W then W else X
  let T := W.withTruthPreds R r
  let T := if !T.tp.isEmpty && linkCheck R r T then T else W
  let K := T.withTypFnsK R r (typingFunNames checked)
  if !K.typFnsK.isEmpty && linkCheck R r K then K else T

/-- The link that the checks are of (`Link.chooseAs`): where it doesn't link and quantifiers range over
datatypes at refined type arguments, or variables and functions are of such types (`hasRich`), the
one that reads these with the kinds of their fields, if that links. Under partial functions, where
neither links, the one that lowers local definitions whose values may have none (`Link.looseLets`), if
that links. Where the first has instances of generic functions that no call gives and doesn't link, it is the
one without them (`bare`), if that links. -/
def Link.choose [ByResults] (certificate : Sexp) (checked : Checked) (R : InputRead) (r : TermSteps)
    (own : List (Id × Id) := []) : Link :=
  let L := Link.chooseAs certificate checked R r false own
  let L :=
    if L.θs.isEmpty then L else
    let is := (Link.found R r).finsts
    if L.θs.all (fun (f, _) => is.any fun (f', θ, _) => f' == f && !θ.isEmpty) || linkCheck R r L then L else
    let B := Link.chooseAs certificate checked R r false own (bare := true)
    if linkCheck R r B then B else L
  if R.total && !hasRich R || linkCheck R r L then L else
  let L' := if hasRich R then Link.chooseAs certificate checked R r true own else L
  if hasRich R && linkCheck R r L' then L' else
  let Ls := { L with looseLets := true }
  if !R.total && linkCheck R r Ls then Ls else L

/-- An expression of the query that `lowerCheck` accepts: the conjunct that the constraints of
the input are lowered to (`lowerOk`), or a literal of the solver that values of the variables of
the query make true whatever those of the input (`litOk`). -/
def lowerLit (R : InputRead) (r : TermSteps) (L : Link) (q' : Expr) : Bool :=
  lowerOk R L (lowM R r L) q' ||
    litOk L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) q'

/-- The query is the lowering of the input: each of its expressions is the conjunct that the
constraints of the input are lowered to, or a literal of the solver (`lowerLit`), and nothing
else of `qArms`; the rest of `linkCheckWith` names the functions and the variables of the query. -/
def lowerCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  linkCheckWith (lowerLit R r { L with ur := [] }) R r { L with ur := [] } ||
    (!(L.refsOf R).isEmpty && linkCheckWith (lowerLit R r (L.withRefs R r)) R r (L.withRefs R r))

end Inox.Joined
