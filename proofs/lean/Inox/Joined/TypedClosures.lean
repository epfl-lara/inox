/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Stored
public import Inox.Joined.GTMono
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
# Values of type-checked closures

A value of the type `T` is, for the proofs, one of `TCW` at `T` without its refinements: its
closures, at any depth, have bodies that type check (`tcE`), and capture such values at their
types. Its datatypes with an equality of their own carry the typing of this equality (`EqEv`). They
are related to themselves (`tcv_tr`): `TR` by its syntactic cases only.

`TCVA` also asks of the parts of a value what `A` says: nothing for `TCW`, which
doesn't read the oracle, and what `semantics.md` checks for `TCV`, of whose closures the semantics
admits each one, at any depth. The values that `semantics.md` admits are values of `TCV`
(`tcad_of_admissible`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- The types of a context without their refinements. -/
theorem ibVarTy_map_erase (x : Id) : ∀ Γ : List (Id × Ty),
    ibVarTy (Γ.map fun p => (p.1, erase p.2)) x = (ibVarTy Γ x).map erase
  | [] => rfl
  | (y, U) :: Γ => by
    simp only [List.map_cons, ibVarTy]
    split
    · rfl
    · exact ibVarTy_map_erase x Γ

/-- The types that the type bindings `tys` bind are declared. -/
def TysDecl (P : Program) (tys : List TypeBinding) : Prop :=
  ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
    declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true

/-- What evaluation keeps of the typing substitution `σ` and the type bindings `tys`: without
type parameters there are no bindings, and the bound types are declared. -/
def TysOk (P : Program) (σ : List (Id × Ty)) (tys : List TypeBinding) : Prop :=
  (σ = [] → tys = []) ∧ TysDecl P tys

theorem tysDecl_nil {P : Program} : TysDecl P [] := fun _ _ _ h => by cases h

theorem tysOk_nil {P : Program} {σ : List (Id × Ty)} : TysOk P σ [] :=
  ⟨fun _ => rfl, tysDecl_nil⟩

/-- The free variables of `e` that `Γ` types are at declared types. -/
def CtxDecl (ss : List ADTSort) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → declared_type ss (erase T) = true

theorem ctxDecl_of_mem {ss : List ADTSort} {e : Expr} : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, occurs_free p.1 e = true → declared_type ss (erase p.2) = true) → CtxDecl ss Γ e
  | [], _ => fun x T hx _ => by simp [ibVarTy] at hx
  | (y, U) :: Γ, h => fun x T hx hf => by
    simp only [ibVarTy] at hx
    split at hx
    · rename_i hxy
      subst hxy; cases hx
      exact h _ List.mem_cons_self hf
    · exact ctxDecl_of_mem (fun p hp => h p (List.mem_cons_of_mem _ hp)) x T hx hf

/-- What is asked of the data values, sets, bags, maps and closures in values of type-checked closures,
at their types, beyond that they are of these types. -/
abbrev Ask := Ty → Value → Prop

/-- Nothing beyond the types, whatever the oracle. -/
@[reducible] def Ask.none (_O : Oracle) : Ask := fun _ _ => True

/-- What an ask that says which closures are opaque by the oracle asks at a type of dependent functions,
which no value has: at `opaqueTy`, that the closure is admissible and opaque. -/
def opaqueAsk (O : Oracle) (P : Program) (ps : List Param) (U : Ty) (f : Value) : Prop :=
  ∀ Ts, ps = [.Param "$opaque" (.TupleType Ts)] →
    Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) f = true ∧ O.Opaque P Ts U f

theorem opaqueAsk_opaqueTy {O : Oracle} {P : Program} {Ts : List Ty} {U : Ty} {f : Value} :
    opaqueAsk O P [.Param "$opaque" (.TupleType Ts)] U f ↔
      Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) f = true ∧ O.Opaque P Ts U f :=
  ⟨fun h => h Ts rfl, fun h Ts' e => by
    simp only [List.cons.injEq, Param.Param.injEq, Ty.TupleType.injEq, and_true, true_and] at e
    exact e ▸ h⟩

/-- What an ask of admissible closures asks at a type of dependent functions, which no value has: at
`opaqueTy`, that the closure is admissible. -/
def opaqueAdmAsk (O : Oracle) (P : Program) (ps : List Param) (U : Ty) (f : Value) : Prop :=
  ∀ Ts, ps = [.Param "$opaque" (.TupleType Ts)] →
    Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) f = true

theorem opaqueAdmAsk_opaqueTy {O : Oracle} {P : Program} {Ts : List Ty} {U : Ty} {f : Value} :
    opaqueAdmAsk O P [.Param "$opaque" (.TupleType Ts)] U f ↔
      Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) f = true :=
  ⟨fun h => h Ts rfl, fun h Ts' e => by
    simp only [List.cons.injEq, Param.Param.injEq, Ty.TupleType.injEq, and_true, true_and] at e
    exact e ▸ h⟩

theorem opaqueAdmAsk_of {O : Oracle} {P : Program} {ps : List Param} {U : Ty} {f : Value}
    (h : opaqueAsk O P ps U f) : opaqueAdmAsk O P ps U f := fun Ts e => (h Ts e).1

/-- What `semantics.md` asks of the parts of values: that it admits each closure, that sets, bags and
the keys of maps are of distinct elements, and that bags have positive counts of elements of types
with an equality. -/
def Ask.admitted (O : Oracle) (P : Program) : Ask
  | .FunctionType Ts U, v => Inox.Semantics.admitted O P (.FunctionType Ts U) v = true
  | .PiType ps U, f => opaqueAsk O P ps U f
  | .SetType _, .SetV _ xs => ∃ n, distinct_values O P n xs = .Ok true
  | .BagType T, .BagV _ xs => eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true ∧
      (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) ∧ ∃ n, distinct_values O P n (bag_elems xs) = .Ok true
  | .MapType _ _, .MapV _ _ xs _ => ∃ n, distinct_values O P n (map_keys xs) = .Ok true
  | _, _ => True

/-- What `Ask.admitted` asks, with closures that are admissible in place of admitted ones: those of the
lambdas that the oracle lists, or pure, whatever the oracle admits. -/
def Ask.admissible (O : Oracle) (P : Program) : Ask
  | .FunctionType Ts U, v => Inox.Semantics.admissible O P (O.lambdas P) (.FunctionType Ts U) v = true
  | .PiType ps U, f => opaqueAdmAsk O P ps U f
  | .SetType _, .SetV _ xs => ∃ n, distinct_values O P n xs = .Ok true
  | .BagType T, .BagV _ xs => eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true ∧
      (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) ∧ ∃ n, distinct_values O P n (bag_elems xs) = .Ok true
  | .MapType _ _, .MapV _ _ xs _ => ∃ n, distinct_values O P n (map_keys xs) = .Ok true
  | _, _ => True

/-- What `A` asks of a closure of a type-checked body at the types of its parameters `Ts` and of its
result `U`: what it asks at its type, or that it is opaque. -/
def CloAsk (A : Ask) (Ts : List Ty) (U : Ty) (f : Value) : Prop :=
  A (.FunctionType Ts U) f ∨ A (opaqueTy Ts U) f

/-- `p` holds, as an instance. -/
class Asked (p : Prop) : Prop where
  out : p

instance : Asked True := ⟨trivial⟩

instance {A : Ask} {Ts : List Ty} {U : Ty} {f : Value} [h : Asked (A (.FunctionType Ts U) f)] :
    Asked (CloAsk A Ts U f) := ⟨.inl h.out⟩

instance {O : Oracle} {Ts : List Ty} {U : Ty} {f : Value} : Asked (CloAsk (Ask.none O) Ts U f) :=
  ⟨.inl trivial⟩

/-- What `Ask.admitted` asks of a closure of a type-checked body, of an oracle without opaque
closures. -/
theorem CloAsk.admitted {O : Oracle} {P : Program} (hN : O.NoOpaque P) {Ts : List Ty} {U : Ty}
    {f : Value} (h : CloAsk (.admitted O P) Ts U f) :
    Inox.Semantics.admitted O P (.FunctionType Ts U) f = true :=
  h.resolve_right fun h' => hN _ _ _ (opaqueAsk_opaqueTy.mp h').2

mutual
/-- `v` is a value of `T` whose closures have type-checked bodies, as far as `TR` goes by its
syntactic cases, with what `A` asks of its parts. -/
inductive TCVA (A : Ask) (P : Program) : Ty → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TCVA A P T v
  | tuple {Ts : List Ty} {xs : List Value} (h : TCVLA A P Ts xs) : TCVA A P (.TupleType Ts) (.TupleV xs)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TCVLA A P (erase_all Fs) xs)
      (heq : sortEq (pSs P) s = true → EqEv P s tps Fs) (hta : t = tps)
      [hA : Asked (A (.ADTType s tps) (.ADTV c t xs))] : TCVA A P (.ADTType s tps) (.ADTV c t xs)
  | prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true) (hbd : CtxBound Γ vs e)
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCVA A P (erase T) a) :
      TCVA A P .PropType (.PropV e (.Env tys vs))
  | set {T t : Ty} {xs : List Value} (h : TCVEA A P T xs) (hok : storedOk T t xs = true)
      [hA : Asked (A (.SetType T) (.SetV t xs))] : TCVA A P (.SetType T) (.SetV t xs)
  | bag {T t : Ty} {xs : List BagEntry} (h : TCVBA A P T xs) (ht : erase t = erase T)
      [hA : Asked (A (.BagType T) (.BagV t xs))] : TCVA A P (.BagType T) (.BagV t xs)
  | map {K V k t : Ty} {xs : List MapEntry} {d : Value} (h : TCVMA A P K V xs) (hd : TCVA A P V d)
      (hok : storedOk K k (map_keys xs) = true ∧ erase t = erase V)
      [hA : Asked (A (.MapType K V) (.MapV k t xs d))] : TCVA A P (.MapType K V) (.MapV k t xs d)
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : TCVA A P T v) :
      TCVA A P (.RefinementType x T p) v
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
      (GT : List (Callee × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hbd : CtxBound Γ vs (.Lambda ps b))
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCVA A P (erase T) a)
      (hag : TyAgree σ tys)
      [hA : Asked (CloAsk A
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
        (.ClosureV ps b (.Env tys vs)))] :
      TCVA A P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U))
        (.ClosureV ps b (.Env tys vs))
/-- `TCVA` position by position. -/
inductive TCVLA (A : Ask) (P : Program) : List Ty → List Value → Prop where
  | nil : TCVLA A P [] []
  | cons {T : Ty} {Ts : List Ty} {a : Value} {as : List Value} (h : TCVA A P T a)
      (t : TCVLA A P Ts as) : TCVLA A P (T :: Ts) (a :: as)
/-- Elements of sets of `TCVA` at `T`. -/
inductive TCVEA (A : Ask) (P : Program) : Ty → List Value → Prop where
  | nil {T : Ty} : TCVEA A P T []
  | cons {T : Ty} {a : Value} {as : List Value} (h : TCVA A P T a) (t : TCVEA A P T as) :
      TCVEA A P T (a :: as)
/-- Entries of bags of `TCVA` at `T`. -/
inductive TCVBA (A : Ask) (P : Program) : Ty → List BagEntry → Prop where
  | nil {T : Ty} : TCVBA A P T []
  | cons {T : Ty} {a : Value} {k : Int} {as : List BagEntry} (h : TCVA A P T a)
      (t : TCVBA A P T as) : TCVBA A P T (.BagEntry a k :: as)
/-- Entries of maps of `TCVA` keys at `K` and values at `V`. -/
inductive TCVMA (A : Ask) (P : Program) : Ty → Ty → List MapEntry → Prop where
  | nil {K V : Ty} : TCVMA A P K V []
  | cons {K V : Ty} {a c : Value} {as : List MapEntry} (h : TCVA A P K a) (hv : TCVA A P V c)
      (t : TCVMA A P K V as) : TCVMA A P K V (.MapEntry a c :: as)
end

/-- Values of type-checked closures, whatever the oracle. -/
abbrev TCW (O : Oracle) (P : Program) : Ty → Value → Prop := TCVA (.none O) P
/-- `TCW` position by position. -/
abbrev TCWL (O : Oracle) (P : Program) : List Ty → List Value → Prop := TCVLA (.none O) P
/-- Elements of sets of `TCW`. -/
abbrev TCWE (O : Oracle) (P : Program) : Ty → List Value → Prop := TCVEA (.none O) P
/-- Entries of bags of `TCW`. -/
abbrev TCWB (O : Oracle) (P : Program) : Ty → List BagEntry → Prop := TCVBA (.none O) P
/-- Entries of maps of `TCW`. -/
abbrev TCWM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → Prop := TCVMA (.none O) P

/-- Values of type-checked closures that the semantics admits. -/
abbrev TCV (O : Oracle) (P : Program) : Ty → Value → Prop := TCVA (.admitted O P) P
/-- `TCV` position by position. -/
abbrev TCVL (O : Oracle) (P : Program) : List Ty → List Value → Prop := TCVLA (.admitted O P) P
/-- Elements of sets of `TCV`. -/
abbrev TCVE (O : Oracle) (P : Program) : Ty → List Value → Prop := TCVEA (.admitted O P) P
/-- Entries of bags of `TCV`. -/
abbrev TCVB (O : Oracle) (P : Program) : Ty → List BagEntry → Prop := TCVBA (.admitted O P) P
/-- Entries of maps of `TCV`. -/
abbrev TCVM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → Prop := TCVMA (.admitted O P) P

section
variable {A A' : Ask} {P : Program}

mutual
/-- Values keep what asks for less. -/
theorem tcva_mono (hA : ∀ T v, A T v → A' T v) :
    ∀ {T : Ty} {v : Value}, TCVA A P T v → TCVA A' P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvla_mono hA h)
  | _, _, .adt (hA := h1) hF h heq hta => .adt (hA := ⟨hA _ _ h1.out⟩) hF (tcvla_mono hA h) heq hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcva_mono hA (hval x T a hx ha)
  | _, _, .set (hA := h1) h hok => .set (hA := ⟨hA _ _ h1.out⟩) (tcvea_mono hA h) hok
  | _, _, .bag (hA := h1) h ht => .bag (hA := ⟨hA _ _ h1.out⟩) (tcvba_mono hA h) ht
  | _, _, .map (hA := h1) h hd hok => .map (hA := ⟨hA _ _ h1.out⟩) (tcvma_mono hA h) (tcva_mono hA hd) hok
  | _, _, .refine h => .refine (tcva_mono hA h)
  | _, _, .clo (hA := _) GT hGT σ Γ hb' hbd hval hag =>
    .clo (hA := ⟨(‹Asked (CloAsk A _ _ _)›).out.imp (hA _ _) (hA _ _)⟩) GT hGT σ Γ hb' hbd
      (fun x T a hx ha => tcva_mono hA (hval x T a hx ha)) hag
theorem tcvla_mono (hA : ∀ T v, A T v → A' T v) :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → TCVLA A' P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_mono hA h) (tcvla_mono hA t)
theorem tcvea_mono (hA : ∀ T v, A T v → A' T v) :
    ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → TCVEA A' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_mono hA h) (tcvea_mono hA t)
theorem tcvba_mono (hA : ∀ T v, A T v → A' T v) :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → TCVBA A' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_mono hA h) (tcvba_mono hA t)
theorem tcvma_mono (hA : ∀ T v, A T v → A' T v) :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → TCVMA A' P K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcva_mono hA h) (tcva_mono hA hv) (tcvma_mono hA t)
end

/-- The semantics admits data of values that it admits. -/
instance {O : Oracle} {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} :
    Asked (Ask.admitted O P (.ADTType s tps) (.ADTV c t xs)) := ⟨trivial⟩

/-- Data asks nothing of admissibility either. -/
instance {O : Oracle} {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} :
    Asked (Ask.admissible O P (.ADTType s tps) (.ADTV c t xs)) := ⟨trivial⟩

/-- What the semantics admits at a type of functions is a value of `TCVA A`. For `A` the closures
that the semantics admits, those that a closure captures are admitted where it is. -/
class AdmitsCaptured (A : Ask) (O : Oracle) (P : Program) : Prop where
  tcv : O.SoundRest → ∀ {T : Ty} {v : Value}, admitted O P T v = true → TCVA A P (erase T) v
  /-- what `A` asks of values but closures, `semantics.md` asks -/
  ask : ∀ {T : Ty} {v : Value}, (∀ Ts U, T ≠ .FunctionType Ts U) → Ask.admitted O P T v → A T v

/-- `A` asks nothing of data values. -/
theorem AdmitsCaptured.data {A : Ask} {O : Oracle} {P : Program} (h : AdmitsCaptured A O P)
    (s : Id) (tps : List Ty) (c : Id) (t : List Ty) (xs : List Value) :
    A (.ADTType s tps) (.ADTV c t xs) := h.ask (by simp) trivial

/-- What is asked beyond the types can be forgotten. -/
theorem TCVA.weak {O : Oracle} {T : Ty} {v : Value} (h : TCVA A P T v) : TCW O P T v :=
  tcva_mono (fun _ _ _ => trivial) h

theorem TCVLA.weak {O : Oracle} {Ts : List Ty} {xs : List Value} (h : TCVLA A P Ts xs) :
    TCWL O P Ts xs := tcvla_mono (fun _ _ _ => trivial) h

end

/-- The variables of `Γ` have values of type-checked closures (`TCW`) at their erased types. -/
def CtxVA (A : Ask) (P : Program) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCVA A P (erase T) a

/-- `CtxVA`, of `TCV`. -/
abbrev CtxV (O : Oracle) (P : Program) : List (Id × Ty) → List Binding → Prop := CtxVA (.admitted O P) P

/-- The subexpressions of `e` that its evaluation comes to in its own environment. -/
def valKids : Expr → List Expr
  | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b | .Times a b | .Division a b
  | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPRound a b | .Sqrt a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b
  | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .Equals a b | .Assume a b => [a, b]
  | .Not a | .StringLength a | .UMinus a | .BVNot a | .BVUnsignedToSigned a
  | .BVSignedToUnsigned a | .BVToInt a | .FPUMinus a | .FPAbs a | .FPToReal a | .FPIsZero a
  | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .IntToBV _ _ a | .FPFromBinary _ _ a
  | .PropAssume _ a => [a]
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
  | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c => [a, b, c]
  | .FPFMA r a b c => [r, a, b, c]
  | .FPCast _ _ a b | .FPToBV _ _ a b => [a, b]
  | .Application f es => f :: es
  | .UninterpretedCall _ _ es | .FunctionInvocation _ _ es | .ADT _ _ es | .And es | .Or es | .Tuple es
  | .FiniteSet es _ => es
  | .FiniteBag es _ => es.flatMap fun | .ExprPair a b => [a, b]
  | .FiniteMap es d _ _ => d :: es.flatMap fun | .ExprPair a b => [a, b]
  | _ => []

/-- The evaluation of `e` in the context `Γ` may come to the lambda of parameters `ps` and
body `b`, in the context `Δ`. -/
inductive LamIn (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) :
    List (Id × Ty) → Expr → List (Id × Ty) → List Param → Expr → Prop where
  | lam {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} : LamIn P GT σ Γ (.Lambda ps b) Γ ps b
  | kid {Γ Δ : List (Id × Ty)} {e a : Expr} {ps : List Param} {b : Expr} (ha : a ∈ valKids e)
      (h : LamIn P GT σ Γ a Δ ps b) : LamIn P GT σ Γ e Δ ps b
  | letV {Γ Δ : List (Id × Ty)} {y : Id} {a c : Expr} {U : Ty} {ps : List Param} {b : Expr}
      (ha : tcE (pCs P) (pSs P) GT σ Γ a = some U) (h : LamIn P GT σ ((y, U) :: Γ) c Δ ps b) :
      LamIn P GT σ Γ (.Let y a c) Δ ps b
  | letA {Γ Δ : List (Id × Ty)} {y : Id} {a c : Expr} {ps : List Param} {b : Expr}
      (h : LamIn P GT σ Γ a Δ ps b) : LamIn P GT σ Γ (.Let y a c) Δ ps b

/-- `e` assumes the proposition `p`, where its evaluation comes to it, or that of the bodies of its lambdas. -/
inductive Assumed (p : Expr) : Expr → Prop
  | here {b : Expr} : Assumed p (.PropAssume p b)
  | kid {e a : Expr} (ha : a ∈ valKids e) (h : Assumed p a) : Assumed p e
  | letA {y : Id} {a c : Expr} (h : Assumed p a) : Assumed p (.Let y a c)
  | letB {y : Id} {a c : Expr} (h : Assumed p c) : Assumed p (.Let y a c)
  | lam {ps : List Param} {b : Expr} (h : Assumed p b) : Assumed p (.Lambda ps b)

/-- `Assumed`, where the evaluation comes to `p` in the well-typed parts of `e`: in the context `Δ`, where that of `e`
is `Γ`. -/
inductive AsmOf (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) :
    List (Id × Ty) → Expr → List (Id × Ty) → Expr → Prop
  | here {Γ : List (Id × Ty)} {p b : Expr} : AsmOf P GT σ Γ (.PropAssume p b) Γ p
  | kid {Γ Δ : List (Id × Ty)} {p e a : Expr} (ha : a ∈ valKids e) (h : AsmOf P GT σ Γ a Δ p) : AsmOf P GT σ Γ e Δ p
  | letV {Γ Δ : List (Id × Ty)} {p : Expr} {y : Id} {a c : Expr} {U : Ty}
      (ha : tcE (pCs P) (pSs P) GT σ Γ a = some U) (h : AsmOf P GT σ ((y, U) :: Γ) c Δ p) :
      AsmOf P GT σ Γ (.Let y a c) Δ p
  | letA {Γ Δ : List (Id × Ty)} {p : Expr} {y : Id} {a c : Expr} (h : AsmOf P GT σ Γ a Δ p) :
      AsmOf P GT σ Γ (.Let y a c) Δ p
  | lam {Γ Δ : List (Id × Ty)} {p : Expr} {ps : List Param} {b : Expr} (h : AsmOf P GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b Δ p) : AsmOf P GT σ Γ (.Lambda ps b) Δ p

theorem AsmOf.assumed {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {p e : Expr} (h : AsmOf P GT σ Γ e Δ p) : Assumed p e := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letV _ _ ih => exact .letB ih
  | letA _ ih => exact .letA ih
  | lam _ ih => exact .lam ih

/-- A function or an interpretation of the program `P` assumes `p`. -/
def ProgAssumes (P : Program) (p : Expr) : Prop :=
  (∃ f tparams ids pts r body, FunDef.FunDef f tparams ids pts r body ∈ progFuns P ∧ Assumed p body) ∨
    ∃ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P ∧ Assumed p body

/-- With the type bindings `tys`, `p` is a proposition that the program assumes, with some type bindings, up to the
names of variables. -/
def AsmFrom (P : Program) (tys : List TypeBinding) (p : Expr) : Prop :=
  ∃ p0 tys0 rho ps, ProgAssumes P p0 ∧ pair_expr tys0 tys rho p0 p = some ps

/-- What is assumed in the code of the program is of `AsmFrom`, with all type bindings. -/
theorem ProgAssumes.from {P : Program} {p : Expr} (h : ProgAssumes P p) (tys : List TypeBinding) : AsmFrom P tys p :=
  let ⟨ps, hp, _⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil p
  ⟨p, tys, [], ps, h, hp⟩

/-- `A` asks of closures no more than their types: it asks nothing even of a value that is none. -/
def AsksNoClo (A : Ask) : Prop := A (.FunctionType [] .IntegerType) (.IntV 0)

/-- What may be assumed with the type bindings `tys`, in code whose closures `A` asks for: what the program assumes. -/
def AsmIn (A : Ask) (P : Program) (tys : List TypeBinding) (p : Expr) : Prop := AsksNoClo A ∨ AsmFrom P tys p

theorem AsmIn.imp {A A' : Ask} {P : Program} {tys : List TypeBinding} {p : Expr} (hA : AsksNoClo A → AsksNoClo A')
    (h : AsmIn A P tys p) : AsmIn A' P tys p := Or.imp_left hA h

/-- What may be assumed in the context `Γ`: what `AsmIn` says, or a proposition about values that evaluation tells
apart. -/
def AsmAsk (A : Ask) (P : Program) (tys : List TypeBinding) (Γ : List (Id × Ty)) (p : Expr) : Prop :=
  eqVarsE (pCs P) (pSs P) Γ p = true ∨ AsmIn A P tys p

theorem AsmAsk.imp {A A' : Ask} {P : Program} {tys : List TypeBinding} {Γ : List (Id × Ty)} {p : Expr}
    (hA : AsksNoClo A → AsksNoClo A') (h : AsmAsk A P tys Γ p) : AsmAsk A' P tys Γ p := Or.imp_right (AsmIn.imp hA) h

theorem AsmAsk.erased {A : Ask} {P : Program} {tys : List TypeBinding} {Γ : List (Id × Ty)} {p : Expr} :
    AsmAsk A P tys (Γ.map fun p => (p.1, erase p.2)) p ↔ AsmAsk A P tys Γ p := by simp only [AsmAsk, eqVarsE_erased]

theorem not_asksNoClo_admitted {O : Oracle} {P : Program} : ¬AsksNoClo (.admitted O P) := by
  simp [AsksNoClo, Ask.admitted, Inox.Semantics.admitted]

/-- The semantics admits the closures that the evaluation of `e` makes itself, in environments of
the context `Γ` and the type environments of `σ`, where they capture values of type-checked
closures. Unless nothing is asked of closures, the captured variables are also at declared types. -/
def LamsAsk (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → ∀ U, tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U →
    ∀ tys vs, TyAgree σ tys → TysOk P σ tys → CtxBound Δ vs (.Lambda ps b) → CtxVA A P Δ vs →
      CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
        (.ClosureV ps b (.Env tys vs))

/-- `LamsAsk`, and the program assumes what `e` assumes, but of values that evaluation tells apart. -/
structure LamsOk (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) : Prop where
  lams : LamsAsk A P GT σ Γ e
  asms : ∀ Δ p, AsmOf P GT σ Γ e Δ p → ∀ tys, AsmAsk A P tys Δ p

/-- `LamsAsk` in the body of a closure of the context `Γ0`, the type bindings `tys` and the
environment `vs0`: of the closures that the evaluation of `e` makes with these type bindings, in
environments that agree with `vs0` on the variables that the body doesn't bind. -/
def LamsAskAt (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ0 : List (Id × Ty)) (tys : List TypeBinding) (vs0 : List Binding) (Γ : List (Id × Ty))
    (e : Expr) : Prop :=
  ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → ∀ U, tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U →
    TyAgree σ tys → ∀ vs, CtxBound Δ vs (.Lambda ps b) → CtxVA A P Δ vs →
      RootAt Γ0 vs0 Δ vs (.Lambda ps b) →
      CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
        (.ClosureV ps b (.Env tys vs))

/-- `LamsAskAt`, and the program assumes what `e` assumes with these type bindings, but of values that evaluation
tells apart. -/
structure LamsAt (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ0 : List (Id × Ty)) (tys : List TypeBinding) (vs0 : List Binding) (Γ : List (Id × Ty))
    (e : Expr) : Prop where
  lams : LamsAskAt A P GT σ Γ0 tys vs0 Γ e
  asms : ∀ Δ p, AsmOf P GT σ Γ e Δ p → AsmAsk A P tys Δ p

theorem LamsOk.root {A : Ask} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ0 Γ : List (Id × Ty)} {tys : List TypeBinding} {vs0 : List Binding} {e : Expr}
    (h : LamsOk A P GT σ Γ e) (hT : (∀ Ts R f, A (.FunctionType Ts R) f) ∨ TysOk P σ tys) :
    LamsAt A P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hU hag vs hB hV _ => hT.elim (fun hall => .inl (hall _ _ _))
    fun hT => h.lams Δ ps b hm U hU tys vs hag hT hB hV, fun Δ p hp => h.asms Δ p hp tys⟩

/-- The typed relation lets closures be related by their bodies and environments, and its leaf
relation asks nothing that `TCVA A` doesn't give. -/
class Takes (A : Ask) (P : Program) (l : Leaf) : Prop where
  syn : ∀ L, l = some L → L.syn
  asks : ∀ {T v}, TCVA A P T v → leafAsks l T v
  parts : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr},
    LamsOk A P GT σ Γ e → ∀ r : Root, ((∀ Ts R f, A (.FunctionType Ts R) f) ∨ TysOk P σ r.tys) →
      partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true
  partsAt : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr} (r : Root),
    LamsAt A P GT σ r.ctx r.tys r.vs1 Γ e → LamsAt A P GT σ r.ctx r.tys r.vs2 Γ e →
      partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true
  body : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding} {U : Ty}, GTOk P GT →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U →
    CtxBound Γ vs1 (.Lambda ps b) → CtxBound Γ vs2 (.Lambda ps b) →
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → TCVA A P (erase T) a) →
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → TCVA A P (erase T) a) →
    TyAgree σ tys →
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs1)) →
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs2)) →
    partsOk (leafParts l GT σ ⟨Γ, tys, vs1, vs2⟩) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = true
  /-- a closure that `A` asks for has a typing substitution, at the same types up to erasure, at
  which the leaf relation takes its type bindings -/
  tys : ∀ {σ : List (Id × Ty)} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs : List Binding} {U : Ty}, TyAgree σ tys →
    CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs)) →
    ∃ σ', SubstAgree σ σ' ∧ TyAgree σ' tys ∧ leafTys l σ' tys
  tysOk : ∀ {σ : List (Id × Ty)} {tys : List TypeBinding}, TysOk P σ tys → leafTys l σ tys
  /-- the leaf relation lets no more be assumed than the program assumes -/
  asms : ∀ {tys : List TypeBinding} {Γ : List (Id × Ty)} {p : Expr}, leafAsms l tys Γ p → ∀ L, l = some L →
    AsmAsk A P tys Γ p
  /-- what the leaf relation asks for are values of type-checked closures -/
  tcv : ∀ L, l = some L → ∀ {T v}, L.asks T v → TCVA A P T v

/-- A leaf relation that relates closures of type-checked bodies both ways. -/
class LeafSym (P : Program) (L : LeafRel) : Prop where
  symm : ∀ {Ts : List Ty} {U : Ty} {a b : Value}, L Ts U a b → L Ts U b a
  tcv : ∀ {O : Oracle} {Ts : List Ty} {U : Ty} {a b : Value}, L Ts U a b → TCW O P (.FunctionType Ts U) a

/-- `A` asks what the semantics asks. -/
def AskOf (A : Ask) (O : Oracle) (P : Program) : Prop := A = Ask.admitted O P

theorem AskOf.tcv {A : Ask} {O : Oracle} {P : Program} (h : AskOf A O P) {T : Ty} {v : Value} (hv : TCV O P T v) :
    TCVA A P T v := by
  subst h; exact hv

/-- What type-checked bodies assume holds alike in environments that a symmetric leaf relation relates, of
values that the semantics admits. Of all type-checked closures this wouldn't hold, as some of them assume
propositions that aren't determined. -/
def AsmAlike (O : Oracle) (P : Program) : Prop :=
  ∀ {A : Ask} {Ws : Oracle → Prop} {L : LeafRel}, Takes A P (some L) → LeafSym P L → Ws O → LeafOk Ws P (some L) →
    AskOf A O P → AsmAt Ws O O P (some L)

/-- What type-checked bodies assume holds alike with all consistent answers. -/
class AsmsAlike (O : Oracle) (P : Program) : Prop where
  asms : ∀ {qa : Question → Bool}, O.ConsistentC qa → AsmAlike (O.withAnswers qa) P

instance {A : Ask} {P : Program} : Takes A P none :=
  ⟨fun _ h => (by cases h), fun _ => leafAsks_none,
    fun _ _ _ => by rw [leafParts_none]; exact partsOk_all _ _,
    fun _ _ _ => by rw [leafParts_none]; exact partsOk_all _ _, fun _ _ _ _ _ _ _ _ _ => by
    rw [leafParts_none]; exact partsOk_all _ _,
    fun {σ _ _ _ _ _} hag _ => ⟨σ, substAgree_refl σ, hag, leafTys_none⟩, fun _ => leafTys_none,
    fun _ _ h => (by cases h), fun _ h => by cases h⟩

section
mutual
/-- Values of type-checked closures are related to themselves, whatever the leaf relation, if it
lets closures be related by their bodies and environments. -/
theorem tcv_tr [hl : Takes A P l] : ∀ {T : Ty} {v : Value}, TCVA A P T v → TRq Ws P l T v v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_tr h)
  | _, _, .adt (hA := _) hF h heq hta => .adt hF (tcvl_tr h) heq hta
  | _, _, .prop Γ hfv hbd hval => .prop (hsd := ⟨fun L h => ⟨hl.syn L h, hbd, hbd⟩⟩) Γ hfv (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h)
  | _, _, .set (hA := _) h hok => .set (tcve_tr h) ⟨hok, hok⟩
  | _, _, .bag (hA := _) h ht => .bag (hsd := ⟨fun _ _ => ht⟩) (tcvb_tr h)
  | _, _, .map (hA := _) h hd hok => .map (tcvm_tr h) (tcv_tr hd) ⟨hok.1, hok.1, hok.2⟩
  | _, _, .refine h => .refine (tcv_tr h)
  | _, _, .clo (hA := _) GT hGT σ Γ (U := U) hb hbd hval hag => by
    rename_i ps b tys vs hA
    have hc : TCVA A P _ (.ClosureV ps b (.Env tys vs)) := .clo GT hGT σ Γ hb hbd hval hag
    obtain ⟨σ', hs, hag', htys⟩ := hl.tys (U := U) hag hA.out
    have hA' := hA.out
    have he := hs.all (param_types ps)
    have hb' : tcE (pCs P) (pSs P) GT σ' ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ'.lookup x))) ++ Γ) b = some U := by
      rw [he]
      exact tcE_mono_of (instAgree_refl GT) hs b (ctxAgree_refl _) U hb
    rw [← he] at hc hA' ⊢
    exact .clo (hsd := ⟨fun L h => ⟨hl.syn L h, ⟨hbd, hbd⟩,
      ⟨fun x T a hx ha => hl.asks (hval x T a hx ha), fun x T a hx ha => hl.asks (hval x T a hx ha)⟩,
      ⟨hl.asks hc, hl.asks hc⟩, hl.body hGT hb' hbd hbd hval hval hag' hA' hA', htys⟩⟩) GT hGT σ' Γ hb'
      (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h) hag'
theorem tcvl_tr [hl : Takes A P l] : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → TRLq Ws P l Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvl_tr t)
theorem tcve_tr [hl : Takes A P l] : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → TREq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcve_tr t)
theorem tcvb_tr [hl : Takes A P l] : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → TRBq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvb_tr t)
theorem tcvm_tr [hl : Takes A P l] : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → TRMq Ws P l K V xs xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_tr h) (tcv_tr hv) (tcvm_tr t)
end

end

/-! ## Values of type-checked closures, whatever the oracle -/

section
variable {O O' : Oracle} {P : Program}

/-- `TCW` doesn't read the oracle. -/
theorem tcv_oracle {T : Ty} {v : Value} (h : TCW O P T v) : TCW O' P T v := h
theorem tcvl_oracle {Ts : List Ty} {xs : List Value} (h : TCWL O P Ts xs) : TCWL O' P Ts xs := h
theorem tcve_oracle {T : Ty} {xs : List Value} (h : TCWE O P T xs) : TCWE O' P T xs := h
theorem tcvb_oracle {T : Ty} {xs : List BagEntry} (h : TCWB O P T xs) : TCWB O' P T xs := h
theorem tcvm_oracle {K V : Ty} {xs : List MapEntry} (h : TCWM O P K V xs) : TCWM O' P K V xs := h

set_option smartUnfolding false in
/-- The closures that an oracle admits don't depend on its answers. -/
theorem admitted_withAnswers (O : Oracle) (qa : Question → Bool) :
    admitted (O.withAnswers qa) = admitted O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
/-- What the semantics asks of values doesn't depend on the answers. -/
theorem ask_withAnswers (O : Oracle) (qa : Question → Bool) (P : Program) :
    Ask.admitted (O.withAnswers qa) P = Ask.admitted O P := by
  with_unfolding_all rfl

theorem askOf_withAnswers {A : Ask} {O : Oracle} {P : Program} {qa : Question → Bool} :
    AskOf A (O.withAnswers qa) P ↔ AskOf A O P := by rw [AskOf, ask_withAnswers, AskOf]

theorem tcv_withAnswers {qa : Question → Bool} {T : Ty} {v : Value} (h : TCV (O.withAnswers qa) P T v) : TCV O P T v := by
  rwa [TCV, ask_withAnswers] at h

/-- Variables of `Γ` with values of `TCW` at their erased types relate their environment to
itself. -/
theorem tenv_of_tcv {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCW O P (erase T) a) :
    TEnv Ws P Γ vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact tcv_tr (h x T a hx ha),
    fun _ _ _ h => h⟩

end

end Inox.Joined
