/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamsMono
public import Inox.Joined.LeafTcv
public import Inox.Joined.PerSorts
public import Inox.Joined.SameTcv
public import Inox.Joined.StepIn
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
# Functions that give the same results on the same arguments

`PerT T` relates the values of `T` that are the same as functions, of closures that are type checked,
and that the semantics admits: two functions are where they take arguments that are the same to results that are, at types of
functions of any order. It is a relation by recursion on the type, symmetric and transitive
(`perT_symm`, `perT_trans`), and a function that gives the same results on the same arguments is one
that it relates to itself.

Evaluation keeps it (`per_eval`): it is what the typed relation is where a leaf relation alone
relates closures of admitted values (`trq_iff_per`). The closures of a lambda in related environments are related where
the evaluation of its body, with any fuel, keeps the relation; so the lambdas and the calls that
an evaluation comes to are of a level, and the bodies of its lambdas of the level below
(`Levels`). A function may call itself outside of the lambdas of its body, but not in them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- What the values of types of functions are besides functions that give the same results on the
same arguments: the types at which they are total, and which closures are admitted, all of them type checked. -/
structure FnSpec (O : Oracle) (P : Program) where
  /-- the types of functions whose function values are total -/
  tot : Ty → Prop
  adm : Ty → Value → Prop
  tcv : ∀ {T : Ty} {v : Value}, adm T v → TCV O P T v

variable {S : FnSpec O P}

/-- Function values at arguments: neither has a value, or both do, of `R`; where functions are
total, both do. -/
def Results {O : Oracle} {P : Program} (S : FnSpec O P) (T : Ty) (R : Value → Value → Prop) (f g : Value)
    (xs ys : List Value) : Prop :=
  (S.tot T → ∃ n r, apply O P true n f xs = .Ok r) ∧
  (∀ n r, apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g ys = .Ok s ∧ R r s) ∧
  ∀ m s, apply O P true m g ys = .Ok s → ∃ n r, apply O P true n f xs = .Ok r ∧ R r s

/-- First-order types whose maps have keys of infinite types (`FoKeys`): their values are related
by their normal forms. -/
def perFo (P : Program) (T : Ty) : Bool :=
  foTy (pSs P) (foSorts (pCs P) (pSs P)) T && foKeys (pCs P) (pSs P) T

theorem perFo_iff {T : Ty} : perFo P T = true ↔ FoTy P T ∧ FoKeysB P T := by
  simp [perFo]

theorem perFo_fo {T : Ty} (h : perFo P T = true) : FoTy P T := (perFo_iff.1 h).1

theorem perFo_keysB {T : Ty} (h : perFo P T = true) : FoKeysB P T := by
  simp only [perFo, Bool.and_eq_true] at h; exact h.2

theorem perFo_keys {T : Ty} (h : perFo P T = true) : FoKeys P T := (perFo_keysB h).keys

/-- The keys of a map of a type of `perTy` by its parts. -/
theorem perFo_key {K : Ty} (hK : FoTy P K) (hKc : FoKeysB P (.MapType K .UnitType)) :
    perFo P K = true :=
  perFo_iff.2 ⟨hK, FoKeysB.mapK hKc⟩

/-- The types of `perFo` are among those at which the typed relation compares normal forms. -/
theorem perFo_foI {T : Ty} (h : perFo P T = true) : foI P T := ⟨perFo_fo h, perFo_keys h⟩

/-- The types at which the typed relation compares values part by part are not of `perFo`. -/
theorem perFo_false {T : Ty} (h : ¬ foI P T) : perFo P T = false := by
  cases hf : perFo P T
  · rfl
  · exact absurd (perFo_foI hf) h

mutual
/-- The types at which functions are related by their results: first-order ones, tuples, sets,
functions, and datatypes of the sorts of `perSorts` at such type arguments. -/
def perTy (P : Program) : Ty → Bool
  | .FunctionType Ts U => perTys P Ts && perTy P U
  | .TupleType Ts => perTys P Ts
  | .ADTType s tps => perFo P (.ADTType s tps) ||
      (decide (s ∈ perSorts (pCs P) (pSs P)) && erasedBs tps && perTys P tps)
  | .MapType K V => perFo P (.MapType K V) ||
      (foTy (pSs P) (foSorts (pCs P) (pSs P)) K && foKeys (pCs P) (pSs P) (.MapType K .UnitType) &&
        perTy P V)
  | .SetType T => perFo P (.SetType T) || perTy P T
  | T => perFo P T
/-- `perTy` of each type. -/
def perTys (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => perTy P T && perTys P Ts
end

theorem perTys_iff : ∀ {Ts : List Ty}, perTys P Ts = true ↔ ∀ T ∈ Ts, perTy P T = true
  | [] => by simp [perTys]
  | T :: Ts => by simp [perTys, perTys_iff (Ts := Ts)]

/-- The types of `perFo` are of `perTy`. -/
theorem perTy_of_perFo : ∀ (T : Ty), perFo P T = true → perTy P T = true
  | .TupleType Ts, h => by
    have h1 := perFo_fo h
    have h2 := perFo_keysB h
    simp only [FoTy, foTy, foTys_all] at h1
    simp only [perTy]
    exact perTys_iff.2 fun T hT => perTy_of_perFo T (perFo_iff.2 ⟨h1 T hT, FoKeysB.tuple h2 T hT⟩)
  | .FunctionType _ _, h => by simp [perFo, foTy] at h
  | .MapType _ _, h | .ADTType _ _, h | .SetType _, h => by simp only [perTy, h, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .BagType _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simpa only [perTy] using h
termination_by T => sizeOf T
decreasing_by have := List.sizeOf_lt_of_mem ‹_ ∈ Ts›; simp_all; omega

mutual
theorem perTy_eq : ∀ (T : Ty), perTy P T = perTyIn (pCs P) (pSs P) (perSorts (pCs P) (pSs P)) T
  | .FunctionType Ts U => by simp only [perTy, perTyIn, perTys_eq Ts, perTy_eq U]
  | .TupleType Ts => by simp only [perTy, perTyIn, perTys_eq Ts]
  | .ADTType s tps => by simp only [perTy, perTyIn, perFo, perTys_eq tps]
  | .MapType K V => by simp only [perTy, perTyIn, perFo, perTy_eq V]
  | .SetType T => by simp only [perTy, perTyIn, perFo, perTy_eq T]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by
    simp only [perTy, perTyIn, perFo]
theorem perTys_eq : ∀ (Ts : List Ty),
    perTys P Ts = perTysIn (pCs P) (pSs P) (perSorts (pCs P) (pSs P)) Ts
  | [] => by simp only [perTys, perTysIn]
  | T :: Ts => by simp only [perTys, perTysIn, perTy_eq T, perTys_eq Ts]
end

/-- The rank of a type: the level at which its functions are related. -/
def perRk (P : Program) (T : Ty) : Nat := rkT (sortRanks (pCs P) (pSs P)) T

/-- The values of a first-order type with one normal form. -/
def FoRel (P : Program) (T : Ty) (a b : Value) : Prop :=
  perFo P T = true ∧ valTy (pCs P) (pSs P) T a = true ∧
    valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b

/-- The values of a type at which the typed relation compares normal forms (`foI`) with one
normal form. -/
def FoRelI (P : Program) (T : Ty) (a b : Value) : Prop :=
  foI P T ∧ valTy (pCs P) (pSs P) T a = true ∧
    valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b

/-- The entries of two maps position by position: keys of one normal form, values related at `R`. -/
def RelM (P : Program) (R : Ty → Value → Value → Prop) (K V : Ty) :
    List MapEntry → List MapEntry → Prop
  | [], [] => True
  | .MapEntry a c :: as, .MapEntry b e :: bs => FoRel P K a b ∧ R V c e ∧ RelM P R K V as bs
  | _, _ => False

/-- The entries of one class of keys of maps of the defaults `d` and `d'`: related, or, at a type of
values that the semantics compares, an entry of one map whose value is related to the default of the
other (as `TRCg`). -/
def RelC (P : Program) (R : Ty → Value → Value → Prop) (K V : Ty) (d d' : Value)
    (xs ys : List MapEntry) : Prop :=
  RelM P R K V xs ys ∨
  (CmpTy (pCs P) (pSs P) V ∧ ∃ k v, xs = [.MapEntry k v] ∧ ys = [] ∧
    valTy (pCs P) (pSs P) K k = true ∧ R V v d') ∨
  (CmpTy (pCs P) (pSs P) V ∧ ∃ k v, xs = [] ∧ ys = [.MapEntry k v] ∧
    valTy (pCs P) (pSs P) K k = true ∧ R V d v)

/-- The elements of two sets, each related at `R` to one of the other. -/
def SetR (R : Value → Value → Prop) (xs ys : List Value) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, R x y

theorem setR_imp {R R' : Value → Value → Prop} (h : ∀ a b, R a b → R' a b) {xs ys : List Value}
    (hs : SetR R xs ys) : SetR R' xs ys :=
  ⟨fun x hx => let ⟨y, hy, hr⟩ := hs.1 x hx; ⟨y, hy, h _ _ hr⟩,
    fun y hy => let ⟨x, hx, hr⟩ := hs.2 y hy; ⟨x, hx, h _ _ hr⟩⟩

theorem setR_symm {R R' : Value → Value → Prop} (h : ∀ a b, R a b → R' b a) {xs ys : List Value}
    (hs : SetR R xs ys) : SetR R' ys xs :=
  ⟨fun y hy => let ⟨x, hx, hr⟩ := hs.2 y hy; ⟨x, hx, h _ _ hr⟩,
    fun x hx => let ⟨y, hy, hr⟩ := hs.1 x hx; ⟨y, hy, h _ _ hr⟩⟩

theorem setR_comp {R1 R2 R3 : Value → Value → Prop} (h : ∀ a b c, R1 a b → R2 b c → R3 a c)
    {xs ys zs : List Value} (h1 : SetR R1 xs ys) (h2 : SetR R2 ys zs) : SetR R3 xs zs :=
  ⟨fun x hx => let ⟨y, hy, r1⟩ := h1.1 x hx; let ⟨z, hz, r2⟩ := h2.1 y hy; ⟨z, hz, h _ _ _ r1 r2⟩,
    fun z hz => let ⟨y, hy, r2⟩ := h2.2 z hz; let ⟨x, hx, r1⟩ := h1.2 y hy; ⟨x, hx, h _ _ _ r1 r2⟩⟩

/-- Sets whose elements are of a relation with themselves are of it with themselves. -/
theorem setR_self {R : Value → Value → Prop} {xs : List Value} (h : ∀ x ∈ xs, R x x) : SetR R xs xs :=
  ⟨fun x hx => ⟨x, hx, h x hx⟩, fun x hx => ⟨x, hx, h x hx⟩⟩

/-- One step of the relation: functions related by their results at `R`, given arguments related
at `A`; tuples and data values position by position at `R`, and sets element by element; first-order values by their normal
forms. -/
def PerF {O : Oracle} {P : Program} (S : FnSpec O P) (A R : Ty → Value → Value → Prop) :
    Ty → Value → Value → Prop
  | .FunctionType Ts U, f, g => S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, RelL A Ts xs ys → Results S (.FunctionType Ts U) (R U) f g xs ys
  | .TupleType Ts, a, b => ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelL R Ts xs ys
  | .ADTType s tps, a, b => FoRelI P (.ADTType s tps) a b ∨
      (¬ foI P (.ADTType s tps) ∧
        ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
          ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelL R (erase_all Fs) xs ys)
  | .MapType K V, a, b => FoRelI P (.MapType K V) a b ∨
      (¬ foI P (.MapType K V) ∧
        foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true ∧ foKeys (pCs P) (pSs P) (.MapType K .UnitType) = true ∧
        ∃ k t xs d k' t' ys d', a = .MapV k t xs d ∧ b = .MapV k' t' ys d' ∧ R V d d' ∧
          MapsOk K V k t k' t' xs ys ∧ ∀ κ, RelC P R K V d d' (clsE κ xs) (clsE κ ys))
  | .SetType T, a, b => FoRelI P (.SetType T) a b ∨
      (¬ foI P (.SetType T) ∧
        ∃ t xs t' ys, a = .SetV t xs ∧ b = .SetV t' ys ∧ SetR (R T) xs ys)
  | T, a, b => FoRel P T a b

/-- Two values of `T` that the semantics admits. -/
abbrev TcvB (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop := TCV O P T a ∧ TCV O P T b

/-- The relation of the level `k`: the greatest relation of values that the semantics admits that is
kept by a step whose arguments are related at the level below. -/
def Lev {O : Oracle} {P : Program} (S : FnSpec O P) : Nat → Ty → Value → Value → Prop
  | 0 => fun _ _ _ => False
  | k + 1 => fun T a b => ∃ R : Ty → Value → Value → Prop,
      (∀ T a b, R T a b → TcvB O P T a b ∧ PerF S (Lev S k) R T a b) ∧ R T a b

/-- The values of admitted closures of the type that are the same as functions: at a type of
`perTy`, related at the level of its rank. -/
def PerT {O : Oracle} {P : Program} (S : FnSpec O P) (T : Ty) (a b : Value) : Prop :=
  perTy P T = true ∧ Lev S (perRk P T + 1) T a b

/-- `PerT` position by position. -/
def PerL {O : Oracle} {P : Program} (S : FnSpec O P) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => PerT S T x y ∧ PerL S Ts xs ys
  | _, _, _ => False

/-! ## The steps -/

theorem relL_imp {R R' : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, ∀ a b, R T a b → R' T a b) →
      RelL R Ts xs ys → RelL R' Ts xs ys
  | [], [], [], _, _ => trivial
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, hR, h =>
    ⟨hR _ (.head _) _ _ h.1, relL_imp (fun T hT => hR T (.tail _ hT)) h.2⟩

theorem relL_comp {R1 R2 : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys zs : List Value}, RelL R1 Ts xs ys → RelL R2 Ts ys zs →
      RelL (fun T a c => ∃ b, R1 T a b ∧ R2 T b c) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ => by simp [RelL] at h
  | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => by simp [RelL] at h
  | [], [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, h1, h2 => ⟨⟨_, h1.1, h2.1⟩, relL_comp h1.2 h2.2⟩

theorem relL_flip {R : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys : List Value}, RelL R Ts xs ys → RelL (fun T a b => R T b a) Ts ys xs
  | [], [], [], _ => trivial
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [RelL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, h => ⟨h.1, relL_flip h.2⟩

theorem perL_iff_relL : ∀ {Ts : List Ty} {xs ys : List Value},
    PerL S Ts xs ys ↔ RelL (PerT S) Ts xs ys
  | [], [], [] => by simp [PerL, RelL]
  | [], _ :: _, _ | [], [], _ :: _ => by simp [PerL, RelL]
  | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [PerL, RelL]
  | _ :: _, _ :: _, _ :: _ => by simp only [PerL, RelL, perL_iff_relL]

theorem Results.mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) {T : Ty} {f g : Value}
    {xs ys : List Value} (h : Results S T R f g xs ys) : Results S T R' f g xs ys :=
  ⟨h.1, fun n r hr => let ⟨m, s, hs, h⟩ := h.2.1 n r hr; ⟨m, s, hs, hR _ _ h⟩,
    fun m s hs => let ⟨n, r, hr, h⟩ := h.2.2 m s hs; ⟨n, r, hr, hR _ _ h⟩⟩

theorem Results.symm {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' b a) {T : Ty} {f g : Value}
    {xs ys : List Value} (h : Results S T R f g xs ys) : Results S T R' g f ys xs :=
  ⟨fun ht => let ⟨n, r, hr⟩ := h.1 ht; let ⟨m, s, hs, _⟩ := h.2.1 n r hr; ⟨m, s, hs⟩,
    fun m s hs => let ⟨n, r, hr, h⟩ := h.2.2 m s hs; ⟨n, r, hr, hR _ _ h⟩,
    fun n r hr => let ⟨m, s, hs, h⟩ := h.2.1 n r hr; ⟨m, s, hs, hR _ _ h⟩⟩

theorem Results.comp {R1 R2 : Value → Value → Prop} {T : Ty} {f g h : Value} {xs ys zs : List Value}
    (h1 : Results S T R1 f g xs ys) (h2 : Results S T R2 g h ys zs) :
    Results S T (fun a c => ∃ b, R1 a b ∧ R2 b c) f h xs zs := by
  refine ⟨h1.1, fun n r hr => ?_, fun m s hs => ?_⟩
  · obtain ⟨m, s, hs, a⟩ := h1.2.1 n r hr
    obtain ⟨k, t, ht, b⟩ := h2.2.1 m s hs
    exact ⟨k, t, ht, _, a, b⟩
  · obtain ⟨k, t, ht, b⟩ := h2.2.2 m s hs
    obtain ⟨n, r, hr, a⟩ := h1.2.2 k t ht
    exact ⟨n, r, hr, _, a, b⟩

theorem Results.trans {R : Value → Value → Prop} (hR : ∀ a b c, R a b → R b c → R a c)
    {T : Ty} {f g h : Value} {xs ys zs : List Value} (h1 : Results S T R f g xs ys)
    (h2 : Results S T R g h ys zs) : Results S T R f h xs zs :=
  (h1.comp h2).mono fun _ _ ⟨_, a, b⟩ => hR _ _ _ a b

theorem FoRel.symm {T : Ty} {a b : Value} (h : FoRel P T a b) : FoRel P T b a :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

theorem FoRel.trans {T : Ty} {a b c : Value} (h1 : FoRel P T a b) (h2 : FoRel P T b c) :
    FoRel P T a c :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem FoRelI.symm {T : Ty} {a b : Value} (h : FoRelI P T a b) : FoRelI P T b a :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

theorem FoRelI.trans {T : Ty} {a b c : Value} (h1 : FoRelI P T a b) (h2 : FoRelI P T b c) :
    FoRelI P T a c :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

section
variable {R1 R2 R3 : Ty → Value → Value → Prop} {K V : Ty}

theorem relM_imp (h : ∀ a b, R1 V a b → R2 V a b) :
    ∀ {xs ys : List MapEntry}, RelM P R1 K V xs ys → RelM P R2 K V xs ys
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hk, hv, t⟩ => ⟨hk, h _ _ hv, relM_imp h t⟩

theorem relM_symm (h : ∀ a b, R1 V a b → R2 V b a) :
    ∀ {xs ys : List MapEntry}, RelM P R1 K V xs ys → RelM P R2 K V ys xs
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hk, hv, t⟩ => ⟨hk.symm, h _ _ hv, relM_symm h t⟩

theorem relM_nil_left : ∀ {ys : List MapEntry}, RelM P R1 K V [] ys → ys = []
  | [], _ => rfl
  | _ :: _, h => by simp [RelM] at h

theorem relM_nil_right : ∀ {xs : List MapEntry}, RelM P R1 K V xs [] → xs = []
  | [], _ => rfl
  | e :: _, h => by cases e; simp [RelM] at h

theorem relM_comp (h : ∀ a b c, R1 V a b → R2 V b c → R3 V a c) :
    ∀ {xs ys zs : List MapEntry}, RelM P R1 K V xs ys → RelM P R2 K V ys zs → RelM P R3 K V xs zs := by
  intro xs
  induction xs with
  | nil => intro ys zs h1 h2; cases relM_nil_left h1; cases relM_nil_left h2; trivial
  | cons e xs ih =>
    intro ys zs h1 h2
    obtain ⟨a, c⟩ := e
    cases ys with
    | nil => simp [RelM] at h1
    | cons f ys =>
      obtain ⟨b, e'⟩ := f
      cases zs with
      | nil => simp [RelM] at h2
      | cons g zs =>
        obtain ⟨b', e''⟩ := g
        exact ⟨h1.1.trans h2.1, h _ _ _ h1.2.1 h2.2.1, ih h1.2.2 h2.2.2⟩

theorem relM_single_right {k v : Value} : ∀ {xs : List MapEntry}, RelM P R1 K V xs [.MapEntry k v] →
    ∃ k' v', xs = [.MapEntry k' v'] ∧ FoRel P K k' k ∧ R1 V v' v
  | [], h => by simp [RelM] at h
  | .MapEntry _ _ :: _, ⟨hk, hv, t⟩ => by cases relM_nil_right t; exact ⟨_, _, rfl, hk, hv⟩

theorem relM_single_left {k v : Value} : ∀ {ys : List MapEntry}, RelM P R1 K V [.MapEntry k v] ys →
    ∃ k' v', ys = [.MapEntry k' v'] ∧ FoRel P K k k' ∧ R1 V v v'
  | [], h => by simp [RelM] at h
  | .MapEntry _ _ :: _, ⟨hk, hv, t⟩ => by cases relM_nil_left t; exact ⟨_, _, rfl, hk, hv⟩

theorem relC_imp (h : ∀ a b, R1 V a b → R2 V a b) {d d' : Value} {xs ys : List MapEntry} :
    RelC P R1 K V d d' xs ys → RelC P R2 K V d d' xs ys := by
  rintro (h1 | ⟨hc, k, v, rfl, rfl, hk, hv⟩ | ⟨hc, k, v, rfl, rfl, hk, hv⟩)
  · exact .inl (relM_imp h h1)
  · exact .inr (.inl ⟨hc, k, v, rfl, rfl, hk, h _ _ hv⟩)
  · exact .inr (.inr ⟨hc, k, v, rfl, rfl, hk, h _ _ hv⟩)

theorem relC_symm (h : ∀ a b, R1 V a b → R2 V b a) {d d' : Value} {xs ys : List MapEntry} :
    RelC P R1 K V d d' xs ys → RelC P R2 K V d' d ys xs := by
  rintro (h1 | ⟨hc, k, v, rfl, rfl, hk, hv⟩ | ⟨hc, k, v, rfl, rfl, hk, hv⟩)
  · exact .inl (relM_symm h h1)
  · exact .inr (.inr ⟨hc, k, v, rfl, rfl, hk, h _ _ hv⟩)
  · exact .inr (.inl ⟨hc, k, v, rfl, rfl, hk, h _ _ hv⟩)

theorem relC_comp (h : ∀ a b c, R1 V a b → R2 V b c → R3 V a c) {d d' d'' : Value}
    (hd1 : R1 V d d') (hd2 : R2 V d' d'') {κ : Int} {xs ys zs : List MapEntry}
    (hx : ∀ e ∈ xs, eqKey (entryKey e) = κ) (hz : ∀ e ∈ zs, eqKey (entryKey e) = κ)
    (hK : perFo P K = true) :
    RelC P R1 K V d d' xs ys → RelC P R2 K V d' d'' ys zs → RelC P R3 K V d d'' xs zs := by
  rintro (h1 | ⟨hc, k, v, rfl, rfl, hk, hv⟩ | ⟨hc, k, v, rfl, rfl, hk, hv⟩) <;>
    rintro (h2 | ⟨hc', k', v', e1, rfl, hk', hv'⟩ | ⟨hc', k', v', e1, rfl, hk', hv'⟩)
  · exact .inl (relM_comp h h1 h2)
  · subst e1
    obtain ⟨k0, v0, rfl, hk0, hv0⟩ := relM_single_right h1
    exact .inr (.inl ⟨hc', k0, v0, rfl, rfl, hk0.2.1, h _ _ _ hv0 hv'⟩)
  · subst e1
    cases relM_nil_right h1
    exact .inr (.inr ⟨hc', k', v', rfl, rfl, hk', h _ _ _ hd1 hv'⟩)
  · cases relM_nil_left h2
    exact .inr (.inl ⟨hc, k, v, rfl, rfl, hk, h _ _ _ hv hd2⟩)
  · cases e1
  · cases e1
    refine .inl ⟨⟨hK, hk, hk', ?_⟩, h _ _ _ hv hv', trivial⟩
    have e := (hx _ (.head _)).trans (hz _ (.head _)).symm
    exact Inox.Countable.valueCode_inj e
  · obtain ⟨k0, v0, rfl, hk0, hv0⟩ := relM_single_left h2
    exact .inr (.inr ⟨hc, k0, v0, rfl, rfl, hk0.2.2.1, h _ _ _ hv hv0⟩)
  · cases e1
    exact .inl trivial
  · cases e1

end

theorem relM_mem_left : ∀ {xs ys : List MapEntry}, RelM P R1 K V xs ys → ∀ e ∈ xs,
    valTy (pCs P) (pSs P) K (entryKey e) = true ∧ ∃ w, R1 V (entryVal e) w
  | [], _, _, _, he => by cases he
  | .MapEntry _ _ :: _, .MapEntry _ w :: _, ⟨hk, hv, t⟩, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hk.2.1, w, hv⟩
    · exact relM_mem_left t e he
  | .MapEntry _ _ :: _, [], h, _, _ => by simp [RelM] at h

/-- The keys of the entries of a class of one map are values of the type of keys, and their values
related to some. -/
theorem relC_mem_left {d d' : Value} {xs ys : List MapEntry} (h : RelC P R1 K V d d' xs ys) :
    ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ ∃ w, R1 V (entryVal e) w := by
  rcases h with h | ⟨-, k, v, rfl, rfl, hk, hv⟩ | ⟨-, k, v, rfl, rfl, -, -⟩
  · exact relM_mem_left h
  · intro e he
    cases List.mem_singleton.1 he
    exact ⟨hk, d', hv⟩
  · intro e he
    cases he

theorem relM_both : ∀ {xs ys : List MapEntry}, RelM P R1 K V xs ys → RelM P R2 K V ys xs →
    RelM P (fun T a b => R1 T a b ∧ R2 T b a) K V xs ys
  | [], [], _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hk, hv, t⟩, ⟨_, hv', t'⟩ => ⟨hk, ⟨hv, hv'⟩, relM_both t t'⟩
  | [], _ :: _, h, _ => by simp [RelM] at h
  | .MapEntry _ _ :: _, [], h, _ => by simp [RelM] at h

/-- Classes related both ways are related by both relations. -/
theorem relC_both {d d' : Value} {xs ys : List MapEntry} :
    RelC P R1 K V d d' xs ys → RelC P R2 K V d' d ys xs →
      RelC P (fun T a b => R1 T a b ∧ R2 T b a) K V d d' xs ys := by
  rintro (h1 | ⟨hc, k, v, rfl, rfl, hk, hv⟩ | ⟨hc, k, v, rfl, rfl, hk, hv⟩) <;>
    rintro (h2 | ⟨hc', k', v', e1, e2, hk', hv'⟩ | ⟨hc', k', v', e1, e2, hk', hv'⟩)
  · exact .inl (relM_both h1 h2)
  · subst e1 e2; simp [RelM] at h1
  · subst e1 e2; simp [RelM] at h1
  · simp [RelM] at h2
  · cases e1
  · simp only [List.cons.injEq, MapEntry.MapEntry.injEq, and_true] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact .inr (.inl ⟨hc, _, _, rfl, rfl, hk, hv, hv'⟩)
  · simp [RelM] at h2
  · simp only [List.cons.injEq, MapEntry.MapEntry.injEq, and_true] at e1
    obtain ⟨rfl, rfl⟩ := e1
    exact .inr (.inr ⟨hc, _, _, rfl, rfl, hk, hv, hv'⟩)
  · cases e2

theorem relM_and {Q : Ty → Value → Prop} : ∀ {xs ys : List MapEntry}, RelM P R1 K V xs ys →
    (∀ e ∈ xs, Q V (entryVal e)) → (∀ e ∈ ys, Q V (entryVal e)) →
    RelM P (fun T a b => Q T a ∧ Q T b ∧ R1 T a b) K V xs ys
  | [], [], _, _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨hk, hv, t⟩, hx, hy =>
    ⟨hk, ⟨hx _ (.head _), hy _ (.head _), hv⟩,
      relM_and t (fun e he => hx e (.tail _ he)) (fun e he => hy e (.tail _ he))⟩
  | [], _ :: _, h, _, _ => by simp [RelM] at h
  | .MapEntry _ _ :: _, [], h, _, _ => by simp [RelM] at h

/-- Classes related, of values and defaults of a property, related with the property. -/
theorem relC_and {Q : Ty → Value → Prop} {d d' : Value} {xs ys : List MapEntry}
    (h : RelC P R1 K V d d' xs ys) (hx : ∀ e ∈ xs, Q V (entryVal e)) (hy : ∀ e ∈ ys, Q V (entryVal e))
    (hd : Q V d) (hd' : Q V d') : RelC P (fun T a b => Q T a ∧ Q T b ∧ R1 T a b) K V d d' xs ys := by
  rcases h with h | ⟨hc, k, v, rfl, rfl, hk, hv⟩ | ⟨hc, k, v, rfl, rfl, hk, hv⟩
  · exact .inl (relM_and h hx hy)
  · exact .inr (.inl ⟨hc, k, v, rfl, rfl, hk, hx _ (.head _), hd', hv⟩)
  · exact .inr (.inr ⟨hc, k, v, rfl, rfl, hk, hd, hy _ (.head _), hv⟩)

/-- What related classes give their keys: the values of their first entries, or the defaults. -/
theorem relC_head {d d' : Value} {xs ys : List MapEntry} (h : RelC P R1 K V d d' xs ys)
    (hd : R1 V d d') : R1 V ((xs.head?.map entryVal).getD d) ((ys.head?.map entryVal).getD d') := by
  rcases h with h | ⟨-, k, v, rfl, rfl, -, hv⟩ | ⟨-, k, v, rfl, rfl, -, hv⟩
  · match xs, ys, h with
    | [], [], _ => exact hd
    | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h => exact h.2.1
    | [], _ :: _, h => simp [RelM] at h
    | .MapEntry _ _ :: _, [], h => simp [RelM] at h
  · exact hv
  · exact hv

theorem mapsOk_symm {K V k t k' t' : Ty} {xs ys : List MapEntry} (h : MapsOk K V k t k' t' xs ys) :
    MapsOk K V k' t' k t ys xs := ⟨h.1.symm, h.2.symm⟩

theorem mapsOk_trans {K V k t k' t' k'' t'' : Ty} {xs ys zs : List MapEntry}
    (h1 : MapsOk K V k t k' t' xs ys) (h2 : MapsOk K V k' t' k'' t'' ys zs) :
    MapsOk K V k t k'' t'' xs zs := ⟨⟨h1.1.1, h2.1.2⟩, h1.2.1, h2.2.2⟩

theorem mem_clsE_key {κ : Int} {es : List MapEntry} {e : MapEntry} (h : e ∈ clsE κ es) :
    eqKey (entryKey e) = κ := by
  simp only [clsE, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

theorem perF_mono {A R R' : Ty → Value → Value → Prop} (hR : ∀ T a b, R T a b → R' T a b) :
    ∀ {T : Ty} {a b : Value}, PerF S A R T a b → PerF S A R' T a b := by
  intro T a b h
  cases T
  case FunctionType Ts U =>
    simp only [PerF] at h ⊢
    exact ⟨h.1, h.2.1, fun xs ys hl => (h.2.2 xs ys hl).mono (hR U)⟩
  case TupleType Ts =>
    simp only [PerF] at h ⊢
    obtain ⟨xs, ys, ha, hb, h⟩ := h
    exact ⟨xs, ys, ha, hb, relL_imp (fun T _ => hR T) h⟩
  case ADTType s tps =>
    simp only [PerF] at h ⊢
    refine h.imp id fun h => ⟨h.1, ?_⟩
    obtain ⟨c, xs, ys, Fs, ha, hb, hF, h⟩ := h.2
    exact ⟨c, xs, ys, Fs, ha, hb, hF, relL_imp (fun T _ => hR T) h⟩
  case MapType K V =>
    simp only [PerF] at h ⊢
    refine h.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    obtain ⟨k, t, xs, d, k', t', ys, d', ha, hb, hd, hok, hc⟩ := h.2.2.2
    exact ⟨k, t, xs, d, k', t', ys, d', ha, hb, hR _ _ _ hd, hok, fun κ => relC_imp (hR V) (hc κ)⟩
  case SetType T =>
    simp only [PerF] at h ⊢
    refine h.imp id fun h => ⟨h.1, ?_⟩
    obtain ⟨t, xs, t', ys, ha, hb, h⟩ := h.2
    exact ⟨t, xs, t', ys, ha, hb, setR_imp (hR T) h⟩
  all_goals simpa only [PerF] using h

theorem lev_coind {k : Nat} (R : Ty → Value → Value → Prop)
    (hV : ∀ T a b, R T a b → TcvB O P T a b)
    (hR : ∀ T a b, R T a b → PerF S (Lev S k) R T a b) {T : Ty} {a b : Value} (h : R T a b) :
    Lev S (k + 1) T a b := ⟨R, fun _ _ _ h => ⟨hV _ _ _ h, hR _ _ _ h⟩, h⟩

theorem lev_unfold {k : Nat} {T : Ty} {a b : Value} :
    Lev S (k + 1) T a b ↔ TcvB O P T a b ∧ PerF S (Lev S k) (Lev S (k + 1)) T a b := by
  constructor
  · rintro ⟨R, hR, h⟩
    exact ⟨(hR T a b h).1, perF_mono (fun T a b h => ⟨R, hR, h⟩) (hR T a b h).2⟩
  · intro h
    refine lev_coind (fun T a b => TcvB O P T a b ∧ PerF S (Lev S k) (Lev S (k + 1)) T a b)
      (fun _ _ _ h => h.1) (fun T a b h => ?_) h
    exact perF_mono (fun T a b h => by
      obtain ⟨R, hR, h⟩ := h
      exact ⟨(hR T a b h).1, perF_mono (fun T a b h => ⟨R, hR, h⟩) (hR T a b h).2⟩) h.2

/-- The semantics admits the values that the relation relates. -/
theorem lev_tcv : ∀ {k : Nat} {T : Ty} {a b : Value}, Lev S k T a b → TcvB O P T a b
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => (lev_unfold.1 h).1

/-! ## A symmetric and transitive relation -/

theorem lev_symm : ∀ (k : Nat) {T : Ty} {a b : Value}, Lev S k T a b → Lev S k T b a
  | 0, _, _, _, h => h.elim
  | k + 1, T, a, b, h => by
    refine lev_coind (fun T a b => Lev S (k + 1) T b a) (fun _ _ _ h => (lev_tcv h).symm)
      (fun T a b h => ?_) h
    have h := (lev_unfold.1 h).2
    cases T
    case FunctionType Ts U =>
      simp only [PerF] at h ⊢
      exact ⟨h.2.1, h.1, fun xs ys hl =>
        (h.2.2 ys xs (relL_symm (R := Lev S k) (fun _ _ _ h => lev_symm k h) hl)).symm fun _ _ h => h⟩
    case TupleType Ts =>
      simp only [PerF] at h ⊢
      obtain ⟨xs, ys, ha, hb, h⟩ := h
      exact ⟨ys, xs, hb, ha, relL_flip h⟩
    case ADTType s tps =>
      simp only [PerF] at h ⊢
      refine h.imp FoRelI.symm fun h => ⟨h.1, ?_⟩
      obtain ⟨c, xs, ys, Fs, ha, hb, hF, h⟩ := h.2
      exact ⟨c, ys, xs, Fs, hb, ha, hF, relL_flip h⟩
    case MapType K V =>
      simp only [PerF] at h ⊢
      refine h.imp FoRelI.symm fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      obtain ⟨k, t, xs, d, k', t', ys, d', ha, hb, hd, hok, hc⟩ := h.2.2.2
      exact ⟨k', t', ys, d', k, t, xs, d, hb, ha, hd, mapsOk_symm hok,
        fun κ => relC_symm (fun _ _ h => h) (hc κ)⟩
    case SetType T =>
      simp only [PerF] at h ⊢
      refine h.imp FoRelI.symm fun h => ⟨h.1, ?_⟩
      obtain ⟨t, xs, t', ys, ha, hb, h⟩ := h.2
      exact ⟨t', ys, t, xs, hb, ha, setR_symm (fun _ _ h => h) h⟩
    all_goals simp only [PerF] at h ⊢; exact h.symm

theorem lev_trans : ∀ (k : Nat) {T : Ty} {a b c : Value}, Lev S k T a b → Lev S k T b c →
    Lev S k T a c
  | 0, _, _, _, _, h, _ => h.elim
  | k + 1, T, a, b, c, h1, h2 => by
    refine lev_coind (fun T a c => ∃ b, Lev S (k + 1) T a b ∧ Lev S (k + 1) T b c)
      (fun _ _ _ ⟨_, h1, h2⟩ => ⟨(lev_tcv h1).1, (lev_tcv h2).2⟩) (fun T a c h => ?_) ⟨b, h1, h2⟩
    obtain ⟨b, h1, h2⟩ := h
    have u1 := (lev_unfold.1 h1).2
    have u2 := (lev_unfold.1 h2).2
    cases T
    case FunctionType Ts U =>
      simp only [PerF] at u1 u2 ⊢
      refine ⟨u1.1, u2.2.1, fun xs ys hl => (u1.2.2 xs ys hl).comp (u2.2.2 ys ys ?_)⟩
      exact relL_imp (R := fun T a c => ∃ b, Lev S k T a b ∧ Lev S k T b c)
        (fun _ _ _ _ h => let ⟨_, h1, h2⟩ := h; lev_trans k h1 h2)
        (relL_comp (relL_symm (R := Lev S k) (fun _ _ _ h => lev_symm k h) hl) hl)
    case TupleType Ts =>
      simp only [PerF] at u1 u2 ⊢
      obtain ⟨xs, ys, ha, hb, r1⟩ := u1
      obtain ⟨ys', zs, hb', hc, r2⟩ := u2
      cases hb.symm.trans hb'
      exact ⟨xs, zs, ha, hc, relL_comp r1 r2⟩
    case ADTType s tps =>
      simp only [PerF] at u1 u2 ⊢
      rcases u1 with u1 | ⟨hf, c, xs, ys, Fs, ha, hb, hF, r1⟩ <;>
        rcases u2 with u2 | ⟨hf', c', ys', zs, Fs', hb', hc, hF', r2⟩
      · exact .inl (FoRelI.trans u1 u2)
      · exact absurd u1.1 hf'
      · exact absurd u2.1 hf
      · rw [hb] at hb'
        simp only [Value.ADTV.injEq] at hb'
        obtain ⟨rfl, -, rfl⟩ := hb'
        rw [hF] at hF'
        cases hF'
        exact .inr ⟨hf, c, xs, zs, Fs, ha, hc, hF, relL_comp r1 r2⟩
    case MapType K V =>
      simp only [PerF] at u1 u2 ⊢
      rcases u1 with u1 | ⟨hf, hK, hKc, k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, r1⟩ <;>
        rcases u2 with u2 | ⟨hf', hK', -, k3, t3, ys', d2, k4, t4, zs, d'', hb', hc, hd', hok', r2⟩
      · exact .inl (FoRelI.trans u1 u2)
      · exact absurd u1.1 hf'
      · exact absurd u2.1 hf
      · rw [hb] at hb'
        simp only [Value.MapV.injEq] at hb'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hb'
        exact .inr ⟨hf, hK, hKc, k1, t1, xs, d, k4, t4, zs, d'', ha, hc, ⟨_, hd, hd'⟩,
          mapsOk_trans hok hok', fun κ => relC_comp (R3 := fun T a c => ∃ b, Lev S (k + 1) T a b ∧
            Lev S (k + 1) T b c) (fun _ _ _ h1 h2 => ⟨_, h1, h2⟩) hd hd'
            (fun _ h => mem_clsE_key h) (fun _ h => mem_clsE_key h) (perFo_key hK hKc) (r1 κ) (r2 κ)⟩
    case SetType T =>
      simp only [PerF] at u1 u2 ⊢
      rcases u1 with u1 | ⟨hf, t, xs, t1, ys, ha, hb, r1⟩ <;>
        rcases u2 with u2 | ⟨hf', t2, ys', t', zs, hb', hc, r2⟩
      · exact .inl (FoRelI.trans u1 u2)
      · exact absurd u1.1 hf'
      · exact absurd u2.1 hf
      · rw [hb] at hb'
        simp only [Value.SetV.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨hf, t, xs, t', zs, ha, hc, setR_comp (fun _ b _ h1 h2 => ⟨b, h1, h2⟩) r1 r2⟩
    all_goals simp only [PerF] at u1 u2 ⊢; exact u1.trans u2

theorem perTy_rk_fn {Ts : List Ty} {U : Ty} (h : perTy P (.FunctionType Ts U) = true) :
    (∀ T ∈ Ts, perTy P T = true ∧ perRk P T + 1 ≤ perRk P (.FunctionType Ts U)) ∧
      perTy P U = true ∧ perRk P U ≤ perRk P (.FunctionType Ts U) := by
  simp only [perTy, Bool.and_eq_true, perTys_iff] at h
  simp only [perRk, rkT]
  exact ⟨fun T hT => ⟨h.1 T hT, by have := rkT_le_rkTs (ρ := sortRanks (pCs P) (pSs P)) hT; omega⟩,
    h.2, by omega⟩

theorem perTy_rk_tuple {Ts : List Ty} (h : perTy P (.TupleType Ts) = true) :
    ∀ T ∈ Ts, perTy P T = true ∧ perRk P T ≤ perRk P (.TupleType Ts) := by
  simp only [perTy, perTys_iff] at h
  exact fun T hT => ⟨h T hT, by simp only [perRk, rkT]; exact rkT_le_rkTs hT⟩

theorem perTy_rk_adt {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (h : perTy P (.ADTType s tps) = true)
    (hf : perFo P (.ADTType s tps) = false)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, perTy P F = true ∧ perRk P F ≤ perRk P (.ADTType s tps) := by
  simp only [perTy, hf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  intro F hF'
  have := perSorts_fields h.1.1 h.1.2 (by rw [← perTys_eq]; exact h.2) hF F hF'
  exact ⟨by rw [perTy_eq]; exact this.1, this.2⟩

theorem perTy_adt_noEq {s : Id} {tps : List Ty} (h : perTy P (.ADTType s tps) = true)
    (hf : perFo P (.ADTType s tps) = false) :
    sortEq (pSs P) s = false := by
  simp only [perTy, hf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact perSorts_noEq h.1.1

theorem perTy_rk_map {K V : Ty} (h : perTy P (.MapType K V) = true)
    (hf : perFo P (.MapType K V) = false) :
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true ∧ perTy P V = true ∧
      perRk P V ≤ perRk P (.MapType K V) ∧ foKeys (pCs P) (pSs P) (.MapType K .UnitType) = true := by
  simp only [perTy, hf, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.2, by simp [perRk, rkT], h.1.2⟩

theorem perTy_rk_set {T : Ty} (h : perTy P (.SetType T) = true)
    (hf : perFo P (.SetType T) = false) :
    perTy P T = true ∧ perRk P T ≤ perRk P (.SetType T) := by
  simp only [perTy, hf, Bool.false_or] at h
  exact ⟨h, by simp [perRk, rkT]⟩

/-- The elements of sets of a type of `perTy` are of one. -/
theorem perTy_set {T : Ty} (h : perTy P (.SetType T) = true) : perTy P T = true := by
  cases hf : perFo P (.SetType T)
  · exact (perTy_rk_set h hf).1
  · exact perTy_of_perFo T (perFo_iff.2 ⟨by simpa only [FoTy, foTy] using perFo_fo hf, (perFo_keysB hf).set⟩)

/-- The maps of the types of `perTy` have keys of types that the program counts as infinite: its
first-order types of `KeyTyK` are of `FoKeys`. -/
theorem perTy_keyTy {T : Ty} (hT : perTy P T = true) (hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (hK : KeyTyK (pCs P) (pSs P) T) : FoKeys P T := by
  refine ⟨fun U => FoKeys P U ∨ (perTy P U = true ∧ foTy (pSs P) (foSorts (pCs P) (pSs P)) U = true ∧
    KeyTyK (pCs P) (pSs P) U), .inr ⟨hT, hf, hK⟩, fun U hU => ?_⟩
  rcases hU with hU | ⟨hU, hfU, hKU⟩
  · exact keyStep_mono (fun _ h => .inl h) hU.step
  by_cases hp : perFo P U = true
  · exact keyStep_mono (fun _ h => .inl h) (perFo_keys hp).step
  replace hp : perFo P U = false := by simpa using hp
  cases U
  case TupleType Ts =>
    simp only [perTy, perTys_iff] at hU
    exact fun T hm => .inr ⟨hU T hm, mem_foTys (by simpa only [foTy] using hfU) T hm, hKU.tuple T hm⟩
  case SetType T =>
    exact .inr ⟨(perTy_rk_set hU hp).1, by simpa only [foTy] using hfU, keyTyK_of_keyTy hKU.set⟩
  case MapType K W =>
    obtain ⟨hK1, hW, -, hK2⟩ := perTy_rk_map hU hp
    simp only [foTy, Bool.and_eq_true] at hfU
    have hk := FoKeysB.keys (P := P) hK2
    exact ⟨hk.countless, .inl hk.mapK, .inr ⟨hW, hfU.2, hKU.mapV⟩⟩
  case ADTType s tps =>
    intro c Fs hF F hm
    exact .inr ⟨(perTy_rk_adt hU hp hF F hm).1, mem_foTys (ctorTys_foTys hF hfU) F hm, hKU.ctorTys hF F hm⟩
  case RefinementType x T p => simp only [perTy, hp] at hU; cases hU
  all_goals trivial

/-- The relation at a type of `perTy` is the same at every level above its rank. -/
theorem lev_imp : ∀ (n k k' : Nat), k + k' ≤ n → ∀ {T : Ty} {a b : Value}, perTy P T = true →
    perRk P T < k → perRk P T < k' → Lev S k T a b → Lev S k' T a b
  | _, 0, _, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, 0, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ + 1, hn, _, _, _, _, _, _, _ => by omega
  | n + 1, k + 1, k' + 1, hn, T, a, b, hT, hk, hk', h => by
    refine lev_coind (fun T a b => perTy P T = true ∧ perRk P T < k + 1 ∧ perRk P T < k' + 1 ∧
      Lev S (k + 1) T a b) (fun _ _ _ h => lev_tcv h.2.2.2) (fun T a b h => ?_) ⟨hT, hk, hk', h⟩
    obtain ⟨hT, hk, hk', h⟩ := h
    have u := (lev_unfold.1 h).2
    cases T
    case FunctionType Ts U =>
      obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
      simp only [PerF] at u ⊢
      refine ⟨u.1, u.2.1, fun xs ys hl => (u.2.2 xs ys (relL_imp (fun T hm a b h => ?_) hl)).mono
        fun r s h => ⟨hU, by omega, by omega, h⟩⟩
      have := hTs T hm
      exact lev_imp n k' k (by omega) this.1 (by omega) (by omega) h
    case TupleType Ts =>
      have hTs := perTy_rk_tuple hT
      simp only [PerF] at u ⊢
      obtain ⟨xs, ys, ha, hb, u⟩ := u
      exact ⟨xs, ys, ha, hb, relL_imp (fun T hm a b h =>
        ⟨(hTs T hm).1, by have := (hTs T hm).2; omega, by have := (hTs T hm).2; omega, h⟩) u⟩
    case ADTType s tps =>
      simp only [PerF] at u ⊢
      refine u.imp id fun u => ⟨u.1, ?_⟩
      obtain ⟨c, xs, ys, Fs, ha, hb, hF, u'⟩ := u.2
      have hFs := perTy_rk_adt hT (perFo_false u.1) hF
      exact ⟨c, xs, ys, Fs, ha, hb, hF, relL_imp (fun F hm a b h =>
        ⟨(hFs F hm).1, by have := (hFs F hm).2; omega, by have := (hFs F hm).2; omega, h⟩) u'⟩
    case MapType K V =>
      simp only [PerF] at u ⊢
      refine u.imp id fun u => ⟨u.1, u.2.1, u.2.2.1, ?_⟩
      obtain ⟨k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, hc⟩ := u.2.2.2
      have hV := perTy_rk_map hT (perFo_false u.1)
      have := hV.2.2.1
      exact ⟨k1, t1, xs, d, k2, t2, ys, d', ha, hb, ⟨hV.2.1, by omega, by omega, hd⟩, hok,
        fun κ => relC_imp (fun a b h => ⟨hV.2.1, by omega, by omega, h⟩) (hc κ)⟩
    case SetType T =>
      simp only [PerF] at u ⊢
      refine u.imp id fun u => ⟨u.1, ?_⟩
      obtain ⟨t, xs, t', ys, ha, hb, u'⟩ := u.2
      have hE := perTy_rk_set hT (perFo_false u.1)
      have := hE.2
      exact ⟨t, xs, t', ys, ha, hb, setR_imp (fun a b h => ⟨hE.1, by omega, by omega, h⟩) u'⟩
    all_goals simpa only [PerF] using u
termination_by n => n

theorem lev_iff {k k' : Nat} {T : Ty} {a b : Value} (hT : perTy P T = true) (hk : perRk P T < k)
    (hk' : perRk P T < k') : Lev S k T a b ↔ Lev S k' T a b :=
  ⟨lev_imp _ k k' (Nat.le_refl _) hT hk hk', lev_imp _ k' k (Nat.le_refl _) hT hk' hk⟩

/-! ## What `PerT` says of each type -/

theorem perT_perTy {T : Ty} {a b : Value} (h : PerT S T a b) : perTy P T = true := h.1

/-- The semantics admits related values. -/
theorem perT_tcvB {T : Ty} {a b : Value} (h : PerT S T a b) : TcvB O P T a b := lev_tcv h.2

theorem perT_tcv (T : Ty) (a b : Value) (h : PerT S T a b) : TCV O P T a := (perT_tcvB h).1

theorem perL_tcvl : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys → TCVL O P Ts xs
  | [], [], [], _ => .nil
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [PerL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h
  | T :: _, _ :: _, _ :: _, h => .cons (perT_tcv T _ _ h.1) (perL_tcvl h.2)

theorem perL_tcvl_right : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys → TCVL O P Ts ys
  | [], [], [], _ => .nil
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [PerL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, h => .cons (perT_tcvB h.1).2 (perL_tcvl_right h.2)

theorem perT_lev {k : Nat} {T : Ty} {a b : Value} (h : PerT S T a b) (hk : perRk P T < k) :
    Lev S k T a b := (lev_iff h.1 (Nat.lt_succ_self _) hk).1 h.2

theorem perT_of_lev {k : Nat} {T : Ty} {a b : Value} (hT : perTy P T = true) (hk : perRk P T < k)
    (h : Lev S k T a b) : PerT S T a b := ⟨hT, (lev_iff hT hk (Nat.lt_succ_self _)).1 h⟩

theorem perL_perTys : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys → perTys P Ts = true
  | [], [], [], _ => rfl
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [PerL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [perTys, Bool.and_eq_true]; exact ⟨h.1.1, perL_perTys h.2⟩

theorem relL_of_perL {k : Nat} {Ts : List Ty} (hk : ∀ T ∈ Ts, perRk P T < k) {xs ys : List Value}
    (h : PerL S Ts xs ys) : RelL (Lev S k) Ts xs ys :=
  relL_imp (fun T hT _ _ h => perT_lev h (hk T hT)) (perL_iff_relL.1 h)

theorem perL_of_relL {k : Nat} {Ts : List Ty} (hk : ∀ T ∈ Ts, perTy P T = true ∧ perRk P T < k)
    {xs ys : List Value} (h : RelL (Lev S k) Ts xs ys) : PerL S Ts xs ys :=
  perL_iff_relL.2 (relL_imp (fun T hT _ _ h => perT_of_lev (hk T hT).1 (hk T hT).2 h) h)

/-- Functions related at a type of functions: admitted, of related results at related
arguments. -/
theorem perT_fn {Ts : List Ty} {U : Ty} {f g : Value} (h : PerT S (.FunctionType Ts U) f g) :
    S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, PerL S Ts xs ys → Results S (.FunctionType Ts U) (PerT S U) f g xs ys := by
  obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn h.1
  have u := (lev_unfold.1 h.2).2
  simp only [PerF] at u
  exact ⟨u.1, u.2.1, fun xs ys hl =>
    (u.2.2 xs ys (relL_of_perL (fun T hT => by have := (hTs T hT).2; omega) hl)).mono
      fun r s h => perT_of_lev hU (by omega) h⟩

theorem perT_fn_intro {Ts : List Ty} {U : Ty} {f g : Value}
    (hT : perTy P (.FunctionType Ts U) = true) (hf : S.adm (.FunctionType Ts U) f)
    (hg : S.adm (.FunctionType Ts U) g)
    (h : ∀ xs ys, PerL S Ts xs ys → Results S (.FunctionType Ts U) (PerT S U) f g xs ys) :
    PerT S (.FunctionType Ts U) f g := by
  obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
  refine ⟨hT, lev_unfold.2 ⟨⟨S.tcv hf, S.tcv hg⟩, ?_⟩⟩
  simp only [PerF]
  exact ⟨hf, hg, fun xs ys hl =>
    (h xs ys (perL_of_relL (fun T hm => ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) hl)).mono
      fun r s h => perT_lev h (by omega)⟩

theorem perT_fn_iff {Ts : List Ty} {U : Ty} {f g : Value}
    (hT : perTy P (.FunctionType Ts U) = true) :
    PerT S (.FunctionType Ts U) f g ↔ S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, PerL S Ts xs ys → Results S (.FunctionType Ts U) (PerT S U) f g xs ys :=
  ⟨perT_fn, fun h => perT_fn_intro hT h.1 h.2.1 h.2.2⟩

/-- Tuples related position by position. -/
theorem perT_tuple {Ts : List Ty} {a b : Value} :
    PerT S (.TupleType Ts) a b ↔ ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ PerL S Ts xs ys := by
  constructor
  · intro h
    have hTs := perTy_rk_tuple h.1
    have u := (lev_unfold.1 h.2).2
    simp only [PerF] at u
    obtain ⟨xs, ys, ha, hb, u⟩ := u
    exact ⟨xs, ys, ha, hb, perL_of_relL (fun T hm =>
      ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) u⟩
  · rintro ⟨xs, ys, rfl, rfl, h⟩
    have hT : perTy P (.TupleType Ts) = true := by simp only [perTy]; exact perL_perTys h
    have hTs := perTy_rk_tuple hT
    refine ⟨hT, lev_unfold.2 ⟨⟨.tuple (perL_tcvl h), .tuple (perL_tcvl_right h)⟩, ?_⟩⟩
    simp only [PerF]
    exact ⟨xs, ys, rfl, rfl, relL_of_perL (fun T hm => by have := (hTs T hm).2; omega) h⟩

/-- Data values of a datatype that isn't first-order related field by field. -/
theorem perT_adt {s : Id} {tps : List Ty} {a b : Value}
    (hf : ¬ foI P (.ADTType s tps)) :
    PerT S (.ADTType s tps) a b ↔ perTy P (.ADTType s tps) = true ∧ ∃ c xs ys Fs,
      a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
        PerL S (erase_all Fs) xs ys := by
  constructor
  · intro h
    have u := (lev_unfold.1 h.2).2
    simp only [PerF] at u
    rcases u with u | ⟨-, c, xs, ys, Fs, ha, hb, hF, u⟩
    · exact absurd u.1 hf
    have hFs := perTy_rk_adt h.1 (perFo_false hf) hF
    exact ⟨h.1, c, xs, ys, Fs, ha, hb, hF, perL_of_relL (fun F hm =>
      ⟨(hFs F hm).1, by have := (hFs F hm).2; omega⟩) u⟩
  · rintro ⟨hT, c, xs, ys, Fs, rfl, rfl, hF, h⟩
    have hFs := perTy_rk_adt hT (perFo_false hf) hF
    have hE : sortEq (pSs P) s = true → EqEv P s tps Fs := fun hs => by
      rw [perTy_adt_noEq hT (perFo_false hf)] at hs; cases hs
    refine ⟨hT, lev_unfold.2 ⟨⟨.adt hF (perL_tcvl h) hE rfl, .adt hF (perL_tcvl_right h) hE rfl⟩, ?_⟩⟩
    simp only [PerF]
    exact .inr ⟨hf, c, xs, ys, Fs, rfl, rfl, hF,
      relL_of_perL (fun F hm => by have := (hFs F hm).2; omega) h⟩

/-- Admitted maps of a type of maps that isn't first-order related class of keys by class of keys. -/
theorem perT_map {K V : Ty} {a b : Value}
    (hf : ¬ foI P (.MapType K V)) :
    PerT S (.MapType K V) a b ↔ TcvB O P (.MapType K V) a b ∧ perTy P (.MapType K V) = true ∧
      foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true ∧ ∃ k t xs d k' t' ys d',
        a = .MapV k t xs d ∧ b = .MapV k' t' ys d' ∧ PerT S V d d' ∧ MapsOk K V k t k' t' xs ys ∧
        ∀ κ, RelC P (PerT S) K V d d' (clsE κ xs) (clsE κ ys) := by
  constructor
  · intro h
    have u := (lev_unfold.1 h.2).2
    simp only [PerF] at u
    rcases u with u | ⟨-, hK, -, k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, hc⟩
    · exact absurd u.1 hf
    have hV := perTy_rk_map h.1 (perFo_false hf)
    have := hV.2.2.1
    exact ⟨perT_tcvB h, h.1, hK, k1, t1, xs, d, k2, t2, ys, d', ha, hb, perT_of_lev hV.2.1 (by omega) hd, hok,
      fun κ => relC_imp (fun a b h => perT_of_lev hV.2.1 (by omega) h) (hc κ)⟩
  · rintro ⟨hC, hT, hK, k1, t1, xs, d, k2, t2, ys, d', rfl, rfl, hd, hok, hc⟩
    have hV := perTy_rk_map hT (perFo_false hf)
    have := hV.2.2.1
    refine ⟨hT, lev_unfold.2 ⟨hC, ?_⟩⟩
    simp only [PerF]
    exact .inr ⟨hf, hK, hV.2.2.2, k1, t1, xs, d, k2, t2, ys, d', rfl, rfl, perT_lev hd (by omega), hok,
      fun κ => relC_imp (fun a b h => perT_lev h (by omega)) (hc κ)⟩

/-- Admitted sets of a type of sets that isn't first-order related element by element. -/
theorem perT_set {T : Ty} {a b : Value}
    (hf : ¬ foI P (.SetType T)) :
    PerT S (.SetType T) a b ↔ TcvB O P (.SetType T) a b ∧ perTy P T = true ∧ ∃ t xs t' ys,
      a = .SetV t xs ∧ b = .SetV t' ys ∧ SetR (PerT S T) xs ys := by
  constructor
  · intro h
    have u := (lev_unfold.1 h.2).2
    simp only [PerF] at u
    rcases u with u | ⟨-, t, xs, t', ys, ha, hb, u⟩
    · exact absurd u.1 hf
    have hE := perTy_rk_set h.1 (perFo_false hf)
    have := hE.2
    exact ⟨perT_tcvB h, hE.1, t, xs, t', ys, ha, hb, setR_imp (fun a b h => perT_of_lev hE.1 (by omega) h) u⟩
  · rintro ⟨hC, hT, t, xs, t', ys, rfl, rfl, h⟩
    have hT' : perTy P (.SetType T) = true := by simp only [perTy, hT, Bool.or_true]
    have := (perTy_rk_set hT' (perFo_false hf)).2
    refine ⟨hT', lev_unfold.2 ⟨hC, ?_⟩⟩
    simp only [PerF]
    exact .inr ⟨hf, t, xs, t', ys, rfl, rfl, setR_imp (fun a b h => perT_lev h (by omega)) h⟩

/-- Admitted values of a type of `perTy` at which the typed relation compares normal forms, that
isn't a tuple, related by their normal forms. -/
theorem perT_foI_iff {T : Ty} {a b : Value} (hT : foI P T) (hp : perTy P T = true)
    (hn : ∀ Ts, T ≠ .TupleType Ts) :
    PerT S T a b ↔ TcvB O P T a b ∧ canonD a = canonD b := by
  constructor
  · intro h
    have u := (lev_unfold.1 h.2).2
    cases T
    case FunctionType => exact absurd hT.1 (by simp [foTy])
    case TupleType Ts => exact absurd rfl (hn Ts)
    case ADTType s tps =>
      simp only [PerF] at u
      rcases u with u | u
      · exact ⟨perT_tcvB h, u.2.2.2⟩
      · exact absurd hT u.1
    case MapType K V =>
      simp only [PerF] at u
      rcases u with u | u
      · exact ⟨perT_tcvB h, u.2.2.2⟩
      · exact absurd hT u.1
    case SetType T =>
      simp only [PerF] at u
      rcases u with u | u
      · exact ⟨perT_tcvB h, u.2.2.2⟩
      · exact absurd hT u.1
    all_goals simp only [PerF] at u; exact ⟨perT_tcvB h, u.2.2.2⟩
  · intro h
    refine ⟨hp, lev_unfold.2 ⟨h.1, ?_⟩⟩
    cases T
    case FunctionType => exact absurd hT.1 (by simp [foTy])
    case TupleType Ts => exact absurd rfl (hn Ts)
    case ADTType s tps => simp only [PerF]; exact .inl ⟨hT, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    case MapType K V => simp only [PerF]; exact .inl ⟨hT, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    case SetType T => simp only [PerF]; exact .inl ⟨hT, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    all_goals simp only [PerF]; exact ⟨by simpa only [perTy] using hp, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩

/-- Values that `PerT` relates at a type at which the typed relation compares normal forms, that
isn't a tuple, are admitted and have one normal form. -/
theorem perT_foI {T : Ty} {a b : Value} (hT : foI P T) (hn : ∀ Ts, T ≠ .TupleType Ts)
    (h : PerT S T a b) : TcvB O P T a b ∧ canonD a = canonD b :=
  (perT_foI_iff hT h.1 hn).1 h

/-- Admitted values of a type of `perFo` that isn't a tuple related by their normal forms. -/
theorem perT_fo_iff {T : Ty} {a b : Value} (hT : perFo P T = true)
    (hn : ∀ Ts, T ≠ .TupleType Ts) :
    PerT S T a b ↔ TcvB O P T a b ∧ canonD a = canonD b :=
  perT_foI_iff (perFo_foI hT) (by cases T <;> simp_all [perTy, perFo, foTy]) hn

/-- At the types that are neither functions, tuples, datatypes, sets nor maps, `PerT` relates
admitted first-order values of one normal form. -/
theorem perT_base {T : Ty} {a b : Value} (hn : ∀ Ts U, T ≠ .FunctionType Ts U)
    (ht : ∀ Ts, T ≠ .TupleType Ts) (hd : ∀ s tps, T ≠ .ADTType s tps)
    (hm : ∀ K V, T ≠ .MapType K V) (hs : ∀ U, T ≠ .SetType U) :
    PerT S T a b ↔ TcvB O P T a b ∧ FoRel P T a b := by
  constructor
  · intro h
    have u := (lev_unfold.1 h.2).2
    cases T
    case FunctionType Ts U => exact absurd rfl (hn Ts U)
    case TupleType Ts => exact absurd rfl (ht Ts)
    case ADTType s tps => exact absurd rfl (hd s tps)
    case MapType K V => exact absurd rfl (hm K V)
    case SetType U => exact absurd rfl (hs U)
    all_goals exact ⟨perT_tcvB h, by simpa only [PerF] using u⟩
  · intro h
    have hp : perTy P T = true := by
      cases T
      case FunctionType Ts U => exact absurd rfl (hn Ts U)
      case TupleType Ts => exact absurd rfl (ht Ts)
      case ADTType s tps => exact absurd rfl (hd s tps)
      case MapType K V => exact absurd rfl (hm K V)
      case SetType U => exact absurd rfl (hs U)
      all_goals simpa only [perTy] using h.2.1
    refine ⟨hp, lev_unfold.2 ⟨h.1, ?_⟩⟩
    cases T
    case FunctionType Ts U => exact absurd rfl (hn Ts U)
    case TupleType Ts => exact absurd rfl (ht Ts)
    case ADTType s tps => exact absurd rfl (hd s tps)
    case MapType K V => exact absurd rfl (hm K V)
    case SetType U => exact absurd rfl (hs U)
    all_goals simpa only [PerF] using h.2

theorem perT_symm (T : Ty) (a b : Value) (h : PerT S T a b) : PerT S T b a :=
  ⟨h.1, lev_symm _ h.2⟩

theorem perT_trans (T : Ty) (a b c : Value) (h1 : PerT S T a b) (h2 : PerT S T b c) :
    PerT S T a c := ⟨h1.1, lev_trans _ h1.2 h2.2⟩

theorem perL_symm {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) :
    PerL S Ts ys xs :=
  perL_iff_relL.2 (relL_symm (fun T a b => perT_symm T a b) (perL_iff_relL.1 h))

theorem perL_trans {Ts : List Ty} {xs ys zs : List Value} (h1 : PerL S Ts xs ys)
    (h2 : PerL S Ts ys zs) : PerL S Ts xs zs :=
  perL_iff_relL.2 (relL_imp (fun T _ _ _ h => let ⟨_, h1, h2⟩ := h; perT_trans T _ _ _ h1 h2)
    (relL_comp (perL_iff_relL.1 h1) (perL_iff_relL.1 h2)))

/-- A relation of admitted values of types of `perTy` that a step keeps, with arguments related by `PerT`,
relates values that `PerT` relates. -/
theorem perT_coind (C : Ty → Value → Value → Prop) (hV : ∀ T a b, C T a b → TcvB O P T a b)
    (hC : ∀ T a b, C T a b → perTy P T = true ∧ PerF S (PerT S) C T a b) {T : Ty} {a b : Value}
    (h : C T a b) : PerT S T a b := by
  refine ⟨(hC _ _ _ h).1, lev_coind (fun T' a b => C T' a b ∧ perRk P T' < perRk P T + 1)
    (fun _ _ _ h => hV _ _ _ h.1) (fun T a b h => ?_) ⟨h, Nat.lt_succ_self _⟩⟩
  obtain ⟨h, hk⟩ := h
  obtain ⟨hT, u⟩ := hC _ _ _ h
  cases T
  case FunctionType Ts U =>
    obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
    simp only [PerF] at u ⊢
    exact ⟨u.1, u.2.1, fun xs ys hl => (u.2.2 xs ys (perL_iff_relL.1 (perL_of_relL (fun T hm =>
      ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) hl))).mono fun r s h => ⟨h, by omega⟩⟩
  case TupleType Ts =>
    have hTs := perTy_rk_tuple hT
    simp only [PerF] at u ⊢
    obtain ⟨xs, ys, ha, hb, u⟩ := u
    exact ⟨xs, ys, ha, hb, relL_imp (fun T hm _ _ h => ⟨h, by have := (hTs T hm).2; omega⟩) u⟩
  case ADTType s tps =>
    simp only [PerF] at u ⊢
    refine u.imp id fun u => ⟨u.1, ?_⟩
    obtain ⟨c, xs, ys, Fs, ha, hb, hF, u'⟩ := u.2
    have hFs := perTy_rk_adt hT (perFo_false u.1) hF
    exact ⟨c, xs, ys, Fs, ha, hb, hF,
      relL_imp (fun F hm _ _ h => ⟨h, by have := (hFs F hm).2; omega⟩) u'⟩
  case MapType K V =>
    simp only [PerF] at u ⊢
    refine u.imp id fun u => ⟨u.1, u.2.1, u.2.2.1, ?_⟩
    obtain ⟨k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, hc⟩ := u.2.2.2
    have := (perTy_rk_map hT (perFo_false u.1)).2.2.1
    exact ⟨k1, t1, xs, d, k2, t2, ys, d', ha, hb, ⟨hd, by omega⟩, hok,
      fun κ => relC_imp (fun _ _ h => ⟨h, by omega⟩) (hc κ)⟩
  case SetType T =>
    simp only [PerF] at u ⊢
    refine u.imp id fun u => ⟨u.1, ?_⟩
    obtain ⟨t, xs, t', ys, ha, hb, u'⟩ := u.2
    have := (perTy_rk_set hT (perFo_false u.1)).2
    exact ⟨t, xs, t', ys, ha, hb, setR_imp (fun _ _ h => ⟨h, by omega⟩) u'⟩
  all_goals simpa only [PerF] using u

/-- `PerT` is kept by its step. -/
theorem perT_unfold {T : Ty} {a b : Value} (h : PerT S T a b) : PerF S (PerT S) (PerT S) T a b := by
  cases T
  case FunctionType Ts U =>
    have h := perT_fn h
    simp only [PerF]
    exact ⟨h.1, h.2.1, fun xs ys hl => h.2.2 xs ys (perL_iff_relL.2 hl)⟩
  case TupleType Ts =>
    obtain ⟨xs, ys, ha, hb, h⟩ := perT_tuple.1 h
    simp only [PerF]
    exact ⟨xs, ys, ha, hb, perL_iff_relL.1 h⟩
  case ADTType s tps =>
    simp only [PerF]
    by_cases hf : foI P (.ADTType s tps)
    · have h := (perT_foI_iff hf (perT_perTy h) (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    · obtain ⟨-, c, xs, ys, Fs, ha, hb, hF, h⟩ := (perT_adt hf).1 h
      exact .inr ⟨hf, c, xs, ys, Fs, ha, hb, hF, perL_iff_relL.1 h⟩
  case MapType K V =>
    simp only [PerF]
    by_cases hf : foI P (.MapType K V)
    · have h := (perT_foI_iff hf (perT_perTy h) (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    · obtain ⟨-, hp, hK, k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, hc⟩ := (perT_map hf).1 h
      exact .inr ⟨hf, hK, (perTy_rk_map hp (perFo_false hf)).2.2.2, k1, t1, xs, d, k2, t2, ys, d', ha, hb, hd, hok, hc⟩
  case SetType T =>
    simp only [PerF]
    by_cases hf : foI P (.SetType T)
    · have h := perT_foI hf (fun _ h => by cases h) h
      exact .inl ⟨hf, tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
    · obtain ⟨-, -, t, xs, t', ys, ha, hb, h⟩ := (perT_set hf).1 h
      exact .inr ⟨hf, t, xs, t', ys, ha, hb, h⟩
  all_goals simp only [PerF]; exact ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 h).2

/-! ## Values without functions -/

/-- The semantics compares the values without functions of the types of `perTy`. -/
theorem cmpTy_of_perTy {T : Ty} (h : perTy P T = true) : CmpP P T := by
  have fo : ∀ {U : Ty}, perFo P U = true →
      CmpStep (pCs P) (pSs P) (fun U => perTy P U = true ∨ CmpP P U) U := fun hU =>
    cmpStep_mono (fun _ h => .inr h) (cmpTy_of_fo (perFo_fo hU) (perFo_keysB hU)).step
  refine ⟨fun U => perTy P U = true ∨ CmpP P U, .inl h, fun U hU => ?_⟩
  rcases hU with hU | hU
  · cases U
    case FunctionType => simp only [CmpStep]
    case TupleType Ts =>
      simp only [CmpStep]
      exact fun T hT => .inl (perTy_rk_tuple hU T hT).1
    case ADTType s tps =>
      cases hf : perFo P (.ADTType s tps)
      · simp only [CmpStep]
        exact ⟨perTy_adt_noEq hU hf, fun c Fs hF F hm => .inl (perTy_rk_adt hU hf hF F hm).1⟩
      · exact fo hf
    case MapType K V =>
      cases hf : perFo P (.MapType K V)
      · simp only [CmpStep]
        have hm := perTy_rk_map hU hf
        exact ⟨hm.1, FoKeysB.keys hm.2.2.2, .inl hm.2.1⟩
      · exact fo hf
    case SetType T =>
      cases hf : perFo P (.SetType T)
      · simp only [CmpStep]
        exact .inl (perTy_rk_set hU hf).1
      · exact fo hf
    all_goals exact fo (by simpa only [perTy] using hU)
  · exact cmpStep_mono (fun _ h => .inr h) hU.step

/-- The classes of keys of two maps that have each at most once are related where what the maps give
them is. -/
theorem relC_of_lookup {R : Ty → Value → Value → Prop} {K V : Ty} (hC : CmpP P V)
    (hK : perFo P K = true) {κ : Int} {xs ys : List MapEntry}
    {d d' : Value} (ux : (clsE κ xs).length ≤ 1) (uy : (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : R V (lookupK κ xs d) (lookupK κ ys d')) : RelC P R K V d d' (clsE κ xs) (clsE κ ys) := by
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨kx e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  have my : ∀ e ∈ clsE κ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨ky e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  unfold lookupK at h
  generalize clsE κ xs = l1 at h ux mx ⊢
  generalize clsE κ ys = l2 at h uy my ⊢
  match l1, l2, ux, uy with
  | [], [], _, _ => exact .inl trivial
  | [.MapEntry a v], [], _, _ => exact .inr (.inl ⟨hC, a, v, rfl, rfl, (mx _ (.head _)).1, h⟩)
  | [], [.MapEntry b w], _, _ => exact .inr (.inr ⟨hC, b, w, rfl, rfl, (my _ (.head _)).1, h⟩)
  | [.MapEntry a v], [.MapEntry b w], _, _ =>
    have ha := mx _ (.head _)
    have hb := my _ (.head _)
    exact .inl ⟨⟨hK, ha.1, hb.1, eqKey_eq_iff.mp (ha.2.trans hb.2.symm)⟩, h, trivial⟩
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

/-- Admitted values without functions that the equality finds the same are related. -/
theorem perT_of_ce (hO : O.SoundRest) {T : Ty} {a b : Value} (hT : perTy P T = true)
    (hC : TcvB O P T a b) (h : CE a b) : PerT S T a b := by
  refine perT_coind (fun T a b => perTy P T = true ∧ TcvB O P T a b ∧ CE a b)
    (fun _ _ _ h => h.2.1) (fun T a b h => ⟨h.1, ?_⟩) ⟨hT, hC, h⟩
  obtain ⟨hT, ⟨ha, hb⟩, h⟩ := h
  have fo : foI P T → FoRelI P T a b := fun hf =>
    ⟨hf, tcv_valTy ha, tcv_valTy hb, h.1⟩
  have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ T ∈ Ts, perTy P T = true) → TCVL O P Ts xs →
      TCVL O P Ts ys → any_contains_function xs = false → any_contains_function ys = false →
      canonDs xs = canonDs ys →
      RelL (fun T a b => perTy P T = true ∧ TcvB O P T a b ∧ CE a b) Ts xs ys := by
    intro Ts xs ys hT hx hy cx cy hc
    induction Ts generalizing xs ys with
    | nil => cases hx; cases hy; trivial
    | cons T Ts IH =>
      cases hx with | cons ha ta =>
      cases hy with | cons hb tb =>
      simp only [any_contains_function, Bool.or_eq_false_iff] at cx cy
      simp only [canonDs, List.cons.injEq] at hc
      exact ⟨⟨hT _ (.head _), ⟨ha, hb⟩, hc.1, cx.1, cy.1⟩,
        IH _ _ (fun T h => hT T (.tail _ h)) ta tb cx.2 cy.2 hc.2⟩
  obtain ⟨h, ca, cb⟩ := h
  cases T
  case FunctionType Ts U =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    simp [contains_function] at ca
  case TupleType Ts =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    simp only [contains_function] at ca cb
    simp only [canonD, Value.TupleV.injEq] at h
    simp only [PerF]
    exact ⟨xs, ys, rfl, rfl, hl _ _ _ (fun T hm => (perTy_rk_tuple hT T hm).1) hx hy ca cb h⟩
  case ADTType s tps =>
    simp only [PerF]
    by_cases hf : foI P (.ADTType s tps)
    · exact .inl (fo hf)
    · obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
      obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
      simp only [contains_function] at ca cb
      simp only [canonD, Value.ADTV.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      rw [hF] at hG; cases hG
      exact .inr ⟨hf, c, xs, ys, Fs, rfl, rfl, hF,
        hl _ _ _ (fun F hm => (perTy_rk_adt hT (perFo_false hf) hF F hm).1) hx hy ca cb h⟩
  case MapType K V =>
    simp only [PerF]
    by_cases hf : foI P (.MapType K V)
    · exact .inl (fo hf)
    · obtain ⟨hK, hV, -, hKc⟩ := perTy_rk_map hT (perFo_false hf)
      obtain ⟨k, t, xs, d, rfl, hx, hd, hk, ht⟩ := tcv_map ha
      obtain ⟨k', t', ys, e, rfl, hy, he, hk', ht'⟩ := tcv_map hb
      have ax : ∃ n, distinct_values O P n (map_keys xs) = .Ok true := by
        cases ha with
        | base h => simp [baseV] at h
        | map _ _ _ => exact Asked.out (p := Ask.admitted O P (.MapType K V) (.MapV k t xs d))
      have ay : ∃ n, distinct_values O P n (map_keys ys) = .Ok true := by
        cases hb with
        | base h => simp [baseV] at h
        | map _ _ _ => exact Asked.out (p := Ask.admitted O P (.MapType K V) (.MapV k' t' ys e))
      simp only [contains_function, Bool.or_eq_false_iff] at ca cb
      obtain ⟨h1, h2⟩ := canonD_map_iff.mp h
      have kx := keys_valTy hx
      have ky := keys_valTy hy
      exact .inr ⟨hf, hK, hKc, k, t, xs, d, k', t', ys, e, rfl, rfl, ⟨hV, ⟨hd, he⟩, h1, ca.2, cb.2⟩,
        ⟨⟨hk, hk'⟩, ht, ht'⟩, fun κ => relC_of_lookup (cmpTy_of_perTy hV) (perFo_key hK hKc)
          (cls_of_distinct hO hK (FoKeysB.keys hKc).mapK kx ax.choose_spec κ) (cls_of_distinct hO hK (FoKeysB.keys hKc).mapK ky ay.choose_spec κ) kx ky
          ⟨hV, ⟨tcva_lookupK _ hx hd, tcva_lookupK _ hy he⟩, h2 κ, lookupK_no_closure ca.1 ca.2,
            lookupK_no_closure cb.1 cb.2⟩⟩
  case SetType T =>
    simp only [PerF]
    by_cases hf : foI P (.SetType T)
    · exact .inl (fo hf)
    · obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set ha
      obtain ⟨t', ys, rfl, hy, -⟩ := tcv_set hb
      simp only [contains_function] at ca cb
      have hc : ∀ {l : List Value}, any_contains_function l = false → ∀ x ∈ l,
          contains_function x = false := fun h x hx => by
        cases hx' : contains_function x with
        | false => rfl
        | true => rw [any_contains_function_iff.mpr ⟨x, hx, hx'⟩] at h; cases h
      have hE := (perTy_rk_set hT (perFo_false hf)).1
      obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
      refine .inr ⟨hf, t, xs, t', ys, rfl, rfl, fun x hx' => ?_, fun y hy' => ?_⟩
      · obtain ⟨y, hy', h⟩ := h1 x hx'
        exact ⟨y, hy', hE, ⟨hx x hx', hy y hy'⟩, h.symm, hc ca x hx', hc cb y hy'⟩
      · obtain ⟨x, hx', h⟩ := h2 y hy'
        exact ⟨x, hx', hE, ⟨hx x hx', hy y hy'⟩, h, hc ca x hx', hc cb y hy'⟩
  all_goals
    simp only [PerF]
    simp only [perTy] at hT
    exact ⟨hT, (fo (perFo_foI hT)).2⟩

/-! ## The typed relation with a leaf relation alone -/

/-- `PerT` as the leaf relation, which alone relates closures. It asks that the semantics admits the
values that closures are applied to, and the closures that evaluation makes. -/
def perLeaf {O : Oracle} {P : Program} (S : FnSpec O P) : LeafRel :=
  { askLeaf (.admitted O P) P fun Ts U a b =>
      perTy P (.FunctionType Ts U) = true ∧ PerT S (.FunctionType Ts U) a b with syn := False }

theorem leafParts_per {S : FnSpec O P} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {r : Root} : leafParts (some (perLeaf S)) GT σ r =
      leafParts (some (askLeaf (.admitted O P) P (perLeaf S).rel)) GT σ r := by
  simp only [leafParts]
  congr 1
  · funext Γ ps b
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (perLeaf S) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ _) rfl⟩
  · funext Γ p
    exact decide_eq_decide.2 ⟨fun h _ hL => by cases hL; exact h (perLeaf S) rfl,
      fun h _ hL => by cases hL; exact h (askLeaf _ _ _) rfl⟩

theorem perLeaf_asks {S : FnSpec O P} {T : Ty} {v : Value} :
    leafAsks (some (perLeaf S)) T v ↔ TCV O P T v :=
  ⟨fun h => h _ rfl, fun h _ hL => by cases hL; exact h⟩

theorem perLeaf_env {S : FnSpec O P} {Γ : List (Id × Ty)} {vs : List Binding} :
    leafEnv (some (perLeaf S)) Γ vs ↔ CtxV O P Γ vs :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => perLeaf_asks

theorem perLeaf_asksL {S : FnSpec O P} {Ts : List Ty} {vs : List Value} :
    List.Forall₂ (leafAsks (some (perLeaf S))) Ts vs ↔ TCVL O P Ts vs := by
  exact Iff.trans ⟨fun h => h.imp fun _ _ => perLeaf_asks.1, fun h => h.imp fun _ _ => perLeaf_asks.2⟩
    tcvla_iff.symm

/-- Evaluation keeps the leaf relation: it gives values that the semantics admits. -/
theorem perLeaf_keeps [KeepsAdmitted O P] {S : FnSpec O P} (hO : O.SoundRest) (hM : CallMono O P) :
    LeafKeeps (· = O) P (perLeaf S) := by
  have h : LeafKeeps (· = O) P (askLeaf (.admitted O P) P (perLeaf S).rel) :=
    askLeaf_keeps fun _ h => by subst h; exact ⟨hO, hM, inferInstance⟩
  have hE : ∀ {Γ : List (Id × Ty)} {vs : List Binding}, leafEnv (some (perLeaf S)) Γ vs ↔
      leafEnv (some (askLeaf (.admitted O P) P (perLeaf S).rel)) Γ vs := perLeaf_env.trans leafEnv_ask.symm
  have h1 := @h.eval
  have h2 := @h.body
  have h3 := @h.clo
  have h4 := @h.call
  have h5 := @h.interp
  simp only [← leafParts_per, ← hE] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5, h.tys_call, h.tys_interp, h.adt⟩

/-- The typed relation with this leaf relation. -/
abbrev TRp {O : Oracle} {P : Program} (S : FnSpec O P) := TRq (· = O) P (some (perLeaf S))
/-- `TRp` position by position. -/
abbrev TRLp {O : Oracle} {P : Program} (S : FnSpec O P) := TRLq (· = O) P (some (perLeaf S))

theorem trlp_iff_of {Ts : List Ty} {xs : List Value}
    (h : ∀ T ∈ Ts, ∀ x ∈ xs, ∀ b, TcvB O P T x b → (TRp S T x b ↔ PerT S T x b)) :
    ∀ ys, TCVL O P Ts xs → TCVL O P Ts ys → (TRLp S Ts xs ys ↔ PerL S Ts xs ys) := by
  induction Ts generalizing xs with
  | nil =>
    intro ys hx hy
    cases hx; cases hy
    exact ⟨fun _ => by simp [PerL], fun _ => .nil⟩
  | cons T Ts ih =>
    intro ys hx hy
    cases hx with | cons hx1 hx2 =>
    cases hy with | cons hy1 hy2 =>
    rename_i x xs y ys
    have ih := ih (xs := xs) (fun T hT y hy => h T (.tail _ hT) y (.tail _ hy)) ys hx2 hy2
    have h := h T (.head _) x (.head _) y ⟨hx1, hy1⟩
    constructor
    · intro hl
      cases hl with | cons h1 h2 => exact ⟨h.1 h1, ih.1 h2⟩
    · intro hl
      simp only [PerL] at hl
      exact .cons (h.2 hl.1) (ih.2 hl.2)

/-- The semantics admits the values of the entries at `V`. -/
def ValsV (O : Oracle) (P : Program) (V : Ty) (xs : List MapEntry) : Prop :=
  ∀ e ∈ xs, TCV O P V (entryVal e)

theorem trm_relM {n : Nat} {K V : Ty} (hK : perFo P K = true)
    (ih : ∀ x y, sizeOf x < n → TcvB O P V x y → (TRp S V x y ↔ PerT S V x y)) :
    ∀ {xs ys : List MapEntry}, (∀ e ∈ xs, sizeOf (entryVal e) < n) → ValsV O P V xs → ValsV O P V ys →
    (TRMq (· = O) P (some (perLeaf S)) K V xs ys ↔ RelM P (PerT S) K V xs ys)
  | [], [], _, _, _ => ⟨fun _ => trivial, fun _ => .nil⟩
  | [], _ :: _, _, _, _ => ⟨(fun h => by cases h), (fun h => by simp [RelM] at h)⟩
  | .MapEntry _ _ :: _, [], _, _, _ => ⟨(fun h => by cases h), (fun h => by simp [RelM] at h)⟩
  | .MapEntry a c :: xs, .MapEntry b e :: ys, hs, vx, vy => by
    have hc := ih c e (hs _ (.head _)) ⟨vx _ (.head _), vy _ (.head _)⟩
    have ht := trm_relM (xs := xs) (ys := ys) hK ih (fun e he => hs e (.tail _ he))
      (fun e he => vx e (.tail _ he)) (fun e he => vy e (.tail _ he))
    constructor
    · intro h
      cases h with
      | cons h hv t => exact ⟨⟨hK, tr_valTy h, tr_valTy_r h, tr_fo h (perFo_fo hK) (perFo_keys hK)⟩, hc.1 hv, ht.1 t⟩
    · rintro ⟨hk, hv, t⟩
      exact .cons (.perm (perFo_fo hK) (perFo_keys hK) hk.2.1 hk.2.2.1 hk.2.2.2) (hc.2 hv) (ht.2 t)

theorem clsE_cons_if (κ : Int) (x : MapEntry) (es : List MapEntry) :
    clsE κ (x :: es) = if eqKey (entryKey x) = κ then x :: clsE κ es else clsE κ es := by
  simp only [clsE, List.filter_cons, decide_eq_true_eq]

theorem relM_cls {R : Ty → Value → Value → Prop} {K V : Ty} (κ : Int) :
    ∀ {xs ys : List MapEntry}, RelM P R K V xs ys → RelM P R K V (clsE κ xs) (clsE κ ys)
  | [], [], _ => trivial
  | .MapEntry a c :: xs, .MapEntry b e :: ys, ⟨hk, hv, t⟩ => by
    have he : eqKey b = eqKey a := by simp [eqKey, hk.2.2.2]
    have t' := relM_cls κ t
    rw [clsE_cons_if, clsE_cons_if]
    simp only [entryKey, he]
    by_cases h : eqKey a = κ
    · simp only [h, ite_true]; exact ⟨hk, hv, t'⟩
    · simp only [h, ite_false]; exact t'
  | [], _ :: _, h | _ :: _, [], h => by
    simp [RelM] at h

/-- The values of a list of entries related with itself position by position are related with
themselves. -/
theorem relM_self_mem {R : Ty → Value → Value → Prop} {K V : Ty} :
    ∀ {xs : List MapEntry}, RelM P R K V xs xs → ∀ e ∈ xs, R V (entryVal e) (entryVal e)
  | [], _, _, he => by cases he
  | .MapEntry _ _ :: _, ⟨_, hv, t⟩, _, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact hv
    · exact relM_self_mem t _ he

theorem relC_self_mem {R : Ty → Value → Value → Prop} {K V : Ty} {d d' : Value} {xs : List MapEntry}
    (h : RelC P R K V d d' xs xs) : ∀ e ∈ xs, R V (entryVal e) (entryVal e) := by
  rcases h with h | ⟨-, _, _, rfl, h, -⟩ | ⟨-, _, _, h, rfl, -⟩
  · exact relM_self_mem h
  · cases h
  · cases h

/-- A map related with itself, at a type of maps that isn't first-order, has its default and the
values of its entries related with themselves. -/
theorem perT_map_self {K V k t : Ty} {xs : List MapEntry} {d : Value}
    (hf : ¬ foI P (.MapType K V))
    (h : PerT S (.MapType K V) (.MapV k t xs d) (.MapV k t xs d)) :
    PerT S V d d ∧ ∀ e ∈ xs, PerT S V (entryVal e) (entryVal e) := by
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, ha, hb, hd, -, hc⟩ := (perT_map hf).1 h
  simp only [Value.MapV.injEq] at ha hb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
  exact ⟨hd, fun e he => relC_self_mem (hc (eqKey (entryKey e))) e (List.mem_filter.2 ⟨he, by simp⟩)⟩

/-- Admitted maps, at a type of maps that isn't first-order, of related defaults whose classes of keys are
related. -/
theorem perT_map_intro {K V k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (hf : ¬ foI P (.MapType K V))
    (hC : TcvB O P (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d'))
    (hp : perTy P (.MapType K V) = true) (hd : PerT S V d d') (hok : MapsOk K V k t k' t' xs ys)
    (hc : ∀ κ, RelC P (PerT S) K V d d' (clsE κ xs) (clsE κ ys)) :
    PerT S (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') :=
  (perT_map hf).2 ⟨hC, hp, (perTy_rk_map hp (perFo_false hf)).1, k, t, xs, d, k', t', ys, d', rfl, rfl, hd, hok, hc⟩

/-- Admitted sets, at a type of sets that isn't first-order, whose elements are related. -/
theorem perT_set_intro {T t t' : Ty} {xs ys : List Value}
    (hf : ¬ foI P (.SetType T))
    (hC : TcvB O P (.SetType T) (.SetV t xs) (.SetV t' ys)) (hp : perTy P (.SetType T) = true)
    (h : SetR (PerT S T) xs ys) : PerT S (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  (perT_set hf).2 ⟨hC, (perTy_rk_set hp (perFo_false hf)).1, t, xs, t', ys, rfl, rfl, h⟩

/-- Entries of the same keys, of values related position by position. -/
theorem relM_zipWith {K V : Ty} {ks : List Value} (hk : ∀ k ∈ ks, FoRel P K k k) :
    ∀ {as bs : List Value}, PerL S (ks.map fun _ => V) as bs →
      RelM P (PerT S) K V (List.zipWith .MapEntry ks as) (List.zipWith .MapEntry ks bs) := by
  induction ks with
  | nil => intro as bs h; cases as <;> cases bs <;> simp [PerL] at h ⊢; trivial
  | cons k ks ih =>
    intro as bs h
    cases as <;> cases bs <;> simp only [List.map_cons, PerL] at h
    exact ⟨hk k (.head _), h.1, ih (fun k h => hk k (.tail _ h)) h.2⟩

theorem trc_relC {n : Nat} {K V : Ty} (hK : perFo P K = true)
    (ih : ∀ x y, sizeOf x < n → TcvB O P V x y → (TRp S V x y ↔ PerT S V x y)) {d d' : Value}
    {xs ys : List MapEntry} (hs : ∀ e ∈ xs, sizeOf (entryVal e) < n) (hd : sizeOf d < n)
    (vx : ValsV O P V xs) (vy : ValsV O P V ys) (vd : TcvB O P V d d') :
    TRCq (· = O) P (some (perLeaf S)) K V d d' xs ys ↔ RelC P (PerT S) K V d d' xs ys := by
  constructor
  · intro h
    cases h with
    | same h => exact .inl ((trm_relM hK ih hs vx vy).1 h)
    | left hV hk h => exact .inr (.inl ⟨hV, _, _, rfl, rfl, hk, (ih _ _ (hs _ (.head _)) ⟨vx _ (.head _), vd.2⟩).1 h⟩)
    | right hV hk h => exact .inr (.inr ⟨hV, _, _, rfl, rfl, hk, (ih _ _ hd ⟨vd.1, vy _ (.head _)⟩).1 h⟩)
  · rintro (h | ⟨hV, k, v, rfl, rfl, hk, h⟩ | ⟨hV, k, v, rfl, rfl, hk, h⟩)
    · exact .same ((trm_relM hK ih hs vx vy).2 h)
    · exact .left hV hk ((ih _ _ (hs _ (.head _)) ⟨vx _ (.head _), vd.2⟩).2 h)
    · exact .right hV hk ((ih _ _ hd ⟨vd.1, vy _ (.head _)⟩).2 h)

theorem trq_iff_per_aux (hO : O.SoundRest) : ∀ (n : Nat) (T : Ty) (a b : Value), sizeOf a < n → perTy P T = true →
    TcvB O P T a b → (TRp S T a b ↔ PerT S T a b)
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, .FunctionType Ts U, f, g, _, hT, _ => by
    constructor
    · intro h
      cases h with
      | base h => simp [baseV] at h
      | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
      | sem h _ _ => exact h.2
      | perm hF | permK hF => simp [foTy] at hF
      | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
    · intro h
      have h' := perT_fn h
      exact .sem (hs := id) ⟨hT, h⟩ (tcv_closure (S.tcv h'.1)) (tcv_closure (S.tcv h'.2.1))
  | n + 1, .TupleType Ts, a, b, hn, hT, hC => by
    obtain ⟨xs, rfl, tx⟩ := tcv_tuple hC.1
    obtain ⟨ys, rfl, ty⟩ := tcv_tuple hC.2
    simp only [perTy, perTys_iff] at hT
    rw [perT_tuple]
    constructor
    · intro h
      obtain ⟨_, _, e1, e2, hl⟩ := tr_tuple_cases h
      cases e1; cases e2
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact ⟨xs, ys, rfl, rfl, (trlp_iff_of (fun T hm x hx b => trq_iff_per_aux hO n T x b
        (by have := List.sizeOf_lt_of_mem hx; omega) (hT T hm)) _ tx ty).1 hl⟩
    · rintro ⟨_, _, e1, e2, h⟩
      cases e1; cases e2
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact .tuple ((trlp_iff_of (fun T hm x hx b => trq_iff_per_aux hO n T x b
        (by have := List.sizeOf_lt_of_mem hx; omega) (hT T hm)) _ tx ty).2 h)
  | n + 1, .ADTType s tps, a, b, hn, hT, hC => by
    by_cases hf : foI P (.ADTType s tps)
    · rw [perT_foI_iff hf hT (fun _ h => by cases h)]
      exact ⟨fun t => ⟨hC, tr_fo t hf.1 hf.2⟩,
        fun t => .perm hf.1 hf.2 (tcv_valTy hC.1) (tcv_valTy hC.2) t.2⟩
    · obtain ⟨c1, as, F1, rfl, hF1, tx⟩ := tcv_adt hC.1
      obtain ⟨c2, bs, F2, rfl, hF2, ty⟩ := tcv_adt hC.2
      rw [perT_adt hf]
      constructor
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | perm hF hk => exact absurd ⟨hF, hk⟩ hf
        | permK hF hk => exact absurd ⟨hF, perTy_keyTy hT hF hk⟩ hf
        | @adt _ _ _ _ c t xs ys Fs hF h heq hta =>
          cases hta
          cases hF1.symm.trans hF
          cases hF2.symm.trans hF
          simp only [Value.ADTV.sizeOf_spec] at hn
          exact ⟨hT, _, _, _, _, rfl, rfl, hF, (trlp_iff_of (fun F hm x hx b =>
            trq_iff_per_aux hO n F x b (by have := List.sizeOf_lt_of_mem hx; omega)
              (perTy_rk_adt hT (perFo_false hf) hF F hm).1) _ tx ty).1 h⟩
      · rintro ⟨-, c, xs, ys, Fs, e1, e2, hF, h⟩
        cases e1; cases e2
        cases hF1.symm.trans hF
        cases hF2.symm.trans hF
        simp only [Value.ADTV.sizeOf_spec] at hn
        refine .adt hF ((trlp_iff_of (fun F hm x hx b =>
            trq_iff_per_aux hO n F x b (by have := List.sizeOf_lt_of_mem hx; omega)
              (perTy_rk_adt hT (perFo_false hf) hF F hm).1) _ tx ty).2 h) (fun hs => ?_) rfl
        rw [perTy_adt_noEq hT (perFo_false hf)] at hs; cases hs
  | n + 1, .MapType K V, a, b, hn, hT, hC => by
    by_cases hf : foI P (.MapType K V)
    · rw [perT_foI_iff hf hT (fun _ h => by cases h)]
      exact ⟨fun t => ⟨hC, tr_fo t hf.1 hf.2⟩,
        fun t => .perm hf.1 hf.2 (tcv_valTy hC.1) (tcv_valTy hC.2) t.2⟩
    · have hV := perTy_rk_map hT (perFo_false hf)
      obtain ⟨ka, ta, as, da, rfl, tx, tda, -⟩ := tcv_map hC.1
      obtain ⟨kb, tb, bs, db, rfl, ty, tdb, -⟩ := tcv_map hC.2
      have vx : ValsV O P V as := fun ⟨k, w⟩ he => (tx k w he).2
      have vy : ValsV O P V bs := fun ⟨k, w⟩ he => (ty k w he).2
      have vc : ∀ {xs : List MapEntry} (κ : Int), ValsV O P V xs → ValsV O P V (clsE κ xs) :=
        fun κ h e he => h e (List.mem_filter.1 he).1
      rw [perT_map hf]
      have ih : ∀ x y, sizeOf x < n → TcvB O P V x y → (TRp S V x y ↔ PerT S V x y) :=
        fun x y h => trq_iff_per_aux hO n V x y h hV.2.1
      have sz : ∀ {k t : Ty} {xs : List MapEntry} {d : Value}, sizeOf (Value.MapV k t xs d) < n + 1 →
          (∀ e ∈ xs, sizeOf (entryVal e) < n) ∧ sizeOf d < n := by
        intro k t xs d h
        simp only [Value.MapV.sizeOf_spec] at h
        refine ⟨fun e he => ?_, by omega⟩
        obtain ⟨k', v⟩ := e
        have := List.sizeOf_lt_of_mem he
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        simp only [entryVal]
        omega
      have szc : ∀ {xs : List MapEntry} (κ : Int), (∀ e ∈ xs, sizeOf (entryVal e) < n) →
          ∀ e ∈ clsE κ xs, sizeOf (entryVal e) < n :=
        fun κ h e he => h e (List.mem_filter.1 he).1
      constructor
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | perm hF hk => exact absurd ⟨hF, hk⟩ hf
        | permK hF hk => exact absurd ⟨hF, perTy_keyTy hT hF hk⟩ hf
        | @map _ _ _ _ k t xs ys d d' h hd hok =>
          obtain ⟨hs, hsd⟩ := sz hn
          exact ⟨hC, hT, hV.1, _, _, _, _, _, _, _, _, rfl, rfl, (ih _ _ hsd ⟨tda, tdb⟩).1 hd,
            ⟨⟨hok.1, hok.2.1⟩, hok.2.2, hok.2.2⟩, fun κ => .inl (relM_cls κ ((trm_relM (perFo_key hV.1 hV.2.2.2) ih hs vx vy).1 h))⟩
        | @mapS _ _ _ _ k t k' t' xs ys d d' hK _ _ h hd hok =>
          obtain ⟨hs, hsd⟩ := sz hn
          exact ⟨hC, hT, hK, _, _, _, _, _, _, _, _, rfl, rfl, (ih _ _ hsd ⟨tda, tdb⟩).1 hd, hok,
            fun κ => (trc_relC (perFo_key hK hV.2.2.2) ih (szc κ hs) hsd (vc κ vx) (vc κ vy) ⟨tda, tdb⟩).1 (h κ)⟩
      · rintro ⟨-, -, hK, k, t, xs, d, k', t', ys, d', e1, e2, hd, hok, hc⟩
        cases e1; cases e2
        obtain ⟨hs, hsd⟩ := sz hn
        exact .mapS hK (FoKeysB.keys hV.2.2.2).mapK (.inl (FoKeysB.keys hV.2.2.2).countless)
          (fun κ => (trc_relC (perFo_key hK hV.2.2.2) ih (szc κ hs) hsd (vc κ vx) (vc κ vy) ⟨tda, tdb⟩).2 (hc κ)) ((ih _ _ hsd ⟨tda, tdb⟩).2 hd) hok
  | n + 1, .SetType T, a, b, hn, hT, hC => by
    by_cases hf : foI P (.SetType T)
    · rw [perT_foI_iff hf hT (fun _ h => by cases h)]
      exact ⟨fun t => ⟨hC, tr_fo t hf.1 hf.2⟩,
        fun t => .perm hf.1 hf.2 (tcv_valTy hC.1) (tcv_valTy hC.2) t.2⟩
    · have hE := (perTy_rk_set hT (perFo_false hf)).1
      obtain ⟨ta, as, rfl, tx, oka⟩ := tcv_set hC.1
      obtain ⟨tb, bs, rfl, ty, okb⟩ := tcv_set hC.2
      rw [perT_set hf]
      simp only [Value.SetV.sizeOf_spec] at hn
      have ih : ∀ x ∈ as, ∀ y ∈ bs, (TRp S T x y ↔ PerT S T x y) := fun x hx y hy =>
        trq_iff_per_aux hO n T x y (by have := List.sizeOf_lt_of_mem hx; omega) hE ⟨tx x hx, ty y hy⟩
      constructor
      · intro h
        obtain ⟨_, _, _, _, e1, e2, hr, -⟩ := tr_setRel h
        cases e1; cases e2
        have key : ∀ x ∈ as, ∀ y ∈ bs, ERel (· = O) P (some (perLeaf S)) T x y → PerT S T x y :=
          fun x hx y hy h => h.2.2.elim (ih x hx y hy).1 (perT_of_ce hO hE ⟨tx x hx, ty y hy⟩)
        exact ⟨hC, hE, _, _, _, _, rfl, rfl,
          fun x hx => let ⟨y, hy, h⟩ := hr.1 x hx; ⟨y, hy, key x hx y hy h⟩,
          fun y hy => let ⟨x, hx, h⟩ := hr.2 y hy; ⟨x, hx, key x hx y hy h⟩⟩
      · rintro ⟨-, -, _, _, _, _, e1, e2, hr⟩
        cases e1; cases e2
        exact setRel_tr (cmpTy_of_perTy hE)
          ⟨fun x hx => let ⟨y, hy, h⟩ := hr.1 x hx; ⟨y, hy, erel_of_tr ((ih x hx y hy).2 h)⟩,
            fun y hy => let ⟨x, hx, h⟩ := hr.2 y hy; ⟨x, hx, erel_of_tr ((ih x hx y hy).2 h)⟩⟩ ⟨oka, okb⟩
  | n + 1, .IntegerType, _, _, _, h, hC | n + 1, .BooleanType, _, _, _, h, hC
  | n + 1, .UnitType, _, _, _, h, hC | n + 1, .CharType, _, _, _, h, hC
  | n + 1, .RealType, _, _, _, h, hC | n + 1, .StringType, _, _, _, h, hC
  | n + 1, .BVType _ _, _, _, _, h, hC | n + 1, .FPType _ _, _, _, _, h, hC
  | n + 1, .RoundingModeType, _, _, _, h, hC | n + 1, .TypeParameter _, _, _, _, h, hC
  | n + 1, .BagType _, _, _, _, h, hC
  | n + 1, .PropType, _, _, _, h, hC
  | n + 1, .PiType _ _, _, _, _, h, hC | n + 1, .SigmaType _ _, _, _, _, h, hC
  | n + 1, .RefinementType _ _ _, _, _, _, h, hC => by
    simp only [perTy] at h
    rw [perT_fo_iff h (fun _ h => by cases h)]
    exact ⟨fun t => ⟨hC, tr_fo t (perFo_fo h) (perFo_keys h)⟩,
      fun t => .perm (perFo_fo h) (perFo_keys h) (tcv_valTy hC.1) (tcv_valTy hC.2) t.2⟩

/-- At the types of `perTy`, the typed relation of admitted values is `PerT`. -/
theorem trq_iff_per (hO : O.SoundRest) (T : Ty) (hT : perTy P T = true) {a b : Value} (hC : TcvB O P T a b) :
    TRp S T a b ↔ PerT S T a b :=
  trq_iff_per_aux hO _ T a b (Nat.lt_succ_self _) hT hC

theorem trlp_of_per_mem : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T, ∀ x ∈ xs, ∀ y, PerT S T x y → TRp S T x y) → PerL S Ts xs ys → TRLp S Ts xs ys
  | [], [], [], _, _ => .nil
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
    simp [PerL] at h
  | T :: Ts, x :: xs, y :: ys, ih, h => by
    simp only [PerL] at h
    exact .cons (ih T x (.head _) y h.1) (trlp_of_per_mem (fun T x hx => ih T x (.tail _ hx)) h.2)

theorem trmp_of_relM {K V : Ty} : ∀ {xs ys : List MapEntry},
    (∀ e ∈ xs, ∀ y, PerT S V (entryVal e) y → TRp S V (entryVal e) y) →
      RelM P (PerT S) K V xs ys → TRMq (· = O) P (some (perLeaf S)) K V xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | .MapEntry _ _ :: _, [], _, h => h.elim
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ih, ⟨h1, h2, h3⟩ =>
    .cons (.perm (perFo_fo h1.1) (perFo_keys h1.1) h1.2.1 h1.2.2.1 h1.2.2.2) (ih _ (.head _) _ h2)
      (trmp_of_relM (fun e he => ih e (.tail _ he)) h3)

theorem trp_of_per_aux : ∀ (n : Nat) (T : Ty) (a b : Value), sizeOf a < n → PerT S T a b → TRp S T a b
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, T, a, b, hn, h => by
    have hT := h.1
    have hC := perT_tcvB h
    by_cases hf : foI P T
    · by_cases ht : ∃ Ts, T = .TupleType Ts
      · obtain ⟨Ts, rfl⟩ := ht
        obtain ⟨xs, ys, rfl, rfl, r⟩ := perT_tuple.1 h
        simp only [Value.TupleV.sizeOf_spec] at hn
        exact .tuple (trlp_of_per_mem (fun T x hx y => trp_of_per_aux n T x y
          (by have := List.sizeOf_lt_of_mem hx; omega)) r)
      · have h := perT_foI hf (fun Ts e => ht ⟨Ts, e⟩) h
        exact .perm hf.1 hf.2 (tcv_valTy h.1.1) (tcv_valTy h.1.2) h.2
    cases T
    case FunctionType Ts U =>
      have h' := perT_fn h
      exact .sem (hs := id) ⟨hT, h⟩ (tcv_closure (S.tcv h'.1)) (tcv_closure (S.tcv h'.2.1))
    case TupleType Ts =>
      obtain ⟨xs, ys, rfl, rfl, r⟩ := perT_tuple.1 h
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact .tuple (trlp_of_per_mem (fun T x hx y => trp_of_per_aux n T x y
        (by have := List.sizeOf_lt_of_mem hx; omega)) r)
    case ADTType s tps =>
      obtain ⟨-, c, xs, ys, Fs, rfl, rfl, hF, h⟩ := (perT_adt hf).1 h
      simp only [Value.ADTV.sizeOf_spec] at hn
      refine .adt hF (trlp_of_per_mem (fun T x hx y => trp_of_per_aux n T x y
        (by have := List.sizeOf_lt_of_mem hx; omega)) h) (fun hs => ?_) rfl
      rw [perTy_adt_noEq hT (perFo_false hf)] at hs; cases hs
    case MapType K V =>
      obtain ⟨-, -, hK, k, t, xs, d, k', t', ys, d', rfl, rfl, hd, hok, hc⟩ := (perT_map hf).1 h
      simp only [Value.MapV.sizeOf_spec] at hn
      have hx : ∀ e ∈ xs, ∀ y, PerT S V (entryVal e) y → TRp S V (entryVal e) y :=
        fun ⟨k, v⟩ he y => trp_of_per_aux n V v y (by
          have := List.sizeOf_lt_of_mem he
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          omega)
      have hdd := fun y => trp_of_per_aux n V d y (by omega)
      have hKc := FoKeysB.keys (perTy_rk_map hT (perFo_false hf)).2.2.2
      refine .mapS hK hKc.mapK (.inl hKc.countless) (fun κ => ?_) (hdd _ hd) hok
      have hx : ∀ e ∈ clsE κ xs, ∀ y, PerT S V (entryVal e) y → TRp S V (entryVal e) y :=
        fun e he => hx e (List.mem_filter.1 he).1
      rcases hc κ with h | ⟨hV, k, v, h1, h2, hk, h⟩ | ⟨hV, k, v, h1, h2, hk, h⟩
      · exact .same (trmp_of_relM hx h)
      · rw [h1] at hx ⊢; rw [h2]
        exact .left hV hk (hx _ (.head _) _ h)
      · rw [h1, h2]
        exact .right hV hk (hdd _ h)
    case SetType T =>
      obtain ⟨-, hE, t, xs, t', ys, rfl, rfl, r⟩ := (perT_set hf).1 h
      obtain ⟨_, _, e1, -, ok1⟩ := tcv_set hC.1
      obtain ⟨_, _, e2, -, ok2⟩ := tcv_set hC.2
      cases e1; cases e2
      simp only [Value.SetV.sizeOf_spec] at hn
      have ih : ∀ x ∈ xs, ∀ y, PerT S T x y → TRp S T x y := fun x hx y =>
        trp_of_per_aux n T x y (by have := List.sizeOf_lt_of_mem hx; omega)
      exact setRel_tr (cmpTy_of_perTy hE)
        ⟨fun x hx => let ⟨y, hy, h⟩ := r.1 x hx; ⟨y, hy, erel_of_tr (ih x hx y h)⟩,
          fun y hy => let ⟨x, hx, h⟩ := r.2 y hy; ⟨x, hx, erel_of_tr (ih x hx y h)⟩⟩ ⟨ok1, ok2⟩
    all_goals simp only [perTy, perFo_false hf, Bool.false_eq_true] at hT

/-- Values that `PerT` relates are related by the typed relation. -/
theorem trp_of_per {T : Ty} {a b : Value} (h : PerT S T a b) : TRp S T a b :=
  trp_of_per_aux _ T a b (Nat.lt_succ_self _) h

theorem trlq_iff_per (hO : O.SoundRest) {Ts : List Ty} (hT : perTys P Ts = true) {xs ys : List Value} (hx : TCVL O P Ts xs)
    (hy : TCVL O P Ts ys) : TRLp S Ts xs ys ↔ PerL S Ts xs ys :=
  trlp_iff_of (fun T hm _ _ _ h => trq_iff_per hO T (perTys_iff.1 hT T hm) h) ys hx hy

theorem trlp_of_per {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : TRLp S Ts xs ys :=
  trlp_of_per_mem (fun _ _ _ _ => trp_of_per) h

theorem mem2_symm {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 bs as ys xs := by
  have sw : ∀ {as bs : List Value} {x y : Value}, (x, y) ∈ as.zip bs → (y, x) ∈ bs.zip as := by
    intro as
    induction as with
    | nil => intro bs x y h; simp at h
    | cons a as ih =>
      intro bs x y h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
        exact h.imp And.symm ih
  exact ⟨fun y hy => (h.2 y hy).imp fun x hx => ⟨hx.1, hx.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
    fun x hx => (h.1 x hx).imp fun y hy => ⟨hy.1, hy.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩⟩

mutual
theorem trp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some (perLeaf S) → TRq Ws P l T b a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlp_symm h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlp_symm h e) (heq) hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hs) .., e => by cases e; exact hs.elim
  | _, _, _, _, _, .sem (hs := hs) h ha hb, e => by
    cases e; exact .sem (hs := hs) ⟨h.1, perT_symm _ _ _ h.2⟩ hb ha
  | _, _, _, _, _, .prop (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .any (hs := hs), e => by cases e; exact hs.2.elim
  | _, _, _, _, _, .clo (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .set h hok, e => .set (trep_symm h e) hok.symm
  | _, _, _, _, _, .bag (hsd := hs) h, e => .bag (hsd := hs) (trbp_symm h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmp_symm h e) (trp_symm hd e) ⟨hok.2.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK hKc hcov h hd hok, e =>
    .mapS hK hKc (hcov.imp id fun h κ => (h κ).symm) (fun κ => trcp_symm (h κ) e) (trp_symm hd e) ⟨hok.1.symm, hok.2.symm⟩
  | _, _, _, _, _, .setS hT hx hy h hm hok, e =>
    .setS hT hy hx (trep_symm h e) (mem2_symm hm) hok.symm
  | _, _, _, _, _, .refine h, e => .refine (trp_symm h e)
  | _, _, _, _, _, .perm hT hk ha hb h, _ => .perm hT hk hb ha h.symm
  | _, _, _, _, _, .permK hT hk ha hb h, _ => .permK hT hk hb ha h.symm

theorem trlp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    l = some (perLeaf S) → TRLq Ws P l Ts ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trlp_symm t e)

theorem trep_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    l = some (perLeaf S) → TREq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trep_symm t e)

theorem trbp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    l = some (perLeaf S) → TRBq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trbp_symm t e)

theorem trmp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    l = some (perLeaf S) → TRMq Ws P l K V ys xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trp_symm h e) (trp_symm hv e) (trmp_symm t e)

theorem trcp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some (perLeaf S) → TRCq Ws P l K V d' d ys xs
  | _, _, _, _, _, _, _, _, .same h, e => .same (trmp_symm h e)
  | _, _, _, _, _, _, _, _, .left hV hk h, e => .right hV hk (trp_symm h e)
  | _, _, _, _, _, _, _, _, .right hV hk h, e => .left hV hk (trp_symm h e)
end

/-- Environments related by `TRp`. -/
abbrev TEnvp {O : Oracle} {P : Program} (S : FnSpec O P) := TEnvq (· = O) P (some (perLeaf S))

theorem tenvp_symm {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvp S Γ vs1 vs2) :
    TEnvp S Γ vs2 vs1 := by
  refine ⟨fun x T a hx ha hs => ?_, fun x T a a' hx ha ha' => trp_symm (h.2.1 x T a' a hx ha' ha) rfl,
    fun x T hx hs => ?_⟩
  · rw [h.2.2 x T hx hs] at ha; cases ha
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a, h1⟩ | h1
    · exact absurd hs (h.1 x T a hx h1)
    · exact h1

/-- Values that the relation relates are of type-checked closures. -/
theorem trp_tcv {T : Ty} {a b : Value} (h : TRp S T a b) : TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun Ts U b c h => by
    have h := perT_fn h.2
    exact ⟨(S.tcv h.1).weak, (S.tcv h.2.1).weak⟩, id⟩

/-! ## Parts of two kinds -/

/-- What is of both `Q` and `Q'`, and what `tcE` doesn't type if it is of one. -/
def Parts.and (Q Q' : Parts) : Parts where
  call g := Q.call g && Q'.call g
  ctor c := Q.ctor c && Q'.ctor c
  lam Γ ps b := Q.lam Γ ps b && Q'.lam Γ ps b
  prop := Q.prop && Q'.prop
  asm Γ p := Q.asm Γ p && Q'.asm Γ p
  unint := Q.unint || Q'.unint

/-- An expression of the parts `Q` and of the parts `Q'` is of both. -/
theorem partsOk_and {Q Q' : Parts} {tc : List (Id × Ty) → Expr → Option Ty} : ∀ (s : Nat) (e : Expr),
    sizeOf e < s → ∀ Γ, partsOk Q tc Γ e = true → partsOk Q' tc Γ e = true →
      partsOk (Q.and Q') tc Γ e = true
  | 0, _, h, _ => by omega
  | s + 1, e, hs, Γ => by
    have ih : ∀ a : Expr, sizeOf a < s → ∀ Γ, partsOk Q tc Γ a = true → partsOk Q' tc Γ a = true →
        partsOk (Q.and Q') tc Γ a = true := partsOk_and s
    have ihL : ∀ es : List Expr, sizeOf es < s → ∀ Γ, partsOkL Q tc Γ es = true →
        partsOkL Q' tc Γ es = true → partsOkL (Q.and Q') tc Γ es = true := fun es hs Γ h h' =>
      partsOkL_iff.2 fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) Γ
        (partsOkL_iff.1 h a ha) (partsOkL_iff.1 h' a ha)
    have ihE : ∀ es : List ExprPair, sizeOf es < s → ∀ Γ, partsOkE Q tc Γ es = true →
        partsOkE Q' tc Γ es = true → partsOkE (Q.and Q') tc Γ es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Γ h1 h2
        obtain ⟨c, d⟩ := a
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        simp only [partsOkE, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨⟨ih c (by omega) Γ h1.1.1 h2.1.1, ih d (by omega) Γ h1.1.2 h2.1.2⟩,
          h (by omega) Γ h1.2 h2.2⟩
    intro h1 h2
    cases e
    case Let y v b =>
      simp only [Expr.Let.sizeOf_spec] at hs
      simp only [partsOk, Bool.and_eq_true] at h1 h2 ⊢
      refine ⟨ih v (by omega) Γ h1.1 h2.1, ?_⟩
      have h1 := h1.2
      have h2 := h2.2
      split at h1
      · rename_i hU
        simp only [hU] at h2 ⊢
        exact ih b (by omega) _ h1 h2
      · rename_i hU
        simp only [hU, Bool.or_eq_true, Parts.and] at h1 h2 ⊢
        rcases h1 with h1 | h1
        · exact .inl (.inl h1)
        rcases h2 with h2 | h2
        · exact .inl (.inr h2)
        exact .inr (ih b (by omega) _ h1 h2)
    all_goals first
      | rfl
      | (simp only [partsOk, Parts.and, Bool.and_eq_true, Bool.or_eq_true] at h1 h2 ⊢
         simp only [h1, h2, true_or, and_self]; done)
      | (simp at hs
         simp only [partsOk, Bool.and_eq_true] at h1 h2 ⊢
         and_intros <;> first
           | exact ih _ (by omega) _ (by simp only [h1]) (by simp only [h2])
           | exact ihL _ (by omega) _ (by simp only [h1]) (by simp only [h2])
           | exact ihE _ (by omega) _ (by simp only [h1]) (by simp only [h2])
           | simp only [Parts.and, h1, h2, Bool.and_self, Bool.or_self])

/-! ## Evaluation keeps the relation -/

/-- The instances `GT` of functions of the program are consistent with it (`FnsOk`), and all of `GT` are among
the instances `GT'`, which are consistent with it: `GT'` may have others for the interpretations of the
uninterpreted functions of `GT`. -/
structure InstsIn (P : Program) (GT GT' : List (Callee × List Ty × List Ty × Ty)) : Prop where
  fns : FnsOk P GT
  ok : GTOk P GT'
  sub : ∀ q ∈ GT, q ∈ GT'
  agree : InstAgree GT GT'

theorem InstsIn.gt {GT GT' : List (Callee × List Ty × List Ty × Ty)} (h : InstsIn P GT GT') : GTSub P GT :=
  ⟨GT', h.ok, h.agree⟩

theorem GTOk.inOk {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT) : InstsIn P GT GT :=
  ⟨h.fns, h, fun _ h => h, instAgree_refl GT⟩

/-- The parts of the evaluations of each level, at each instance `σ` of the type parameters. The
functions that a level calls have bodies of the level. The lambdas of a level take and give values of
types of `perTy` and have bodies of the level below, which the level `0` hasn't; their closures are
admitted, and have values where functions are total. -/
structure Levels {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty))
    (Q : Nat → List (Id × Ty) → Parts) : Prop where
  prop : ∀ k σ, (Q k σ).prop = false
  asm : ∀ k σ Γ p, (Q k σ).asm Γ p = false
  ctor : ∀ k σ c g, (Q k σ).ctor c = true → ctorInv P c = some g → (Q k σ).call g = true
  call : ∀ k σ g, (Q k σ).call g = true → ∀ q ∈ GT, q.1 = .DefinedFun g → ∀ {nm : Id} {tparams ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    partsOk (Q k (tparams.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1))
      (ids.zip q.2.2.1) body = true
  /-- the interpretations of the uninterpreted functions that are called keep the relation -/
  interp : ∀ k σ f, (Q k σ).call f = true → ∀ {tps Ts : List Ty} {U : Ty},
    findInterp GT f tps = some (Ts, U) → perTys P (erase_all Ts) = true ∧
      ∀ (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}, PerL S (erase_all Ts) xs ys →
        erase_all (O.resolve_all tenv tps0) = tps →
        ER (PerT S (erase U)) (callInterp O P true n f tps0 tenv xs) (fun m => callInterp O P true m f tps0 tenv ys)
  lam0 : ∀ σ Γ ps b, (Q 0 σ).lam Γ ps b = false
  lam : ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true ∧
      partsOk (Q k σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true
  /-- the closures that the semantics admits, at a type of the relation, are ones that it relates -/
  adm : ∀ {Ts : List Ty} {U : Ty} {v : Value}, perTy P (.FunctionType Ts U) = true →
    erase (.FunctionType Ts U) = .FunctionType Ts U → TCV O P (.FunctionType Ts U) v →
      S.adm (.FunctionType Ts U) v
  term : ∀ k σ Γ ps b U, S.tot (.FunctionType (lamTys σ ps) (erase U)) → (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', (σ = [] → tys = []) → TyAgree σ tys → TEnvp S Γ vs vs' → CtxV O P Γ vs ∧ CtxV O P Γ vs' →
    TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs)) →
    CtxBound Γ vs (.Lambda ps b) → ∀ xs ys, PerL S (lamTys σ ps) xs ys →
      ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r

/-- The semantics admits the closures that the evaluation of `e`, of the type bindings `tys` and in
environments of values that it admits, makes: `e` is, or is in, the body of a closure or a function
that the evaluation has come to. -/
def AdmitsAt {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (tys : List TypeBinding) (vs1 vs2 : List Binding) (e : Expr) : Prop :=
  ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
    partsOk (leafParts (some (perLeaf S)) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true

/-- Where the closures of all environments are admitted, those of `e` are. -/
theorem admitsAt_of_lams {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs1 vs2 : List Binding} {e : Expr}
    (h : LamsOk (.admitted O P) P GT σ Γ e) (hT : TysInv (.admitted O P) P σ tys) :
    AdmitsAt S GT σ Γ tys vs1 vs2 e :=
  ⟨⟨[], tys, vs1, vs2⟩, ⟨rfl, rooted_self, rooted_self⟩, by rw [leafParts_per]; exact lamsOk_parts h _ hT⟩

/-- What is asked of a function value of `TCVA A`: at its type, or at the type of opaque closures. -/
theorem tcva_fn_cloAsk {A : Ask} {Ts : List Ty} {U : Ty} {v : Value} (h : TCVA A P (.FunctionType Ts U) v) :
    CloAsk A Ts U v := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact Asked.out

/-- Evaluation with the fuel `n` keeps the relation for expressions of the parts `Q`. -/
def PerEval {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Callee × List Ty × List Ty × Ty))
    (Q : List (Id × Ty) → Parts) (n : Int) : Prop :=
  ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvp S Γ vs1 vs2 →
    CtxV O P Γ vs1 ∧ CtxV O P Γ vs2 → AdmitsAt S GT σ Γ tys vs1 vs2 e →
    (σ = [] → tys = []) → TyAgree σ tys → (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ER (TRp S (erase T)) (eval O P true n (.Env tys vs1) e)
      (fun m => eval O P true m (.Env tys vs2) e)

/-- A function is called without type bindings where the types of its type parameters are none. -/
theorem bind_types_none {tparams : List Id} {θ tps0 : List Ty} {tenv : List TypeBinding}
    (h : tparams.zip θ = []) (hθ : erase_all θ = erase_all (Intended.resolveA tenv tps0)) :
    bind_types tparams tps0 tenv = [] := by
  cases tparams with
  | nil => simp [bind_types]
  | cons x tparams =>
    cases θ with
    | cons => simp at h
    | nil =>
      have hl := congrArg List.length hθ
      cases tps0 with
      | nil => simp [bind_types]
      | cons T tps0 => simp [erase_all, Intended.resolveA] at hl

/-- The closures of a lambda in related environments, applied to related arguments, have related
results, given that the evaluation of its body keeps the relation. -/
theorem per_apply_clo [KeepsAdmitted O P] (hO : O.SoundRest) (hM : CallMono O P) {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (hGT : InstsIn P GT GT')
    {Q : List (Id × Ty) → Parts} (hB : ∀ n, PerEval S GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U)
    (hU' : perTy P (erase U) = true)
    (hQ : partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (h0 : σ = [] → tys = []) (hag : TyAgree σ tys) {vs1 vs2 : List Binding}
    (hE : TEnvp S Γ vs1 vs2) (hV : CtxV O P Γ vs1 ∧ CtxV O P Γ vs2)
    (a1 : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs1)))
    (a2 : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs2)))
    (b1 : CtxBound Γ vs1 (.Lambda ps b)) (b2 : CtxBound Γ vs2 (.Lambda ps b)) {xs ys : List Value}
    (hxy : PerL S (lamTys σ ps) xs ys) {n : Int} {r : Value}
    (hr : apply O P true n (.ClosureV ps b (.Env tys vs1)) xs = .Ok r) :
    ∃ m s, apply O P true m (.ClosureV ps b (.Env tys vs2)) ys = .Ok s ∧
      PerT S (erase U) r s := by
  have hx := perL_tcvl hxy
  have hy := perL_tcvl_right hxy
  have tr := tcva_apply (fun _ => tcva_eval_at hO hM _) a1 hx hr
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    have eT : erase_all (lamTys σ ps) = lamTys σ ps := by rw [lamTys, erase_all_erase_all]
    obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE (by rw [eT]; exact trlp_of_per hxy) hbs
    have hlen : (param_ids ps).length = (lamTys σ ps).length := by
      simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
    have hAt : AdmitsAt S GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) tys (append_env bs vs1)
        (append_env bs' vs2) b :=
      ⟨⟨Γ, tys, vs1, vs2⟩, ⟨rfl, .bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs, .bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs'⟩, by
        rw [leafParts_per]
        exact lamsAt_parts.1 ⟨(EvalLams.apply hGT.ok (tcE_mono hGT.agree _ _ _ hU) b1 hV.1 hag (tcva_fn_cloAsk a1)).down hGT.agree,
          (EvalLams.apply hGT.ok (tcE_mono hGT.agree _ _ _ hU) b2 hV.2 hag (tcva_fn_cloAsk a2)).down hGT.agree⟩⟩
    obtain ⟨N, r', hrr, hN⟩ := hB _ σ _ _ _ _ _ _ hU hE'
      ⟨ctxV_bind hV.1 (by rw [eT]; exact hx) hbs, ctxV_bind hV.2 (by rw [eT]; exact hy) hbs'⟩ hAt h0 hag
      ⟨.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]),
        .bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])⟩ hQ r hr
    have hs : apply O P true (max (N + 1) 1) (.ClosureV ps b (.Env tys vs2)) ys = .Ok r' := by
      rw [apply, dite_eq_right (by omega), hbs']
      exact hN _ (by omega)
    exact ⟨_, r', hs, (trq_iff_per hO _ hU'
      ⟨tr, tcva_apply (fun _ => tcva_eval_at hO hM _) a2 hy hs⟩).1 hrr⟩
  · cases hr
  · cases hr

section
variable (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P)
  {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hGT : InstsIn P GT GT')
  {Q : Nat → List (Id × Ty) → Parts} (hQ : Levels S GT Q)

include hO hA in
/-- Applications keep the relation. -/
theorem per_app {n : Int} {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value}
    (hf : TRp S (.FunctionType Ts U) f g) (hx : TRLp S Ts xs ys) (tx : TCVL O P Ts xs)
    (ty : TCVL O P Ts ys) :
    ER (TRp S U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hf with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
  | perm hF | permK hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
  | sem h _ _ =>
    obtain ⟨hT, h⟩ := h
    simp only [perTy, Bool.and_eq_true] at hT
    have h := perT_fn h
    obtain ⟨m, s, hs, hrs⟩ := (h.2.2 xs ys ((trlq_iff_per hO hT.1 tx ty).1 hx)).2.1 n r hr
    exact ⟨m, s, trp_of_per hrs, fun m' hm => hA m m' hm _ _ _ hs⟩

variable [KeepsAdmitted O P]
include hO hM hA hGT hQ

/-- Evaluation of an expression of the parts of a level, with any fuel, keeps the relation. -/
theorem per_eval : ∀ (k : Nat) (n : Int), PerEval S GT (Q k) n := by
  intro k
  have hLam : ∀ {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
      {tys : List TypeBinding} {vs1 vs2 : List Binding}, (Q k σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      TEnvp S Γ vs1 vs2 → CtxV O P Γ vs1 ∧ CtxV O P Γ vs2 → (σ = [] → tys = []) → TyAgree σ tys → CtxBound Γ vs1 (.Lambda ps b) →
      CtxBound Γ vs2 (.Lambda ps b) →
      TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs1)) →
      TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs2)) →
      TRp S (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs1))
        (.ClosureV ps b (.Env tys vs2)) := by
    intro σ Γ ps b U tys vs1 vs2 hq hU hE hV h0 hag b1 b2 t1 t2
    cases k with
    | zero => rw [hQ.lam0] at hq; cases hq
    | succ k =>
      obtain ⟨hTs, hU', hb⟩ := hQ.lam k σ Γ ps b U hq hU
      have hFT : perTy P (.FunctionType (lamTys σ ps) (erase U)) = true := by
        simp only [perTy, hTs, hU', Bool.and_self]
      refine .sem (hs := id) ⟨hFT, ?_⟩ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
      have he : erase (.FunctionType (lamTys σ ps) (erase U)) = .FunctionType (lamTys σ ps) (erase U) := by
        simp only [lamTys, erase, erase_all_erase_all, erase_erase]
      have a1 := hQ.adm hFT he t1
      have a2 := hQ.adm hFT he t2
      refine perT_fn_intro hFT a1 a2 fun xs ys hxy =>
        ⟨fun ht => hQ.term k σ Γ ps b U ht hq hU tys vs1 vs2 h0 hag hE hV t1 b1 xs ys hxy,
          fun n r hr => per_apply_clo hO hM hGT (per_eval k) hU hU' hb h0 hag hE hV (S.tcv a1) (S.tcv a2)
            b1 b2 hxy hr,
          fun m s hs => ?_⟩
      obtain ⟨n, r, hr, h⟩ := per_apply_clo hO hM hGT (per_eval k) hU hU' hb h0 hag (tenvp_symm hE)
        hV.symm (S.tcv a2) (S.tcv a1) b2 b1 (perL_symm hxy) hs
      exact ⟨n, r, hr, perT_symm _ _ _ h⟩
  have step : ∀ n : Int, (0 < n → PerEval S GT (Q k) (n - 1)) → PerEval S GT (Q k) n := by
    intro n ih σ Γ e T tys vs1 vs2 hok hE hV hL h0 hag hB hq
    obtain ⟨rt, hrt, hL⟩ := hL
    have keeps := perLeaf_keeps (S := S) hO hM
    -- the closures that are admitted are the same with the instances `GT'`
    have down : ∀ {σ Γ : List (Id × Ty)} {e : Expr} {rt : Root},
        partsOk (leafParts (some (perLeaf S)) GT' σ rt) (tcE (pCs P) (pSs P) GT' σ) Γ e = true →
          partsOk (leafParts (some (perLeaf S)) GT σ rt) (tcE (pCs P) (pSs P) GT σ) Γ e = true := fun h => by
      rw [leafParts_per] at h ⊢
      have h := lamsAt_parts.2 h
      exact lamsAt_parts.1 ⟨h.1.down hGT.agree, h.2.down hGT.agree⟩
    have up : ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {rt : Root}, tcE (pCs P) (pSs P) GT σ Γ e = some T →
        partsOk (leafParts (some (perLeaf S)) GT σ rt) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
          partsOk (leafParts (some (perLeaf S)) GT' σ rt) (tcE (pCs P) (pSs P) GT' σ) Γ e = true := fun hT h => by
      rw [leafParts_per] at h ⊢
      have h := lamsAt_parts.2 h
      exact lamsAt_parts.1 ⟨h.1.up hGT.agree hT, h.2.up hGT.agree hT⟩
    exact tr_step_s (Q := (Q k σ).and (leafParts (some (perLeaf S)) GT σ rt))
      (I := fun tys' Γ' ws1 ws2 => rt.tys = tys' ∧ Rooted rt.ctx rt.vs1 Γ' ws1 ∧ Rooted rt.ctx rt.vs2 Γ' ws2)
      hO hM
      { app := fun hf hx tx ty => per_app hO hA hf hx (perLeaf_asksL.1 tx) (perLeaf_asksL.1 ty)
        call := fun hg hf tps0 tenv _ _ hxy hx hy hag' hs => tr_call_body hGT.fns tps0 tenv
          (fun hn q hm he h2 _ _ _ _ _ _ hl _ _ hok hE hag hB hG =>
            ih hn _ _ _ _ _ _ _ hok hE ⟨perLeaf_env.1 hG.1, perLeaf_env.1 hG.2⟩
              ⟨⟨[], _, _, _⟩, ⟨rfl, rooted_self, rooted_self⟩,
                down (keeps.call hGT.ok q (hGT.sub q hm) he hl tps0 tenv ((hs.out _ rfl).trans h2.symm) _ rfl)⟩
              (fun h => bind_types_none h (h2.trans (hs.out _ rfl).symm)) hag (hB.out _ rfl) (hQ.call k σ _ (Bool.and_eq_true_iff.1 hg).1 q hm he hl)) hf hxy hx hy hag'
        interp := fun hg hf tps0 tenv _ _ hxy hx hy htps => by
          obtain ⟨h1, h⟩ := hQ.interp k σ _ (Bool.and_eq_true_iff.1 hg).1 hf
          have hxy := (trlq_iff_per hO h1 (perLeaf_asksL.1 hx) (perLeaf_asksL.1 hy)).1 hxy
          exact fun r hr =>
            let ⟨N, s, hrs, hs⟩ := h n tps0 tenv hxy htps r hr
            ⟨N, s, trp_of_per hrs, hs⟩
        ctor := fun h h' => Bool.and_eq_true_iff.2 ⟨hQ.ctor k σ _ _ (Bool.and_eq_true_iff.1 h).1 h', rfl⟩
        lam := fun h ⟨_, _, ⟨ht, r1, r2⟩, hw⟩ hU hE h1 h2 hag _ hB => by
          have h0 := hrt.1.symm.trans ht ▸ h0
          obtain ⟨hq, hl⟩ := Bool.and_eq_true_iff.1 h
          rw [leafParts_per] at hl
          obtain ⟨l1, l2⟩ := leafParts_lam.1 hl _ rfl
          obtain ⟨b1, b2⟩ := hB.out _ rfl
          have h1 := perLeaf_env.1 h1
          have h2 := perLeaf_env.1 h2
          subst ht
          have a1 := l1.at .lam hU hag b1 h1 (r1.at fun x hx => (hw x hx).1)
          have a2 := l2.at .lam hU hag b2 h2 (r2.at fun x hx => (hw x hx).2)
          have : Asked _ := ⟨a1⟩
          have : Asked _ := ⟨a2⟩
          exact hLam hq hU hE ⟨h1, h2⟩ h0 hag b1 b2 (.clo GT' hGT.ok σ _ (tcE_mono hGT.agree _ _ _ hU) b1 h1 hag)
            (.clo GT' hGT.ok σ _ (tcE_mono hGT.agree _ _ _ hU) b2 h2 hag)
        prop := fun h => by simp only [Parts.and, hQ.prop, Bool.false_and, Bool.false_eq_true] at h
        keeps := fun _ h => by cases h; exact keeps
        near := ⟨⟨O.answer, rfl⟩, ⟨O.answer, rfl⟩⟩
        asm := fun h => by simp only [Parts.and, hQ.asm, Bool.false_and, Bool.false_eq_true] at h
        asks := fun hok hq' hI hor hG hB' hag htys hv => perLeaf_asks.2 <| keeps.eval (hor.elim (·.2) (·.2)) hGT.ok
          (tcE_mono hGT.agree _ _ _ hok) (up hok
          (partsOk_of_lams_asms (fun _ => rfl) (fun _ => rfl) rfl rfl _ _ (Nat.lt_succ_self _) _
            (fun _ _ _ hm => (Bool.and_eq_true_iff.1 (partsOk_lam hm hq')).2) fun _ p hp => by
              rcases partsOk_asm hp hq' with h | ⟨_, _, _, h, hb⟩
              · exact (Bool.and_eq_true_iff.1 h).2
              · refine leafParts_asm.2 fun L hL => ?_
                cases hL
                exact (leafParts_lam.1 (Bool.and_eq_true_iff.1 h).2 _ rfl).1.asms _ p (.lam hb))) hI.1
          (hor.imp (fun h => h.1 ▸ hI.2.1) fun h => h.1 ▸ hI.2.2) hG (hB'.out _ rfl) hag (htys _ rfl) hv
        icons := fun y U a a' h => ⟨h.1, h.2.1.cons y U a, h.2.2.cons y U a'⟩ }
      (eqResp_all hO hM n) ⟨GT', hGT.ok, hGT.agree⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE (perLeaf_env.2 hV.1)
      (perLeaf_env.2 hV.2) hag (fun _ h => by cases h; trivial) ⟨fun _ _ => hB⟩
      (partsOk_and _ e (Nat.lt_succ_self _) Γ hq hL) hrt
  have key : ∀ (N : Nat) (n : Int), n.toNat ≤ N → PerEval S GT (Q k) n := by
    intro N
    induction N with
    | zero => exact fun n hn => step n fun h => absurd h (by omega)
    | succ N ih => exact fun n hn => step n fun _ => ih (n - 1) (by omega)
  exact fun n => key _ n (Nat.le_refl _)

end

end Inox.Joined
