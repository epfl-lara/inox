/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
public import Inox.Quotient.Judge
import all Inox.Semantics

@[expose] public section


/-!
# A check that decides the types of `J`

`infer` computes a type that `J` gives to an expression, if it finds one (`infer_sound`). It reads
what it needs of the program and of the rules in a table (`Table`), whose entries hold of these
(`Table.Sound`).

A constructor whose arguments satisfy its law builds a representation, and one of plain values
builds a plain value: `infer` looks for the former where a representation is wanted, as in the
arguments of a constructor of a quotient or of a function, and for the latter elsewhere. The
types that it gives are the comparable ones, `ST.sh`, wherever these are possible, so that it
compares types as they are written.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-! ## Equality of types -/

mutual
/-- Equality of shapes. -/
def Shape.same : Shape → Shape → Bool
  | .base k, .base l => k == l
  | .tuple ss, .tuple ts => Shape.sameL ss ts
  | .set s, .set t | .bag s, .bag t => Shape.same s t
  | .map a s u, .map b t v => tyBeq a b && Shape.same s t && Shape.same u v
  | .adt s θ, .adt t η => s == t && tysBeq θ η
  | _, _ => false
def Shape.sameL : List Shape → List Shape → Bool
  | [], [] => true
  | s :: ss, t :: ts => Shape.same s t && Shape.sameL ss ts
  | _, _ => false
end

mutual
theorem Shape.same_eq : ∀ {s t : Shape}, Shape.same s t = true → s = t
  | .base k, t, h => by cases t <;> simp [Shape.same] at h; rw [h]
  | .tuple ss, t, h => by
    cases t <;> simp only [Shape.same, Bool.false_eq_true] at h; rw [Shape.sameL_eq h]
  | .set s, t, h | .bag s, t, h => by
    cases t <;> simp only [Shape.same, Bool.false_eq_true] at h; rw [Shape.same_eq h]
  | .map a s u, t, h => by
    cases t <;> simp only [Shape.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [tyBeq_eq _ _ h.1.1, Shape.same_eq h.1.2, Shape.same_eq h.2]
  | .adt s θ, t, h => by
    cases t <;> simp only [Shape.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tysBeq_eq _ _ h.2]
theorem Shape.sameL_eq : ∀ {ss ts : List Shape}, Shape.sameL ss ts = true → ss = ts
  | [], ts, h => by cases ts <;> simp [Shape.sameL] at h; rfl
  | s :: ss, ts, h => by
    cases ts <;> simp only [Shape.sameL, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Shape.same_eq h.1, Shape.sameL_eq h.2]
end

mutual
/-- Equality of the types of the check. -/
def ST.same : ST → ST → Bool
  | .sh S, .sh S' => S.same S'
  | .tup Ts, .tup Us => ST.sameL Ts Us
  | .adt s θ, .adt t η | .raw s θ, .raw t η | .rep s θ, .rep t η => s == t && tysBeq θ η
  | .map K V, .map K' V' => K.same K' && ST.same V V'
  | .fn Ts U, .fn Ts' U' => ST.sameL Ts Ts' && ST.same U U'
  | .prop, .prop => true
  | .both T U, .both T' U' => ST.same T T' && ST.same U U'
  | _, _ => false
def ST.sameL : List ST → List ST → Bool
  | [], [] => true
  | T :: Ts, U :: Us => ST.same T U && ST.sameL Ts Us
  | _, _ => false
end

mutual
theorem ST.same_eq : ∀ {T U : ST}, ST.same T U = true → T = U
  | .sh S, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true] at h; rw [Shape.same_eq h]
  | .tup Ts, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true] at h; rw [ST.sameL_eq h]
  | .adt s θ, U, h | .raw s θ, U, h | .rep s θ, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tysBeq_eq _ _ h.2]
  | .map K V, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Shape.same_eq h.1, ST.same_eq h.2]
  | .fn Ts V, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [ST.sameL_eq h.1, ST.same_eq h.2]
  | .prop, U, h => by cases U <;> simp only [ST.same, Bool.false_eq_true] at h; rfl
  | .both T V, U, h => by
    cases U <;> simp only [ST.same, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [ST.same_eq h.1, ST.same_eq h.2]
theorem ST.sameL_eq : ∀ {Ts Us : List ST}, ST.sameL Ts Us = true → Ts = Us
  | [], Us, h => by cases Us <;> simp [ST.sameL] at h; rfl
  | T :: Ts, Us, h => by
    cases Us <;> simp only [ST.sameL, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [ST.same_eq h.1, ST.sameL_eq h.2]
end

/-! ## The variables that an expression captures -/

mutual
/-- The free variables of `e` are of `ok`. -/
def freeIn (ok : Id → Bool) : Expr → Bool
  | .Variable x => ok x
  | .Let y a b => freeIn ok a && freeIn (fun x => x == y || ok x) b
  | .Lambda ps b | .Forall ps b =>
    freeInP ok ps && freeIn (fun x => mem_id x (param_ids ps) || ok x) b
  | .Assume a b | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .StringConcat a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b
  | .FPMax a b | .FPMin a b | .FPRound a b | .Sqrt a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .PropAssume a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    freeIn ok a && freeIn ok b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
  | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c =>
    freeIn ok a && freeIn ok b && freeIn ok c
  | .FPFMA a b c d => freeIn ok a && freeIn ok b && freeIn ok c && freeIn ok d
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .StringLength a | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a | .FPUMinus a
  | .FPAbs a | .FPToReal a | .FPFromBinary _ _ a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a | .PropNot a =>
    freeIn ok a
  | .Application f es => freeIn ok f && freeInL ok es
  | .FunctionInvocation _ ts es | .ADT _ ts es | .UninterpretedCall _ ts es =>
    freeInA ok ts && freeInL ok es
  | .Tuple es | .And es | .Or es | .PropAnd es | .PropOr es => freeInL ok es
  | .FiniteSet es t => freeInL ok es && freeInT ok t
  | .FiniteBag ps t => freeInE ok ps && freeInT ok t
  | .FiniteMap ps a t u => freeInE ok ps && freeIn ok a && freeInT ok t && freeInT ok u
  | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => true
def freeInL (ok : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => freeIn ok e && freeInL ok es
def freeInE (ok : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => freeIn ok a && freeIn ok b && freeInE ok ps
def freeInT (ok : Id → Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => true
  | .TupleType ts | .ADTType _ ts => freeInA ok ts
  | .SetType t | .BagType t => freeInT ok t
  | .MapType t u => freeInT ok t && freeInT ok u
  | .FunctionType ts u => freeInA ok ts && freeInT ok u
  | .RefinementType y t p => freeInT ok t && freeIn (fun x => x == y || ok x) p
  | .PiType ps t | .SigmaType ps t =>
    freeInP ok ps && freeInT (fun x => mem_id x (param_ids ps) || ok x) t
def freeInA (ok : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => freeInT ok t && freeInA ok ts
def freeInP (ok : Id → Bool) : List Param → Bool
  | [] => true
  | .Param y t :: ps => freeInT ok t && freeInP (fun x => x == y || ok x) ps
end

mutual
theorem freeIn_ok {ok : Id → Bool} {x : Id} : ∀ {e : Expr}, freeIn ok e = true →
    occurs_free x e = true → ok x = true := by
  intro e h hx
  cases e <;> simp only [freeIn, occurs_free, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true] at h hx
  case Variable => exact hx ▸ h
  case Let =>
    rcases hx with hx | ⟨hn, hx⟩
    · exact freeIn_ok h.1 hx
    · simpa [hn] using freeIn_ok h.2 hx
  case Lambda | Forall =>
    rcases hx with hx | ⟨hn, hx⟩
    · exact freeInP_ok h.1 hx
    · simpa [hn] using freeIn_ok h.2 hx
  all_goals first
    | exact freeIn_ok h hx
    | exact freeInL_ok h hx
    | exact hx.elim (freeIn_ok h.1) (freeIn_ok h.2)
    | exact hx.elim (freeIn_ok h.1) (freeInL_ok h.2)
    | exact hx.elim (freeInA_ok h.1) (freeInL_ok h.2)
    | exact hx.elim (freeInL_ok h.1) (freeInT_ok h.2)
    | exact hx.elim (freeInE_ok h.1) (freeInT_ok h.2)
    | exact hx.elim (freeIn_ok h.1.1) fun hx => hx.elim (freeIn_ok h.1.2) (freeIn_ok h.2)
    | exact hx.elim (freeIn_ok h.1.1.1) fun hx => hx.elim (freeIn_ok h.1.1.2) fun hx =>
        hx.elim (freeIn_ok h.1.2) (freeIn_ok h.2)
    | exact hx.elim (freeInE_ok h.1.1.1) fun hx => hx.elim (freeIn_ok h.1.1.2) fun hx =>
        hx.elim (freeInT_ok h.1.2) (freeInT_ok h.2)
theorem freeInL_ok {ok : Id → Bool} {x : Id} : ∀ {es : List Expr}, freeInL ok es = true →
    occurs_free_exprs x es = true → ok x = true
  | [], _, hx => by simp [occurs_free_exprs] at hx
  | e :: es, h, hx => by
    simp only [freeInL, occurs_free_exprs, Bool.and_eq_true, Bool.or_eq_true] at h hx
    exact hx.elim (freeIn_ok h.1) (freeInL_ok h.2)
theorem freeInE_ok {ok : Id → Bool} {x : Id} : ∀ {es : List ExprPair}, freeInE ok es = true →
    occurs_free_entries x es = true → ok x = true
  | [], _, hx => by simp [occurs_free_entries] at hx
  | .ExprPair a b :: es, h, hx => by
    simp only [freeInE, occurs_free_entries, Bool.and_eq_true, Bool.or_eq_true] at h hx
    exact hx.elim (fun hx => hx.elim (freeIn_ok h.1.1) (freeIn_ok h.1.2)) (freeInE_ok h.2)
theorem freeInT_ok {ok : Id → Bool} {x : Id} : ∀ {t : Ty}, freeInT ok t = true →
    occurs_free_type x t = true → ok x = true := by
  intro t h hx
  cases t <;> simp only [freeInT, occurs_free_type, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.false_eq_true] at h hx
  case RefinementType =>
    rcases hx with hx | ⟨hn, hx⟩
    · exact freeInT_ok h.1 hx
    · simpa [hn] using freeIn_ok h.2 hx
  case «PiType» | SigmaType =>
    rcases hx with hx | ⟨hn, hx⟩
    · exact freeInP_ok h.1 hx
    · simpa [hn] using freeInT_ok h.2 hx
  all_goals first
    | exact freeInA_ok h hx
    | exact freeInT_ok h hx
    | exact hx.elim (freeInT_ok h.1) (freeInT_ok h.2)
    | exact hx.elim (freeInA_ok h.1) (freeInT_ok h.2)
theorem freeInA_ok {ok : Id → Bool} {x : Id} : ∀ {ts : List Ty}, freeInA ok ts = true →
    occurs_free_types x ts = true → ok x = true
  | [], _, hx => by simp [occurs_free_types] at hx
  | t :: ts, h, hx => by
    simp only [freeInA, occurs_free_types, Bool.and_eq_true, Bool.or_eq_true] at h hx
    exact hx.elim (freeInT_ok h.1) (freeInA_ok h.2)
theorem freeInP_ok {ok : Id → Bool} {x : Id} : ∀ {ps : List Param}, freeInP ok ps = true →
    occurs_free_params x ps = true → ok x = true
  | [], _, hx => by simp [occurs_free_params] at hx
  | .Param y t :: ps, h, hx => by
    simp only [freeInP, occurs_free_params, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h hx
    rcases hx with hx | ⟨hn, hx⟩
    · exact freeInT_ok h.1 hx
    · simpa [hn] using freeInP_ok h.2 hx
end

/-- The type is one of representations. -/
def ST.isRep : ST → Bool
  | .rep _ _ => true
  | _ => false

/-! ## The table -/

/-- What the check reads of the program and of the rules, in one type environment: the resolved
type arguments (`tg`), the type of the parameters of closures and of the elements of collections
(`ty`), the sort of a constructor and the equivalence of its sort (`csort`, `ceq`), the types of
its fields (`ft`), the sorts whose values are compared (`cmp`), the types of fields (`field`), the
representations of quotients (`rep`) and the functions that read them (`read`), the types of
functions (`sig`) and of uninterpreted functions (`int`), the constructors that satisfy a law
(`claw`), those that values are built with (`con`), the plain types of representations (`rept`), the invariants that take values of a type
(`inv`), and the types of quantified variables, of extensional equality and of captured variables
(`bnd`, `ext`, `cap`), and a type of the expressions that match a template that satisfies a law
(`exp`), and whether nothing applies a function value (`opq`). -/
structure Table where
  tg : List Ty → List Ty
  ty : Ty → ST
  csort : Id → Option Id
  ceq : Id → Option Id
  ft : Id → List Ty → Option (List ST)
  cmp : Id → List Ty → Bool
  field : Id → List Ty → Id → Option ST
  rep : Id → Option (Id × Id)
  read : Id → Option Id
  sig : Id → List Ty → List (List ST × ST)
  con : Id → List Ty → Bool
  int : Id → List Ty → Option (List ST × ST)
  claw : Id → List Ty → Option (Id × List ST)
  rept : Id → List Ty → ST → Bool
  inv : Id → List Ty → ST → Bool
  bnd : List (Id × ST) → List Param → Option (List ST)
  ext : ST → Bool
  cap : ST → Bool
  exp : List (Id × ST) → Expr → Option ST := fun _ _ => none
  opq : Bool := false

/-- The entries of the table hold of the program and of the rules. -/
structure Table.Sound (K : Table) (D : Rules) (O : Oracle) (P : Program)
    (tys : List TypeBinding) : Prop where
  tg : ∀ tps, tag O tys tps = K.tg tps
  csort : ∀ {c s}, K.csort c = some s → ctorSort P c = some s
  ceq : ∀ {c s}, K.csort c = some s → sort_equality P c = K.ceq c
  ft : ∀ {c θ Ts}, K.ft c θ = some Ts → D.FT c θ = some Ts
  cmp : ∀ {s θ}, K.cmp s θ = true → CmpSort D P s θ
  field : ∀ {s θ sel T}, K.field s θ sel = some T → ∀ c k fs Ts U, ctorSort P c = some s →
    lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) → D.FT c θ = some Ts →
      fieldT fs Ts sel = some U → U = T
  rep : ∀ {s sel g}, K.rep s = some (sel, g) → RepSel P s sel g
  read : ∀ {f sel}, K.read f = some sel → readFn P f = some sel
  sig : ∀ {f tps Ts U}, (Ts, U) ∈ K.sig f tps → SigAt D P tys f tps Ts U
  con : ∀ {c θ}, K.con c θ = true → D.Con c θ
  int : ∀ {f θ Ts U}, K.int f θ = some (Ts, U) → D.Int f θ Ts U
  claw : ∀ {c θ g Ts}, K.claw c θ = some (g, Ts) → D.CLaw c θ g Ts
  rept : ∀ {g θ T}, K.rept g θ T = true → D.RepT g θ T
  inv : ∀ {c tps T}, K.inv c tps T = true → InvOk D P tys c tps T
  bnd : ∀ {Γ ps Ts}, K.bnd Γ ps = some Ts → D.Bnd tys Γ ps Ts
  ext : ∀ {T}, K.ext T = true → D.Ext T
  cap : ∀ {T}, K.cap T = true → D.Cap T
  exp : ∀ {Γ e T}, K.exp Γ e = some T → J D O P tys Γ e T
  opq : K.opq = false → ¬ D.Opaque

/-! ## The types of results -/

/-- The shape of a comparable type. -/
def shOf : Option ST → Option Shape
  | some (.sh S) => some S
  | _ => none

/-- The kind of a scalar. -/
def baseOf : Option ST → Option Kind
  | some (.sh (.base k)) => some k
  | _ => none

/-- The shape of the elements of a set. -/
def setOf : Option ST → Option Shape
  | some (.sh (.set S)) => some S
  | _ => none

/-- The shape of the elements of a bag. -/
def bagOf : Option ST → Option Shape
  | some (.sh (.bag S)) => some S
  | _ => none

/-- The types of the keys and the values of a map. -/
def mapOf : Option ST → Option (Shape × ST)
  | some (.map K V) => some (K, V)
  | some (.sh (.map kt K W)) => if tyBeq kt (keyTy K) then some (K, .sh W) else none
  | _ => none

/-- The types of the components of a tuple. -/
def tupOf : Option ST → Option (List ST)
  | some (.tup Ts) => some Ts
  | some (.sh (.tuple Ss)) => some (Ss.map .sh)
  | _ => none

/-- The shapes of comparable types. -/
def shapes : List ST → Option (List Shape)
  | [] => some []
  | .sh S :: Ts => (shapes Ts).map (S :: ·)
  | _ :: _ => none

theorem shapes_eq : ∀ {Ts : List ST} {Ss : List Shape}, shapes Ts = some Ss → Ts = Ss.map .sh
  | [], _, h => by cases h; rfl
  | .sh S :: Ts, _, h => by
    simp only [shapes, Option.map_eq_some_iff] at h
    obtain ⟨Ss, h, rfl⟩ := h
    rw [shapes_eq h]; rfl
  | .tup _ :: _, _, h | .adt _ _ :: _, _, h | .map _ _ :: _, _, h | .fn _ _ :: _, _, h
  | .prop :: _, _, h | .rep _ _ :: _, _, h | .raw _ _ :: _, _, h | .both _ _ :: _, _, h => by
    simp [shapes] at h

/-- The type of a tuple. -/
def mkTup (Ts : List ST) : ST :=
  match shapes Ts with
  | some Ss => .sh (.tuple Ss)
  | none => .tup Ts

/-- The type of a map. -/
def mkMap (K : Shape) : ST → ST
  | .sh W => .sh (.map (keyTy K) K W)
  | V => .map K V

def op1T (f : Kind → Kind) (a : Option ST) : Option ST := (baseOf a).map fun k => .sh (.base (f k))

def op2T (f : Kind → Kind → Kind) (a b : Option ST) : Option ST :=
  match baseOf a, baseOf b with
  | some k, some l => some (.sh (.base (f k l)))
  | _, _ => none

def op3T (f : Kind → Kind → Kind → Kind) (a b c : Option ST) : Option ST :=
  match baseOf a, baseOf b, baseOf c with
  | some k, some l, some m => some (.sh (.base (f k l m)))
  | _, _, _ => none

/-- The type has the one that is asked. -/
def isT (U : ST) : Option ST → Bool
  | some T => T.same U
  | none => false

/-- A type of the expressions that hold or fail. -/
def isTruthy : Option ST → Bool
  | some (.sh (.base .bool)) | some .prop => true
  | _ => false

/-- A set of `S` from the types of two operands, which `f` reads. -/
def bothT (f : Option ST → Option Shape) (r : Shape → ST) (a b : Option ST) : Option ST :=
  match f a, f b with
  | some S, some S' => if S.same S' then some (r S) else none
  | _, _ => none

def isErr : Expr → Bool
  | .Error => true
  | _ => false

section
variable (K : Table)

/-- An expression of the type `T` has the type `U`. -/
def coe (T : ST) : ST → Bool
  | .rep g θ => T.same (.rep g θ) || K.rept g θ T
  | U => T.same U

/-- `coe` of the types of two lists. -/
def coeL : List ST → List ST → Bool
  | [], [] => true
  | T :: Ts, U :: Us => coe K T U && coeL Ts Us
  | _, _ => false

/-- The type of the values of a sort without an equivalence. -/
def mkAdt (s : Id) (θ : List Ty) : ST := if K.cmp s θ then .sh (.adt s θ) else .adt s θ

/-- The sort without an equivalence of a type, at its type arguments. -/
def adtOf : Option ST → Option (Id × List Ty)
  | some (.adt s θ) | some (.raw s θ) => some (s, θ)
  | some (.sh (.adt s θ)) => if K.cmp s θ then some (s, θ) else none
  | _ => none

/-- The representation of a quotient that is read from a value of the type `T`. -/
def repOf : Option ST → Id → Option ST
  | some (.sh (.adt s θ)), sel =>
    match K.rep s with
    | some (sel', g) => if sel = sel' then some (.rep g θ) else none
    | none => none
  | _, _ => none

/-- The free variables of `e` can be captured. -/
def caps (Γ : List (Id × ST)) (e : Expr) : Bool :=
  freeIn (fun x => match look Γ x with | some T => K.cap T | none => false) e

/-- The result of the first type of a function that takes arguments of the types `Ts`. -/
def resOf (Ts : List ST) : List (List ST × ST) → Option ST
  | [] => none
  | (Us, U) :: r => if coeL K Ts Us then some U else resOf Ts r

/-- `resOf`, for arguments whose types may be absent. -/
def callT (sigs : List (List ST × ST)) : Option (List ST) → Option ST
  | some Ts => resOf K Ts sigs
  | none => none

/-- The type of a proposition whose variables can be captured. -/
def propT (Γ : List (Id × ST)) (e : Expr) (b : Bool) : Option ST :=
  if b && caps K Γ e then some .prop else none

/-- The type of the value of a quotient that holds a representation of the type `a`. -/
def absT (c : Id) (tps : List Ty) (s g : Id) : Option (List ST) → Option ST
  | some [T] =>
    if coe K T (.rep g (K.tg tps)) && K.inv c tps (.sh (.adt s (K.tg tps))) then
      some (.sh (.adt s (K.tg tps))) else none
  | _ => none

/-- The representation that a constructor with a law builds. -/
def lawT (c : Id) (tps : List Ty) : Option (List ST) → Option ST
  | some Ts =>
    match K.claw c (K.tg tps) with
    | some (g, Us) =>
      if coeL K Ts Us && K.inv c tps (.rep g (K.tg tps)) then some (.rep g (K.tg tps)) else none
    | none => none
  | none => none

/-- The value of a sort without an equivalence that a constructor builds. -/
def adtT (c : Id) (tps : List Ty) (s : Id) : Option (List ST) → Option ST
  | some Ts =>
    match K.ft c (K.tg tps) with
    | some Us =>
      if coeL K Ts Us && K.inv c tps (.raw s (K.tg tps)) then
        some (mkAdt K s (K.tg tps)) else none
    | none => none
  | none => none

mutual
/-- A type of an expression, which is of a representation where `w` asks for one and it can be. -/
def infer (Γ : List (Id × ST)) (w : Bool) (e : Expr) : Option ST :=
  match K.exp Γ e with
  | some T => some T
  | none => match e with
  | .Variable x => look Γ x
  | .Error => none
  | .IntegerLiteral _ => some (.sh (.base .int))
  | .BooleanLiteral _ => some (.sh (.base .bool))
  | .UnitLiteral => some (.sh (.base .unit))
  | .CharLiteral c => if 0 ≤ c ∧ c < 65536 then some (.sh (.base .char)) else none
  | .FractionLiteral _ _ => some (.sh (.base .real))
  | .StringLiteral _ => some (.sh (.base .str))
  | .BVLiteral s w x => if 0 ≤ x ∧ x < pow2 w then some (.sh (.base (.bv s w))) else none
  | .FPLiteral e s _ => some (.sh (.base (.fp e s)))
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some (.sh (.base .rm))
  | .Not a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a =>
    op1T (fun _ => .bool) (infer Γ false a)
  | .StringLength a | .BVToInt a => op1T (fun _ => .int) (infer Γ false a)
  | .BVNot a | .FPUMinus a | .FPAbs a => op1T (fun k => k) (infer Γ false a)
  | .BVUnsignedToSigned a => op1T (.sign true) (infer Γ false a)
  | .BVSignedToUnsigned a => op1T (.sign false) (infer Γ false a)
  | .FPToReal a => op1T (fun _ => .real) (infer Γ false a)
  | .UMinus a => op1T (fun k => k) (infer Γ false a)
  | .BVNarrowingCast a w | .BVWideningCast a w => op1T (.resize w) (infer Γ false a)
  | .IntToBV w s a => op1T (fun _ => .bv s w) (infer Γ false a)
  | .FPFromBinary e s a => op1T (fun _ => .fp e s) (infer Γ false a)
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .FPEquals a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b =>
    op2T (fun _ _ => .bool) (infer Γ false a) (infer Γ false b)
  | .StringConcat a b => op2T (fun _ _ => .str) (infer Γ false a) (infer Γ false b)
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .FPMax a b | .FPMin a b =>
    op2T (fun k _ => k) (infer Γ false a) (infer Γ false b)
  | .FPRound a b | .Sqrt a b => op2T (fun _ l => l) (infer Γ false a) (infer Γ false b)
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    op2T (fun k _ => k) (infer Γ false a) (infer Γ false b)
  | .FPCast e s a b => op2T (fun _ _ => .fp e s) (infer Γ false a) (infer Γ false b)
  | .FPToBV w s a b => op2T (fun _ _ => .bv s w) (infer Γ false a) (infer Γ false b)
  | .SubString a b c =>
    op3T (fun _ _ _ => .str) (infer Γ false a) (infer Γ false b) (infer Γ false c)
  | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c =>
    op3T (fun _ l _ => l) (infer Γ false a) (infer Γ false b) (infer Γ false c)
  | .FPFMA r a b c =>
    match baseOf (infer Γ false r) with
    | some _ => op3T (fun k _ _ => k) (infer Γ false a) (infer Γ false b) (infer Γ false c)
    | none => none
  | .Let x a b =>
    match infer Γ true a with
    | some T => infer ((x, T) :: Γ) w b
    | none => none
  | .IfExpr c a b =>
    if isT .bool (infer Γ false c) then
      if isErr a then infer Γ w b
      else if isErr b then infer Γ w a
      else match infer Γ w a with
        | some T => if isT T (infer Γ w b) then some T else none
        | none => none
    else none
  | .Assume p b => if isT .bool (infer Γ false p) then infer Γ w b else none
  | .And es | .Or es => if allT Γ (isT .bool) es then some .bool else none
  | .Implies a b =>
    if isT .bool (infer Γ false a) && isT .bool (infer Γ false b) then some .bool else none
  | .Equals a b => bothT shOf (fun _ => .bool) (infer Γ false a) (infer Γ false b)
  | .Tuple es => (inferL Γ false es).map mkTup
  | .TupleSelect t i =>
    match tupOf (infer Γ false t) with
    | some Ts => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | none => none
  | .ADT c tps es =>
    match K.csort c with
    | none => none
    | some s =>
      match K.ceq c with
      | some g => absT K c tps s g (inferL Γ true es)
      | none =>
        match w, lawT K c tps (inferL Γ true es) with
        | true, some T => some T
        | _, _ => adtT K c tps s (inferL Γ false es)
  | .IsConstructor e _ => (adtOf K (infer Γ false e)).map fun _ => .bool
  | .ADTSelector e sel =>
    match repOf K (infer Γ false e) sel with
    | some T => some T
    | none =>
      match adtOf K (infer Γ false e) with
      | some (s, θ) => K.field s θ sel
      | none => none
  | .Lambda ps b =>
    if caps K Γ (.Lambda ps b) then
      (infer ((param_ids ps).zip ((param_types ps).map K.ty) ++ Γ) false b).map
        (.fn ((param_types ps).map K.ty))
    else none
  | .Application f es =>
    if K.opq then none else
    match infer Γ false f with
    | some (.fn Ts U) => callT K [(Ts, U)] (inferL Γ true es)
    | _ => none
  | .FunctionInvocation f tps es =>
    match K.read f with
    | some sel =>
      match inferL Γ false es with
      | some [T] => repOf K (some T) sel
      | _ => none
    | none =>
      match callT K (K.sig f tps) (inferL Γ true es) with
      | some T => some T
      | none => callT K (K.sig f tps) (inferL Γ false es)
  | .UninterpretedCall f tps es =>
    match K.int f (K.tg tps) with
    | some s => callT K [s] (inferL Γ true es)
    | none => none
  | .FiniteSet es t =>
    match K.ty t with
    | .sh S => if allT Γ (isT (.sh S)) es && (K.tg [t]).all (fun u => (shapeT u).same S) then some (.sh (.set S)) else none
    | _ => none
  | .SetAdd a b =>
    match setOf (infer Γ false a) with
    | some S => if isT (.sh S) (infer Γ false b) then some (.sh (.set S)) else none
    | none => none
  | .ElementOfSet a b =>
    match setOf (infer Γ false b) with
    | some S => if isT (.sh S) (infer Γ false a) then some .bool else none
    | none => none
  | .SubsetOf a b => bothT setOf (fun _ => .bool) (infer Γ false a) (infer Γ false b)
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b =>
    bothT setOf (fun S => .sh (.set S)) (infer Γ false a) (infer Γ false b)
  | .FiniteBag es t =>
    match K.ty t with
    | .sh S => if allP Γ (.sh S) .int es then some (.sh (.bag S)) else none
    | _ => none
  | .BagAdd a b =>
    match bagOf (infer Γ false a) with
    | some S => if isT (.sh S) (infer Γ false b) then some (.sh (.bag S)) else none
    | none => none
  | .MultiplicityInBag a b =>
    match bagOf (infer Γ false b) with
    | some S => if isT (.sh S) (infer Γ false a) then some .int else none
    | none => none
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b =>
    bothT bagOf (fun S => .sh (.bag S)) (infer Γ false a) (infer Γ false b)
  | .FiniteMap es d t _ =>
    match K.ty t, infer Γ false d with
    | .sh S, some V => if allP Γ (.sh S) V es && (K.tg [t]).all (keyOkS S) then some (mkMap S V) else none
    | _, _ => none
  | .MapApply a b =>
    match mapOf (infer Γ false a) with
    | some (S, V) => if isT (.sh S) (infer Γ false b) then some V else none
    | none => none
  | .MapUpdated a b c =>
    match mapOf (infer Γ false a) with
    | some (S, V) =>
      if isT (.sh S) (infer Γ false b) && isT V (infer Γ false c) then some (mkMap S V) else none
    | none => none
  | .MapMerge a b c =>
    match mapOf (infer Γ false b), mapOf (infer Γ false c) with
    | some (S, V), some (S', V') =>
      if isT (.sh (.set S)) (infer Γ false a) && S.same S' && V.same V' then some (mkMap S V)
      else none
    | _, _ => none
  | .PropAnd es => propT K Γ (.PropAnd es) (allT Γ isTruthy es)
  | .PropOr es => propT K Γ (.PropOr es) (allT Γ isTruthy es)
  | .PropImplies a b =>
    propT K Γ (.PropImplies a b) (isTruthy (infer Γ false a) && isTruthy (infer Γ false b))
  | .PropNot a => propT K Γ (.PropNot a) (isTruthy (infer Γ false a))
  | .PropEquals a b =>
    propT K Γ (.PropEquals a b) (isTruthy (infer Γ false a) && isTruthy (infer Γ false b))
  | .PropIf c a b =>
    propT K Γ (.PropIf c a b)
      (isTruthy (infer Γ false c) && isTruthy (infer Γ false a) && isTruthy (infer Γ false b))
  | .ExtEquals a b =>
    match infer Γ false a with
    | some T => propT K Γ (.ExtEquals a b) (K.ext T && isT T (infer Γ false b))
    | none => none
  | .Forall ps b =>
    match K.bnd Γ ps with
    | some Ts => propT K Γ (.Forall ps b)
        (Ts.length == ps.length && isTruthy (infer ((param_ids ps).zip Ts ++ Γ) false b))
    | none => none
  | .PropAssume p b => if isTruthy (infer Γ false p) then infer Γ w b else none
  | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => none
/-- The types of expressions. -/
def inferL (Γ : List (Id × ST)) (w : Bool) : List Expr → Option (List ST)
  | [] => some []
  | e :: es =>
    match infer Γ w e, inferL Γ w es with
    | some T, some Ts => some (T :: Ts)
    | _, _ => none
/-- The types of expressions satisfy `p`. -/
def allT (Γ : List (Id × ST)) (p : Option ST → Bool) : List Expr → Bool
  | [] => true
  | e :: es => p (infer Γ false e) && allT Γ p es
/-- The keys and the values of entries have the types `T` and `U`. -/
def allP (Γ : List (Id × ST)) (T U : ST) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es =>
    isT T (infer Γ false a) && isT U (infer Γ false b) && allP Γ T U es
end

end

/-! ## Soundness -/

section
variable {K : Table} {D : Rules} {O : Oracle} {P : Program} {tys : List TypeBinding}
  {Γ : List (Id × ST)}

local notation "Jt" => J D O P tys

theorem isT_eq {U : ST} {r : Option ST} (h : isT U r = true) : r = some U := by
  cases r with
  | none => cases h
  | some T => rw [ST.same_eq h]

theorem baseOf_eq {r : Option ST} {k : Kind} (h : baseOf r = some k) : r = some (.sh (.base k)) := by
  unfold baseOf at h; split at h <;> cases h; rfl
theorem shOf_eq {r : Option ST} {S : Shape} (h : shOf r = some S) : r = some (.sh S) := by
  unfold shOf at h; split at h <;> cases h; rfl
theorem setOf_eq {r : Option ST} {S : Shape} (h : setOf r = some S) : r = some (.sh (.set S)) := by
  unfold setOf at h; split at h <;> cases h; rfl
theorem bagOf_eq {r : Option ST} {S : Shape} (h : bagOf r = some S) : r = some (.sh (.bag S)) := by
  unfold bagOf at h; split at h <;> cases h; rfl

theorem truthy_of {r : Option ST} (h : isTruthy r = true) : ∃ T, r = some T ∧ T.Truthy := by
  unfold isTruthy at h; split at h
  · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr rfl⟩
  · cases h

section
variable {e a b c : Expr} {ra rb rc : Option ST} {T : ST}

theorem mapOf_sound (ha : ∀ {T}, ra = some T → Jt Γ a T) {S : Shape} {V : ST}
    (h : mapOf ra = some (S, V)) : Jt Γ a (.map S V) := by
  unfold mapOf at h; split at h
  · cases h; exact ha rfl
  · split at h
    · next e => cases h; rw [tyBeq_eq _ _ e] at ha; exact .mapU (ha rfl)
    · cases h
  · cases h

theorem mkMap_sound {S : Shape} {V : ST} (h : Jt Γ a (.map S V)) : Jt Γ a (mkMap S V) := by
  unfold mkMap; split
  · exact .mapS h
  · exact h

theorem tupOf_sound (ha : ∀ {T}, ra = some T → Jt Γ a T) {Ts : List ST}
    (h : tupOf ra = some Ts) : Jt Γ a (.tup Ts) := by
  unfold tupOf at h; split at h <;> cases h
  · exact ha rfl
  · exact .tupU (ha rfl)

theorem mkTup_sound {Ts : List ST} (h : Jt Γ a (.tup Ts)) : Jt Γ a (mkTup Ts) := by
  unfold mkTup; split
  · next hs => rw [shapes_eq hs] at h; exact .tupS h
  · exact h

theorem op1_sound {op : Expr → Expr} {f : Kind → Kind} (ho : SOp1 op f)
    (ha : ∀ {T}, ra = some T → Jt Γ a T) (h : op1T f ra = some T) : Jt Γ (op a) T := by
  simp only [op1T, Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact .op1 ho (ha (baseOf_eq hk))

theorem op2_sound {op : Expr → Expr → Expr} {f : Kind → Kind → Kind} (ho : SOp2 op f)
    (ha : ∀ {T}, ra = some T → Jt Γ a T) (hb : ∀ {T}, rb = some T → Jt Γ b T)
    (h : op2T f ra rb = some T) : Jt Γ (op a b) T := by
  unfold op2T at h; split at h <;> cases h
  next h1 h2 => exact .op2 ho (ha (baseOf_eq h1)) (hb (baseOf_eq h2))

theorem op3_sound {op : Expr → Expr → Expr → Expr} {f : Kind → Kind → Kind → Kind} (ho : SOp3 op f)
    (ha : ∀ {T}, ra = some T → Jt Γ a T) (hb : ∀ {T}, rb = some T → Jt Γ b T)
    (hc : ∀ {T}, rc = some T → Jt Γ c T) (h : op3T f ra rb rc = some T) : Jt Γ (op a b c) T := by
  unfold op3T at h; split at h <;> cases h
  next h1 h2 h3 => exact .op3 ho (ha (baseOf_eq h1)) (hb (baseOf_eq h2)) (hc (baseOf_eq h3))

theorem both_sound {f : Option ST → Option Shape} {g : Shape → Shape} {r : Shape → ST}
    (hf : ∀ {r S}, f r = some S → r = some (.sh (g S)))
    (ha : ∀ {T}, ra = some T → Jt Γ a T) (hb : ∀ {T}, rb = some T → Jt Γ b T)
    (h : bothT f r ra rb = some T) : ∃ S, T = r S ∧ Jt Γ a (.sh (g S)) ∧ Jt Γ b (.sh (g S)) := by
  unfold bothT at h; split at h <;> try cases h
  next h1 h2 =>
  split at h <;> cases h
  next hs =>
  cases Shape.same_eq hs
  exact ⟨_, rfl, ha (hf h1), hb (hf h2)⟩

theorem propT_sound {b : Bool} (h : propT K Γ e b = some T) :
    b = true ∧ caps K Γ e = true ∧ T = .prop := by
  unfold propT at h; split at h <;> cases h
  next h => simp only [Bool.and_eq_true] at h; exact ⟨h.1, h.2, rfl⟩

end

section
variable (hK : K.Sound D O P tys)
include hK

theorem caps_sound {e : Expr} (h : caps K Γ e = true) : Captures D Γ e := by
  intro x hx
  have := freeIn_ok h hx
  split at this
  · next T hT => exact ⟨T, T, hT, .refl, hK.cap this⟩
  · cases this

theorem coe_sound {e : Expr} {T U : ST} (h : coe K T U = true) (hj : Jt Γ e T) : Jt Γ e U := by
  unfold coe at h; split at h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact ST.same_eq h ▸ hj
    · exact .same hj (hK.rept h)
  · exact ST.same_eq h ▸ hj

/-- The types of a list of expressions. -/
def JL (D : Rules) (O : Oracle) (P : Program) (tys : List TypeBinding) (Γ : List (Id × ST))
    (es : List Expr) (Ts : List ST) : Prop :=
  es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, J D O P tys Γ p.1 p.2

omit hK in
theorem param_types_len : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => congrArg (· + 1) (param_types_len ps)

omit hK in
theorem JL.cons {e : Expr} {es : List Expr} {T : ST} {Ts : List ST} (h : Jt Γ e T)
    (hs : JL D O P tys Γ es Ts) : JL D O P tys Γ (e :: es) (T :: Ts) := by
  refine ⟨congrArg (· + 1) hs.1, fun p hp => ?_⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact h
  · exact hs.2 p hp

theorem coeL_sound : ∀ {es : List Expr} {Ts Us : List ST}, coeL K Ts Us = true →
    JL D O P tys Γ es Ts → JL D O P tys Γ es Us
  | [], [], [], _, hj => hj
  | [], [], _ :: _, h, _ | _, _ :: _, [], h, _ => by simp [coeL] at h
  | _ :: _, [], _, _, hj | [], _ :: _, _, _, hj => by simp [JL] at hj
  | e :: es, T :: Ts, U :: Us, h, hj => by
    simp only [coeL, Bool.and_eq_true] at h
    exact .cons (coe_sound hK h.1 (hj.2 (e, T) List.mem_cons_self)) (coeL_sound h.2
      ⟨by simpa using hj.1, fun p hp => hj.2 p (List.mem_cons_of_mem _ hp)⟩)

theorem callT_sound {es : List Expr} {r : Option (List ST)}
    (he : ∀ {Ts}, r = some Ts → JL D O P tys Γ es Ts) {U : ST} :
    ∀ {sigs : List (List ST × ST)}, callT K sigs r = some U →
      ∃ Ts, (Ts, U) ∈ sigs ∧ JL D O P tys Γ es Ts
  | sigs, h => by
    cases r with
    | none => cases h
    | some Rs =>
      simp only [callT] at h
      induction sigs with
      | nil => cases h
      | cons s sigs ih =>
        obtain ⟨Us, V⟩ := s
        rw [resOf] at h
        split at h
        · next hc => cases h; exact ⟨Us, List.mem_cons_self, coeL_sound hK hc (he rfl)⟩
        · obtain ⟨Ts, h1, h2⟩ := ih h
          exact ⟨Ts, List.mem_cons_of_mem _ h1, h2⟩

theorem adtOf_sound {e : Expr} {r : Option ST} (he : ∀ {T}, r = some T → Jt Γ e T) {s : Id}
    {θ : List Ty} (h : adtOf K r = some (s, θ)) : Jt Γ e (.raw s θ) := by
  unfold adtOf at h; split at h
  · cases h; exact .adtW (he rfl)
  · cases h; exact he rfl
  · split at h <;> cases h
    next hc => exact .adtW (.adtU (he rfl) (hK.cmp hc))
  · cases h

theorem mkAdt_sound {e : Expr} {s : Id} {θ : List Ty} (h : Jt Γ e (.adt s θ)) :
    Jt Γ e (mkAdt K s θ) := by
  unfold mkAdt; split
  · next hc => exact .adtS h (hK.cmp hc)
  · exact h

theorem repOf_sound {e : Expr} {r : Option ST} (he : ∀ {T}, r = some T → Jt Γ e T) {sel : Id}
    {T : ST} (h : repOf K r sel = some T) :
    ∃ s θ g, T = .rep g θ ∧ Jt Γ e (.sh (.adt s θ)) ∧ RepSel P s sel g := by
  unfold repOf at h; split at h
  · split at h
    · next hr =>
      split at h <;> cases h
      next hs => subst hs; exact ⟨_, _, _, rfl, he rfl, hK.rep hr⟩
    · cases h
  · cases h

theorem absT_sound {c s g : Id} {tps : List Ty} {es : List Expr} {r : Option (List ST)} {T : ST}
    (hc : K.csort c = some s) (hg : K.ceq c = some g)
    (he : ∀ {Ts}, r = some Ts → JL D O P tys Γ es Ts) (h : absT K c tps s g r = some T) :
    Jt Γ (.ADT c tps es) T := by
  unfold absT at h; split at h
  case h_2 => cases h
  next U =>
  split at h <;> cases h
  next hi =>
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hl, hj⟩ := he rfl
  match es, hl with
  | [e], _ =>
    have h1 := coe_sound hK hi.1 (hj (e, U) (by simp))
    have h2 := hK.inv hi.2
    rw [← hK.tg] at h1 h2 ⊢
    exact .abs (hK.csort hc) ((hK.ceq hc).trans hg) h1 h2

theorem lawT_sound {c : Id} {tps : List Ty} {es : List Expr} {r : Option (List ST)} {T : ST}
    (he : ∀ {Ts}, r = some Ts → JL D O P tys Γ es Ts) (h : lawT K c tps r = some T) :
    Jt Γ (.ADT c tps es) T := by
  unfold lawT at h; split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  next hc =>
  split at h <;> cases h
  next hi =>
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hl, hj⟩ := coeL_sound hK hi.1 (he rfl)
  have h1 := hK.claw hc
  have h2 := hK.inv hi.2
  rw [← hK.tg] at h1 h2 ⊢
  exact .ctorR h1 hl hj h2

theorem adtT_sound {c s : Id} {tps : List Ty} {es : List Expr} {r : Option (List ST)} {T : ST}
    (hc : K.csort c = some s) (hg : K.ceq c = none)
    (he : ∀ {Ts}, r = some Ts → JL D O P tys Γ es Ts) (h : adtT K c tps s r = some T) :
    Jt Γ (.ADT c tps es) T := by
  unfold adtT at h; split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  next hf =>
  split at h <;> cases h
  next hi =>
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hl, hj⟩ := coeL_sound hK hi.1 (he rfl)
  have h1 := hK.ft hf
  have h2 := hK.inv hi.2
  refine mkAdt_sound hK ?_
  rw [← hK.tg] at h1 h2 ⊢
  exact .ctor (hK.csort hc) ((hK.ceq hc).trans hg) h1 hl hj h2

end

mutual
/-- The type that `infer` finds is one that `J` gives. -/
theorem infer_sound (hK : K.Sound D O P tys) (Γ : List (Id × ST)) (w : Bool) {T : ST} (e : Expr) :
    infer K Γ w e = some T → J D O P tys Γ e T := fun h =>
  match hx : K.exp Γ e with
  | some U => by
    have : U = T := by unfold infer at h; simpa only [hx, Option.some.injEq] using h
    exact hK.exp (this ▸ hx)
  | none => infer_step hK Γ w e hx h
termination_by (sizeOf e, 1)
theorem infer_step (hK : K.Sound D O P tys) (Γ : List (Id × ST)) (w : Bool) {T : ST} :
    ∀ e : Expr, K.exp Γ e = none → infer K Γ w e = some T → J D O P tys Γ e T
  | .Variable x, hx, h => .var (by simpa only [infer, hx] using h) .refl
  | .Error, hx, h => by simp [infer, hx] at h
  | .CharLiteral _, hx, h | .BVLiteral _ _ _, hx, h => by
    simp only [infer, hx] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; exact .lit (by simp only [litKind, ite_eq_left ‹_›])
  | .IntegerLiteral _, hx, h | .BooleanLiteral _, hx, h | .UnitLiteral, hx, h
  | .FractionLiteral _ _, hx, h | .StringLiteral _, hx, h | .FPLiteral _ _ _, hx, h
  | .RoundNearestTiesToEven, hx, h | .RoundNearestTiesToAway, hx, h | .RoundTowardPositive, hx, h
  | .RoundTowardNegative, hx, h | .RoundTowardZero, hx, h => by
    simp only [infer, hx, Option.some.injEq] at h; subst h; exact .lit rfl
  | .Not a, hx, h => op1_sound .not (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .StringLength a, hx, h => op1_sound .len (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVNot a, hx, h => op1_sound .bvNot (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVUnsignedToSigned a, hx, h => op1_sound .toSigned (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVSignedToUnsigned a, hx, h => op1_sound .toUnsigned (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVToInt a, hx, h => op1_sound .bvToInt (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPUMinus a, hx, h => op1_sound .fpNeg (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPAbs a, hx, h => op1_sound .fpAbs (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPToReal a, hx, h => op1_sound .fpToReal (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsZero a, hx, h => op1_sound .isZero (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsInfinite a, hx, h => op1_sound .isInfinite (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsNaN a, hx, h => op1_sound .isNaN (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsNegative a, hx, h => op1_sound .isNegative (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsPositive a, hx, h => op1_sound .isPositive (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsNormal a, hx, h => op1_sound .isNormal (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPIsSubnormal a, hx, h => op1_sound .isSubnormal (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .UMinus a, hx, h => op1_sound .neg (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVNarrowingCast a w, hx, h => op1_sound (.narrow w) (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .BVWideningCast a w, hx, h => op1_sound (.widen w) (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .IntToBV w s a, hx, h => op1_sound (.intToBV w s) (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .FPFromBinary e s a, hx, h => op1_sound (.fromBinary e s) (infer_sound hK Γ false a) (by simpa only [infer, hx] using h)
  | .LessThan a b, hx, h =>
    op2_sound .lt (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .GreaterThan a b, hx, h =>
    op2_sound .gt (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .LessEquals a b, hx, h =>
    op2_sound .le (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .GreaterEquals a b, hx, h =>
    op2_sound .ge (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .StringConcat a b, hx, h =>
    op2_sound .concat (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVAnd a b, hx, h =>
    op2_sound .bvAnd (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVOr a b, hx, h =>
    op2_sound .bvOr (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVXor a b, hx, h =>
    op2_sound .bvXor (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVShiftLeft a b, hx, h =>
    op2_sound .shl (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVAShiftRight a b, hx, h =>
    op2_sound .ashr (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .BVLShiftRight a b, hx, h =>
    op2_sound .lshr (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPEquals a b, hx, h =>
    op2_sound .fpEq (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPLessThan a b, hx, h =>
    op2_sound .fpLt (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPGreaterThan a b, hx, h =>
    op2_sound .fpGt (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPLessEquals a b, hx, h =>
    op2_sound .fpLe (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPGreaterEquals a b, hx, h =>
    op2_sound .fpGe (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPMax a b, hx, h =>
    op2_sound .fpMax (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPMin a b, hx, h =>
    op2_sound .fpMin (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPRound a b, hx, h =>
    op2_sound .fpRound (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Sqrt a b, hx, h =>
    op2_sound .sqrt (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Plus a b, hx, h =>
    op2_sound .plus (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Minus a b, hx, h =>
    op2_sound .minus (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Times a b, hx, h =>
    op2_sound .times (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Division a b, hx, h =>
    op2_sound .div (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Remainder a b, hx, h =>
    op2_sound .rem (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .Modulo a b, hx, h =>
    op2_sound .mod (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPCast e s a b, hx, h =>
    op2_sound (.fpCast e s) (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .FPToBV w s a b, hx, h =>
    op2_sound (.fpToBV w s) (infer_sound hK Γ false a) (infer_sound hK Γ false b) (by simpa only [infer, hx] using h)
  | .SubString a b c, hx, h => op3_sound .sub (infer_sound hK Γ false a) (infer_sound hK Γ false b) (infer_sound hK Γ false c)
      (by simpa only [infer, hx] using h)
  | .FPAdd a b c, hx, h => op3_sound .fpAdd (infer_sound hK Γ false a) (infer_sound hK Γ false b) (infer_sound hK Γ false c)
      (by simpa only [infer, hx] using h)
  | .FPSub a b c, hx, h => op3_sound .fpSub (infer_sound hK Γ false a) (infer_sound hK Γ false b) (infer_sound hK Γ false c)
      (by simpa only [infer, hx] using h)
  | .FPMul a b c, hx, h => op3_sound .fpMul (infer_sound hK Γ false a) (infer_sound hK Γ false b) (infer_sound hK Γ false c)
      (by simpa only [infer, hx] using h)
  | .FPDiv a b c, hx, h => op3_sound .fpDiv (infer_sound hK Γ false a) (infer_sound hK Γ false b) (infer_sound hK Γ false c)
      (by simpa only [infer, hx] using h)
  | .FPFMA r a b c, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next h0 =>
    unfold op3T at h; split at h <;> cases h
    next h1 h2 h3 =>
    exact .fma (infer_sound hK Γ false r (baseOf_eq h0)) (infer_sound hK Γ false a (baseOf_eq h1))
      (infer_sound hK Γ false b (baseOf_eq h2)) (infer_sound hK Γ false c (baseOf_eq h3))
  | .Let x a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha => exact .let_ (infer_sound hK Γ true a ha) (infer_sound hK _ w b h)
  | .IfExpr c a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case isFalse => cases h
    next hc =>
    have hc := infer_sound hK Γ false c (isT_eq hc)
    split at h
    · next he =>
      cases a <;> simp only [isErr, Bool.false_eq_true] at he
      exact .ite hc .err (infer_sound hK Γ w b h)
    split at h
    · next he =>
      cases b <;> simp only [isErr, Bool.false_eq_true] at he
      exact .ite hc (infer_sound hK Γ w a h) .err
    split at h
    case h_2 => cases h
    next ha =>
    split at h <;> cases h
    next hb => exact .ite hc (infer_sound hK Γ w a ha) (infer_sound hK Γ w b (isT_eq hb))
  | .Assume p b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case isFalse => cases h
    next hp => exact .assume (infer_sound hK Γ false p (isT_eq hp)) (infer_sound hK Γ w b h)
  | .And es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h <;> cases h
    next hs => exact .and fun e he =>
      (allT_sound hK Γ es hs e he).2 _ (isT_eq (allT_sound hK Γ es hs e he).1)
  | .Or es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h <;> cases h
    next hs => exact .or fun e he =>
      (allT_sound hK Γ es hs e he).2 _ (isT_eq (allT_sound hK Γ es hs e he).1)
  | .Implies a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h <;> cases h
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact .implies (infer_sound hK Γ false a (isT_eq hs.1)) (infer_sound hK Γ false b (isT_eq hs.2))
  | .Equals a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound (g := id) shOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .eq h1 h2
  | .Tuple es, hx, h => by
    simp only [infer, hx, Option.map_eq_some_iff] at h
    obtain ⟨Ts, h, rfl⟩ := h
    obtain ⟨h1, h2⟩ := inferL_sound hK Γ false es h
    exact mkTup_sound (.tuple h1 h2)
  | .TupleSelect t i, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ht =>
    split at h
    case isFalse => cases h
    next hi => exact .proj (tupOf_sound (infer_sound hK Γ false t) ht) hi h
  | .ADT c tps es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_1 => cases h
    next hc =>
    split at h
    · next hg => exact absT_sound hK hc hg (inferL_sound hK Γ true es) h
    next hg =>
    split at h
    · next hl => cases h; exact lawT_sound hK (inferL_sound hK Γ true es) hl
    · exact adtT_sound hK hc hg (inferL_sound hK Γ false es) h
  | .IsConstructor e c, hx, h => by
    simp only [infer, hx, Option.map_eq_some_iff] at h
    obtain ⟨⟨s, θ⟩, h, rfl⟩ := h
    exact .isCtor (adtOf_sound hK (infer_sound hK Γ false e) h)
  | .ADTSelector e sel, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    · next hr =>
      cases h
      obtain ⟨s, θ, g, rfl, h1, h2⟩ := repOf_sound hK (infer_sound hK Γ false e) hr
      exact .sel h1 h2
    split at h
    · next ha => exact .field (adtOf_sound hK (infer_sound hK Γ false e) ha) (hK.field h)
    · cases h
  | .Lambda ps b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case isFalse => cases h
    next hc =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨U, h, rfl⟩ := h
    exact .lam (caps_sound hK hc) (by rw [List.length_map]; exact param_types_len ps)
      (infer_sound hK _ false b h)
  | .Application f es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case isTrue => cases h
    next hn =>
    split at h
    case h_2 => cases h
    next hf =>
    obtain ⟨Ts, hm, h1, h2⟩ := callT_sound hK (inferL_sound hK Γ true es) h
    cases List.mem_singleton.1 hm
    exact .app (hK.opq (by simpa using hn)) (infer_sound hK Γ false f hf) h1 h2
  | .FunctionInvocation f tps es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    · next hr =>
      split at h
      case h_2 => cases h
      next U hs =>
      obtain ⟨hl, hj⟩ := inferL_sound hK Γ false es hs
      match es, hl with
      | [e], _ =>
        obtain ⟨s, θ, g, rfl, h1, h2⟩ := repOf_sound hK (e := e)
          (fun h => by cases h; exact hj (e, U) (by simp)) h
        exact .read (hK.read hr) h1 h2
    split at h
    · next hs =>
      cases h
      obtain ⟨Ts, hm, h1, h2⟩ := callT_sound hK (inferL_sound hK Γ true es) hs
      exact .call (hK.sig hm) h1 h2
    · obtain ⟨Ts, hm, h1, h2⟩ := callT_sound hK (inferL_sound hK Γ false es) h
      exact .call (hK.sig hm) h1 h2
  | .UninterpretedCall f tps es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next s hi =>
    obtain ⟨Ts, hm, h1, h2⟩ := callT_sound hK (inferL_sound hK Γ true es) h
    cases List.mem_singleton.1 hm
    rw [← hK.tg] at hi
    exact .uninterp (hK.int hi) h1 h2
  | .FiniteSet es t, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    split at h <;> cases h
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact .setLit (fun e he => (allT_sound hK Γ es hs.1 e he).2 _ (isT_eq (allT_sound hK Γ es hs.1 e he).1))
      (by rw [hK.tg]; exact fun u hu => Shape.same_eq (List.all_eq_true.1 hs.2 u hu))
  | .SetAdd a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha =>
    split at h <;> cases h
    next hb =>
    exact .setAdd (infer_sound hK Γ false a (setOf_eq ha)) (infer_sound hK Γ false b (isT_eq hb))
  | .ElementOfSet a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next hb =>
    split at h <;> cases h
    next ha =>
    exact .setMem (infer_sound hK Γ false a (isT_eq ha)) (infer_sound hK Γ false b (setOf_eq hb))
  | .SubsetOf a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound setOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .setSub h1 h2
  | .SetIntersection a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound setOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .setInter h1 h2
  | .SetUnion a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound setOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .setUnion h1 h2
  | .SetDifference a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound setOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .setDiff h1 h2
  | .FiniteBag es t, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    split at h <;> cases h
    next hs =>
    exact .bagLit (fun k v m => (allP_sound hK Γ es hs k v m).1)
      fun k v m => (allP_sound hK Γ es hs k v m).2
  | .BagAdd a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha =>
    split at h <;> cases h
    next hb =>
    exact .bagAdd (infer_sound hK Γ false a (bagOf_eq ha)) (infer_sound hK Γ false b (isT_eq hb))
  | .MultiplicityInBag a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next hb =>
    split at h <;> cases h
    next ha =>
    exact .bagMul (infer_sound hK Γ false a (isT_eq ha)) (infer_sound hK Γ false b (bagOf_eq hb))
  | .BagIntersection a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound bagOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .bagInter h1 h2
  | .BagUnion a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound bagOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .bagUnion h1 h2
  | .BagDifference a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨S, rfl, h1, h2⟩ := both_sound bagOf_eq (infer_sound hK Γ false a)
      (infer_sound hK Γ false b) h
    exact .bagDiff h1 h2
  | .FiniteMap es d t u, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next hd =>
    split at h <;> cases h
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact mkMap_sound (.mapLit (fun k v m => (allP_sound hK Γ es hs.1 k v m).1)
      (fun k v m => (allP_sound hK Γ es hs.1 k v m).2) (infer_sound hK Γ false d hd) (by rw [hK.tg]; exact hs.2))
  | .MapApply a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha =>
    split at h <;> cases h
    next hb =>
    exact .mapGet (mapOf_sound (infer_sound hK Γ false a) ha) (infer_sound hK Γ false b (isT_eq hb))
  | .MapUpdated a b c, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha =>
    split at h <;> cases h
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact mkMap_sound (.mapPut (mapOf_sound (infer_sound hK Γ false a) ha)
      (infer_sound hK Γ false b (isT_eq hs.1)) (infer_sound hK Γ false c (isT_eq hs.2)))
  | .MapMerge a b c, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next hb hc =>
    split at h <;> cases h
    next hs =>
    simp only [Bool.and_eq_true] at hs
    cases Shape.same_eq hs.1.2
    cases ST.same_eq hs.2
    exact mkMap_sound (.mapMerge (infer_sound hK Γ false a (isT_eq hs.1.1))
      (mapOf_sound (infer_sound hK Γ false b) hb) (mapOf_sound (infer_sound hK Γ false c) hc))
  | .PropAnd es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    have hs := allT_sound hK Γ es h1
    refine .all (fun e => (infer K Γ false e).getD .prop) (caps_sound hK h2) (fun e he => ?_)
      fun e he => ?_ <;> obtain ⟨ht, hj⟩ := hs e he <;>
      obtain ⟨U, e', hU⟩ := truthy_of ht <;> simp only [e', Option.getD_some]
    · exact hU
    · exact hj _ e'
  | .PropOr es, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    have hs := allT_sound hK Γ es h1
    refine .any (fun e => (infer K Γ false e).getD .prop) (caps_sound hK h2) (fun e he => ?_)
      fun e he => ?_ <;> obtain ⟨ht, hj⟩ := hs e he <;>
      obtain ⟨U, e', hU⟩ := truthy_of ht <;> simp only [e', Option.getD_some]
    · exact hU
    · exact hj _ e'
  | .PropImplies a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨T, ha, hT⟩ := truthy_of h1.1
    obtain ⟨U, hb, hU⟩ := truthy_of h1.2
    exact .pimp (caps_sound hK h2) hT hU (infer_sound hK Γ false a ha) (infer_sound hK Γ false b hb)
  | .PropNot a, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    obtain ⟨T, ha, hT⟩ := truthy_of h1
    exact .pnot (caps_sound hK h2) hT (infer_sound hK Γ false a ha)
  | .PropEquals a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨T, ha, hT⟩ := truthy_of h1.1
    obtain ⟨U, hb, hU⟩ := truthy_of h1.2
    exact .peq (caps_sound hK h2) hT hU (infer_sound hK Γ false a ha) (infer_sound hK Γ false b hb)
  | .PropIf c a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨V, hc, hV⟩ := truthy_of h1.1.1
    obtain ⟨T, ha, hT⟩ := truthy_of h1.1.2
    obtain ⟨U, hb, hU⟩ := truthy_of h1.2
    exact .pif (caps_sound hK h2) hV hT hU (infer_sound hK Γ false c hc)
      (infer_sound hK Γ false a ha) (infer_sound hK Γ false b hb)
  | .ExtEquals a b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next ha =>
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    simp only [Bool.and_eq_true] at h1
    exact .ext (caps_sound hK h2) (hK.ext h1.1) (infer_sound hK Γ false a ha)
      (infer_sound hK Γ false b (isT_eq h1.2))
  | .Forall ps b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case h_2 => cases h
    next hB =>
    obtain ⟨h1, h2, rfl⟩ := propT_sound h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨U, hb, hU⟩ := truthy_of h1.2
    exact .forall_ (caps_sound hK h2) (hK.bnd hB) h1.1 hU (infer_sound hK _ false b hb)
  | .PropAssume p b, hx, h => by
    rw [infer, hx] at h; dsimp only at h
    split at h
    case isFalse => cases h
    next hp =>
    obtain ⟨T, hp, hT⟩ := truthy_of hp
    exact .passume hT (infer_sound hK Γ false p hp) (infer_sound hK Γ w b h)
  | .ExtElementOfSet _ _, hx, h | .ExtSubsetOf _ _, hx, h => by simp [infer, hx] at h
termination_by e => (sizeOf e, 0)
decreasing_by all_goals exact .left _ _ (by first | (simp; done) | (simp; omega))
theorem inferL_sound (hK : K.Sound D O P tys) (Γ : List (Id × ST)) (w : Bool) {Ts : List ST} :
    ∀ es : List Expr, inferL K Γ w es = some Ts → JL D O P tys Γ es Ts
  | [], h => by simp only [inferL, Option.some.injEq] at h; subst h; exact ⟨rfl, nofun⟩
  | e :: es, h => by
    rw [inferL] at h
    split at h <;> cases h
    next h1 h2 => exact .cons (infer_sound hK Γ w e h1) (inferL_sound hK Γ w es h2)
termination_by es => (sizeOf es, 0)
theorem allT_sound (hK : K.Sound D O P tys) (Γ : List (Id × ST)) {p : Option ST → Bool} :
    ∀ es : List Expr, allT K Γ p es = true → ∀ e ∈ es, p (infer K Γ false e) = true ∧
      ∀ T, infer K Γ false e = some T → J D O P tys Γ e T
  | [], _, _, h => by cases h
  | e :: es, h, e', he => by
    simp only [allT, Bool.and_eq_true] at h
    have ih := fun T => infer_sound hK Γ false (T := T) e
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h.1, ih⟩
    · exact allT_sound hK Γ es h.2 e' he
termination_by es => (sizeOf es, 0)
theorem allP_sound (hK : K.Sound D O P tys) (Γ : List (Id × ST)) {T U : ST} :
    ∀ es : List ExprPair, allP K Γ T U es = true → ∀ k v, ExprPair.ExprPair k v ∈ es →
      J D O P tys Γ k T ∧ J D O P tys Γ v U
  | [], _, _, _, h => by cases h
  | .ExprPair a b :: es, h, k, v, he => by
    simp only [allP, Bool.and_eq_true] at h
    have h1 := infer_sound hK Γ false a (isT_eq h.1.1)
    have h2 := infer_sound hK Γ false b (isT_eq h.1.2)
    rcases List.mem_cons.1 he with e | he
    · cases e
      exact ⟨h1, h2⟩
    · exact allP_sound hK Γ es h.2 k v he
termination_by es => (sizeOf es, 0)
end

end

end Inox.Quotient
