/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ClassAdmission
public import Inox.Quotient.RealQuotient
public import Inox.Quotient.SetProgram
import all Inox.Semantics

@[expose] public section


/-!
# A program with sets of reals satisfies the solver's assumption

The program is one that the encoders of reals and of sets give, next to a function of its own on
reals. The operations on reals have no function in the encoding, so that the constraints read the
fractions of reals. Without the laws of these operations, the check rejects them (`rejected`), as
the parts of an operation differ between the fractions of a real. With the laws, which come from the
encoder's reals (`Reals.exps_law`), the program and the constraints pass (`checks`).

The assumption holds for an oracle that admits exactly the closures that are equivalent to ones that
obey the discipline, and for all constraints that pass the check (`exact`).
-/

namespace Inox.Quotient.RealProgram
open Inox.Semantics Inox.Bridge
open BagProgram (v sel)
open SetProgram (S STr call2 setFuns)

abbrev F : Ty := .ADTType "Fraction" []
abbrev Re : Ty := .ADTType "Real" []

/-- The names of the encoder of reals. -/
def names : Reals.Names where
  real := "Real"
  wrap := "Real"
  frac := "frac"
  fraction := "Fraction"
  pair := "Fraction"
  num := "num"
  denom := "denom"
  eq := "fraction_eq"
  i1 := "i1"
  i2 := "i2"
  inv := "fraction_inv"
  x := "x"

/-! ## The encodings of the operations -/

def frac (n d : Expr) : Expr := .ADT "Fraction" [] [n, d]
def real (n d : Expr) : Expr := .ADT "Real" [] [frac n d]
def lit (n d : Int) : Expr := real (.IntegerLiteral n) (.IntegerLiteral d)
def num (e : Expr) : Expr := .ADTSelector (.ADTSelector e "frac") "num"
def denom (e : Expr) : Expr := .ADTSelector (.ADTSelector e "frac") "denom"
def add (a b : Expr) : Expr :=
  real (.Plus (.Times (num a) (denom b)) (.Times (num b) (denom a))) (.Times (denom a) (denom b))
def sub (a b : Expr) : Expr :=
  real (.Minus (.Times (num a) (denom b)) (.Times (num b) (denom a))) (.Times (denom a) (denom b))
def neg (a : Expr) : Expr := real (.UMinus (num a)) (denom a)
def mul (a b : Expr) : Expr := real (.Times (num a) (num b)) (.Times (denom a) (denom b))
def lt (a b : Expr) : Expr := .LessThan (.Times (num a) (denom b)) (.Times (denom a) (num b))
def le (a b : Expr) : Expr := .LessEquals (.Times (num a) (denom b)) (.Times (denom a) (num b))

/-- A division, whose result is `z` where the denominator `d` isn't negative. -/
def quotient (a b z : Expr) : Expr :=
  .Let "q" a (.Let "n" (.Times (num (v "q")) (denom b)) (.Let "d" (.Times (denom (v "q")) (num b)) z))
def signed (z : Expr) : Expr :=
  .IfExpr (.LessThan (v "d") (.IntegerLiteral 0)) (real (.UMinus (v "n")) (.UMinus (v "d"))) z
def zero : Expr := .Equals (v "d") (.IntegerLiteral 0)
/-- The division that is guarded, and the one that has a result by zero. -/
def div (a b : Expr) : Expr :=
  quotient a b (.Assume (.Not zero) (signed (real (v "n") (v "d"))))
def divZ (a b : Expr) : Expr :=
  quotient a b (signed (.IfExpr zero (.FunctionInvocation "divByZero" [] [v "q"])
    (real (v "n") (v "d"))))

/-! ## The program -/

/-- The functions of the encoder of reals, and one of the program, the middle of two reals. -/
def realFuns : List FunDef :=
  [.FunDef "fraction_inv" [] ["x"] [F] .BooleanType (Reals.invBody names),
    .FunDef "fraction_eq" [] ["i1", "i2"] [F, F] .BooleanType (Reals.eqBody names),
    .FunDef "divByZero" [] ["x"] [Re] Re (.UninterpretedCall "div_by_zero" [] [v "x"]),
    .FunDef "middle" [] ["x", "y"] [Re, Re] Re (div (add (v "x") (v "y")) (lit 2 1))]

/-- The program, where a model interprets the division by zero. -/
def prog : Program := .Program (realFuns ++ setFuns)
  [.Constructor "Real" "Real" [.Param "frac" F],
    .Constructor "Fraction" "Fraction" [.Param "num" .IntegerType, .Param "denom" .IntegerType],
    .Constructor "Set" "Set" [.Param "elements" (STr BagProgram.T)],
    .Constructor "Sum" "SetTree" [.Param "sleft" (STr BagProgram.T), .Param "sright" (STr BagProgram.T)],
    .Constructor "One" "SetTree" [.Param "svalue" BagProgram.T], .Constructor "Empty" "SetTree" []]
  [.Sort "Real" [] none (some "fraction_eq"), .Sort "Fraction" [] (some "fraction_inv") none,
    .Sort "Set" ["T"] none (some "sameElements"), .Sort "SetTree" ["T"] none none]
  [.Interpretation "div_by_zero" [] ["x"] [.ADTType "Real" []] (.ADTType "Real" [])
    (.IfExpr (.Equals (v "x") (lit 1 2)) (lit 2 3) (v "x"))] .NoFunctionEquality .TotalFunctions

abbrev SR : Ty := S Re
abbrev shR : ST := .sh (.adt "Real" [])
abbrev shF : ST := .sh (.adt "Fraction" [])
abbrev shS : ST := .sh (.adt "Set" [Re])
abbrev shSTr : ST := .sh (.adt "SetTree" [Re])

/-- What is declared of the program: the laws of the operations on reals and those of sets of reals,
and the types of the bodies. -/
def decls : Decls where
  cmp := ["Real", "Fraction", "Set", "SetTree"]
  cmpS := ["Real", "Fraction", "Set", "SetTree"]
  sigs := Reals.sigs names ++ (Sets.sigs SetProgram.names Re (.adt "Real" []) ++
    [⟨"fraction_inv", [], [shF], .bool, false⟩, ⟨"divByZero", [], [shR], shR, false⟩,
      ⟨"middle", [], [shR, shR], shR, false⟩, ⟨"treeContains", [Re], [shSTr, shR], .bool, false⟩,
      ⟨"treeDifference", [Re], [shSTr, shSTr], shSTr, false⟩,
      ⟨"treeIntersect", [Re], [shSTr, shSTr], shSTr, false⟩,
      ⟨"included", [Re], [shSTr, shSTr], .bool, false⟩, ⟨"remove", [Re], [shSTr, shR], shSTr, false⟩])
  claws := Reals.claws names ++ Sets.claws SetProgram.names Re (.adt "Real" [])
  cons := Reals.cons names
  ints := [("div_by_zero", [], [shR], shR)]
  reps := []
  data := []
  ans := [("fraction_inv", []), ("divByZero", []), ("middle", []), ("treeContains", [Re]),
    ("treeDifference", [Re]), ("treeIntersect", [Re]), ("included", [Re])]
  exps := Reals.exps names

def vars : List (Id × Ty) := [("a", Re), ("b", Re), ("c", Re), ("s", SR)]

/-- The trees that the encoder makes of sets of reals. -/
def set (t : Expr) : Expr := .ADT "Set" [Re] [t]
def sum (a b : Expr) : Expr := .ADT "Sum" [Re] [a, b]
def one (e : Expr) : Expr := .ADT "One" [Re] [e]
def empty : Expr := .ADT "Empty" [Re] []

/-- The encodings of the constraints `a + b * 1/2 < c / b`, `middle(a, b) <= a - c`,
`{a, -b} ++ s == {a / c}` and `(a + b) in s`, where one division may be by zero. -/
def constraints : List Expr := [
  lt (add (v "a") (mul (v "b") (lit 1 2))) (div (v "c") (v "b")),
  le (.FunctionInvocation "middle" [] [v "a", v "b"]) (sub (v "a") (v "c")),
  .Equals (set (sum (sum (sum empty (one (v "a"))) (one (neg (v "b")))) (sel "s" "elements")))
    (set (sum empty (one (divZ (v "a") (v "c"))))),
  call2 "treeContains" Re (sel "s" "elements") (add (v "a") (v "b"))]

set_option maxRecDepth 10000 in
/-- The program and the constraints pass the check. -/
theorem checks : decls.check prog vars constraints = true := by decide +kernel

set_option maxRecDepth 10000 in
/-- The check rejects each of the constraints without the laws of the operations. -/
theorem rejected : ∀ q ∈ constraints, { decls with exps := [] }.check prog vars [q] = false := by
  decide +kernel

/-! ## The definitions of the program -/

theorem reals : Reals.Theory names prog where
  num_denom := by decide
  params := by decide
  wrap := rfl
  real := rfl
  pair := rfl
  fraction := rfl
  eq := ⟨_, _, rfl⟩
  inv := ⟨_, _, rfl⟩
  only := by
    intro c h
    simp only [ctorSort, prog, lookup_ctor, names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, lookup_ctor, lookup_sort, names] at h ⊢
    grind

theorem sets : Sets.Theory SetProgram.names prog where
  names := SetProgram.sets.names
  contains := ⟨_, _, rfl⟩
  remove := ⟨_, _, rfl⟩
  diff := ⟨_, _, rfl⟩
  inter := ⟨_, _, rfl⟩
  included := ⟨_, _, rfl⟩
  equals := ⟨_, _, rfl⟩
  sum := rfl
  elem := rfl
  leaf := rfl
  wrap := rfl
  sort := rfl
  set := rfl
  trees := by
    intro c h
    simp only [ctorSort, prog, lookup_ctor, SetProgram.names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, lookup_ctor, lookup_sort, SetProgram.names] at h ⊢
    grind

theorem eq_of {c f : Id} (h : sort_equality prog c = some f) :
    f = "fraction_eq" ∨ f = "sameElements" := by
  simp only [sort_equality, prog, lookup_ctor, lookup_sort] at h
  grind

theorem sortsCmp : SortsCmp decls.E prog := by
  have hc := checks
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  exact sortsCmp_ok hc.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.2

/-! ## The quotients of the program -/

section
variable {O : Oracle} (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0)

/-- The quotients of the program. -/
def quots : List (QuotientPart O prog decls.E) :=
  [Reals.part reals hO hT decls.E, Sets.part sets hO sortsCmp hT]

/-- The representations of the program, the fractions and the trees of sets. -/
abbrev RepP : Id → List Ty → Value → Prop := RepOf (quots hO hT)

theorem apart : Apart (quots hO hT) :=
  apart_of_nodup (show ["fraction_eq", "sameElements"].Nodup by decide)

theorem covered (c f : Id) (h : sort_equality prog c = some f) : ∃ p ∈ quots hO hT, p.eq = f := by
  rcases eq_of h with rfl | rfl
  · exact ⟨_, .head _, rfl⟩
  · exact ⟨_, .tail _ (.head _), rfl⟩

theorem sorted {f : Id} {θ : List Ty} {x : Value} :
    RepP hO hT f θ x → ∃ c, sort_equality prog c = some f :=
  repOf_sort fun p hp => by
    simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨"Real", rfl⟩
    · exact ⟨"Set", rfl⟩

theorem laws : Laws O prog (RepP hO hT) := laws_of_parts (apart hO hT) (covered hO hT)

theorem rep_real (θ : List Ty) (x : Value) : RepP hO hT names.eq θ x ↔ Reals.Frac names x :=
  repOf_iff (apart hO hT) (p := Reals.part reals hO hT decls.E) (.head _)

theorem rep_set (θ : List Ty) (x : Value) : RepP hO hT SetProgram.names.equals θ x ↔
    Sets.Trees O prog SetProgram.names (RepP hO hT) θ x :=
  repOf_iff (apart hO hT) (p := Sets.part sets hO sortsCmp hT) (.tail _ (.head _))

/-- The representations are of the types that the program declares. -/
theorem may (f : Id) (θ : List Ty) (x : Value) (hx : RepP hO hT f θ x) : mayRep prog x = true := by
  refine repOf_all (Q := fun x => mayRep prog x = true) (fun p hp R θ x h => ?_) f θ x hx
  simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨n, d, -, rfl⟩ := h; rfl
  · exact (by cases (show Sets.Tree _ _ x from h) <;> rfl)

/-- The laws that are declared hold. -/
theorem declared : decls.Laws prog O (RepP hO hT) := by
  refine laws_of_entries hO (fun s hs hl => ?_) (fun p hp => ?_) (fun hm _ => by cases hm)
    (sorted hO hT) (may hO hT) (Reals.exps_law reals hO (rep_real hO hT))
  · simp only [decls, List.mem_append] at hs
    rcases hs with hs | hs | hs
    · exact Reals.sigs_law reals hO (rep_real hO hT) s hs
    · exact Sets.sigs_law sets hO (laws hO hT) (rep_set hO hT) rfl s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl
  · rcases List.mem_append.1 hp with hp | hp
    · exact Reals.claws_law reals hO (rep_real hO hT) p hp
    · exact Sets.claws_law sets hO (laws hO hT) (rep_set hO hT) rfl p hp

/-- What the solver assumes holds of the program and of all constraints that pass the check, for an
oracle whose closures are of the classes of some that obey the discipline. -/
theorem assumption_of_classes {vars : List (Id × Ty)} {qs : List Expr}
    (hc : decls.check prog vars qs = true)
    (hR : ClassDiscipline decls.E ((decls.rules prog O).Coded O prog (RepP hO hT)) (decls.rules prog O) O prog (RepP hO hT)
      (SameTys O)) :
    QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars qs :=
  assumption_of_check_classes hc hO hT (laws hO hT)
    (fun _ _ _ h => typed_of_parts (apart hO hT) (covered hO hT) h)
    (fun _ _ _ _ _ hc hx hy h => equal_of_parts (apart hO hT) (covered hO hT) hc hx hy h)
    (declared hO hT) hR

/-- What the solver assumes holds of the program and the constraints, for an oracle that admits
no closures in the program but those of literals. -/
theorem assumption_of (ha : ∀ t v, O.admits prog t v = false) :
    QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars constraints :=
  assumption_of_classes hO hT checks (ReadDiscipline.classes
    (discipline_of_admits .refl fun _ T v ts u _ _ h => by rw [ha] at h; cases h))

/-- Equivalent values are representations alike. -/
theorem resp (hR : O.Respects) : RespRep prog (RepP hO hT) :=
  repOf_resp (apart hO hT) (fun p hp => by
    simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨"Real", rfl⟩
    · exact ⟨"Set", rfl⟩) fun p hp {_ _ _ _} hs he h => by
    simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Reals.frac_ev names h he
    · exact Sets.trees_ev hR hs h he

/-- The representations are the same for oracles that differ in the closures that they admit. -/
theorem rep_same {O' : Oracle} (hO' : O'.Sound) {P1 : Program} (hT' : O'.TypingWF P1)
    (h : SameData O O') : RepP hO hT = RepP hO' hT' :=
  repOf_same (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, by
    funext R θ
    show Sets.Trees O prog SetProgram.names R θ = Sets.Trees O' prog SetProgram.names R θ
    unfold Sets.Trees
    rw [hasS_same h]⟩ .nil))

end

/-- The invariant of fractions is first-order. -/
def invs : InvDecls where
  fo := ["fraction_inv"]
  ho := ["fraction_inv", "included", "treeContains", "subset"]
  un := ["fraction_inv", "included", "treeContains", "subset", "fraction_eq", "sameElements"]

theorem checks_inv : checkInvs prog decls invs = true := by decide +kernel

/-- Some oracle admits exactly the closures that are equivalent to ones that obey its discipline,
and what the solver assumes holds of the program and of all constraints that pass the check. The
program has templates, whose laws are those of the operations on reals. -/
theorem exact : ∃ (O : Oracle) (hO : O.Sound) (P0 : Program) (hT : O.TypingWF P0), O.Respects ∧
    (∀ T v, O.admits prog T v = true ↔ ClassDisciplined decls.E (decls.rules prog O) O prog
      (RepP hO hT) (SameTys O) T v) ∧
    ∀ (vars : List (Id × Ty)) (qs : List Expr), decls.check prog vars qs = true →
      QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars qs := by
  have h₀ : Admission prog fun _ _ _ => true := ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨a, ha, -, h⟩ := exists_exact_classes_checked (E := decls.E) (dc := decls) checks_inv
    (resp h₀.sound h₀.typingWF h₀.respects) (.inl (by decide +kernel)) h₀
    (laws h₀.sound h₀.typingWF)
  rw [rep_same h₀.sound h₀.typingWF ha.sound ha.typingWF (admitting_same _ a)] at h
  exact ⟨_, ha.sound, _, ha.typingWF, ha.respects, h, fun vars qs hc =>
    assumption_of_classes ha.sound ha.typingWF hc (classDiscipline_of_admits
      ⟨rfl, coded_of ha.sound ha.respects ha.typingWF
        (Rules.extRespects_of_noExt (P := prog) ha.sound ha.respects rfl
          (Rules.eqvPropsWF_of_bool fun c f hse g tps ps pts r b hl => by
            rcases eq_of hse with rfl | rfl <;> simp [realFuns, setFuns, lookup_fun] at hl <;>
              obtain ⟨-, -, -, -, -, rfl⟩ := hl <;> rfl)) (resp ha.sound ha.typingWF ha.respects)⟩
      .refl fun _ T v hv => (h T v).1 hv)⟩

open Classical in
/-- An oracle that admits no closures in the program but those of literals. -/
noncomputable def oracle : Oracle := admitting fun P _ _ => decide (P ≠ prog)

open Classical in
theorem oracle_sound : oracle.Sound ∧
    oracle.TypingWF (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) := by
  have h0 : ∀ (t : Ty) (v : Value), (fun (P : Program) (_ : Ty) (_ : Value) => decide (P ≠ prog))
      (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) t v = true := by simp [prog]
  exact ⟨admitting_sound fun _ _ _ _ _ => rfl, (admitting_typingWF (fun _ _ _ _ _ => rfl) h0).toTypingWF⟩

/-- What the theorem asks can be satisfied by a program with sets of reals. -/
theorem assumption : QuotientAssumption (RepP oracle_sound.1 oracle_sound.2) oracle prog
    (fieldShapes prog) decls.A vars constraints :=
  assumption_of oracle_sound.1 oracle_sound.2 fun _ _ => by simp [oracle, admitting_admits]

end Inox.Quotient.RealProgram
