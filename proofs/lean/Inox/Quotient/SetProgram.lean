/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagProgram
public import Inox.Quotient.SetQuotient
import all Inox.Semantics

@[expose] public section


/-!
# A program with bags of sets satisfies the solver's assumption

The program is one that the encoders of sets and of bags give: it has the functions and the sorts of
both, as they emit them, and its constraints are the encodings of operations on sets of integers and
on bags of such sets. Two sets are equal when they have the same elements, so that the elements of
the bags are compared by the equivalence of another quotient. The program and the constraints pass
the check (`checks`), and its laws come from those of the two encoders (`Sets.part`, `Bag.part`),
which are proved apart.
-/

namespace Inox.Quotient.SetProgram
open Inox.Semantics Inox.Bridge
open BagProgram (v sel T B Tr tget node leaf elem)

abbrev I : Ty := .IntegerType
/-- The type of the sets of `t`, and that of their trees. -/
abbrev S (t : Ty) : Ty := .ADTType "Set" [t]
abbrev STr (t : Ty) : Ty := .ADTType "SetTree" [t]
abbrev SI : Ty := S I
abbrev BS : Ty := B SI

/-- The names of the encoder of sets. -/
def names : Sets.Names where
  set := "Set"
  wrap := "Set"
  tree := "elements"
  sort := "SetTree"
  sum := "Sum"
  elem := "One"
  leaf := "Empty"
  left := "sleft"
  right := "sright"
  value := "svalue"
  contains := "treeContains"
  remove := "remove"
  diff := "treeDifference"
  inter := "treeIntersect"
  included := "included"
  equals := "sameElements"
  T := "T"
  s := "s"
  x := "x"
  s1 := "s1"
  s2 := "s2"
  elems := "elems"

/-- A call of a function of sets of `t`. -/
def call2 (f : Id) (t : Ty) (a b : Expr) : Expr := .FunctionInvocation f [t] [a, b]

/-- The types of the results of `equals` and `subset`, which say what these decide. -/
def equalsType : Ty := .RefinementType "res" .BooleanType (.Equals (v "res")
  (.Forall [.Param "y" T] (.Equals (call2 "treeContains" T (v "s1") (v "y"))
    (call2 "treeContains" T (v "s2") (v "y")))))
def subsetType : Ty := .RefinementType "res" .BooleanType (.Equals (v "res")
  (.Forall [.Param "y" T] (.Implies (call2 "contains" T (v "s1") (v "y"))
    (call2 "contains" T (v "s2") (v "y")))))

/-- The functions of the encoder of sets. -/
def setFuns : List FunDef :=
  [.FunDef "treeContains" ["T"] ["s", "x"] [STr T, T] .BooleanType (Sets.containsBody names),
    .FunDef "contains" ["T"] ["s", "x"] [S T, T] .BooleanType
      (call2 "treeContains" T (sel "s" "elements") (v "x")),
    .FunDef "remove" ["T"] ["s", "x"] [STr T, T] (STr T) (Sets.removeBody names),
    .FunDef "treeDifference" ["T"] ["s1", "s2"] [STr T, STr T] (STr T) (Sets.diffBody names),
    .FunDef "treeIntersect" ["T"] ["s1", "s2"] [STr T, STr T] (STr T) (Sets.interBody names),
    .FunDef "included" ["T"] ["elems", "s"] [STr T, STr T] .BooleanType (Sets.includedBody names),
    .FunDef "sameElements" ["T"] ["s1", "s2"] [STr T, STr T] equalsType (Sets.equalsBody names),
    .FunDef "subset" ["T"] ["s1", "s2"] [S T, S T] subsetType
      (call2 "included" T (sel "s1" "elements") (sel "s2" "elements"))]

/-- The functions and the sorts of both encoders. -/
def prog : Program := .Program (setFuns ++ BagProgram.bagFuns)
  ([.Constructor "Set" "Set" [.Param "elements" (STr T)],
    .Constructor "Sum" "SetTree" [.Param "sleft" (STr T), .Param "sright" (STr T)],
    .Constructor "One" "SetTree" [.Param "svalue" T], .Constructor "Empty" "SetTree" []] ++
    BagProgram.bagCtors)
  ([.Sort "Set" ["T"] none (some "sameElements"), .Sort "SetTree" ["T"] none none] ++
    BagProgram.bagSorts) [] .NoFunctionEquality .TotalFunctions

abbrev shS : ST := .sh (.adt "Set" [I])
abbrev shSTr : ST := .sh (.adt "SetTree" [I])
abbrev shB : ST := .sh (.adt "Bag" [SI])
abbrev shT : ST := .sh (.adt "BagTree" [SI])

/-- What is declared of the program: the laws of sets of integers and of bags of these, and the types
of the bodies. -/
def decls : Decls where
  cmp := ["Set", "SetTree", "Bag", "BagTree"]
  cmpS := ["Set", "SetTree", "Bag", "BagTree"]
  sigs := Sets.sigs names I (.base .int) ++
    (Bag.sigs BagProgram.names "equals" "inv" SI (.adt "Set" [I]) ++
    [⟨"treeContains", [I], [shSTr, .int], .bool, false⟩, ⟨"contains", [I], [shS, .int], .bool, false⟩,
      ⟨"remove", [I], [shSTr, .int], shSTr, false⟩,
      ⟨"treeDifference", [I], [shSTr, shSTr], shSTr, false⟩,
      ⟨"treeIntersect", [I], [shSTr, shSTr], shSTr, false⟩,
      ⟨"included", [I], [shSTr, shSTr], .bool, false⟩, ⟨"subset", [I], [shS, shS], .bool, false⟩,
      ⟨"get", [SI], [shB, shS], .int, false⟩, ⟨"treeGet", [SI], [shS, shT], .int, false⟩,
      ⟨"sameOn", [SI], [shT, shT, shT], .bool, false⟩, ⟨"inv", [SI], [shT], .bool, false⟩])
  claws := Sets.claws names I (.base .int) ++ Bag.claws BagProgram.names "equals" SI (.adt "Set" [I])
  cons := []
  ints := []
  reps := []
  data := []
  ans := [("treeContains", [I]), ("contains", [I]), ("treeDifference", [I]), ("treeIntersect", [I]),
    ("included", [I]), ("subset", [I]), ("treeGet", [SI]), ("get", [SI]), ("inv", [SI])]
  opq := true

/-- The trees that the encoders make of sets and bags. -/
def set (t : Expr) : Expr := .ADT "Set" [I] [t]
def sum (a b : Expr) : Expr := .ADT "Sum" [I] [a, b]
def one (n : Int) : Expr := .ADT "One" [I] [.IntegerLiteral n]
def empty : Expr := .ADT "Empty" [I] []
def elts (x : Id) : Expr := sel x "elements"
def bnode (op : Int) (a b : Expr) : Expr := .ADT "Node" [SI] [.IntegerLiteral op, a, b]

def vars : List (Id × Ty) := [("p", BS), ("a", SI), ("b", SI), ("n", I)]

/-- The encodings of the constraints `a ++ {1, 2} == {2, 1} ++ b`, `(a -- b) & {1} subset b`,
`n in (a & b)` and `multiplicity({2, 1}, p + {1, 2}) == multiplicity(a, p) + 1`. -/
def constraints : List Expr := [
  .Equals (set (sum (elts "a") (sum (sum empty (one 1)) (one 2))))
    (set (sum (sum (sum empty (one 2)) (one 1)) (elts "b"))),
  .FunctionInvocation "subset" [I] [set (call2 "treeIntersect" I
    (call2 "treeDifference" I (elts "a") (elts "b")) (sum empty (one 1))), v "b"],
  call2 "treeContains" I (call2 "treeIntersect" I (elts "a") (elts "b")) (v "n"),
  .Equals (tget SI (bnode 0 (sel "p" "tree") (.ADT "Elem" [SI]
      [set (sum (sum empty (one 1)) (one 2)), .IntegerLiteral 1])) (set (sum (sum empty (one 2)) (one 1))))
    (.Plus (tget SI (sel "p" "tree") (v "a")) (.IntegerLiteral 1))]

set_option maxRecDepth 10000 in
/-- The program and the constraints pass the check. -/
theorem checks : decls.check prog vars constraints = true := by decide +kernel

/-! ## The definitions of the program -/

theorem sets : Sets.Theory names prog where
  names := by constructor <;> decide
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
    simp only [ctorSort, prog, BagProgram.bagCtors, List.cons_append, List.nil_append, lookup_ctor,
      names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, BagProgram.bagCtors, BagProgram.bagSorts, List.cons_append,
      List.nil_append, lookup_ctor, lookup_sort, names] at h ⊢
    grind

theorem bags : Bag.Theory BagProgram.names "equals" "b1" "b2" "inv" "bag" prog where
  names := BagProgram.theory.names
  bags := ⟨⟨_, _, rfl⟩, rfl, rfl⟩
  sort := ⟨⟨_, _, rfl⟩, rfl, rfl⟩
  wrap := ⟨rfl, rfl⟩
  equals := ⟨"sameOn", "keys", "b1", "b2", by decide, by decide, by decide, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  params := by decide
  trees := by
    intro c h
    simp only [ctorSort, prog, BagProgram.bagCtors, List.cons_append, List.nil_append, lookup_ctor,
      BagProgram.names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, BagProgram.bagCtors, BagProgram.bagSorts, List.cons_append,
      List.nil_append, lookup_ctor, lookup_sort, BagProgram.names] at h ⊢
    grind

theorem eq_of {c f : Id} (h : sort_equality prog c = some f) : f = "sameElements" ∨ f = "equals" := by
  simp only [sort_equality, prog, BagProgram.bagCtors, BagProgram.bagSorts, List.cons_append,
    List.nil_append, lookup_ctor, lookup_sort] at h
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
  [Sets.part sets hO sortsCmp hT, Bag.part bags hO sortsCmp hT]

/-- The representations of the program, the trees of sets and of bags. -/
abbrev RepP : Id → List Ty → Value → Prop := RepOf (quots hO hT)

theorem apart : Apart (quots hO hT) :=
  apart_of_nodup (show ["sameElements", "equals"].Nodup by decide)

theorem covered (c f : Id) (h : sort_equality prog c = some f) : ∃ p ∈ quots hO hT, p.eq = f := by
  rcases eq_of h with rfl | rfl
  · exact ⟨_, .head _, rfl⟩
  · exact ⟨_, .tail _ (.head _), rfl⟩

theorem sorted {f : Id} {θ : List Ty} {x : Value} :
    RepP hO hT f θ x → ∃ c, sort_equality prog c = some f :=
  repOf_sort fun p hp => by
    simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨"Set", rfl⟩
    · exact ⟨"Bag", rfl⟩

theorem laws : Laws O prog (RepP hO hT) := laws_of_parts (apart hO hT) (covered hO hT)

theorem rep_set (θ : List Ty) (x : Value) :
    RepP hO hT names.equals θ x ↔ Sets.Trees O prog names (RepP hO hT) θ x :=
  repOf_iff (apart hO hT) (p := Sets.part sets hO sortsCmp hT) (.head _)

theorem rep_bag (θ : List Ty) (x : Value) :
    RepP hO hT "equals" θ x ↔ Bag.Trees O prog BagProgram.names (RepP hO hT) θ x :=
  repOf_iff (apart hO hT) (p := Bag.part bags hO sortsCmp hT) (.tail _ (.head _))

/-- The representations are of the types that the program declares. -/
theorem may (f : Id) (θ : List Ty) (x : Value) (hx : RepP hO hT f θ x) : mayRep prog x = true := by
  refine repOf_all (Q := fun x => mayRep prog x = true) (fun p hp R θ x h => ?_) f θ x hx
  simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by cases (show Sets.Tree _ _ x from h) <;> rfl)
  · exact (by cases (show Bag.Tree _ _ x from h) <;> rfl)

/-- The laws that are declared hold. -/
theorem declared : decls.Laws prog O (RepP hO hT) := by
  refine laws_of_entries hO (fun s hs hl => ?_) (fun p hp => ?_) (fun hm _ => by cases hm)
    (sorted hO hT) (may hO hT)
  · simp only [decls, List.mem_append] at hs
    rcases hs with hs | hs | hs
    · exact Sets.sigs_law sets hO (laws hO hT) (rep_set hO hT) rfl s hs
    · exact Bag.sigs_law bags hO (laws hO hT) rfl (rep_bag hO hT) s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl
  · rcases List.mem_append.1 hp with hp | hp
    · exact Sets.claws_law sets hO (laws hO hT) (rep_set hO hT) rfl p hp
    · exact Bag.claws_law bags hO (laws hO hT) rfl (rep_bag hO hT) p hp

/-- What the solver assumes holds of the program and the constraints, whichever closures the oracle
admits, since these apply no function value. -/
theorem assumption_of :
    QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars constraints :=
  assumption_of_check_opaque checks rfl hO hT (laws hO hT)
    (fun _ _ _ h => typed_of_parts (apart hO hT) (covered hO hT) h)
    (fun _ _ _ _ _ hc hx hy h => equal_of_parts (apart hO hT) (covered hO hT) hc hx hy h)
    (declared hO hT)

end

/-- An oracle that admits every closure in every program. -/
noncomputable def oracle : Oracle := admitting fun _ _ _ => true

theorem oracle_sound : oracle.Sound ∧
    oracle.TypingWF (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) :=
  ⟨admitting_sound fun _ _ _ _ _ => rfl, (admitting_typingWF (fun _ _ _ _ _ => rfl) fun _ _ => rfl).toTypingWF⟩

/-- What the theorem asks can be satisfied by a program with bags of sets. -/
theorem assumption : QuotientAssumption (RepP oracle_sound.1 oracle_sound.2) oracle prog
    (fieldShapes prog) decls.A vars constraints :=
  assumption_of oracle_sound.1 oracle_sound.2

end Inox.Quotient.SetProgram
