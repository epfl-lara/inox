/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ConstructedTypes
public import Inox.Quotient.SetProgram
import all Inox.Semantics

@[expose] public section


/-!
# A sort whose invariant asks for a non-empty set, and isn't answered

The values of the sort `Filled` hold a set, whose invariant is that it isn't included in the empty
one. The invariant is Boolean and calls the inclusion of sets, which reads their representations and
is answered. It isn't answered itself, so that the graph of the chosen members unfolds it where a
value is built (`unanswered`), as the lowering of a program does. The check accepts the program and
constraints that build such values (`checks`), so that the solver's assumption holds
(`assumption_of`), and what is built where the chosen members are read has its type (`built`).
-/

namespace Inox.Quotient.FilledProgram
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT)
open BagProgram (v sel T)
open SetProgram (I S STr SI names setFuns call2 set sum one empty elts shS shSTr)

abbrev Fl (t : Ty) : Ty := .ADTType "Filled" [t]

/-- `!subset(f.content, Set(Empty()))`. -/
def filledBody : Expr := .Not (call2 "subset" T (sel "f" "content")
  (.ADT "Set" [T] [.ADT "Empty" [T] []]))

/-- The functions and the sorts of the encoder of sets, with a sort of non-empty sets. -/
def prog : Program := .Program (.FunDef "filled" ["T"] ["f"] [Fl T] .BooleanType filledBody :: setFuns)
  [.Constructor "Filled" "Filled" [.Param "content" (S T)],
    .Constructor "Set" "Set" [.Param "elements" (STr T)],
    .Constructor "Sum" "SetTree" [.Param "sleft" (STr T), .Param "sright" (STr T)],
    .Constructor "One" "SetTree" [.Param "svalue" T], .Constructor "Empty" "SetTree" []]
  [.Sort "Filled" ["T"] (some "filled") none, .Sort "Set" ["T"] none (some "sameElements"),
    .Sort "SetTree" ["T"] none none] [] .NoFunctionEquality .TotalFunctions

/-- What is declared of the program: the laws of sets of integers and the types of the bodies. The
invariant is of the values that may not satisfy it. -/
def decls : Decls where
  cmp := ["Filled", "Set", "SetTree"]
  cmpS := ["Filled", "Set", "SetTree"]
  sigs := Sets.sigs names I (.base .int) ++
    [⟨"filled", [I], [.raw "Filled" [I]], .bool, false⟩,
      ⟨"treeContains", [I], [shSTr, .int], .bool, false⟩, ⟨"contains", [I], [shS, .int], .bool, false⟩,
      ⟨"remove", [I], [shSTr, .int], shSTr, false⟩,
      ⟨"treeDifference", [I], [shSTr, shSTr], shSTr, false⟩,
      ⟨"treeIntersect", [I], [shSTr, shSTr], shSTr, false⟩,
      ⟨"included", [I], [shSTr, shSTr], .bool, false⟩, ⟨"subset", [I], [shS, shS], .bool, false⟩]
  claws := Sets.claws names I (.base .int)
  cons := []
  ints := []
  reps := []
  data := []
  ans := [("treeContains", [I]), ("contains", [I]), ("treeDifference", [I]), ("treeIntersect", [I]),
    ("included", [I]), ("subset", [I])]
  opq := true

/-- The graph unfolds the invariant. -/
theorem unanswered : decls.A "filled" = none := by decide

def vars : List (Id × Ty) := [("f", Fl I), ("a", SI), ("n", I)]

/-- The constraints `Filled(a ++ {1}) == Filled({1} ++ a)` and `n in Filled(f.content -- a).content`. -/
def constraints : List Expr := [
  .Equals (.ADT "Filled" [I] [set (sum (elts "a") (sum empty (one 1)))])
    (.ADT "Filled" [I] [set (sum (sum empty (one 1)) (elts "a"))]),
  call2 "contains" I (.ADTSelector (.ADT "Filled" [I] [set (call2 "treeDifference" I
    (.ADTSelector (sel "f" "content") "elements") (elts "a"))]) "content") (v "n")]

set_option maxRecDepth 10000 in
/-- The program and the constraints pass the check. -/
theorem checks : decls.check prog vars constraints = true := by decide +kernel

/-- The functions that the invariant calls are first-order, and its results are Booleans. -/
def invs : InvDecls where
  fo := ["filled", "subset", "included", "treeContains"]
  ho := ["filled", "subset", "included", "treeContains"]
  un := ["filled", "subset", "included", "treeContains", "sameElements"]
  bools := ["filled"]

theorem checks_inv : checkInvs prog decls invs = true ∧ checkData decls.E prog invs = true := by
  decide +kernel

/-! ## The quotient of the program -/

theorem sets : Sets.Theory names prog where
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
    simp only [ctorSort, prog, lookup_ctor, names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, lookup_ctor, lookup_sort, names] at h ⊢
    grind

theorem eq_of {c f : Id} (h : sort_equality prog c = some f) : f = "sameElements" := by
  simp only [sort_equality, prog, lookup_ctor, lookup_sort] at h
  grind

theorem sortsCmp : SortsCmp decls.E prog := by
  have hc := checks
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  exact sortsCmp_ok hc.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.2

section
variable {O : Oracle} (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0)

/-- The quotient of the program. -/
def quots : List (QuotientPart O prog decls.E) := [Sets.part sets hO sortsCmp hT]

/-- The representations of the program, the trees of sets. -/
abbrev RepP : Id → List Ty → Value → Prop := RepOf (quots hO hT)

theorem apart : Apart (quots hO hT) := apart_of_nodup (show ["sameElements"].Nodup by decide)

theorem covered (c f : Id) (h : sort_equality prog c = some f) : ∃ p ∈ quots hO hT, p.eq = f :=
  ⟨_, .head _, (eq_of h).symm⟩

theorem sorted {f : Id} {θ : List Ty} {x : Value} :
    RepP hO hT f θ x → ∃ c, sort_equality prog c = some f :=
  repOf_sort fun p hp => by
    cases List.mem_singleton.1 hp
    exact ⟨"Set", rfl⟩

theorem laws : Laws O prog (RepP hO hT) := laws_of_parts (apart hO hT) (covered hO hT)

theorem rep_set (θ : List Ty) (x : Value) :
    RepP hO hT names.equals θ x ↔ Sets.Trees O prog names (RepP hO hT) θ x :=
  repOf_iff (apart hO hT) (p := Sets.part sets hO sortsCmp hT) (.head _)

/-- The representations are of the types that the program declares. -/
theorem may (f : Id) (θ : List Ty) (x : Value) (hx : RepP hO hT f θ x) : mayRep prog x = true := by
  refine repOf_all (Q := fun x => mayRep prog x = true) (fun p hp R θ x h => ?_) f θ x hx
  simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact (by cases (show Sets.Tree _ _ x from h) <;> rfl)

/-- The laws that are declared hold. -/
theorem declared : decls.Laws prog O (RepP hO hT) := by
  refine laws_of_entries hO (fun s hs hl => ?_)
    (Sets.claws_law sets hO (laws hO hT) (rep_set hO hT) rfl) (fun hm _ => by cases hm)
    (sorted hO hT) (may hO hT)
  simp only [decls, List.mem_append] at hs
  rcases hs with hs | hs
  · exact Sets.sigs_law sets hO (laws hO hT) (rep_set hO hT) rfl s hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hl

theorem disciplined : ReadDiscipline decls.E (decls.rules prog O) O prog (RepP hO hT) (SameTys O) :=
  discipline_of_opaque rfl

/-- What the solver assumes holds of the program and the constraints, whichever closures the oracle
admits, since these apply no function value. -/
theorem assumption_of :
    QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars constraints :=
  assumption_of_check checks hO hT (laws hO hT)
    (fun _ _ _ h => typed_of_parts (apart hO hT) (covered hO hT) h)
    (fun _ _ _ _ _ hc hx hy h => equal_of_parts (apart hO hT) (covered hO hT) hc hx hy h)
    (declared hO hT) (disciplined hO hT)

/-- A value that is built of a typed set where the chosen members are read, which unfolds the
invariant, satisfies it in the program, and has its type. -/
theorem built {X : Asm} {n : Int} {bs : List Binding} {x w : Value}
    (hX : X.Le (asmC (classGraph O prog (least O prog (fieldShapes prog) (RepP hO hT)) decls.A) O prog))
    (hx : O.has_type prog (.Env [] []) x SI = true)
    (hv : fconstructA X (classGraph O prog (least O prog (fieldShapes prog) (RepP hO hT)) decls.A)
      O prog n (.Env [] bs) "Filled" [I] [x] = .Ok w) :
    w = .ADTV "Filled" [I] [x] ∧ InvHolds O prog "Filled" [I] [x] ∧
      O.has_type prog (.Env [] []) w (Fl I) = true := by
  have ht : tag O [] [I] = [I] := by rw [tag, resolveAll_nil hO.toSoundRest]; rfl
  have := constructed_unfolded hT hO checks checks_inv.1 checks_inv.2 (laws hO hT)
    (fun _ _ _ h => typed_of_parts (apart hO hT) (covered hO hT) h) (declared hO hT)
    (disciplined hO hT) (.none _ _ rfl rfl) (fun _ => rfl) (choice_least hO (laws hO hT)) hX (ts := [SI]) hv (s := "Filled") rfl
    (by simp only [env_types, ht]; decide) (by simp only [env_types, ht]; decide +kernel)
    (by simp only [env_types, ht]; exact resolveAll_nil hO.toSoundRest _) rfl
    (by simp only [env_types, ht, ← fieldTysB_eq]; rfl) rfl
    (fun p m => by
      cases List.mem_singleton.1 m
      exact .inr ⟨_, _, hx, by simp only [env_types, QEquiv.resolveT_nil]; rfl⟩)
    (fun h => .inl (by cases h; rfl))
  simpa only [env_types, ht] using this

end

end Inox.Quotient.FilledProgram
