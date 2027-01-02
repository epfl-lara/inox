/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagQuotient
public import Inox.Quotient.Admits
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# A program with bags of the values of its own quotient satisfies the solver's assumption

The program is one that the encoder of bags gives: it has the functions and the sorts of the encoder,
as it emits them, next to a quotient of its own, the integers up to their sign. The constraints are
the encodings of operations on bags of such values. The program and the constraints pass the check
(`checks`), and its laws come from those of the encoder's bags (`Bag.sigs_law`, `Bag.claws_law`) and
from those of the program's own quotient, which are proved apart (`eqv_laws`, `square_law`).

The functions of bags are declared at one type of elements, as the check answers a function at one
list of type arguments.
-/

namespace Inox.Quotient.BagProgram
open Inox.Semantics Inox.Bridge

abbrev T : Ty := .TypeParameter "T"
abbrev B (t : Ty) : Ty := .ADTType "Bag" [t]
abbrev Tr (t : Ty) : Ty := .ADTType "BagTree" [t]
def v (x : Id) : Expr := .Variable x
def sel (x f : Id) : Expr := .ADTSelector (.Variable x) f
def tget (t : Ty) (a x : Expr) : Expr := .FunctionInvocation "treeGet" [t] [x, a]
def tsame (a b c : Expr) : Expr := .FunctionInvocation "sameOn" [T] [a, b, c]

/-- The bodies of the functions of bags. -/
def treeGetBody : Expr :=
  .IfExpr (.IsConstructor (v "t") "Node")
    (.Let "v1" (tget T (sel "t" "left") (v "x"))
      (.Let "v2" (tget T (sel "t" "right") (v "x"))
        (.IfExpr (.Equals (sel "t" "op") (.IntegerLiteral 0))
          (.Plus (v "v1") (v "v2"))
          (.IfExpr (.Equals (sel "t" "op") (.IntegerLiteral 1))
            (.IfExpr (.LessEquals (v "v1") (v "v2")) (.IntegerLiteral 0) (.Minus (v "v1") (v "v2")))
            (.IfExpr (.LessEquals (v "v1") (v "v2")) (v "v1") (v "v2"))))))
    (.IfExpr (.And [.IsConstructor (v "t") "Elem", .Equals (sel "t" "key") (v "x")])
      (sel "t" "value") (.IntegerLiteral 0))

def sameBody : Expr :=
  .IfExpr (.IsConstructor (v "keys") "Node")
    (.And [tsame (sel "keys" "left") (v "b1") (v "b2"),
      tsame (sel "keys" "right") (v "b1") (v "b2")])
    (.IfExpr (.IsConstructor (v "keys") "Elem")
      (.Equals (tget T (v "b1") (sel "keys" "key")) (tget T (v "b2") (sel "keys" "key")))
      (.BooleanLiteral true))

/-- The type of the result of `equals`, which says what it decides. -/
def equalsType : Ty := .RefinementType "res" .BooleanType (.Equals (v "res")
  (.Forall [.Param "x" T] (.Equals (tget T (v "b1") (v "x")) (tget T (v "b2") (v "x")))))

/-- The integers up to their sign, and a function of them. -/
abbrev Z : Ty := .ADTType "Z" []
def eqvBody : Expr := .Equals (.Times (v "x") (v "x")) (.Times (v "y") (v "y"))
def squareBody : Expr := .Times (v "x") (v "x")

/-- The functions, the constructors and the sorts of the encoder of bags. -/
def bagFuns : List FunDef :=
  [.FunDef "get" ["T"] ["bag", "x"] [B T, T] .IntegerType (tget T (sel "bag" "tree") (v "x")),
    .FunDef "treeGet" ["T"] ["x", "t"] [T, Tr T] .IntegerType treeGetBody,
    .FunDef "sameOn" ["T"] ["keys", "b1", "b2"] [Tr T, Tr T, Tr T] .BooleanType sameBody,
    .FunDef "equals" ["T"] ["b1", "b2"] [Tr T, Tr T] equalsType
      (.And [tsame (v "b1") (v "b1") (v "b2"), tsame (v "b2") (v "b1") (v "b2")]),
    .FunDef "inv" ["T"] ["bag"] [Tr T] .BooleanType
      (.Or [.Not (.IsConstructor (v "bag") "Elem"),
        .GreaterEquals (sel "bag" "value") (.IntegerLiteral 0)])]
def bagCtors : List Constructor :=
  [.Constructor "Bag" "Bag" [.Param "tree" (Tr T)],
    .Constructor "Node" "BagTree" [.Param "op" .IntegerType, .Param "left" (Tr T),
      .Param "right" (Tr T)],
    .Constructor "Elem" "BagTree" [.Param "key" T, .Param "value" .IntegerType],
    .Constructor "Leaf" "BagTree" []]
def bagSorts : List ADTSort :=
  [.Sort "Bag" ["T"] none (some "equals"), .Sort "BagTree" ["T"] (some "inv") none]

/-- The encoder's functions and sorts of bags, and those of the program. -/
def prog : Program := .Program
  (.FunDef "eqv" [] ["x", "y"] [.IntegerType, .IntegerType] .BooleanType eqvBody ::
    .FunDef "square" [] ["x"] [.IntegerType] .IntegerType squareBody :: bagFuns)
  (.Constructor "abs" "Z" [.Param "rep" .IntegerType] :: bagCtors)
  (.Sort "Z" [] none (some "eqv") :: bagSorts) [] .NoFunctionEquality .TotalFunctions

/-- The type of bags of these integers, and their fields. -/
abbrev BZ : Ty := B Z
abbrev shZ : ST := .sh (.adt "Z" [])
abbrev shB : ST := .sh (.adt "Bag" [Z])
abbrev shT : ST := .sh (.adt "BagTree" [Z])

/-- The names of the encoder. -/
def names : Bags.Names where
  bag := "BagTree"
  wbag := "Bag"
  wrap := "Bag"
  tree := "tree"
  node := "Node"
  elem := "Elem"
  leaf := "Leaf"
  op := "op"
  left := "left"
  right := "right"
  key := "key"
  value := "value"
  get := "treeGet"
  T := "T"
  b := "t"
  x := "x"
  v1 := "v1"
  v2 := "v2"

/-- What is declared of the program: the laws of bags and those of its own quotient, whose
representations are integers, and the types of the bodies. -/
def decls : Decls where
  cmp := ["Bag", "BagTree", "Z"]
  cmpS := ["Bag", "BagTree", "Z"]
  sigs := Bag.sigs names "equals" "inv" Z (.adt "Z" []) ++
    [⟨"square", [], [.rep "eqv" []], .int, true⟩, ⟨"square", [], [.int], .int, false⟩,
      ⟨"get", [Z], [shB, shZ], .int, false⟩, ⟨"treeGet", [Z], [shZ, shT], .int, false⟩,
      ⟨"sameOn", [Z], [shT, shT, shT], .bool, false⟩, ⟨"inv", [Z], [shT], .bool, false⟩]
  claws := Bag.claws names "equals" Z (.adt "Z" [])
  cons := []
  ints := []
  reps := [("eqv", [], .int)]
  data := []
  ans := [("treeGet", [Z]), ("get", [Z]), ("inv", [Z]), ("square", [])]

/-- The integer `n` up to its sign, and the trees that the encoder makes of bags. -/
def z (n : Int) : Expr := .ADT "abs" [] [.IntegerLiteral n]
def node (op : Int) (a b : Expr) : Expr := .ADT "Node" [Z] [.IntegerLiteral op, a, b]
def leaf : Expr := .ADT "Leaf" [Z] []
def elem (a b : Expr) : Expr :=
  .IfExpr (.GreaterThan b (.IntegerLiteral 0)) (.ADT "Elem" [Z] [a, b]) leaf

def vars : List (Id × Ty) := [("p", BZ), ("r", BZ), ("i", Z), ("n", .IntegerType)]

/-- The encodings of the constraints `p + (-1) == r`, where `-1` is the integer up to its sign,
`multiplicity(1, p -- r) <= square(i)`, `Bag(i -> n, 2 -> 3) == p` and
`multiplicity(i, if (p == r) p else r) == get(p, i)`. -/
def constraints : List Expr := [
  .Equals (.ADT "Bag" [Z] [node 0 (sel "p" "tree") (.ADT "Elem" [Z] [z (-1), .IntegerLiteral 1])])
    (v "r"),
  .LessEquals (tget Z (node 1 (sel "p" "tree") (sel "r" "tree")) (z 1))
    (.FunctionInvocation "square" [] [sel "i" "rep"]),
  .Equals (.ADT "Bag" [Z] [.IfExpr (.Or [.Equals (z 2) (v "i")])
    (node 0 leaf (elem (z 2) (.IntegerLiteral 3)))
    (node 0 (node 0 leaf (elem (z 2) (.IntegerLiteral 3))) (elem (v "i") (v "n")))]) (v "p"),
  .Equals (tget Z (.IfExpr (.Equals (v "p") (v "r")) (sel "p" "tree") (sel "r" "tree")) (v "i"))
    (.FunctionInvocation "get" [Z] [v "p", v "i"])]

set_option maxRecDepth 10000 in
/-- The program and the constraints pass the check. -/
theorem checks : decls.check prog vars constraints = true := by decide +kernel

/-! ## The definitions of the program -/

theorem theory : Bag.Theory names "equals" "b1" "b2" "inv" "bag" prog where
  names := by constructor <;> decide
  bags := ⟨⟨_, _, rfl⟩, rfl, rfl⟩
  sort := ⟨⟨_, _, rfl⟩, rfl, rfl⟩
  wrap := ⟨rfl, rfl⟩
  equals := ⟨"sameOn", "keys", "b1", "b2", by decide, by decide, by decide, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  params := by decide
  trees := by
    intro c h
    simp only [ctorSort, prog, bagCtors, lookup_ctor, names] at h ⊢
    grind
  unique := by
    intro c h
    simp only [sort_equality, prog, bagCtors, bagSorts, lookup_ctor, lookup_sort, names] at h ⊢
    grind

theorem eq_of {c f : Id} (h : sort_equality prog c = some f) : f = "eqv" ∨ f = "equals" := by
  simp only [sort_equality, prog, bagCtors, bagSorts, lookup_ctor, lookup_sort] at h
  grind

theorem eq_eqv {c : Id} (h : sort_equality prog c = some "eqv") : c = "abs" := by
  simp only [sort_equality, prog, bagCtors, bagSorts, lookup_ctor, lookup_sort] at h
  grind

/-! ## The laws of the program's own quotient -/

/-- The representations of the integers up to their sign. -/
def Rep (x : Value) : Prop := ∃ n, x = .IntV n

section
variable {O : Oracle} (hO : O.Sound)
include hO

theorem eqv_call (tps : List Ty) (a b : Int) {n : Int} (hn : 0 < n) :
    call O prog false n "eqv" tps [] [.IntV a, .IntV b] = .Ok (.BoolV (decide (a * a = b * b))) := by
  rw [call]
  simp [show ¬ n ≤ 0 by omega, prog, lookup_fun, bind_all, eqvBody, v, eval, lookup_var, env_vars,
    hO.value_eq, arith_times]

theorem eqv_iff {tps : List Ty} {a b : Int} :
    (∃ n, call O prog false n "eqv" tps [] [.IntV a, .IntV b] = .Ok (.BoolV true)) ↔
      a * a = b * b := by
  constructor
  · rintro ⟨n, h⟩
    by_cases hn : 0 < n
    · rw [eqv_call hO _ _ _ hn] at h; simpa using h
    · rw [call] at h; simp [show n ≤ 0 by omega] at h
  · intro h; exact ⟨1, by rw [eqv_call hO _ _ _ (by omega), decide_eq_true h]⟩

theorem eqv_laws : LawsAt O prog "eqv" fun _ => Rep where
  total := by rintro tps _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨1, _, eqv_call hO _ _ _ (by omega)⟩
  refl := by rintro tps _ ⟨a, rfl⟩; exact (eqv_iff hO).2 rfl
  symm := by
    rintro tps _ _ n ⟨a, rfl⟩ ⟨b, rfl⟩ h; exact (eqv_iff hO).2 ((eqv_iff hO).1 ⟨n, h⟩).symm
  trans := by
    rintro tps _ _ _ n m ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ h h'
    exact (eqv_iff hO).2 (((eqv_iff hO).1 ⟨n, h⟩).trans ((eqv_iff hO).1 ⟨m, h'⟩))

/-- The representations of the values of the program's own quotient are integers. -/
theorem typed_rep {P0 : Program} (hT : O.TypingWF P0) {E : Bool → Id → Bool} {tps : List Ty}
    {x : Value} (h : TypedRep (CmpArgs E) O prog "eqv" tps x) : Rep x := by
  obtain ⟨-, c, env, s, args, h1, h2⟩ := h
  obtain rfl := eq_eqv h1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [Intended.resolveT, erase] at h3
  generalize erase_all (Intended.resolveA (env_types env) args) = θ at h3
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    simp only [fieldTys, prog, bagCtors, bagSorts, lookup_ctor, lookup_sort] at hf
    simp [param_types, Intended.resolveA, Intended.resolveT, erase_all, erase] at hf
    subst hf
    have h4 := he (x, .IntegerType) (by simp)
    cases h4 with | prim h4 =>
    cases x <;> simp only [prim_has_type, Bool.false_eq_true] at h4
    exact ⟨_, rfl⟩

omit hO in
theorem sortsCmp : SortsCmp decls.E prog := by
  have hc := checks
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  exact sortsCmp_ok hc.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.2

variable {P0 : Program} (hT : O.TypingWF P0)

/-- The program's own quotient, whose representations are integers. -/
def own : QuotientPart O prog decls.E :=
  .const "eqv" (fun _ => Rep) (eqv_laws hO) (fun _ _ => typed_rep hO hT) (by
    rintro tps _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨m, h⟩
    have := h m (Int.le_refl _)
    dsimp only at this
    rw [hO.value_eq] at this
    exact (eqv_iff hO).2 (by simp at this; rw [this]))

/-- The quotients of the program. -/
def quots : List (QuotientPart O prog decls.E) := [own hO hT, Bag.part theory hO sortsCmp hT]

/-- The representations of the program: integers and the trees of bags. -/
abbrev RepP : Id → List Ty → Value → Prop := RepOf (quots hO hT)

theorem apart : Apart (quots hO hT) :=
  apart_of_nodup (show ["eqv", "equals"].Nodup by decide)

theorem covered (c f : Id) (h : sort_equality prog c = some f) : ∃ p ∈ quots hO hT, p.eq = f := by
  rcases eq_of h with rfl | rfl
  · exact ⟨_, .head _, rfl⟩
  · exact ⟨_, .tail _ (.head _), rfl⟩

theorem sorted {f : Id} {θ : List Ty} {x : Value} :
    RepP hO hT f θ x → ∃ c, sort_equality prog c = some f :=
  repOf_sort fun p hp => by
    simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨"abs", rfl⟩
    · exact ⟨"Bag", rfl⟩

theorem laws : Laws O prog (RepP hO hT) := laws_of_parts (apart hO hT) (covered hO hT)

theorem rep_own (θ : List Ty) (x : Value) : RepP hO hT "eqv" θ x ↔ Rep x :=
  repOf_iff (apart hO hT) (p := own hO hT) (.head _)

theorem rep_bag (θ : List Ty) (x : Value) :
    RepP hO hT "equals" θ x ↔ Bag.Trees O prog names (RepP hO hT) θ x :=
  repOf_iff (apart hO hT) (p := Bag.part theory hO sortsCmp hT) (.tail _ (.head _))

theorem square_law : LawAt decls prog O (RepP hO hT)
    ⟨"square", [], [.rep "eqv" []], .int, true⟩ := by
  intro vs vs' n tps tys tps' tys' w h _ _ hw
  cases h with | cons h1 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := r_rep.1 h1
  obtain ⟨a, rfl⟩ := (rep_own hO hT _ _).1 hx
  obtain ⟨b, rfl⟩ := (rep_own hO hT _ _).1 hy
  have ev : ∀ (c : Int) tps tys, Ev (fun n => fcall noGraph O prog n "square" tps tys [.IntV c])
      (.IntV (c * c)) := fun c tps tys => ⟨1, fun n hn => by
    dsimp only
    rw [fcallA]
    simp [show ¬ n ≤ 0 by omega, prog, lookup_fun, bind_all, squareBody, v, fevalA, lookup_var,
      env_vars, arith_times]⟩
  cases (ev a tps tys).det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hw
  exact ⟨_, ev b tps' tys', (eqv_iff hO).1 e ▸ r_intV hO _⟩

/-- The representations are of the types that the program declares. -/
theorem may (f : Id) (θ : List Ty) (x : Value) (hx : RepP hO hT f θ x) : mayRep prog x = true := by
  refine repOf_all (Q := fun x => mayRep prog x = true) (fun p hp R θ x h => ?_) f θ x hx
  simp only [quots, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨a, rfl⟩ := h; rfl
  · exact (by cases (show Bag.Tree _ _ x from h) <;> rfl)

/-- The laws that are declared hold. -/
theorem declared : decls.Laws prog O (RepP hO hT) := by
  refine laws_of_entries hO (fun s hs hl => ?_)
    (Bag.claws_law theory hO (laws hO hT) rfl (rep_bag hO hT)) (fun {g θ T x y} hm h => ?_)
    (sorted hO hT) (may hO hT)
  · simp only [decls, List.mem_append] at hs
    rcases hs with hs | hs
    · exact Bag.sigs_law theory hO (laws hO hT) rfl (rep_bag hO hT) s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact square_law hO hT
      all_goals cases hl
  · simp only [decls, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨a, rfl, rfl⟩ := r_int hO h
    exact ⟨(rep_own hO hT _ _).2 ⟨a, rfl⟩, (rep_own hO hT _ _).2 ⟨a, rfl⟩, (eqv_iff hO).2 rfl⟩

/-- What the solver assumes holds of the program and the constraints, for an oracle that admits
no closures in the program but those of literals. -/
theorem assumption_of (ha : ∀ t v, O.admits prog t v = false) :
    QuotientAssumption (RepP hO hT) O prog (fieldShapes prog) decls.A vars constraints :=
  assumption_of_check checks hO hT (laws hO hT)
    (fun _ _ _ h => typed_of_parts (apart hO hT) (covered hO hT) h)
    (fun _ _ _ _ _ hc hx hy h => equal_of_parts (apart hO hT) (covered hO hT) hc hx hy h)
    (declared hO hT) (discipline_of_admits .refl fun _ T v ts u _ _ h => by rw [ha] at h; cases h)

end

open Classical in
/-- An oracle that admits no closures in the program but those of literals. -/
noncomputable def oracle : Oracle := admitting fun P _ _ => decide (P ≠ prog)

open Classical in
theorem oracle_sound : oracle.Sound ∧
    oracle.TypingWF (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) := by
  have h0 : ∀ (t : Ty) (v : Value), (fun (P : Program) (_ : Ty) (_ : Value) => decide (P ≠ prog))
      (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions) t v = true := by simp [prog]
  exact ⟨admitting_sound fun _ _ _ _ _ => rfl, (admitting_typingWF (fun _ _ _ _ _ => rfl) h0).toTypingWF⟩

/-- What the theorem asks can be satisfied by a program with bags of the values of a quotient. -/
theorem assumption : QuotientAssumption (RepP oracle_sound.1 oracle_sound.2) oracle prog
    (fieldShapes prog) decls.A vars constraints :=
  assumption_of oracle_sound.1 oracle_sound.2 fun _ _ => by simp [oracle, admitting_admits]

end Inox.Quotient.BagProgram
