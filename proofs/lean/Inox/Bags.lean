/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.MonoAll
public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
The encoder of bags (`inox.solvers.theories.BagEncoder`), in the semantics of Inox.

The encoder makes a bag the class of a tree of the datatype

    BagTree[T] = Node(op: BigInt, left: BagTree[T], right: BagTree[T]) | Elem(key: T, value: BigInt) | Leaf

under the equivalence `equals` of the trees with the same multiplicities: a bag is a value
`Bag(tree)` of the quotient sort `Bag[T]`, whose equality is `equals` (`HasWrap`). Its
operations are constructors of trees: the empty bag is `Leaf`, a union, a difference and an
intersection are `Node`s of the operations 0, 1 and another of the trees of their operands, and
adding an element to a bag is the union with an `Elem`. The multiplicity of an element is the
function `treeGet` of the encoder on the tree of the bag, which the certificate checkers check
the source definition of (`Inox.Encoders`). Here `get` names `treeGet`.

This file states what `get` computes: `Mult` is the multiplicity of an element in a value of
that datatype, and `get_eval` shows that a call of `get` evaluates to it, in any program that
has the encoder's datatype and function. It then relates the datatype to the bags of the
semantics: `Enc` says that a value encodes a bag, each element having the same multiplicity in
both, and the constructors that the encoder makes of the operations of bags encode their
results (`enc_empty`, `enc_add`, `enc_union`, `enc_difference` and `enc_intersection`), so that
`get` evaluates to the multiplicities of the bag (`enc_get`).
-/

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

namespace Inox.Bags

open Inox.Semantics

/-- The names of the encoder: of its datatype, of its function `get`, and of the parameters and
local variables of `get`. -/
structure Names where
  bag : Id
  wbag : Id
  wrap : Id
  tree : Id
  node : Id
  elem : Id
  leaf : Id
  op : Id
  left : Id
  right : Id
  key : Id
  value : Id
  get : Id
  T : Id
  b : Id
  x : Id
  v1 : Id
  v2 : Id

/-- The names are those of distinct constructors and variables. -/
structure Names.Distinct (N : Names) : Prop where
  node_elem : N.node ≠ N.elem
  node_leaf : N.node ≠ N.leaf
  elem_leaf : N.elem ≠ N.leaf
  op_left : N.op ≠ N.left
  op_right : N.op ≠ N.right
  left_right : N.left ≠ N.right
  key_value : N.key ≠ N.value
  b_x : N.b ≠ N.x
  b_v1 : N.b ≠ N.v1
  b_v2 : N.b ≠ N.v2
  x_v1 : N.x ≠ N.v1
  x_v2 : N.x ≠ N.v2
  v1_v2 : N.v1 ≠ N.v2
  wrap_node : N.wrap ≠ N.node
  wrap_elem : N.wrap ≠ N.elem
  wrap_leaf : N.wrap ≠ N.leaf

/-- The body of `get`, as the encoder defines it. -/
def getBody (N : Names) : Expr :=
  let b := Expr.Variable N.b
  let x := Expr.Variable N.x
  let v1 := Expr.Variable N.v1
  let v2 := Expr.Variable N.v2
  let T := Ty.TypeParameter N.T
  .IfExpr (.IsConstructor b N.node)
    (.Let N.v1 (.FunctionInvocation N.get [T] [x, .ADTSelector b N.left])
      (.Let N.v2 (.FunctionInvocation N.get [T] [x, .ADTSelector b N.right])
        (.IfExpr (.Equals (.ADTSelector b N.op) (.IntegerLiteral 0))
          (.Plus v1 v2)
          (.IfExpr (.Equals (.ADTSelector b N.op) (.IntegerLiteral 1))
            (.IfExpr (.LessEquals v1 v2) (.IntegerLiteral 0) (.Minus v1 v2))
            (.IfExpr (.LessEquals v1 v2) v1 v2)))))
    (.IfExpr (.And [.IsConstructor b N.elem, .Equals (.ADTSelector b N.key) x])
      (.ADTSelector b N.value)
      (.IntegerLiteral 0))

/-- The program has the constructors of the encoder's datatype and its function `get`. -/
def HasBags (N : Names) : Program → Prop
  | .Program fs cs _ _ _ _ =>
    (∃ pts r, lookup_fun fs N.get = .Ok (.FunDef N.get [N.T] [N.x, N.b] pts r (getBody N))) ∧
    lookup_ctor cs N.node = .Ok (.Constructor N.node N.bag
      [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
       .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) ∧
    lookup_ctor cs N.elem = .Ok (.Constructor N.elem N.bag
      [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType])

/-- The multiplicity that the node of the operation `op` gives to an element of the
multiplicities `m1` and `m2` in its operands. -/
def combine (op m1 m2 : Int) : Int :=
  if op = 0 then m1 + m2
  else if op = 1 then (if m1 ≤ m2 then 0 else m1 - m2)
  else (if m1 ≤ m2 then m1 else m2)

/-- `Mult O P N t x d m`: the element `x` has the multiplicity `m` in the value `t` of the
encoder's datatype, whose depth is `d`. An element of an `Elem` is compared with its key as the
program compares values. -/
inductive Mult (O : Oracle) (P : Program) (N : Names) :
    Value → Value → Nat → Int → Prop where
  | leaf (tps : List Ty) (x : Value) : Mult O P N (.ADTV N.leaf tps []) x 0 0
  | elem (tps : List Ty) (k x : Value) (n : Int) (same : Bool)
      (h : ∀ fuel, O.value_eq P fuel k x = .Ok same) :
      Mult O P N (.ADTV N.elem tps [k, .IntV n]) x 0 (if same then n else 0)
  | node (tps : List Ty) (op : Int) (l r x : Value) (d1 d2 : Nat) (m1 m2 : Int)
      (h1 : Mult O P N l x d1 m1) (h2 : Mult O P N r x d2 m2) :
      Mult O P N (.ADTV N.node tps [.IntV op, l, r]) x (max d1 d2 + 1) (combine op m1 m2)

/-- A call of `get` on an element and a value of the encoder's datatype evaluates to the
multiplicity of the element, with more fuel than the depth of the value. -/
theorem get_eval {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding), (d : Int) < fuel →
      fcall noGraph O P fuel N.get tps tenv [x, t] = .Ok (.IntV m) := by
  induction h with
  | leaf tps x =>
    intro fuel tps' tenv hf
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf, hN.b_x]
  | elem tps k x n same hsame =>
    intro fuel tps' tenv hf
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    cases same <;>
      simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_elem, helem, select_field,
        hN.key_value, hN.b_x, hN.b_x.symm, hsame]
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 =>
    intro fuel tps' tenv hf
    have hf1 : (d1 : Int) < fuel - 1 := by omega
    have hf2 : (d2 : Int) < fuel - 1 := by omega
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    have e1 := fun tenv' => ih1 (fuel - 1) [Ty.TypeParameter N.T] tenv' hf1
    have e2 := fun tenv' => ih2 (fuel - 1) [Ty.TypeParameter N.T] tenv' hf2
    by_cases h0 : op = 0
    · by_cases hle : m1 ≤ m2 <;>
        simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_bind, env_types, hnode,
          select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
          hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
          hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
          hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, combine, h0, hle]
    · by_cases h1 : op = 1 <;> by_cases hle : m1 ≤ m2 <;>
        simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_bind, env_types, hnode,
          select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
          hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
          hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
          hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, combine, h0, h1, hle]

/-- A call of `get` evaluates to nothing else than the multiplicity, whatever the fuel. -/
theorem get_eval_any {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding),
      fcall noGraph O P fuel N.get tps tenv [x, t] = .Ok (.IntV m) ∨
        fcall noGraph O P fuel N.get tps tenv [x, t] = .OutOfFuel := by
  induction h with
  | leaf tps x =>
    intro fuel tps' tenv
    by_cases hf : fuel ≤ 0
    · right; rw [fcallA, dite_eq_left_of_eq_true (eq_true hf)]
    · left; exact get_eval hO hN hP (Mult.leaf tps x) fuel tps' tenv (by simp; omega)
  | elem tps k x n same hsame =>
    intro fuel tps' tenv
    by_cases hf : fuel ≤ 0
    · right; rw [fcallA, dite_eq_left_of_eq_true (eq_true hf)]
    · left; exact get_eval hO hN hP (Mult.elem tps k x n same hsame) fuel tps' tenv
        (by simp; omega)
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 =>
    intro fuel tps' tenv
    by_cases hf : fuel ≤ 0
    · right; rw [fcallA, dite_eq_left_of_eq_true (eq_true hf)]
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false hf)]
    simp only [hget, bind_all, getBody]
    rcases ih1 (fuel - 1) [Ty.TypeParameter N.T] (bind_types [N.T] tps' tenv) with e1 | e1 <;>
      rcases ih2 (fuel - 1) [Ty.TypeParameter N.T] (bind_types [N.T] tps' tenv) with e2 | e2 <;>
      by_cases h0 : op = 0 <;> by_cases h1 : op = 1 <;> by_cases hle : m1 ≤ m2 <;>
        simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_bind, env_types, hnode,
          select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
          hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
          hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
          hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, combine, h0, h1, hle]

/-! ## The equality of the encoder's datatype

The encoder's `equals` has no quantifier in its body: it compares the multiplicities that its
two arguments give to the keys of both, with the function `sameOn` that goes through the keys
of a value. -/

/-- `Shape N K t d ks`: `t` is a value of the encoder's datatype of the depth `d`, whose keys
are `ks`, all of `K`. -/
inductive Shape (N : Names) (K : Value → Prop) : Value → Nat → List Value → Prop where
  | leaf (tps : List Ty) : Shape N K (.ADTV N.leaf tps []) 0 []
  | elem (tps : List Ty) (k : Value) (n : Int) (hk : K k) :
      Shape N K (.ADTV N.elem tps [k, .IntV n]) 0 [k]
  | node (tps : List Ty) (op : Int) (l r : Value) (d1 d2 : Nat) (ks1 ks2 : List Value)
      (h1 : Shape N K l d1 ks1) (h2 : Shape N K r d2 ks2) :
      Shape N K (.ADTV N.node tps [.IntV op, l, r]) (max d1 d2 + 1) (ks1 ++ ks2)

/-- The keys of a value are of `K`. -/
theorem shape_keys {N : Names} {K : Value → Prop} {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N K t d ks) : ∀ k ∈ ks, K k := by
  induction h with
  | leaf tps => intro k hk; cases hk
  | elem tps k n hk => intro k' hk'; rw [List.mem_singleton.1 hk']; exact hk
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · exact ih1 k h
    · exact ih2 k h

/-- The body of the encoder's `sameOn` on the parameters `keys`, `c1` and `c2`. -/
def sameBody (N : Names) (same keys c1 c2 : Id) : Expr :=
  let T := Ty.TypeParameter N.T
  .IfExpr (.IsConstructor (.Variable keys) N.node)
    (.And [.FunctionInvocation same [T]
        [.ADTSelector (.Variable keys) N.left, .Variable c1, .Variable c2],
      .FunctionInvocation same [T]
        [.ADTSelector (.Variable keys) N.right, .Variable c1, .Variable c2]])
    (.IfExpr (.IsConstructor (.Variable keys) N.elem)
      (.Equals
        (.FunctionInvocation N.get [T] [.ADTSelector (.Variable keys) N.key, .Variable c1])
        (.FunctionInvocation N.get [T] [.ADTSelector (.Variable keys) N.key, .Variable c2]))
      (.BooleanLiteral true))

/-- The body of the encoder's `equals` on the parameters `b1` and `b2`. -/
def equalsBody (N : Names) (same b1 b2 : Id) : Expr :=
  let T := Ty.TypeParameter N.T
  .And [.FunctionInvocation same [T] [.Variable b1, .Variable b1, .Variable b2],
    .FunctionInvocation same [T] [.Variable b2, .Variable b1, .Variable b2]]

/-- The program defines `equals` and `sameOn` as the encoder does. -/
def HasEqualsAt (N : Names) (eq b1 b2 same keys c1 c2 : Id) : Program → Prop
  | .Program fs _ _ _ _ _ =>
    (∃ pts r, lookup_fun fs eq = .Ok (.FunDef eq [N.T] [b1, b2] pts r (equalsBody N same b1 b2))) ∧
    (∃ pts r, lookup_fun fs same = .Ok (.FunDef same [N.T] [keys, c1, c2] pts r (sameBody N same keys c1 c2)))

/-- The program defines `equals` as the encoder does, with a function `sameOn` of distinct
parameters. -/
def HasEquals (N : Names) (eq b1 b2 : Id) (P : Program) : Prop :=
  ∃ same keys c1 c2, keys ≠ c1 ∧ keys ≠ c2 ∧ c1 ≠ c2 ∧ HasEqualsAt N eq b1 b2 same keys c1 c2 P

open Classical in
/-- A call of `sameOn` decides whether two values of the encoder's datatype give the same
multiplicity to every key of a third one, with enough fuel. -/
theorem same_eval {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {eq b1 b2 same keys c1 c2 : Id}
    (hE : HasEqualsAt N eq b1 b2 same keys c1 c2 P) (hk1 : keys ≠ c1) (hk2 : keys ≠ c2)
    (h12 : c1 ≠ c2) {a b : Value} {K : Value → Prop} {f g : Value → Int} {d1 d2 : Nat}
    (ha : ∀ w, K w → Mult O P N a w d1 (f w)) (hb : ∀ w, K w → Mult O P N b w d2 (g w))
    {t : Value} {dk : Nat} {ks : List Value} (h : Shape N K t dk ks) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding),
      (dk : Int) + max d1 d2 + 1 < fuel →
      fcall noGraph O P fuel same tps tenv [t, a, b] = .Ok (.BoolV (decide (∀ k ∈ ks, f k = g k))) := by
  induction h with
  | leaf tps =>
    intro fuel tps' tenv hf
    cases P with
    | Program fs cs ss is eqm _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf]
  | elem tps k n hk =>
    intro fuel tps' tenv hf
    have e1 := fun tenv' => get_eval hO hN hP (ha k hk) (fuel - 1) [Ty.TypeParameter N.T] tenv'
      (by omega)
    have e2 := fun tenv' => get_eval hO hN hP (hb k hk) (fuel - 1) [Ty.TypeParameter N.T] tenv'
      (by omega)
    cases P with
    | Program fs cs ss is eqm _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hN.node_elem,
      helem, select_field, hN.key_value, hk1, hk2, h12, hk1.symm, hk2.symm, h12.symm, e1, e2,
      hO.value_eq]
  | node tps op l r dl dr ks1 ks2 _ _ ih1 ih2 =>
    intro fuel tps' tenv hf
    have e1 := fun tenv' => ih1 (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
    have e2 := fun tenv' => ih2 (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
    cases P with
    | Program fs cs ss is eqm _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    have hd : decide (∀ k ∈ ks1 ++ ks2, f k = g k) =
        (decide (∀ k ∈ ks1, f k = g k) && decide (∀ k ∈ ks2, f k = g k)) := by
      simp [List.mem_append, or_imp, forall_and]
    rw [hd]
    generalize decide (∀ k ∈ ks1, f k = g k) = x1 at e1
    generalize decide (∀ k ∈ ks2, f k = g k) = x2 at e2
    cases x1 <;> cases x2 <;>
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hnode,
        select_field, hN.op_left, hN.op_right, hN.left_right, hN.op_left.symm, hN.op_right.symm,
        hN.left_right.symm, hk1, hk2, h12, hk1.symm, hk2.symm, h12.symm, e1, e2]

open Classical in
/-- The equality of the encoder's datatype is the equality of the multiplicities of the keys
of its arguments, with enough fuel. -/
theorem equal_call {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {eq b1 b2 : Id} (hE : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2)
    {a b : Value} {tps : List Ty} {K : Value → Prop} {f g : Value → Int} {d1 d2 da db : Nat}
    {ks1 ks2 : List Value} (sa : Shape N K a da ks1) (sb : Shape N K b db ks2)
    (ha : ∀ w, K w → Mult O P N a w d1 (f w)) (hb : ∀ w, K w → Mult O P N b w d2 (g w)) :
    (∀ fuel : Int,
      fcall noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) ∨
        fcall noGraph O P fuel eq tps [] [a, b] = .OutOfFuel) ∧
    ∃ m : Int, ∀ fuel : Int, m ≤ fuel →
      fcall noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) := by
  obtain ⟨same, keys, c1, c2, hk1, hk2, hc, hE⟩ := hE
  have key : ∀ fuel : Int, (max da db : Int) + max d1 d2 + 2 < fuel →
      fcall noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) := by
    intro fuel hf
    have e1 := fun tenv' => same_eval hO hN hP hE hk1 hk2 hc ha hb sa (fuel - 1)
      [Ty.TypeParameter N.T] tenv' (by omega)
    have e2 := fun tenv' => same_eval hO hN hP hE hk1 hk2 hc ha hb sb (fuel - 1)
      [Ty.TypeParameter N.T] tenv' (by omega)
    cases P with
    | Program fs cs ss is eqm _ =>
    obtain ⟨⟨_, _, heq⟩, _⟩ := hE
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [heq, bind_all, equalsBody]
    have hd : decide (∀ k ∈ ks1 ++ ks2, f k = g k) =
        (decide (∀ k ∈ ks1, f k = g k) && decide (∀ k ∈ ks2, f k = g k)) := by
      simp [List.mem_append, or_imp, forall_and]
    rw [hd]
    generalize decide (∀ k ∈ ks1, f k = g k) = x1 at e1
    generalize decide (∀ k ∈ ks2, f k = g k) = x2 at e2
    cases x1 <;> cases x2 <;>
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, h12,
        h12.symm, e1, e2]
  refine ⟨fun fuel => ?_, (max da db : Int) + max d1 d2 + 3, fun fuel hf => key fuel (by omega)⟩
  have hbig := key (max fuel ((max da db : Int) + max d1 d2 + 3)) (by omega)
  rcases Inox.FMono.fcall_mono_all (P := P) hO (Int.le_max_left fuel
    ((max da db : Int) + max d1 d2 + 3)) eq tps [] [a, b] with h | h
  · exact .inr h
  · exact .inl (h ▸ hbig)

/-! ## The construction of the encoder's values -/

/-- The body of the invariant of the encoder's datatype on the parameter `bi`. -/
def invBody (N : Names) (bi : Id) : Expr :=
  .Or [.Not (.IsConstructor (.Variable bi) N.elem),
    .GreaterEquals (.ADTSelector (.Variable bi) N.value) (.IntegerLiteral 0)]

/-- The program defines the encoder's sort, with its invariant `inv` and no equality,
and the constructor `Leaf`. -/
def HasSort (N : Names) (inv bi : Id) : Program → Prop
  | .Program fs cs ss _ _ _ =>
    (∃ pts r, lookup_fun fs inv = .Ok (.FunDef inv [N.T] [bi] pts r (invBody N bi))) ∧
    lookup_sort ss N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) ∧
    lookup_ctor cs N.leaf = .Ok (.Constructor N.leaf N.bag [])

/-- The program defines the encoder's bags: the sort `wbag` of the constructor `wrap` of one field
`tree`, a tree, whose equality is `eq`. A bag is the class of its tree under `eq`. -/
def HasWrap (N : Names) (eq : Id) : Program → Prop
  | .Program _ cs ss _ _ _ =>
    lookup_ctor cs N.wrap = .Ok (.Constructor N.wrap N.wbag
      [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]) ∧
    lookup_sort ss N.wbag = .Ok (.Sort N.wbag [N.T] none (some eq))

section Construct
variable {O : Oracle} {P : Program} {N : Names} {inv bi eq : Id} {fuel : Int}

theorem construct_wrap (hW : HasWrap N eq P) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstruct noGraph O P fuel env N.wrap tps vs =
      .Ok (.ADTV N.wrap (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨hwrap, hwbag⟩ := hW
  rw [fconstructA]
  simp only [hwrap, hwbag]

theorem construct_leaf (hN : N.Distinct) (hS : HasSort N inv bi P) {fuel : Int}
    (hf : 0 < fuel) (env : Env) (tps : List Ty) :
    fconstruct noGraph O P fuel env N.leaf tps [] =
      .Ok (.ADTV N.leaf (erase_all (O.resolve_all (env_types env) tps)) []) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, hsort, hleaf⟩ := hS
  rw [fconstructA]
  simp only [hleaf, hsort]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  simp [fevalA, feval_orA, feval_boolA, lookup_var, env_vars, hN.elem_leaf]

theorem construct_node (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    {fuel : Int} (hf : 0 < fuel) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstruct noGraph O P fuel env N.node tps vs =
      .Ok (.ADTV N.node (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, hsort, hleaf⟩ := hS
  obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
  rw [fconstructA]
  simp only [hnode, hsort]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  simp [fevalA, feval_orA, feval_boolA, lookup_var, env_vars, hN.node_elem, hN.node_elem.symm]

theorem construct_elem (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    {fuel : Int} (hf : 0 < fuel) (env : Env) (tps : List Ty) (k : Value) {n : Int}
    (hn : 0 ≤ n) :
    fconstruct noGraph O P fuel env N.elem tps [k, .IntV n] =
      .Ok (.ADTV N.elem (erase_all (O.resolve_all (env_types env) tps)) [k, .IntV n]) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, hsort, hleaf⟩ := hS
  obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
  rw [fconstructA]
  simp only [helem, hsort]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  simp [fevalA, feval_orA, feval_boolA, lookup_var, env_vars, helem, select_field, hN.key_value, arith_le,
    arith_lt, Int.not_lt.2 hn]

end Construct

/-! ## The bags of the semantics

A bag of the semantics is a list of entries, which its operations build without two equal
elements and with positive multiplicities. They compare elements with the equality of the
program, which is given by an oracle: the lemmas below are about elements `K` on which it is an
equivalence `E` that never gets stuck. Under it, each operation is a function of the entries,
and the multiplicities of its result are those that the encoder's `get` computes. -/

/-- The equality of the program on the elements `K`: it decides the equivalence `E`. -/
structure KeyEq (O : Oracle) (P : Program) (K : Value → Prop) (E : Value → Value → Bool) :
    Prop where
  eq : ∀ fuel a b, K a → K b → O.value_eq P fuel a b = .Ok (E a b)
  refl : ∀ a, K a → E a a = true
  symm : ∀ a b, K a → K b → E a b = true → E b a = true
  trans : ∀ a b c, K a → K b → K c → E a b = true → E b c = true → E a c = true

section Entries
variable (E : Value → Value → Bool)

/-- The multiplicity of `v` in the entries. -/
def mult : List BagEntry → Value → Int
  | [], _ => 0
  | .BagEntry x n :: rest, v => if E x v then n else mult rest v

/-- The entries without that of `v`. -/
def remove : List BagEntry → Value → List BagEntry
  | [], _ => []
  | .BagEntry x n :: rest, v => if E x v then rest else .BagEntry x n :: remove rest v

/-- The entries where `v` has the multiplicity `n`, when it is positive, and none otherwise. -/
def set (xs : List BagEntry) (v : Value) (n : Int) : List BagEntry :=
  if 0 < n then .BagEntry v n :: remove E xs v else remove E xs v

/-- The entries of the sum of two bags. -/
def addAll : List BagEntry → List BagEntry → List BagEntry
  | acc, [] => acc
  | acc, .BagEntry x n :: rest => addAll (set E acc x (mult E acc x + n)) rest

/-- The entries that `bag-merge` adds to `acc`: those of `xs`, each with its multiplicity
combined with that in `ys`. -/
def merge (op : BagOp) : List BagEntry → List BagEntry → List BagEntry → List BagEntry
  | acc, [], _ => acc
  | acc, .BagEntry x n :: rest, ys =>
    merge op (set E acc x (bag_combine op n (mult E ys x))) rest ys

/-- Entries as the operations build them: elements of `K`, no two of which are equal, with
positive multiplicities. -/
def Canon (K : Value → Prop) : List BagEntry → Prop
  | [] => True
  | .BagEntry x n :: rest => K x ∧ 0 < n ∧ mult E rest x = 0 ∧ Canon K rest

variable {E} {O : Oracle} {P : Program} {K : Value → Prop} {fuel : Int}

theorem keyEq_iff (hE : KeyEq O P K E) {a b c : Value} (ha : K a) (hb : K b) (hc : K c)
    (h : E a b = true) : E c a = E c b := by
  cases h1 : E c a <;> cases h2 : E c b <;> try rfl
  · exact absurd (hE.trans c b a hc hb ha h2 (hE.symm a b ha hb h)) (by simp [h1])
  · exact absurd (hE.trans c a b hc ha hb h1 h) (by simp [h2])

theorem mult_congr (hE : KeyEq O P K E) : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {v w : Value}, K v → K w → E v w = true → mult E xs v = mult E xs w
  | [], _, _, _, _, _, _ => rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, w, hv, hw, h => by
    simp only [mult, keyEq_iff hE hv hw hx h, mult_congr hE hrest hv hw h]

theorem mult_nonneg : ∀ {xs : List BagEntry}, Canon E K xs → ∀ v, 0 ≤ mult E xs v
  | [], _, _ => Int.le_refl 0
  | .BagEntry x n :: rest, ⟨_, hn, _, hrest⟩, v => by
    simp only [mult]
    split
    · omega
    · exact mult_nonneg hrest v

theorem mult_remove (hE : KeyEq O P K E) : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {v w : Value}, K v → K w →
      mult E (remove E xs v) w = if E v w then 0 else mult E xs w
  | [], _, _, _, _, _ => by simp [remove, mult]
  | .BagEntry x n :: rest, ⟨hx, _, hfresh, hrest⟩, v, w, hv, hw => by
    have ih := mult_remove hE hrest hv hw
    simp only [remove]
    by_cases hxv : E x v = true
    · rw [ite_eq_left hxv]
      by_cases hvw : E v w = true
      · rw [ite_eq_left hvw, ← mult_congr hE hrest hx hw (hE.trans x v w hx hv hw hxv hvw), hfresh]
      · rw [ite_eq_right hvw]
        have : ¬ E x w = true := fun h =>
          hvw (hE.trans v x w hv hx hw (hE.symm x v hx hv hxv) h)
        simp only [mult, ite_eq_right this]
    · rw [ite_eq_right hxv]
      simp only [mult, ih]
      by_cases hvw : E v w = true
      · have : ¬ E x w = true := fun h =>
          hxv (hE.trans x w v hx hw hv h (hE.symm v w hv hw hvw))
        rw [ite_eq_right this, ite_eq_left hvw, ite_eq_left hvw]
      · rw [ite_eq_right hvw, ite_eq_right hvw]

theorem canon_remove (hE : KeyEq O P K E) : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {v : Value}, K v → Canon E K (remove E xs v)
  | [], _, _, _ => trivial
  | .BagEntry x n :: rest, ⟨hx, hn, hfresh, hrest⟩, v, hv => by
    simp only [remove]
    split
    · exact hrest
    · refine ⟨hx, hn, ?_, canon_remove hE hrest hv⟩
      rw [mult_remove hE hrest hv hx, hfresh]
      split <;> rfl

theorem canon_set (hE : KeyEq O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {v : Value}
    (hv : K v) (n : Int) : Canon E K (set E xs v n) := by
  simp only [set]
  split
  · next hn =>
    refine ⟨hv, hn, ?_, canon_remove hE hxs hv⟩
    rw [mult_remove hE hxs hv hv, ite_eq_left (hE.refl v hv)]
  · exact canon_remove hE hxs hv

theorem mult_set (hE : KeyEq O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {v w : Value}
    (hv : K v) (hw : K w) (n : Int) :
    mult E (set E xs v n) w = if E v w then (if 0 < n then n else 0) else mult E xs w := by
  simp only [set]
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, ite_eq_left hn]
    simp only [mult, mult_remove hE hxs hv hw]
    split <;> rfl
  · rw [ite_eq_right hn, ite_eq_right hn, mult_remove hE hxs hv hw]

theorem canon_addAll (hE : KeyEq O P K E) : ∀ {xs acc : List BagEntry}, Canon E K acc →
    Canon E K xs → Canon E K (addAll E acc xs)
  | [], _, hacc, _ => hacc
  | .BagEntry x n :: _rest, acc, hacc, ⟨hx, _, _, hrest⟩ =>
    canon_addAll hE (acc := set E acc x (mult E acc x + n)) (canon_set hE hacc hx _) hrest

theorem mult_addAll (hE : KeyEq O P K E) : ∀ {xs acc : List BagEntry}, Canon E K acc →
    Canon E K xs → ∀ {w : Value}, K w →
      mult E (addAll E acc xs) w = mult E acc w + mult E xs w
  | [], _, _, _, _, _ => by simp [addAll, mult]
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, hn, hfresh, hrest⟩, w, hw => by
    simp only [addAll]
    rw [mult_addAll hE (canon_set hE hacc hx _) hrest hw, mult_set hE hacc hx hw]
    have h0 := mult_nonneg hacc x
    by_cases hxw : E x w = true
    · simp only [mult, ite_eq_left hxw]
      rw [ite_eq_left (by omega), ← mult_congr hE hrest hx hw hxw, hfresh,
        mult_congr hE hacc hx hw hxw]
      omega
    · simp only [mult, ite_eq_right hxw]

theorem canon_merge (hE : KeyEq O P K E) (op : BagOp) (ys : List BagEntry) :
    ∀ {xs acc : List BagEntry}, Canon E K acc → Canon E K xs →
      Canon E K (merge E op acc xs ys)
  | [], _, hacc, _ => hacc
  | .BagEntry x n :: _rest, acc, hacc, ⟨hx, _, _, hrest⟩ =>
    canon_merge hE op ys (acc := set E acc x (bag_combine op n (mult E ys x)))
      (canon_set hE hacc hx _) hrest

theorem mult_merge (hE : KeyEq O P K E) (op : BagOp) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs acc : List BagEntry}, Canon E K acc → Canon E K xs →
      ∀ {w : Value}, K w → mult E (merge E op acc xs ys) w =
        if 0 < mult E xs w then
          (if 0 < bag_combine op (mult E xs w) (mult E ys w) then
            bag_combine op (mult E xs w) (mult E ys w) else 0)
        else mult E acc w
  | [], _, _, _, _, _ => by simp [merge, mult]
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, hn, hfresh, hrest⟩, w, hw => by
    simp only [merge]
    rw [mult_merge hE op hys (canon_set hE hacc hx _) hrest hw, mult_set hE hacc hx hw]
    by_cases hxw : E x w = true
    · have h0 : mult E rest w = 0 := by rw [← mult_congr hE hrest hx hw hxw, hfresh]
      simp only [mult, ite_eq_left hxw, h0, Int.lt_irrefl, ite_false, ite_eq_left hn,
        mult_congr hE hys hx hw hxw]
    · simp only [mult, ite_eq_right hxw]

/-- The operations of the semantics compute these functions of the entries. -/
theorem bag_get_eq (hO : O.Sound) (hE : KeyEq O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → O.bag_get P fuel xs v = .Ok (mult E xs v)
  | [], _, _, _ => by rw [hO.bag_get]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    rw [hO.bag_get]
    simp only [hE.eq _ x v hx hv, mult]
    split
    · rfl
    · exact bag_get_eq hO hE hrest hv

theorem bag_remove_eq (hE : KeyEq O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → bag_remove O P fuel xs v = .Ok (remove E xs v)
  | [], _, _, _ => by rw [bag_remove]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    rw [bag_remove]
    simp only [hE.eq _ x v hx hv, remove]
    split
    · rfl
    · rw [bag_remove_eq hE hrest hv]

theorem bag_set_eq (hE : KeyEq O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {v : Value}
    (hv : K v) (n : Int) : bag_set O P fuel xs v n = .Ok (set E xs v n) := by
  rw [bag_set, bag_remove_eq hE hxs hv]
  simp only [set]
  split <;> rfl

theorem bag_add_all_eq (hO : O.Sound) (hE : KeyEq O P K E) : ∀ {xs acc : List BagEntry},
    Canon E K acc → Canon E K xs → bag_add_all O P fuel acc xs = .Ok (addAll E acc xs)
  | [], _, _, _ => by rw [bag_add_all]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    rw [bag_add_all]
    simp only [bag_get_eq hO hE hacc hx, bag_set_eq hE hacc hx, addAll]
    exact bag_add_all_eq hO hE (canon_set hE hacc hx _) hrest

theorem bag_merge_eq (hO : O.Sound) (hE : KeyEq O P K E) (op : BagOp) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs acc : List BagEntry}, Canon E K acc → Canon E K xs →
      bag_merge O P fuel op acc xs ys = .Ok (merge E op acc xs ys)
  | [], _, _, _ => by rw [bag_merge]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    rw [bag_merge]
    simp only [bag_get_eq hO hE hys hx, bag_set_eq hE hacc hx, merge]
    exact bag_merge_eq hO hE op hys (canon_set hE hacc hx _) hrest

/-! ### The equality of bags -/

/-- Each entry of `xs` has its multiplicity in `ys`. -/
def sub (E : Value → Value → Bool) : List BagEntry → List BagEntry → Bool
  | [], _ => true
  | .BagEntry x n :: rest, ys => decide (n = mult E ys x) && sub E rest ys

theorem sub_bag_eq (hO : O.Sound) (hE : KeyEq O P K E) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs : List BagEntry}, Canon E K xs →
    O.sub_bag P fuel xs ys = .Ok (sub E xs ys)
  | [], _ => by rw [hO.sub_bag]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩ => by
    rw [hO.sub_bag]
    simp only [bag_get_eq hO hE hys hx, sub]
    by_cases h : n = mult E ys x
    · simp [h, sub_bag_eq hO hE hys hrest]
    · simp [h]

theorem sub_iff {ys : List BagEntry} : ∀ {xs : List BagEntry},
    sub E xs ys = true ↔ ∀ x n, BagEntry.BagEntry x n ∈ xs → n = mult E ys x
  | [] => by simp [sub]
  | .BagEntry x n :: rest => by
    simp only [sub, Bool.and_eq_true, decide_eq_true_eq, sub_iff (xs := rest), List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ y m (h | h)
      · cases h; exact h1
      · exact h2 y m h
    · exact fun h => ⟨h x n (Or.inl rfl), fun y m hm => h y m (Or.inr hm)⟩

theorem canon_key : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {x : Value} {n : Int}, BagEntry.BagEntry x n ∈ xs → K x
  | .BagEntry y m :: rest, ⟨hy, _, _, hrest⟩, x, n, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hy
    · exact canon_key hrest h

theorem canon_pos : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {x : Value} {n : Int}, BagEntry.BagEntry x n ∈ xs → 0 < n
  | .BagEntry y m :: rest, ⟨_, hm, _, hrest⟩, x, n, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hm
    · exact canon_pos hrest h

/-- An element with a multiplicity has an entry. -/
theorem mult_entry : ∀ {xs : List BagEntry} {w : Value}, mult E xs w ≠ 0 →
    ∃ x n, BagEntry.BagEntry x n ∈ xs ∧ E x w = true ∧ n = mult E xs w
  | [], _, h => absurd rfl h
  | .BagEntry y m :: rest, w, h => by
    by_cases c : E y w = true
    · exact ⟨y, m, List.mem_cons_self, c, by simp [mult, c]⟩
    · have hm : mult E (.BagEntry y m :: rest) w = mult E rest w := by simp [mult, c]
      obtain ⟨x, n, hmem, hx, hn⟩ := mult_entry (xs := rest) (w := w) (hm ▸ h)
      exact ⟨x, n, List.mem_cons_of_mem _ hmem, hx, hm ▸ hn⟩

/-- The key of an entry has the multiplicity of the entry. -/
theorem mult_mem (hE : KeyEq O P K E) : ∀ {xs : List BagEntry}, Canon E K xs →
    ∀ {x : Value} {n : Int}, BagEntry.BagEntry x n ∈ xs → mult E xs x = n
  | .BagEntry y m :: rest, ⟨hy, hm, h0, hrest⟩, x, n, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [mult, hE.refl _ hy]
    · have hx := canon_key hrest h
      have ih := mult_mem hE hrest h
      by_cases c : E y x = true
      · have := mult_congr hE hrest hy hx c
        have hc := canon_pos hrest h
        omega
      · simp [mult, c, ih]

open Classical in
/-- Two bags are equal when every element has the same multiplicity in both. -/
theorem bag_value_eq (hO : O.Sound) (hE : KeyEq O P K E) {xs ys : List BagEntry}
    (hxs : Canon E K xs) (hys : Canon E K ys) (t u : Ty) :
    O.value_eq P fuel (.BagV t xs) (.BagV u ys) =
      .Ok (decide (∀ w, K w → mult E xs w = mult E ys w)) := by
  have half : ∀ {xs ys : List BagEntry}, Canon E K xs → Canon E K ys →
      sub E xs ys = true → ∀ w, K w → mult E xs w ≠ 0 → mult E xs w = mult E ys w := by
    intro xs ys hxs hys hsub w hw hne
    obtain ⟨x, n, hmem, hx, hn⟩ := mult_entry hne
    rw [← hn, sub_iff.1 hsub x n hmem]
    exact mult_congr hE hys (canon_key hxs hmem) hw hx
  rw [hO.value_eq]
  simp only [sub_bag_eq hO hE hys hxs, sub_bag_eq hO hE hxs hys]
  by_cases h : ∀ w, K w → mult E xs w = mult E ys w
  · have h1 : sub E xs ys = true :=
      sub_iff.2 fun x n hmem => by
        rw [← h x (canon_key hxs hmem), mult_mem hE hxs hmem]
    have h2 : sub E ys xs = true :=
      sub_iff.2 fun x n hmem => by
        rw [h x (canon_key hys hmem), mult_mem hE hys hmem]
    simp [h1, h2, decide_eq_true h]
  · rw [decide_eq_false h]
    by_cases h1 : sub E xs ys = true
    · by_cases h2 : sub E ys xs = true
      · exfalso
        apply h
        intro w hw
        by_cases c1 : mult E xs w = 0
        · by_cases c2 : mult E ys w = 0
          · omega
          · exact (half hys hxs h2 w hw c2).symm
        · exact half hxs hys h1 w hw c1
      · simp [h1, h2]
    · simp [h1]

end Entries

/-! ## The encoding of a bag -/

/-- `t`, a value of the encoder's datatype, encodes the bag of the entries `xs`: each element
of `K` has the same multiplicity in both, and the keys of `t` are of `K`. -/
def Enc (O : Oracle) (P : Program) (N : Names) (K : Value → Prop) (E : Value → Value → Bool)
    (xs : List BagEntry) (t : Value) : Prop :=
  (∃ d ks, Shape N K t d ks) ∧ ∃ d, ∀ w, K w → Mult O P N t w d (mult E xs w)

section Encoding
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool} {fuel : Int}

/-- The multiplicity of an element in a bag is what `get` evaluates to on its encoding. -/
theorem enc_get (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hE : KeyEq O P K E)
    {xs : List BagEntry} (hxs : Canon E K xs) {t w : Value} (h : Enc O P N K E xs t) (hw : K w)
    (tps : List Ty) (tenv : List TypeBinding) :
    ∃ m, O.bag_get P fuel xs w = .Ok m ∧
      ∃ fuel, fcall noGraph O P fuel N.get tps tenv [w, t] = .Ok (.IntV m) := by
  obtain ⟨_, d, hd⟩ := h
  exact ⟨_, bag_get_eq hO hE hxs hw, d + 1, get_eval hO hN hP (hd w hw) _ tps tenv (by omega)⟩

/-- The empty bag is `Leaf`. -/
theorem enc_empty (tps : List Ty) : Enc O P N K E [] (.ADTV N.leaf tps []) :=
  ⟨⟨_, _, .leaf tps⟩, 0, fun w _ => Mult.leaf tps w⟩

/-- The sum of two bags is the `Node` of the operation 0 of their encodings. -/
theorem enc_union (hE : KeyEq O P K E) {xs ys : List BagEntry} (hxs : Canon E K xs)
    (hys : Canon E K ys) {a b : Value} (ha : Enc O P N K E xs a) (hb : Enc O P N K E ys b)
    (tps : List Ty) : Enc O P N K E (addAll E xs ys) (.ADTV N.node tps [.IntV 0, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, d1, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, d2, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, max d1 d2 + 1, fun w hw => ?_⟩
  have h1 := h1 w hw
  have h2 := h2 w hw
  have := Mult.node tps 0 a b w d1 d2 _ _ h1 h2
  rw [mult_addAll hE hxs hys hw]
  simpa [combine] using this

/-- A bag with one more occurrence of `v` is the sum of its encoding and the `Elem` of `v`
with the multiplicity 1. -/
theorem enc_add (hE : KeyEq O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {a v : Value}
    (ha : Enc O P N K E xs a) (hv : K v) (tps tps' : List Ty) :
    Enc O P N K E (set E xs v (mult E xs v + 1))
      (.ADTV N.node tps [.IntV 0, a, .ADTV N.elem tps' [v, .IntV 1]]) := by
  obtain ⟨⟨_, _, s1⟩, d1, h1⟩ := ha
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 (.elem tps' v 1 hv)⟩, max d1 0 + 1, fun w hw => ?_⟩
  have h1 := h1 w hw
  have h2 := Mult.elem (N := N) tps' v w 1 (E v w) (fun f => hE.eq f v w hv hw)
  have := Mult.node tps 0 a _ w d1 0 _ _ h1 h2
  rw [mult_set hE hxs hv hw]
  have h0 := mult_nonneg hxs v
  by_cases hvw : E v w = true
  · rw [ite_eq_left hvw, ite_eq_left (by omega), mult_congr hE hxs hv hw hvw]
    simpa [combine, hvw] using this
  · rw [ite_eq_right hvw]
    simpa [combine, hvw] using this

/-- The bag of the one element `v` with the multiplicity `n` is the `Node` of the operation 0 of
a `Leaf` and of the `Elem` of `v` and `n`. -/
theorem enc_single (hE : KeyEq O P K E) {v : Value} (hv : K v) (n : Int) (tps tps' tps'' : List Ty) :
    Enc O P N K E [.BagEntry v n]
      (.ADTV N.node tps [.IntV 0, .ADTV N.leaf tps'' [], .ADTV N.elem tps' [v, .IntV n]]) := by
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ (.leaf tps'') (.elem tps' v n hv)⟩, 1, fun w hw => ?_⟩
  have h1 := Mult.leaf (O := O) (P := P) (N := N) tps'' w
  have h2 := Mult.elem (N := N) tps' v w n (E v w) (fun f => hE.eq f v w hv hw)
  have := Mult.node tps 0 _ _ w 0 0 _ _ h1 h2
  by_cases hvw : E v w = true
  · simpa [mult, combine, hvw] using this
  · simpa [mult, combine, hvw] using this

/-- The empty bag is also the `Node` of the operation 0 of a `Leaf` and of the `Elem` of `v` and
the multiplicity 0: the encoding of a bag of one element whose multiplicity isn't positive, which
keeps the element so that it gets stuck where the element does. -/
theorem enc_single_zero (hE : KeyEq O P K E) {v : Value} (hv : K v) (tps tps' tps'' : List Ty) :
    Enc O P N K E []
      (.ADTV N.node tps [.IntV 0, .ADTV N.leaf tps'' [], .ADTV N.elem tps' [v, .IntV 0]]) := by
  obtain ⟨hs, d, hd⟩ := enc_single (N := N) hE hv 0 tps tps' tps''
  refine ⟨hs, d, fun w hw => ?_⟩
  have := hd w hw
  by_cases hvw : E v w = true
  · simpa [mult, hvw] using this
  · simpa [mult, hvw] using this

/-- The difference of two bags is the `Node` of the operation 1 of their encodings. -/
theorem enc_difference (hE : KeyEq O P K E) {xs ys : List BagEntry} (hxs : Canon E K xs)
    (hys : Canon E K ys) {a b : Value} (ha : Enc O P N K E xs a) (hb : Enc O P N K E ys b)
    (tps : List Ty) :
    Enc O P N K E (merge E .DifferenceOp [] xs ys) (.ADTV N.node tps [.IntV 1, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, d1, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, d2, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, max d1 d2 + 1, fun w hw => ?_⟩
  have h1 := h1 w hw
  have h2 := h2 w hw
  have := Mult.node tps 1 a b w d1 d2 _ _ h1 h2
  rw [mult_merge hE _ hys (acc := []) (by trivial) hxs hw]
  have hx := mult_nonneg hxs w
  have hy := mult_nonneg hys w
  have e : (if 0 < mult E xs w then
      (if 0 < bag_combine .DifferenceOp (mult E xs w) (mult E ys w) then
        bag_combine .DifferenceOp (mult E xs w) (mult E ys w) else 0)
      else mult E [] w) = combine 1 (mult E xs w) (mult E ys w) := by
    generalize mult E xs w = p at hx
    generalize mult E ys w = q at hy
    by_cases c1 : 0 < p <;> by_cases c2 : p ≤ q <;> by_cases c3 : p < q <;>
      by_cases c4 : 0 < p - q <;>
      simp [bag_combine, Semantics.min, combine, mult, c1, c2, c3, c4] <;> omega
  rw [e]; exact this

/-- The intersection of two bags is the `Node` of the operation 2 of their encodings. -/
theorem enc_intersection (hE : KeyEq O P K E) {xs ys : List BagEntry} (hxs : Canon E K xs)
    (hys : Canon E K ys) {a b : Value} (ha : Enc O P N K E xs a) (hb : Enc O P N K E ys b)
    (tps : List Ty) :
    Enc O P N K E (merge E .IntersectionOp [] xs ys) (.ADTV N.node tps [.IntV 2, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, d1, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, d2, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, max d1 d2 + 1, fun w hw => ?_⟩
  have h1 := h1 w hw
  have h2 := h2 w hw
  have := Mult.node tps 2 a b w d1 d2 _ _ h1 h2
  rw [mult_merge hE _ hys (acc := []) (by trivial) hxs hw]
  have hx := mult_nonneg hxs w
  have hy := mult_nonneg hys w
  have e : (if 0 < mult E xs w then
      (if 0 < bag_combine .IntersectionOp (mult E xs w) (mult E ys w) then
        bag_combine .IntersectionOp (mult E xs w) (mult E ys w) else 0)
      else mult E [] w) = combine 2 (mult E xs w) (mult E ys w) := by
    generalize mult E xs w = p at hx
    generalize mult E ys w = q at hy
    by_cases c1 : 0 < p <;> by_cases c2 : p ≤ q <;> by_cases c3 : p < q <;>
      by_cases c4 : 0 < p - q <;>
      simp [bag_combine, Semantics.min, combine, mult, c1, c2, c3, c4] <;> omega
  rw [e]; exact this

/-- An element of a nonzero multiplicity in a value of the encoder's datatype is equal to one
of its keys. -/
theorem shape_mult (hE : KeyEq O P K E) {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N K t d ks) {w : Value} (hw : K w) :
    ∃ m, Mult O P N t w d m ∧ (m ≠ 0 → ∃ k ∈ ks, E k w = true) := by
  induction h with
  | leaf tps => exact ⟨0, .leaf tps w, fun h => absurd rfl h⟩
  | elem tps k n hk =>
    refine ⟨_, .elem tps k w n (E k w) (fun f => hE.eq f k w hk hw), fun h => ?_⟩
    by_cases c : E k w = true
    · exact ⟨k, List.mem_singleton.2 rfl, c⟩
    · simp [c] at h
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    obtain ⟨m1, h1, k1⟩ := ih1
    obtain ⟨m2, h2, k2⟩ := ih2
    refine ⟨_, .node tps op l r w d1 d2 m1 m2 h1 h2, fun h => ?_⟩
    by_cases c1 : m1 = 0
    · by_cases c2 : m2 = 0
      · simp [combine, c1, c2] at h
      · obtain ⟨k, hk, e⟩ := k2 c2
        exact ⟨k, List.mem_append.2 (.inr hk), e⟩
    · obtain ⟨k, hk, e⟩ := k1 c1
      exact ⟨k, List.mem_append.2 (.inl hk), e⟩

/-- An element has one multiplicity in a value of the encoder's datatype. -/
theorem mult_det (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {t w : Value}
    {d d' : Nat} {m m' : Int} (h : Mult O P N t w d m) (h' : Mult O P N t w d' m') : m = m' := by
  have e := get_eval hO hN hP h ((max d d' : Nat) + 1) [] [] (by omega)
  have e' := get_eval hO hN hP h' ((max d d' : Nat) + 1) [] [] (by omega)
  rw [e] at e'
  cases e'
  rfl

/-- An element of a nonzero multiplicity in a bag is equal to a key of its encoding. -/
theorem enc_support (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hE : KeyEq O P K E)
    {xs : List BagEntry} {t : Value} {d d' : Nat} {ks : List Value} (s : Shape N K t d ks)
    (h : ∀ w, K w → Mult O P N t w d' (mult E xs w)) {w : Value} (hw : K w)
    (hne : mult E xs w ≠ 0) : ∃ k ∈ ks, E k w = true := by
  obtain ⟨m, hm, hk⟩ := shape_mult (O := O) (P := P) hE s hw
  exact hk (mult_det hO hN hP hm (h w hw) ▸ hne)

open Classical in
/-- The equality of the encoder's datatype on the encodings of two bags is the equality of
the bags, with enough fuel. -/
theorem enc_equal (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) {a b : Value}
    {tps : List Ty} {xs ys : List BagEntry} (hxs : Canon E K xs) (hys : Canon E K ys)
    (ha : Enc O P N K E xs a) (hb : Enc O P N K E ys b) :
    let r := decide (∀ w, K w → mult E xs w = mult E ys w)
    (∀ fuel : Int, fcall noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV r) ∨
        fcall noGraph O P fuel eq tps [] [a, b] = .OutOfFuel) ∧
    ∃ m : Int, ∀ fuel : Int, m ≤ fuel → fcall noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV r) := by
  obtain ⟨⟨da, ks1, sa⟩, d1, h1⟩ := ha
  obtain ⟨⟨db, ks2, sb⟩, d2, h2⟩ := hb
  have e : (∀ k ∈ ks1 ++ ks2, mult E xs k = mult E ys k) ↔
      ∀ w, K w → mult E xs w = mult E ys w := by
    constructor
    · intro h w hw
      have at_key : ∀ k ∈ ks1 ++ ks2, E k w = true → mult E xs w = mult E ys w := by
        intro k hk e
        have hkK : K k := by
          rcases List.mem_append.1 hk with c | c
          · exact shape_keys sa k c
          · exact shape_keys sb k c
        rw [← mult_congr hE hxs hkK hw e, ← mult_congr hE hys hkK hw e]
        exact h k hk
      by_cases c1 : mult E xs w = 0
      · by_cases c2 : mult E ys w = 0
        · rw [c1, c2]
        · obtain ⟨k, hk, e⟩ := enc_support hO hN hP hE sb h2 hw c2
          exact at_key k (List.mem_append.2 (.inr hk)) e
      · obtain ⟨k, hk, e⟩ := enc_support hO hN hP hE sa h1 hw c1
        exact at_key k (List.mem_append.2 (.inl hk)) e
    · intro h k hk
      rcases List.mem_append.1 hk with c | c
      · exact h k (shape_keys sa k c)
      · exact h k (shape_keys sb k c)
  have := equal_call hO hN hP hQ h12 (tps := tps) sa sb h1 h2
  simp only [decide_eq_decide.2 e] at this
  exact this

end Encoding

/-! ## Evaluation

Lemmas on evaluation that `Inox/Encoded.lean` uses. -/

section Expressions
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool} {fuel : Int}

theorem eval_bag_ok {fuel : Int} {env : Env} {e : Expr} {b : Value}
    (h : feval_bagA A G O P fuel env e = .Ok b) :
    fevalA A G O P fuel env e = .Ok b ∧ ∃ t xs, b = .BagV t xs := by
  rw [feval_bagA] at h
  split at h
  · next v hv =>
    split at h
    · next t xs => cases h; exact ⟨hv, t, xs, rfl⟩
    · cases h
  · cases h
  · cases h

theorem eval_bool_ok {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_boolA A G O P fuel env e = .Ok b) : fevalA A G O P fuel env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem sort_equality_bag {eq : Id} (hW : HasWrap N eq P) : sort_equality P N.wrap = some eq := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨hwrap, hwbag⟩ := hW
  simp [sort_equality, hwrap, hwbag]

end Expressions

end Inox.Bags
