/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.MonoAll
public import Inox.FMono
public import Inox.Quotient.Eventually
import all Inox.Semantics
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
encoder's datatype, with `d` a bound on the fuel that it takes: the depth of `t`, and the fuel with
which the program compares `x` with the keys of `t`, which is some where these hold bags. -/
inductive Mult (O : Oracle) (P : Program) (N : Names) :
    Value → Value → Nat → Int → Prop where
  | leaf (tps : List Ty) (x : Value) : Mult O P N (.ADTV N.leaf tps []) x 0 0
  | elem (tps : List Ty) (k x : Value) (n : Int) (same : Bool) (d : Nat)
      (h : ∀ fuel : Int, d ≤ fuel → O.value_eq P fuel k x = .Ok same) :
      Mult O P N (.ADTV N.elem tps [k, .IntV n]) x d (if same then n else 0)
  | node (tps : List Ty) (op : Int) (l r x : Value) (d1 d2 : Nat) (m1 m2 : Int)
      (h1 : Mult O P N l x d1 m1) (h2 : Mult O P N r x d2 m2) :
      Mult O P N (.ADTV N.node tps [.IntV op, l, r]) x (max d1 d2 + 1) (combine op m1 m2)

/-- A call of `get` on an element and a value of the encoder's datatype evaluates to the
multiplicity of the element, with more fuel than the depth of the value. -/
theorem get_eval {A : Asm} {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding), (d : Int) < fuel →
      fcallA A noGraph O P fuel N.get tps tenv [x, t] = .Ok (.IntV m) := by
  induction h with
  | leaf tps x =>
    intro fuel tps' tenv hf
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf,
      hN.b_x]
  | elem tps k x n same d hsame =>
    intro fuel tps' tenv hf
    replace hsame := hsame (fuel - 1) (by omega)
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
theorem same_eval {A : Asm} {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {eq b1 b2 same keys c1 c2 : Id}
    (hE : HasEqualsAt N eq b1 b2 same keys c1 c2 P) (hk1 : keys ≠ c1) (hk2 : keys ≠ c2)
    (h12 : c1 ≠ c2) {a b : Value} {K : Value → Prop} {f g : Value → Int} {d1 d2 : Nat}
    (ha : ∀ w, K w → ∃ d, d ≤ d1 ∧ Mult O P N a w d (f w))
    (hb : ∀ w, K w → ∃ d, d ≤ d2 ∧ Mult O P N b w d (g w))
    {t : Value} {dk : Nat} {ks : List Value} (h : Shape N K t dk ks) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding),
      (dk : Int) + max d1 d2 + 1 < fuel →
      fcallA A noGraph O P fuel same tps tenv [t, a, b] = .Ok (.BoolV (decide (∀ k ∈ ks, f k = g k))) := by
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
    obtain ⟨da, hda, ha⟩ := ha k hk
    obtain ⟨db, hdb, hb⟩ := hb k hk
    have e1 := fun tenv' => get_eval (A := A) hO hN hP ha (fuel - 1) [Ty.TypeParameter N.T] tenv'
      (by omega)
    have e2 := fun tenv' => get_eval (A := A) hO hN hP hb (fuel - 1) [Ty.TypeParameter N.T] tenv'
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
theorem equal_call {A : Asm} {O : Oracle} (hO : O.Sound) {P : Program} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {eq b1 b2 : Id} (hE : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2)
    {a b : Value} {tps : List Ty} {K : Value → Prop} {f g : Value → Int} {d1 d2 da db : Nat}
    {ks1 ks2 : List Value} (sa : Shape N K a da ks1) (sb : Shape N K b db ks2)
    (ha : ∀ w, K w → ∃ d, d ≤ d1 ∧ Mult O P N a w d (f w))
    (hb : ∀ w, K w → ∃ d, d ≤ d2 ∧ Mult O P N b w d (g w)) :
    (∀ fuel : Int,
      fcallA A noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) ∨
        fcallA A noGraph O P fuel eq tps [] [a, b] = .OutOfFuel) ∧
    ∃ m : Int, ∀ fuel : Int, m ≤ fuel →
      fcallA A noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) := by
  obtain ⟨same, keys, c1, c2, hk1, hk2, hc, hE⟩ := hE
  have key : ∀ fuel : Int, (max da db : Int) + max d1 d2 + 2 < fuel →
      fcallA A noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV (decide (∀ k ∈ ks1 ++ ks2, f k = g k))) := by
    intro fuel hf
    have e1 := fun tenv' => same_eval (A := A) hO hN hP hE hk1 hk2 hc ha hb sa (fuel - 1)
      [Ty.TypeParameter N.T] tenv' (by omega)
    have e2 := fun tenv' => same_eval (A := A) hO hN hP hE hk1 hk2 hc ha hb sb (fuel - 1)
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

theorem construct_wrap {A : Asm} (hW : HasWrap N eq P) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O P fuel env N.wrap tps vs =
      .Ok (.ADTV N.wrap (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨hwrap, hwbag⟩ := hW
  rw [fconstructA]
  simp only [hwrap, hwbag]

theorem construct_leaf {A : Asm} (hN : N.Distinct) (hS : HasSort N inv bi P) {fuel : Int}
    (hf : 0 < fuel) (env : Env) (tps : List Ty) :
    fconstructA A noGraph O P fuel env N.leaf tps [] =
      .Ok (.ADTV N.leaf (erase_all (O.resolve_all (env_types env) tps)) []) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, hsort, hleaf⟩ := hS
  rw [fconstructA]
  simp only [hleaf, hsort]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  simp [fevalA, feval_orA, feval_boolA, lookup_var, env_vars, hN.elem_leaf]

theorem construct_node {A : Asm} (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    {fuel : Int} (hf : 0 < fuel) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O P fuel env N.node tps vs =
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

theorem construct_elem {A : Asm} (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    {fuel : Int} (hf : 0 < fuel) (env : Env) (tps : List Ty) (k : Value) {n : Int}
    (hn : 0 ≤ n) :
    fconstructA A noGraph O P fuel env N.elem tps [k, .IntV n] =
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
equivalence `E` that never gets stuck. It may run out of fuel, as the equality of a quotient
does, which calls a function: each comparison has its result from some fuel on (`Ends`). Under it,
each operation is a function of the entries, and the multiplicities of its result are those that
the encoder's `get` computes, with any fuel that the operation doesn't run out of. -/

/-- The computation `f` of its fuel has the result `r` from some fuel on, and runs out of fuel
where it doesn't have it. -/
structure Ends {α : Type} (f : Int → Result α) (r : α) : Prop where
  le : ∀ n, f n = .OutOfFuel ∨ f n = .Ok r
  ev : Inox.Quotient.Ev f r

theorem Ends.const {α : Type} {f : Int → Result α} {r : α} (h : ∀ n, f n = .Ok r) : Ends f r :=
  ⟨fun n => .inr (h n), Inox.Quotient.ev_const h⟩

theorem Ends.congr {α : Type} {f g : Int → Result α} {r : α} (h : Ends f r) (e : ∀ n, g n = f n) :
    Ends g r :=
  ⟨fun n => e n ▸ h.le n, let ⟨N, hN⟩ := h.ev; ⟨N, fun m hm => (e m).trans (hN m hm)⟩⟩

/-- A result that the computation has is `r`. -/
theorem Ends.ok {α : Type} {f : Int → Result α} {r r' : α} (h : Ends f r) {n : Int}
    (e : f n = .Ok r') : r' = r := by
  rcases h.le n with h | h <;> rw [h] at e <;> cases e; rfl

/-- The computation has the result `r` where it doesn't run out of fuel. -/
theorem Ends.eq {α : Type} {f : Int → Result α} {r : α} (h : Ends f r) {n : Int}
    (e : f n ≠ .OutOfFuel) : f n = .Ok r :=
  (h.le n).resolve_left e

/-- A computation monotone in its fuel that has a result from some fuel on runs out of fuel
where it doesn't have it. -/
theorem Ends.of_mono {α : Type} {f : Int → Result α} (hm : ∀ n m, n ≤ m → Inox.Bridge.Le (f n) (f m))
    {r : α} (h : Inox.Quotient.Ev f r) : Ends f r := by
  refine ⟨fun n => ?_, h⟩
  obtain ⟨N, hN⟩ := h
  have e := hN (max n N) (Int.le_max_right n N)
  rcases hm n (max n N) (Int.le_max_left n N) with h | h
  · exact .inl h
  · exact .inr (h.symm.trans e)

/-- A step that matches on a computation with a result and goes on with another. -/
theorem Ends.bind {α β : Type} {f : Int → Result α} {r : α} {g : α → Int → Result β} {s : β}
    (hf : Ends f r) (hg : Ends (g r) s) :
    Ends (fun n => match f n with
      | .Ok a => g a n
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) s := by
  refine ⟨fun n => ?_, ?_⟩
  · rcases hf.le n with h | h
    · simp [h]
    · simp only [h]; exact hg.le n
  · obtain ⟨N, hN⟩ := Inox.Quotient.Ev.and hf.ev hg.ev
    exact ⟨N, fun m hm => by simp only [(hN m hm).1, (hN m hm).2]⟩

/-- Rewrites `h` with the result that the computation of `e : Ends f r` has at the fuel `n`, where
`h` says that a computation that matches on it has a result: it doesn't run out of fuel there. -/
macro "ends_at " e:term:max n:term:max " at " h:ident : tactic =>
  `(tactic| (rcases ($e).le $n with e | e <;> (try dsimp only at e) <;> simp only [e] at $h:ident <;>
    try (cases $h:ident; done)))

/-- The equality of the program on the elements `K`: it decides the equivalence `E`. -/
structure KeyEq (O : Oracle) (P : Program) (K : Value → Prop) (E : Value → Value → Bool) :
    Prop where
  eq : ∀ a b, K a → K b → Ends (fun fuel => O.value_eq P fuel a b) (E a b)
  refl : ∀ a, K a → E a a = true
  symm : ∀ a b, K a → K b → E a b = true → E b a = true
  trans : ∀ a b c, K a → K b → K c → E a b = true → E b c = true → E a c = true

/-- An equality that never runs out of fuel. -/
theorem KeyEq.ofAll {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}
    (eq : ∀ fuel a b, K a → K b → O.value_eq P fuel a b = .Ok (E a b))
    (refl : ∀ a, K a → E a a = true) (symm : ∀ a b, K a → K b → E a b = true → E b a = true)
    (trans : ∀ a b c, K a → K b → K c → E a b = true → E b c = true → E a c = true) :
    KeyEq O P K E :=
  ⟨fun a b ha hb => .const fun fuel => eq fuel a b ha hb, refl, symm, trans⟩

/-- An equality with its results from some fuel on, under a sound oracle. -/
theorem KeyEq.ofEv {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}
    (hO : O.Sound) (eq : ∀ a b, K a → K b → Inox.Quotient.Ev (fun fuel => O.value_eq P fuel a b) (E a b))
    (refl : ∀ a, K a → E a a = true) (symm : ∀ a b, K a → K b → E a b = true → E b a = true)
    (trans : ∀ a b c, K a → K b → K c → E a b = true → E b c = true → E a c = true) :
    KeyEq O P K E :=
  ⟨fun a b ha hb => .of_mono (fun _ _ h => Inox.Bridge.value_eq_mono_all hO h a b) (eq a b ha hb), refl, symm,
    trans⟩

/-- The equality of the program decides `E` on the elements `K` with any fuel: it never runs out of
fuel there, as the equality of values of sorts without an equality of their own doesn't. -/
def KeyAll (O : Oracle) (P : Program) (K : Value → Prop) (E : Value → Value → Bool) : Prop :=
  ∀ fuel a b, K a → K b → O.value_eq P fuel a b = .Ok (E a b)

/-- An equality that has a result with any fuel has that of `KeyEq`. -/
theorem KeyAll.of {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}
    (hE : KeyEq O P K E) (h : ∀ fuel a b, K a → K b → ∃ r, O.value_eq P fuel a b = .Ok r) :
    KeyAll O P K E := fun fuel a b ha hb =>
  let ⟨_, e⟩ := h fuel a b ha hb; e.trans (congrArg _ ((hE.eq a b ha hb).ok e))

theorem KeyAll.sub {O : Oracle} {P : Program} {K K' : Value → Prop} {E : Value → Value → Bool}
    (hT : KeyAll O P K E) (h : ∀ v, K' v → K v) : KeyAll O P K' E :=
  fun fuel a b ha hb => hT fuel a b (h a ha) (h b hb)

/-- `R` relates the elements of bags in a program to what the encoder makes of them in the program
`P`, whose equality decides that of the elements, `E`, with enough fuel: elements that hold bags are
compared by calling the equality of the encoder. -/
structure KeyRel (O : Oracle) (P : Program) (R : Value → Value → Prop) (E : Value → Value → Bool) :
    Prop where
  eq : ∀ a a' b b', R a a' → R b b' →
    ∃ m : Nat, ∀ fuel : Int, m ≤ fuel → O.value_eq P fuel a' b' = .Ok (E a b)

/-- The elements that `R` relates to an encoding. -/
def Dom (R : Value → Value → Prop) (v : Value) : Prop := ∃ v', R v v'

/-- The encodings that `R` relates an element to. -/
def Cod (R : Value → Value → Prop) (v' : Value) : Prop := ∃ v, R v v'

/-- Elements that the encoder keeps. -/
theorem KeyEq.rel {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool}
    (h : KeyEq O P K E) : KeyRel O P (fun v v' => v = v' ∧ K v) E :=
  ⟨by
    rintro a _ b _ ⟨rfl, ha⟩ ⟨rfl, hb⟩
    obtain ⟨N, hN⟩ := (h.eq a b ha hb).ev
    exact ⟨N.toNat, fun fuel hf => hN fuel (by omega)⟩⟩

section Entries
variable (E : Value → Value → Bool)

/-- The multiplicity of `v` in the entries. -/
def mult : List BagEntry → Value → Int
  | [], _ => 0
  | .BagEntry x n :: rest, v => if E x v then n else mult rest v

/-- The entries without that of `v`. -/
def remove : List BagEntry → Value → List BagEntry
  | [], _ => []
  | .BagEntry x n :: rest, v => if E x v then remove rest v else .BagEntry x n :: remove rest v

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
    · rw [ite_eq_left hxv, ih]
      by_cases hvw : E v w = true
      · rw [ite_eq_left hvw, ite_eq_left hvw]
      · rw [ite_eq_right hvw, ite_eq_right hvw]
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
    · exact canon_remove hE hrest hv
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

/-- The operations of the semantics compute these functions of the entries, with any fuel that they
don't run out of. -/
theorem bag_get_ends (hO : O.Sound) (hE : KeyEq O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → Ends (fun fuel => O.bag_get P fuel xs v) (mult E xs v)
  | [], _, _, _ => .const fun _ => by rw [hO.bag_get]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    refine (Ends.bind (hE.eq x v hx hv) (g := fun a fuel =>
      if _h : a = true then .Ok n else O.bag_get P fuel rest v) ?_).congr fun fuel => by
        rw [hO.bag_get]; cases h : O.value_eq P fuel x v <;> simp [h]
    cases h : E x v
    · simpa [mult, h] using bag_get_ends hO hE hrest hv
    · exact .const fun _ => by simp [mult, h]

theorem bag_remove_ends (hE : KeyEq O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → Ends (fun fuel => bag_remove O P fuel xs v) (remove E xs v)
  | [], _, _, _ => .const fun _ => by rw [bag_remove]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    refine (Ends.bind (hE.eq x v hx hv) (g := fun a fuel =>
      if _h : a = true then bag_remove O P fuel rest v else
        match bag_remove O P fuel rest v with
        | .Ok ys => .Ok (.BagEntry x n :: ys)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel) ?_).congr fun fuel => by
          rw [bag_remove]; cases h : O.value_eq P fuel x v <;> cases h' : bag_remove O P fuel rest v <;>
            simp [h, h']
    cases h : E x v
    · simp only [Bool.false_eq_true, dite_false, remove, h, ite_false]
      exact (Ends.bind (g := fun ys _ => .Ok (.BagEntry x n :: ys)) (bag_remove_ends hE hrest hv)
        (.const fun _ => rfl)).congr fun fuel => by cases h : bag_remove O P fuel rest v <;> simp [h]
    · simpa [remove, h] using bag_remove_ends hE hrest hv

theorem bag_set_ends (hE : KeyEq O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {v : Value}
    (hv : K v) (n : Int) : Ends (fun fuel => bag_set O P fuel xs v n) (set E xs v n) := by
  refine (Ends.bind (bag_remove_ends hE hxs hv) (g := fun ys _ =>
    if _h : (0 : Int) < n then .Ok (.BagEntry v n :: ys) else .Ok ys) ?_).congr fun fuel => by
      rw [bag_set]; cases h : bag_remove O P fuel xs v <;> simp [h]
  exact .const fun _ => by simp only [set]; split <;> rfl

theorem bag_set_nil (v : Value) (n : Int) : bag_set O P fuel [] v n = .Ok (set E [] v n) := by
  rw [bag_set, bag_remove]; simp only [set, remove]; split <;> rfl

theorem bag_add_all_ends (hO : O.Sound) (hE : KeyEq O P K E) : ∀ {xs acc : List BagEntry},
    Canon E K acc → Canon E K xs → Ends (fun fuel => bag_add_all O P fuel acc xs) (addAll E acc xs)
  | [], _, _, _ => .const fun _ => by rw [bag_add_all]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    refine (Ends.bind (bag_get_ends hO hE hacc hx) (g := fun m fuel =>
      match bag_set O P fuel acc x (m + n) with
      | .Ok acc2 => bag_add_all O P fuel acc2 rest
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) ?_).congr fun fuel => by
        rw [bag_add_all.eq_def]; simp only []
        cases h : O.bag_get P fuel acc x <;> simp only [h]
        rename_i m; cases h' : bag_set O P fuel acc x (m + n) <;> simp [h']
    exact (Ends.bind (g := fun acc2 fuel => bag_add_all O P fuel acc2 rest) (bag_set_ends hE hacc hx _)
      (bag_add_all_ends hO hE (canon_set hE hacc hx _) hrest)).congr fun fuel => by
        cases h : bag_set O P fuel acc x (mult E acc x + n) <;> simp [h]

theorem bag_merge_ends (hO : O.Sound) (hE : KeyEq O P K E) (op : BagOp) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs acc : List BagEntry}, Canon E K acc → Canon E K xs →
      Ends (fun fuel => bag_merge O P fuel op acc xs ys) (merge E op acc xs ys)
  | [], _, _, _ => .const fun _ => by rw [bag_merge]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    refine (Ends.bind (bag_get_ends hO hE hys hx) (g := fun m fuel =>
      match bag_set O P fuel acc x (bag_combine op n m) with
      | .Ok acc2 => bag_merge O P fuel op acc2 rest ys
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) ?_).congr fun fuel => by
        rw [bag_merge.eq_def]; simp only []
        cases h : O.bag_get P fuel ys x <;> simp only [h]
        rename_i m; cases h' : bag_set O P fuel acc x (bag_combine op n m) <;> simp [h']
    exact (Ends.bind (g := fun acc2 fuel => bag_merge O P fuel op acc2 rest ys)
      (bag_set_ends hE hacc hx _) (bag_merge_ends hO hE op hys (canon_set hE hacc hx _) hrest)).congr
        fun fuel => by cases h : bag_set O P fuel acc x (bag_combine op n (mult E ys x)) <;> simp [h]

/-- Where the elements are compared with any fuel, so are the operations. -/
theorem bag_get_eq (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → O.bag_get P fuel xs v = .Ok (mult E xs v)
  | [], _, _, _ => by rw [hO.bag_get]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    rw [hO.bag_get]
    simp only [hT _ x v hx hv, mult]
    split
    · rfl
    · exact bag_get_eq hO hE hT hrest hv

theorem bag_remove_eq (hE : KeyEq O P K E) (hT : KeyAll O P K E) : ∀ {xs : List BagEntry},
    Canon E K xs → ∀ {v : Value}, K v → bag_remove O P fuel xs v = .Ok (remove E xs v)
  | [], _, _, _ => by rw [bag_remove]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩, v, hv => by
    rw [bag_remove]
    simp only [hT _ x v hx hv, remove]
    split
    · exact bag_remove_eq hE hT hrest hv
    · rw [bag_remove_eq hE hT hrest hv]

theorem bag_set_eq (hE : KeyEq O P K E) (hT : KeyAll O P K E) {xs : List BagEntry} (hxs : Canon E K xs) {v : Value}
    (hv : K v) (n : Int) : bag_set O P fuel xs v n = .Ok (set E xs v n) := by
  rw [bag_set, bag_remove_eq hE hT hxs hv]
  simp only [set]
  split <;> rfl

theorem bag_add_all_eq (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) : ∀ {xs acc : List BagEntry},
    Canon E K acc → Canon E K xs → bag_add_all O P fuel acc xs = .Ok (addAll E acc xs)
  | [], _, _, _ => by rw [bag_add_all]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    rw [bag_add_all]
    simp only [bag_get_eq hO hE hT hacc hx, bag_set_eq hE hT hacc hx, addAll]
    exact bag_add_all_eq hO hE hT (canon_set hE hacc hx _) hrest

theorem bag_merge_eq (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) (op : BagOp) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs acc : List BagEntry}, Canon E K acc → Canon E K xs →
      bag_merge O P fuel op acc xs ys = .Ok (merge E op acc xs ys)
  | [], _, _, _ => by rw [bag_merge]; rfl
  | .BagEntry x n :: rest, acc, hacc, ⟨hx, _, _, hrest⟩ => by
    rw [bag_merge]
    simp only [bag_get_eq hO hE hT hys hx, bag_set_eq hE hT hacc hx, merge]
    exact bag_merge_eq hO hE hT op hys (canon_set hE hacc hx _) hrest

/-! ### The equality of bags -/

/-- Each entry of `xs` has its multiplicity in `ys`. -/
def sub (E : Value → Value → Bool) : List BagEntry → List BagEntry → Bool
  | [], _ => true
  | .BagEntry x n :: rest, ys => decide (n = mult E ys x) && sub E rest ys

theorem sub_bag_ends (hO : O.Sound) (hE : KeyEq O P K E) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs : List BagEntry}, Canon E K xs →
    Ends (fun fuel => O.sub_bag P fuel xs ys) (sub E xs ys)
  | [], _ => .const fun _ => by rw [hO.sub_bag]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩ => by
    refine (Ends.bind (bag_get_ends hO hE hys hx) (g := fun m fuel =>
      if _h : n = m then O.sub_bag P fuel rest ys else .Ok false) ?_).congr fun fuel => by
        rw [hO.sub_bag]; cases h : O.bag_get P fuel ys x <;> simp [h]
    by_cases h : n = mult E ys x
    · simpa [h, sub] using sub_bag_ends hO hE hys hrest
    · exact .const fun _ => by simp [h, sub]

theorem sub_bag_eq (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) {ys : List BagEntry}
    (hys : Canon E K ys) : ∀ {xs : List BagEntry}, Canon E K xs →
    O.sub_bag P fuel xs ys = .Ok (sub E xs ys)
  | [], _ => by rw [hO.sub_bag]; rfl
  | .BagEntry x n :: rest, ⟨hx, _, _, hrest⟩ => by
    rw [hO.sub_bag]
    simp only [bag_get_eq hO hE hT hys hx, sub]
    by_cases h : n = mult E ys x
    · simp [h, sub_bag_eq hO hE hT hys hrest]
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
theorem bag_eq_sub (hE : KeyEq O P K E) {xs ys : List BagEntry} (hxs : Canon E K xs)
    (hys : Canon E K ys) :
    (sub E xs ys && sub E ys xs) = decide (∀ w, K w → mult E xs w = mult E ys w) := by
  have half : ∀ {xs ys : List BagEntry}, Canon E K xs → Canon E K ys →
      sub E xs ys = true → ∀ w, K w → mult E xs w ≠ 0 → mult E xs w = mult E ys w := by
    intro xs ys hxs hys hsub w hw hne
    obtain ⟨x, n, hmem, hx, hn⟩ := mult_entry hne
    rw [← hn, sub_iff.1 hsub x n hmem]
    exact mult_congr hE hys (canon_key hxs hmem) hw hx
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

open Classical in
/-- `bag_value_ends`, where the elements are compared with any fuel. -/
theorem bag_value_eq (hO : O.Sound) (hE : KeyEq O P K E) (hT : KeyAll O P K E) {xs ys : List BagEntry}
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
  simp only [sub_bag_eq hO hE hT hys hxs, sub_bag_eq hO hE hT hxs hys]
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

open Classical in
/-- Two bags are equal when every element has the same multiplicity in both. -/
theorem bag_value_ends (hO : O.Sound) (hE : KeyEq O P K E) {xs ys : List BagEntry}
    (hxs : Canon E K xs) (hys : Canon E K ys) (t u : Ty) :
    Ends (fun fuel => O.value_eq P fuel (.BagV t xs) (.BagV u ys))
      (decide (∀ w, K w → mult E xs w = mult E ys w)) := by
  rw [← bag_eq_sub hE hxs hys]
  refine (Ends.bind (sub_bag_ends hO hE hys hxs) (g := fun a fuel =>
    if _h : a = true then O.sub_bag P fuel ys xs else .Ok false) ?_).congr fun fuel => by
      rw [hO.value_eq]; cases h : O.sub_bag P fuel xs ys <;> simp [h]
  cases h : sub E xs ys
  · exact .const fun _ => by simp
  · simpa using sub_bag_ends hO hE hxs hys

/-! ### Sets -/

theorem contains_ends (hO : O.Sound) (hE : KeyEq O P K E) {v : Value} (hv : K v) : ∀ {xs : List Value}, (∀ x ∈ xs, K x) →
    Ends (fun fuel => O.set_contains P fuel xs v) (xs.any (E · v))
  | [], _ => .const fun _ => by rw [hO.set_contains]; rfl
  | x :: xs, h => by
    refine (Ends.bind (hE.eq x v (h x (by simp)) hv) (g := fun a fuel =>
      if _h : a = true then .Ok true else O.set_contains P fuel xs v) ?_).congr fun fuel => by
        rw [hO.set_contains]; cases h : O.value_eq P fuel x v <;> simp [h]
    cases c : E x v
    · simpa [c] using contains_ends hO hE hv (xs := xs) fun y hy => h y (by simp [hy])
    · exact .const fun _ => by simp [c]

theorem subset_ends (hO : O.Sound) (hE : KeyEq O P K E) {ys : List Value} (hy : ∀ y ∈ ys, K y) : ∀ {xs : List Value}, (∀ x ∈ xs, K x) →
    Ends (fun fuel => O.subset P fuel xs ys) (xs.all fun x => ys.any (E · x))
  | [], _ => .const fun _ => by rw [hO.subset]; rfl
  | x :: xs, h => by
    refine (Ends.bind (contains_ends hO hE (h x (by simp)) hy) (g := fun a fuel =>
      if _h : a = true then O.subset P fuel xs ys else .Ok false) ?_).congr fun fuel => by
        rw [hO.subset]; cases h : O.set_contains P fuel ys x <;> simp [h]
    cases c : ys.any (E · x)
    · exact .const fun _ => by simp [c]
    · simpa [c] using subset_ends hO hE hy (xs := xs) fun y hy => h y (by simp [hy])


end Entries

/-! ## The encoding of a bag -/

/-- `t`, a value of the encoder's datatype, encodes the bag of the entries `xs`, whose elements `R`
relates to the keys of `t`: each element has the same multiplicity in `xs` as its encoding has in
`t`. -/
def Enc (O : Oracle) (P : Program) (N : Names) (R : Value → Value → Prop)
    (E : Value → Value → Bool) (xs : List BagEntry) (t : Value) : Prop :=
  (∃ d ks, Shape N (Cod R) t d ks) ∧ ∀ w w', R w w' → ∃ d, Mult O P N t w' d (mult E xs w)

section Encoding
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Value → Value → Prop}
  {E : Value → Value → Bool} {fuel : Int}

/-- The empty bag is `Leaf`. -/
theorem enc_empty (tps : List Ty) : Enc O P N R E [] (.ADTV N.leaf tps []) :=
  ⟨⟨_, _, .leaf tps⟩, fun _ w' _ => ⟨0, Mult.leaf tps w'⟩⟩

/-- The multiplicity that an `Elem` of `v` gives an element. -/
theorem mult_elem (hR : KeyRel O P R E) {v v' w w' : Value} (hv : R v v') (hw : R w w') (n : Int)
    (tps : List Ty) :
    ∃ d, Mult O P N (.ADTV N.elem tps [v', .IntV n]) w' d (if E v w then n else 0) :=
  let ⟨m, hm⟩ := hR.eq v v' w w' hv hw
  ⟨m, .elem tps v' w' n (E v w) m hm⟩

/-- The sum of two bags is the `Node` of the operation 0 of their encodings. -/
theorem enc_union (hE : KeyEq O Ps (Dom R) E) {xs ys : List BagEntry} (hxs : Canon E (Dom R) xs)
    (hys : Canon E (Dom R) ys) {a b : Value} (ha : Enc O P N R E xs a) (hb : Enc O P N R E ys b)
    (tps : List Ty) : Enc O P N R E (addAll E xs ys) (.ADTV N.node tps [.IntV 0, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, fun w w' hw => ?_⟩
  obtain ⟨d1, h1⟩ := h1 w w' hw
  obtain ⟨d2, h2⟩ := h2 w w' hw
  have := Mult.node tps 0 a b w' d1 d2 _ _ h1 h2
  rw [mult_addAll hE hxs hys ⟨w', hw⟩]
  exact ⟨_, by simpa [combine] using this⟩

/-- A bag with one more occurrence of `v` is the sum of its encoding and the `Elem` of the encoding
of `v` with the multiplicity 1. -/
theorem enc_add (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E) {xs : List BagEntry}
    (hxs : Canon E (Dom R) xs) {a v v' : Value} (ha : Enc O P N R E xs a) (hv : R v v')
    (tps tps' : List Ty) :
    Enc O P N R E (set E xs v (mult E xs v + 1))
      (.ADTV N.node tps [.IntV 0, a, .ADTV N.elem tps' [v', .IntV 1]]) := by
  obtain ⟨⟨_, _, s1⟩, h1⟩ := ha
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 (.elem tps' v' 1 ⟨v, hv⟩)⟩, fun w w' hw => ?_⟩
  have hv' : Dom R v := ⟨v', hv⟩
  have hw' : Dom R w := ⟨w', hw⟩
  obtain ⟨d1, h1⟩ := h1 w w' hw
  obtain ⟨d2, h2⟩ := mult_elem (N := N) hR hv hw 1 tps'
  have := Mult.node tps 0 a _ w' d1 d2 _ _ h1 h2
  rw [mult_set hE hxs hv' hw']
  have h0 := mult_nonneg hxs v
  refine ⟨max d1 d2 + 1, ?_⟩
  by_cases hvw : E v w = true
  · rw [ite_eq_left hvw, ite_eq_left (by omega), mult_congr hE hxs hv' hw' hvw]
    simpa [combine, hvw] using this
  · rw [ite_eq_right hvw]
    simpa [combine, hvw] using this

/-- The bag of the one element `v` with the multiplicity `n` is the `Node` of the operation 0 of
a `Leaf` and of the `Elem` of the encoding of `v` and `n`. -/
theorem enc_single (hR : KeyRel O P R E) {v v' : Value} (hv : R v v') (n : Int)
    (tps tps' tps'' : List Ty) :
    Enc O P N R E [.BagEntry v n]
      (.ADTV N.node tps [.IntV 0, .ADTV N.leaf tps'' [], .ADTV N.elem tps' [v', .IntV n]]) := by
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ (.leaf tps'') (.elem tps' v' n ⟨v, hv⟩)⟩,
    fun w w' hw => ?_⟩
  have h1 := Mult.leaf (O := O) (P := P) (N := N) tps'' w'
  obtain ⟨d2, h2⟩ := mult_elem (N := N) hR hv hw n tps'
  have := Mult.node tps 0 _ _ w' 0 d2 _ _ h1 h2
  exact ⟨max 0 d2 + 1, by by_cases hvw : E v w = true <;> simpa [mult, combine, hvw] using this⟩

/-- The difference of two bags is the `Node` of the operation 1 of their encodings. -/
theorem enc_difference (hE : KeyEq O Ps (Dom R) E) {xs ys : List BagEntry}
    (hxs : Canon E (Dom R) xs) (hys : Canon E (Dom R) ys) {a b : Value}
    (ha : Enc O P N R E xs a) (hb : Enc O P N R E ys b) (tps : List Ty) :
    Enc O P N R E (merge E .DifferenceOp [] xs ys) (.ADTV N.node tps [.IntV 1, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, fun w w' hw => ?_⟩
  obtain ⟨d1, h1⟩ := h1 w w' hw
  obtain ⟨d2, h2⟩ := h2 w w' hw
  have := Mult.node tps 1 a b w' d1 d2 _ _ h1 h2
  rw [mult_merge hE _ hys (acc := []) (by trivial) hxs ⟨w', hw⟩]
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
  rw [e]; exact ⟨_, this⟩

/-- The intersection of two bags is the `Node` of the operation 2 of their encodings. -/
theorem enc_intersection (hE : KeyEq O Ps (Dom R) E) {xs ys : List BagEntry}
    (hxs : Canon E (Dom R) xs) (hys : Canon E (Dom R) ys) {a b : Value}
    (ha : Enc O P N R E xs a) (hb : Enc O P N R E ys b) (tps : List Ty) :
    Enc O P N R E (merge E .IntersectionOp [] xs ys) (.ADTV N.node tps [.IntV 2, a, b]) := by
  obtain ⟨⟨_, _, s1⟩, h1⟩ := ha
  obtain ⟨⟨_, _, s2⟩, h2⟩ := hb
  refine ⟨⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, fun w w' hw => ?_⟩
  obtain ⟨d1, h1⟩ := h1 w w' hw
  obtain ⟨d2, h2⟩ := h2 w w' hw
  have := Mult.node tps 2 a b w' d1 d2 _ _ h1 h2
  rw [mult_merge hE _ hys (acc := []) (by trivial) hxs ⟨w', hw⟩]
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
  rw [e]; exact ⟨_, this⟩

/-- An element whose encoding has a nonzero multiplicity in a value of the encoder's datatype is
equal to one that a key encodes. -/
theorem shape_mult (hR : KeyRel O P R E) {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N (Cod R) t d ks) {w w' : Value} (hw : R w w') :
    ∃ d m, Mult O P N t w' d m ∧ (m ≠ 0 → ∃ k' ∈ ks, ∃ k, R k k' ∧ E k w = true) := by
  induction h with
  | leaf tps => exact ⟨0, 0, .leaf tps w', fun h => absurd rfl h⟩
  | elem tps k' n hk =>
    obtain ⟨k, hk⟩ := hk
    obtain ⟨d, hd⟩ := mult_elem (N := N) hR hk hw n tps
    refine ⟨d, _, hd, fun h => ?_⟩
    by_cases c : E k w = true
    · exact ⟨k', List.mem_singleton.2 rfl, k, hk, c⟩
    · simp [c] at h
  | node tps op l r _ _ ks1 ks2 _ _ ih1 ih2 =>
    obtain ⟨d1, m1, h1, k1⟩ := ih1
    obtain ⟨d2, m2, h2, k2⟩ := ih2
    refine ⟨_, _, .node tps op l r w' d1 d2 m1 m2 h1 h2, fun h => ?_⟩
    by_cases c1 : m1 = 0
    · by_cases c2 : m2 = 0
      · simp [combine, c1, c2] at h
      · obtain ⟨k, hk, e⟩ := k2 c2
        exact ⟨k, List.mem_append.2 (.inr hk), e⟩
    · obtain ⟨k, hk, e⟩ := k1 c1
      exact ⟨k, List.mem_append.2 (.inl hk), e⟩

/-- An element has one multiplicity in a value of the encoder's datatype. -/
theorem mult_func (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {t w : Value}
    {d d' : Nat} {m m' : Int} (h : Mult O P N t w d m) (h' : Mult O P N t w d' m') : m = m' := by
  have e := get_eval (A := (asmC noGraph O P)) hO hN hP h ((max d d' : Nat) + 1) [] [] (by omega)
  have e' := get_eval (A := (asmC noGraph O P)) hO hN hP h' ((max d d' : Nat) + 1) [] [] (by omega)
  rw [e] at e'
  cases e'
  rfl

/-- An element of a nonzero multiplicity in a bag is equal to one that a key of its encoding
encodes. -/
theorem enc_support (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hR : KeyRel O P R E)
    {xs : List BagEntry} {t : Value} {d : Nat} {ks : List Value} (s : Shape N (Cod R) t d ks)
    (h : ∀ w w', R w w' → ∃ d, Mult O P N t w' d (mult E xs w)) {w w' : Value} (hw : R w w')
    (hne : mult E xs w ≠ 0) : ∃ k' ∈ ks, ∃ k, R k k' ∧ E k w = true := by
  obtain ⟨_, m, hm, hk⟩ := shape_mult (O := O) (P := P) hR s hw
  obtain ⟨_, h⟩ := h w w' hw
  exact hk (mult_func hO hN hP hm h ▸ hne)

/-- The keys of a value of the encoder's datatype are of its own keys. -/
theorem shape_own {K : Value → Prop} {t : Value} {d : Nat} {ks : List Value}
    (h : Shape N K t d ks) : ∀ {ls : List Value}, (∀ k ∈ ks, k ∈ ls) → Shape N (· ∈ ls) t d ks := by
  induction h with
  | leaf tps => exact fun _ => .leaf tps
  | elem tps k n _ => exact fun h => .elem tps k n (h k (List.mem_singleton.2 rfl))
  | node tps op l r d1 d2 ks1 ks2 _ _ ih1 ih2 =>
    exact fun h => .node tps op l r d1 d2 ks1 ks2
      (ih1 fun k hk => h k (List.mem_append.2 (.inl hk)))
      (ih2 fun k hk => h k (List.mem_append.2 (.inr hk)))

/-- Bounds on finitely many values have a common one. -/
theorem exists_bound {p : Value → Nat → Prop} : ∀ {ls : List Value}, (∀ k ∈ ls, ∃ d, p k d) →
    ∃ D, ∀ k ∈ ls, ∃ d, d ≤ D ∧ p k d
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | k :: ls, h => by
    obtain ⟨d, hd⟩ := h k List.mem_cons_self
    obtain ⟨D, hD⟩ := exists_bound fun k hk => h k (List.mem_cons_of_mem _ hk)
    refine ⟨max d D, fun k' hk' => ?_⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact ⟨d, by omega, hd⟩
    · obtain ⟨d', h1, h2⟩ := hD k' hk'
      exact ⟨d', by omega, h2⟩

open Classical in
/-- The equality of the encoder's datatype on the encodings of two bags is the equality of
the bags, with enough fuel. -/
theorem enc_equal {A : Asm} (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O Ps (Dom R) E)
    (hR : KeyRel O P R E) {a b : Value}
    {tps : List Ty} {xs ys : List BagEntry} (hxs : Canon E (Dom R) xs) (hys : Canon E (Dom R) ys)
    (ha : Enc O P N R E xs a) (hb : Enc O P N R E ys b) :
    let r := decide (∀ w, Dom R w → mult E xs w = mult E ys w)
    (∀ fuel : Int, fcallA A noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV r) ∨
        fcallA A noGraph O P fuel eq tps [] [a, b] = .OutOfFuel) ∧
    ∃ m : Int, ∀ fuel : Int, m ≤ fuel → fcallA A noGraph O P fuel eq tps [] [a, b] = .Ok (.BoolV r) := by
  obtain ⟨⟨da, ks1, sa⟩, h1⟩ := ha
  obtain ⟨⟨db, ks2, sb⟩, h2⟩ := hb
  -- the element that a key encodes
  let g : Value → Value := fun k' => if h : ∃ k, R k k' then h.choose else k'
  have hg : ∀ k', Cod R k' → R (g k') k' := fun k' h => by
    simp only [g, show (∃ k, R k k') from h, dite_true]
    exact h.choose_spec
  have hks : ∀ k' ∈ ks1 ++ ks2, Cod R k' := fun k' hk => by
    rcases List.mem_append.1 hk with c | c
    · exact shape_keys sa k' c
    · exact shape_keys sb k' c
  have e : (∀ k' ∈ ks1 ++ ks2, mult E xs (g k') = mult E ys (g k')) ↔
      ∀ w, Dom R w → mult E xs w = mult E ys w := by
    constructor
    · rintro h w ⟨w', hw⟩
      have hw' : Dom R w := ⟨w', hw⟩
      have at_key : ∀ k' ∈ ks1 ++ ks2, ∀ k, R k k' → E k w = true →
          mult E xs w = mult E ys w := by
        intro k' hk' k hk e
        have hgk := hg k' ⟨k, hk⟩
        -- two elements of one encoding have the same multiplicities
        have same : ∀ {zs : List BagEntry} {t : Value},
            (∀ w w', R w w' → ∃ d, Mult O P N t w' d (mult E zs w)) →
              mult E zs (g k') = mult E zs k := fun h => by
          obtain ⟨_, m1⟩ := h _ _ hgk
          obtain ⟨_, m2⟩ := h _ _ hk
          exact mult_func hO hN hP m1 m2
        have hkK : Dom R k := ⟨k', hk⟩
        rw [← mult_congr hE hxs hkK hw' e, ← mult_congr hE hys hkK hw' e, ← same h1, ← same h2]
        exact h k' hk'
      by_cases c1 : mult E xs w = 0
      · by_cases c2 : mult E ys w = 0
        · rw [c1, c2]
        · obtain ⟨k', hk', k, hk, e⟩ := enc_support hO hN hP hR sb h2 hw c2
          exact at_key k' (List.mem_append.2 (.inr hk')) k hk e
      · obtain ⟨k', hk', k, hk, e⟩ := enc_support hO hN hP hR sa h1 hw c1
        exact at_key k' (List.mem_append.2 (.inl hk')) k hk e
    · intro h k' hk'
      exact h _ ⟨k', hg k' (hks k' hk')⟩
  obtain ⟨D1, hD1⟩ := exists_bound (ls := ks1 ++ ks2) fun k' hk' => h1 _ _ (hg k' (hks k' hk'))
  obtain ⟨D2, hD2⟩ := exists_bound (ls := ks1 ++ ks2) fun k' hk' => h2 _ _ (hg k' (hks k' hk'))
  have := equal_call (A := A) hO hN hP hQ h12 (tps := tps) (f := fun k' => mult E xs (g k'))
    (g := fun k' => mult E ys (g k')) (shape_own sa fun k hk => List.mem_append.2 (.inl hk))
    (shape_own sb fun k hk => List.mem_append.2 (.inr hk)) hD1 hD2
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
