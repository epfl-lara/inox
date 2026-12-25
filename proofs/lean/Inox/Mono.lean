/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ContainsFunction
public import Inox.Semantics
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section


/-!
# Fuel monotonicity of the generated evaluator, on a first-order fragment

`eval O P g fuel env e` and `call O P g fuel f tps tenv vs`, guarded or not, (`proofs/semantics/Inox/Semantics.lean`,
generated from `semantics.md`) answer `OutOfFuel` when the fuel runs out. This module proves that
more fuel never changes another result (`eval_mono`, `call_mono'`), for the expressions of `Frag`
in a program whose function bodies are in `Frag` (`ProgFrag`). So a call has at most one value,
whatever fuel finds it (`call_ok_unique`), which is what makes the interpretation of a function
by its calls well defined (`Inox/Bridge.lean`).

`Frag` leaves out `Application`, which calls the body of a closure through `apply`, `Forall` and
`UninterpretedCall`, which go through the oracle, and the operations on strings and
floating-point numbers.
-/

namespace Inox.Bridge
open Inox.Semantics

/-- `r'` is `r`, unless `r` is `OutOfFuel`: what a result becomes with more fuel. -/
def Le {α : Type} (r r' : Result α) : Prop := r = .OutOfFuel ∨ r' = r

theorem Le.ok {α : Type} {r r' : Result α} {v : α} (h : Le r r') (e : r = .Ok v) :
    r' = .Ok v := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.stuck {α : Type} {r r' : Result α} (h : Le r r') (e : r = .Stuck) : r' = .Stuck := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.refl {α : Type} (r : Result α) : Le r r := Or.inr rfl

macro "le_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact Or.inl rfl
  | (rw [Le.ok $h heq]; dsimp only)
  | (rw [Le.stuck $h heq]; exact Le.refl _)))

/-- The fragment on which fuel monotonicity is proved. -/
inductive Frag : Expr → Prop where
  | assume {p b} : Frag p → Frag b → Frag (.Assume p b)
  | var {x} : Frag (.Variable x)
  | let_ {x v b} : Frag v → Frag b → Frag (.Let x v b)
  | lambda {ps b} : Frag (.Lambda ps b)
  | error : Frag .Error
  | invoke {f tps args} : (∀ a ∈ args, Frag a) → Frag (.FunctionInvocation f tps args)
  | ite {c t e} : Frag c → Frag t → Frag e → Frag (.IfExpr c t e)
  | char {c} : Frag (.CharLiteral c)
  | bv {s w x} : Frag (.BVLiteral s w x)
  | int {i} : Frag (.IntegerLiteral i)
  | frac {n d} : Frag (.FractionLiteral n d)
  | bool {b} : Frag (.BooleanLiteral b)
  | string {cs} : Frag (.StringLiteral cs)
  | unit : Frag .UnitLiteral
  | adt {c tps args} : (∀ a ∈ args, Frag a) → Frag (.ADT c tps args)
  | isCons {a c} : Frag a → Frag (.IsConstructor a c)
  | select {a s} : Frag a → Frag (.ADTSelector a s)
  | equals {a b} : Frag a → Frag b → Frag (.Equals a b)
  | and {es} : (∀ a ∈ es, Frag a) → Frag (.And es)
  | or {es} : (∀ a ∈ es, Frag a) → Frag (.Or es)
  | implies {a b} : Frag a → Frag b → Frag (.Implies a b)
  | not {a} : Frag a → Frag (.Not a)
  | plus {a b} : Frag a → Frag b → Frag (.Plus a b)
  | minus {a b} : Frag a → Frag b → Frag (.Minus a b)
  | uminus {a} : Frag a → Frag (.UMinus a)
  | times {a b} : Frag a → Frag b → Frag (.Times a b)
  | div {a b} : Frag a → Frag b → Frag (.Division a b)
  | rem {a b} : Frag a → Frag b → Frag (.Remainder a b)
  | mod {a b} : Frag a → Frag b → Frag (.Modulo a b)
  | lt {a b} : Frag a → Frag b → Frag (.LessThan a b)
  | gt {a b} : Frag a → Frag b → Frag (.GreaterThan a b)
  | le {a b} : Frag a → Frag b → Frag (.LessEquals a b)
  | ge {a b} : Frag a → Frag b → Frag (.GreaterEquals a b)
  | bvnot {a} : Frag a → Frag (.BVNot a)
  | u2s {a} : Frag a → Frag (.BVUnsignedToSigned a)
  | s2u {a} : Frag a → Frag (.BVSignedToUnsigned a)
  | bvand {a b} : Frag a → Frag b → Frag (.BVAnd a b)
  | bvor {a b} : Frag a → Frag b → Frag (.BVOr a b)
  | bvxor {a b} : Frag a → Frag b → Frag (.BVXor a b)
  | shl {a b} : Frag a → Frag b → Frag (.BVShiftLeft a b)
  | ashr {a b} : Frag a → Frag b → Frag (.BVAShiftRight a b)
  | lshr {a b} : Frag a → Frag b → Frag (.BVLShiftRight a b)
  | narrow {a v} : Frag a → Frag (.BVNarrowingCast a v)
  | widen {a v} : Frag a → Frag (.BVWideningCast a v)
  | finiteSet {es A} : (∀ a ∈ es, Frag a) → Frag (.FiniteSet es A)
  | setAdd {s a} : Frag s → Frag a → Frag (.SetAdd s a)
  | elementOf {a s} : Frag a → Frag s → Frag (.ElementOfSet a s)
  | subsetOf {a b} : Frag a → Frag b → Frag (.SubsetOf a b)
  | setUnion {a b} : Frag a → Frag b → Frag (.SetUnion a b)
  | setInter {a b} : Frag a → Frag b → Frag (.SetIntersection a b)
  | setDiff {a b} : Frag a → Frag b → Frag (.SetDifference a b)
  | mapApply {m k} : Frag m → Frag k → Frag (.MapApply m k)
  | mapUpdated {m k w} : Frag m → Frag k → Frag w → Frag (.MapUpdated m k w)

/-- Every function of the program has a body in the fragment. -/
def ProgFrag : Program → Prop
  | .Program fs _ _ _ _ _ => ∀ g tps ps pts r body, FunDef.FunDef g tps ps pts r body ∈ fs → Frag body

theorem lookup_fun_mem {fs : List FunDef} {f : Id} {fd : FunDef} (h : lookup_fun fs f = .Ok fd) :
    fd ∈ fs := by
  induction fs with
  | nil => rw [lookup_fun] at h; cases h
  | cons g rest ih =>
    rw [lookup_fun] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

section
variable {O : Oracle} {P : Program} {n m : Int} {g : Bool}

theorem le_bool {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_bool O P g n env e) (eval_bool O P g m env e) := by
  rw [eval_bool, eval_bool]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_set O P g n env e) (eval_set O P g m env e) := by
  rw [eval_set, eval_set]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_list O P g n env es) (eval_list O P g m env es) := by
  induction es with
  | nil => rw [eval_list, eval_list]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_list, eval_list]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_and O P g n env es) (eval_and O P g m env es) := by
  induction es with
  | nil => rw [eval_and, eval_and]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_and, eval_and]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_or O P g n env es) (eval_or O P g m env es) := by
  induction es with
  | nil => rw [eval_or, eval_or]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_or, eval_or]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

/-! ## Fuel monotonicity of the comparison of values

The equality of values compares the values of a sort with an equality by calling it at the fuel
of the evaluation, so it is monotone in the fuel where calls are. -/

/-- `value_eq` at the fuels `n` and `m` of the values `a` and `b`. -/
def VeLe (O : Oracle) (P : Program) (n m : Int) (a b : Value) : Prop :=
  Le (O.value_eq P n a b) (O.value_eq P m a b)

/-- A value that `map_get` gives: the default or the value of an entry. -/
def MapVal (xs : List MapEntry) (d a : Value) : Prop := a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs

theorem map_get_val (hO : O.SoundRest) {fuel : Int} {k d a : Value} :
    ∀ {xs : List MapEntry}, O.map_get P fuel xs k d = .Ok a → MapVal xs d a
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases map_get_val hO h with h | ⟨y, hy⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy⟩
    · cases h
    · cases h

theorem le_values_eq (hO : O.SoundRest) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m x y) → Le (O.values_eq P n xs ys) (O.values_eq P m xs ys)
  | [], ys, _ => by rw [hO.values_eq P n, hO.values_eq P m]; exact Le.refl _
  | _ :: _, [], _ => by rw [hO.values_eq P n, hO.values_eq P m]; exact Le.refl _
  | x :: xr, y :: yr, h => by
    rw [hO.values_eq P n, hO.values_eq P m]
    dsimp only
    le_step (h x List.mem_cons_self y List.mem_cons_self)
    split
    · exact le_values_eq hO fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact Le.refl _

theorem le_set_contains (hO : O.SoundRest) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, VeLe O P n m x v) → Le (O.set_contains P n xs v) (O.set_contains P m xs v)
  | [], _ => by rw [hO.set_contains P n, hO.set_contains P m]; exact Le.refl _
  | x :: rest, h => by
    rw [hO.set_contains P n, hO.set_contains P m]
    dsimp only
    le_step (h x List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_set_contains hO fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem le_subset (hO : O.SoundRest) {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m y x) → Le (O.subset P n xs ys) (O.subset P m xs ys)
  | [], _ => by rw [hO.subset P n, hO.subset P m]; exact Le.refl _
  | x :: rest, h => by
    rw [hO.subset P n, hO.subset P m]
    dsimp only
    le_step (le_set_contains hO fun y hy => h x List.mem_cons_self y hy)
    split
    · exact le_subset hO fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_bag_get (hO : O.SoundRest) {v : Value} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeLe O P n m x v) →
    Le (O.bag_get P n xs v) (O.bag_get P m xs v)
  | [], _ => by rw [hO.bag_get P n, hO.bag_get P m]; exact Le.refl _
  | .BagEntry x k :: rest, h => by
    rw [hO.bag_get P n, hO.bag_get P m]
    dsimp only
    le_step (h x k List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_bag_get hO fun a j ha => h a j (List.mem_cons_of_mem _ ha)

theorem le_sub_bag (hO : O.SoundRest) {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys → VeLe O P n m y x) →
    Le (O.sub_bag P n xs ys) (O.sub_bag P m xs ys)
  | [], _ => by rw [hO.sub_bag P n, hO.sub_bag P m]; exact Le.refl _
  | .BagEntry x k :: rest, h => by
    rw [hO.sub_bag P n, hO.sub_bag P m]
    dsimp only
    le_step (le_bag_get hO fun y j hy => h x k List.mem_cons_self y j hy)
    split
    · exact le_sub_bag hO fun a i ha => h a i (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_map_get (hO : O.SoundRest) {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeLe O P n m x k) →
    Le (O.map_get P n xs k d) (O.map_get P m xs k d)
  | [], _ => by rw [hO.map_get P n, hO.map_get P m]; exact Le.refl _
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get P n, hO.map_get P m]
    dsimp only
    le_step (h x v List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_map_get hO fun a w ha => h a w (List.mem_cons_of_mem _ ha)

theorem le_same_entries (hO : O.SoundRest) {ks0 xs ys : List MapEntry} {d e : Value}
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs → VeLe O P n m x k)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ ys → VeLe O P n m x k)
    (hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b) : ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ ks0) →
    Le (O.same_entries P n ks xs d ys e) (O.same_entries P m ks xs d ys e)
  | [], _ => by rw [hO.same_entries P n, hO.same_entries P m]; exact Le.refl _
  | .MapEntry k w :: rest, hk => by
    rw [hO.same_entries P n, hO.same_entries P m]
    dsimp only
    have hk0 := hk k w List.mem_cons_self
    split
    · rename_i a ha
      rw [(le_map_get (d := d) hO (hx k w hk0)).ok ha]
      dsimp only
      split
      · rename_i b hb
        rw [(le_map_get (d := e) hO (hy k w hk0)).ok hb]
        dsimp only
        le_step (hv a b (map_get_val hO ha) (map_get_val hO hb))
        le_step (le_same_entries hO hx hy hv fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h'))
        exact Le.refl _
      · rename_i hb
        rw [(le_map_get (d := e) hO (hy k w hk0)).stuck hb]; exact Le.refl _
      · exact Or.inl rfl
    · rename_i ha
      rw [(le_map_get (d := d) hO (hx k w hk0)).stuck ha]; exact Le.refl _
    · exact Or.inl rfl

theorem sizeOf_mem_lt {α : Type} [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) :
    sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem h

theorem le_distinct_keys (hO : O.SoundRest) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ k w, MapEntry.MapEntry k w ∈ es → ∀ x, (x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) →
      VeLe O P n m x k) →
    Le (distinct_keys O P n acc es) (distinct_keys O P m acc es)
  | [], _, _ => by simp only [distinct_keys]; exact Le.refl _
  | .MapEntry k w :: rest, acc, h => by
    simp only [distinct_keys]
    le_step (le_set_contains hO fun x hx => h k w List.mem_cons_self x (.inl hx))
    split
    · exact le_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_tail hx)
    · le_step (le_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_step hx))
      exact Le.refl _

theorem mem_map_keys : ∀ {xs : List MapEntry} {x : Value}, x ∈ map_keys xs →
    ∃ v, MapEntry.MapEntry x v ∈ xs
  | [], _, h => by simp [map_keys] at h
  | .MapEntry k v :: rest, x, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨v, List.mem_cons_self⟩
    · obtain ⟨w, hw⟩ := mem_map_keys h
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

/-- Whether the keys of two maps cover their type is monotone in the fuel where the comparisons
of their keys are. -/
theorem le_keys_cover (hO : O.SoundRest) {t : Ty} {xs ys : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → ∀ x w',
      MapEntry.MapEntry x w' ∈ append_entries xs ys → VeLe O P n m x k) :
    Le (keys_cover O P n t xs ys) (keys_cover O P m t xs ys) := by
  simp only [keys_cover]
  split
  · exact Le.refl _
  · le_step (le_distinct_keys hO fun k w hk x hx => by
      rcases hx with hx | ⟨w', hw⟩
      · cases hx
      · exact h k w hk x w' hw)
    exact Le.refl _

/-- The equality of values is monotone in the fuel where calls are. -/
theorem le_value_eq (hO : O.SoundRest)
    (hcall : ∀ c f, sort_equality P c = some f →
      ∀ tps tenv vs, Le (call O P false n f tps tenv vs) (call O P false m f tps tenv vs)) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → VeLe O P n m a b
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := le_value_eq hO hcall N
    unfold VeLe
    rw [hO.value_eq P n a b, hO.value_eq P m a b]
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        dsimp only
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        exact le_values_eq hO fun x hx y hy =>
          ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
      | _ => exact Le.refl _
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        dsimp only
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        have h1 : ∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        have h2 : ∀ x ∈ ys, ∀ y ∈ xs, VeLe O P n m y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        le_step (le_subset hO h1)
        split
        · exact le_subset hO h2
        · exact Le.refl _
      | _ => exact Le.refl _
    | BagV A xs =>
      cases b with
      | BagV B ys =>
        dsimp only
        simp only [Value.BagV.sizeOf_spec] at hs hs'
        have hk : ∀ {zs : List BagEntry} {x : Value} {k : Int}, BagEntry.BagEntry x k ∈ zs →
            sizeOf x < sizeOf zs := by
          intro zs x k h
          have := sizeOf_mem_lt h
          simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
        le_step (le_sub_bag hO fun x k hx y j hy =>
          ih y x (by have := hk hy; omega) (by have := hk hx; omega))
        split
        · exact le_sub_bag hO fun x k hx y j hy =>
            ih y x (by have := hk hy; omega) (by have := hk hx; omega)
        · exact Le.refl _
      | _ => exact Le.refl _
    | MapV A B xs d =>
      cases b with
      | MapV C D ys e =>
        dsimp only
        simp only [Value.MapV.sizeOf_spec] at hs hs'
        have hval : ∀ {zs : List MapEntry} {z w : Value}, MapVal zs z w →
            sizeOf w ≤ sizeOf z + sizeOf zs := by
          intro zs z w h
          rcases h with rfl | ⟨x, hx⟩
          · omega
          · have := sizeOf_mem_lt hx
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        have hkey : ∀ {zs : List MapEntry} {x v : Value}, MapEntry.MapEntry x v ∈ zs →
            sizeOf x < sizeOf zs := by
          intro zs x v h
          have := sizeOf_mem_lt h
          simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        le_step (ih d e (by omega) (by omega))
        split
        · have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b :=
            fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
          have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
              (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
              ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
              VeLe O P n m x k :=
            fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
          have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
            fun k w h => by have := hkey h; omega
          have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
            fun k w h => by have := hkey h; omega
          le_step (le_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) fun _ _ h => h)
          split
          · exact le_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) fun _ _ h => h
          · exact Le.refl _
        · le_step (le_keys_cover hO fun y w hy x v hx =>
            ih x y (append_key_lt (N := N) (by omega) (by omega) hx)
              (append_key_lt (N := N) (by omega) (by omega) hy))
          split
          · have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b :=
              fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
            have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
                (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
                ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
                VeLe O P n m x k :=
              fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
            have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            le_step (le_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) fun _ _ h => h)
            split
            · exact le_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) fun _ _ h => h
            · exact Le.refl _
          · exact Le.refl _
      | _ => exact Le.refl _
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        dsimp only
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        split
        · -- the equivalence of a quotient on the representations, the one field of each value
          rename_i hse
          rcases xs with _ | ⟨x, _ | ⟨x', xs'⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨y', ys'⟩⟩ <;>
            (try dsimp only) <;> first
            | exact Le.refl _
            | (le_step (hcall _ _ hse _ _ _)
               exact Le.refl _)
        · split
          · exact le_values_eq hO fun x hx y hy =>
              ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
          · exact Le.refl _
      | _ => exact Le.refl _
    | _ => exact Le.refl _

/-- `le_value_eq` of all values. -/
theorem le_value_eq' (hO : O.SoundRest)
    (hcall : ∀ f tps tenv vs, Le (call O P false n f tps tenv vs) (call O P false m f tps tenv vs))
    (a b : Value) : VeLe O P n m a b :=
  le_value_eq hO (fun _ _ _ => hcall _) (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)

theorem Le.antisymm {α : Type} {r r' : Result α} (h : Le r r') (h' : Le r' r) : r = r' := by
  rcases h with h | h
  · rcases h' with h' | h'
    · rw [h, h']
    · exact h'
  · exact h.symm

/-- The equality of values of a program without equalities of sorts is the same at all fuels. -/
theorem value_eq_fuel (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (n m : Int)
    (a b : Value) : O.value_eq P n a b = O.value_eq P m a b :=
  Le.antisymm
    (le_value_eq hO.toSoundRest (fun c f h => by rw [hEq c] at h; cases h) (sizeOf a + sizeOf b + 1) a b
      (by omega) (by omega))
    (le_value_eq hO.toSoundRest (fun c f h => by rw [hEq c] at h; cases h) (sizeOf a + sizeOf b + 1) a b
      (by omega) (by omega))

theorem veLe_fuel (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (n m : Int)
    (a b : Value) : VeLe O P n m a b := Or.inr (value_eq_fuel hO hEq m n a b)

section
variable (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b)
include hO hve

theorem le_set_insert {xs : List Value} {v : Value} :
    Le (set_insert O P n xs v) (set_insert O P m xs v) := by
  rw [set_insert, set_insert]
  split
  · exact Le.refl _
  le_step (le_set_contains (xs := without_functions xs) hO.toSoundRest fun x _ => hve x v)
  exact Le.refl _

theorem le_set_insert_all : ∀ {xs vs : List Value},
    Le (set_insert_all O P n xs vs) (set_insert_all O P m xs vs)
  | _, [] => by rw [set_insert_all, set_insert_all]; exact Le.refl _
  | xs, v :: rest => by
    rw [set_insert_all, set_insert_all]
    le_step (le_set_insert hO hve (xs := xs) (v := v))
    exact le_set_insert_all

theorem le_set_filter {ys : List Value} {keep : Bool} : ∀ {xs : List Value},
    Le (set_filter O P n xs ys keep) (set_filter O P m xs ys keep)
  | [] => by rw [set_filter, set_filter]; exact Le.refl _
  | x :: rest => by
    rw [set_filter, set_filter]
    le_step (le_set_contains hO.toSoundRest fun y _ => hve y x)
    le_step (le_set_filter (xs := rest))
    exact Le.refl _

theorem le_subset' {xs ys : List Value} : Le (O.subset P n xs ys) (O.subset P m xs ys) :=
  le_subset hO.toSoundRest fun _ _ _ _ => hve _ _

theorem le_set_contains' {xs : List Value} {v : Value} :
    Le (O.set_contains P n xs v) (O.set_contains P m xs v) :=
  le_set_contains hO.toSoundRest fun _ _ => hve _ _

theorem le_map_get' {xs : List MapEntry} {k d : Value} :
    Le (O.map_get P n xs k d) (O.map_get P m xs k d) :=
  le_map_get hO.toSoundRest fun _ _ _ => hve _ _

omit hO in
theorem le_map_remove {k : Value} : ∀ {xs : List MapEntry},
    Le (map_remove O P n xs k) (map_remove O P m xs k)
  | [] => by rw [map_remove, map_remove]; exact Le.refl _
  | .MapEntry x v :: rest => by
    rw [map_remove, map_remove]
    le_step (hve x k)
    split
    · exact le_map_remove (xs := rest)
    · le_step (le_map_remove (xs := rest)); exact Le.refl _

omit hO in
theorem le_map_put {xs : List MapEntry} {k v : Value} :
    Le (map_put O P n xs k v) (map_put O P m xs k v) := by
  rw [map_put, map_put]
  le_step (le_map_remove hve (xs := xs) (k := k))
  exact Le.refl _

theorem le_bag_get' {xs : List BagEntry} {v : Value} :
    Le (O.bag_get P n xs v) (O.bag_get P m xs v) :=
  le_bag_get hO.toSoundRest fun _ _ _ => hve _ _

theorem le_sub_bag' {xs ys : List BagEntry} : Le (O.sub_bag P n xs ys) (O.sub_bag P m xs ys) :=
  le_sub_bag hO.toSoundRest fun _ _ _ _ _ _ => hve _ _

omit hO in
theorem le_bag_remove {v : Value} : ∀ {xs : List BagEntry},
    Le (bag_remove O P n xs v) (bag_remove O P m xs v)
  | [] => by rw [bag_remove, bag_remove]; exact Le.refl _
  | .BagEntry x k :: rest => by
    rw [bag_remove, bag_remove]
    le_step (hve x v)
    split
    · exact le_bag_remove (xs := rest)
    · le_step (le_bag_remove (xs := rest)); exact Le.refl _

omit hO in
theorem le_bag_set {xs : List BagEntry} {v : Value} {k : Int} :
    Le (bag_set O P n xs v k) (bag_set O P m xs v k) := by
  rw [bag_set, bag_set]
  le_step (le_bag_remove hve (xs := xs) (v := v))
  exact Le.refl _

theorem le_bag_merge {op : BagOp} {ys : List BagEntry} : ∀ {acc xs : List BagEntry},
    Le (bag_merge O P n op acc xs ys) (bag_merge O P m op acc xs ys)
  | _, [] => by rw [bag_merge, bag_merge]; exact Le.refl _
  | acc, .BagEntry x k :: rest => by
    rw [bag_merge, bag_merge]
    le_step (le_bag_get' hO hve (xs := ys) (v := x))
    le_step (le_bag_set hve (xs := acc) (v := x))
    exact le_bag_merge

theorem le_bag_add_all : ∀ {acc xs : List BagEntry},
    Le (bag_add_all O P n acc xs) (bag_add_all O P m acc xs)
  | _, [] => by rw [bag_add_all, bag_add_all]; exact Le.refl _
  | acc, .BagEntry x k :: rest => by
    rw [bag_add_all, bag_add_all]
    le_step (le_bag_get' hO hve (xs := acc) (v := x))
    le_step (le_bag_set hve (xs := acc) (v := x))
    exact le_bag_add_all

theorem le_map_without {ks : List Value} : ∀ {xs : List MapEntry},
    Le (map_without O P n xs ks) (map_without O P m xs ks)
  | [] => by rw [map_without, map_without]; exact Le.refl _
  | .MapEntry k v :: rest => by
    rw [map_without, map_without]
    le_step (le_set_contains' hO hve (xs := ks) (v := k))
    le_step (le_map_without (xs := rest))
    exact Le.refl _

theorem le_map_take {xs : List MapEntry} {d : Value} : ∀ {acc : List MapEntry} {ks : List Value},
    Le (map_take O P n acc ks xs d) (map_take O P m acc ks xs d)
  | _, [] => by rw [map_take, map_take]; exact Le.refl _
  | acc, k :: rest => by
    rw [map_take, map_take]
    le_step (le_map_get' hO hve (xs := xs) (k := k) (d := d))
    le_step (le_map_put hve (xs := acc) (k := k))
    exact le_map_take

end

/-! The operations that compare values are the same at all fuels where the equality of values
is: in a program without equalities of sorts. -/
section
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (n m : Int)
include hO hEq

theorem set_insert_fuel {xs : List Value} {v : Value} :
    set_insert O P n xs v = set_insert O P m xs v :=
  Le.antisymm (le_set_insert hO (veLe_fuel hO hEq n m)) (le_set_insert hO (veLe_fuel hO hEq m n))

theorem set_insert_all_fuel {xs vs : List Value} :
    set_insert_all O P n xs vs = set_insert_all O P m xs vs :=
  Le.antisymm (le_set_insert_all hO (veLe_fuel hO hEq n m))
    (le_set_insert_all hO (veLe_fuel hO hEq m n))

theorem set_filter_fuel {xs ys : List Value} {keep : Bool} :
    set_filter O P n xs ys keep = set_filter O P m xs ys keep :=
  Le.antisymm (le_set_filter hO (veLe_fuel hO hEq n m)) (le_set_filter hO (veLe_fuel hO hEq m n))

theorem subset_fuel {xs ys : List Value} : O.subset P n xs ys = O.subset P m xs ys :=
  Le.antisymm (le_subset' hO (veLe_fuel hO hEq n m)) (le_subset' hO (veLe_fuel hO hEq m n))

theorem set_contains_fuel {xs : List Value} {v : Value} :
    O.set_contains P n xs v = O.set_contains P m xs v :=
  Le.antisymm (le_set_contains' hO (veLe_fuel hO hEq n m))
    (le_set_contains' hO (veLe_fuel hO hEq m n))

theorem map_get_fuel {xs : List MapEntry} {k d : Value} :
    O.map_get P n xs k d = O.map_get P m xs k d :=
  Le.antisymm (le_map_get' hO (veLe_fuel hO hEq n m)) (le_map_get' hO (veLe_fuel hO hEq m n))

theorem map_remove_fuel {xs : List MapEntry} {k : Value} :
    map_remove O P n xs k = map_remove O P m xs k :=
  Le.antisymm (le_map_remove (veLe_fuel hO hEq n m)) (le_map_remove (veLe_fuel hO hEq m n))

theorem map_put_fuel {xs : List MapEntry} {k v : Value} :
    map_put O P n xs k v = map_put O P m xs k v :=
  Le.antisymm (le_map_put (veLe_fuel hO hEq n m)) (le_map_put (veLe_fuel hO hEq m n))

theorem map_take_fuel {xs acc : List MapEntry} {d : Value} {ks : List Value} :
    map_take O P n acc ks xs d = map_take O P m acc ks xs d :=
  Le.antisymm (le_map_take hO (veLe_fuel hO hEq n m)) (le_map_take hO (veLe_fuel hO hEq m n))

end

/-- Monotonicity of `eval` on the fragment, given that of `call` at the same fuels. -/
theorem frag_mono (hO : O.Sound)
    (hcall : ∀ g f tps tenv vs, Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs))
    {e : Expr} (he : Frag e) : ∀ env, Le (eval O P g n env e) (eval O P g m env e) := by
  have hve := le_value_eq' hO.toSoundRest (hcall false)
  induction he with
  | assume _ _ ihp ihb =>
    intro env; rw [eval, eval]; le_step (le_bool (ihp env)); split
    · exact ihb env
    · exact Le.refl _
  | let_ _ _ ihv ihb =>
    intro env; rw [eval, eval]; le_step (ihv env); exact ihb _
  | invoke _ ih =>
    intro env; rw [eval, eval]; le_step (le_list fun a ha => ih a ha env); exact hcall _ _ _ _ _
  | ite _ _ _ ihc iht ihe =>
    intro env; rw [eval, eval]; le_step (le_bool (ihc env)); split
    · exact iht env
    · exact ihe env
  | adt _ ih =>
    intro env; rw [eval, eval]; le_step (le_list fun a ha => ih a ha env)
    rw [construct, construct]
    repeat' (first | exact Le.refl _ | exact Or.inl rfl | le_step (hcall _ _ _ _ _) | split)
  | isCons _ ih => intro env; rw [eval, eval]; le_step (ih env); exact Le.refl _
  | select _ ih => intro env; rw [eval, eval]; le_step (ih env); exact Le.refl _
  | equals _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (iha env); le_step (ihb env); le_step (hve _ _)
    exact Le.refl _
  | and _ ih => intro env; rw [eval, eval]; exact le_and fun a ha => ih a ha env
  | or _ ih => intro env; rw [eval, eval]; exact le_or fun a ha => ih a ha env
  | implies _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (le_bool (iha env)); split
    · le_step (le_bool (ihb env)); exact Le.refl _
    · exact Le.refl _
  | not _ ih => intro env; rw [eval, eval]; le_step (le_bool (ih env)); exact Le.refl _
  | uminus _ ih | bvnot _ ih | u2s _ ih | s2u _ ih | narrow _ ih | widen _ ih =>
    intro env; rw [eval, eval]; le_step (ih env); exact Le.refl _
  | plus _ _ iha ihb | minus _ _ iha ihb | times _ _ iha ihb | div _ _ iha ihb
  | rem _ _ iha ihb | mod _ _ iha ihb | lt _ _ iha ihb | gt _ _ iha ihb | le _ _ iha ihb
  | ge _ _ iha ihb | bvand _ _ iha ihb | bvor _ _ iha ihb | bvxor _ _ iha ihb
  | shl _ _ iha ihb | ashr _ _ iha ihb | lshr _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (iha env); le_step (ihb env); exact Le.refl _
  | finiteSet _ ih =>
    intro env; rw [eval, eval]; le_step (le_list fun a ha => ih a ha env)
    le_step (le_set_insert_all hO hve); exact Le.refl _
  | setAdd _ _ ihs iha =>
    intro env; rw [eval, eval]; le_step (le_set (ihs env)); le_step (iha env)
    le_step (le_set_insert hO hve); exact Le.refl _
  | elementOf _ _ iha ihs =>
    intro env; rw [eval, eval]; le_step (iha env); le_step (le_set (ihs env))
    le_step (le_set_contains' hO hve); exact Le.refl _
  | subsetOf _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (le_set (iha env)); le_step (le_set (ihb env))
    le_step (le_subset' hO hve); exact Le.refl _
  | setUnion _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (le_set (iha env)); le_step (le_set (ihb env))
    le_step (le_set_insert_all hO hve); exact Le.refl _
  | setInter _ _ iha ihb | setDiff _ _ iha ihb =>
    intro env; rw [eval, eval]; le_step (le_set (iha env)); le_step (le_set (ihb env))
    le_step (le_set_filter hO hve); exact Le.refl _
  | mapApply _ _ ihm ihk =>
    intro env; rw [eval, eval]; le_step (ihm env); le_step (ihk env)
    repeat' (first | exact Le.refl _ | exact Or.inl rfl | exact le_map_get' hO hve | split)
  | mapUpdated _ _ _ ihm ihk ihw =>
    intro env; rw [eval, eval]; le_step (ihm env); le_step (ihk env); le_step (ihw env)
    repeat' (first | exact Le.refl _ | exact Or.inl rfl | le_step (le_map_put hve) | split)
  | _ => intro env; rw [eval, eval]; exact Le.refl _

theorem call_zero (h : n ≤ 0) (g f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) := by
  rw [call, dite_eq_left_of_eq_true (eq_true h)]; exact Or.inl rfl

theorem call_mono (_hO : O.Sound) (hP : ProgFrag P) (k : Nat)
    (ih : ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ g e, Frag e → ∀ env,
      Le (eval O P g n env e) (eval O P g m env e))
    (hn : n.toNat ≤ k + 1) (hnm : n ≤ m) (g f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd hfd
      obtain ⟨g, tparams, params, pts, r, body⟩ := fd
      dsimp only
      split
      · exact ih (n - 1) (m - 1) (by omega) (by omega) _ _ (hP _ _ _ _ _ _ (lookup_fun_mem hfd)) _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

/-- Fuel monotonicity on the fragment: with more fuel, `eval` gives the same result unless it ran
out of fuel. -/
theorem eval_mono_k (hO : O.Sound) (hP : ProgFrag P) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ g e, Frag e →
    ∀ env, Le (eval O P g n env e) (eval O P g m env e)
  | 0 => fun _ _ hn _ _ _ he => frag_mono hO (call_zero (by omega)) he
  | k + 1 => fun _ _ hn hnm _ _ he =>
    frag_mono hO (call_mono hO hP k (eval_mono_k hO hP k) hn hnm) he

theorem eval_mono (hO : O.Sound) (hP : ProgFrag P) (hnm : n ≤ m) {e : Expr} (he : Frag e) (env : Env) :
    Le (eval O P g n env e) (eval O P g m env e) :=
  eval_mono_k hO hP _ n m (Nat.le_refl _) hnm g e he env

theorem call_mono' (hO : O.Sound) (hP : ProgFrag P) (hnm : n ≤ m) (g f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) :=
  call_mono hO hP n.toNat (eval_mono_k hO hP n.toNat) (Nat.le_succ _) hnm g f tps tenv vs

end

end Inox.Bridge
