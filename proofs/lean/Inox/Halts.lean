/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.KeysInf
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Operations don't run out of fuel

Only calls, applications and quantifiers can run out of fuel: every other operation of the
semantics has a value or gets stuck as soon as its operands do (`halts_step`), whatever the types
of the operands, since the comparison of values calls no function where no sort has an equality of
its own (`value_eq_halts`), and a constructor calls none where its sort has no invariant.

`subs` gives the subexpressions that an operation may evaluate, in its own environment, and
`reads` those that it evaluates wherever it has a value (`reads_ok`).
-/

namespace Inox.Halts
open Inox.Semantics

/-- A result that isn't a lack of fuel. -/
def Dn {α : Type} (r : Result α) : Prop := r ≠ .OutOfFuel

theorem Dn.ok {α : Type} (a : α) : Dn (.Ok a) := by simp [Dn]
theorem Dn.stuck {α : Type} : Dn (.Stuck : Result α) := by simp [Dn]

macro "dn_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact Dn.stuck
  | exact absurd heq $h
  | fail_if_success (show Dn Result.OutOfFuel)))

/-! ## The comparison of values -/

section Values
variable {O : Oracle} {P : Program} {n : Int}

/-- The comparison of `a` and `b` doesn't run out of fuel. -/
def VeDn (O : Oracle) (P : Program) (n : Int) (a b : Value) : Prop := Dn (O.value_eq P n a b)

theorem dn_values_eq (hO : O.SoundRest) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeDn O P n x y) → Dn (O.values_eq P n xs ys)
  | [], [], _ => by rw [hO.values_eq]; exact Dn.ok _
  | [], _ :: _, _ => by rw [hO.values_eq]; exact Dn.ok _
  | _ :: _, [], _ => by rw [hO.values_eq]; exact Dn.ok _
  | x :: xr, y :: yr, h => by
    rw [hO.values_eq]
    dsimp only
    dn_step (h x List.mem_cons_self y List.mem_cons_self)
    split
    · exact dn_values_eq hO fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact Dn.ok _

theorem dn_set_contains (hO : O.SoundRest) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, VeDn O P n x v) → Dn (O.set_contains P n xs v)
  | [], _ => by rw [hO.set_contains]; exact Dn.ok _
  | x :: rest, h => by
    rw [hO.set_contains]
    dsimp only
    dn_step (h x List.mem_cons_self)
    split
    · exact Dn.ok _
    · exact dn_set_contains hO fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem dn_subset (hO : O.SoundRest) {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeDn O P n y x) → Dn (O.subset P n xs ys)
  | [], _ => by rw [hO.subset]; exact Dn.ok _
  | x :: rest, h => by
    rw [hO.subset]
    dsimp only
    dn_step (dn_set_contains hO fun y hy => h x List.mem_cons_self y hy)
    split
    · exact dn_subset hO fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Dn.ok _

theorem dn_bag_get (hO : O.SoundRest) {v : Value} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeDn O P n x v) → Dn (O.bag_get P n xs v)
  | [], _ => by rw [hO.bag_get]; exact Dn.ok _
  | .BagEntry x k :: rest, h => by
    rw [hO.bag_get]
    dsimp only
    dn_step (h x k List.mem_cons_self)
    split
    · exact Dn.ok _
    · exact dn_bag_get hO fun a j ha => h a j (List.mem_cons_of_mem _ ha)

theorem dn_sub_bag (hO : O.SoundRest) {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys → VeDn O P n y x) →
    Dn (O.sub_bag P n xs ys)
  | [], _ => by rw [hO.sub_bag]; exact Dn.ok _
  | .BagEntry x k :: rest, h => by
    rw [hO.sub_bag]
    dsimp only
    dn_step (dn_bag_get hO fun y j hy => h x k List.mem_cons_self y j hy)
    split
    · exact dn_sub_bag hO fun a i ha => h a i (List.mem_cons_of_mem _ ha)
    · exact Dn.ok _

theorem dn_map_get (hO : O.SoundRest) {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeDn O P n x k) → Dn (O.map_get P n xs k d)
  | [], _ => by rw [hO.map_get]; exact Dn.ok _
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get]
    dsimp only
    dn_step (h x v List.mem_cons_self)
    split
    · exact Dn.ok _
    · exact dn_map_get hO fun a w ha => h a w (List.mem_cons_of_mem _ ha)

open Inox.Bridge (MapVal map_get_val sizeOf_mem_lt) in
theorem dn_same_entries (hO : O.SoundRest) {ks0 xs ys : List MapEntry} {d e : Value}
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs → VeDn O P n x k)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ ys → VeDn O P n x k)
    (hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeDn O P n a b) : ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ ks0) →
    Dn (O.same_entries P n ks xs d ys e)
  | [], _ => by rw [hO.same_entries]; exact Dn.ok _
  | .MapEntry k w :: rest, hk => by
    rw [hO.same_entries]
    dsimp only
    have hk0 := hk k w List.mem_cons_self
    split
    · rename_i a ha
      split
      · rename_i b hb
        dn_step (hv a b (map_get_val hO ha) (map_get_val hO hb))
        dn_step (dn_same_entries hO hx hy hv fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h'))
        exact Dn.ok _
      · exact Dn.stuck
      · rename_i hb; exact absurd hb (dn_map_get hO (hy k w hk0))
    · exact Dn.stuck
    · rename_i ha; exact absurd ha (dn_map_get hO (hx k w hk0))

theorem dn_distinct_keys (hO : O.SoundRest) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ k w, MapEntry.MapEntry k w ∈ es → ∀ x, (x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) →
      VeDn O P n x k) →
    Dn (distinct_keys O P n acc es)
  | [], _, _ => by simp only [distinct_keys]; exact Dn.ok _
  | .MapEntry k w :: rest, acc, h => by
    simp only [distinct_keys]
    dn_step (dn_set_contains hO fun x hx => h k w List.mem_cons_self x (.inl hx))
    split
    · exact dn_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_tail hx)
    · dn_step (dn_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_step hx))
      exact Dn.ok _

/-- Whether the keys of two maps cover their type doesn't run out of fuel where the comparisons of
their keys don't. -/
theorem dn_keys_cover (hO : O.SoundRest) {t : Ty} {xs ys : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → ∀ x w',
      MapEntry.MapEntry x w' ∈ append_entries xs ys → VeDn O P n x k) :
    Dn (keys_cover O P n t xs ys) := by
  simp only [keys_cover]
  split
  · exact Dn.ok _
  · dn_step (dn_distinct_keys hO fun k w hk x hx => by
      rcases hx with hx | ⟨w', hw⟩
      · cases hx
      · exact h k w hk x w' hw)
    split <;> exact Dn.ok _

open Inox.Bridge (MapVal sizeOf_mem_lt) in
/-- The comparison of values doesn't run out of fuel where no sort has an equality of its own. -/
theorem value_eq_halts (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → VeDn O P n a b
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := value_eq_halts hO hEq N
    unfold VeDn
    rw [hO.value_eq P n a b]
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        dsimp only
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        exact dn_values_eq hO fun x hx y hy =>
          ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
      | _ => exact Dn.stuck
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        dsimp only
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        have h1 : ∀ x ∈ xs, ∀ y ∈ ys, VeDn O P n y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        have h2 : ∀ x ∈ ys, ∀ y ∈ xs, VeDn O P n y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        dn_step (dn_subset hO h1)
        split
        · exact dn_subset hO h2
        · exact Dn.ok _
      | _ => exact Dn.stuck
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
        dn_step (dn_sub_bag hO fun x k hx y j hy =>
          ih y x (by have := hk hy; omega) (by have := hk hx; omega))
        split
        · exact dn_sub_bag hO fun x k hx y j hy =>
            ih y x (by have := hk hy; omega) (by have := hk hx; omega)
        · exact Dn.ok _
      | _ => exact Dn.stuck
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
        have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeDn O P n a b :=
          fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
        have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
            (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
            ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
            VeDn O P n x k :=
          fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
        have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
          fun k w h => by have := hkey h; omega
        have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
          fun k w h => by have := hkey h; omega
        have hse : Dn (match O.same_entries P n xs xs d ys e with
            | Result.Ok l => if _h : l = true then O.same_entries P n ys xs d ys e else Result.Ok false
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel) := by
          dn_step (dn_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) fun _ _ h => h)
          split
          · exact dn_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) fun _ _ h => h
          · exact Dn.ok _
        dn_step (ih d e (by omega) (by omega))
        split
        · exact hse
        · have hae : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → sizeOf k < N :=
            fun k w h => by
              rcases mem_append_entries.mp h with h | h
              · exact hxs k w h
              · exact hys k w h
          dn_step (dn_keys_cover hO (hk hae hae))
          split
          · exact hse
          · exact Dn.ok _
      | _ => exact Dn.stuck
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        dsimp only
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        rw [hEq c]
        dsimp only
        split
        · exact dn_values_eq hO fun x hx y hy =>
            ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
        · exact Dn.ok _
      | _ => exact Dn.stuck
    | ClosureV _ _ _ => exact Dn.stuck
    | _ => cases b <;> first | exact Dn.ok _ | exact Dn.stuck

variable (hO : O.Sound) (hve : ∀ a b, VeDn O P n a b)
include hO hve

theorem dn_set_insert {xs : List Value} {v : Value} : Dn (set_insert O P n xs v) := by
  rw [set_insert]
  split
  · exact Dn.ok _
  dn_step (dn_set_contains (xs := without_functions xs) hO.toSoundRest fun x _ => hve x v)
  split <;> exact Dn.ok _

theorem dn_set_insert_all : ∀ {xs vs : List Value}, Dn (set_insert_all O P n xs vs)
  | _, [] => by rw [set_insert_all]; exact Dn.ok _
  | xs, v :: rest => by
    rw [set_insert_all]
    dn_step (dn_set_insert hO hve (xs := xs) (v := v))
    exact dn_set_insert_all

theorem dn_set_filter {ys : List Value} {keep : Bool} : ∀ {xs : List Value},
    Dn (set_filter O P n xs ys keep)
  | [] => by rw [set_filter]; exact Dn.ok _
  | x :: rest => by
    rw [set_filter]
    dn_step (dn_set_contains hO.toSoundRest fun y _ => hve y x)
    dn_step (dn_set_filter (xs := rest))
    split <;> exact Dn.ok _

omit hO in
theorem dn_map_remove {k : Value} : ∀ {xs : List MapEntry}, Dn (map_remove O P n xs k)
  | [] => by rw [map_remove]; exact Dn.ok _
  | .MapEntry x v :: rest => by
    rw [map_remove]
    dn_step (hve x k)
    split
    · exact dn_map_remove (xs := rest)
    · dn_step (dn_map_remove (xs := rest)); exact Dn.ok _

omit hO in
theorem dn_map_put {xs : List MapEntry} {k v : Value} : Dn (map_put O P n xs k v) := by
  rw [map_put]
  dn_step (dn_map_remove hve (xs := xs) (k := k))
  exact Dn.ok _

theorem dn_map_get' {xs : List MapEntry} {k d : Value} : Dn (O.map_get P n xs k d) :=
  dn_map_get hO.toSoundRest fun _ _ _ => hve _ _

theorem dn_bag_get' {xs : List BagEntry} {v : Value} : Dn (O.bag_get P n xs v) :=
  dn_bag_get hO.toSoundRest fun _ _ _ => hve _ _

omit hO in
theorem dn_bag_remove {v : Value} : ∀ {xs : List BagEntry}, Dn (bag_remove O P n xs v)
  | [] => by rw [bag_remove]; exact Dn.ok _
  | .BagEntry x k :: rest => by
    rw [bag_remove]
    dn_step (hve x v)
    split
    · exact dn_bag_remove (xs := rest)
    · dn_step (dn_bag_remove (xs := rest)); exact Dn.ok _

omit hO in
theorem dn_bag_set {xs : List BagEntry} {v : Value} {k : Int} : Dn (bag_set O P n xs v k) := by
  rw [bag_set]
  dn_step (dn_bag_remove hve (xs := xs) (v := v))
  split <;> exact Dn.ok _

theorem dn_bag_merge {op : BagOp} {ys : List BagEntry} : ∀ {acc xs : List BagEntry},
    Dn (bag_merge O P n op acc xs ys)
  | _, [] => by rw [bag_merge]; exact Dn.ok _
  | acc, .BagEntry x k :: rest => by
    rw [bag_merge]
    dn_step (dn_bag_get' hO hve (xs := ys) (v := x))
    dn_step (dn_bag_set hve (xs := acc) (v := x))
    exact dn_bag_merge

theorem dn_bag_add_all : ∀ {acc xs : List BagEntry}, Dn (bag_add_all O P n acc xs)
  | _, [] => by rw [bag_add_all]; exact Dn.ok _
  | acc, .BagEntry x k :: rest => by
    rw [bag_add_all]
    dn_step (dn_bag_get' hO hve (xs := acc) (v := x))
    dn_step (dn_bag_set hve (xs := acc) (v := x))
    exact dn_bag_add_all

theorem dn_map_without {ks : List Value} : ∀ {xs : List MapEntry},
    Dn (map_without O P n xs ks)
  | [] => by rw [map_without]; exact Dn.ok _
  | .MapEntry k v :: rest => by
    rw [map_without]
    dn_step (dn_set_contains hO.toSoundRest (xs := ks) fun y _ => hve y k)
    dn_step (dn_map_without (xs := rest))
    split <;> exact Dn.ok _

theorem dn_map_take {xs : List MapEntry} {d : Value} : ∀ {acc : List MapEntry} {ks : List Value},
    Dn (map_take O P n acc ks xs d)
  | _, [] => by rw [map_take]; exact Dn.ok _
  | acc, k :: rest => by
    rw [map_take]
    dn_step (dn_map_get' hO hve (xs := xs) (k := k) (d := d))
    dn_step (dn_map_put hve (xs := acc) (k := k))
    exact dn_map_take

end Values

/-! ## Operations -/

/-- The two expressions of each pair. -/
def pairKids : List ExprPair → List Expr
  | [] => []
  | .ExprPair k c :: rest => k :: c :: pairKids rest

/-- The operands of an operation that evaluates all of them, and calls no function other than an
invariant of a sort or the equality of one: none where `e` is no such operation. -/
def operands : Expr → Option (List Expr)
  | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero | .Variable _ | .Lambda _ _ | .Forall _ _
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ | .Error => some []
  | .ADT _ _ es | .Tuple es | .FiniteSet es _ => some es
  | .FiniteBag es _ => some (pairKids es)
  | .FiniteMap es d _ _ => some (d :: pairKids es)
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .TupleSelect a _ => some [a]
  | .Equals a b | .StringConcat a b | .Plus a b | .Minus a b | .Times a b | .Division a b
  | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b
  | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => some [a, b]
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => some [a, b, c]
  | .FPFMA a b c d => some [a, b, c, d]
  | _ => none

/-- The subexpressions that `e` may evaluate, in its own environment, where it calls no function
other than those of `operands`. -/
def subs : Expr → Option (List Expr)
  | .Assume a b | .Implies a b => some [a, b]
  | .IfExpr a b c => some [a, b, c]
  | .And es | .Or es => some es
  | e => operands e

/-- The subexpressions that `e` evaluates in its own environment wherever it has a value. -/
def readsOf : Expr → List Expr
  | .Assume a b => [a, b]
  | .Implies a _ | .IfExpr a _ _ | .And (a :: _) | .Or (a :: _) | .Let _ a _ => [a]
  | .Application f es => f :: es
  | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es => es
  | e => (operands e).getD []

/-- Whether the operation `e` compares values. -/
def compares : Expr → Bool
  | .Equals _ _ | .FiniteSet _ _ | .FiniteBag _ _ | .FiniteMap _ _ _ _ | .SetAdd _ _
  | .ElementOfSet _ _ | .SubsetOf _ _ | .SetIntersection _ _ | .SetUnion _ _ | .SetDifference _ _
  | .BagAdd _ _ | .MultiplicityInBag _ _ | .BagIntersection _ _ | .BagUnion _ _
  | .BagDifference _ _ | .MapApply _ _ | .MapUpdated _ _ _ | .MapMerge _ _ _ => true
  | _ => false

/-- The sort of the constructor `c` has no invariant in `P`. -/
def NoInv (P : Program) (c : Id) : Prop :=
  ∀ fns cs ss is eqm ft c0 s fs s0 tps inv eq, P = .Program fns cs ss is eqm ft →
    lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
    lookup_sort ss s = .Ok (.Sort s0 tps inv eq) → inv = none

section Ops
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem lookup_var_dn : ∀ (bs : List Binding) (x : Id), Dn (lookup_var bs x)
  | [], _ => by rw [lookup_var]; exact Dn.stuck
  | .Binding _ _ :: rest, x => by
    rw [lookup_var]; split
    · exact Dn.ok _
    · exact lookup_var_dn rest x

theorem lookup_ctor_dn : ∀ (cs : List Constructor) (c : Id), Dn (lookup_ctor cs c)
  | [], _ => by rw [lookup_ctor]; exact Dn.stuck
  | _ :: rest, c => by
    rw [lookup_ctor]; split
    · exact Dn.ok _
    · exact lookup_ctor_dn rest c

theorem lookup_sort_dn : ∀ (ss : List ADTSort) (s : Id), Dn (lookup_sort ss s)
  | [], _ => by rw [lookup_sort]; exact Dn.stuck
  | _ :: rest, s => by
    rw [lookup_sort]; split
    · exact Dn.ok _
    · exact lookup_sort_dn rest s

theorem select_field_dn : ∀ (fs : List Param) (vs : List Value) (x : Id), Dn (select_field fs vs x)
  | [], _, _ => by unfold select_field; exact Dn.stuck
  | .Param _ _ :: _, [], _ => by unfold select_field; exact Dn.stuck
  | .Param _ _ :: fs, _ :: vs, x => by
    unfold select_field; dsimp only; split
    · exact Dn.ok _
    · exact select_field_dn fs vs x

theorem nth_dn : ∀ (vs : List Value) (i : Int), Dn (nth vs i)
  | [], _ => by rw [nth]; exact Dn.stuck
  | _ :: vs, i => by
    rw [nth]; split
    · exact Dn.ok _
    · exact nth_dn vs _

theorem fconstruct_dn {c : Id} (h : NoInv P c) (tps : List Ty) (vs : List Value) :
    Dn (fconstructA A G O P n env c tps vs) := by
  cases P with
  | Program fns cs ss is eqm ft =>
    rw [fconstructA]
    dsimp only
    dn_step (lookup_ctor_dn cs c)
    rename_i k hc
    obtain ⟨c0, s, fs⟩ := k
    dsimp only
    dn_step (lookup_sort_dn ss s)
    rename_i srt hs
    obtain ⟨s0, tps', inv, eq⟩ := srt
    cases h _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hc hs
    exact Dn.ok _

/-- Results of functions of the semantics that aren't recursive. -/
macro "dn_op" f:ident : tactic => `(tactic| (unfold $f; repeat' first
  | exact Dn.ok _
  | exact Dn.stuck
  | split))

theorem real_dn (a b : Int) : Dn (real a b) := by dn_op real
theorem plus_dn (a b : Value) : Dn (arith_plus a b) := by
  unfold arith_plus; repeat' first | exact Dn.ok _ | exact Dn.stuck | exact real_dn _ _ | split
theorem minus_dn (a b : Value) : Dn (arith_minus a b) := by
  unfold arith_minus; repeat' first | exact Dn.ok _ | exact Dn.stuck | exact real_dn _ _ | split
theorem neg_dn (a : Value) : Dn (arith_neg a) := by
  unfold arith_neg; repeat' first | exact Dn.ok _ | exact Dn.stuck | split
theorem times_dn (a b : Value) : Dn (arith_times a b) := by
  unfold arith_times; repeat' first | exact Dn.ok _ | exact Dn.stuck | exact real_dn _ _ | split
theorem div_dn (a b : Value) : Dn (arith_div a b) := by
  unfold arith_div; repeat' first | exact Dn.ok _ | exact Dn.stuck | exact real_dn _ _ | split | dsimp only
theorem rem_dn (a b : Value) : Dn (arith_rem a b) := by
  unfold arith_rem; repeat' first | exact Dn.ok _ | exact Dn.stuck | split | dsimp only
theorem mod_dn (a b : Value) : Dn (arith_mod a b) := by
  unfold arith_mod; repeat' first | exact Dn.ok _ | exact Dn.stuck | split | dsimp only
theorem lt_dn (a b : Value) : Dn (arith_lt a b) := by dn_op arith_lt
theorem le_dn (a b : Value) : Dn (arith_le a b) := by
  unfold arith_le; dn_step (lt_dn b a); exact Dn.ok _
theorem bv_binary_dn (o : BitOp) (a b : Value) : Dn (bv_binary o a b) := by dn_op bv_binary
theorem bv_cast_dn (a : Value) (v : Int) : Dn (bv_cast a v) := by dn_op bv_cast
theorem fp_rel_dn (o : FPRel) (a b : Value) : Dn (fp_rel o a b) := by dn_op fp_rel
theorem fp_binary_dn (o : FPOp) (m : RoundingMode) (a b : Value) : Dn (fp_binary o m a b) := by
  dn_op fp_binary
theorem fp_class_dn (o : FPClass) (a : Value) : Dn (fp_class o a) := by dn_op fp_class
theorem fp_cast_dn (m : RoundingMode) (e s : Int) (a : Value) : Dn (fp_cast m e s a) := by
  dn_op fp_cast

/-! ### Operands -/

theorem dn_int {e : Expr} (h : Dn (fevalA A G O P n env e)) : Dn (feval_intA A G O P n env e) := by
  rw [feval_intA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck
theorem dn_bool {e : Expr} (h : Dn (fevalA A G O P n env e)) :
    Dn (feval_boolA A G O P n env e) := by
  rw [feval_boolA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck
theorem dn_rm {e : Expr} (h : Dn (fevalA A G O P n env e)) : Dn (feval_rmA A G O P n env e) := by
  rw [feval_rmA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck
theorem dn_string {e : Expr} (h : Dn (fevalA A G O P n env e)) :
    Dn (feval_stringA A G O P n env e) := by
  rw [feval_stringA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck
theorem dn_set {e : Expr} (h : Dn (fevalA A G O P n env e)) : Dn (feval_setA A G O P n env e) := by
  rw [feval_setA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck
theorem dn_bag {e : Expr} (h : Dn (fevalA A G O P n env e)) : Dn (feval_bagA A G O P n env e) := by
  rw [feval_bagA]; dn_step h; split <;> first | exact Dn.ok _ | exact Dn.stuck

theorem dn_list : ∀ {es : List Expr}, (∀ a ∈ es, Dn (fevalA A G O P n env a)) →
    Dn (feval_listA A G O P n env es)
  | [], _ => by rw [feval_listA]; exact Dn.ok _
  | e :: rest, h => by
    rw [feval_listA]
    dn_step (h e List.mem_cons_self)
    dn_step (dn_list fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Dn.ok _

theorem dn_and : ∀ {es : List Expr}, (∀ a ∈ es, Dn (fevalA A G O P n env a)) →
    Dn (feval_andA A G O P n env es)
  | [], _ => by rw [feval_andA]; exact Dn.ok _
  | e :: rest, h => by
    rw [feval_andA]
    dn_step (dn_bool (h e List.mem_cons_self))
    split
    · exact dn_and fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Dn.ok _

theorem dn_or : ∀ {es : List Expr}, (∀ a ∈ es, Dn (fevalA A G O P n env a)) →
    Dn (feval_orA A G O P n env es)
  | [], _ => by rw [feval_orA]; exact Dn.ok _
  | e :: rest, h => by
    rw [feval_orA]
    dn_step (dn_bool (h e List.mem_cons_self))
    split
    · exact Dn.ok _
    · exact dn_or fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem dn_bag_entries (hve : ∀ a b, VeDn O P n a b) : ∀ {es : List ExprPair} (acc : List BagEntry),
    (∀ a ∈ pairKids es, Dn (fevalA A G O P n env a)) → Dn (feval_bag_entriesA A G O P n env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA]; exact Dn.ok _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA]
    dn_step (h k (by simp [pairKids]))
    dn_step (dn_int (h c (by simp [pairKids])))
    dn_step (dn_bag_set hve)
    exact dn_bag_entries hve _ fun a ha => h a (by simp [pairKids, ha])

theorem dn_map_entries (hve : ∀ a b, VeDn O P n a b) : ∀ {es : List ExprPair} (acc : List MapEntry),
    (∀ a ∈ pairKids es, Dn (fevalA A G O P n env a)) → Dn (feval_map_entriesA A G O P n env acc es)
  | [], acc, _ => by rw [feval_map_entriesA]; exact Dn.ok _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA]
    dn_step (h k (by simp [pairKids]))
    dn_step (h c (by simp [pairKids]))
    dn_step (dn_map_put hve)
    exact dn_map_entries hve _ fun a ha => h a (by simp [pairKids, ha])

set_option hygiene false in
/-- One step of the proof of `halts_step`, for the operands `H`. -/
macro "dn_auto" : tactic => `(tactic| repeat' (first
  | exact Dn.ok _
  | exact Dn.stuck
  | exact H _ (by simp)
  | exact dn_and H
  | exact dn_or H
  | exact lookup_var_dn _ _
  | dn_step (H _ (by simp))
  | dn_step (dn_bool (H _ (by simp)))
  | dn_step (dn_int (H _ (by simp)))
  | dn_step (dn_set (H _ (by simp)))
  | dn_step (dn_bag (H _ (by simp)))
  | dn_step (dn_rm (H _ (by simp)))
  | dn_step (dn_string (H _ (by simp)))
  | dn_step (dn_list H)
  | dn_step (dn_bag_entries hve _ H)
  | dn_step (dn_map_entries hve _ fun a ha => H a (by simp [ha]))
  | exact fconstruct_dn (hinv _ _ _ rfl) _ _
  | dn_step (hve _ _)
  | dn_step (dn_set_insert hO hve)
  | dn_step (dn_set_insert_all hO hve)
  | dn_step (dn_set_contains hO.toSoundRest fun _ _ => hve _ _)
  | dn_step (dn_subset hO.toSoundRest fun _ _ _ _ => hve _ _)
  | dn_step (dn_set_filter hO hve)
  | dn_step (dn_bag_get' hO hve)
  | dn_step (dn_bag_set hve)
  | dn_step (dn_bag_merge hO hve)
  | dn_step (dn_bag_add_all hO hve)
  | dn_step (dn_sub_bag hO.toSoundRest fun _ _ _ _ _ _ => hve _ _)
  | exact dn_map_get' hO hve
  | dn_step (dn_map_put hve)
  | dn_step (dn_map_without hO hve)
  | dn_step (dn_map_take hO hve)
  | exact real_dn _ _
  | exact plus_dn _ _
  | exact minus_dn _ _
  | exact neg_dn _
  | exact times_dn _ _
  | exact div_dn _ _
  | exact rem_dn _ _
  | exact mod_dn _ _
  | exact bv_binary_dn _ _ _
  | exact bv_cast_dn _ _
  | exact fp_rel_dn _ _ _
  | exact fp_binary_dn _ _ _ _
  | exact fp_class_dn _ _
  | exact nth_dn _ _
  | exact select_field_dn _ _ _
  | dn_step (lt_dn _ _)
  | dn_step (le_dn _ _)
  | dn_step (fp_cast_dn _ _ _ _)
  | dn_step (lookup_ctor_dn _ _)
  | split))

set_option maxHeartbeats 2000000 in
/-- An expression whose subexpressions don't run out of fuel doesn't, where no sort has an equality
of its own and the constructors that it applies are of sorts without invariant. -/
theorem halts_step [G.Reads] (hO : O.Sound) {e : Expr} {es : List Expr}
    (hve : compares e = true → ∀ a b, VeDn O P n a b)
    (hs : subs e = some es) (hinv : ∀ c tps args, e = .ADT c tps args → NoInv P c)
    (H : ∀ a ∈ es, Dn (fevalA A G O P n env a)) : Dn (fevalA A G O P n env e) := by
  cases e <;> simp only [subs, operands, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    rw [fevalA] <;> (try simp only [Graph.Reads.sel]) <;> (try replace hve := hve rfl) <;> dn_auto

theorem bool_ok {a : Expr} {b : Bool} (h : feval_boolA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_boolA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem int_ok {a : Expr} {b : Int} (h : feval_intA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_intA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem string_ok {a : Expr} {b : List Int} (h : feval_stringA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_stringA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem rm_ok {a : Expr} {b : RoundingMode} (h : feval_rmA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_rmA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem set_ok {a : Expr} {b : Value} (h : feval_setA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_setA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem bag_ok {a : Expr} {b : Value} (h : feval_bagA A G O P n env a = .Ok b) :
    ∃ w, fevalA A G O P n env a = .Ok w := by
  rw [feval_bagA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

/-- `a` has a value, by a hypothesis. -/
macro "ok_at" : tactic => `(tactic| first
  | exact ⟨_, ‹_›⟩ | exact bool_ok ‹_› | exact int_ok ‹_› | exact string_ok ‹_› | exact rm_ok ‹_›
  | exact set_ok ‹_› | exact bag_ok ‹_›)

theorem list_ok : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P n env es = .Ok vs →
    ∀ a ∈ es, ∃ w, fevalA A G O P n env a = .Ok w
  | [], _, _, _, h => by cases h
  | e :: rest, vs, h, a, ha => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨v, hv⟩
        · exact list_ok hws a ha
      · cases h
      · cases h
    · cases h
    · cases h

theorem bag_entries_ok : ∀ {es : List ExprPair} {acc xs : List BagEntry},
    feval_bag_entriesA A G O P n env acc es = .Ok xs →
    ∀ a ∈ pairKids es, ∃ w, fevalA A G O P n env a = .Ok w
  | [], _, _, _, _, h => by cases h
  | .ExprPair k c :: rest, acc, xs, h, a, ha => by
    rw [feval_bag_entriesA] at h
    repeat' split at h
    all_goals try cases h
    simp only [pairKids, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · ok_at
    · ok_at
    · exact bag_entries_ok h a ha

theorem map_entries_ok : ∀ {es : List ExprPair} {acc xs : List MapEntry},
    feval_map_entriesA A G O P n env acc es = .Ok xs →
    ∀ a ∈ pairKids es, ∃ w, fevalA A G O P n env a = .Ok w
  | [], _, _, _, _, h => by cases h
  | .ExprPair k c :: rest, acc, xs, h, a, ha => by
    rw [feval_map_entriesA] at h
    repeat' split at h
    all_goals try cases h
    simp only [pairKids, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · ok_at
    · ok_at
    · exact map_entries_ok h a ha

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- Wherever an expression has a value, so do the subexpressions that it reads. -/
theorem reads_ok {e a : Expr} {v : Value} (h : fevalA A G O P n env e = .Ok v)
    (ha : a ∈ readsOf e) : ∃ w, fevalA A G O P n env a = .Ok w := by
  cases e
  case And es =>
    cases es <;> simp only [readsOf, operands, Option.getD_none, List.not_mem_nil, List.mem_cons,
      or_false] at ha
    subst ha
    rw [fevalA, feval_andA] at h
    split at h
    · ok_at
    · cases h
    · cases h
  case Or es =>
    cases es <;> simp only [readsOf, operands, Option.getD_none, List.not_mem_nil, List.mem_cons,
      or_false] at ha
    subst ha
    rw [fevalA, feval_orA] at h
    split at h
    · ok_at
    · cases h
    · cases h
  all_goals
    simp only [readsOf, operands, Option.getD_some, Option.getD_none, List.not_mem_nil] at ha
  all_goals
    rw [fevalA] at h
    (repeat' split at h) <;> first
      | (cases h; done)
      | exact list_ok ‹_› a ha
      | exact bag_entries_ok ‹_› a ha
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
         rcases ha with rfl | rfl | rfl | rfl <;> ok_at)
      | (rcases List.mem_cons.mp ha with rfl | ha
         · ok_at
         · first | exact list_ok ‹_› a ha | exact map_entries_ok ‹_› a ha)

end Ops

/-! ## The check -/

/-- No sort of `P` has an equality of its own. -/
def noEqB : Program → Bool
  | .Program _ _ ss _ _ _ => ss.all fun | .Sort _ _ _ eq => eq.isNone

/-- The sort of the constructor `c` has no invariant in `P` (`NoInv`). -/
def noInvB : Program → Id → Bool
  | .Program _ cs ss _ _ _, c => match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => match lookup_sort ss s with
      | .Ok (.Sort _ _ inv _) => inv.isNone
      | _ => true
    | _ => true

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {srt : ADTSort},
    lookup_sort ss s = .Ok srt → srt ∈ ss
  | [], _, _, h => by rw [lookup_sort] at h; cases h
  | .Sort _ _ _ _ :: rest, s, srt, h => by
    rw [lookup_sort] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_sort_mem h)

theorem noEqB_sound {P : Program} (h : noEqB P = true) (c : Id) : sort_equality P c = none := by
  cases P with
  | Program fns cs ss is eqm ft =>
    simp only [noEqB, List.all_eq_true] at h
    simp only [sort_equality]
    split
    · split
      · next hs => simpa using h _ (lookup_sort_mem hs)
      · rfl
    · rfl

theorem noInvB_sound {P : Program} {c : Id} (h : noInvB P c = true) : NoInv P c := by
  rintro fns cs ss is eqm ft c0 s fs s0 tps inv eq rfl hc hs
  simpa [noInvB, hc, hs] using h

/-- Whether the operation of `e` doesn't run out of fuel where its operands don't: it compares no
values, or no sort of `P` has an equality of its own, and it applies no constructor of a sort with
an invariant. -/
def opHaltB (P : Program) (e : Expr) : Bool :=
  (!compares e || noEqB P) && match e with
    | .ADT c _ _ => noInvB P c
    | _ => true

/-- Whether the evaluation of `e` never runs out of fuel in `P`, since it calls and applies
nothing. -/
def haltB (P : Program) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .Let _ a b => haltB P n a && haltB P n b
  | n + 1, e => opHaltB P e && match subs e with
    | some es => es.all (haltB P n)
    | none => false

/-- The expression `e` and the subexpressions that it evaluates in its own environment wherever it
has a value. -/
def readAll : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => e :: (readsOf e).flatMap (readAll n)

section Check
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- `halts_step`, by `opHaltB`. -/
theorem opHaltB_sound [G.Reads] (hO : O.Sound) {e : Expr} {es : List Expr} (h : opHaltB P e = true)
    (hs : subs e = some es) {n : Int} {env : Env} (H : ∀ a ∈ es, Dn (fevalA A G O P n env a)) :
    Dn (fevalA A G O P n env e) := by
  simp only [opHaltB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine halts_step hO (fun hc a b => ?_) hs (fun c tps args he => ?_) H
  · rcases h.1 with h1 | h1
    · rw [hc] at h1; cases h1
    · exact value_eq_halts hO.toSoundRest (noEqB_sound h1) (sizeOf a + sizeOf b + 1) a b
        (by omega) (by omega)
  · subst he; exact noInvB_sound h.2

/-- An expression that `haltB` accepts never runs out of fuel. -/
theorem haltB_sound [G.Reads] (hO : O.Sound) : ∀ {m : Nat} {e : Expr}, haltB P m e = true →
    ∀ (n : Int) (env : Env), Dn (fevalA A G O P n env e)
  | 0, _, h, _, _ => by simp [haltB] at h
  | m + 1, e, h, n, env => by
    unfold haltB at h
    split at h
    · cases ‹_ = Nat.zero›
    · next m' x a b he =>
      cases he
      simp only [Bool.and_eq_true] at h
      rw [fevalA]
      dn_step (haltB_sound hO h.1 n env)
      exact haltB_sound hO h.2 n _
    · next e _ _ _ hm _ =>
      cases hm
      rw [Bool.and_eq_true] at h
      cases hs : subs e with
      | none => rw [hs] at h; exact absurd h.2 (by simp)
      | some es =>
        rw [hs] at h
        exact opHaltB_sound hO h.1 hs fun a ha =>
          haltB_sound hO (List.all_eq_true.mp h.2 a ha) n env

/-- Wherever an expression has a value, so do those of `readAll`. -/
theorem readAll_ok {n : Int} {env : Env} : ∀ {m : Nat} {e a : Expr} {v : Value},
    fevalA A G O P n env e = .Ok v → a ∈ readAll m e → ∃ w, fevalA A G O P n env a = .Ok w
  | 0, e, a, v, h, ha => by
    simp only [readAll, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha; exact ⟨v, h⟩
  | m + 1, e, a, v, h, ha => by
    simp only [readAll, List.mem_cons, List.mem_flatMap] at ha
    rcases ha with rfl | ⟨b, hb, ha⟩
    · exact ⟨v, h⟩
    · obtain ⟨w, hw⟩ := reads_ok h hb
      exact readAll_ok hw ha

end Check
end Inox.Halts
