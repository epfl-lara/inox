/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Lowered
public import Inox.Bridge
public import Inox.ClassCodes
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The functions that merge maps

The map-merge encoder rewrites a merge of maps into a call of a function of its own, whose body
assumes that the value of each key in the result of an uninterpreted function of its arguments
is that of the key in the first map where the key is in the set, else in the second map, and is
that result:

```
mapMerge(ks, m1, m2) = assume (∀ x: K. h(c(), ks, m1, m2)(x) = if x ∈ ks then m1(x) else m2(x))
                       in h(c(), ks, m1, m2)
```

Where a graph answers the calls of `h` with the merge of its arguments (`mergeG`), and those of
`c`, and the parameter `x` ranges over keys that the equality of the semantics compares by their
constructors and their integers (`KeyV`), such a function evaluates to the merge of its arguments
(`merge_ok`), which the lowering of a merge relies on (`MergeOk`).

The keys are compared through `κ`, which forgets the type arguments of a construction: the
equality of the semantics doesn't compare them. The merge is then that of lists of entries over
the values of `κ` (`lookK`, `removeK`, `withoutK`, `takeK`), as the semantics computes it
(`mergeRes_eq`), and the value of a key in it is that of the key in the first map where the
key is in the set, else in the second (`lookK_merge`).
-/

namespace Inox.MergeFn

open Inox.Semantics
open Inox.Lowered
open Inox.Encoded (IsPrim)
open Classical

/-! ## Keys -/

/-- The values that keys of maps of primitive or wrapped values of the kind `e` are: primitive
values of its kind, and constructions of an integer. -/
def KeyV : LK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .real, v => ∃ n d, v = .RealV n d
  | .bv s w, v => ∃ x, v = .BVV s w x
  | .str, v => ∃ xs, v = .StringV xs
  | .wrap _, v => ∃ c tps i, v = .ADTV c tps [.IntV i]
  | _, _ => False

/-- What the equality of the semantics compares of a key: a construction without its type
arguments. -/
def κ : Value → Value
  | .ADTV c _ [.IntV i] => .ADTV c [] [.IntV i]
  | v => v

theorem keyV_adt {c : Id} {d : Id × Id} {tps : List Ty} {i : Int} : KeyV (.wrap d) (.ADTV c tps [.IntV i]) :=
  ⟨c, tps, i, rfl⟩

/-- The values of the kind `e` of the input are lowered to keys. -/
theorem keyV_of_vk {K : CMap} {C : Codes} {e : LK} (hk : e.key = true)
    {v v' : Value} (h : Own.VK K C e v v') : KeyV e v' := by
  cases e <;> simp only [LK.key, Bool.false_eq_true] at hk
  case wrap c => obtain ⟨i, tps, rfl, rfl⟩ := h; exact keyV_adt
  case real => obtain ⟨⟨n, d, h, -⟩, rfl⟩ := h; exact ⟨n, d, h⟩
  case bv | str => obtain ⟨⟨x, h, -⟩, rfl⟩ := h; exact ⟨x, h⟩
  all_goals obtain ⟨hp, rfl⟩ := h; exact hp

/-- The equality of the semantics compares keys by `κ`, in a program whose sorts have no
equality of their own. -/
theorem key_eq {O : Oracle} (hO : O.Sound) {P : Program} (hne : ∀ c, sort_equality P c = none)
    {e : LK} {a b : Value} (ha : KeyV e a) (hb : KeyV e b) :
    O.value_eq P fuel a b = .Ok (decide (κ a = κ b)) := by
  cases e
  case int => obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rw [hO.value_eq]; simp [κ]
  case bool => obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; rw [hO.value_eq]; simp [κ]
  case real =>
    obtain ⟨n, d, rfl⟩ := ha; obtain ⟨n', d', rfl⟩ := hb; rw [hO.value_eq]; simp [κ]
  case bv s w => obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; rw [hO.value_eq]; simp [κ]
  case str => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rw [hO.value_eq]; simp [κ]
  case wrap =>
    obtain ⟨c, tpa, i, rfl⟩ := ha
    obtain ⟨d, tpb, j, rfl⟩ := hb
    rw [hO.value_eq]
    · simp only [hne c, κ]
      by_cases hcd : c = d
      · subst hcd
        rw [hO.values_eq]
        simp only []
        rw [hO.value_eq]
        by_cases hij : i = j
        · subst hij; simp [hO.values_eq]
        · simp [hij]
      · simp [hcd]
  all_goals exact ha.elim

variable {e : LK}

/-! ## Entries over `κ` -/

/-- The value of the key `w` in the entries, with the default `d`. -/
noncomputable def lookK (w d : Value) : List MapEntry → Value
  | [] => d
  | .MapEntry k v :: es => if κ k = κ w then v else lookK w d es

/-- The entries without the first one of the key `w`. -/
noncomputable def removeK (w : Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => if κ k = κ w then es else .MapEntry k v :: removeK w es

/-- The entries without those of the keys of `ks`. -/
noncomputable def withoutK (ks : List Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es =>
    if ∃ x ∈ ks, κ x = κ k then withoutK ks es else .MapEntry k v :: withoutK ks es

/-- The entries `acc` where each key of `ks` has its value in `xs`, with the default `d`. -/
noncomputable def takeK (xs : List MapEntry) (d : Value) : List Value → List MapEntry →
    List MapEntry
  | [], acc => acc
  | k :: ks, acc => takeK xs d ks (.MapEntry k (lookK k d xs) :: removeK k acc)

/-- The keys of the entries are keys. -/
def KeysV (e : LK) (es : List MapEntry) : Prop := ∀ k v, MapEntry.MapEntry k v ∈ es → KeyV e k

theorem keysV_cons {k v : Value} {es : List MapEntry} (h : KeysV e (.MapEntry k v :: es)) :
    KeyV e k ∧ KeysV e es :=
  ⟨h k v (by simp), fun a b hm => h a b (by simp [hm])⟩

theorem lookK_congr {w w' d : Value} (h : κ w = κ w') : ∀ es, lookK w d es = lookK w' d es
  | [] => rfl
  | .MapEntry k v :: es => by simp only [lookK, h, lookK_congr h es]

theorem lookK_remove {k w d : Value} (h : κ k ≠ κ w) :
    ∀ es, lookK w d (removeK k es) = lookK w d es
  | [] => rfl
  | .MapEntry a v :: es => by
    simp only [removeK]
    by_cases ha : κ a = κ k
    · simp only [ha, ite_true, lookK, h, ite_false]
    · simp only [ha, ite_false, lookK, lookK_remove h es]

theorem lookK_without {w d : Value} (ks : List Value) :
    ∀ es, lookK w d (withoutK ks es) = if ∃ x ∈ ks, κ x = κ w then d else lookK w d es
  | [] => by simp [withoutK, lookK]
  | .MapEntry a v :: es => by
    simp only [withoutK]
    by_cases ha : ∃ x ∈ ks, κ x = κ a
    · simp only [ha, ite_true, lookK_without ks es, lookK]
      by_cases haw : κ a = κ w
      · obtain ⟨x, hx, hxa⟩ := ha
        have : ∃ x ∈ ks, κ x = κ w := ⟨x, hx, hxa.trans haw⟩
        simp [this]
      · simp [haw]
    · simp only [ha, ite_false, lookK, lookK_without ks es]
      by_cases haw : κ a = κ w
      · have : ¬ ∃ x ∈ ks, κ x = κ w := fun ⟨x, hx, hxw⟩ => ha ⟨x, hx, hxw.trans haw.symm⟩
        simp [this, haw]
      · simp [haw]

theorem lookK_take {w d d1 : Value} (xs : List MapEntry) :
    ∀ ks acc, lookK w d (takeK xs d1 ks acc) =
      if ∃ x ∈ ks, κ x = κ w then lookK w d1 xs else lookK w d acc
  | [], acc => by simp [takeK]
  | k :: ks, acc => by
    simp only [takeK, lookK_take xs ks]
    by_cases hks : ∃ x ∈ ks, κ x = κ w
    · have : ∃ x ∈ k :: ks, κ x = κ w := by
        obtain ⟨x, hx, h⟩ := hks; exact ⟨x, by simp [hx], h⟩
      simp only [hks, this, ite_true]
    · simp only [hks, ite_false, lookK]
      by_cases hk : κ k = κ w
      · have : ∃ x ∈ k :: ks, κ x = κ w := ⟨k, by simp, hk⟩
        simp only [hk, this, ite_true, lookK_congr hk xs]
      · have : ¬ ∃ x ∈ k :: ks, κ x = κ w := by
          intro ⟨x, hx, h⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hk h
          · exact hks ⟨x, hx, h⟩
        simp only [hk, this, ite_false, lookK_remove hk]

/-- The value of a key in the merge: that in the first map where the key is in the set, else
that in the second map. -/
theorem lookK_merge (w d1 d2 : Value) (ks : List Value) (xs ys : List MapEntry) :
    lookK w d2 (takeK xs d1 ks (withoutK ks ys)) =
      if ∃ x ∈ ks, κ x = κ w then lookK w d1 xs else lookK w d2 ys := by
  rw [lookK_take, lookK_without]
  by_cases h : ∃ x ∈ ks, κ x = κ w <;> simp [h]

theorem keysV_remove {w : Value} : ∀ {es : List MapEntry}, KeysV e es → KeysV e (removeK w es)
  | [], _ => fun _ _ h => by cases h
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [removeK]
    split
    · exact hr
    · intro a b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact hk
      · exact keysV_remove hr a b hm

theorem keysV_without {ks : List Value} : ∀ {es : List MapEntry}, KeysV e es →
    KeysV e (withoutK ks es)
  | [], _ => fun _ _ h => by cases h
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [withoutK]
    split
    · exact keysV_without hr
    · intro a b hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact hk
      · exact keysV_without hr a b hm

theorem keysV_take {xs : List MapEntry} {d : Value} :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, KeyV e k) → KeysV e acc →
      KeysV e (takeK xs d ks acc)
  | [], _, _, h => h
  | k :: ks, acc, hks, h => by
    simp only [takeK]
    refine keysV_take (fun x hx => hks x (by simp [hx])) ?_
    intro a b hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact hks k (by simp)
    · exact keysV_remove h a b hm

/-! ## The merge of the semantics -/

/-- A list of values that the equality of the semantics compares by `κ` is of distinct values
when their values of `κ` are. -/
theorem distinct_of_eq {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {xs : List Value}, (∀ a ∈ xs, contains_function a = false) →
      (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq P fuel a b = .Ok (decide (κ a = κ b))) →
      distinct_values O P fuel xs = .Ok (decide ((xs.map κ).Nodup))
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hnc, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains P fuel ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hnc x (.head _), Bool.false_eq_true, dite_false,
      without_functions_eq (fun a ha => hnc a (.tail _ ha)), hc xs (fun _ h => h),
      distinct_of_eq hO (fun a ha => hnc a (.tail _ ha))
        (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

section Sem
variable {O : Oracle} (hO : O.Sound) {P : Program} (hne : ∀ c, sort_equality P c = none)
include hO hne

theorem set_contains_eq {w : Value} (hw : KeyV e w) :
    ∀ {ks : List Value}, (∀ x ∈ ks, KeyV e x) →
      O.set_contains P fuel ks w = .Ok (decide (∃ x ∈ ks, κ x = κ w))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: ks, h => by
    rw [hO.set_contains]
    simp only [key_eq hO hne (h x (by simp)) hw]
    by_cases hx : κ x = κ w
    · have : ∃ y ∈ x :: ks, κ y = κ w := ⟨x, by simp, hx⟩
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_eq hw (fun y hy => h y (by simp [hy]))]
      simp [hx]

theorem map_get_eq {w d : Value} (hw : KeyV e w) :
    ∀ {es : List MapEntry}, KeysV e es → O.map_get P fuel es w d = .Ok (lookK w d es)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    rw [hO.map_get]
    simp only [key_eq hO hne hk hw]
    by_cases hkw : κ k = κ w
    · simp [hkw, lookK]
    · simp only [hkw, decide_false, Bool.false_eq_true, dite_false, lookK, ite_false]
      exact map_get_eq hw hr

theorem map_remove_eq {w : Value} (hw : KeyV e w) :
    ∀ {es : List MapEntry}, KeysV e es → map_remove O P fuel es w = .Ok (removeK w es)
  | [], _ => by simp [map_remove, removeK]
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [map_remove, key_eq hO hne hk hw]
    by_cases hkw : κ k = κ w
    · simp [hkw, removeK]
    · simp only [hkw, decide_false, Bool.false_eq_true, dite_false, removeK, ite_false,
        map_remove_eq hw hr]

theorem map_without_eq {ks : List Value} (hks : ∀ x ∈ ks, KeyV e x) :
    ∀ {es : List MapEntry}, KeysV e es → map_without O P fuel es ks = .Ok (withoutK ks es)
  | [], _ => by simp [map_without, withoutK]
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [map_without, set_contains_eq hO hne hk hks, map_without_eq hks hr, withoutK]
    by_cases hc : ∃ x ∈ ks, κ x = κ k
    · simp [hc]
    · simp [hc]

theorem map_take_eq {xs : List MapEntry} {d : Value} (hxs : KeysV e xs) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ x ∈ ks, KeyV e x) → KeysV e acc →
      map_take O P fuel acc ks xs d = .Ok (takeK xs d ks acc)
  | [], acc, _, _ => by simp [map_take, takeK]
  | k :: ks, acc, hks, hacc => by
    have hk := hks k (by simp)
    have hr : ∀ x ∈ ks, KeyV e x := fun x hx => hks x (by simp [hx])
    simp only [map_take, map_get_eq hO hne hk hxs, map_put, map_remove_eq hO hne hk hacc, takeK]
    refine map_take_eq hxs hr ?_
    intro a b hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact hk
    · exact keysV_remove hacc a b hm

/-- The merge of the semantics, of a set and maps of keys, is the merge over `κ`. -/
theorem mergeRes_eq {A kt vt A1 B1 : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ x ∈ ks, KeyV e x) (hxs : KeysV e xs) (hys : KeysV e ys) :
    mergeRes O P fuel (.SetV A ks) (.MapV A1 B1 xs d1) (.MapV kt vt ys d2) =
      .Ok (.MapV kt vt (takeK xs d1 ks (withoutK ks ys)) d2) := by
  simp only [mergeRes, set_elems, map_without_eq hO hne hks hys,
    map_take_eq hO hne hxs hks (keysV_without hys)]

end Sem

/-- The merge over `κ` of the set and the maps of the arguments of a call of the function that
merges, after the code of the function value: what the graph answers its calls with. -/
noncomputable def mergeG (vs : List Value) : Result Value :=
  match vs with
  | [_, .SetV _ ks, .MapV _ _ xs d1, .MapV kt vt ys d2] =>
    .Ok (.MapV kt vt (takeK xs d1 ks (withoutK ks ys)) d2)
  | _ => .Stuck

/-! ## The function that merges -/

/-- The values that the body of a function that merges names: the set, the maps, and the result of the
call of `h`. -/
inductive Src where
  | ks
  | m1
  | m2
  | res
deriving DecidableEq

/-- What the expression of the body is, where the variables of `σ` are what `σ` says: one of them, or
the call of `h` on the code of `c`, the set and the maps. -/
def srcOf (h c : Id) (σ : List (Id × Src)) : Expr → Option Src
  | .Variable y => σ.lookup y
  | .FunctionInvocation h' [] [.FunctionInvocation c' [] [], .Variable y1, .Variable y2, .Variable y3] =>
    if h' = h ∧ c' = c ∧ σ.lookup y1 = some .ks ∧ σ.lookup y2 = some .m1 ∧ σ.lookup y3 = some .m2 then
      some .res else none
  | _ => none

/-- The expression is the body of a function that merges, where the variables of `σ` are what `σ`
says: the assumption of the quantifier over the keys of the type `T` and the result of the call of `h`,
below bindings of the set, the maps and this result, and below assumptions of the typing of the code
of `c` by the symbols of `ts`. -/
def mergeBodyOk (ts : Id → Bool) (h c : Id) (T : Ty) : List (Id × Src) → Expr → Bool
  | σ, .Assume (.FunctionInvocation t [] [.FunctionInvocation c' [] []]) b =>
    ts t && c' == c && mergeBodyOk ts h c T σ b
  | σ, .Let y e b => match srcOf h c σ e with
    | some s => mergeBodyOk ts h c T ((y, s) :: σ) b
    | none => false
  | σ, .PropAssume (.Forall [.Param x T'] (.Equals (.MapApply e0 (.Variable x0))
      (.IfExpr (.ElementOfSet (.Variable x1) e1) (.MapApply e2 (.Variable x2))
        (.MapApply e3 (.Variable x3))))) e =>
    let σ' := σ.filter (·.1 != x)
    tyEq 100 T' T && x0 == x && x1 == x && x2 == x && x3 == x && srcOf h c σ' e0 == some .res &&
      srcOf h c σ' e1 == some .ks && srcOf h c σ' e2 == some .m1 && srcOf h c σ' e3 == some .m2 &&
      srcOf h c σ e == some .res
  | _, _ => false

/-- The call of a function on the code of another, a set and two maps. -/
def callOf : Expr → Option (Id × Id)
  | .FunctionInvocation h [] [.FunctionInvocation c [] [], _, _, _] => some (h, c)
  | _ => none

/-- The functions `h` and `c` and the type of the keys of the body of a function that merges, where
`hc` are those of a call before it. -/
def mergeHead : Option (Id × Id) → Expr → Option (Id × Id × Ty)
  | hc, .Assume _ b => mergeHead hc b
  | hc, .Let _ e b => mergeHead (hc.or (callOf e)) b
  | hc, .PropAssume (.Forall [.Param _ T] _) e => (hc.or (callOf e)).map fun (h, c) => (h, c, T)
  | _, _ => none

/-- The typing symbols that the body of a function that merges assumes to hold. -/
def mergeTypings : Expr → List Id
  | .Assume (.FunctionInvocation t _ _) b => t :: mergeTypings b
  | .Let _ _ b => mergeTypings b
  | _ => []

/-- The values that `vl` gives have the variables of `σ` in `env`. -/
def SrcEnv (vl : Src → Value) (σ : List (Id × Src)) (env : Env) : Prop :=
  ∀ y s, σ.lookup y = some s → lookup_var (env_vars env) y = .Ok (vl s)

theorem SrcEnv.bind {vl : Src → Value} {σ : List (Id × Src)} {env : Env} (h : SrcEnv vl σ env)
    (y : Id) (s : Src) : SrcEnv vl ((y, s) :: σ) (env_bind env y (vl s)) := by
  intro z s' hz
  obtain ⟨tys, vars⟩ := env
  simp only [env_bind, env_vars, lookup_var, List.lookup_cons] at hz ⊢
  by_cases hzy : z = y
  · subst hzy
    simp only [beq_self_eq_true, Option.some.injEq] at hz
    subst hz; simp
  · have : (z == y) = false := by simpa using hzy
    simp only [this] at hz
    simpa [env_vars, hzy] using h z s' hz

theorem lookup_filter_ne {x y : Id} {s : Src} : ∀ {σ : List (Id × Src)},
    (σ.filter (·.1 != x)).lookup y = some s → y ≠ x ∧ σ.lookup y = some s
  | [], h => by cases h
  | (z, s') :: σ, h => by
    simp only [List.filter_cons] at h
    split at h
    · next hz =>
      have hzx : z ≠ x := by simpa using hz
      simp only [List.lookup_cons] at h ⊢
      split at h
      · next hyz =>
        have hyz' : y = z := by simpa using hyz
        exact ⟨hyz' ▸ hzx, h⟩
      · exact lookup_filter_ne h
    · next hz =>
      have hzx : z = x := by simpa using hz
      obtain ⟨h1, h2⟩ := lookup_filter_ne h
      refine ⟨h1, ?_⟩
      have : (y == z) = false := by simpa [hzx] using h1
      simpa only [List.lookup_cons, this] using h2

theorem SrcEnv.filter {vl : Src → Value} {σ : List (Id × Src)} {tys : List TypeBinding}
    {vars : List Binding} (h : SrcEnv vl σ (.Env tys vars)) (x : Id) (u : Value) :
    SrcEnv vl (σ.filter (·.1 != x)) (.Env tys (.Binding x u :: vars)) := by
  intro y s hy
  obtain ⟨hyx, hy⟩ := lookup_filter_ne hy
  simpa [env_vars, lookup_var, hyx] using h y s hy

theorem srcOf_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {h c : Id} {vl : Src → Value} {cv : Value} {gc : List Value → Result Value}
    (hf : 0 < fuel) (hGh : G h = some mergeG) (hGc : G c = some gc) (hcv : gc [] = .Ok cv)
    (hr : mergeG [cv, vl .ks, vl .m1, vl .m2] = .Ok (vl .res)) {σ : List (Id × Src)}
    (hσ : SrcEnv vl σ env) {e : Expr} {s : Src} (he : srcOf h c σ e = some s) :
    feval G O P fuel env e = .Ok (vl s) := by
  unfold srcOf at he
  split at he
  · simp only [fevalA]; exact hσ _ _ he
  · rename_i h' c' y1 y2 y3
    split at he
    · next hc =>
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hc
      cases he
      have ec : fcall G O P fuel c' [] (env_types env) [] = .Ok cv := by
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGc]
        exact hcv
      simp only [fevalA, feval_listA, ec, hσ _ _ h1, hσ _ _ h2, hσ _ _ h3]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGh]
      exact hr
    · cases he
  · cases he

theorem pht_single {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {x : Id} {T : Ty}
    (hw : ∀ w, O.WF (.has_type P env w T)) (vs : List Value) :
    O.params_have_types P env vs [.Param x T] = true ↔
      ∃ w, vs = [w] ∧ O.has_type P env w T = true := by
  match vs with
  | [] => rw [hO.params_have_types _ _ _ _ (by wf_leaf)]; simp
  | w :: rest =>
    rw [hO.params_have_types _ _ _ _
      (wf_params_cons (hO.det_answer (hw w)) fun _ => by cases rest <;> wf_leaf)]
    cases rest <;> simp (disch := wf_leaf) [hO.params_have_types]

/-- The values of the entries are keys. -/
def ValsV (e : LK) (es : List MapEntry) : Prop := ∀ k v, MapEntry.MapEntry k v ∈ es → KeyV e v

theorem lookK_keyV {w d : Value} (hd : KeyV e d) : ∀ {es : List MapEntry}, ValsV e es →
    KeyV e (lookK w d es)
  | [], _ => hd
  | .MapEntry k v :: es, h => by
    simp only [lookK]
    split
    · exact h k v (by simp)
    · exact lookK_keyV hd (fun a b hm => h a b (by simp [hm]))

theorem pm_keyV {K : CMap} {C : Codes} {e : LK} (hk : e.key = true) {xs0 xs : List Value}
    (h : Pm (fun x x' => VK K C e x x') xs0 xs) : ∀ x ∈ xs, KeyV e x := fun x hx =>
  let ⟨_, _, r⟩ := h.2 x hx
  let ⟨_, _, r⟩ := vk_rep.mp r
  keyV_of_vk hk r

theorem lookRel_keyV {K : CMap} {C : Codes} {kk w : LK} (hkk : kk.key = true)
    (hwk : w.key = true) {xs0 xs : List MapEntry} {d0 d : Value}
    (h : LookRel (fun x x' => Own.VK K C kk x x') (fun x x' => Own.VK K C w x x') xs0 d0 xs d) :
    KeysV kk xs ∧ ValsV w xs :=
  ⟨fun k v hm => let ⟨_, _, r, _⟩ := h.2.2.1 k (by
      rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, hm, rfl⟩); keyV_of_vk hkk r,
    fun k v hm => let ⟨_, r⟩ := h.2.2.2 k v hm; keyV_of_vk hwk r⟩

/-- The typing of a value at a datatype whose constructors take an integer, without an
invariant, has an answer. -/
theorem wf_key {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {k : Id}
    (hcs : ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType])
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (env : Env) (w : Value) :
    O.WF (.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k [])) := by
  cases w
  case ADTV c tps vs =>
    refine wf_adt fun c1 s2 fields s3 tparams inv eqf hl hs hk _ => ?_
    subst hk
    obtain ⟨y, rfl⟩ := hcs c c1 fields hl
    obtain ⟨t', hx⟩ := hss _ _ hs
    cases hx
    have hw : O.WF (.params_have_types (.Program fns cs ss is eqs ft)
        (.Env (bind_types [] [] (env_types env)) []) vs [.Param y .IntegerType]) := by
      cases vs with
      | nil => wf_leaf
      | cons v rest =>
        exact wf_params_cons (hO.det_answer (by wf_leaf)) fun _ => by cases rest <;> wf_leaf
    exact ⟨_, hO.det_answer hw, fun _ f hf => by cases hf⟩
  all_goals wf_leaf

/-- The values of a type of a datatype whose constructors take an integer are keys. -/
theorem keyV_of_has_type {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {k : Id}
    (hcs : ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType])
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (env : Env) (w : Value)
    (h : O.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k []) = true) :
    ∃ c tps i, w = .ADTV c tps [.IntV i] := by
  have hw : O.WF (.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k [])) :=
    wf_key hO hcs hss env w
  rw [hO.has_type _ _ _ _ hw] at h
  cases w with
  | ADTV c tps vs =>
    simp only at h
    split at h
    · next c0 s2 fs hl =>
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, -⟩, hp, -⟩ := h
        obtain ⟨y, rfl⟩ := hcs c c0 fs hl
        obtain ⟨u, rfl, hu⟩ := (pht_single hO (fun _ => by wf_leaf) vs).mp hp
        rw [hO.has_type _ _ _ _ (by wf_leaf)] at hu
        cases u <;> simp at hu
        exact ⟨_, _, _, rfl⟩
      · cases h
    · cases h
  | _ => simp at h

/-- The lowered key type `T` of a map-merge function matches the key kind `kk`, with constructors
of a wrapper datatype taking a single integer field. -/
def MergeKeyP (cs : List Constructor) : Ty → LK → Prop
  | .IntegerType, .int => True
  | .BooleanType, .bool => True
  | .RealType, .real => True
  | .BVType s w, .bv s' w' => s = s' ∧ w = w'
  | .ADTType k [], .wrap _ =>
    ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]
  | _, _ => False

theorem mergeKeyP_of_match {cs : List Constructor} {T : Ty} {kk : LK}
    (hm : mergeKeyMatch T kk = true)
    (hadt : ∀ k, T = .ADTType k [] → ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType]) :
    MergeKeyP cs T kk := by
  unfold mergeKeyMatch at hm
  split at hm
  · trivial
  · trivial
  · trivial
  · simpa [MergeKeyP] using hm
  · exact hadt _ rfl
  · cases hm

/-- The typing of a value at a key type matching `kk` has an answer. -/
theorem wf_mergeKey {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    {T : Ty} {kk : LK} (hmk : MergeKeyP cs T kk)
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (env : Env) (w : Value) :
    O.WF (.has_type (.Program fns cs ss is eqs ft) env w T) := by
  cases T with
  | IntegerType => wf_leaf
  | BooleanType => wf_leaf
  | RealType => wf_leaf
  | BVType _ _ => wf_leaf
  | ADTType k args =>
    cases args with
    | nil =>
      cases kk with
      | wrap _ => exact wf_key hO hmk hss env w
      | _ => simp [MergeKeyP] at hmk
    | cons _ _ => simp [MergeKeyP] at hmk
  | _ => simp [MergeKeyP] at hmk

/-- The values of a key type matching `kk` are keys of `kk`. -/
theorem keyV_of_has_type_mergeKey {O : Oracle} (hO : O.Sound) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqs : FunctionEquality} {ft : FunctionTypes} {T : Ty} {kk : LK}
    (hmk : MergeKeyP cs T kk)
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (env : Env) (w : Value)
    (h : O.has_type (.Program fns cs ss is eqs ft) env w T = true) :
    KeyV kk w := by
  unfold MergeKeyP at hmk
  split at hmk
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases w <;> simp [prim_has_type] at h
    exact ⟨_, rfl⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases w <;> simp [prim_has_type] at h
    exact ⟨_, rfl⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases w <;> simp [prim_has_type] at h
    exact ⟨_, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hmk
    rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
    cases w <;> simp [prim_has_type] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    exact ⟨_, rfl⟩
  · exact keyV_of_has_type hO hmk hss env w h
  · exact hmk.elim

/-- A function of a body of `mergeBodyOk` evaluates to the merge of its arguments, where the graph
answers the calls of `h` with the merge and those of `c`, the typing symbols of `ts` hold of the code
of `c`, and the values of the type of the parameter of the quantifier are keys. -/
theorem merge_ok {G : Graph} {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    (hne : ∀ c, sort_equality P c = none) {ts : Id → Bool} {g h c p1 p2 p3 : Id} {T : Ty} {kk : LK}
    {b : Expr} (hfun : Inox.Encoded.FunIn g [] [p1, p2, p3] b P)
    (hb : mergeBodyOk ts h c T [(p1, .ks), (p2, .m1), (p3, .m2)] b = true)
    (hGg : G g = none) (hGh : G h = some mergeG) {gc : List Value → Result Value}
    (hGc : G c = some gc) {cv : Value} (hcv : gc [] = .Ok cv)
    (hts : ∀ t, ts t = true → ∃ gt, G t = some gt ∧ gt [cv] = .Ok (.BoolV true))
    (hT : ∀ env w, O.has_type P env w T = true → KeyV kk w)
    (hWT : ∀ env w, O.WF (.has_type P env w T)) :
    MergeOk G O P g kk := by
  intro w ks m1 m2 r hkk hwk hks hm1 hm2 f0 hr fuel hf tps tenv
  obtain ⟨K1, C1, v1, hks⟩ := hks
  obtain ⟨K2, C2, v2, hm1⟩ := hm1
  obtain ⟨K3, C3, v3, hm2⟩ := hm2
  cases v1 <;> cases ks <;> try exact (hks : False).elim
  cases v2 <;> cases m1 <;> try exact (hm1 : False).elim
  cases v3 <;> cases m2 <;> try exact (hm2 : False).elim
  rename_i A0 ks0 A kl A10 B10 xs0 d10 A1 B1 xs d1 A20 B20 ys0 d20 kt vt ys d2
  simp only [VK] at hks hm1 hm2
  obtain ⟨_, hr1, hm1⟩ := hm1
  cases hr1 with
  | leaf h => simp [isLeaf] at h
  | map _ _ =>
  obtain ⟨_, hr2, hm2⟩ := hm2
  cases hr2 with
  | leaf h => simp [isLeaf] at h
  | map _ _ =>
  have hK := pm_keyV hkk hks
  obtain ⟨hxk, hxv⟩ := lookRel_keyV hkk hwk hm1
  obtain ⟨hyk, hyv⟩ := lookRel_keyV hkk hwk hm2
  have hd1 := hm1.1
  have hd2 := hm2.1
  rw [mergeRes_eq hO hne hK hxk hyk] at hr
  cases hr
  have hbs : bind_all [p1, p2, p3] [.SetV A kl, .MapV A1 B1 xs d1, .MapV kt vt ys d2] =
      .Ok [.Binding p1 (.SetV A kl), .Binding p2 (.MapV A1 B1 xs d1),
        .Binding p3 (.MapV kt vt ys d2)] := by
    simp [bind_all]
  rw [Inox.Lowered.fcall_fun hGg hfun (by omega) tps tenv hbs]
  -- the values that the body names
  let vl : Src → Value
    | .ks => .SetV A kl
    | .m1 => .MapV A1 B1 xs d1
    | .m2 => .MapV kt vt ys d2
    | .res => .MapV kt vt (takeK xs d1 kl (withoutK kl ys)) d2
  have hres : mergeG [cv, vl .ks, vl .m1, vl .m2] = .Ok (vl .res) := rfl
  have hsrc := fun {env : Env} {σ : List (Id × Src)} (hσ : SrcEnv vl σ env) {e : Expr} {s : Src}
    (he : srcOf h c σ e = some s) =>
    srcOf_eval (O := O) (P := P) (fuel := fuel - 1) (by omega) hGh hGc hcv hres hσ he
  -- each instance of the quantifier is true
  have hinst : ∀ {tys : List TypeBinding} {vars : List Binding} {σ : List (Id × Src)}
      {x : Id} {T' : Ty} {e0 e1 e2 e3 : Expr}, SrcEnv vl σ (.Env tys vars) →
      srcOf h c (σ.filter (·.1 != x)) e0 = some .res → srcOf h c (σ.filter (·.1 != x)) e1 = some .ks →
      srcOf h c (σ.filter (·.1 != x)) e2 = some .m1 → srcOf h c (σ.filter (·.1 != x)) e3 = some .m2 →
      ∀ u (E : Env), O.has_type P E u T = true →
      finstance G O P (fuel - 1) (.Env tys vars) [.Param x T'] [u]
        (.Equals (.MapApply e0 (.Variable x)) (.IfExpr (.ElementOfSet (.Variable x) e1)
          (.MapApply e2 (.Variable x)) (.MapApply e3 (.Variable x)))) = .Ok (.BoolV true) := by
    intro tys vars σ x T' e0 e1 e2 e3 hσ h0 h1 h2 h3 u _ hu
    have hku : KeyV kk u := hT _ u hu
    have hσ' := hσ.filter x u
    rw [Inox.Lowered.instance_one]
    have lx : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
    have ev0 := hsrc hσ' h0
    have ev1 := hsrc hσ' h1
    have ev2 := hsrc hσ' h2
    have ev3 := hsrc hσ' h3
    have hz := keysV_take (xs := xs) (d := d1) hK (keysV_without (ks := kl) hyk)
    have g0 := map_get_eq (fuel := fuel - 1) hO hne (d := d2) hku hz
    have g1 := map_get_eq (fuel := fuel - 1) hO hne (d := d1) hku hxk
    have g2 := map_get_eq (fuel := fuel - 1) hO hne (d := d2) hku hyk
    have sc := set_contains_eq (fuel := fuel - 1) hO hne hku hK
    have hv1 := lookK_keyV (w := u) (keyV_of_vk hwk hd1) hxv
    have hv2 := lookK_keyV (w := u) (keyV_of_vk hwk hd2) hyv
    simp only [fevalA, feval_boolA, feval_setA, env_vars, ev0, ev1, ev2, ev3, vl, lx, set_elems, sc,
      g0, g1, g2, lookK_merge]
    by_cases hc : ∃ y ∈ kl, κ y = κ u
    · simp only [hc, ite_true, decide_true, dite_true, key_eq hO hne hv1 hv1]
    · simp only [hc, ite_false, decide_false, Bool.false_eq_true, dite_false,
        key_eq hO hne hv2 hv2]
      simp
  have hbody : ∀ (σ : List (Id × Src)) (b : Expr) (env : Env), SrcEnv vl σ env →
      mergeBodyOk ts h c T σ b = true → feval G O P (fuel - 1) env b = .Ok (vl .res) := by
    intro σ b
    fun_induction mergeBodyOk ts h c T σ b with
    | case1 σ t c' b ih =>
      intro env hσ hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨ht, rfl⟩, hok⟩ := hok
      obtain ⟨gt, hGt, hgt⟩ := hts t ht
      have ec : fcall G O P (fuel - 1) c' [] (env_types env) [] = .Ok cv := by
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGc]
        exact hcv
      have et : fcall G O P (fuel - 1) t [] (env_types env) [cv] = .Ok (.BoolV true) := by
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGt]
        exact hgt
      simp only [fevalA, feval_boolA, feval_listA, ec, et, dite_true]
      exact ih env hσ hok
    | case2 σ y e b s hs ih =>
      intro env hσ hok
      simp only [fevalA, hsrc hσ hs]
      exact ih _ (hσ.bind y s) hok
    | case3 σ y e b hs => intro env hσ hok; cases hok
    | case4 σ x T' e0 x0 x1 e1 e2 x2 e3 x3 e σ' =>
      intro env hσ hok
      obtain ⟨tys, vars⟩ := env
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hTT, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h0⟩, h1⟩, h2⟩, h3⟩, he⟩ := hok
      cases Inox.Lowered.tyEq_eq _ _ _ hTT
      have hw : ∀ E vs, O.WF (.params_have_types P E vs [.Param x3 T]) := fun _ vs => by
        cases vs with
        | nil => wf_leaf
        | cons v rest =>
          exact wf_params_cons (hO.det_answer (hWT _ v)) fun _ => by cases rest <;> wf_leaf
      have hfa := Inox.FLocal.asmC_true (G := G) (env := .Env tys vars) hO (fun vs => hTW.wfc (hw _ vs))
        (fun vs hvs => ⟨fuel - 1, by
          obtain ⟨u, rfl, hu⟩ := (pht_single hO (fun w => hWT _ w) vs).mp hvs
          exact hinst hσ h0 h1 h2 h3 u _ hu⟩)
      rw [Inox.FMono.feval_assume_forall hO, hfa]
      exact hsrc hσ he
    | case5 => intro env hσ hok; cases hok
  refine hbody _ b _ (fun y s hy => ?_) hb
  simp only [List.lookup_cons, List.lookup_nil] at hy
  simp only [env_vars, lookup_var]
  by_cases h1 : y = p1
  · subst h1; simp only [beq_self_eq_true, Option.some.injEq] at hy; subst hy; simp [vl]
  have h1' : (y == p1) = false := by simpa using h1
  by_cases h2 : y = p2
  · subst h2; simp only [h1', beq_self_eq_true, Option.some.injEq] at hy; subst hy; simp [vl, h1]
  have h2' : (y == p2) = false := by simpa using h2
  by_cases h3 : y = p3
  · subst h3; simp only [h1', h2', beq_self_eq_true, Option.some.injEq] at hy; subst hy
    simp [vl, h1, h2]
  have h3' : (y == p3) = false := by simpa using h3
  simp [h1', h2', h3'] at hy

/-! ## The graph of the merge, on values of the bridge -/

section Graph
open Inox.Bridge
open Eo SmtEval Smtm

/-- The values of the datatype `k` of `D` are constructions of an integer. -/
def WrapData (D : List Data) (k : Id) : Prop :=
  ∀ c d i fs, findCtor D c = some (d, i, fs) → d.name = k → ∃ f, fs = [(f, .IntegerType)]

/-- The type `K` of keys of a map-merge function in the bridge: a primitive key type (integers,
Booleans, reals, bit-vectors) or a nullary datatype of wrapped integers (`WrapData`). -/
def MergeKeyD (D : List Data) : Ty → Prop
  | .IntegerType | .BooleanType | .RealType | .BVType _ _ => True
  | .ADTType k [] => WrapData D k
  | _ => False

variable [Inox.Bridge.FunTyping] {D : List Data} {k : Id}

theorem hasV_key (hw : WrapData D k) {v : Value} (h : HasV D v (.ADTType k [])) :
    ∃ c i, v = .ADTV c [] [.IntV i] ∧ ∃ d j fs, findCtor D c = some (d, j, fs) ∧
      fs.length = 1 := by
  cases v <;> simp only [HasV] at h
  rename_i c tps vs
  obtain ⟨rfl, d, j, fs, hc, hd, hvs⟩ := h
  obtain ⟨f, rfl⟩ := hw c d j fs hc hd
  match vs, hvs with
  | [.IntV i], _ => exact ⟨c, i, rfl, d, j, _, hc, rfl⟩
  | [], h | _ :: _ :: _, h => simp [HasVs] at h
  | [.BoolV _], h | [.UnitV], h | [.CharV _], h | [.RealV _ _], h | [.StringV _], h
  | [.BVV _ _ _], h | [.FPV _ _ _], h | [.RoundingModeV _], h | [.GenericV _ _], h | [.TupleV _], h
  | [.ClosureV _ _ _], h | [.SetV _ _], h | [.BagV _ _], h | [.MapV _ _ _ _], h
  | [.ADTV _ _ _], h => simp [HasVs, HasV] at h

theorem trV_key_iff (hD : DataOk D) {K : Ty} (hk : MergeKeyD D K) {a b : Value}
    (ha : HasV D a K) (hb : HasV D b K) :
    trV D a = trV D b ↔ κ a = κ b := by
  cases K with
  | IntegerType =>
    obtain ⟨i, rfl⟩ := hasV_int ha
    obtain ⟨j, rfl⟩ := hasV_int hb
    simp [trV, κ]
  | BooleanType =>
    obtain ⟨p, rfl⟩ := hasV_bool ha
    obtain ⟨q, rfl⟩ := hasV_bool hb
    simp [trV, κ]
  | RealType =>
    obtain ⟨p, rfl⟩ := hasV_real ha
    obtain ⟨q, rfl⟩ := hasV_real hb
    constructor
    · intro h
      simp only [trV, SmtValue.Real.injEq] at h
      have hpq := Rat.cast_injective h
      rw [ratOf_num_den, ratOf_num_den] at hpq
      rw [hpq]
    · intro h
      simp only [κ] at h
      rw [h]
  | BVType s w =>
    obtain ⟨x, rfl, -⟩ := hasV_bv ha
    obtain ⟨y, rfl, -⟩ := hasV_bv hb
    simp [trV, κ]
  | ADTType k args =>
    cases args with
    | nil =>
      obtain ⟨c, i, rfl, d, j, fs, hc, hl⟩ := hasV_key hk ha
      obtain ⟨c', i', rfl, d', j', fs', hc', hl'⟩ := hasV_key hk hb
      rw [trV_adt_eq hD hc hc' (by simp [hl]) (by simp [hl'])]
      simp only [κ, List.map_cons, List.map_nil, List.cons.injEq, and_true, trV,
        Value.ADTV.injEq, Value.IntV.injEq, true_and]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, by cases h; rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | cons _ _ => exact hk.elim
  | _ => exact hk.elim

theorem getE_lookK (hD : DataOk D) {K : Ty} (hkD : MergeKeyD D K) {w d : Value}
    (hk : HasV D w K) : ∀ {es : List MapEntry},
    (∀ e ∈ es, HasV D (entKey e) K) → getE D d w es = lookK w d es
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    simp only [getE, lookK, entKey, entVal]
    rw [getE_lookK hD hkD hk (fun e he => h e (.tail _ he))]
    have := trV_key_iff hD hkD (h _ (.head _)) hk
    simp only [entKey] at this
    by_cases hab : κ a = κ w
    · simp [hab, this.mpr hab]
    · have hn : ¬ trV D a = trV D w := fun h => hab (this.mp h)
      simp [hab, hn]

omit [FunTyping] in
theorem mem_removeK {w : Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ removeK w es → e ∈ es
  | [], h => h
  | .MapEntry a b :: es, h => by
    simp only [removeK] at h
    split at h
    · exact .tail _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_removeK h)

omit [FunTyping] in
theorem mem_withoutK {ks : List Value} {e : MapEntry} :
    ∀ {es : List MapEntry}, e ∈ withoutK ks es → e ∈ es
  | [], h => h
  | .MapEntry a b :: es, h => by
    simp only [withoutK] at h
    split at h
    · exact .tail _ (mem_withoutK h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_withoutK h)

omit [FunTyping] in
theorem mem_takeK {xs : List MapEntry} {d : Value} {e : MapEntry} :
    ∀ {ks : List Value} {acc : List MapEntry}, e ∈ takeK xs d ks acc →
      e ∈ acc ∨ ∃ x ∈ ks, e = .MapEntry x (lookK x d xs)
  | [], _, h => .inl h
  | x :: ks, acc, h => by
    rcases mem_takeK (ks := ks) h with h | ⟨y, hy, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨x, .head _, rfl⟩
      · exact .inl (mem_removeK h)
    · exact .inr ⟨y, .tail _ hy, rfl⟩

omit [FunTyping] in
theorem lookK_cases (w d : Value) : ∀ es : List MapEntry,
    lookK w d es = d ∨ ∃ e ∈ es, lookK w d es = entVal e
  | [] => .inl rfl
  | .MapEntry a b :: es => by
    simp only [lookK]
    split
    · exact .inr ⟨_, .head _, rfl⟩
    · rcases lookK_cases w d es with h | ⟨e, he, h⟩
      · exact .inl h
      · exact .inr ⟨e, .tail _ he, h⟩

theorem hasV_lookK {w d : Value} {A B : Ty} (hd : HasV D d B) {es : List MapEntry}
    (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) : HasV D (lookK w d es) B := by
  rcases lookK_cases w d es with h' | ⟨e, he, h'⟩
  · rw [h']; exact hd
  · rw [h']; exact (h e he).2

/-- The entries of a merge are of the types of those of the maps. -/
theorem hasV_merge {xs ys : List MapEntry} {ks : List Value} {d1 : Value} {A B : Ty}
    (hks : ∀ x ∈ ks, HasV D x A) (hd1 : HasV D d1 B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (hys : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B) :
    ∀ e ∈ takeK xs d1 ks (withoutK ks ys), HasV D (entKey e) A ∧ HasV D (entVal e) B := by
  intro e he
  rcases mem_takeK he with he | ⟨x, hx, rfl⟩
  · exact hys e (mem_withoutK he)
  · exact ⟨hks x hx, hasV_lookK hd1 hxs⟩

/-- Whether a key is in a set of the bridge depends only on the SMT value of the set. -/
theorem set_mem_of_trV (hD : DataOk D) {K : Ty} (hkD : MergeKeyD D K) {ks ks' : List Value}
    {u : Value} (hks : ∀ x ∈ ks, HasV D x K) (hks' : ∀ x ∈ ks', HasV D x K) (hu : HasV D u K)
    (h : trV D (.SetV K ks) = trV D (.SetV K ks')) :
    (∃ x ∈ ks, κ x = κ u) ↔ (∃ x ∈ ks', κ x = κ u) := by
  have hc : ∀ (l : List Value), (∀ x ∈ l, HasV D x K) →
      ∀ w ∈ trVl D l, __smtx_value_canonical default w = true := by
    intro l hl w hw'
    rw [trVl_eq] at hw'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
    exact (agrees_trV hD default x _ (hl x hx)).2
  simp only [trV, SmtValue.Set.injEq] at h
  have hl := congrArg (fun m => __smtx_map_lookup m (trV D u)) h
  rw [setOf_lookup default _ _ _ (hc ks hks), setOf_lookup default _ _ _ (hc ks' hks')] at hl
  simp only [SmtValue.Boolean.injEq, decide_eq_decide, trVl_eq, List.mem_map] at hl
  constructor
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨y, hy, hyu⟩ := hl.mp ⟨x, hx, (trV_key_iff hD hkD (hks x hx) hu).mpr hxu⟩
    exact ⟨y, hy, (trV_key_iff hD hkD (hks' y hy) hu).mp hyu⟩
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨y, hy, hyu⟩ := hl.mpr ⟨x, hx, (trV_key_iff hD hkD (hks' x hx) hu).mpr hxu⟩
    exact ⟨y, hy, (trV_key_iff hD hkD (hks y hy) hu).mp hyu⟩

/-- The value of a key in a map of the bridge depends only on the SMT value of the map. -/
theorem map_get_of_trV (hD : DataOk D) {xs xs' : List MapEntry} {d d' u : Value} {A B : Ty}
    (hA : FragTy D A) (hkA : KeyInf D A) (hd : HasV D d B) (hd' : HasV D d' B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (hxs' : ∀ e ∈ xs', HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (h : trV D (.MapV A B xs d) = trV D (.MapV A B xs' d')) :
    trV D (getE D d u xs) = trV D (getE D d' u xs') := by
  rw [← trV_select hD hA hkA hd hxs u, ← trV_select hD hA hkA hd' hxs' u, h]

/-- The graph that answers the calls of a function of a code, a set and two maps of keys of the
type `K` (`MergeKeyD`) with the merge answers them with values of its type, the same SMT value for
arguments with the same SMT values. -/
theorem mergeG_ty (hD : DataOk D) {K : Ty} (hkD : MergeKeyD D K) {G : Graph} {s : Sig} {B : Ty}
    (hG : G s.name = some mergeG)
    (hp : s.params.map Prod.snd = [.IntegerType, .SetType K, .MapType K B, .MapType K B])
    (hr : s.ret = .MapType K B) : GraphTy G D s := by
  refine ⟨mergeG, hG, ?_⟩
  rw [hp, hr]
  -- the arguments of the types of the parameters
  have hargs : ∀ vs, List.Forall₂ (HasV D) vs [.IntegerType, .SetType K,
      .MapType K B, .MapType K B] →
      ∃ n b ks k1 v1 xs d1 k2 v2 ys d2, vs = [.IntV n, .SetV b ks,
        .MapV k1 v1 xs d1, .MapV k2 v2 ys d2] ∧ erase b = K ∧
        erase k1 = K ∧ erase k2 = K ∧ erase v2 = B ∧
        (∀ x ∈ ks, HasV D x K) ∧ FragTy D K ∧
        (KeyInf D K ∧ EqTy D K ∧ EqTy D B) ∧ FragTy D B ∧ HasV D d1 B ∧ HasV D d2 B ∧
        (∀ e ∈ xs, HasV D (entKey e) K ∧ HasV D (entVal e) B) ∧
        (∀ e ∈ ys, HasV D (entKey e) K ∧ HasV D (entVal e) B) := by
    intro vs h
    match vs, h with
    | [v0, v1, v2, v3], .cons h0 (.cons h1 (.cons h2 (.cons h3 .nil))) =>
      cases v0 <;> simp only [HasV] at h0
      cases v1 <;> simp only [HasV] at h1
      cases v2 <;> simp only [HasV] at h2
      cases v3 <;> simp only [HasV] at h3
      obtain ⟨hb1, hfA, hks⟩ := h1
      obtain ⟨hk1, -, -, hfB, hkA, hd1, hxs⟩ := h2
      obtain ⟨hk2, hv2, -, -, -, hd2, hys⟩ := h3
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, hb1, hk1, hk2, hv2, hasVall_iff.mp hks, hfA.1,
        hkA, hfB, hd1, hd2, hasEs_iff.mp hxs, hasEs_iff.mp hys⟩
  intro vs v hvs hv
  obtain ⟨n, b, ks, k1, v1, xs, d1, k2, v2, ys, d2, rfl, hb, hk1, hk2, hv2, hks, hfA, hkA, hfB, hd1,
    hd2, hxs, hys⟩ := hargs vs hvs
  simp only [mergeG, Result.Ok.injEq] at hv
  subst hv
  have hm := hasV_merge hks hd1 hxs hys
  refine ⟨⟨hk2, hv2, hfA, hfB, hkA, hd2, hasEs_iff.mpr hm⟩, fun vs' v' hvs' heq hv' => ?_⟩
  obtain ⟨n', b', ks', k1', v1', xs', d1', k2', v2', ys', d2', rfl, hb', hk1', hk2', -, hks', -, -, -,
    hd1', hd2', hxs', hys'⟩ := hargs vs' hvs'
  simp only [mergeG, Result.Ok.injEq] at hv'
  subst hv'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  obtain ⟨-, hks_eq, hx_eq, hy_eq⟩ := heq
  rw [trV_map_retag (B := B) xs d1 hk1 hfA, trV_map_retag (B := B) xs' d1' hk1' hfA] at hx_eq
  rw [trV_map_retag (B := B) ys d2 hk2 hfA, trV_map_retag (B := B) ys' d2' hk2' hfA] at hy_eq
  rw [trV_map_retag (B := B) _ d2 hk2 hfA, trV_map_retag (B := B) _ d2' hk2' hfA]
  have hm' := hasV_merge hks' hd1' hxs' hys'
  have hy2 := (trV_map_eq hD hfA hkA.1 hd2 hd2' hys hys').mp hy_eq
  refine (trV_map_eq hD hfA hkA.1 hd2 hd2' hm hm').mpr ⟨hy2.1, fun e _ => ?_⟩
  -- the value of a key of the type of the keys in the merges
  have hval : ∀ u, HasV D u K →
      trV D (getE D d2 u (takeK xs d1 ks (withoutK ks ys))) =
        trV D (getE D d2' u (takeK xs' d1' ks' (withoutK ks' ys'))) := by
    intro u hu
    rw [getE_lookK hD hkD hu (fun e he => (hm e he).1),
      getE_lookK hD hkD hu (fun e he => (hm' e he).1), lookK_merge, lookK_merge,
      ← getE_lookK hD hkD hu (fun e he => (hxs e he).1),
      ← getE_lookK hD hkD hu (fun e he => (hys e he).1),
      ← getE_lookK hD hkD hu (fun e he => (hxs' e he).1),
      ← getE_lookK hD hkD hu (fun e he => (hys' e he).1)]
    have hmem := set_mem_of_trV hD hkD hks hks' hu
      (by rwa [trV_retag ks hb hfA, trV_retag ks' hb' hfA] at hks_eq)
    by_cases hin : ∃ x ∈ ks, κ x = κ u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hin), ite_eq_left_of_eq_true _ _ (eq_true (hmem.mp hin))]
      exact map_get_of_trV hD hfA hkA.1 hd1 hd1' hxs hxs' hx_eq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hin),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hin (hmem.mpr h)))]
      exact map_get_of_trV hD hfA hkA.1 hd2 hd2' hys hys' hy_eq
  rcases List.mem_append.mp ‹e ∈ _› with he | he
  · exact hval _ (hm e he).1
  · exact hval _ (hm' e he).1

end Graph

end Inox.MergeFn
