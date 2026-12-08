/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered
import Inox.Bridge
import Inox.ClassCodes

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

/-- The values that keys of maps of primitive or wrapped values are: primitive values, and
constructions of an integer. -/
def KeyV : Value → Prop
  | .ADTV _ _ [.IntV _] => True
  | v => IsPrim v = true

/-- What the equality of the semantics compares of a key: a construction without its type
arguments. -/
def κ : Value → Value
  | .ADTV c _ [.IntV i] => .ADTV c [] [.IntV i]
  | v => v

theorem κ_prim {v : Value} (h : IsPrim v = true) : κ v = v := by
  cases v <;> simp_all [IsPrim, κ]

theorem κ_adt {c : Id} {tps : List Ty} {i : Int} : κ (.ADTV c tps [.IntV i]) = .ADTV c [] [.IntV i] :=
  rfl

theorem keyV_cases {v : Value} (h : KeyV v) :
    IsPrim v = true ∨ ∃ c tps i, v = .ADTV c tps [.IntV i] := by
  match v, h with
  | .ADTV c tps [.IntV i], _ => exact .inr ⟨c, tps, i, rfl⟩
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => exact .inl rfl
  | .TupleV _, h | .ClosureV _ _ _, h | .SetV _ _, h | .BagV _ _, h | .MapV _ _ _ _, h =>
    simp [KeyV, IsPrim] at h
  | .ADTV _ _ [], h | .ADTV _ _ (_ :: _ :: _), h => simp [KeyV, IsPrim] at h
  | .ADTV _ _ [.BoolV _], h | .ADTV _ _ [.UnitV], h | .ADTV _ _ [.CharV _], h
  | .ADTV _ _ [.RealV _ _], h | .ADTV _ _ [.StringV _], h | .ADTV _ _ [.BVV _ _ _], h
  | .ADTV _ _ [.FPV _ _ _], h | .ADTV _ _ [.RoundingModeV _], h | .ADTV _ _ [.TupleV _], h
  | .ADTV _ _ [.ClosureV _ _ _], h | .ADTV _ _ [.SetV _ _], h | .ADTV _ _ [.BagV _ _], h
  | .ADTV _ _ [.MapV _ _ _ _], h | .ADTV _ _ [.ADTV _ _ _], h => simp [KeyV, IsPrim] at h

theorem keyV_prim {v : Value} (h : IsPrim v = true) : KeyV v := by
  cases v <;> simp_all [IsPrim, KeyV]

theorem keyV_adt {c : Id} {tps : List Ty} {i : Int} : KeyV (.ADTV c tps [.IntV i]) := trivial

/-- The values of the kind `e` of the input are lowered to keys. -/
theorem keyV_of_ve {K : Id → Option Id} {C : Codes} {e : EK} (hk : e.key = true)
    {v v' : Value} (h : VE K C e v v') : KeyV v' := by
  cases e with
  | prim => obtain ⟨hp, rfl⟩ := h; exact keyV_prim hp
  | wrap c => obtain ⟨i, tps, rfl, rfl⟩ := h; exact keyV_adt
  | data s => simp [EK.key] at hk

/-- The equality of the semantics compares keys by `κ`, in a program whose sorts have no
equality of their own. -/
theorem key_eq {O : Oracle} (hO : O.Sound) {P : Program} (hne : ∀ c, sort_equality P c = none)
    {a b : Value} (ha : KeyV a) (hb : KeyV b) :
    O.value_eq P a b = .Ok (decide (κ a = κ b)) := by
  rcases keyV_cases ha with ha | ⟨c, tpa, i, rfl⟩
  · rw [hO.value_eq, κ_prim ha]
    rcases keyV_cases hb with hb | ⟨d, tpb, j, rfl⟩
    · rw [κ_prim hb]; cases a <;> simp_all [IsPrim]
    · cases a <;> simp_all [IsPrim, κ]
  · rw [hO.value_eq]
    rcases keyV_cases hb with hb | ⟨d, tpb, j, rfl⟩
    · rw [κ_prim hb]; cases b <;> simp_all [IsPrim, κ]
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
def KeysV (es : List MapEntry) : Prop := ∀ k v, MapEntry.MapEntry k v ∈ es → KeyV k

theorem keysV_cons {k v : Value} {es : List MapEntry} (h : KeysV (.MapEntry k v :: es)) :
    KeyV k ∧ KeysV es :=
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
    · simp only [ha, if_true, lookK, h, if_false]
    · simp only [ha, if_false, lookK, lookK_remove h es]

theorem lookK_without {w d : Value} (ks : List Value) :
    ∀ es, lookK w d (withoutK ks es) = if ∃ x ∈ ks, κ x = κ w then d else lookK w d es
  | [] => by simp [withoutK, lookK]
  | .MapEntry a v :: es => by
    simp only [withoutK]
    by_cases ha : ∃ x ∈ ks, κ x = κ a
    · simp only [ha, if_true, lookK_without ks es, lookK]
      by_cases haw : κ a = κ w
      · obtain ⟨x, hx, hxa⟩ := ha
        have : ∃ x ∈ ks, κ x = κ w := ⟨x, hx, hxa.trans haw⟩
        simp [this, haw]
      · simp [haw]
    · simp only [ha, if_false, lookK, lookK_without ks es]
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
      simp only [hks, this, if_true]
    · simp only [hks, if_false, lookK]
      by_cases hk : κ k = κ w
      · have : ∃ x ∈ k :: ks, κ x = κ w := ⟨k, by simp, hk⟩
        simp only [hk, this, if_true, lookK_congr hk xs]
      · have : ¬ ∃ x ∈ k :: ks, κ x = κ w := by
          intro ⟨x, hx, h⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hk h
          · exact hks ⟨x, hx, h⟩
        simp only [hk, this, if_false, lookK_remove hk]

/-- The value of a key in the merge: that in the first map where the key is in the set, else
that in the second map. -/
theorem lookK_merge (w d1 d2 : Value) (ks : List Value) (xs ys : List MapEntry) :
    lookK w d2 (takeK xs d1 ks (withoutK ks ys)) =
      if ∃ x ∈ ks, κ x = κ w then lookK w d1 xs else lookK w d2 ys := by
  rw [lookK_take, lookK_without]
  by_cases h : ∃ x ∈ ks, κ x = κ w <;> simp [h]

theorem keysV_remove {w : Value} : ∀ {es : List MapEntry}, KeysV es → KeysV (removeK w es)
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

theorem keysV_without {ks : List Value} : ∀ {es : List MapEntry}, KeysV es →
    KeysV (withoutK ks es)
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
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, KeyV k) → KeysV acc →
      KeysV (takeK xs d ks acc)
  | [], _, _, h => h
  | k :: ks, acc, hks, h => by
    simp only [takeK]
    refine keysV_take (fun x hx => hks x (by simp [hx])) ?_
    intro a b hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact hks k (by simp)
    · exact keysV_remove h a b hm

/-! ## The merge of the semantics -/

/-- The equality of the semantics compares a primitive value and a key by `κ`, in any
program. -/
theorem key_eq_prim {O : Oracle} (hO : O.Sound) {P : Program} {a b : Value}
    (ha : IsPrim a = true) (hb : KeyV b) : O.value_eq P a b = .Ok (decide (κ a = κ b)) := by
  rw [hO.value_eq, κ_prim ha]
  rcases keyV_cases hb with hb | ⟨d, tpb, j, rfl⟩
  · rw [κ_prim hb]; cases a <;> simp_all [IsPrim]
  · cases a <;> simp_all [IsPrim, κ]

/-- A list of values that the equality of the semantics compares by `κ` is of distinct values
when their values of `κ` are. -/
theorem distinct_of_eq {O : Oracle} (hO : O.Sound) {P : Program} :
    ∀ {xs : List Value}, (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq P a b = .Ok (decide (κ a = κ b))) →
      distinct_values O P xs = decide ((xs.map κ).Nodup)
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains P ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy, this]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hc xs (fun _ h => h),
      distinct_of_eq hO (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

section Sem
variable {O : Oracle} (hO : O.Sound) {P : Program} (hne : ∀ c, sort_equality P c = none)
include hO hne

theorem set_contains_eq {w : Value} (hw : KeyV w) :
    ∀ {ks : List Value}, (∀ x ∈ ks, KeyV x) →
      O.set_contains P ks w = .Ok (decide (∃ x ∈ ks, κ x = κ w))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: ks, h => by
    rw [hO.set_contains]
    simp only [key_eq hO hne (h x (by simp)) hw]
    by_cases hx : κ x = κ w
    · have : ∃ y ∈ x :: ks, κ y = κ w := ⟨x, by simp, hx⟩
      simp [hx, this]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_eq hw (fun y hy => h y (by simp [hy]))]
      simp [hx]

theorem map_get_eq {w d : Value} (hw : KeyV w) :
    ∀ {es : List MapEntry}, KeysV es → O.map_get P es w d = .Ok (lookK w d es)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    rw [hO.map_get]
    simp only [key_eq hO hne hk hw]
    by_cases hkw : κ k = κ w
    · simp [hkw, lookK]
    · simp only [hkw, decide_false, Bool.false_eq_true, dite_false, lookK, if_false]
      exact map_get_eq hw hr

theorem map_remove_eq {w : Value} (hw : KeyV w) :
    ∀ {es : List MapEntry}, KeysV es → map_remove O P es w = .Ok (removeK w es)
  | [], _ => by simp [map_remove, removeK]
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [map_remove, key_eq hO hne hk hw]
    by_cases hkw : κ k = κ w
    · simp [hkw, removeK]
    · simp only [hkw, decide_false, Bool.false_eq_true, dite_false, removeK, if_false,
        map_remove_eq hw hr]

theorem map_without_eq {ks : List Value} (hks : ∀ x ∈ ks, KeyV x) :
    ∀ {es : List MapEntry}, KeysV es → map_without O P es ks = .Ok (withoutK ks es)
  | [], _ => by simp [map_without, withoutK]
  | .MapEntry k v :: es, h => by
    obtain ⟨hk, hr⟩ := keysV_cons h
    simp only [map_without, set_contains_eq hO hne hk hks, map_without_eq hks hr, withoutK]
    by_cases hc : ∃ x ∈ ks, κ x = κ k
    · simp [hc]
    · simp [hc]

theorem map_take_eq {xs : List MapEntry} {d : Value} (hxs : KeysV xs) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ x ∈ ks, KeyV x) → KeysV acc →
      map_take O P acc ks xs d = .Ok (takeK xs d ks acc)
  | [], acc, _, _ => by simp [map_take, takeK]
  | k :: ks, acc, hks, hacc => by
    have hk := hks k (by simp)
    have hr : ∀ x ∈ ks, KeyV x := fun x hx => hks x (by simp [hx])
    simp only [map_take, map_get_eq hO hne hk hxs, map_put, map_remove_eq hO hne hk hacc, takeK]
    refine map_take_eq hxs hr ?_
    intro a b hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact hk
    · exact keysV_remove hacc a b hm

/-- The merge of the semantics, of a set and maps of keys, is the merge over `κ`. -/
theorem mergeRes_eq {A kt vt A1 B1 : Ty} {ks : List Value} {xs ys : List MapEntry} {d1 d2 : Value}
    (hks : ∀ x ∈ ks, KeyV x) (hxs : KeysV xs) (hys : KeysV ys) :
    mergeRes O P (.SetV A ks) (.MapV A1 B1 xs d1) (.MapV kt vt ys d2) =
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

/-- The call of `h` on the code of `c` and the parameters. -/
def mergeCall (h c p1 p2 p3 : Id) : Expr :=
  .FunctionInvocation h [] [.FunctionInvocation c [] [], .Variable p1, .Variable p2, .Variable p3]

/-- The body of the function that merges, of the parameters `p1`, `p2` and `p3`. -/
def mergeBody (h c p1 p2 p3 x : Id) (T : Ty) : Expr :=
  .Assume (.BoolForall [.Param x T] (.Equals (.MapApply (mergeCall h c p1 p2 p3) (.Variable x))
      (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
        (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x)))))
    (mergeCall h c p1 p2 p3)

theorem mergeCall_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {h c p1 p2 p3 : Id} {ks m1 m2 cv : Value} {gc : List Value → Result Value}
    (hf : 0 < fuel) (hGh : G h = some mergeG) (hGc : G c = some gc) (hcv : gc [] = .Ok cv)
    (h1 : lookup_var (env_vars env) p1 = .Ok ks) (h2 : lookup_var (env_vars env) p2 = .Ok m1)
    (h3 : lookup_var (env_vars env) p3 = .Ok m2) :
    feval G O P fuel env (mergeCall h c p1 p2 p3) = mergeG [cv, ks, m1, m2] := by
  have ec : fcall G O P fuel c [] (env_types env) [] = .Ok cv := by
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGc]
    exact hcv
  simp only [mergeCall, fevalA, feval_listA, ec, h1, h2, h3]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hGh]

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
def ValsV (es : List MapEntry) : Prop := ∀ k v, MapEntry.MapEntry k v ∈ es → KeyV v

theorem lookK_keyV {w d : Value} (hd : KeyV d) : ∀ {es : List MapEntry}, ValsV es →
    KeyV (lookK w d es)
  | [], _ => hd
  | .MapEntry k v :: es, h => by
    simp only [lookK]
    split
    · exact h k v (by simp)
    · exact lookK_keyV hd (fun a b hm => h a b (by simp [hm]))

theorem ves_keyV {K : Id → Option Id} {C : Codes} {e : EK} (hk : e.key = true) :
    ∀ {xs0 xs : List Value}, VEs K C e xs0 xs → ∀ x ∈ xs, KeyV x
  | [], [], _ => fun _ h => by cases h
  | _ :: _, _ :: _, ⟨hx, hr⟩ => fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact keyV_of_ve hk hx
    · exact ves_keyV hk hr y hy
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem ventries_keyV {K : Id → Option Id} {C : Codes} {kk w : EK} (hkk : kk.key = true)
    (hwk : w.key = true) : ∀ {xs0 xs : List MapEntry}, VEntries K C kk w xs0 xs →
    KeysV xs ∧ ValsV xs
  | [], [], _ => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | .MapEntry _ _ :: _, .MapEntry a b :: _, ⟨ha, hb, hr⟩ => by
    obtain ⟨h1, h2⟩ := ventries_keyV hkk hwk hr
    refine ⟨fun k v hm => ?_, fun k v hm => ?_⟩
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact keyV_of_ve hkk ha
      · exact h1 k v hm
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact keyV_of_ve hwk hb
      · exact h2 k v hm
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

/-- The type of a datatype whose constructors take an integer, without an invariant, is typed at
any fuel. -/
theorem typed_at_key_ok {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {k : Id}
    (hcs : ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType])
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (fuel : Int) (env : Env) (w : Value) :
    ∃ b, O.typed_at (.Program fns cs ss is eqs ft) fuel env w (.ADTType k []) = .Ok b := by
  rw [hO.typed_at]
  cases w
  case ADTV c tps vs =>
    simp only
    cases hl : lookup_ctor cs c with
    | Ok kc =>
      cases kc with
      | Constructor c0 s2 fs =>
      simp only
      cases hs : lookup_sort ss k with
      | Ok x =>
        obtain ⟨t', rfl⟩ := hss k x hs
        simp only
        by_cases hk : k = s2
        · subst hk
          obtain ⟨y, rfl⟩ := hcs c c0 fs hl
          rw [Inox.Typing.params_typed_one hO (Inox.Typing.typed_at_prim hO (.inl rfl))]
          simp only [Inox.Typing.and_then_ok_ok]
          exact ⟨_, rfl⟩
        · simp [hk, and_then]
      | Stuck => exact ⟨_, rfl⟩
      | OutOfFuel => exact ⟨_, rfl⟩
    | Stuck => exact ⟨_, rfl⟩
    | OutOfFuel => exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- The type of a datatype whose constructors take an integer, without an invariant, is typed at
any fuel as by the oracle. -/
theorem typed_at_key {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {k : Id}
    (hcs : ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType])
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (fuel : Int) (env : Env) (w : Value) :
    O.typed_at (.Program fns cs ss is eqs ft) fuel env w (.ADTType k []) =
      .Ok (O.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k [])) := by
  obtain ⟨b, hb⟩ := typed_at_key_ok hO hcs hss fuel env w
  rw [hb, Inox.Bridge.typed_at_sound hO hb]

/-- The values of a type of a datatype whose constructors take an integer are keys. -/
theorem keyV_of_has_type {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {k : Id}
    (hcs : ∀ c c0 ps, lookup_ctor cs c = .Ok (.Constructor c0 k ps) →
      ∃ y, ps = [.Param y .IntegerType])
    (hss : ∀ t x, lookup_sort ss t = .Ok x → ∃ t', x = .Sort t' [] none none)
    (env : Env) (w : Value)
    (h : O.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k []) = true) : KeyV w := by
  have hw : O.WF (.has_type (.Program fns cs ss is eqs ft) env w (.ADTType k [])) :=
    let ⟨_, hb⟩ := typed_at_key_ok hO hcs hss 0 env w; (Inox.Bridge.typed_at_det hO hb).wf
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
        exact trivial
      · cases h
    · cases h
  | _ => simp at h

/-- A function of the body `mergeBody` evaluates to the merge of its arguments, where the graph
answers the calls of `h` with the merge and those of `c`, and the values of the type of the
parameter of the quantifier are keys. -/
theorem merge_ok {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    (hne : ∀ c, sort_equality P c = none) {g h c p1 p2 p3 x : Id} {T : Ty}
    (hfun : Inox.Encoded.FunIn g [] [p1, p2, p3] (mergeBody h c p1 p2 p3 x T) P)
    (hGg : G g = none) (hGh : G h = some mergeG) {gc : List Value → Result Value}
    (hGc : G c = some gc) {cv : Value} (hcv : gc [] = .Ok cv)
    (hx1 : x ≠ p1) (hx2 : x ≠ p2) (hx3 : x ≠ p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h23 : p2 ≠ p3)
    (hT : ∀ env w, O.has_type P env w T = true → KeyV w)
    (hTT : ∀ fuel env w, O.typed_at P fuel env w T = .Ok (O.has_type P env w T)) :
    MergeOk G O P g := by
  intro kk w ks m1 m2 r hkk hwk hks hm1 hm2 hr fuel hf tps tenv
  obtain ⟨_, _, A, ks0, kl, rfl, hkl⟩ := hks
  obtain ⟨_, _, A1, B1, xs0, xs, d10, d1, rfl, hxs, hd1⟩ := hm1
  obtain ⟨_, _, kt, vt, ys0, ys, d20, d2, rfl, hys, hd2⟩ := hm2
  have hK := ves_keyV hkk hkl
  obtain ⟨hxk, hxv⟩ := ventries_keyV hkk hwk hxs
  obtain ⟨hyk, hyv⟩ := ventries_keyV hkk hwk hys
  rw [mergeRes_eq hO hne hK hxk hyk] at hr
  cases hr
  have hbs : bind_all [p1, p2, p3] [.SetV A kl, .MapV A1 B1 xs d1, .MapV kt vt ys d2] =
      .Ok [.Binding p1 (.SetV A kl), .Binding p2 (.MapV A1 B1 xs d1),
        .Binding p3 (.MapV kt vt ys d2)] := by
    simp [bind_all]
  rw [Inox.Lowered.fcall_fun hGg hfun (by omega) tps tenv hbs]
  -- the variables of the body and of the instances of the quantifier
  have l0 : ∀ (vars : List Binding), lookup_var (.Binding p1 (.SetV A kl) ::
      .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: vars) p1 =
      .Ok (.SetV A kl) := by intro vars; simp [lookup_var]
  have l1 : ∀ (vars : List Binding), lookup_var (.Binding p1 (.SetV A kl) ::
      .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: vars) p2 =
      .Ok (.MapV A1 B1 xs d1) := by intro vars; simp [lookup_var, Ne.symm h12]
  have l2 : ∀ (vars : List Binding), lookup_var (.Binding p1 (.SetV A kl) ::
      .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: vars) p3 =
      .Ok (.MapV kt vt ys d2) := by
    intro vars; simp [lookup_var, Ne.symm h13, Ne.symm h23]
  have hcall : ∀ (tys : List TypeBinding) (vars : List Binding),
      feval G O P (fuel - 1) (.Env tys (.Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: vars))
        (mergeCall h c p1 p2 p3) =
        .Ok (.MapV kt vt (takeK xs d1 kl (withoutK kl ys)) d2) := by
    intro tys vars
    rw [mergeCall_eval (env := .Env tys (.Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: vars))
      (by omega) hGh hGc hcv (l0 vars) (l1 vars) (l2 vars)]
    rfl
  -- each instance of the quantifier is true
  have hinst : ∀ u, O.has_type P (.Env (bind_types [] tps tenv) [.Binding p1 (.SetV A kl),
      .Binding p2 (.MapV A1 B1 xs d1), .Binding p3 (.MapV kt vt ys d2)]) u T = true →
      finstance G O P (fuel - 1) (.Env (bind_types [] tps tenv) [.Binding p1 (.SetV A kl),
        .Binding p2 (.MapV A1 B1 xs d1), .Binding p3 (.MapV kt vt ys d2)]) [.Param x T] [u]
        (.Equals (.MapApply (mergeCall h c p1 p2 p3) (.Variable x))
          (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
            (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x)))) =
        .Ok (.BoolV true) := by
    intro u hu
    have hku := hT _ u hu
    rw [Inox.Lowered.instance_one]
    have m0 : ∀ (y : Id) (v : Value), y ≠ x → lookup_var (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []) y =
        lookup_var (.Binding p1 (.SetV A kl) :: .Binding p2 (.MapV A1 B1 xs d1) ::
          .Binding p3 (.MapV kt vt ys d2) :: []) y := by
      intro y v hy; simp [lookup_var, hy]
    have ec := mergeCall_eval (G := G) (O := O) (P := P) (fuel := fuel - 1)
      (env := .Env (bind_types [] tps tenv) (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []))
      (by omega) hGh hGc hcv
      (by simp only [env_vars]; rw [m0 p1 u (Ne.symm hx1)]; exact l0 [])
      (by simp only [env_vars]; rw [m0 p2 u (Ne.symm hx2)]; exact l1 [])
      (by simp only [env_vars]; rw [m0 p3 u (Ne.symm hx3)]; exact l2 [])
    have lx : lookup_var (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []) x = .Ok u := by
      simp [lookup_var]
    have lp1 : lookup_var (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []) p1 =
        .Ok (.SetV A kl) := by rw [m0 p1 u (Ne.symm hx1)]; exact l0 []
    have lp2 : lookup_var (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []) p2 =
        .Ok (.MapV A1 B1 xs d1) := by rw [m0 p2 u (Ne.symm hx2)]; exact l1 []
    have lp3 : lookup_var (.Binding x u :: .Binding p1 (.SetV A kl) ::
        .Binding p2 (.MapV A1 B1 xs d1) :: .Binding p3 (.MapV kt vt ys d2) :: []) p3 =
        .Ok (.MapV kt vt ys d2) := by rw [m0 p3 u (Ne.symm hx3)]; exact l2 []
    have hz := keysV_take (xs := xs) (d := d1) hK (keysV_without (ks := kl) hyk)
    have g0 := map_get_eq hO hne (d := d2) hku hz
    have g1 := map_get_eq hO hne (d := d1) hku hxk
    have g2 := map_get_eq hO hne (d := d2) hku hyk
    have sc := set_contains_eq hO hne hku hK
    have hv1 := lookK_keyV (w := u) (keyV_of_ve hwk hd1) hxv
    have hv2 := lookK_keyV (w := u) (keyV_of_ve hwk hd2) hyv
    simp only [fevalA, feval_boolA, feval_setA, env_vars] at ec ⊢
    simp only [ec, mergeG, lx, lp1, lp2, lp3, set_elems, sc, g0, g1, g2, lookK_merge]
    by_cases hc : ∃ y ∈ kl, κ y = κ u
    · simp only [hc, if_true, decide_true, dite_true, key_eq hO hne hv1 hv1]
    · simp only [hc, ite_false, decide_false, Bool.false_eq_true, dite_false,
        key_eq hO hne hv2 hv2]
      simp
  -- the quantifier is true, and the body is the result of the call
  have hq : ∀ vs, O.params_have_types P (.Env (bind_types [] tps tenv)
      [.Binding p1 (.SetV A kl), .Binding p2 (.MapV A1 B1 xs d1),
        .Binding p3 (.MapV kt vt ys d2)]) vs [.Param x T] = true →
      finstance G O P (fuel - 1) (.Env (bind_types [] tps tenv) [.Binding p1 (.SetV A kl),
        .Binding p2 (.MapV A1 B1 xs d1), .Binding p3 (.MapV kt vt ys d2)]) [.Param x T] vs
        (.Equals (.MapApply (mergeCall h c p1 p2 p3) (.Variable x))
          (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
            (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x)))) =
        .Ok (.BoolV true) := by
    intro vs hvs
    obtain ⟨u, rfl, hu⟩ := (pht_single hO
      (fun w => (Inox.Bridge.typed_at_det hO (hTT 0 _ w)).wf) vs).mp hvs
    exact hinst u hu
  have hfa := feval_bool_forall_true (G := G) (O := O) (P := P) (fuel := fuel - 1)
    (env := .Env (bind_types [] tps tenv) [.Binding p1 (.SetV A kl),
        .Binding p2 (.MapV A1 B1 xs d1), .Binding p3 (.MapV kt vt ys d2)])
    (ps := [.Param x T])
    (body := .Equals (.MapApply (mergeCall h c p1 p2 p3) (.Variable x))
          (.IfExpr (.ElementOfSet (.Variable x) (.Variable p1))
            (.MapApply (.Variable p2) (.Variable x)) (.MapApply (.Variable p3) (.Variable x))))
    (by omega) (fun vs => by
      rw [ftyped_of (Inox.Typing.params_typed_one hO (hTT _ _) vs)]
      split
      · next hv => exact hq vs hv
      · rfl)
  rw [mergeBody, fevalA, feval_boolA, hfa]
  simp only [dite_true]
  exact hcall _ []

/-- The function that merges, of a function of the body `mergeBody`: `h`, `c`, the parameters,
the parameter of the quantifier and its type. -/
def mergeShape : FunDef → Option (Id × Id × Id × Id × Id × Id × Ty)
  | .FunDef _ [] [p1, p2, p3]
      (.Assume (.BoolForall [.Param x T] (.Equals (.MapApply (.FunctionInvocation h [] [
          .FunctionInvocation c [] [], .Variable q1, .Variable q2, .Variable q3]) (.Variable x1))
        (.IfExpr (.ElementOfSet (.Variable x2) (.Variable q4))
          (.MapApply (.Variable q5) (.Variable x3)) (.MapApply (.Variable q6) (.Variable x4)))))
        (.FunctionInvocation h' [] [.FunctionInvocation c' [] [], .Variable q7, .Variable q8,
          .Variable q9])) =>
    if q1 = p1 ∧ q2 = p2 ∧ q3 = p3 ∧ q4 = p1 ∧ q5 = p2 ∧ q6 = p3 ∧ q7 = p1 ∧ q8 = p2 ∧ q9 = p3 ∧
        x1 = x ∧ x2 = x ∧ x3 = x ∧ x4 = x ∧ h' = h ∧ c' = c then
      some (h, c, p1, p2, p3, x, T)
    else none
  | _ => none

theorem mergeShape_spec {f : Id} {tps : List Id} {ps : List Id} {b : Expr}
    {h c p1 p2 p3 x : Id} {T : Ty}
    (hs : mergeShape (.FunDef f tps ps b) = some (h, c, p1, p2, p3, x, T)) :
    tps = [] ∧ ps = [p1, p2, p3] ∧ b = mergeBody h c p1 p2 p3 x T := by
  unfold mergeShape at hs
  split at hs
  · rename_i heq
    simp only [FunDef.FunDef.injEq] at heq
    obtain ⟨-, rfl, rfl, rfl⟩ := heq
    split at hs
    · next he =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
      exact ⟨rfl, rfl, rfl⟩
    · cases hs
  · cases hs

/-! ## The graph of the merge, on values of the bridge -/

section Graph
open Inox.Bridge
open Eo SmtEval Smtm

/-- The values of the datatype `k` of `D` are constructions of an integer. -/
def WrapData (D : List Data) (k : Id) : Prop :=
  ∀ c d i fs, findCtor D c = some (d, i, fs) → d.name = k → ∃ f, fs = [(f, .IntegerType)]

variable {D : List Data} {k : Id}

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
  | [.BVV _ _ _], h | [.FPV _ _ _], h | [.RoundingModeV _], h | [.TupleV _], h
  | [.ClosureV _ _ _], h | [.SetV _ _], h | [.BagV _ _], h | [.MapV _ _ _ _], h
  | [.ADTV _ _ _], h => simp [HasVs, HasV] at h

theorem keyV_of_hasV (hw : WrapData D k) {v : Value} (h : HasV D v (.ADTType k [])) :
    KeyV v ∧ κ v = v := by
  obtain ⟨c, i, rfl, -⟩ := hasV_key hw h
  exact ⟨trivial, rfl⟩

theorem trV_key_iff (hD : DataOk D) (hw : WrapData D k) {a b : Value}
    (ha : HasV D a (.ADTType k [])) (hb : HasV D b (.ADTType k [])) :
    trV D a = trV D b ↔ κ a = κ b := by
  obtain ⟨c, i, rfl, d, j, fs, hc, hl⟩ := hasV_key hw ha
  obtain ⟨c', i', rfl, d', j', fs', hc', hl'⟩ := hasV_key hw hb
  rw [trV_adt_eq hD hc hc' (by simp [hl]) (by simp [hl'])]
  simp only [κ, List.map_cons, List.map_nil, List.cons.injEq, and_true, trV,
    Value.ADTV.injEq, Value.IntV.injEq, true_and]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, by cases h; rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem getE_lookK (hD : DataOk D) (hw : WrapData D k) {w d : Value}
    (hk : HasV D w (.ADTType k [])) : ∀ {es : List MapEntry},
    (∀ e ∈ es, HasV D (entKey e) (.ADTType k [])) → getE D d w es = lookK w d es
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    simp only [getE, lookK, entKey, entVal]
    rw [getE_lookK hD hw hk (fun e he => h e (.tail _ he))]
    have := trV_key_iff hD hw (h _ (.head _)) hk
    simp only [entKey] at this
    by_cases hab : κ a = κ w
    · simp [hab, this.mpr hab]
    · have hn : ¬ trV D a = trV D w := fun h => hab (this.mp h)
      simp [hab, hn]

theorem mem_removeK {w : Value} {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ removeK w es → e ∈ es
  | [], h => h
  | .MapEntry a b :: es, h => by
    simp only [removeK] at h
    split at h
    · exact .tail _ h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_removeK h)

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
theorem set_mem_of_trV (hD : DataOk D) (hw : WrapData D k) {ks ks' : List Value} {u : Value}
    (hks : ∀ x ∈ ks, HasV D x (.ADTType k [])) (hks' : ∀ x ∈ ks', HasV D x (.ADTType k []))
    (hu : HasV D u (.ADTType k []))
    (h : trV D (.SetV (.ADTType k []) ks) = trV D (.SetV (.ADTType k []) ks')) :
    (∃ x ∈ ks, κ x = κ u) ↔ (∃ x ∈ ks', κ x = κ u) := by
  have hc : ∀ (l : List Value), (∀ x ∈ l, HasV D x (.ADTType k [])) →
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
    obtain ⟨y, hy, hyu⟩ := hl.mp ⟨x, hx, (trV_key_iff hD hw (hks x hx) hu).mpr hxu⟩
    exact ⟨y, hy, (trV_key_iff hD hw (hks' y hy) hu).mp hyu⟩
  · rintro ⟨x, hx, hxu⟩
    obtain ⟨y, hy, hyu⟩ := hl.mpr ⟨x, hx, (trV_key_iff hD hw (hks' x hx) hu).mpr hxu⟩
    exact ⟨y, hy, (trV_key_iff hD hw (hks y hy) hu).mp hyu⟩

/-- The value of a key in a map of the bridge depends only on the SMT value of the map. -/
theorem map_get_of_trV (hD : DataOk D) {xs xs' : List MapEntry} {d d' u : Value} {A B : Ty}
    (hkA : KeyInf D A) (hd : HasV D d B) (hd' : HasV D d' B)
    (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (hxs' : ∀ e ∈ xs', HasV D (entKey e) A ∧ HasV D (entVal e) B)
    (h : trV D (.MapV A B xs d) = trV D (.MapV A B xs' d')) :
    trV D (getE D d u xs) = trV D (getE D d' u xs') := by
  rw [← trV_select hD hkA hd hxs u, ← trV_select hD hkA hd' hxs' u, h]

/-- The graph that answers the calls of a function of a code, a set and two maps of keys of the
datatype `k` with the merge answers them with values of its type, the same SMT value for
arguments with the same SMT values. -/
theorem mergeG_ty (hD : DataOk D) (hw : WrapData D k) {G : Graph} {s : Sig} {B : Ty}
    (hG : G s.name = some mergeG)
    (hp : s.params.map Prod.snd = [.IntegerType, .SetType (.ADTType k []),
      .MapType (.ADTType k []) B, .MapType (.ADTType k []) B])
    (hr : s.ret = .MapType (.ADTType k []) B) : GraphTy G D s := by
  refine ⟨mergeG, hG, ?_⟩
  rw [hp, hr]
  -- the arguments of the types of the parameters
  have hargs : ∀ vs, List.Forall₂ (HasV D) vs [.IntegerType, .SetType (.ADTType k []),
      .MapType (.ADTType k []) B, .MapType (.ADTType k []) B] →
      ∃ n ks xs d1 ys d2, vs = [.IntV n, .SetV (.ADTType k []) ks,
        .MapV (.ADTType k []) B xs d1, .MapV (.ADTType k []) B ys d2] ∧
        (∀ x ∈ ks, HasV D x (.ADTType k [])) ∧ FragTy D (.ADTType k []) ∧
        (KeyInf D (.ADTType k []) ∧ EqTy D (.ADTType k []) ∧ EqTy D B) ∧ FragTy D B ∧ HasV D d1 B ∧ HasV D d2 B ∧
        (∀ e ∈ xs, HasV D (entKey e) (.ADTType k []) ∧ HasV D (entVal e) B) ∧
        (∀ e ∈ ys, HasV D (entKey e) (.ADTType k []) ∧ HasV D (entVal e) B) := by
    intro vs h
    match vs, h with
    | [v0, v1, v2, v3], .cons h0 (.cons h1 (.cons h2 (.cons h3 .nil))) =>
      cases v0 <;> simp only [HasV] at h0
      cases v1 <;> simp only [HasV] at h1
      cases v2 <;> simp only [HasV] at h2
      cases v3 <;> simp only [HasV] at h3
      obtain ⟨rfl, hfA, hks⟩ := h1
      obtain ⟨rfl, rfl, -, hfB, hkA, hd1, hxs⟩ := h2
      obtain ⟨rfl, rfl, -, -, -, hd2, hys⟩ := h3
      exact ⟨_, _, _, _, _, _, rfl, hasVall_iff.mp hks, hfA.1, hkA, hfB, hd1, hd2,
        hasEs_iff.mp hxs, hasEs_iff.mp hys⟩
  intro vs v hvs hv
  obtain ⟨n, ks, xs, d1, ys, d2, rfl, hks, hfA, hkA, hfB, hd1, hd2, hxs, hys⟩ := hargs vs hvs
  simp only [mergeG, Result.Ok.injEq] at hv
  subst hv
  have hm := hasV_merge hks hd1 hxs hys
  refine ⟨⟨rfl, rfl, hfA, hfB, hkA, hd2, hasEs_iff.mpr hm⟩, fun vs' v' hvs' heq hv' => ?_⟩
  obtain ⟨n', ks', xs', d1', ys', d2', rfl, hks', -, -, -, hd1', hd2', hxs', hys'⟩ :=
    hargs vs' hvs'
  simp only [mergeG, Result.Ok.injEq] at hv'
  subst hv'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  obtain ⟨-, hks_eq, hx_eq, hy_eq⟩ := heq
  have hm' := hasV_merge hks' hd1' hxs' hys'
  have hy2 := (trV_map_eq hD hkA.1 hd2 hd2' hys hys').mp hy_eq
  refine (trV_map_eq hD hkA.1 hd2 hd2' hm hm').mpr ⟨hy2.1, fun e _ => ?_⟩
  -- the value of a key of the type of the keys in the merges
  have hval : ∀ u, HasV D u (.ADTType k []) →
      trV D (getE D d2 u (takeK xs d1 ks (withoutK ks ys))) =
        trV D (getE D d2' u (takeK xs' d1' ks' (withoutK ks' ys'))) := by
    intro u hu
    rw [getE_lookK hD hw hu (fun e he => (hm e he).1),
      getE_lookK hD hw hu (fun e he => (hm' e he).1), lookK_merge, lookK_merge,
      ← getE_lookK hD hw hu (fun e he => (hxs e he).1),
      ← getE_lookK hD hw hu (fun e he => (hys e he).1),
      ← getE_lookK hD hw hu (fun e he => (hxs' e he).1),
      ← getE_lookK hD hw hu (fun e he => (hys' e he).1)]
    have hmem := set_mem_of_trV hD hw hks hks' hu hks_eq
    by_cases hin : ∃ x ∈ ks, κ x = κ u
    · rw [ite_cond_eq_true _ _ (eq_true hin), ite_cond_eq_true _ _ (eq_true (hmem.mp hin))]
      exact map_get_of_trV hD hkA.1 hd1 hd1' hxs hxs' hx_eq
    · rw [ite_cond_eq_false _ _ (eq_false hin),
        ite_cond_eq_false _ _ (eq_false (fun h => hin (hmem.mpr h)))]
      exact map_get_of_trV hD hkA.1 hd2 hd2' hys hys' hy_eq
  rcases List.mem_append.mp ‹e ∈ _› with he | he
  · exact hval _ (hm e he).1
  · exact hval _ (hm' e he).1

end Graph

end Inox.MergeFn
