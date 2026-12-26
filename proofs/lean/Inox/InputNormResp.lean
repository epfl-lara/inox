/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNorm
public import Inox.Mono
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.Mono

@[expose] public section

/-!
# A sound oracle compares values up to the rewriting of their expressions

A sound oracle (`Oracle.SoundRest`) compares values by their data alone: closures and
propositions in value position are `Stuck` there, so the expressions that values hold never
decide a comparison. The one place where a comparison runs code is the equality of a sort,
which calls a function of the program, and `normP f` rewrites its body. So the comparisons
respond to the rewriting (`NormResp`) where those calls do (`EqCallsNorm`): what the source
answers, the rewritten program answers on the rewritten values (`normResp_of_sound`), and
without equalities of sorts there is nothing to ask (`normResp_of_noSortEq`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.Bridge

/-- What `r` answers, `r'` answers too. -/
def Keeps {α : Type} (r r' : Result α) : Prop := ∀ x, r = .Ok x → r' = .Ok x

section
variable (f : Expr → Expr) (O : Oracle) (P : Program) (n : Int)

/-- The calls of the equalities of sorts at the fuel `n` answer the same in the rewritten
program on the rewritten values. -/
def EqCallsNorm : Prop :=
  ∀ c g, sort_equality P c = some g → ∀ tps x y b,
    call O P false n g tps [] [x, y] = .Ok (.BoolV b) →
    call O (normP f P) false n g tps [] [normV f x, normV f y] = .Ok (.BoolV b)

/-- `value_eq` at the fuel `n` of `a` and `b` answers the same up to the rewriting. -/
def VeNorm (a b : Value) : Prop :=
  Keeps (O.value_eq P n a b) (O.value_eq (normP f P) n (normV f a) (normV f b))
end

variable {f : Expr → Expr} {O : Oracle} {P : Program} {n : Int}

theorem sort_equality_normP (c : Id) : sort_equality (normP f P) c = sort_equality P c := by
  cases P; rfl

theorem n_values_eq (hO : O.SoundRest) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeNorm f O P n x y) →
    Keeps (O.values_eq P n xs ys) (O.values_eq (normP f P) n (normVs f xs) (normVs f ys))
  | [], [], _ => by
    intro r h; rw [hO.values_eq] at h ⊢; simp only [normVs]; exact h
  | [], _ :: _, _ => by
    intro r h; rw [hO.values_eq] at h ⊢; simp only [normVs]; exact h
  | _ :: _, [], _ => by
    intro r h; rw [hO.values_eq] at h ⊢; simp only [normVs]; exact h
  | x :: xr, y :: yr, h0 => by
    intro r h
    rw [hO.values_eq] at h ⊢
    simp only [normVs]
    rcases hv : O.value_eq P n x y with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x List.mem_cons_self y List.mem_cons_self s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact n_values_eq hO (fun a ha b hb =>
        h0 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem n_set_contains (hO : O.SoundRest) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, VeNorm f O P n x v) →
    Keeps (O.set_contains P n xs v) (O.set_contains (normP f P) n (normVs f xs) (normV f v))
  | [], _ => by
    intro r h; rw [hO.set_contains] at h ⊢; simp only [normVs]; exact h
  | x :: rest, h0 => by
    intro r h
    rw [hO.set_contains] at h ⊢
    simp only [normVs]
    rcases hv : O.value_eq P n x v with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x List.mem_cons_self s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact h
    · rename_i hs
      simp only [hs]
      exact n_set_contains hO (fun a ha => h0 a (List.mem_cons_of_mem _ ha)) r h

theorem n_subset (hO : O.SoundRest) {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeNorm f O P n y x) →
    Keeps (O.subset P n xs ys) (O.subset (normP f P) n (normVs f xs) (normVs f ys))
  | [], _ => by
    intro r h; rw [hO.subset] at h ⊢; simp only [normVs]; exact h
  | x :: rest, h0 => by
    intro r h
    rw [hO.subset] at h ⊢
    simp only [normVs]
    rcases hv : O.set_contains P n ys x with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [n_set_contains hO (fun y hy => h0 x List.mem_cons_self y hy) s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact n_subset hO (fun a ha => h0 a (List.mem_cons_of_mem _ ha)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem n_bag_get (hO : O.SoundRest) {v : Value} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeNorm f O P n x v) →
    Keeps (O.bag_get P n xs v) (O.bag_get (normP f P) n (normBag f xs) (normV f v))
  | [], _ => by
    intro r h; rw [hO.bag_get] at h ⊢; simp only [normBag]; exact h
  | .BagEntry x k :: rest, h0 => by
    intro r h
    rw [hO.bag_get] at h ⊢
    simp only [normBag]
    rcases hv : O.value_eq P n x v with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x k List.mem_cons_self s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact h
    · rename_i hs
      simp only [hs]
      exact n_bag_get hO (fun a j ha => h0 a j (List.mem_cons_of_mem _ ha)) r h

theorem n_sub_bag (hO : O.SoundRest) {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys → VeNorm f O P n y x) →
    Keeps (O.sub_bag P n xs ys) (O.sub_bag (normP f P) n (normBag f xs) (normBag f ys))
  | [], _ => by
    intro r h; rw [hO.sub_bag] at h ⊢; simp only [normBag]; exact h
  | .BagEntry x k :: rest, h0 => by
    intro r h
    rw [hO.sub_bag] at h ⊢
    simp only [normBag]
    rcases hv : O.bag_get P n ys x with m | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [n_bag_get hO (fun y j hy => h0 x k List.mem_cons_self y j hy) m hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact n_sub_bag hO (fun a i ha => h0 a i (List.mem_cons_of_mem _ ha)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem n_map_get (hO : O.SoundRest) {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeNorm f O P n x k) → ∀ r,
    O.map_get P n xs k d = .Ok r →
    O.map_get (normP f P) n (normMap f xs) (normV f k) (normV f d) = .Ok (normV f r)
  | [], _, r, h => by
    rw [hO.map_get] at h ⊢; simp only [normMap]; cases h; rfl
  | .MapEntry x v :: rest, h0, r, h => by
    rw [hO.map_get] at h ⊢
    simp only [normMap]
    rcases hv : O.value_eq P n x k with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x v List.mem_cons_self s hv]
    split at h
    · rename_i hs
      simp only [hs]
      cases h; rfl
    · rename_i hs
      simp only [hs]
      exact n_map_get hO (fun a w ha => h0 a w (List.mem_cons_of_mem _ ha)) r h

theorem n_same_entries (hO : O.SoundRest) {ks0 xs ys : List MapEntry} {d e : Value}
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs →
      VeNorm f O P n x k)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ ys →
      VeNorm f O P n x k)
    (hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeNorm f O P n a b) : ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ ks0) →
    Keeps (O.same_entries P n ks xs d ys e)
      (O.same_entries (normP f P) n (normMap f ks) (normMap f xs) (normV f d) (normMap f ys)
        (normV f e))
  | [], _ => by
    intro r h; rw [hO.same_entries] at h ⊢; simp only [normMap]; exact h
  | .MapEntry k w :: rest, hk => by
    intro r h
    rw [hO.same_entries] at h ⊢
    simp only [normMap]
    have hk0 := hk k w List.mem_cons_self
    rcases ha : O.map_get P n xs k d with a | _ | _ <;> simp only [ha] at h <;> try cases h
    rw [n_map_get (d := d) hO (hx k w hk0) a ha]
    dsimp only
    rcases hb : O.map_get P n ys k e with b | _ | _ <;> simp only [hb] at h <;> try cases h
    rw [n_map_get (d := e) hO (hy k w hk0) b hb]
    dsimp only
    rcases hs : O.value_eq P n a b with s | _ | _ <;> simp only [hs] at h <;> try cases h
    rw [hv a b (map_get_val hO ha) (map_get_val hO hb) s hs]
    dsimp only
    rcases ho : O.same_entries P n rest xs d ys e with t | _ | _ <;> simp only [ho] at h <;>
      cases h
    rw [n_same_entries hO hx hy hv (fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h')) t ho]

theorem n_distinct_keys (hO : O.SoundRest) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ k w, MapEntry.MapEntry k w ∈ es → ∀ x, (x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) →
      VeNorm f O P n x k) →
    Keeps (distinct_keys O P n acc es) (distinct_keys O (normP f P) n (normVs f acc) (normMap f es))
  | [], _, _ => by intro r h; simp only [distinct_keys, normMap] at h ⊢; exact h
  | .MapEntry k w :: rest, acc, h0 => by
    intro r h
    simp only [distinct_keys, normMap] at h ⊢
    rcases h1 : O.set_contains P n acc k with s | _ | _ <;> simp only [h1] at h <;> try cases h
    rw [n_set_contains hO (fun x hx => h0 k w List.mem_cons_self x (.inl hx)) s h1]
    dsimp only
    split at h
    · rename_i hs
      simp only [hs, dite_true]
      exact n_distinct_keys hO (fun k' w' hk' x hx =>
        h0 k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_tail hx)) r h
    · rename_i hs
      simp only [hs]
      rcases h2 : distinct_keys O P n (k :: acc) rest with m | _ | _ <;> simp only [h2] at h <;>
        cases h
      have := n_distinct_keys hO (acc := k :: acc) (fun k' w' hk' x hx =>
        h0 k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_step hx)) m h2
      simp only [normVs] at this
      simp only [this, Bool.false_eq_true, ↓reduceDIte]

theorem map_keys_normMap : ∀ xs : List MapEntry, map_keys (normMap f xs) = normVs f (map_keys xs)
  | [] => rfl
  | .MapEntry _ _ :: rest => by simp only [normMap, map_keys, normVs, map_keys_normMap rest]

theorem append_entries_normMap : ∀ xs ys : List MapEntry,
    append_entries (normMap f xs) (normMap f ys) = normMap f (append_entries xs ys)
  | [], _ => rfl
  | .MapEntry _ _ :: rest, ys => by
    simp only [normMap, append_entries, append_entries_normMap rest ys]

/-- Whether the keys of two maps cover their type is kept by the rewriting. -/
theorem n_keys_cover (hO : O.SoundRest) {t : Ty} {xs ys : List MapEntry}
    (h0 : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → ∀ x w',
      MapEntry.MapEntry x w' ∈ append_entries xs ys → VeNorm f O P n x k) :
    Keeps (keys_cover O P n t xs ys) (keys_cover O (normP f P) n t (normMap f xs) (normMap f ys)) := by
  intro r h
  cases P with
  | Program fs cs ss is eq ft =>
  simp only [keys_cover, normP] at h ⊢
  split at h
  · simp_all
  · rcases h1 : distinct_keys O (.Program fs cs ss is eq ft) n [] (append_entries xs ys) with m | _ | _ <;>
      simp only [h1] at h <;> try cases h
    have := n_distinct_keys (f := f) hO (acc := []) (fun k w hk x hx => by
      rcases hx with hx | ⟨w', hw⟩
      · cases hx
      · exact h0 k w hk x w' hw) m h1
    simp only [normP, normVs] at this
    rw [append_entries_normMap, this]
    exact h

/-- The equality of values answers the same up to the rewriting, where the calls of the
equalities of sorts do. -/
theorem n_value_eq (hO : O.SoundRest) (hcall : EqCallsNorm f O P n) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → VeNorm f O P n a b
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := n_value_eq hO hcall N
    intro r h
    rw [hO.value_eq] at h ⊢
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        simp only [normV] at h ⊢
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        exact n_values_eq hO (fun x hx y hy =>
          ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)) r h
      | _ => cases h
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        simp only [normV]
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        have h1 : ∀ x ∈ xs, ∀ y ∈ ys, VeNorm f O P n y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        have h2 : ∀ x ∈ ys, ∀ y ∈ xs, VeNorm f O P n y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        rcases hv : O.subset P n xs ys with s | _ | _ <;> simp only [hv] at h <;> try cases h
        rw [n_subset hO h1 s hv]
        dsimp only
        split at h
        · rename_i hb
          simp only [hb]
          exact n_subset hO h2 r h
        · rename_i hb
          simp only [hb]
          exact h
      | _ => cases h
    | BagV A xs =>
      cases b with
      | BagV B ys =>
        simp only [normV]
        simp only [Value.BagV.sizeOf_spec] at hs hs'
        have hk : ∀ {zs : List BagEntry} {x : Value} {k : Int}, BagEntry.BagEntry x k ∈ zs →
            sizeOf x < sizeOf zs := by
          intro zs x k h
          have := sizeOf_mem_lt h
          simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
        rcases hv : O.sub_bag P n xs ys with s | _ | _ <;> simp only [hv] at h <;> try cases h
        rw [n_sub_bag hO (fun x k hx y j hy =>
          ih y x (by have := hk hy; omega) (by have := hk hx; omega)) s hv]
        dsimp only
        split at h
        · rename_i hb
          simp only [hb]
          exact n_sub_bag hO (fun x k hx y j hy =>
            ih y x (by have := hk hy; omega) (by have := hk hx; omega)) r h
        · rename_i hb
          simp only [hb]
          exact h
      | _ => cases h
    | MapV A B xs d =>
      cases b with
      | MapV C D ys e =>
        simp only [normV]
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
        have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeNorm f O P n a b :=
          fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
        have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
            (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
            ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
            VeNorm f O P n x k :=
          fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
        have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
          fun k w h => by have := hkey h; omega
        have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
          fun k w h => by have := hkey h; omega
        rcases hde : O.value_eq P n d e with s | _ | _ <;> simp only [hde] at h <;> try cases h
        rw [ih d e (by omega) (by omega) s hde]
        dsimp only
        split at h
        · rename_i hb
          simp only [hb]
          rcases h1 : O.same_entries P n xs xs d ys e with t | _ | _ <;> simp only [h1] at h <;>
            try cases h
          rw [n_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) (fun _ _ h => h) t h1]
          dsimp only
          split at h
          · rename_i ht
            simp only [ht]
            exact n_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) (fun _ _ h => h) r h
          · rename_i ht
            simp only [ht]
            exact h
        · rename_i hb
          simp only [hb]
          rcases h2 : keys_cover O P n A xs ys with c | _ | _ <;> simp only [h2] at h <;> try cases h
          have hae : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → sizeOf k < N :=
            fun k w h => by
              rcases mem_append_entries.mp h with h | h
              · exact hxs k w h
              · exact hys k w h
          rw [n_keys_cover hO (hk hae hae) c h2]
          dsimp only
          split at h
          · rename_i hc
            simp only [hc]
            rcases h1 : O.same_entries P n xs xs d ys e with t | _ | _ <;> simp only [h1] at h <;>
              try cases h
            rw [n_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) (fun _ _ h => h) t h1]
            dsimp only
            split at h
            · rename_i ht
              simp only [ht]
              exact n_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) (fun _ _ h => h) r h
            · rename_i ht
              simp only [ht]
              exact h
          · rename_i hc
            simp only [hc]
            exact h
      | _ => cases h
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        simp only [normV, sort_equality_normP]
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        rcases he : sort_equality P c with _ | g <;> simp only [he] at h ⊢
        · split at h
          · rename_i hcd
            simp only [hcd]
            exact n_values_eq hO (fun x hx y hy =>
              ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)) r h
          · rename_i hcd
            simp only [hcd]
            exact h
        · split at h
          · rename_i x
            split at h
            · rename_i y
              simp only [normVs]
              rcases hc : call O P false n g tps [] [x, y] with w | _ | _ <;>
                simp only [hc] at h <;> try cases h
              split at h
              · rename_i bb
                rw [hcall c g he tps x y bb hc]
                exact h
              · cases h
            · cases h
          · cases h
      | _ => cases h
    | ClosureV _ _ _ => cases h
    | PropV _ _ => cases h
    | _ => cases b <;> exact h

theorem eqCallsNorm_of_none (hEq : ∀ c, sort_equality P c = none) : EqCallsNorm f O P n :=
  fun c _ h => by rw [hEq c] at h; cases h

/-- A sound oracle compares the rewritten values in the rewritten program as it compares the
values, where the calls of the equalities of sorts answer the same there. -/
theorem normResp_of_sound (hO : O.SoundRest) (hcall : ∀ n, EqCallsNorm f O P n) :
    NormResp f O P where
  value_eq fuel a b r h :=
    n_value_eq hO (hcall fuel) (sizeOf a + sizeOf b + 1) a b (by omega) (by omega) r h
  set_contains fuel xs a r h :=
    n_set_contains hO (fun x _ => n_value_eq hO (hcall fuel) (sizeOf x + sizeOf a + 1) x a
      (by omega) (by omega)) r h
  subset fuel xs ys r h :=
    n_subset hO (fun x _ y _ => n_value_eq hO (hcall fuel) (sizeOf y + sizeOf x + 1) y x
      (by omega) (by omega)) r h
  bag_get fuel es a r h :=
    n_bag_get hO (fun x _ _ => n_value_eq hO (hcall fuel) (sizeOf x + sizeOf a + 1) x a
      (by omega) (by omega)) r h
  map_get fuel es k d r h :=
    n_map_get hO (fun x _ _ => n_value_eq hO (hcall fuel) (sizeOf x + sizeOf k + 1) x k
      (by omega) (by omega)) r h

/-- A sound oracle compares the rewritten values in the rewritten program as it compares the
values where the program gives no sort an equality of its own. -/
theorem normResp_of_noEq (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) :
    NormResp f O P :=
  normResp_of_sound hO fun _ => eqCallsNorm_of_none hEq

end Inox.InputNorm
