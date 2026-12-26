/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelSim
public import Inox.InputNormResp
public import Inox.Mono
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputNormResp
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.Mono

@[expose] public section

/-!
# A sound oracle compares related values alike

A sound oracle (`Oracle.SoundRest`) compares values by their data alone: closures and
propositions in value position are `Stuck` there, so the expressions that values hold never
decide a comparison, and values related by `RV R`, which have the same data, compare alike. The
one place where a comparison runs code is the equality of a sort, which calls a function of the
program. So in a related program (`ProgR`), whose sorts are those of `P`, the comparisons respond
to the relation (`RespR`) where those calls do (`EqCallsR`): what `P` answers about values, `P'`
answers about related values (`respR_of_sound`), and without equalities of sorts there is nothing
to ask (`respR_of_noEq`). This is `normResp_of_sound` for any relation `R` and any `P'`.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.Bridge

section
variable (R : Expr → Expr → Prop) (O : Oracle) (P P' : Program) (n : Int)

/-- The calls of the equalities of sorts at the fuel `n` answer the same in `P'` on related
arguments. -/
def EqCallsR : Prop :=
  ∀ c g, sort_equality P c = some g → ∀ tps x x' y y' b, RV R x x' → RV R y y' →
    call O P false n g tps [] [x, y] = .Ok (.BoolV b) →
    call O P' false n g tps [] [x', y'] = .Ok (.BoolV b)

/-- `value_eq` at the fuel `n` of `a` and `b` answers the same of all the values related to
them. -/
def VeR (a b : Value) : Prop :=
  ∀ a' b', RV R a a' → RV R b b' → Keeps (O.value_eq P n a b) (O.value_eq P' n a' b')
end

variable {R : Expr → Expr → Prop} {O : Oracle} {P P' : Program} {n : Int}

/-- Related programs give the sorts the same equalities. -/
theorem sort_equality_progR (hP : ProgR R P P') (c : Id) :
    sort_equality P' c = sort_equality P c := by
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
    obtain ⟨-, h2, h3, -⟩ := hP
    subst h2 h3
    rfl

theorem r_values_eq (hO : O.SoundRest) : ∀ {xs xs' ys ys' : List Value}, RVs R xs xs' →
    RVs R ys ys' → (∀ x ∈ xs, ∀ y ∈ ys, VeR R O P P' n x y) →
    Keeps (O.values_eq P n xs ys) (O.values_eq P' n xs' ys')
  | _, _, _, _, .nil, .nil, _ => by
    intro r h; rw [hO.values_eq] at h ⊢; exact h
  | _, _, _, _, .nil, .cons _ _, _ => by
    intro r h; rw [hO.values_eq] at h ⊢; exact h
  | _, _, _, _, .cons _ _, .nil, _ => by
    intro r h; rw [hO.values_eq] at h ⊢; exact h
  | x :: _, _, y :: _, _, .cons hx hxs, .cons hy hys, h0 => by
    intro r h
    rw [hO.values_eq] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.value_eq P n x y with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x List.mem_cons_self y List.mem_cons_self _ _ hx hy s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact r_values_eq hO hxs hys (fun a ha b hb =>
        h0 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem r_set_contains (hO : O.SoundRest) {v v' : Value} (hv0 : RV R v v') :
    ∀ {xs xs' : List Value}, RVs R xs xs' → (∀ x ∈ xs, VeR R O P P' n x v) →
    Keeps (O.set_contains P n xs v) (O.set_contains P' n xs' v')
  | _, _, .nil, _ => by
    intro r h; rw [hO.set_contains] at h ⊢; exact h
  | x :: _, _, .cons hx hxs, h0 => by
    intro r h
    rw [hO.set_contains] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.value_eq P n x v with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x List.mem_cons_self _ _ hx hv0 s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact h
    · rename_i hs
      simp only [hs]
      exact r_set_contains hO hv0 hxs (fun a ha => h0 a (List.mem_cons_of_mem _ ha)) r h

theorem r_subset (hO : O.SoundRest) {ys ys' : List Value} (hys : RVs R ys ys') :
    ∀ {xs xs' : List Value}, RVs R xs xs' → (∀ x ∈ xs, ∀ y ∈ ys, VeR R O P P' n y x) →
    Keeps (O.subset P n xs ys) (O.subset P' n xs' ys')
  | _, _, .nil, _ => by
    intro r h; rw [hO.subset] at h ⊢; exact h
  | x :: _, _, .cons hx hxs, h0 => by
    intro r h
    rw [hO.subset] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.set_contains P n ys x with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [r_set_contains hO hx hys (fun y hy => h0 x List.mem_cons_self y hy) s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact r_subset hO hys hxs (fun a ha => h0 a (List.mem_cons_of_mem _ ha)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem r_bag_get (hO : O.SoundRest) {v v' : Value} (hv0 : RV R v v') :
    ∀ {xs xs' : List BagEntry}, RBag R xs xs' →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeR R O P P' n x v) →
    Keeps (O.bag_get P n xs v) (O.bag_get P' n xs' v')
  | _, _, .nil, _ => by
    intro r h; rw [hO.bag_get] at h ⊢; exact h
  | .BagEntry x k :: _, _, .cons hx hxs, h0 => by
    intro r h
    rw [hO.bag_get] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.value_eq P n x v with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x k List.mem_cons_self _ _ hx hv0 s hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact h
    · rename_i hs
      simp only [hs]
      exact r_bag_get hO hv0 hxs (fun a j ha => h0 a j (List.mem_cons_of_mem _ ha)) r h

theorem r_sub_bag (hO : O.SoundRest) {ys ys' : List BagEntry} (hys : RBag R ys ys') :
    ∀ {xs xs' : List BagEntry}, RBag R xs xs' →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys →
      VeR R O P P' n y x) →
    Keeps (O.sub_bag P n xs ys) (O.sub_bag P' n xs' ys')
  | _, _, .nil, _ => by
    intro r h; rw [hO.sub_bag] at h ⊢; exact h
  | .BagEntry x k :: _, _, .cons hx hxs, h0 => by
    intro r h
    rw [hO.sub_bag] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.bag_get P n ys x with m | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [r_bag_get hO hx hys (fun y j hy => h0 x k List.mem_cons_self y j hy) m hv]
    split at h
    · rename_i hs
      simp only [hs]
      exact r_sub_bag hO hys hxs (fun a i ha => h0 a i (List.mem_cons_of_mem _ ha)) r h
    · rename_i hs
      simp only [hs]
      exact h

theorem r_map_get (hO : O.SoundRest) {k k' d d' : Value} (hk0 : RV R k k') (hd0 : RV R d d') :
    ∀ {xs xs' : List MapEntry}, RMap R xs xs' →
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeR R O P P' n x k) → ∀ r,
    O.map_get P n xs k d = .Ok r → ∃ r', O.map_get P' n xs' k' d' = .Ok r' ∧ RV R r r'
  | _, _, .nil, _, r, h => by
    rw [hO.map_get] at h ⊢; cases h; exact ⟨_, rfl, hd0⟩
  | .MapEntry x v :: _, _, .cons hx hw hxs, h0, r, h => by
    rw [hO.map_get] at h ⊢
    dsimp only at h ⊢
    rcases hv : O.value_eq P n x k with s | _ | _ <;> simp only [hv] at h <;> try cases h
    rw [h0 x v List.mem_cons_self _ _ hx hk0 s hv]
    split at h
    · rename_i hs
      simp only [hs]
      cases h; exact ⟨_, rfl, hw⟩
    · rename_i hs
      simp only [hs]
      exact r_map_get hO hk0 hd0 hxs (fun a w ha => h0 a w (List.mem_cons_of_mem _ ha)) r h

theorem r_same_entries (hO : O.SoundRest) {ks0 xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hxs : RMap R xs xs') (hys : RMap R ys ys') (hd : RV R d d') (he : RV R e e')
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs →
      VeR R O P P' n x k)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ ys →
      VeR R O P P' n x k)
    (hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeR R O P P' n a b) :
    ∀ {ks ks' : List MapEntry}, RMap R ks ks' →
    (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ ks0) →
    Keeps (O.same_entries P n ks xs d ys e) (O.same_entries P' n ks' xs' d' ys' e')
  | _, _, .nil, _ => by
    intro r h; rw [hO.same_entries] at h ⊢; exact h
  | .MapEntry k w :: rest, _, .cons hk1 _ hks, hk => by
    intro r h
    rw [hO.same_entries] at h ⊢
    dsimp only at h ⊢
    have hk0 := hk k w List.mem_cons_self
    rcases ha : O.map_get P n xs k d with a | _ | _ <;> simp only [ha] at h <;> try cases h
    obtain ⟨a', ha', ra⟩ := r_map_get hO hk1 hd hxs (hx k w hk0) a ha
    rw [ha']
    dsimp only
    rcases hb : O.map_get P n ys k e with b | _ | _ <;> simp only [hb] at h <;> try cases h
    obtain ⟨b', hb', rb⟩ := r_map_get hO hk1 he hys (hy k w hk0) b hb
    rw [hb']
    dsimp only
    rcases hs : O.value_eq P n a b with s | _ | _ <;> simp only [hs] at h <;> try cases h
    rw [hv a b (map_get_val hO ha) (map_get_val hO hb) a' b' ra rb s hs]
    dsimp only
    rcases ho : O.same_entries P n rest xs d ys e with t | _ | _ <;> simp only [ho] at h <;>
      cases h
    rw [r_same_entries hO hxs hys hd he hx hy hv hks
      (fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h')) t ho]

/-- A value related to one that isn't a scalar isn't one either. -/
theorem rMap_append : ∀ {xs xs' ys ys' : List MapEntry}, RMap R xs xs' → RMap R ys ys' →
    RMap R (append_entries xs ys) (append_entries xs' ys')
  | _, _, _, _, .nil, hy => by simpa [append_entries] using hy
  | _, _, _, _, .cons hk hv hxs, hy => by
    simp only [append_entries]; exact .cons hk hv (rMap_append hxs hy)

theorem r_distinct_keys (hO : O.SoundRest) :
    ∀ {es es' : List MapEntry} {acc acc' : List Value}, RMap R es es' → RVs R acc acc' →
    (∀ k w, MapEntry.MapEntry k w ∈ es → ∀ x, (x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) →
      VeR R O P P' n x k) →
    Keeps (distinct_keys O P n acc es) (distinct_keys O P' n acc' es')
  | _, _, _, _, .nil, _, _ => by intro r h; simp only [distinct_keys] at h ⊢; exact h
  | .MapEntry k w :: rest, _, acc, acc', .cons hk1 _ hes, ha, h0 => by
    intro r h
    simp only [distinct_keys] at h ⊢
    rcases h1 : O.set_contains P n acc k with s | _ | _ <;> simp only [h1] at h <;> try cases h
    rw [r_set_contains hO hk1 ha (fun x hx => h0 k w List.mem_cons_self x (.inl hx)) s h1]
    dsimp only
    split at h
    · rename_i hs
      simp only [hs, dite_true]
      exact r_distinct_keys hO hes ha (fun k' w' hk' x hx =>
        h0 k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_tail hx)) r h
    · rename_i hs
      simp only [hs]
      rcases h2 : distinct_keys O P n (k :: acc) rest with m | _ | _ <;> simp only [h2] at h <;>
        cases h
      rw [r_distinct_keys hO hes (.cons hk1 ha) (fun k' w' hk' x hx =>
        h0 k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_step hx)) m h2]
      simp

/-- Whether the keys of two maps cover their type is kept in a related program, which counts the
values of types alike. -/
theorem r_keys_cover (hO : O.SoundRest) (hP : ProgR R P P') {t : Ty} {xs xs' ys ys' : List MapEntry}
    (hxs : RMap R xs xs') (hys : RMap R ys ys')
    (h0 : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → ∀ x w',
      MapEntry.MapEntry x w' ∈ append_entries xs ys → VeR R O P P' n x k) :
    Keeps (keys_cover O P n t xs ys) (keys_cover O P' n t xs' ys') := by
  intro r h
  cases P with
  | Program fs cs ss is eq ft =>
  cases P' with
  | Program fs' cs' ss' is' eq' ft' =>
  obtain ⟨-, h2, h3, -⟩ := hP
  subst h2 h3
  simp only [keys_cover] at h ⊢
  split at h
  · simp_all
  · split at h
    · next m h1 =>
      rw [r_distinct_keys hO (rMap_append hxs hys) .nil (fun k w hk x hx => by
        rcases hx with hx | ⟨w', hw⟩
        · cases hx
        · exact h0 k w hk x w' hw) m h1]
      exact h
    · cases h
    · cases h

theorem RV.not_scalar {v v' : Value} (h : RV R v v') (hv : Scalar v = false) :
    Scalar v' = false := by
  cases h <;> first | rfl | (rename_i h; simp only [h, Bool.true_eq_false] at hv)

/-- The equality of values answers the same of related values in a related program, where the
calls of the equalities of sorts do. -/
theorem r_value_eq (hO : O.SoundRest) (hP : ProgR R P P') (hcall : EqCallsR R O P P' n) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → VeR R O P P' n a b
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := r_value_eq hO hP hcall N
    intro a' b' ha hb r h
    rw [hO.value_eq] at h ⊢
    -- a scalar is compared by its data, and with a value of another kind is stuck
    cases hsa : Scalar a
    · cases hsb : Scalar b
      · cases ha with
        | scalar h1 => simp only [h1, Bool.true_eq_false] at hsa
        | closure => cases h
        | prop => cases h
        | tuple hxs =>
          cases hb with
          | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
          | tuple hys =>
            simp only [Value.TupleV.sizeOf_spec] at hs hs'
            exact r_values_eq hO hxs hys (fun x hx y hy => ih x y
              (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)) r h
          | _ => cases h
        | set hxs =>
          cases hb with
          | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
          | set hys =>
            rename_i xs xs' _ ys ys'
            simp only [Value.SetV.sizeOf_spec] at hs hs'
            have h1 : ∀ x ∈ xs, ∀ y ∈ ys, VeR R O P P' n y x := fun x hx y hy =>
              ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
            have h2 : ∀ x ∈ ys, ∀ y ∈ xs, VeR R O P P' n y x := fun x hx y hy =>
              ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
            dsimp only at h ⊢
            rcases hv : O.subset P n xs ys with s | _ | _ <;> simp only [hv] at h <;> try cases h
            rw [r_subset hO hys hxs h1 s hv]
            dsimp only
            split at h
            · rename_i hb
              simp only [hb]
              exact r_subset hO hxs hys h2 r h
            · rename_i hb
              simp only [hb]
              exact h
          | _ => cases h
        | bag hxs =>
          cases hb with
          | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
          | bag hys =>
            rename_i xs xs' _ ys ys'
            simp only [Value.BagV.sizeOf_spec] at hs hs'
            have hk : ∀ {zs : List BagEntry} {x : Value} {k : Int}, BagEntry.BagEntry x k ∈ zs →
                sizeOf x < sizeOf zs := by
              intro zs x k h
              have := sizeOf_mem_lt h
              simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
            dsimp only at h ⊢
            rcases hv : O.sub_bag P n xs ys with s | _ | _ <;> simp only [hv] at h <;> try cases h
            rw [r_sub_bag hO hys hxs (fun x k hx y j hy =>
              ih y x (by have := hk hy; omega) (by have := hk hx; omega)) s hv]
            dsimp only
            split at h
            · rename_i hb
              simp only [hb]
              exact r_sub_bag hO hxs hys (fun x k hx y j hy =>
                ih y x (by have := hk hy; omega) (by have := hk hx; omega)) r h
            · rename_i hb
              simp only [hb]
              exact h
          | _ => cases h
        | map hxs hd =>
          cases hb with
          | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
          | map hys he =>
            rename_i xs xs' d d' _ _ ys ys' e e'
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
            have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeR R O P P' n a b :=
              fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
            have hk : ∀ {ks0 zs : List MapEntry},
                (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
                (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
                ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
                VeR R O P P' n x k :=
              fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
            have hxs0 : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            have hys0 : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            dsimp only at h ⊢
            rcases hde : O.value_eq P n d e with s | _ | _ <;> simp only [hde] at h <;>
              try cases h
            rw [ih d e (by omega) (by omega) _ _ hd he s hde]
            dsimp only
            split at h
            · rename_i hb
              simp only [hb]
              rcases h1 : O.same_entries P n xs xs d ys e with t | _ | _ <;>
                simp only [h1] at h <;> try cases h
              rw [r_same_entries hO hxs hys hd he (hk hxs0 hxs0) (hk hxs0 hys0) hv hxs
                (fun _ _ h => h) t h1]
              dsimp only
              split at h
              · rename_i ht
                simp only [ht]
                exact r_same_entries hO hxs hys hd he (hk hys0 hxs0) (hk hys0 hys0) hv hys
                  (fun _ _ h => h) r h
              · rename_i ht
                simp only [ht]
                exact h
            · rename_i hb
              simp only [hb]
              have hae : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → sizeOf k < N :=
                fun k w h => by
                  rcases mem_append_entries.mp h with h | h
                  · exact hxs0 k w h
                  · exact hys0 k w h
              split at h
              · next c h2 =>
                rw [r_keys_cover hO hP hxs hys (hk hae hae) c h2]
                dsimp only
                split at h
                · rename_i hc
                  simp only [hc]
                  rcases h1 : O.same_entries P n xs xs d ys e with t | _ | _ <;>
                    simp only [h1] at h <;> try cases h
                  rw [r_same_entries hO hxs hys hd he (hk hxs0 hxs0) (hk hxs0 hys0) hv hxs
                    (fun _ _ h => h) t h1]
                  dsimp only
                  split at h
                  · rename_i ht
                    simp only [ht]
                    exact r_same_entries hO hxs hys hd he (hk hys0 hxs0) (hk hys0 hys0) hv hys
                      (fun _ _ h => h) r h
                  · rename_i ht
                    simp only [ht]
                    exact h
                · rename_i hc
                  simp only [hc]
                  exact h
              · cases h
              · cases h
          | _ => cases h
        | adt hxs =>
          cases hb with
          | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
          | adt hys =>
            rename_i c tps xs xs' d tps' ys ys'
            simp only [Value.ADTV.sizeOf_spec] at hs hs'
            dsimp only at h ⊢
            rw [sort_equality_progR hP]
            rcases he : sort_equality P c with _ | g <;> simp only [he] at h ⊢
            · split at h
              · rename_i hcd
                simp only [hcd]
                exact r_values_eq hO hxs hys (fun x hx y hy => ih x y
                  (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)) r h
              · rename_i hcd
                simp only [hcd]
                exact h
            · cases hxs with
              | nil => cases h
              | cons hx hxs =>
                cases hxs with
                | cons => cases h
                | nil =>
                  cases hys with
                  | nil => cases h
                  | cons hy hys =>
                    cases hys with
                    | cons => cases h
                    | nil =>
                      dsimp only at h ⊢
                      rename_i x x' y y'
                      rcases hc : call O P false n g tps [] [x, y] with w | _ | _ <;>
                        simp only [hc] at h <;> try cases h
                      split at h
                      · rename_i bb
                        rw [hcall c g he tps x x' y y' bb hx hy hc]
                        exact h
                      · cases h
          | _ => cases h
      · -- `b` is a scalar, and `a` isn't
        have := hb.of_scalar hsb
        subst this
        cases ha with
        | scalar h1 => simp only [h1, Bool.true_eq_false] at hsa
        | _ => cases b' <;> simp only [Scalar, Bool.false_eq_true] at hsb <;> cases h
    · have := ha.of_scalar hsa
      subst this
      cases hsb : Scalar b
      · cases a' <;> simp only [Scalar, Bool.false_eq_true] at hsa <;>
          (cases hb with
            | scalar h1 => simp only [h1, Bool.true_eq_false] at hsb
            | _ => cases h)
      · have := hb.of_scalar hsb
        subst this
        cases a' <;> simp only [Scalar, Bool.false_eq_true] at hsa <;> exact h

/-- A sound oracle compares related values in a related program as it compares the values, where
the calls of the equalities of sorts answer the same there on related arguments. -/
theorem respR_of_sound (hO : O.SoundRest) (hP : ProgR R P P')
    (hcall : ∀ n, EqCallsR R O P P' n) : RespR R O P P' where
  value_eq fuel a a' b b' r ha hb h :=
    r_value_eq hO hP (hcall fuel) (sizeOf a + sizeOf b + 1) a b (by omega) (by omega) a' b' ha hb
      r h
  set_contains fuel xs xs' a a' r hxs ha h :=
    r_set_contains hO ha hxs (fun x _ => r_value_eq hO hP (hcall fuel) (sizeOf x + sizeOf a + 1)
      x a (by omega) (by omega)) r h
  subset fuel xs xs' ys ys' r hxs hys h :=
    r_subset hO hys hxs (fun x _ y _ => r_value_eq hO hP (hcall fuel) (sizeOf y + sizeOf x + 1)
      y x (by omega) (by omega)) r h
  bag_get fuel es es' a a' r hes ha h :=
    r_bag_get hO ha hes (fun x _ _ => r_value_eq hO hP (hcall fuel) (sizeOf x + sizeOf a + 1)
      x a (by omega) (by omega)) r h
  map_get fuel es es' k k' d d' r hes hk hd h :=
    r_map_get hO hk hd hes (fun x _ _ => r_value_eq hO hP (hcall fuel) (sizeOf x + sizeOf k + 1)
      x k (by omega) (by omega)) r h

theorem eqCallsR_of_none (hEq : ∀ c, sort_equality P c = none) : EqCallsR R O P P' n :=
  fun c _ h => by rw [hEq c] at h; cases h

/-- A sound oracle compares related values in a related program as it compares the values where
the program gives no sort an equality of its own. -/
theorem respR_of_noEq (hO : O.SoundRest) (hP : ProgR R P P')
    (hEq : ∀ c, sort_equality P c = none) : RespR R O P P' :=
  respR_of_sound hO hP fun _ => eqCallsR_of_none hEq

end Inox.InputNorm
