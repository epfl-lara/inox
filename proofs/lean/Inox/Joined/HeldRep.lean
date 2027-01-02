/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Down
public import Inox.Joined.FnSorts
public import Inox.Joined.InstSound
public import Inox.Quotient.Contract
import all Inox.Semantics

@[expose] public section

/-!
The representatives of values with function values and values of quotients inside have the types of these values.

* `heldTyOk`: the type is one of a closed list of such types, whose sorts have no invariants.
* `typed_repV`: Inox types the representative of a value of such a type at it.
* `heldTyList`: the types that a value of a type holds values of.
* `has_heldK`: a value of a kind is of it for other function values, where those that it holds are among these.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered
open Inox.TypeSubst (dsubst dsubsts noS bindS ERc erc_nil erc_bind_types)

mutual
/-- The type is one of scalars, or one of tuples of these. -/
def plainElTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .BVType _ _ | .UnitType | .FPType _ _ |
    .RoundingModeType => true
  | .TupleType Ts => plainElTys Ts
  | _ => false
/-- `plainElTy` of each type. -/
def plainElTys : List Ty → Bool
  | [] => true
  | T :: Ts => plainElTy T && plainElTys Ts
end

mutual
/-- A value of a type of `plainElTy` represents itself. -/
theorem plainEl_repV {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : List Binding}
    {rep : Id → List Ty → List Value → List Value} : ∀ {T : Ty} {v w : Value}, plainElTy T = true →
      O.has_type P (.Env [] E) v T = true → RepV rep v w → w = v
  | .TupleType Ts, v, w, hT, ht, hr => by
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp ht
    cases hr with
    | leaf => rfl
    | tuple hr => rw [plainEls_repV hO hTW (by simpa only [plainElTy] using hT) hvs hr]
  | .IntegerType, v, _, _, ht, hr | .BooleanType, v, _, _, ht, hr | .RealType, v, _, _, ht, hr | .StringType, v, _, _, ht, hr
  | .CharType, v, _, _, ht, hr | .BVType _ _, v, _, _, ht, hr | .UnitType, v, _, _, ht, hr | .FPType _ _, v, _, _, ht, hr
  | .RoundingModeType, v, _, _, ht, hr => by
    refine repV_leaf hr ?_
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> first | rfl | simp_all
/-- `plainEl_repV` of each component. -/
theorem plainEls_repV {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : List Binding}
    {rep : Id → List Ty → List Value → List Value} : ∀ {Ts : List Ty} {vs ws : List Value}, plainElTys Ts = true →
      List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs Ts → RepVs rep vs ws → ws = vs
  | [], _, _, _, .nil, .nil => rfl
  | _ :: _, _, _, hT, .cons h hs, .cons hr hrs => by
    simp only [plainElTys, Bool.and_eq_true] at hT
    rw [plainEl_repV hO hTW hT.1 h hr, plainEls_repV hO hTW hT.2 hs hrs]
end

/-- The elements of a set of values that represent themselves do. -/
theorem repVs_self {rep : Id → List Ty → List Value → List Value} : ∀ {vs ws : List Value},
    (∀ v ∈ vs, ∀ w, RepV rep v w → w = v) → RepVs rep vs ws → ws = vs
  | [], _, _, .nil => rfl
  | v :: vs, _, h, .cons hr hrs => by
    rw [h v List.mem_cons_self _ hr, repVs_self (fun u hu => h u (List.mem_cons_of_mem _ hu)) hrs]

/-- The entries of a map whose keys and values represent themselves do. -/
theorem repVE_self {rep : Id → List Ty → List Value → List Value} : ∀ {xs ys : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → (∀ w, RepV rep a w → w = a) ∧ ∀ w, RepV rep b w → w = b) → RepVE rep xs ys → ys = xs
  | [], _, _, .nil => rfl
  | .MapEntry a b :: xs, _, h, .cons ha hb hrs => by
    obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
    rw [h1 _ ha, h2 _ hb, repVE_self (fun a b hu => h a b (List.mem_cons_of_mem _ hu)) hrs]

/-- The type is one of scalars, or of function values, or one of sets, maps or tuples or of a
datatype whose components and fields are of types of `S`. The datatype has no invariant, and is one of `M` where it has an equality of its own. -/
def heldTyOk (cs : List Constructor) (ss : List ADTSort) (M S : List Ty) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .BVType _ _ | .UnitType | .FPType _ _ |
    .RoundingModeType => true
  | .FunctionType _ _ | .PiType _ _ => true
  | .SetType T => S.any (tyEq 100 · T)
  | .MapType K T => S.any (tyEq 100 · K) && S.any (tyEq 100 · T)
  | .TupleType Ts => Ts.all fun T => S.any (tyEq 100 · T)
  | .ADTType s Us => match lookup_sort ss s with
    | .Ok (.Sort s' tparams none eq) => s' == s && Us.all (closedIn 100 []) && (eq.isNone || M.any (tyEq 100 · (.ADTType s Us))) &&
      cs.all fun (.Constructor _ s' fs) => s' != s || fs.all fun (.Param _ T) => closedIn 100 [] T &&
        S.any (tyEq 100 · (dsubst (bindS noS (bind_types tparams Us [])) T))
    | _ => false
  | _ => false

/-- The sets of `S`, or the maps, are of elements, or keys, of the type `T`. -/
def ElTyOf (S : List Ty) (T : Ty) : Prop := .SetType T ∈ S ∨ ∃ U, .MapType T U ∈ S

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eqm : FunctionEquality} {ft : FunctionTypes} {M : List (Ty × Id)} {rep : Id → List Ty → List Value → List Value}

/-- Fields that are typed at types that mention no variable are typed whatever the fields before them. -/
theorem params_repVs (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : ERc σ tenv) : ∀ (fs : List Param) (vs ws : List Value) (w1 w2 : List Binding),
      (∀ p ∈ fs, match p with | .Param _ T => closedIn 100 [] T = true) → RepVs rep vs ws →
      (∀ p ∈ fs, ∀ v ∈ vs, ∀ w, RepV rep v w → match p with
        | .Param _ T => O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v (dsubst σ T) = true →
            O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) w (dsubst σ T) = true) →
      O.params_have_types (.Program fns cs ss is eqm ft) (.Env tenv w1) vs fs = true →
      O.params_have_types (.Program fns cs ss is eqm ft) (.Env tenv w2) ws fs = true
  | [], _, _, _, _, _, .nil, _, h => by
    up_typing
  | [], _, _, _, _, _, .cons _ _, _, h => by
    have h := (show O.answer (.params_have_types _ _ _ _) = true from h)
    rw [hTW.toAnswered.answer (hTW.toAnswered.wf h)] at h; simp [Oracle.rhsWith] at h
  | _ :: _, _, _, _, _, _, .nil, _, h => by
    have h := (show O.answer (.params_have_types _ _ _ _) = true from h)
    rw [hTW.toAnswered.answer (hTW.toAnswered.wf h)] at h; simp [Oracle.rhsWith] at h
  | .Param x T :: fs, _, _, w1, w2, hc, .cons (v := v) (w := w) hr hrs, ih, h => by
    have h := (show O.answer (.params_have_types _ _ _ _) = true from h)
    rw [hTW.toAnswered.answer (hTW.toAnswered.wf h)] at h
    simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at h
    have hcT := pair_closedIn (tys := tenv) (hc _ List.mem_cons_self)
    have e1 := Inox.TypeSubst.has_type_dsubst_closed (P := .Program fns cs ss is eqm ft) hTW.toAnswered hE w1 [] v T hcT
    have e2 := Inox.TypeSubst.has_type_dsubst_closed (P := .Program fns cs ss is eqm ft) hTW.toAnswered hE w2 [] w T hcT
    have h1 : O.has_type (.Program fns cs ss is eqm ft) (.Env tenv w2) w T = true :=
      e2.trans (ih _ List.mem_cons_self v List.mem_cons_self w hr (e1.symm.trans h.1))
    have h2 := params_repVs hO hTW hE fs _ _ (.Binding x v :: w1) (.Binding x w :: w2) (fun p hp => hc p (List.mem_cons_of_mem _ hp)) hrs
      (fun p hp v hv => ih p (List.mem_cons_of_mem _ hp) v (List.mem_cons_of_mem _ hv)) h.2
    up_typing
    simp only [env_bind, Bool.and_eq_true]
    exact ⟨h1, h2⟩

/-- **The representative of a value has the types of `heldTyOk` that the value has.** -/
theorem typed_repV (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hRT : RepsTyped O (.Program fns cs ss is eqm ft) M rep) (hRs : RepsSmaller rep)
    (hown : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → ∀ tps inv, lookup_sort ss s = .Ok (.Sort s tps inv none) →
      ∀ θ vs, rep c θ vs = vs) {S : List Ty} (hS : S.all (heldTyOk cs ss (M.map Prod.fst) S) = true)
    (hel : ∀ T, ElTyOf S T → plainElTy T = false → ∀ {vs ws : List Value}, RepVs rep vs ws →
      (∀ v ∈ vs, O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v T = true) →
      (∀ w ∈ ws, O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) w T = true) →
        Inox.Lowered.Dist O (.Program fns cs ss is eqm ft) vs → Inox.Lowered.Dist O (.Program fns cs ss is eqm ft) ws) :
    ∀ (n : Nat) {v w : Value} {T : Ty}, sizeOf v < n → T ∈ S → RepV rep v w →
      O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v T = true →
      O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) w T = true := by
  intro n
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro v w T hn hT hr ht
  have hmem : ∀ {U : Ty}, (S.any (tyEq 100 · U)) = true → U ∈ S := fun h => by
    obtain ⟨U', hU', he⟩ := List.any_eq_true.mp h
    exact tyEq_eq 100 _ _ he ▸ hU'
  have hok := List.all_eq_true.mp hS T hT
  have leaf : isLeaf v = true → O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) w T = true := fun h => by
    rw [repV_leaf hr h]; exact ht
  have dist : ∀ {U : Ty}, ElTyOf S U → ∀ {vs ws : List Value}, RepVs rep vs ws →
      (∀ v ∈ vs, O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v U = true) →
      (∀ w ∈ ws, O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) w U = true) →
        Inox.Lowered.Dist O (.Program fns cs ss is eqm ft) vs → Inox.Lowered.Dist O (.Program fns cs ss is eqm ft) ws := by
    intro U hU vs ws hr h1 h2 hd
    cases hp : plainElTy U with
    | true => rwa [repVs_self (fun v hv w hr => plainEl_repV hO hTW hp (h1 v hv) hr) hr]
    | false => exact hel U hU hp hr h1 h2 hd
  cases T <;> simp only [heldTyOk, Bool.false_eq_true] at hok
  case TupleType Ts =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp ht
    cases hr with
    | leaf h => exact ht
    | tuple hr =>
    refine (has_type_tuple hO hTW).mpr ⟨_, rfl, ?_⟩
    have key : ∀ {vs ws : List Value} {Ts : List Ty}, (∀ v ∈ vs, sizeOf v < n) → (∀ T ∈ Ts, T ∈ S) → RepVs rep vs ws →
        List.Forall₂ (fun v t => O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v t = true) vs Ts →
        List.Forall₂ (fun v t => O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v t = true) ws Ts := by
      intro vs ws Ts hn hTs hr h
      induction h generalizing ws with
      | nil => cases hr; exact .nil
      | cons h _ ih2 =>
        cases hr with
        | cons h1 h2 =>
        exact .cons (ih (hn _ List.mem_cons_self) (hTs _ List.mem_cons_self) h1 h)
          (ih2 (fun v hv => hn v (List.mem_cons_of_mem _ hv)) (fun T hT => hTs T (List.mem_cons_of_mem _ hT)) h2)
    refine key (fun v hv => ?_) (fun T hT => hmem (List.all_eq_true.mp hok T hT)) hr hvs
    have := List.sizeOf_lt_of_mem hv
    simp only [Value.TupleV.sizeOf_spec] at hn
    omega
  case ADTType s Us =>
    split at hok
    swap
    · cases hok
    next s' tparams eq hs =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
    obtain ⟨⟨⟨rfl, hcl⟩, hq⟩, hcs⟩ := hok
    obtain ⟨c, vtps, vs, fs, s3, tparams', inv', eq', rfl, hvt, hc, hs', -⟩ := has_type_adt_lk hO hTW ht
    cases hs.symm.trans hs'
    cases hr with
    | leaf h => simp [isLeaf] at h
    | adt hr =>
    have ht1 : O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) (.ADTV c vtps (rep c vtps vs)) (.ADTType s' Us) = true := by
      cases eq with
      | none => rwa [hown c s' fs hc _ _ hs]
      | some f =>
        simp only [Option.isNone_some, Bool.false_or, List.any_map, List.any_eq_true] at hq
        obtain ⟨⟨T, i⟩, hm, he⟩ := hq
        have he := tyEq_eq 100 _ _ he
        simp only at he
        refine hRT c vtps vs s' Us _ i ?_ ht
        simp only [env_types, Inox.Bridge.resolve_empty hO]
        exact he ▸ hm
    have hE := erc_bind_types (σ0 := noS) erc_nil tparams Us fun U hU => pair_closedIn (hcl U hU)
    have hf := Inox.TypeSubst.adt_fields hTW.toAnswered rfl hc hs ht1
    have hfs := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp (hcs _ (lookup_ctor_mem' hc))).resolve_left (by simp))
    have hws := params_repVs hO hTW hE fs _ _ [] [] (fun p hp => by
        have := hfs p hp; obtain ⟨_, T⟩ := p
        exact (Bool.and_eq_true_iff.mp this).1) hr (fun p hp v hv w hr => by
        have := hfs p hp; obtain ⟨_, T⟩ := p
        have hsz := hRs c vtps vs v hv
        exact ih (by omega) (hmem (Bool.and_eq_true_iff.mp this).2) hr) hf
    up_typing
    simp only [hc, hs, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, hvt⟩, hws, trivial⟩
  case SetType T =>
    obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (has_type_set hO hTW).mp ht
    cases hr with
    | leaf => exact ht
    | @set _ _ ys hr =>
    have hy : ∀ y ∈ ys, O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) y T = true := fun y hy => by
      obtain ⟨x, hm, h⟩ := (repVs_mem hr).2 y hy
      have := List.sizeOf_lt_of_mem hm
      simp only [Value.SetV.sizeOf_spec] at hn
      exact ih (by omega) (hmem hok) h (hx x hm)
    exact (has_type_set hO hTW).mpr ⟨_, _, rfl, hb, hy, dist (.inl hT) hr hx hy hd⟩
  case MapType K T =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨kt, vt, xs, d, rfl, h1, h2, hd, hx, hds⟩ := (has_type_map hO hTW).mp ht
    cases hr with
    | leaf => exact ht
    | @map _ _ _ ys _ e hr hrd =>
    simp only [Value.MapV.sizeOf_spec] at hn
    have hy : ∀ a b, MapEntry.MapEntry a b ∈ ys → O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) a K = true ∧
        O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) b T = true := fun a' b' hy => by
      obtain ⟨a, b, hm, ha, hb⟩ := repVE_mem hr hy
      have := Inox.Lowered.size_entry hm
      exact ⟨ih (by omega) (hmem hok.1) ha (hx a b hm).1, ih (by omega) (hmem hok.2) hb (hx a b hm).2⟩
    have hk : ∀ {P : Value → Prop} {zs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ zs → P a) → ∀ v ∈ map_keys zs, P v := by
      intro P zs h v hv
      obtain ⟨b, hm⟩ := Inox.Bridge.mem_map_keys hv
      exact h v b hm
    exact (has_type_map hO hTW).mpr ⟨_, _, _, _, rfl, h1, h2, ih (by omega) (hmem hok.2) hrd hd, hy,
      dist (.inr ⟨_, hT⟩) (Inox.Lowered.repVE_keys hr) (hk fun a b h => (hx a b h).1) (hk fun a b h => (hy a b h).1) hds⟩
  all_goals
    refine leaf ?_
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    cases v <;> first | rfl | simp_all
end

/-- The types of `S`, with those of the components of tuples and of the fields of datatypes, up to `n` times over. -/
def heldTyList (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, S => S
  | n + 1, S =>
    let S' := S.foldl (fun S T => (match T with
      | .TupleType Ts => Ts
      | .SetType T => [T]
      | .MapType K T => [K, T]
      | .ADTType s Us => match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun (Constructor.Constructor _ s' fs) => if s' == s then
            fs.map fun (Param.Param _ T) => dsubst (bindS noS (bind_types tparams Us [])) T else []
        | _ => []
      | _ => []).foldl (fun S T => if S.any (tyEq 100 · T) then S else S ++ [T]) S) S
    if S'.length == S.length then S else heldTyList cs ss n S'

theorem heldTyList_sub (cs : List Constructor) (ss : List ADTSort) : ∀ (n : Nat) (S : List Ty), ∀ T ∈ S, T ∈ heldTyList cs ss n S
  | 0, _, _, h => h
  | n + 1, S, T, h => by
    have add : ∀ (Ts S : List Ty), T ∈ S → T ∈ Ts.foldl (fun S T => if S.any (tyEq 100 · T) then S else S ++ [T]) S := by
      intro Ts
      induction Ts with
      | nil => exact fun _ h => h
      | cons U Ts ih =>
        intro S h
        refine ih _ ?_
        dsimp only
        split
        · exact h
        · exact List.mem_append_left _ h
    have all : ∀ (f : Ty → List Ty) (Us S : List Ty), T ∈ S →
        T ∈ Us.foldl (fun S U => (f U).foldl (fun S T => if S.any (tyEq 100 · T) then S else S ++ [T]) S) S := by
      intro f Us
      induction Us with
      | nil => exact fun _ h => h
      | cons U Us ih => exact fun S h => ih _ (add _ _ h)
    unfold heldTyList
    dsimp only
    split
    · exact h
    · exact heldTyList_sub cs ss n _ T (all _ _ _ h)

mutual
/-- The kind is one of scalars, or of values of the datatypes of `nc`, which hold no function values, or one of tuples,
sets or maps of these. -/
def staticK (nc : Id → Bool) : LK → Bool
  | .int | .bool | .prim | .real | .str | .bv _ _ | .char | .unit | .sbv _ | .fp _ _ | .rm | .wrap _ => true
  | .data s => nc s
  | .tuple ks => staticKs nc ks
  | .mset _ k => staticK nc k
  | .mmap _ _ k w => staticK nc k && staticK nc w
  | _ => false
/-- `staticK` of each kind. -/
def staticKs (nc : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => staticK nc k && staticKs nc ks
end

/-- The values of a kind of `staticK` are of it whatever the function values. -/
theorem has_staticK {T : Id → List Ty → Option (Id × List LK)} {Cd0 Cd : Vals} {nc : Id → Bool}
    (hnc : ∀ s v, nc s = true → Has T Cd0 (.data s) v → Has T Cd (.data s) v) (hcl : ∀ xs, Cd0.coll xs → Cd.coll xs)
    {k : LK} {v : Value} (h : Has T Cd0 k v) : staticK nc k = true → Has T Cd k v := by
  induction h with
  | int n => exact fun _ => .int n
  | bool b => exact fun _ => .bool b
  | prim h => exact fun _ => .prim h
  | real h => exact fun _ => .real h
  | str h => exact fun _ => .str h
  | bv h => exact fun _ => .bv h
  | wrap i => exact fun _ => .wrap i
  | char h => exact fun _ => .char h
  | unit => exact fun _ => .unit
  | sbv h => exact fun _ => .sbv h
  | fp h hc => exact fun _ => .fp h hc
  | rm m => exact fun _ => .rm m
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [staticK, staticKs, Bool.and_eq_true] at hk
    exact .tupleCons (ih hk.1) (ihr (by simpa only [staticK] using hk.2))
  | data hT hv hd _ => exact fun hk => hnc _ _ hk (.data hT hv hd)
  | mset _ hA hn hc ih => exact fun hk => .mset (fun x hx => ih x hx hk) hA hn (hcl _ hc)
  | mmap _ _ _ hA hB hn hc ihk ihw ihd =>
    intro hk
    simp only [staticK, Bool.and_eq_true] at hk
    exact .mmap (fun a b hm => ihk a b hm hk.1) (fun a b hm => ihw a b hm hk.2) (ihd hk.2) hA hB hn (hcl _ hc)
  | _ => intro hk; simp [staticK] at hk

/-- The values of a kind of `staticK` hold no function values. -/
theorem static_noClo {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {nc : Id → Bool}
    (hnc : ∀ s v, nc s = true → Has T Cd (.data s) v → contains_function v = false)
    {k : LK} {v : Value} (h : Has T Cd k v) : staticK nc k = true → contains_function v = false := by
  have elems : ∀ xs : List Value, (∀ x ∈ xs, contains_function x = false) → any_contains_function xs = false := by
    intro xs
    induction xs with
    | nil => intro _; simp [any_contains_function]
    | cons x xs ih =>
      intro h
      simp [any_contains_function, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
  have entries : ∀ xs : List MapEntry, (∀ a b, MapEntry.MapEntry a b ∈ xs → contains_function a = false ∧
      contains_function b = false) → any_contains_function_map xs = false := by
    intro xs
    induction xs with
    | nil => intro _; simp [any_contains_function_map]
    | cons x xs ih =>
      intro h
      obtain ⟨a, b⟩ := x
      obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
      simp [any_contains_function_map, h1, h2, ih fun a b hm => h a b (List.mem_cons_of_mem _ hm)]
  induction h with
  | @prim w hp => intro _; cases w <;> simp_all [Inox.Encoded.IsPrim, contains_function]
  | tupleNil => intro _; simp [contains_function, any_contains_function]
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [staticK, staticKs, Bool.and_eq_true] at hk
    have h1 := ih hk.1
    have h2 := ihr (by simpa only [staticK] using hk.2)
    simp only [contains_function, any_contains_function] at h2 ⊢
    simp [h1, h2]
  | data hT hv hd _ => exact fun hk => hnc _ _ hk (.data hT hv hd)
  | mset _ _ _ _ ih => exact fun hk => by simp only [contains_function]; exact elems _ fun x hx => ih x hx hk
  | mmap _ _ _ _ _ _ _ ihk ihw ihd =>
    intro hk
    simp only [staticK, Bool.and_eq_true] at hk
    simp [contains_function, entries _ fun a b hm => ⟨ihk a b hm hk.1, ihw a b hm hk.2⟩, ihd hk.2]
  | _ => intro hk; first | (simp [staticK] at hk; done) | simp [contains_function]

mutual
/-- The kind is one of scalars, one that is of every value, of function values of the dispatchers `dc`, of values of the
datatypes `Ds`, or of those of `nc`, which hold no function values, or one of tuples of such values, or of sets or maps of
scalars. -/
def heldK (Ds dc : List Id) (nc : Id → Bool) : LK → Bool
  | .code g => dc.contains g
  | .data s => nc s || Ds.contains s
  | .tuple ks => heldKs Ds dc nc ks
  | .mset _ k => staticK nc k
  | .mmap _ _ k w => staticK nc k && staticK nc w
  | .fn _ _ | .tupd _ _ => false
  | _ => true
/-- `heldK` of each kind. -/
def heldKs (Ds dc : List Id) (nc : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => heldK Ds dc nc k && heldKs Ds dc nc ks
end

mutual
/-- The instances of datatypes in the kind, of those that `nc` doesn't take. -/
def heldData (nc : Id → Bool) : LK → List Id
  | .data s => if nc s then [] else [s]
  | .tuple ks => heldDatas nc ks
  | _ => []
/-- `heldData` of each kind. -/
def heldDatas (nc : Id → Bool) : List LK → List Id
  | [] => []
  | k :: ks => heldData nc k ++ heldDatas nc ks
end

/-- A value of a kind of `heldK` is of it where the function values that it holds are of the dispatchers `dc` in the
sense of `Cd`, which takes the datatypes and the collections that `Cd0` does. -/
theorem has_heldK {T : Id → List Ty → Option (Id × List LK)} {Cd0 Cd : Vals} {Ds dc : List Id} {nc : Id → Bool}
    (hks : ∀ c tps s ks, T c tps = some (s, ks) → nc s = false → Ds.contains s = true → heldKs Ds dc nc ks = true)
    (hnc : ∀ s v, nc s = true → Has T Cd0 (.data s) v → Has T Cd (.data s) v)
    (hl : ∀ g w, Cd0.code g w → ∃ ps b e, w = .ClosureV ps b e) (hd : ∀ v, Cd0.data v → Cd.data v)
    (hcl : ∀ xs, Cd0.coll xs → Cd.coll xs)
    {k : LK} {v : Value} (h : Has T Cd0 k v) :
    heldK Ds dc nc k = true → (∀ g w, g ∈ dc → Cd0.code g w → Inox.Quotient.Holds v w → Cd.code g w) → Has T Cd k v := by
  have hH : ∀ {v : Value} {vs : List Value} {w : Value}, Inox.Quotient.Holds (.TupleV vs) w → Inox.Quotient.Holds (.TupleV (v :: vs)) w :=
    fun h => by cases h with | tuple hy h => exact .tuple (List.mem_cons_of_mem _ hy) h
  induction h with
  | int n => exact fun _ _ => .int n
  | bool b => exact fun _ _ => .bool b
  | prim h => exact fun _ _ => .prim h
  | real h => exact fun _ _ => .real h
  | str h => exact fun _ _ => .str h
  | bv h => exact fun _ _ => .bv h
  | any v => exact fun _ _ => .any v
  | wrap i => exact fun _ _ => .wrap i
  | char h => exact fun _ _ => .char h
  | unit => exact fun _ _ => .unit
  | sbv h => exact fun _ _ => .sbv h
  | fp h hc => exact fun _ _ => .fp h hc
  | rm m => exact fun _ _ => .rm m
  | truth p env => exact fun _ _ => .truth p env
  | tupleNil => exact fun _ _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk hc
    simp only [heldK, heldKs, Bool.and_eq_true] at hk
    exact .tupleCons (ih hk.1 fun g w hg h hw => hc g w hg h (.tuple List.mem_cons_self hw))
      (ihr (by simpa only [heldK] using hk.2) fun g w hg h hw => hc g w hg h (hH hw))
  | @data s c tps ks vs hT hv hdv ih =>
    intro hk hc
    cases hn : nc s with
    | true => exact hnc s _ hn (.data hT hv hdv)
    | false =>
      simp only [heldK, hn, Bool.false_or] at hk
      refine .data hT (ih (by simpa only [heldK] using hks _ _ _ _ hT hn hk) fun g w hg h hw => hc g w hg h ?_) (hd _ hdv)
      cases hw with
      | tuple hy hw => exact .adt hy hw
  | code h =>
    intro hk hc
    simp only [heldK, List.contains_iff_mem] at hk
    obtain ⟨ps, b, e, rfl⟩ := hl _ _ h
    exact .code (hc _ _ hk h (.fn ps b e))
  | mset h hA hn hc _ =>
    intro hk _
    simp only [heldK] at hk
    exact .mset (fun x hx => has_staticK hnc hcl (h x hx) hk) hA hn (hcl _ hc)
  | mmap hk hw hd hA hB hn hc _ _ _ =>
    intro hk' _
    simp only [heldK, Bool.and_eq_true] at hk'
    exact .mmap (fun a b hm => has_staticK hnc hcl (hk a b hm) hk'.1) (fun a b hm => has_staticK hnc hcl (hw a b hm) hk'.2)
      (has_staticK hnc hcl hd hk'.2) hA hB hn (hcl _ hc)
  | _ => intro hk; simp [heldK] at hk

end Inox.Joined
