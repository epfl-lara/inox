/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerClass
public import Inox.Joined.NoAsmEval
public import Inox.Joined.FoEq
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Related values have no assumptions

Values that the typed relation relates with a leaf relation that alone relates closures (`¬L.syn`),
and that relates only closures without assumptions, are values without assumptions (`noAsmV S`):
the closures that they hold are those that the leaf relation relates, and their other parts are
scalars, propositions, which `noAsmV` doesn't look into, and values without closures, the first
order ones of `perm`, of the elements that `setS` matches by the equality and of the keys of `mapS`
(`trq_noAsmV`). The leaf of `PerT` (`perLeaf (fnSpec O P)`) is such a relation where admitted
closures have no assumptions (`trp_noAsmV`), and so are environments related by `TEnvp`: the values
that a lambda captures are of `noAsmV S` (`noAsmFree_of_tenvp`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {S : Safe}

/-! ## Values without closures -/

mutual
/-- Values without closures have no assumptions. -/
theorem noAsmV_of_noFn : ∀ (v : Value), contains_function v = false → noAsmV S v = true
  | .TupleV xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .ADTV _ _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .SetV _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmVs_of_noFn xs h
  | .BagV _ xs, h => by
    rw [contains_function] at h; rw [noAsmV]; exact noAsmBag_of_noFn xs h
  | .MapV _ _ xs d, h => by
    rw [contains_function, Bool.or_eq_false_iff] at h
    rw [noAsmV, noAsmMap_of_noFn xs h.1, noAsmV_of_noFn d h.2, Bool.and_self]
  | .ClosureV .., h => by simp [contains_function] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .PropV _ _, _ => by
    simp [noAsmV]

theorem noAsmVs_of_noFn : ∀ (xs : List Value), any_contains_function xs = false →
    noAsmVs S xs = true
  | [], _ => by simp [noAsmVs]
  | x :: xs, h => by
    rw [any_contains_function, Bool.or_eq_false_iff] at h
    rw [noAsmVs, noAsmV_of_noFn x h.1, noAsmVs_of_noFn xs h.2, Bool.and_self]

theorem noAsmBag_of_noFn : ∀ (xs : List BagEntry), any_contains_function_bag xs = false →
    noAsmBag S xs = true
  | [], _ => by simp [noAsmBag]
  | .BagEntry x _ :: xs, h => by
    rw [any_contains_function_bag, Bool.or_eq_false_iff] at h
    rw [noAsmBag, noAsmV_of_noFn x h.1, noAsmBag_of_noFn xs h.2, Bool.and_self]

theorem noAsmMap_of_noFn : ∀ (xs : List MapEntry), any_contains_function_map xs = false →
    noAsmMap S xs = true
  | [], _ => by simp [noAsmMap]
  | .MapEntry k v :: xs, h => by
    rw [any_contains_function_map, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rw [noAsmMap, noAsmV_of_noFn k h.1.1, noAsmV_of_noFn v h.1.2, noAsmMap_of_noFn xs h.2,
      Bool.and_self, Bool.and_self]
end

/-- Values of first-order types have no assumptions. -/
theorem noAsmV_of_fo {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hT : foTy ss (foSorts cs ss) T = true) (hv : valTy cs ss T v = true) : noAsmV S v = true :=
  noAsmV_of_noFn v (fo_no_closure hT hv)

/-- Scalars have no assumptions. -/
theorem noAsmV_of_baseV {T : Ty} {v : Value} (h : baseV T v = true) : noAsmV S v = true := by
  cases v <;> (try simp [noAsmV]) <;> cases T <;> simp [baseV] at h

/-! ## Related values -/

/-- The leaf relation `l` alone relates closures, and only closures without assumptions. -/
def NoAsmLeaf (S : Safe) (l : Leaf) : Prop :=
  ∃ L, l = some L ∧ ¬L.syn ∧ ∀ Ts U ps b e ps' b' e',
    L Ts U (.ClosureV ps b e) (.ClosureV ps' b' e') →
      noAsmV S (.ClosureV ps b e) = true ∧ noAsmV S (.ClosureV ps' b' e') = true

section
variable {Ws : Oracle → Prop} {P : Program}

private theorem mem_clsE_self' {es : List MapEntry} {k : MapEntry} (h : k ∈ es) :
    k ∈ clsE (eqKey (entryKey k)) es := by
  simp only [clsE]; exact List.mem_filter.mpr ⟨h, by simp⟩

mutual
/-- Values related with a leaf relation of `NoAsmLeaf S` have no assumptions. -/
theorem trq_noAsmV : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → NoAsmLeaf S l →
    noAsmV S a = true ∧ noAsmV S b = true
  | _, _, _, _, .base h, _ => ⟨noAsmV_of_baseV h, noAsmV_of_baseV h⟩
  | _, _, _, _, .tuple h, hL => by rw [noAsmV, noAsmV]; exact trlq_noAsmV h hL
  | _, _, _, _, .adt _ h _ _, hL => by rw [noAsmV, noAsmV]; exact trlq_noAsmV h hL
  | _, _, _, _, .fo .., hL => by obtain ⟨_, h, _⟩ := hL; cases h
  | _, _, _, _, .comp (hs := hs) .., hL => by
    obtain ⟨L, h1, h2, -⟩ := hL; cases h1; exact (h2 hs).elim
  | _, _, _, _, .sem h ha hc, hL => by
    obtain ⟨L, h1, -, h3⟩ := hL
    cases h1
    obtain ⟨_, _, _, rfl⟩ := ha
    obtain ⟨_, _, _, rfl⟩ := hc
    exact h3 _ _ _ _ _ _ _ _ h
  | _, _, _, _, .prop (hsd := _) .., _ => by simp [noAsmV]
  | _, _, _, _, .clo (hsd := hs) .., hL => by
    obtain ⟨L, h1, h2, -⟩ := hL; exact (h2 (hs.out L h1).1).elim
  | _, _, _, _, .set h _, hL => by rw [noAsmV, noAsmV]; exact treq_noAsmV h hL
  | _, _, _, _, .setS _ _ _ h hm _, hL => by
    have hv := treq_noAsmV h hL
    rw [noAsmV, noAsmV, noAsmVs_iff, noAsmVs_iff]
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, -, h | h⟩ := hm.1 x hx
      · exact noAsmVs_iff.1 hv.1 x (List.of_mem_zip h).1
      · exact noAsmV_of_noFn x h.2.1
    · obtain ⟨x, -, h | h⟩ := hm.2 y hy
      · exact noAsmVs_iff.1 hv.2 y (List.of_mem_zip h).2
      · exact noAsmV_of_noFn y h.2.2
  | _, _, _, _, .bag (hsd := _) h, hL => by rw [noAsmV, noAsmV]; exact trbq_noAsmV h hL
  | _, _, _, _, .map h hd _, hL => by
    have hm := trmq_noAsmV h hL
    have hd := trq_noAsmV hd hL
    rw [noAsmV, noAsmV, hm.1, hm.2, hd.1, hd.2]; exact ⟨rfl, rfl⟩
  | _, _, _, _, .mapS hK h hd _, hL => by
    have hv := fun κ => trcq_noAsmV hK (h κ) hL
    have hd := trq_noAsmV hd hL
    rw [noAsmV, noAsmV, hd.1, hd.2, Bool.and_true, Bool.and_true, noAsmMap_iff, noAsmMap_iff]
    exact ⟨fun k w hm => noAsmMap_iff.1 (hv _).1 k w (mem_clsE_self' hm),
      fun k w hm => noAsmMap_iff.1 (hv _).2 k w (mem_clsE_self' hm)⟩
  | _, _, _, _, .refine h, hL => trq_noAsmV h hL
  | _, _, _, _, .perm hT ha hb _, _ => ⟨noAsmV_of_fo hT ha, noAsmV_of_fo hT hb⟩

theorem trlq_noAsmV : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    NoAsmLeaf S l → noAsmVs S xs = true ∧ noAsmVs S ys = true
  | _, _, _, _, .nil, _ => by simp [noAsmVs]
  | _, _, _, _, .cons h t, hL => by
    have h := trq_noAsmV h hL
    have t := trlq_noAsmV t hL
    rw [noAsmVs, noAsmVs, h.1, h.2, t.1, t.2]; exact ⟨rfl, rfl⟩

theorem treq_noAsmV : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    NoAsmLeaf S l → noAsmVs S xs = true ∧ noAsmVs S ys = true
  | _, _, _, _, .nil, _ => by simp [noAsmVs]
  | _, _, _, _, .cons h t, hL => by
    have h := trq_noAsmV h hL
    have t := treq_noAsmV t hL
    rw [noAsmVs, noAsmVs, h.1, h.2, t.1, t.2]; exact ⟨rfl, rfl⟩

theorem trbq_noAsmV : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    NoAsmLeaf S l → noAsmBag S xs = true ∧ noAsmBag S ys = true
  | _, _, _, _, .nil, _ => by simp [noAsmBag]
  | _, _, _, _, .cons h t, hL => by
    have h := trq_noAsmV h hL
    have t := trbq_noAsmV t hL
    rw [noAsmBag, noAsmBag, h.1, h.2, t.1, t.2]; exact ⟨rfl, rfl⟩

theorem trmq_noAsmV : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    NoAsmLeaf S l → noAsmMap S xs = true ∧ noAsmMap S ys = true
  | _, _, _, _, _, .nil, _ => by simp [noAsmMap]
  | _, _, _, _, _, .cons h hv t, hL => by
    have h := trq_noAsmV h hL
    have hv := trq_noAsmV hv hL
    have t := trmq_noAsmV t hL
    rw [noAsmMap, noAsmMap, h.1, h.2, hv.1, hv.2, t.1, t.2]; exact ⟨rfl, rfl⟩

/-- The entries of a class of keys of maps related at first-order keys have no assumptions: the
keys of entries related to a default have no closures. -/
theorem trcq_noAsmV {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) :
    ∀ {l : Leaf} {V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → NoAsmLeaf S l → noAsmMap S xs = true ∧ noAsmMap S ys = true
  | _, _, _, _, _, _, .same h, hL => trmq_noAsmV h hL
  | _, _, _, _, _, _, .left _ hk h, hL => by
    have h := trq_noAsmV h hL
    rw [noAsmMap, noAsmMap, noAsmMap, noAsmV_of_fo hK hk, h.1]; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .right _ hk h, hL => by
    have h := trq_noAsmV h hL
    rw [noAsmMap, noAsmMap, noAsmMap, noAsmV_of_fo hK hk, h.2]; exact ⟨rfl, rfl⟩
end

/-- The values that a lambda captures from environments related with a leaf relation of
`NoAsmLeaf S`, which bind its free variables, have no assumptions. -/
theorem noAsmFree_of_tenvq {l : Leaf} (hL : NoAsmLeaf S l) {Γ : List (Id × Ty)}
    {vs vs' : List Binding} (hE : TEnvq Ws P l Γ vs vs') {ps : List Param} {b : Expr}
    (hB : CtxBound Γ vs (.Lambda ps b)) : noAsmFree S b (param_ids ps) vs = true := by
  rw [noAsmFree_iff]
  intro x v hx hs hv
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
    ((hB x (by simp [occurs_free, hx, hs])).2 ⟨v, hv⟩)
  rcases Inox.Canon.lookup_cases vs' x with ⟨a', h'⟩ | h'
  · exact (trq_noAsmV (hE.2.1 x T v a' hT hv h') hL).1
  · exact absurd h' (hE.1 x T v hT hv)

end

/-! ## The relation of functions by their results -/

section
variable {O : Oracle} {P : Program}
  (hA : ∀ T ps b e, admitted O P T (.ClosureV ps b e) = true → noAsmV S (.ClosureV ps b e) = true)
include hA

/-- Where admitted closures have no assumptions, the leaf of `PerT` relates closures without
assumptions. -/
theorem noAsmLeaf_fnSpec : NoAsmLeaf S (some (perLeaf (fnSpec O P))) :=
  ⟨_, rfl, id, fun Ts U ps b e ps' b' e' h => by
    have h := perT_fn h.2
    simp only [fnSpec] at h
    exact ⟨hA _ _ _ _ h.1.2.2.1, hA _ _ _ _ h.2.1.2.2.1⟩⟩

/-- Values related by the typed relation with the leaf of `PerT` have no assumptions. -/
theorem trp_noAsmV {Ws : Oracle → Prop} {T : Ty} {a b : Value}
    (h : TRq Ws P (some (perLeaf (fnSpec O P))) T a b) : noAsmV S a = true ∧ noAsmV S b = true :=
  trq_noAsmV h (noAsmLeaf_fnSpec hA)

/-- The values that a lambda captures from environments related by `TEnvp` have no assumptions. -/
theorem noAsmFree_of_tenvp {Γ : List (Id × Ty)} {vs vs' : List Binding}
    (hE : TEnvp (fnSpec O P) Γ vs vs') {ps : List Param} {b : Expr}
    (hB : CtxBound Γ vs (.Lambda ps b)) : noAsmFree S b (param_ids ps) vs = true :=
  noAsmFree_of_tenvq (noAsmLeaf_fnSpec hA) hE hB

end

end Inox.Joined
