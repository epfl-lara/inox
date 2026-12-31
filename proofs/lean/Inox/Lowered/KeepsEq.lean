/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CloKinds
public import Inox.Lowered.EqHalts
import all Inox.Semantics

@[expose] public section

/-!
# The lowering keeps the comparisons of values

The operations on sets and maps compare elements and keys. In the input, the comparison of values of
a quotient evaluates its equivalence, which needs fuel, and in the lowered program it evaluates
nothing. `KeepsEq` is what the lowering of these operations needs: where they have a result in the
input, they have what it is lowered to in the lowered program. It holds of a program without
equalities of its own (`keepsEq_plain`), and of one with quotients whose values are lowered as
representatives of their classes (`keepsEq_reps`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

section Lists
variable {K : CMap} {C : Codes} {CT : DCodes} {T : Id → List Ty → Option (Id × List LK)}
  {Cd : Vals}

/-- The elements of a set of the kind `.mset A e` that is lowered. -/
theorem set_vh {A : Option Ty} {e : LK} {A' : Ty} {xs xs' : List Value}
    (h : Has T Cd (.mset A e) (.SetV A' xs)) (r : Pm (fun x x' => VK K C e x x' CT) xs xs') :
    Pm (fun a b => VH T Cd K C e a b CT) xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := r.1 x hx; ⟨x', hx', (has_set_inv h).1 x hx, r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := r.2 x' hx'; ⟨x, hx, (has_set_inv h).1 x hx, r⟩⟩

theorem pm_has {e : LK} {xs xs' : List Value} (h : Pm (fun a b => VH T Cd K C e a b CT) xs xs') :
    ∀ x ∈ xs, Has T Cd e x := fun x hx => let ⟨_, _, r⟩ := h.1 x hx; r.1

theorem pm_vk {e : LK} {xs xs' : List Value} (h : Pm (fun a b => VH T Cd K C e a b CT) xs xs') :
    Pm (fun a b => VK K C e a b CT) xs xs' := pm_mono (fun _ _ h => h.2) h

/-- Values of the kinds of elements that are lowered, as arguments are, are lowered as the
elements of a set are. -/
theorem pw_of_vks {e : LK} : ∀ {es : List Expr} {vs vs' : List Value},
      Has T Cd (.tuple (es.map fun _ => e)) (.TupleV vs) →
      VKs K C (es.map fun _ => e) vs vs' CT → Pw (fun a b => VH T Cd K C e a b CT) vs vs'
  | [], [], [], _, _ => trivial
  | _ :: es, v :: vs, v' :: vs', .tupleCons h hr, h' => by
    simp only [List.map_cons, VKs] at h'
    exact ⟨⟨h, h'.1⟩, pw_of_vks (es := es) hr h'.2⟩
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | [], [], _ :: _, _, h => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem vk_nil_map {A B : Option Ty} {kk w : LK} {A1 B1 A2 B2 : Ty} {d d' : Value}
    (ht : K.KeyTag A A2) (h : VK K C w d d' CT) :
    VK K C (.mmap A B kk w) (.MapV A1 B1 [] d) (.MapV A2 B2 [] d') CT := by
  obtain ⟨u, r, h⟩ := vk_rep.mp h
  exact ⟨_, .map .nil r, by simp only [Own.VK]; exact ⟨ht, Own.mapLooks_nil h⟩⟩

end Lists

/-- What the lowering of the operations that compare values needs, where `E` are the datatypes whose
equality it keeps, and `F` those whose values may hold function values: the operations on the sets
of the kinds of `clK` (`el`) and on the maps whose keys are of kinds of `elK` (`get`, `put`,
`merge`, where the map that the merge takes entries from isn't a table) are kept, the input compares values of the kinds of `elK` (`ns`) and those without
function values inside of the kinds of `clK` (`nsFree`), and the lowered program
compares constructions by their arguments (`noEq`). What `Cd` asks of
the elements of sets and the keys of maps is nothing, or that the input finds them distinct
(`coll`). -/
structure KeepsEq (O : Oracle) (Ps P : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes) (E F : Id → Bool) : Prop where
  el : ∀ {k : LK}, clK E F k = true → ElRel O Ps P fun x x' => VH T Cd K C k x x' CT
  get : ∀ {A B : Option Ty} {kk w : LK} {A1 B1 A2 B2 : Ty} {xs xs' : List MapEntry}
    {d d' a a' r : Value} {fuel : Int}, elK E kk = true →
    Has T Cd (.mmap A B kk w) (.MapV A1 B1 xs d) →
    VK K C (.mmap A B kk w) (.MapV A1 B1 xs d) (.MapV A2 B2 xs' d') CT →
    VH T Cd K C kk a a' CT → O.map_get Ps fuel xs a d = .Ok r →
      ∃ r', O.map_get P fuel xs' a' d' = .Ok r' ∧ VH T Cd K C w r r' CT
  put : ∀ {A B : Option Ty} {kk w : LK} {A1 B1 A2 B2 : Ty} {xs xs' ys : List MapEntry}
    {d d' a a' v v' : Value} {fuel : Int}, elK E kk = true →
    Has T Cd (.mmap A B kk w) (.MapV A1 B1 xs d) →
    VK K C (.mmap A B kk w) (.MapV A1 B1 xs d) (.MapV A2 B2 xs' d') CT →
    VH T Cd K C kk a a' CT → VH T Cd K C w v v' CT → map_put O Ps fuel xs a v = .Ok ys →
      Has T Cd (.mmap A B kk w) (.MapV A1 B1 ys d) ∧
        ∃ ys', map_put O P fuel xs' a' v' = .Ok ys' ∧
          VK K C (.mmap A B kk w) (.MapV A1 B1 ys d) (.MapV A2 B2 ys' d') CT
  merge : ∀ {A B A3 B3 : Option Ty} {kk w : LK} {A1 B1 A2 B2 A4 B4 A5 B5 : Ty}
    {ks ks' : List Value} {xs xs' ys ys' rest zs : List MapEntry} {d d' d2 d2' : Value}
    {fuel : Int}, elK E kk = true → tabAt A3 kk = none → Pm (fun a b => VH T Cd K C kk a b CT) ks ks' →
    Has T Cd (.mmap A3 B3 kk w) (.MapV A4 B4 xs d) →
    VK K C (.mmap A3 B3 kk w) (.MapV A4 B4 xs d) (.MapV A5 B5 xs' d') CT →
    Has T Cd (.mmap A B kk w) (.MapV A1 B1 ys d2) →
    VK K C (.mmap A B kk w) (.MapV A1 B1 ys d2) (.MapV A2 B2 ys' d2') CT →
    map_without O Ps fuel ys ks = .Ok rest → map_take O Ps fuel rest ks xs d = .Ok zs →
      Has T Cd (.mmap A B kk w) (.MapV A1 B1 zs d2) ∧
        ∃ rest' zs', map_without O P fuel ys' ks' = .Ok rest' ∧
          map_take O P fuel rest' ks' xs' d' = .Ok zs' ∧
          VK K C (.mmap A B kk w) (.MapV A1 B1 zs d2) (.MapV A2 B2 zs' d2') CT
  ns : ∀ {k : LK} {a b : Value} {fuel : Int}, elK E k = true → Has T Cd k a → Has T Cd k b →
    O.value_eq Ps fuel a b ≠ .Stuck
  nsFree : ∀ {k : LK} {a b : Value} {fuel : Int}, clK E F k = true → contains_function a = false →
    contains_function b = false → Has T Cd k a → Has T Cd k b → O.value_eq Ps fuel a b ≠ .Stuck
  noEq : ∀ c, sort_equality P c = none
  coll : Cd.CollOk O Ps

variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : CMap} {C : Codes} {CT : DCodes} {E F : Id → Bool}

/-- The comparisons of the values of a program without equalities of its own are kept, where the
lowering reads values as they are, and the values of the kinds of functions are closures (`hcl`). -/
theorem keepsEq_plain (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps)
    (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) (hr : C.Plain)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) (hc : Cd.CollOk O Ps) :
    KeepsEq O Ps P K.kinds Cd K C CT E F := by
  have hsE : NoOwnEq E K.kinds Ps := fun c s tps ks h h' => hs c s tps ks h (hF.2.1 s h')
  have hH : EqHalts O Ps K.kinds Cd E F := eqHalts_of hO hE hF (ownHalts_of_noOwn hs) hcl
  have hv : ∀ k v v', VH K.kinds Cd K C k v v' CT ↔ Own.VH K.kinds Cd K C k v v' CT :=
    fun k v v' => and_congr Iff.rfl (vk_own hr)
  refine ⟨fun hk => ?_, fun hk hm rm ha h => ?_, fun hk hm rm ha hv' h => ?_,
    fun hk hA3 hks hx rx hy ry h1 h2 => ?_, fun hk ha hb => veq_ns hO (hH.el hk ha hb),
    fun hk ca cb ha hb => veq_ns hO (hH.free hk ca cb ha hb), hne, hc⟩
  · simp only [hv]
    exact Own.cl_elRel hO hK hE hF hs hne hP hk
  · rw [vk_own hr] at rm
    rw [hv] at ha
    obtain ⟨h1, h2, h3⟩ := Own.map_get_vk hO hK hE hsE hne hP hk hm rm ha
    rw [h1] at h; cases h
    exact ⟨_, h2, (hv _ _ _).mpr h3⟩
  · rw [vk_own hr] at rm
    rw [hv] at ha hv'
    obtain ⟨h1, ys', h2, h3⟩ := Own.map_put_vk hO hK hE hsE hne hP hc hk hm rm ha hv' h
    exact ⟨h1, ys', h2, (vk_own hr).mpr h3⟩
  · rw [vk_own hr] at rx ry
    simp only [hv] at hks
    obtain ⟨h1, r', z', h2, h3, h4⟩ := Own.map_merge_vk hO hK hE hsE hne hP hc hk hA3 hks hx rx hy ry h1 h2
    exact ⟨h1, r', z', h2, h3, (vk_own hr).mpr h4⟩

end Inox.Lowered
