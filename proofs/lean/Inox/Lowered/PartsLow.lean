/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.KindDet
public import Inox.Lowered.CollOps
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The parts of what sets and maps are lowered to

The query names an element of a set and the rest of it, or a key of a map, its value and the rest.
What the set is lowered to is the union of the set of what the element is lowered to and of what the
rest, here the whole set, is lowered to, for elements of every kind of `clK`, function values
included (`set_parts_low`), and that of a map is what the map is lowered to, updated at the key
(`map_parts_low`).
-/

namespace Inox.Lowered.Own

open Inox.Semantics
open Classical

variable {E F J H : Id → Bool} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
variable {O : Oracle} {P : Program}

/-- The element that the expression `a`, of the query, makes a set of: that of an addition to the
set without elements, or that of a let of this one. -/
def oneElem : Expr → Option Expr
  | .SetAdd (.FiniteSet [] _) e => some e
  | .Let x e (.SetAdd (.FiniteSet [] _) (.Variable y)) => if x == y then some e else none
  | _ => none

/-- An addition to the set without elements is the set of one element. -/
theorem oneElem_eval (hO : O.Sound) {A : Asm} {G : Graph} {n : Int} {env : Env} {a e : Expr} {x : Value}
    (h : oneElem a = some e) (hx : FoV x) (he : fevalA A G O P n env e = .Ok x) :
    ∃ U, fevalA A G O P n env a = .Ok (.SetV U [x]) := by
  have h0 : ∀ (env : Env) (U : Ty), fevalA A G O P n env (.FiniteSet [] U) =
      .Ok (.SetV (O.resolve (env_types env) U) []) := fun env U => by
    rw [fevalA]; simp [feval_listA, set_insert_all]
  have h1 : set_insert O P n [] x = .Ok [x] := by
    unfold set_insert
    simp [foV_noClo hx, without_functions, hO.set_contains]
  unfold oneElem at h
  split at h
  · next U e' =>
    cases h
    refine ⟨O.resolve (env_types env) U, ?_⟩
    rw [fevalA]
    simp only [feval_setA, h0, he, set_elems, set_with, h1]
  · next y e' U z =>
    split at h
    · next hyz =>
      cases h
      obtain rfl := beq_iff_eq.mp hyz
      refine ⟨O.resolve (env_types (env_bind env y x)) U, ?_⟩
      rw [fevalA, he]
      dsimp only
      rw [fevalA]
      have hv : fevalA A G O P n (env_bind env y x) (.Variable y) = .Ok x := by
        rw [fevalA]; cases env; simp [env_bind, env_vars, lookup_var]
      simp only [feval_setA, h0, hv, set_elems, set_with, h1]
    · cases h
  · cases h

section
variable (hO : O.Sound)
  (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode J H K C CT)
  (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P)
include hO

/-- The query compares what sets of a kind are lowered to with the set without elements: they are
equal exactly for the set without elements. -/
theorem set_empty_low {A : Option Ty} {ke : LK} {B U V : Ty} {xs as : List Value} {n : Int}
    (h : VK K C (.mset A ke) (.SetV B xs) (.SetV U as) CT) :
    O.value_eq P n (.SetV U as) (.SetV V []) = .Ok (decide (xs = [])) := by
  rw [value_eq_set_c hO.toSoundRest fun _ _ _ h => by cases h]
  congr 1
  rw [decide_eq_decide, canonD_set_eq]
  simp only [VK] at h
  constructor
  · intro h'
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    obtain ⟨a, ha, -⟩ := h.1 x hx
    obtain ⟨_, hy, _⟩ := h'.1 a ha
    cases hy
  · rintro rfl
    refine ⟨fun a ha => ?_, fun _ h => by cases h⟩
    obtain ⟨_, hx, _⟩ := h.2 a ha
    cases hx

include hK hE hF hC hne hP

/-- What a set is lowered to is the union of the set of what one of its elements is lowered to and
of what the set is lowered to elsewhere. -/
theorem set_parts_low {A : Option Ty} {ke : LK} (hk : clK E F ke = true) (hg : codesIn J H ke = true)
    {B U V W : Ty}
    {xs as bs : List Value} {x x' : Value} (hh : Has K.kinds Cd (.mset A ke) (.SetV B xs))
    (hx : x ∈ xs) (h1 : VK K C (.mset A ke) (.SetV B xs) (.SetV U as) CT)
    (h2 : VK K C (.mset A ke) (.SetV B xs) (.SetV V bs) CT) (hr : VK K C ke x x' CT) (n : Int) :
    ∃ zs, set_insert_all O P n [x'] bs = .Ok zs ∧
      O.value_eq P n (.SetV U as) (.SetV W zs) = .Ok true := by
  simp only [VK] at h1 h2
  have hmem : ∀ x ∈ xs, Has K.kinds Cd ke x := by cases hh with | mset h _ _ => exact h
  have hone : ∀ {y a b}, y ∈ xs → VK K C ke y a CT → VK K C ke y b CT → canonD a = canonD b :=
    fun hy ha hb => vk_canon hK hE hF hC hk hg (hmem _ hy) ha hb
  have hsrc : ∀ b ∈ [x'] ++ bs, ∃ y ∈ xs, VK K C ke y b CT := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_singleton.mp hb with rfl; exact ⟨x, hx, hr⟩
    · exact h2.2 b hb
  have heq : ∀ {a b y z}, VK K C ke y a CT → VK K C ke z b CT → EqC2 O P a b :=
    fun ha hb => eqC2_cl hO hK hF hne hP hk ha hb
  obtain ⟨zs, hzs⟩ := insert_all_ok hO (P := P) (fuel := n) (L := [x'] ++ bs) (vs := bs) (xs := [x'])
    (fun a ha b hb => let ⟨_, _, ra⟩ := hsrc a ha; let ⟨_, _, rb⟩ := hsrc b hb
      ⟨_, (heq ra rb).1 n⟩) (fun v hv => List.mem_append.mpr (.inr hv))
    (fun v hv => List.mem_append.mpr (.inl hv))
  obtain ⟨-, hs1, hs2⟩ := insert_all_setOf hO hzs
  refine ⟨zs, hzs, ?_⟩
  have hsz : ∀ z ∈ zs, ∃ y ∈ xs, VK K C ke y z CT := fun z hz => hsrc z (hs1 z hz)
  rw [value_eq_set_c hO.toSoundRest fun a ha b hb =>
    let ⟨_, _, ra⟩ := h1.2 a ha; let ⟨_, _, rb⟩ := hsz b hb
    ⟨(heq ra rb).2 n, (heq ra rb).1 n⟩]
  congr 1
  rw [decide_eq_true_iff, canonD_set_eq]
  constructor
  · intro a ha
    obtain ⟨y, hy, ra⟩ := h1.2 a ha
    obtain ⟨b, hb, rb⟩ := h2.1 y hy
    rcases hs2 b (List.mem_append.mpr (.inr hb)) with hz | ⟨z, hz, e⟩
    · exact ⟨b, hz, hone hy rb ra⟩
    · obtain ⟨w, _, rz⟩ := hsz z hz
      rw [(heq rz rb).1 n] at e
      exact ⟨z, hz, (of_decide_eq_true (Result.Ok.inj e)).trans (hone hy rb ra)⟩
  · intro z hz
    obtain ⟨y, hy, rz⟩ := hsz z hz
    obtain ⟨a, ha, ra⟩ := h1.1 y hy
    exact ⟨a, ha, hone hy ra rz⟩

/-- What a map is lowered to is what it is lowered to elsewhere, updated at what its first key is
lowered to by what the value of the key is lowered to. -/
theorem map_parts_low {A B : Option Ty} {kk kw : LK} (hk : clK E F (.mmap A B kk kw) = true)
    (hg : codesIn J H (.mmap A B kk kw) = true)
    {T1 T2 U1 U2 V1 V2 : Ty} {es as bs : List MapEntry} {a b d a0 b0 a' b' : Value}
    (hh : Has K.kinds Cd (.mmap A B kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d))
    (h1 : VK K C (.mmap A B kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d) (.MapV U1 U2 as a0) CT)
    (h2 : VK K C (.mmap A B kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d) (.MapV V1 V2 bs b0) CT)
    (ha : VK K C kk a a' CT) (hb : VK K C kw b b' CT) (n : Int) :
    ∃ zs, map_put O P n bs a' b' = .Ok zs ∧
      O.value_eq P n (.MapV U1 U2 as a0) (.MapV V1 V2 zs b0) = .Ok true := by
  have hk' := hk
  simp only [clK, Bool.and_eq_true] at hk'
  obtain ⟨⟨hkk, hkA⟩, hkw⟩ := hk'
  have hg' := hg
  simp only [codesIn, Bool.and_eq_true] at hg'
  have hab := h1
  have hbb := h2
  simp only [VK] at h1 h2
  obtain ⟨t1, h1⟩ := h1
  obtain ⟨t2, h2⟩ := h2
  replace h1 := (mapLooks_none (tabAt_countless hkA _)).mp h1
  replace h2 := (mapLooks_none (tabAt_countless hkA _)).mp h2
  have hfa : FoV a := by
    cases hh with
    | mmap hk' _ _ _ _ _ => exact has_foV hE.fo (hk' _ _ (.head _)) (elK_foK hkk)
  have hkeq : ∀ {k k' c c'}, VK K C kk k k' CT → VK K C kk c c' CT →
      O.value_eq P n k' c' = .Ok (decide (canonD k' = canonD c')) := fun r r' =>
    (eqC2_low hO hK hE hne hP hkk r r').1 n
  have hput := map_put_eraseP (O := O) (Ps := P) (fuel := n) (a := a') (v := b') (xs := bs)
    fun k hm => let ⟨_, _, r, _⟩ := h2.2.2.1 k hm; hkeq r ha
  refine ⟨_, hput, ?_⟩
  -- the value of the updated map at every key is that of `bs`
  have hget : ∀ {v es' δ}, VK K C (.mmap A B kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d)
      (.MapV v v es' δ) CT → VK K C kw b (mget es' δ a') CT := by
    intro v es' δ h
    simp only [VK] at h
    replace h := K.looks_inf h hkA
    have := lookRel_get (A := T1) (B := T2) (vk_keepsD hK hE.fo (elK_foK hkk)) (vk_leftD kw)
      (.inr fun c hc => by
        cases hh with
        | mmap hk' _ _ _ _ _ =>
          obtain ⟨w, hm⟩ := entryKeys_mem hc
          exact has_foV hE.fo (hk' _ _ hm) (elK_foK hkk)) h hfa ha
    simpa [mget, keyCls, clsVal, entryKey, entryVal] using this
  have hhb : Has K.kinds Cd kw b := by
    cases hh with | mmap _ hw _ _ _ _ => exact hw _ _ (.head _)
  have hsame : ∀ c, canonD (mget (.MapEntry a' b' :: bs.filter (keyOut a')) b0 c) =
      canonD (mget bs b0 c) := by
    intro c
    rw [mget_put]
    split
    · next hc =>
      rw [mget_congr hc]
      exact vk_canon hK hE hF hC hkw hg'.2 hhb hb (hget (v := V1) (by
        simp only [VK]; exact ⟨t2, (mapLooks_none (tabAt_countless hkA _)).mpr h2⟩))
    · rfl
  have hc : canonD (.MapV V1 V2 (.MapEntry a' b' :: bs.filter (keyOut a')) b0) =
      canonD (.MapV V1 V2 bs b0) := canonD_map_get.mpr ⟨rfl, fun c _ => hsame c⟩
  have hv : ∀ {l : List MapEntry} {δ : Value} {T1 T2 : Ty} {l0 : List MapEntry} {δ0 : Value},
      LookRel (fun x x' => VK K C kk x x' CT) (fun x x' => VK K C kw x x' CT) l0 δ0 l δ →
      ∀ x, (x = δ ∨ ∃ k, MapEntry.MapEntry k x ∈ l) → ∃ y, VK K C kw y x CT := by
    rintro l δ _ _ l0 δ0 h x (rfl | ⟨k, hm⟩)
    · exact ⟨_, h.1⟩
    · exact h.2.2.2 _ _ hm
  have hp := eqC2_map hO (P := P) (A := U1) (B := U2) (A' := V1) (B' := V2) (xs := as) (d := a0)
    (ys := .MapEntry a' b' :: bs.filter (keyOut a')) (e := b0) (CMap.keyTag_keysInf t1 hkA hP)
    (CMap.keyTag_keysInf t2 hkA hP) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  · rw [hp.1 n, hc, vk_canon hK hE hF hC hk hg hh hab hbb]; simp
  · have hs : ∀ x, (x ∈ entryKeys as ∨ x ∈ entryKeys (.MapEntry a' b' :: bs.filter (keyOut a'))) →
        ∃ y, VK K C kk y x CT := by
      rintro x (hx | hx)
      · obtain ⟨y, _, r, _⟩ := h1.2.2.1 x hx; exact ⟨y, r⟩
      · rcases entryKeys_put hx with rfl | hx
        · exact ⟨_, ha⟩
        · obtain ⟨y, _, r, _⟩ := h2.2.2.1 x hx; exact ⟨y, r⟩
    obtain ⟨_, r⟩ := hs x hx
    obtain ⟨_, r'⟩ := hs y hy
    exact eqC2_low hO hK hE hne hP hkk r r'
  · obtain ⟨_, r⟩ := hv (T1 := U1) (T2 := U2) h1 x hx
    obtain ⟨_, r'⟩ : ∃ z, VK K C kw z y CT := by
      rcases hy with rfl | ⟨k, hm⟩
      · exact ⟨_, h2.1⟩
      · rcases List.mem_cons.mp hm with e | hm
        · cases e; exact ⟨_, hb⟩
        · exact h2.2.2.2 _ _ (List.mem_of_mem_filter hm)
    exact eqC2_cl hO hK hF hne hP hkw r r'

end

/-- What an expression gives, compared with another by the equality of the semantics. -/
theorem equals_eval {A : Asm} {G : Graph} {n : Int} {env : Env} {a b : Expr} {v w : Value} {r : Bool}
    (ha : fevalA A G O P n env a = .Ok v) (hb : fevalA A G O P n env b = .Ok w)
    (h : O.value_eq P n v w = .Ok r) :
    fevalA A G O P n env (.Equals a b) = .Ok (.BoolV r) := by
  rw [fevalA, ha, hb]; dsimp only; rw [h]

variable {A : Asm} {G : Graph} {n : Int} {env : Env}

/-- `set_empty_low` of an expression of the query. -/
theorem set_empty_query (hO : O.Sound) {T : Option Ty} {ke : LK} {B V : Ty} {xs : List Value}
    {v' : Value} {q : Expr} (h : VK K C (.mset T ke) (.SetV B xs) v' CT)
    (hq : fevalA A G O P n env q = .Ok v') :
    fevalA A G O P n env (.Equals q (.FiniteSet [] V)) = .Ok (.BoolV (decide (xs = []))) := by
  cases v' <;> try (simp only [VK] at h; done)
  refine equals_eval hq (w := .SetV (O.resolve (env_types env) V) []) ?_ (set_empty_low hO h)
  rw [fevalA]; simp [feval_listA, set_insert_all]

/-- `set_parts_low` of expressions of the query. -/
theorem set_parts_query (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode J H K C CT)
    (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {T : Option Ty} {ke : LK} (hk : clK E F ke = true)
    (hg : codesIn J H ke = true)
    {B : Ty} {xs : List Value} {x x' a b : Value} (hh : Has K.kinds Cd (.mset T ke) (.SetV B xs))
    (hx : x ∈ xs) (h1 : VK K C (.mset T ke) (.SetV B xs) a CT)
    (h2 : VK K C (.mset T ke) (.SetV B xs) b CT) (hr : VK K C ke x x' CT) {q s r e : Expr}
    (hs : oneElem s = some e) (hq : fevalA A G O P n env q = .Ok a)
    (hb : fevalA A G O P n env r = .Ok b) (he : fevalA A G O P n env e = .Ok x') :
    fevalA A G O P n env (.Equals q (.SetUnion s r)) = .Ok (.BoolV true) := by
  cases a <;> try (simp only [VK] at h1; done)
  cases b <;> try (simp only [VK] at h2; done)
  obtain ⟨U, hsv⟩ := oneElem_eval hO hs (cl_foV hF hk hr) he
  obtain ⟨zs, hz, heq⟩ := set_parts_low (W := U) hO hK hE hF hC hne hP hk hg hh hx h1 h2 hr n
  refine equals_eval hq (w := .SetV U zs) ?_ heq
  rw [fevalA]
  simp only [feval_setA, hsv, hb, set_elems, set_with, hz]

/-- The query compares what a map is lowered to with the map without entries of what its default is
lowered to: as equal where the map has no entries. -/
theorem map_empty_query (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode J H K C CT)
    (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {S T : Option Ty} {kk kw : LK}
    (hk : clK E F (.mmap S T kk kw) = true) (hg : codesIn J H (.mmap S T kk kw) = true)
    {T1 T2 V1 V2 : Ty} {es : List MapEntry} {d d' a : Value}
    (hh : Has K.kinds Cd (.mmap S T kk kw) (.MapV T1 T2 es d))
    (h : VK K C (.mmap S T kk kw) (.MapV T1 T2 es d) a CT) (hd : VK K C kw d d' CT) :
    ∃ b, (es = [] → b = true) ∧ ∀ {A : Asm} {G : Graph} {n : Int} {env : Env} {q δ : Expr},
      fevalA A G O P n env q = .Ok a → fevalA A G O P n env δ = .Ok d' →
      fevalA A G O P n env (.Equals q (.FiniteMap [] δ V1 V2)) = .Ok (.BoolV b) := by
  cases a <;> try (simp only [VK] at h; done)
  rename_i U1 U2 xs0 d0
  have ht : K.KeyTag S U1 := by simp only [VK] at h; exact h.1
  -- the comparison reads the type of keys of the first map only
  have h0 : ∀ W2, VK K C (.mmap S T kk kw) (.MapV T1 T2 [] d) (.MapV U1 W2 [] d') CT := fun _ => by
    simp only [VK]; exact ⟨ht, Own.mapLooks_nil hd⟩
  refine ⟨_, fun he => ?_, fun {A G n env q δ} hq hδ => equals_eval hq
    (w := .MapV (O.resolve (env_types env) V1) (O.resolve (env_types env) V2) [] d') ?_
    ((value_eq_map_right hO).trans ((eqC2_cl hO hK hF hne hP hk h (h0 U2)).1 n))⟩
  · subst he
    exact decide_eq_true (vk_canon hK hE hF hC hk hg hh h (h0 U2))
  · rw [fevalA]; simp [feval_map_entriesA, hδ]

/-- `map_parts_low` of expressions of the query. -/
theorem map_parts_query (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : ElCtors E K.kinds) (hF : ClCtors E F K.kinds) (hC : OneCode J H K C CT)
    (hne : ∀ c, sort_equality P c = none) (hP : K.KeysInfIn P) {S T : Option Ty} {kk kw : LK}
    (hk : clK E F (.mmap S T kk kw) = true) (hg : codesIn J H (.mmap S T kk kw) = true)
    {T1 T2 : Ty} {es : List MapEntry}
    {a b d a' b' u w : Value}
    (hh : Has K.kinds Cd (.mmap S T kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d))
    (h1 : VK K C (.mmap S T kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d) u CT)
    (h2 : VK K C (.mmap S T kk kw) (.MapV T1 T2 (.MapEntry a b :: es) d) w CT)
    (ha : VK K C kk a a' CT) (hb : VK K C kw b b' CT) {q r k v : Expr}
    (hq : fevalA A G O P n env q = .Ok u) (hr : fevalA A G O P n env r = .Ok w)
    (hka : fevalA A G O P n env k = .Ok a') (hvb : fevalA A G O P n env v = .Ok b') :
    fevalA A G O P n env (.Equals q (.MapUpdated r k v)) = .Ok (.BoolV true) := by
  cases u <;> try (simp only [VK] at h1; done)
  cases w <;> try (simp only [VK] at h2; done)
  obtain ⟨zs, hz, heq⟩ := map_parts_low hO hK hE hF hC hne hP hk hg hh h1 h2 ha hb n
  refine equals_eval hq (w := .MapV _ _ zs _) ?_ heq
  rw [fevalA]
  simp only [hr, hka, hvb, hz]

end Inox.Lowered.Own
