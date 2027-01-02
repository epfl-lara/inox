/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MapOrder
public import Inox.Joined.CollWit
public import Inox.Joined.ParamTyping
public import Inox.Joined.HasTypeColls
public import Inox.Lowered.TypingOf
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The typing of sets and maps, from their lowerings

Sets and maps that are lowered to one SMT value have the same members or lookups, up to order, so
that they are of the same types: of refined elements, and of refinements over them, whose
predicates type check, as those say the same of values that the typed relation relates.

- `holds_tr`: such a predicate holds of a value where it holds of a related one.
- `coll_canonD`: sets and maps lowered to one SMT value have one normal form.
- `coll_typed`: a value of the normal form of a value of a type of `collTy` is of the type.
- `coll_free`: the values of a type of sets or maps without refinements are of the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.Encoded (IsPrim)
open Smtm SmtEval

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

theorem getE_keyCls {D : List Data} {d k : Value} : ∀ {es : List MapEntry},
    (∀ e ∈ es, (trV D (entKey e) = trV D k ↔ canonD (entKey e) = canonD k)) →
      getE D d k es = clsVal d (keyCls (canonD k) es)
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    have ih := getE_keyCls (d := d) fun e he => h e (.tail _ he)
    have h1 := h _ (.head _)
    simp only [entKey] at h1
    by_cases hk : canonD a = canonD k
    · simp [getE, entKey, entVal, h1.mpr hk, keyCls, entryKey, hk, clsVal, entryVal]
    · simp_all [getE, entKey, keyCls, entryKey, clsVal]

/-! ## The SMT values of sets and maps of any sort -/

/-- A primitive value of the type of an element is of its sort. -/
theorem primEl_hasV {D : List Data} {cs : List Constructor} {ss : List ADTSort} : ∀ {E : Ty},
    primElTy E = true → ∀ {v : Value}, OfTy cs ss E v → HasV D v (erase E)
  | .RefinementType _ T _, h, v, hv => by
    simp only [primElTy] at h
    rw [erase_refinement]
    cases hv with
    | refine hv => exact primEl_hasV h hv
  | .IntegerType, _, v, hv | .BooleanType, _, v, hv => by cases hv; exact trivial
  | .RealType, _, v, hv => by cases hv with | real h => exact h
  | .StringType, _, v, hv => by cases hv with | str h => exact h
  | .BVType _ _, h, v, hv => by cases hv with | bv h => exact ⟨rfl, rfl, h⟩
  | .UnitType, h, _, _ | .CharType, h, _, _ | .FPType _ _, h, _, _ | .RoundingModeType, h, _, _
  | .TypeParameter _, h, _, _ | .TupleType _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .ADTType _ _, h, _, _ | .PropType, h, _, _
  | .PiType _ _, h, _, _ | .SigmaType _ _, h, _, _ => by simp [primElTy] at h

/-- The normal form of a primitive element is the element. -/
theorem primEl_canonD {cs : List Constructor} {ss : List ADTSort} {E : Ty}
    (h : primElTy E = true) {v : Value} (hv : OfTy cs ss E v) : canonD v = v :=
  canonD_prim (primEl_val h hv).2.1

theorem primEl_plain {S : List Id} {E : Ty} (h : primElTy E = true) :
    plainQField S (erase E) = true := by
  induction E using primElTy.induct <;> simp_all [primElTy, plainQField, erase]

theorem primEl_foV {cs : List Constructor} {ss : List ADTSort} {E : Ty}
    (h : primElTy E = true) {v : Value} (hv : OfTy cs ss E v) : FoV v :=
  .prim (primEl_val h hv).2.1

/-- Primitive elements of one SMT value are the same. -/
theorem primEl_trV {D : List Data} (hD : DataOk D) {cs : List Constructor} {ss : List ADTSort}
    {E : Ty} (h : primElTy E = true) {v w : Value} (hv : OfTy cs ss E v) (hw : OfTy cs ss E w)
    (he : trV D v = trV D w) : v = w :=
  trV_inj_plain hD (S := []) rfl v w _ (primEl_plain h) (primEl_hasV h hv) (primEl_hasV h hw) he

/-- Sets of primitive elements, of stored types of any sort, that are one SMT value have the same
members. -/
theorem set_trV_mem {D : List Data} (hD : DataOk D) {cs : List Constructor} {ss : List ADTSort}
    {E : Ty} (hE : primElTy E = true) {A B : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, OfTy cs ss E x) (hy : ∀ y ∈ ys, OfTy cs ss E y)
    (h : trV D (.SetV A xs) = trV D (.SetV B ys)) : ∀ x ∈ xs, x ∈ ys := by
  have hc : ∀ {zs : List Value}, (∀ z ∈ zs, OfTy cs ss E z) →
      ∀ w ∈ zs.map (trV D), __smtx_value_canonical default w = true := by
    intro zs hz w hw
    obtain ⟨z, hm, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD default z _ (primEl_hasV hE (hz z hm))).2
  simp only [trV, trVl_eq, SmtValue.Set.injEq] at h
  have hl := congrArg smt_map_default_leaf h
  rw [setOf_leaf, setOf_leaf, SmtMap.default.injEq] at hl
  rw [hl.1] at h
  intro x hm
  obtain ⟨y, hym, e⟩ := List.mem_map.mp
    ((setOf_inj default _ (hc hx) (hc hy) h (trV D x)).mp (List.mem_map_of_mem hm))
  exact primEl_trV hD hE (hx x hm) (hy y hym) e.symm ▸ hym

/-- An entry of distinct keys that are their normal forms is the one of the class of its key. -/
theorem clsVal_of_nodup {d k w : Value} : ∀ {es : List MapEntry}, (map_keys es).Nodup →
    (∀ a b, MapEntry.MapEntry a b ∈ es → canonD a = a) → MapEntry.MapEntry k w ∈ es →
      clsVal d (keyCls (canonD k) es) = w
  | .MapEntry a b :: es, hn, hc, hm => by
    simp only [map_keys, List.nodup_cons] at hn
    have ha := hc a b (.head _)
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      simp [keyCls, entryKey, clsVal, entryVal]
    · have hk := hc k w (.tail _ hm)
      have hne : a ≠ k := fun e => hn.1 (e ▸ mem_keys.mpr ⟨w, hm⟩)
      have ih := clsVal_of_nodup (d := d) hn.2 (fun a b h => hc a b (.tail _ h)) hm
      have : ¬ canonD a = canonD k := by rwa [ha, hk]
      simpa [keyCls, entryKey, this] using ih

/-- A reduced fraction is that of a rational number. -/
theorem rat_of_ok {n d : Int} (h : RealOk n d) : ∃ q : ℚ, n = q.num ∧ d = q.den := by
  obtain ⟨h0, hg⟩ := h
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  exact ⟨⟨n, d.toNat, by omega, by exact_mod_cast hg⟩, rfl, hd⟩

/-- Primitive values of a kind that are one SMT value are the same. -/
theorem ofV_trV_inj {D : List Data} {p : PK} {a b : Value} (ha : p.ofV a) (hb : p.ofV b)
    (h : trV D a = trV D b) : a = b := by
  cases p with
  | real =>
    obtain ⟨n, d, rfl, hn⟩ := ha
    obtain ⟨n', d', rfl, hn'⟩ := hb
    obtain ⟨q, rfl, rfl⟩ := rat_of_ok hn
    obtain ⟨q', rfl, rfl⟩ := rat_of_ok hn'
    simp only [trV, ratOf_num_den, SmtValue.Real.injEq] at h
    rw [show q = q' by simpa [SmtEval.native_rat_to_real] using h]
  | str =>
    obtain ⟨xs, rfl, hx⟩ := ha
    obtain ⟨ys, rfl, hy⟩ := hb
    simp only [trV, SmtValue.Seq.injEq] at h
    rw [str_inj xs ys hx hy h]
  | bv s w =>
    obtain ⟨x, rfl, -⟩ := ha
    obtain ⟨y, rfl, -⟩ := hb
    simp_all [trV]
  | _ =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    simp_all [trV]

/-- The sort of a type that counts as infinite where some datatypes do (`countlessW`) is no sort of
the tables of Logos (`finKey`). -/
theorem finKey_trT_of_countlessW {W : Id → Bool} {D : List Data} :
    ∀ {X : Ty}, countlessW W X = true → finKey (trT D X) = false := by
  intro X h
  cases X <;> first
    | rfl
    | (simp only [trT]; split <;> rfl)
    | (simp [countlessW] at h)
    | (cases ‹List Ty› <;> first | rfl | (simp only [trT]; split <;> rfl))

/-- Maps of primitive keys and values that are lowered to maps of one SMT value have one normal
form. -/
theorem map_trV_canonD {D : List Data} (hD : DataOk D) {cs : List Constructor} {ss : List ADTSort}
    {K : CMap} {C : Codes} {CT CT' : DCodes} {E F : Ty} (hE : primKeyTy E = true)
    (hF : primElTy F = true) {p q : PK} (hp : p.ty = erase E) {A0 B0 : Option Ty}
    (hA0 : A0.any countless = true)
    (hkf : ∀ T A', K.keyTy T A' → countless T = true → finKey (trT D (erase A')) = false)
    {A B A' B' : Ty} {xs ys : List MapEntry} {d e u' v' : Value}
    (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → OfTy cs ss E a ∧ OfTy cs ss F b)
    (hy : ∀ a b, MapEntry.MapEntry a b ∈ ys → OfTy cs ss E a ∧ OfTy cs ss F b)
    (hd : OfTy cs ss F d) (he : OfTy cs ss F e)
    (h1 : VK K C (.mmap A0 B0 p.lk q.lk) (.MapV A B xs d) u' CT)
    (h2 : VK K C (.mmap A0 B0 p.lk q.lk) (.MapV A' B' ys e) v' CT')
    (h : trV D u' = trV D v') : canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e) := by
  obtain ⟨a1, b1, us, d1, rfl⟩ : ∃ a b es d, u' = .MapV a b es d := by
    cases u' <;> simp only [VK] at h1; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨a2, b2, vs, d2, rfl⟩ : ∃ a b es d, v' = .MapV a b es d := by
    cases v' <;> simp only [VK] at h2; exact ⟨_, _, _, _, rfl⟩
  have ht := Lowered.tabAt_countless hA0 p.lk
  have hfin : ∀ {CT : DCodes} {a b a' b' : Ty} {zs ws : List MapEntry} {f f' : Value},
      (∀ a b, MapEntry.MapEntry a b ∈ zs → OfTy cs ss E a ∧ OfTy cs ss F b) → OfTy cs ss F f →
      VK K C (.mmap A0 B0 p.lk q.lk) (.MapV a b zs f) (.MapV a' b' ws f') CT →
      finKey (trT D (erase a')) = false := by
    intro CT a b a' b' zs ws f f' hz hf hv
    obtain ⟨T, hT, hc⟩ := (Option.any_eq_true _ _).mp hA0
    exact hkf T _ (keyTag_of_prims (fun a b hm => ⟨(primEl_val (primKeyTy_spec hE).1 (hz a b hm).1).2.1,
      (primEl_val hF (hz a b hm).2).2.1⟩) (primEl_val hF hf).2.1 hv T hT) hc
  have hf1 := hfin hx hd h1
  have hf2 := hfin hy he h2
  replace h1 := lookRel_of_prims (PK.lk_primLike p) (PK.lk_primLike q)
    (fun a b hm => ⟨(primEl_val (primKeyTy_spec hE).1 (hx a b hm).1).2.1,
      (primEl_val hF (hx a b hm).2).2.1⟩) (primEl_val hF hd).2.1 ht h1
  replace h2 := lookRel_of_prims (PK.lk_primLike p) (PK.lk_primLike q)
    (fun a b hm => ⟨(primEl_val (primKeyTy_spec hE).1 (hy a b hm).1).2.1,
      (primEl_val hF (hy a b hm).2).2.1⟩) (primEl_val hF he).2.1 ht h2
  simp only [trV, SmtValue.Map.injEq] at h
  rw [mapV_inf hf1, mapV_inf hf2] at h
  have hE' := (primKeyTy_spec hE).1
  have hpE : ∀ {a : Value}, OfTy cs ss E a → p.ofV a := by
    intro a ha
    cases ha <;> simp only [primKeyTy, primElTy, Bool.false_eq_true] at hE <;>
      simp only [erase] at hp <;> cases p <;> simp only [PK.ty, reduceCtorEq] at hp
    case real h => obtain ⟨q, rfl, rfl⟩ := h; exact ⟨_, _, rfl, rat_canon q⟩
    case str h => exact ⟨_, rfl, h⟩
    case bv h _ _ => cases hp; exact ⟨_, rfl, h⟩
    all_goals exact ⟨_, rfl⟩
  have ke : ∀ {CT : DCodes}, KeepsD (fun x x' => VK K C p.lk x x' CT) := by
    intro CT a a' b b' _ _ ha hb
    rw [(vk_pk.mp ha).2, (vk_pk.mp hb).2]
  have le : ∀ {CT : DCodes}, LeftD (fun x x' => VK K C q.lk x x' CT) :=
    fun x y x' hr hc =>
      vk_pk.mpr (own_vk_pk.mp (Own.vk_leftD (K := K) (C := C) (CT := CT) _ x y x' (own_vk_pk.mpr (vk_pk.mp hr)) hc))
  -- each of the maps finds at a key what the one that it is lowered to finds
  have find : ∀ {CT : DCodes} {zs ws : List MapEntry} {f f1 : Value},
      (∀ a b, MapEntry.MapEntry a b ∈ zs → OfTy cs ss E a ∧ OfTy cs ss F b) → OfTy cs ss F f →
      LookRel (fun x x' => VK K C p.lk x x' CT) (fun x x' => VK K C q.lk x x' CT) zs f ws f1 →
      ∀ a, OfTy cs ss E a → getE D f1 a ws = mget zs f a ∧ OfTy cs ss F (mget zs f a) := by
    intro CT zs ws f f1 hz hf hr a ha
    have hg := (vk_pk.mp (lookRel_get (A := .IntegerType) (B := .IntegerType) ke le (.inr fun b hb => by
      obtain ⟨w, hm⟩ := entryKeys_mem hb
      exact primEl_foV hE' (hz b w hm).1) hr (primEl_foV hE' ha) (vk_pk.mpr ⟨hpE ha, rfl⟩))).2
    refine ⟨?_, ?_⟩
    · rw [← hg, mget]
      refine getE_keyCls fun z hzm => ?_
      obtain ⟨b, w⟩ := z
      obtain ⟨c, -, hc, -⟩ := hr.2.2.1 b (mem_entryKeys hzm)
      obtain ⟨hc, rfl⟩ := vk_pk.mp hc
      simp only [entKey]
      exact ⟨fun h => by rw [ofV_trV_inj hc (hpE ha) h],
        fun h => by rw [canonD_prim_eq (isPrim_ofV hc) h]⟩
    · rcases mget_mem zs f a with h | ⟨b, hm, -⟩
      · rw [h]; exact hf
      · exact (hz _ _ hm).2
  have hl := congrArg smt_map_default_leaf h
  rw [mapOf_leaf, mapOf_leaf, SmtMap.default.injEq, (vk_pk.mp h1.1).2, (vk_pk.mp h2.1).2] at hl
  obtain rfl := primEl_trV hD hF hd he hl.2
  refine canonD_map_get.mpr ⟨rfl, fun a ha => ?_⟩
  have haE : OfTy cs ss E a := by
    rcases ha with ha | ha <;> obtain ⟨w, hm⟩ := entryKeys_mem ha
    exacts [(hx a w hm).1, (hy a w hm).1]
  obtain ⟨g1, t1⟩ := find hx hd h1 a haE
  obtain ⟨g2, t2⟩ := find hy hd h2 a haE
  have hget : trV D (getE D d1 a us) = trV D (getE D d2 a vs) := by
    rw [trV_getE, trV_getE, ← mapOf_lookup_any, ← mapOf_lookup_any, h]
  rw [g1, g2] at hget
  rw [primEl_trV hD hF t1 t2 hget]

/-! ## The types -/

section Typing
variable {O : Oracle}

/-- A predicate that type checks (`tcE`), of its variable alone, and holds of a value holds of the values that
the typed relation relates it to, both of values that the semantics admits. -/
theorem holds_tr (hO : O.Sound) (hTW : O.Answered) {P : Program} [KeepsAdmitted O P]
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {vars : List Binding} {x : Id} {B : Ty}
    {p : Expr} (hp : tcE (pCs P) (pSs P) GT [] [(x, B)] p = some .BooleanType)
    (hfv : ∀ z, occurs_free z p = true → (ibVarTy [(x, B)] z).isSome = true) {a b : Value}
    (ha : TCV O P (erase B) a) (hb : TCV O P (erase B) b)
    (hab : TRq (· = O) P (some (selfLeaf (.admitted O P) P)) (erase B) a b)
    (hlam : lamsPure (pCs P) (pSs P) GT [] [(x, B)] p = true) (h : O.holds P (env_bind (.Env [] vars) x a) p = true) :
    O.holds P (env_bind (.Env [] vars) x b) p = true := by
  rw [(hTW.so hO).holds _ _ _ (hTW.wf (q := .holds _ _ _) h)] at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hvh⟩ := h
  have hx : ∀ z, (ibVarTy [(x, B)] z).isSome = true → z = x := fun z hz => by
    by_cases e : z = x
    · exact e
    · simp [ibVarTy, e] at hz
  have hB : ∀ c, CtxBound [(x, B)] (.Binding x c :: vars) p := fun c z hz =>
    ⟨fun h => ⟨c, by rw [hx z h]; simp [lookup_var]⟩, fun _ => hfv z hz⟩
  have hE : ∀ c, TCV O P (erase B) c → leafEnv (some (selfLeaf (.admitted O P) P)) [(x, B)] (.Binding x c :: vars) :=
    fun c hc => leafEnv_ask.2 fun z T d hz hd => by
      obtain rfl := hx z (by rw [hz]; rfl)
      simp only [ibVarTy, ite_true, Option.some.injEq] at hz
      simp only [lookup_var, dite_true, Result.Ok.injEq] at hd
      subst hz hd
      exact hc
  have hl := selfLeaf_ok (A := .admitted O P) (P := P) hO.toSoundRest (callMono_of_sound hO)
  have hal : AsmAlike O P := AsmsAlike.asms (O := O) (P := P) hTW.consistentC
  have hA := @hal (.admitted O P) (· = O) (selfLeaf (.admitted O P) P) inferInstance inferInstance rfl hl rfl
  have hparts := fun r => Takes.parts (l := some (selfLeaf (.admitted O P) P)) (A := .admitted O P) (P := P) (GT := GT) (σ := [])
    (Γ := [(x, B)]) (e := p) (KeepsAdmitted.lamsOk hO hGT hlam) r
  obtain ⟨N, w, hw, hN⟩ := tr_congr_leaf (Ws := (· = O)) rfl hO.toSoundRest (callMono_of_sound hO) hl hA n GT hGT
    [] _ p _ [] _ _ hp (tenv_cons (tenv_nil _ _) x hab) tyAgree_nil
    (Takes.tysOk (A := .admitted O P) (tysOk_nil (P := P)))
    ⟨fun _ _ => ⟨⟨hB a, hB b⟩, ⟨hE a ha, hE b hb⟩, ⟨[], [], .Binding x a :: vars, .Binding x b :: vars⟩,
      ⟨rfl, rooted_self, rooted_self⟩, hparts _ (.inr tysOk_nil)⟩⟩ v hv
  obtain ⟨hvw, hb⟩ := tr_scalar hw (.inr (.inl rfl))
  subst hvw
  have hw := hN N (Int.le_refl _)
  cases w <;> simp [baseV] at hb
  simp only [value_holds] at hvh
  subst hvh
  exact hTW.holds_of_eval_true hO hw

variable (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {vars : List Binding}

theorem primEl_key {E : Ty} : primElTy E = true → keyTy (erase E) = true := by
  intro h
  induction E using primElTy.induct <;> simp_all [primElTy, keyTy, erase]

include hO hTW

/-- Primitive values are distinct for the semantics where they are. -/
theorem primEl_distinct {E : Ty} (hE : primElTy E = true) {xs : List Value}
    (hx : ∀ x ∈ xs, OfTy R.ctors R.sorts E x)
    (hn : (∀ x ∈ xs, Inox.Simplified.eqPrim x = true) → xs.Nodup) :
    ∃ fuel, distinct_values O R.program fuel xs = .Ok true :=
  ⟨0, (distinct_key hO (P := R.program) (primEl_key hE) (primEl_fo hE)
    fun x hm => (primEl_val hE (hx x hm)).1).mpr (hn fun x hm => (primEl_val hE (hx x hm)).2.2)⟩

/-- A set of a type for `OfTy`, whose elements are of their type, is of the type. -/
theorem has_type_set_of {E : Ty} (hE : primElTy E = true) {b : Ty} {xs : List Value}
    (hv : OfTy R.ctors R.sorts (.SetType E) (.SetV b xs))
    (h : ∀ x ∈ xs, O.has_type R.program (.Env [] vars) x E = true) :
    O.has_type R.program (.Env [] vars) (.SetV b xs) (.SetType E) = true := by
  cases hv with
  | set hx he hn =>
  refine (has_type_set hO hTW).mpr ⟨_, _, rfl, ?_, h, primEl_distinct hO hTW hE hx hn⟩
  rw [env_types, resolve_empty hO]; exact he

/-- A map of a type for `OfTy`, whose keys, values and default are of their types, is of the
type. -/
theorem has_type_map_of {K V : Ty} (hK : primElTy K = true) {a b : Ty} {es : List MapEntry}
    {d : Value} (hv : OfTy R.ctors R.sorts (.MapType K V) (.MapV a b es d))
    (hd : O.has_type R.program (.Env [] vars) d V = true)
    (h : ∀ k w, MapEntry.MapEntry k w ∈ es → O.has_type R.program (.Env [] vars) k K = true ∧
      O.has_type R.program (.Env [] vars) w V = true) :
    O.has_type R.program (.Env [] vars) (.MapV a b es d) (.MapType K V) = true := by
  cases hv with
  | map hk hw _ hek hew hn =>
  refine (has_type_map hO hTW).mpr ⟨_, _, _, _, rfl, ?_, ?_, hd, h,
    primEl_distinct hO hTW hK (fun k hm => ?_) hn⟩
  · rw [env_types, resolve_empty hO]; exact hek
  · rw [env_types, resolve_empty hO]; exact hew
  · obtain ⟨w, hm⟩ := mem_keys.mp hm
    exact hk k w hm

/-- The values of a type of sets or maps without refinements are of the type. -/
theorem coll_free {T : Ty} (hT : freeColl T = true) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    O.has_type R.program (.Env [] vars) v T = true := by
  cases T with
  | SetType E =>
    obtain ⟨hE, ha⟩ := primKeyTy_spec (by simpa only [freeColl] using hT)
    cases hv with
    | set hx he hn =>
    exact has_type_set_of hO hTW hE (.set hx he hn) fun x hm => has_type_arg hO hTW (hx x hm) (ha _ _)
  | MapType K V =>
    simp only [freeColl, Bool.and_eq_true] at hT
    obtain ⟨hK, ha⟩ := primKeyTy_spec hT.1
    obtain ⟨-, hb⟩ := primKeyTy_spec hT.2
    cases hv with
    | map hk hw hd hek hew hn =>
    exact has_type_map_of hO hTW hK (.map hk hw hd hek hew hn) (has_type_arg hO hTW hd (hb _ _))
      fun k w hm => ⟨has_type_arg hO hTW (hk k w hm) (ha _ _), has_type_arg hO hTW (hw k w hm) (hb _ _)⟩
  | _ => simp [freeColl] at hT

/-- The values of a type of `freeArg` are of the type. -/
theorem has_type_free {T : Ty} (hT : freeArg R.ctors R.sorts T = true) {v : Value}
    (hv : OfTy R.ctors R.sorts T v) : O.has_type R.program (.Env [] vars) v T = true := by
  rcases Bool.or_eq_true _ _ ▸ hT with hT | hT
  · exact has_type_arg hO hTW hv hT
  · exact coll_free hO hTW hT hv

omit hO hTW [KeepsAdmitted O R.program] in
/-- Values of a type of `collTy` of the same normal form are related. -/
theorem coll_tr {P : Program} {Ws : Oracle → Prop} {l : Leaf} {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool}
    {Tk : Id → List Ty → Option (Id × List LK)} {E : Id → Bool} (hR : RichIn ds (pCs P) (pSs P) Tk E fo)
    [EqsTyped P A] (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) (hfk : ∀ T, fo T = true → FoKeysB P (erase T)) :
    ∀ {T : Ty}, collTy gt (pCs P) (pSs P) T = true → argL S A τ ds fo T = true →
    ∀ {x y : Value}, OfTy (pCs P) (pSs P) T x → OfTy (pCs P) (pSs P) T y → canonD x = canonD y →
      TRq Ws P l (erase T) x y
  | .RefinementType _ T _, hT, h, x, y, hx, hy, hc => by
    simp only [collTy, Bool.and_eq_true] at hT
    simp only [argL] at h
    cases hx with
    | refine hx => cases hy with
      | refine hy => rw [erase_refinement]; exact coll_tr hR hS hfo hfk hT.1.1 h hx hy hc
  | .SetType _, _, h, x, y, hx, hy, hc =>
    .perm (argL_fo hfo h (by simp) (by simp) (by simp) (by simp))
      (hfk _ (by simp only [argL, Bool.and_eq_true] at h; exact h.1.2)).keys (argL_val hR hS _ h hx).1
      (argL_val hR hS _ h hy).1 hc
  | .MapType _ _, _, h, x, y, hx, hy, hc =>
    .perm (argL_fo hfo h (by simp) (by simp) (by simp) (by simp))
      (hfk _ (by simp only [argL, Bool.and_eq_true] at h; exact h.1.1.2)).keys (argL_val hR hS _ h hx).1
      (argL_val hR hS _ h hy).1 hc

/-- A value of a type of `collTy`, without its refinements, is of the type where a value of its
normal form is. -/
theorem coll_typed (hG : ∀ e, GTSub R.program (R.stepGt e)) {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} {Tk : Id → List Ty → Option (Id × List LK)} {E : Id → Bool}
    (hR : RichIn ds R.ctors R.sorts Tk E fo)
    (hfo : ∀ T, fo T = true → FoTy R.program (erase T)) (hfk : ∀ T, fo T = true → FoKeysB R.program (erase T))
    [EqsTyped R.program A] (hS : S.all (plainSort R.ctors R.sorts S A) = true) : ∀ {T : Ty}, argL S A τ ds fo T = true →
    collTy R.stepGt R.ctors R.sorts T = true → ∀ {u v : Value}, OfTy R.ctors R.sorts T u →
      OfTy R.ctors R.sorts T v → canonD u = canonD v →
      O.has_type R.program (.Env [] vars) u T = true → O.has_type R.program (.Env [] vars) v T = true
  | .RefinementType x B p, hA, hT, u, v, hu, hv, hc, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    obtain ⟨⟨hT1, hlam⟩, hT2⟩ := hT
    simp only [argL] at hA
    cases hu with
    | refine hu => cases hv with
      | refine hv =>
      rw [has_type_ref hO hTW] at h ⊢
      refine ⟨coll_typed hG hR hfo hfk hS hA hT1 hu hv hc h.1, ?_⟩
      have hp := hT2
      split at hp
      · next hp' =>
        obtain ⟨GT', hGT, hag⟩ := hG p
        simp only [List.all_eq_true] at hp
        have hB := coll_typed hG hR hfo hfk hS hA hT1 hu hv hc h.1
        exact holds_tr hO hTW hGT (tcE_mono hag _ _ _ hp') (fun z hz => hp z (fvE_sound p hz))
          (argL_tcva (P := R.program) hR hS hfo B hA hu (hasColls_of_has_type hO hTW h.1)).1
          (argL_tcva (P := R.program) hR hS hfo B hA hv (hasColls_of_has_type hO hTW hB)).1
          (coll_tr (P := R.program) hR hS hfo hfk hT1 hA hu hv hc) (lamsPure_mono (P := R.program) hag hp' hlam) h.2
      · cases hp
  | .SetType E, _, hT, u, v, hu, hv, hc, h => by
    have hE : primElTy E = true := by simpa only [collTy] using hT
    cases hu with
    | set hx he hn => cases hv with
      | set hy he' hn' =>
      obtain ⟨_, _, e, _, hxs, _⟩ := (has_type_set hO hTW).mp h
      cases e
      refine has_type_set_of hO hTW hE (.set hy he' hn') fun y hm => ?_
      obtain ⟨x, hxm, e⟩ := (canonD_set_eq.mp hc).2 y hm
      rw [primEl_canonD hE (hx x hxm), primEl_canonD hE (hy y hm)] at e
      exact e ▸ hxs x hxm
  | .MapType K V, _, hT, u, v, hu, hv, hc, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    obtain ⟨hK, ha⟩ := primKeyTy_spec hT.1.1
    cases hu with
    | map hk hw hd hek hew hn => cases hv with
      | map hk' hw' hd' hek' hew' hn' =>
      obtain ⟨_, _, _, _, e, _, _, hdt, hxs, _⟩ := (has_type_map hO hTW).mp h
      cases e
      obtain ⟨hde, hcl⟩ := canonD_map_cls.mp hc
      rw [primEl_canonD hT.2 hd, primEl_canonD hT.2 hd'] at hde
      subst hde
      refine has_type_map_of hO hTW hK (.map hk' hw' hd' hek' hew' hn') hdt fun k w hm =>
        ⟨has_type_arg hO hTW (hk' k w hm) (ha _ _), ?_⟩
      have mem : ∀ {κ : Value} {zs : List MapEntry} {δ : Value}, clsVal δ (keyCls κ zs) = δ ∨
          ∃ a, MapEntry.MapEntry a (clsVal δ (keyCls κ zs)) ∈ zs := by
        intro κ zs δ
        cases hz : keyCls κ zs with
        | nil => exact .inl rfl
        | cons z l =>
          obtain ⟨a, b⟩ := z
          have : MapEntry.MapEntry a b ∈ keyCls κ zs := by rw [hz]; exact .head _
          exact .inr ⟨a, (List.mem_filter.mp this).1⟩
      have hnd := hn' fun x hx => by
        obtain ⟨y, hy⟩ := mem_keys.mp hx
        exact (primEl_val hK (hk' x y hy)).2.2
      have hw1 := fun δ => clsVal_of_nodup (d := δ) hnd
        (fun a b hab => primEl_canonD hK (hk' a b hab)) hm
      have := hcl (canonD k)
      rw [hw1, primEl_canonD hT.2 (hw' k w hm)] at this
      rcases mem (κ := canonD k) with e | ⟨a, ha⟩
      · rw [e, primEl_canonD hT.2 hd] at this
        exact this ▸ hdt
      · rw [primEl_canonD hT.2 (hw _ _ ha)] at this
        exact this ▸ (hxs _ _ ha).2
  | .IntegerType, _, h, _, _, _, _, _, _ | .BooleanType, _, h, _, _, _, _, _, _
  | .UnitType, _, h, _, _, _, _, _, _ | .CharType, _, h, _, _, _, _, _, _
  | .RealType, _, h, _, _, _, _, _, _ | .StringType, _, h, _, _, _, _, _, _
  | .BVType _ _, _, h, _, _, _, _, _, _ | .FPType _ _, _, h, _, _, _, _, _, _
  | .RoundingModeType, _, h, _, _, _, _, _, _ | .TypeParameter _, _, h, _, _, _, _, _, _
  | .TupleType _, _, h, _, _, _, _, _, _ | .BagType _, _, h, _, _, _, _, _, _
  | .FunctionType _ _, _, h, _, _, _, _, _, _ | .ADTType _ _, _, h, _, _, _, _, _, _
  | .PropType, _, h, _, _, _, _, _, _ | .PiType _ _, _, h, _, _, _, _, _, _
  | .SigmaType _ _, _, h, _, _, _, _, _, _ => by simp [collTy] at h

omit hO in
/-- The primitive elements that Inox types are of their type for `OfTy`. -/
theorem primEl_typed_ofTy (hO : O.Sound) {E : Ty} (hE : primElTy E = true) {v : Value}
    (h : O.has_type R.program (.Env [] vars) v E = true) : OfTy R.ctors R.sorts E v :=
  ofTy_of_typed (b := true) hO hTW (P := R.program) (by
    clear h
    induction E using primElTy.induct <;> simp_all [primElTy, erase, tcvTyC]) h

/-- The sets and maps that Inox types are of their type for `OfTy`. -/
theorem coll_typed_ofTy : ∀ {T : Ty}, collTy R.stepGt R.ctors R.sorts T = true → ∀ {v : Value},
    O.has_type R.program (.Env [] vars) v T = true → OfTy R.ctors R.sorts T v
  | .RefinementType x B p, hT, v, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    exact .refine (coll_typed_ofTy hT.1.1 ((has_type_ref hO hTW).mp h).1)
  | .SetType E, hT, v, h => by
    have hE : primElTy E = true := by simpa only [collTy] using hT
    obtain ⟨b, xs, rfl, hb, hx, f, hd⟩ := (has_type_set hO hTW).mp h
    rw [env_types, resolve_empty hO] at hb
    exact .set (fun x hm => primEl_typed_ofTy hTW hO hE (hx x hm)) hb
      fun hp => nodup_of_distinct_values hO hd hp
  | .MapType K V, hT, v, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    have hK := (primKeyTy_spec hT.1.1).1
    obtain ⟨a, b, xs, d, rfl, ha, hb, hdt, hx, f, hd⟩ := (has_type_map hO hTW).mp h
    rw [env_types, resolve_empty hO] at ha hb
    exact .map (fun k w hm => primEl_typed_ofTy hTW hO hK (hx k w hm).1)
      (fun k w hm => primEl_typed_ofTy hTW hO hT.2 (hx k w hm).2)
      (primEl_typed_ofTy hTW hO hT.2 hdt) ha hb fun hp => nodup_of_distinct_values hO hd hp
  | .IntegerType, h, _, _ | .BooleanType, h, _, _ | .UnitType, h, _, _ | .CharType, h, _, _
  | .RealType, h, _, _ | .StringType, h, _, _ | .BVType _ _, h, _, _ | .FPType _ _, h, _, _
  | .RoundingModeType, h, _, _ | .TypeParameter _, h, _, _ | .TupleType _, h, _, _
  | .BagType _, h, _, _ | .FunctionType _ _, h, _, _ | .ADTType _ _, h, _, _ | .PropType, h, _, _
  | .PiType _ _, h, _, _ | .SigmaType _ _, h, _, _ => by simp [collTy] at h

end Typing

/-- The sets and maps of a type of `collTy` that are lowered to one SMT value have one normal
form. -/
theorem coll_canonD {D : List Data} (hD : DataOk D) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    {cs : List Constructor}
    {ss : List ADTSort} {τ : List (Id × Id)} {ds : Insts} {K : CMap}
    {C : Codes} {CT CT' : DCodes}
    (hkf : ∀ T A', K.keyTy T A' → countless T = true → finKey (trT D (erase A')) = false) :
    ∀ {T : Ty}, collTy gt cs ss T = true → ∀ {u v u' v' : Value}, OfTy cs ss T u → OfTy cs ss T v →
      VK K C (valK τ ds T) u u' CT → VK K C (valK τ ds T) v v' CT' → trV D u' = trV D v' →
      canonD u = canonD v
  | .RefinementType x B p, hT, u, v, u', v', hu, hv, h1, h2, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    simp only [valK] at h1 h2
    cases hu with
    | refine hu => cases hv with
      | refine hv => exact coll_canonD hD hkf hT.1.1 hu hv h1 h2 h
  | .SetType E, hT, u, v, u', v', hu, hv, h1, h2, h => by
    have hE : primElTy E = true := by simpa only [collTy] using hT
    obtain ⟨p, hp, -⟩ := primEl_ek (τ := τ) (ds := ds) hE
    simp only [valK, ekOf, hp, Option.map_some, Option.getD_some] at h1 h2
    cases hu with
    | set hx => cases hv with
      | set hy =>
      cases u' <;> simp only [VK] at h1
      cases v' <;> simp only [VK] at h2
      have low : ∀ {CT : DCodes} {xs xs' : List Value}, Pm (fun x x' => VK K C p.lk x x' CT) xs xs' →
          ∀ x, x ∈ xs ↔ x ∈ xs' := by
        intro CT xs xs' hm x
        constructor
        · intro hx
          obtain ⟨y, hy, e⟩ := hm.1 x hx
          exact (vk_pk.mp e).2 ▸ hy
        · intro hx
          obtain ⟨y, hy, e⟩ := hm.2 x hx
          exact (vk_pk.mp e).2 ▸ hy
      have hx' := fun x hm => hx x ((low h1 x).mpr hm)
      have hy' := fun x hm => hy x ((low h2 x).mpr hm)
      exact canonD_set_eq.mpr ⟨fun x hm => ⟨x, (low h2 x).mpr
        (set_trV_mem hD hE hx' hy' h x ((low h1 x).mp hm)), rfl⟩, fun x hm => ⟨x, (low h1 x).mpr
        (set_trV_mem hD hE hy' hx' h.symm x ((low h2 x).mp hm)), rfl⟩⟩
  | .MapType A B, hT, u, v, u', v', hu, hv, h1, h2, h => by
    simp only [collTy, Bool.and_eq_true] at hT
    obtain ⟨p, hp, hpt⟩ := primEl_ek (τ := τ) (ds := ds) (primKeyTy_spec hT.1.1).1
    obtain ⟨q, hq, -⟩ := primEl_ek (τ := τ) (ds := ds) hT.2
    simp only [valK, ekOf, hp, hq, hT.1.2, Option.getD_some] at h1 h2
    cases hu with
    | map hk hw hd => cases hv with
      | map hk' hw' hd' =>
      exact map_trV_canonD hD hT.1.1 hT.2 hpt (by simpa using hT.1.2) hkf (fun a b hm => ⟨hk a b hm, hw a b hm⟩)
        (fun a b hm => ⟨hk' a b hm, hw' a b hm⟩) hd hd' h1 h2 h
  | .IntegerType, h, _, _, _, _, _, _, _, _, _ | .BooleanType, h, _, _, _, _, _, _, _, _, _
  | .UnitType, h, _, _, _, _, _, _, _, _, _ | .CharType, h, _, _, _, _, _, _, _, _, _
  | .RealType, h, _, _, _, _, _, _, _, _, _ | .StringType, h, _, _, _, _, _, _, _, _, _
  | .BVType _ _, h, _, _, _, _, _, _, _, _, _ | .FPType _ _, h, _, _, _, _, _, _, _, _, _
  | .RoundingModeType, h, _, _, _, _, _, _, _, _, _ | .TypeParameter _, h, _, _, _, _, _, _, _, _, _
  | .TupleType _, h, _, _, _, _, _, _, _, _, _ | .BagType _, h, _, _, _, _, _, _, _, _, _
  | .FunctionType _ _, h, _, _, _, _, _, _, _, _, _ | .ADTType _ _, h, _, _, _, _, _, _, _, _, _
  | .PropType, h, _, _, _, _, _, _, _, _, _ | .PiType _ _, h, _, _, _, _, _, _, _, _, _
  | .SigmaType _ _, h, _, _, _, _, _, _, _, _, _ => by simp [collTy] at h

/-- The typing symbol of a type of `collTy`, at the lowering of a value of the type without its
refinements, says that the value is of the type. -/
theorem coll_param_typed {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e)) {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} (hds : DsIn ds A) {Tk : Id → List Ty → Option (Id × List LK)} {E : Id → Bool}
    (hR : RichIn ds R.ctors R.sorts Tk E fo) (hSE : ∀ i, S.contains i = true → E i = true)
    (hfo : ∀ T, fo T = true → FoTy R.program (erase T)) (hfk : ∀ T, fo T = true → FoKeysB R.program (erase T))
    [EqsTyped R.program A] (hS : S.all (plainSort R.ctors R.sorts S A) = true) {D : List Data} (hD : DataOk D)
    {K : CMap} {C : Codes}
    (hkf : ∀ T A', K.keyTy T A' → countless T = true → finKey (trT D (erase A')) = false)
    {CT : DCodes} {T : Ty} (hA : argL S A τ ds fo T = true)
    (hT : collTy R.stepGt R.ctors R.sorts T = true) {vars : List Binding} {v v' : Value}
    (hv : OfTy R.ctors R.sorts T v) (hk : VK K C (valK τ ds T) v v' CT)
    (h : typingGS D O R.program K C (.Env [] vars) (valK τ ds T) T [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true := by
  obtain ⟨u', he, k', hl, u, hu, huk⟩ := typingGS_true (argL_isFnTy hA) h
  obtain rfl := like_eq (noFn_foK (argL_foK hds hSE hR.el (plainSorts_erased hS) hA)) hl
  have ho := coll_typed_ofTy hO hTW hT hu
  exact coll_typed hO hTW hG hR hfo hfk hS hA hT ho hv (coll_canonD hD hkf hT ho hv huk hk he) hu

end Inox.Joined
