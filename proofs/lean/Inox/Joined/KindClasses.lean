/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
public import Inox.Joined.ClassTypes
public import Inox.Joined.TypedEval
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
# Values lowered to equal ones are of one class

A value with function values inside is lowered with the codes of the classes of its functions.
Where the kind and the type of two values are made of kinds of function values, of first-order
kinds, and of tuples, datatypes without equalities of their own, sets, and maps of primitive keys
of such kinds (`ck`), two values that are lowered to equal values of the query are of one class
(`ck_csame`): the query can tell apart no more than the class of an argument, however deep the
functions are in it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

theorem cks_mem {cs : List Constructor} {ss : List ADTSort} {G : Id → Bool} {Fn : LK → Ty → Bool}
    {D : Id → Id → List Ty → Bool} : ∀ {ks : List LK} {Ts : List Ty}, cks cs ss G Fn D ks Ts = true →
      ∀ T ∈ Ts, ∃ k, ck cs ss G Fn D k T = true
  | [], [], _ => by simp
  | k :: ks, T :: Ts, h => by
    simp only [cks, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨⟨k, h.1⟩, cks_mem h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [cks] at h

theorem foTy_of_keyTy {ss : List ADTSort} {S : List Id} {K : Ty} (h : keyTy K = true) :
    foTy ss S K = true := by
  cases K <;> simp_all [keyTy, foTy]

/-- The primitive types and type parameters of `keyTy` hold no maps. -/
theorem keyTy_keyTy {cs : List Constructor} {ss : List ADTSort} {K : Ty} (h : keyTy K = true) :
    KeyTy cs ss K :=
  KeyTy.of_step (by cases K <;> simp_all [keyTy, KeyStep])

/-- The constructor of values of a type of `ckSort` that a kind reads, with the kinds and the types
of its fields. -/
theorem ckSort_ctor {P : Program} {G : Id → Bool} {Fn : LK → Ty → Bool} {D : Id → Id → List Ty → Bool}
    {K : Id → List Ty → Option (Id × List LK)} {i s : Id} {tps : List Ty}
    (h : ckSort P G Fn D K i s tps = true) {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∃ ks, K c tps = some (i, ks) ∧
      cks (pCs P) (pSs P) G Fn D ks (erase_all Fs) = true := by
  simp only [ckSort, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨c0, fs, hlk⟩ : ∃ c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) := by
    unfold ctorTys at hF
    split at hF
    · next _ s1 fs _ _ _ _ h1 _ =>
      split at hF
      · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, _, h.1 ▸ h1⟩
      · cases hF
    · cases hF
  obtain ⟨hm, s1, fs1, he⟩ := Inox.Simplified.lookup_ctor_mem hlk
  cases he
  have h := h.2 _ hm
  simp only [bne_self_eq_false, Bool.false_or, hF] at h
  split at h
  · next i' ks Fs' hk hF' =>
    cases hF'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h'⟩ := h
    exact ⟨_, hk, h'⟩
  · cases h

/-! ## Values of first-order types -/

theorem foVs_of_fo {cs : List Constructor} {ss : List ADTSort} {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true → FoV v) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys ss (foSorts cs ss) Ts = true → valTys cs ss Ts xs = true → ∀ x ∈ xs, FoV x
  | [], [], _, _, _ => by simp
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    exact List.forall_mem_cons.mpr ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      foVs_of_fo IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem foV_step {cs : List Constructor} {ss : List ADTSort} {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true → FoV v) :
    ∀ T v, sizeOf v < s + 1 → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true → FoV v
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact foV_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    exact .tuple (foVs_of_fo IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv)
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at hv
      exact .adt (foVs_of_fo IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_foTys hF hT) hv.2)
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec] at hs
    exact .set fun x hx => IH U x (by have := List.sizeOf_lt_of_mem hx; omega) hT
      (valAll_iff.mp hv.1 x hx)
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec] at hs
    obtain ⟨⟨⟨h1, h3⟩, -⟩, -⟩ := hv
    have h := fun a b (hm : MapEntry.MapEntry a b ∈ _) => (⟨valMap_iff.mp h1 _ hm, by
      have hz := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at hz; omega⟩ :
      (valTy cs ss K a = true ∧ valTy cs ss W b = true) ∧ sizeOf a < s ∧ sizeOf b < s)
    exact .map (IH W _ (by omega) hT.2 h3) (fun a b hm => IH K a (h a b hm).2.1 hT.1 (h a b hm).1.1)
      fun a b hm => IH W b (h a b hm).2.2 hT.2 (h a b hm).1.2
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv => by
    refine .prim ?_
    cases v <;> simp_all [valTy, baseV, IsPrim]
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- Values of first-order types are first-order. -/
theorem foV_of_fo {P : Program} {T : Ty} {v : Value} (hT : FoTy P T)
    (hv : valTy (pCs P) (pSs P) T v = true) : FoV v := by
  suffices h : ∀ s T v, sizeOf v < s → FoTy P T → valTy (pCs P) (pSs P) T v = true → FoV v from
    h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact foV_step ih

/-! ## Values of kinds of function values -/

section
variable {O : Oracle} {P : Program} {br : ByResults} {G : Id → Bool}
  {Fn : LK → Ty → Bool} {D : Id → Id → List Ty → Bool} {K : CMap} {C : Codes} {CT CT' : DCodes}
  (hD : ∀ i s tps, D i s tps = true → ckSort P G Fn D K.kinds i s tps = true)

include hD in
/-- The types of `ck` are of `CmpTy`. -/
theorem cmpTy_of_ck {k : LK} {T : Ty} (h : ck (pCs P) (pSs P) G Fn D k T = true) : CmpP P T := by
  refine ⟨fun U => CmpP P U ∨ ∃ k, ck (pCs P) (pSs P) G Fn D k U = true, .inr ⟨k, h⟩, ?_⟩
  have hfo : ∀ {U}, foTy (pSs P) (foSorts (pCs P) (pSs P)) U = true ∧ foKeys (pCs P) (pSs P) U = true →
      CmpStep (pCs P) (pSs P) (fun U => CmpP P U ∨ ∃ k, ck (pCs P) (pSs P) G Fn D k U = true) U :=
    fun h => cmpStep_mono (fun _ h => .inl h) (cmpTy_of_fo h.1 h.2).step
  rintro U (h | ⟨k, h⟩)
  · exact cmpStep_mono (fun _ h => .inl h) h.step
  unfold ck at h
  split at h
  · exact fun T hT => .inr (cks_mem h T hT)
  · next i s tps =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · have hs := hD _ _ _ h
      refine ⟨?_, fun c Fs hF F hm => ?_⟩
      · simp only [ckSort, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
      · obtain ⟨_, -, hk⟩ := ckSort_ctor hs hF
        exact .inr (cks_mem hk F hm)
    · exact hfo h.2
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .inr ⟨_, h⟩) fun h => hfo h.2
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => ⟨foTy_of_keyTy h.1.2.1, KeyTy.map h.1.2.2 (keyTy_keyTy h.1.2.1) KeyTy.unit,
      .inr ⟨_, h.2⟩⟩) fun h => hfo h.2
  · trivial
  · simp only [Bool.and_eq_true] at h; exact hfo h.2

/-- Values of a first-order type and kind that are lowered to equal values are of one class. -/
theorem fo_csame (hr : C.Plain) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hG : FoCtors G K.kinds)
    {k : LK} {U : Ty} {x y a b : Value} (hk : foK G k = true) (hT' : FoTy P U ∧ FoKeysB P U)
    (hx : CVal O P U x) (hy : CVal O P U y) (h1 : VK K C k x a CT) (h2 : VK K C k y b CT')
    (hc : canonD a = canonD b) : CSame O P U x y := by
  obtain ⟨hT, hTk⟩ := hT'
  have vx := tcv_valTy hx.1
  have vy := tcv_valTy hy.1
  have h := (vk_canonD hr hK hG hk h1 h2 (foV_of_fo hT vx) (foV_of_fo hT vy)).mpr hc
  exact .step ⟨hx.selfT, hy.selfT, .inl (both_fo hT (FoKeys.of_foKeys hTk) vx vy h)⟩

theorem keyTy_prim {K : Ty} {v : Value} (h : keyTy K = true) (hv : TCV O P K v) :
    eq_prim v = true := by
  have h1 := tcv_valTy hv
  cases K <;> simp only [keyTy, Bool.false_eq_true] at h <;> cases v <;>
    first | rfl | simp only [valTy, baseV, Bool.false_eq_true] at h1

theorem lookupK_eq_mget {xs : List MapEntry} {d a : Value} : lookupK (eqKey a) xs d = mget xs d a := by
  have : clsE (eqKey a) xs = Lowered.keyCls (canonD a) xs := by
    simp only [clsE, Lowered.keyCls]
    congr 1; funext e; exact decide_eq_decide.mpr eqKey_eq_iff
  simp only [lookupK, mget, clsVal, this]
  cases (Lowered.keyCls (canonD a) xs).head? <;> rfl

include hD in
/-- Values of a kind and a type of `ck` that are lowered to equal values are of one class, where
function values are. -/
theorem ck_csame [KeepsAdmitted O P] (hO : O.Sound) (hr : C.Plain)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hKF : KindsFn K.kinds)
    (hG : FoCtors G K.kinds)
    (hFn : ∀ {k Ts U x y a b}, Fn k (.FunctionType Ts U) = true → CVal O P (.FunctionType Ts U) x →
      CVal O P (.FunctionType Ts U) y → VK K C k x a CT → VK K C k y b CT' → canonD a = canonD b →
        CSame O P (.FunctionType Ts U) x y) :
    ∀ (n : Nat) {k : LK} {U : Ty} {x y a b : Value}, sizeOf x < n →
      ck (pCs P) (pSs P) G Fn D k U = true → CVal O P U x → CVal O P U y → VK K C k x a CT →
      VK K C k y b CT' → canonD a = canonD b → CSame O P U x y := by
  intro n
  induction n with
  | zero => intro k U x y a b h; omega
  | succ n ih =>
    have hl : ∀ {ks : List LK} {Us : List Ty} {xs ys as bs : List Value}, (∀ x ∈ xs, sizeOf x < n) →
        cks (pCs P) (pSs P) G Fn D ks Us = true → CVals O P Us xs → CVals O P Us ys →
        VKs K C ks xs as CT → VKs K C ks ys bs CT' → canonDs as = canonDs bs →
        RelTs (CSame O P) Us xs ys := by
      intro ks
      induction ks with
      | nil =>
        intro Us xs ys as bs _ hk tx ty _ _ _
        cases Us with
        | nil => cases tx.1; cases ty.1; trivial
        | cons => simp [cks] at hk
      | cons k ks ihs =>
        intro Us xs ys as bs hs hk tx ty h1 h2 hc
        cases Us with
        | nil => simp [cks] at hk
        | cons U Us =>
        cases xs with | nil => cases tx.1 | cons x xs =>
        cases ys with | nil => cases ty.1 | cons y ys =>
        obtain ⟨tx, tx'⟩ := vals_cons tx
        obtain ⟨ty, ty'⟩ := vals_cons ty
        cases as <;> simp only [VKs] at h1
        cases bs <;> simp only [VKs] at h2
        simp only [cks, Bool.and_eq_true] at hk
        simp only [canonDs, List.cons.injEq] at hc
        exact ⟨ih (hs _ (.head _)) hk.1 tx ty h1.1 h2.1 hc.1,
          ihs (fun v hv => hs v (.tail _ hv)) hk.2 tx' ty' h1.2 h2.2 hc.2⟩
    intro k U x y a b hs hk tx ty h1 h2 hc
    unfold ck at hk
    split at hk
    · obtain ⟨xs, rfl, tl⟩ := val_tuple tx
      obtain ⟨ys, rfl, tl'⟩ := val_tuple ty
      cases a <;> simp only [VK] at h1
      cases b <;> simp only [VK] at h2
      simp only [canonD, Value.TupleV.injEq] at hc
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact csame_tuple (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hk tl tl' h1 h2 hc)
    · next i s tps =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · obtain ⟨c, xs, Fs, rfl, hF, tx', hfo⟩ := val_adt tx
        obtain ⟨d, ys, Fs', rfl, hF', ty', -⟩ := val_adt ty
        obtain ⟨c', _, _, ks, as, rfl, hc1, hk1, r1⟩ := vk_adt_iff.mp h1
        obtain ⟨d', _, _, ks', bs, rfl, hd1, hk2, r2⟩ := vk_adt_iff.mp h2
        rw [hr] at r1 r2
        simp only [canonD, Value.ADTV.injEq] at hc
        obtain ⟨rfl, -, hc⟩ := hc
        cases hK _ _ _ _ _ hc1 hd1
        rw [hF] at hF'; cases hF'
        have hsc := hD _ _ _ hk
        obtain ⟨_, hk3, hks⟩ := ckSort_ctor hsc hF
        obtain rfl := hKF hk1 hk3
        obtain rfl := hKF hk2 hk3
        rw [hk1] at hk2 hk3; cases hk2; cases hk3
        simp only [Value.ADTV.sizeOf_spec] at hs
        exact csame_adt hF (by simp only [ckSort, Bool.and_eq_true, Bool.not_eq_true'] at hsc; exact hsc.1) hfo
          (hl (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hks tx' ty' r1 r2 hc)
      · exact fo_csame hr hK hG (k := .data i) (by simpa only [foK] using hk.1) hk.2 tx ty h1 h2 hc
    · next A e T =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · have dx := tx.1
        have dy := ty.1
        obtain ⟨t, xs, rfl, tx, ox, hfo⟩ := val_set tx
        obtain ⟨u, ys, rfl, ty, oy, -⟩ := val_set ty
        replace dx := set_dist dx
        replace dy := set_dist dy
        cases a <;> simp only [VK] at h1
        cases b <;> simp only [VK] at h2
        obtain ⟨c1, c2⟩ := canonD_set_eq.mp hc
        simp only [Value.SetV.sizeOf_spec] at hs
        have H := fun x hx y hy a b (r1 : VK K C e x a CT) (r2 : VK K C e y b CT') h =>
          ih (by have := List.sizeOf_lt_of_mem hx; omega) hk (tx x hx) (ty y hy) r1 r2 h
        refine csame_set hO (cmpTy_of_ck hD hk) hfo (fun x hx => ?_) (fun y hy => ?_) ox oy dx dy
        · obtain ⟨a, ha, r1⟩ := h1.1 x hx
          obtain ⟨b, hb, he⟩ := c1 a ha
          obtain ⟨y, hy, r2⟩ := h2.2 b hb
          exact ⟨y, hy, H x hx y hy a b r1 r2 he.symm⟩
        · obtain ⟨b, hb, r2⟩ := h2.1 y hy
          obtain ⟨a, ha, he⟩ := c2 b hb
          obtain ⟨x, hx, r1⟩ := h1.2 a ha
          exact ⟨x, hx, H x hx y hy a b r1 r2 he⟩
      · exact fo_csame hr hK hG hk.1 hk.2 tx ty h1 h2 hc
    · next A B e w KT V =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨⟨⟨hke, hA⟩, hkt⟩, hk⟩ | hk
      · obtain ⟨k1, t1, xs, d, rfl, tx, td, ox, hfo⟩ := val_map tx
        obtain ⟨k2, t2, ys, d', rfl, ty, td', oy, -⟩ := val_map ty
        rw [vk_own hr] at h1 h2
        cases a <;> simp only [Own.VK] at h1
        cases b <;> simp only [Own.VK] at h2
        rename_i xs' δ _ _ ys' δ'
        have hKT : FoTy P KT := foTy_of_keyTy hkt.1
        have hd := (canonD_map_cls.mp hc).1
        have hs' : sizeOf xs < n ∧ sizeOf d < n := by
          simp only [Value.MapV.sizeOf_spec] at hs; omega
        have kf : ∀ {zs : List MapEntry} {δ : Value}, (∀ k w, MapEntry.MapEntry k w ∈ zs →
            CVal O P KT k ∧ CVal O P V w) → ∀ e ∈ zs, TCV O P KT (entryKey e) :=
          fun h ⟨k, w⟩ hm => (h k w hm).1.1
        have vk : ∀ {v}, TCV O P KT v → FoV v := fun h => foV_of_fo hKT (tcv_valTy h)
        have fk : ∀ {zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ zs →
            CVal O P KT k ∧ CVal O P V w) → ∀ k ∈ entryKeys zs, TCV O P KT k := fun h k hk =>
          let ⟨w, hm⟩ := entryKeys_mem hk; (h k w hm).1.1
        have tm : ∀ {zs : List MapEntry} {δ : Value}, (∀ k w, MapEntry.MapEntry k w ∈ zs →
            CVal O P KT k ∧ CVal O P V w) → CVal O P V δ → ∀ k, CVal O P V (mget zs δ k) :=
          fun {zs δ} h hδ k => by
            rcases mget_mem zs δ k with h1 | ⟨b, hm, -⟩
            · rw [h1]; exact hδ
            · exact (h _ _ hm).2
        have sm : ∀ k, sizeOf (mget xs d k) < n := fun k => by
          rcases mget_mem xs d k with h1 | ⟨b, hm, -⟩
          · rw [h1]; exact hs'.2
          · have := List.sizeOf_lt_of_mem hm
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        have ho := fun {T t : Ty} {l : List Value} (h : storedOk T t l = true) =>
          show prims_distinct l = true by simp only [storedOk, Bool.and_eq_true] at h; exact h.2
        have hAt := Lowered.tabAt_countless hA e
        replace h1 := (mapLooks_none hAt).mp h1.2
        replace h2 := (mapLooks_none hAt).mp h2.2
        have rd : CSame O P V d d' := ih hs'.2 hk td td' ((vk_own hr).mpr h1.1) ((vk_own hr).mpr h2.1) hd
        refine csame_map hO hKT (foKeys_map_iff.2 ⟨hkt.2, by cases KT <;> simp_all [keyTy, foKeys, keyCTy]⟩)
          (cmpTy_of_ck hD hk) hfo
          (cls_of_prims (fun e he => keyTy_prim hkt.1 (kf (δ := d) tx e he)) (ho ox.1))
          (cls_of_prims (fun e he => keyTy_prim hkt.1 (kf (δ := d) ty e he)) (ho oy.1))
          (kf (δ := d) tx) (kf (δ := d) ty) (fun κ => ?_) rd
          ⟨⟨ox.1, oy.1⟩, ox.2, oy.2⟩
        by_cases h : ∃ k, TCV O P KT k ∧ eqKey k = κ ∧ (k ∈ entryKeys xs ∨ k ∈ entryKeys ys)
        · obtain ⟨k, tk, rfl, hm⟩ := h
          rw [lookupK_eq_mget, lookupK_eq_mget]
          -- keys are lowered to the same values whichever codes function values have
          let R := fun a b => Own.VK K C e a b CT ∨ Own.VK K C e a b CT'
          have hR : KeepsD R := fun _ _ _ _ fa fb h1 h2 => by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact Own.vk_canonD hK hG hke h1 h2 fa fb
          have h1 := lookRel_mono (Rk' := R) (fun _ _ => .inl) (fun _ _ h => h) h1
          have h2 := lookRel_mono (Rk' := R) (fun _ _ => .inr) (fun _ _ h => h) h2
          have fx : ∀ a ∈ entryKeys xs, FoV a := fun a ha => vk (fk tx a ha)
          have fy : ∀ a ∈ entryKeys ys, FoV a := fun a ha => vk (fk ty a ha)
          have both : ∀ {b}, R k b → CSame O P V (mget xs d k) (mget ys d' k) := fun r =>
            ih (sm k) hk (tm tx td k) (tm ty td' k)
              ((vk_own hr).mpr
                (lookRel_get (A := KT) (B := V) hR (Own.vk_leftD w) (.inr fx) h1 (vk tk) r))
              ((vk_own hr).mpr
                (lookRel_get (A := KT) (B := V) hR (Own.vk_leftD w) (.inr fy) h2 (vk tk) r))
              (mget_canonD hc _)
          -- a key that a map has, where it finds another value than the default
          have key : ∀ {zs : List MapEntry} {ε : Value}, canonD (mget zs ε k) ≠ canonD ε →
              ∃ k0 ∈ entryKeys zs, canonD k0 = canonD k := fun h => by
            by_contra h1; exact h (by rw [mget_none h1])
          have via : ∀ {k0 : Value}, TCV O P KT k0 → canonD k0 = canonD k → ∀ {b}, R k0 b → R k b :=
            fun _ he _ r => r.imp (Own.vk_leftD e _ _ _ · he) (Own.vk_leftD e _ _ _ · he)
          by_cases n1 : canonD (mget xs d k) = canonD d
          · by_cases n2 : canonD (mget ys d' k) = canonD d'
            · exact ih (sm k) hk (tm tx td k) (tm ty td' k)
                ((vk_own hr).mpr (Own.vk_leftD w _ _ _ h1.1 n1.symm))
                ((vk_own hr).mpr (Own.vk_leftD w _ _ _ h2.1 n2.symm)) hd
            · obtain ⟨k0, hk0, he⟩ := key n2
              obtain ⟨b, r, -⟩ := h2.2.1 k0 hk0 (by rwa [mget_congr he])
              exact both (via (fk ty _ hk0) he r)
          · obtain ⟨k0, hk0, he⟩ := key n1
            obtain ⟨b, r, -⟩ := h1.2.1 k0 hk0 (by rwa [mget_congr he])
            exact both (via (fk tx _ hk0) he r)
        · have hn : ∀ {zs : List MapEntry}, (∀ e ∈ zs, TCV O P KT (entryKey e)) →
              (∀ k ∈ entryKeys zs, k ∈ entryKeys xs ∨ k ∈ entryKeys ys) → clsE κ zs = [] :=
            fun {zs} hz hs => List.filter_eq_nil_iff.mpr fun e he hκ =>
              h ⟨entryKey e, hz e he, by simpa using hκ,
                hs _ (by obtain ⟨k, w⟩ := e; exact mem_entryKeys he)⟩
          rw [lookupK_nil (hn (kf (δ := d) tx) fun _ => .inl),
            lookupK_nil (hn (kf (δ := d) ty) fun _ => .inr)]
          exact rd
      · exact fo_csame hr hK hG hk.1 hk.2 tx ty h1 h2 hc
    · exact hFn hk tx ty h1 h2 hc
    · simp only [Bool.and_eq_true] at hk
      exact fo_csame hr hK hG hk.1 hk.2 tx ty h1 h2 hc

end

end Inox.Joined
