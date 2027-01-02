/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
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
# Collections of one class

Sets of one class have elements that are matched, each with one of the other of the same class
(`csame_set_inv`), and maps of one class have defaults of one class (`csame_map_dflt`) and give values
of one class to each class of keys (`csame_map_lookup`), whatever functions they hold: the converses of `csame_set` and `csame_map`. An element that the equality finds
the same as another holds no functions, and is of its class (`csame_of_ce`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable [ByResults] {O : Oracle} {P : Program}

theorem csame_of_fo {T : Ty} {a b : Value} (hT : FoTy P T) (hTk : FoKeys P T) (ha : SelfT O P T a) (hb : SelfT O P T b)
    (h : canonD a = canonD b) : CSame O P T a b :=
  .step ⟨ha, hb, .inl (both_fo hT hTk (tcv_valTy ha.1) (tcv_valTy hb.1) h)⟩

/-- Values without functions that the equality finds the same are of one class. -/
theorem csame_of_ce [KeepsAdmitted O P] (hO : O.Sound) : ∀ (n : Nat) (T : Ty) (a b : Value), sizeOf a < n →
    perTy P T = true → SelfT O P T a → SelfT O P T b → CE a b → CSame O P T a b
  | 0, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, T, a, b, hn, hT, ha, hb, h => by
    by_cases hf : foI P T
    · exact csame_of_fo hf.1 hf.2 ha hb h.1
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ T ∈ Ts, perTy P T = true) → (∀ x ∈ xs, sizeOf x < n) →
        SelfTs O P Ts xs → SelfTs O P Ts ys → any_contains_function xs = false →
        any_contains_function ys = false → canonDs xs = canonDs ys → RelTs (CSame O P) Ts xs ys := by
      intro Ts xs ys hT hs hx hy cx cy hc
      induction Ts generalizing xs ys with
      | nil => cases hx.1; cases hy.1; trivial
      | cons T Ts IH =>
        cases xs with
        | nil => cases hx.1
        | cons x xs =>
        cases ys with
        | nil => cases hy.1
        | cons y ys =>
        obtain ⟨h1, t1⟩ := selfsW_consE hx
        obtain ⟨h2, t2⟩ := selfsW_consE hy
        simp only [any_contains_function, Bool.or_eq_false_iff] at cx cy
        simp only [canonDs, List.cons.injEq] at hc
        exact ⟨csame_of_ce hO n T x y (hs _ (.head _)) (hT _ (.head _)) h1 h2 ⟨hc.1, cx.1, cy.1⟩,
          IH _ _ (fun T h => hT T (.tail _ h)) (fun x h => hs x (.tail _ h)) t1 t2 cx.2 cy.2 hc.2⟩
    have hv := h
    obtain ⟨h, ca, cb⟩ := h
    cases T
    case FunctionType Ts U =>
      obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha.1
      simp [contains_function] at ca
    case TupleType Ts =>
      obtain ⟨xs, rfl, -⟩ := tcv_tuple ha.1
      obtain ⟨ys, rfl, -⟩ := tcv_tuple hb.1
      simp only [contains_function] at ca cb
      simp only [canonD, Value.TupleV.injEq] at h
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact csame_tuple (hl _ _ _ (fun T hm => (perTy_rk_tuple hT T hm).1)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (selfsW_tupleE ha) (selfsW_tupleE hb) ca cb h)
    case ADTType s tps =>
      obtain ⟨c, xs, Fs, rfl, hF, -⟩ := tcv_adt ha.1
      obtain ⟨d, ys, Gs, rfl, hG, -⟩ := tcv_adt hb.1
      simp only [contains_function] at ca cb
      simp only [canonD, Value.ADTV.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      simp only [Value.ADTV.sizeOf_spec] at hn
      exact csame_adt hF (perTy_adt_noEq hT (perFo_false hf)) (fun _ => hT)
        (hl _ _ _ (fun F hm => (perTy_rk_adt hT (perFo_false hf) hF F hm).1)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (selfsW_adtE hF ha) (selfsW_adtE hF hb) ca cb h)
    case MapType K V =>
      obtain ⟨hK, hV, -, hKc⟩ := perTy_rk_map hT (perFo_false hf)
      have hKk := (perFo_keys (perFo_key hK hKc))
      obtain ⟨k, t, xs, d, rfl, hx, hd, ⟨hk, ht⟩, -⟩ := val_map ha.val
      obtain ⟨k', t', ys, e, rfl, hy, he, ⟨hk', ht'⟩, -⟩ := val_map hb.val
      obtain ⟨_, _, _, _, e1, -, -, -, ax⟩ := tcva_map ha.1
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, -, ay⟩ := tcva_map hb.1
      cases e1
      simp only [contains_function, Bool.or_eq_false_iff] at ca cb
      obtain ⟨h1, h2⟩ := canonD_map_iff.mp h
      simp only [Value.MapV.sizeOf_spec] at hn
      have kx : ∀ e ∈ xs, TCV O P K (entryKey e) := fun ⟨k, w⟩ hm => (hx k w hm).1.1
      have ky : ∀ e ∈ ys, TCV O P K (entryKey e) := fun ⟨k, w⟩ hm => (hy k w hm).1.1
      have lk : ∀ {zs : List MapEntry} {δ : Value} (κ : Int), (∀ k w, MapEntry.MapEntry k w ∈ zs →
          CVal O P K k ∧ CVal O P V w) → CVal O P V δ → SelfT O P V (lookupK κ zs δ) := fun κ hz hδ => by
        rcases lookupK_mem κ _ _ with h | ⟨⟨k, w⟩, hm, h⟩
        · rw [h]; exact hδ.selfT
        · rw [h]; exact (hz _ _ hm).2.selfT
      have sz : ∀ κ, sizeOf (lookupK κ xs d) < n := fun κ => by
        rcases lookupK_mem κ xs d with h | ⟨⟨k, w⟩, hm, h⟩
        · rw [h]; omega
        · rw [h]
          have := List.sizeOf_lt_of_mem hm
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          simp only [entryVal]; omega
      exact csame_map hO hK hKc (cmpTy_of_perTy hV) (fun _ => hT)
        (cls_of_distinct hO.toSoundRest hK hKk (fun e he => tcv_valTy (kx e he)) ax.choose_spec)
        (cls_of_distinct hO.toSoundRest hK hKk (fun e he => tcv_valTy (ky e he)) ay.choose_spec) kx ky
        (fun κ => csame_of_ce hO n V _ _ (sz κ) hV (lk κ hx hd) (lk κ hy he)
          ⟨h2 κ, lookupK_no_closure ca.1 ca.2, lookupK_no_closure cb.1 cb.2⟩)
        (csame_of_ce hO n V _ _ (by omega) hV hd.selfT he.selfT ⟨h1, ca.2, cb.2⟩)
        ⟨⟨hk, hk'⟩, ht, ht'⟩
    case SetType T =>
      have hE := (perTy_rk_set hT (perFo_false hf)).1
      obtain ⟨t, xs, rfl, hx, ox, -⟩ := val_set ha.val
      obtain ⟨t', ys, rfl, hy, oy, -⟩ := val_set hb.val
      simp only [contains_function] at ca cb
      have hc : ∀ {l : List Value}, any_contains_function l = false → ∀ x ∈ l,
          contains_function x = false := fun h x hx => by
        cases hx' : contains_function x with
        | false => rfl
        | true => rw [any_contains_function_iff.mpr ⟨x, hx, hx'⟩] at h; cases h
      obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
      simp only [Value.SetV.sizeOf_spec] at hn
      have key : ∀ x ∈ xs, ∀ y ∈ ys, canonD x = canonD y → CSame O P T x y := fun x hm y hm' h =>
        csame_of_ce hO n T x y (by have := List.sizeOf_lt_of_mem hm; omega) hE (hx x hm).selfT (hy y hm').selfT
          ⟨h, hc ca x hm, hc cb y hm'⟩
      exact csame_set hO (cmpTy_of_perTy hE) (fun _ => hT)
        (fun x hm => let ⟨y, hm', h⟩ := h1 x hm; ⟨y, hm', key x hm y hm' h.symm⟩)
        (fun y hm => let ⟨x, hm', h⟩ := h2 y hm; ⟨x, hm', key x hm' y hm h⟩) ox oy (set_dist ha.1) (set_dist hb.1)
    all_goals simp only [perTy, perFo_false hf, Bool.false_eq_true] at hT

/-- The elements of sets of one class are matched, each with one of the other of the same class. -/
theorem csame_set_inv [KeepsAdmitted O P] (hO : O.Sound) (hFit : Fits (World O P) (.admitted O P) P) {T : Ty} (hT : perTy P T = true) {a b : Value}
    (h : CSame O P (.SetType T) a b) : ∃ t xs t' ys, a = .SetV t xs ∧ b = .SetV t' ys ∧
      SetR (CSame O P T) xs ys := by
  induction h with
  | symm _ ih =>
    obtain ⟨t, xs, t', ys, rfl, rfl, h⟩ := ih
    exact ⟨t', ys, t, xs, rfl, rfl, setR_symm (fun _ _ h => .symm h) h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨t, xs, t', ys, rfl, rfl, h⟩ := ih1
    obtain ⟨_, _, t3, zs, e, rfl, h'⟩ := ih2
    cases e
    exact ⟨t, xs, t3, zs, rfl, rfl, setR_comp (fun _ _ _ h h' => .trans h h') h h'⟩
  | step h =>
    have h0 := h
    obtain ⟨ha, hb, h⟩ := h
    obtain ⟨t, xs, rfl, hx, -⟩ := val_set (SelfT.val ha)
    obtain ⟨t', ys, rfl, hy, -⟩ := val_set (SelfT.val hb)
    refine ⟨t, xs, t', ys, rfl, rfl, ?_⟩
    -- related elements are of one class
    have mk : ∀ {R : Value → Value → Prop}, SetR R xs ys →
        (∀ x y, SelfT O P T x → SelfT O P T y → R x y → CSame O P T x y) → SetR (CSame O P T) xs ys :=
      fun h hR => ⟨fun x hm => let ⟨y, hm', h⟩ := h.1 x hm; ⟨y, hm', hR x y (hx x hm).selfT (hy y hm').selfT h⟩,
        fun y hm => let ⟨x, hm', h⟩ := h.2 y hm; ⟨x, hm', hR x y (hx x hm').selfT (hy y hm).selfT h⟩⟩
    by_cases hf : foI P (.SetType T)
    · obtain ⟨h1, h2⟩ := canonD_set_eq.mp (csame_fo hf.1 hf.2 (.step h0))
      exact mk (R := fun x y => canonD x = canonD y) ⟨fun x hm => (h1 x hm).imp fun _ h => ⟨h.1, h.2.symm⟩, h2⟩
        fun _ _ h1 h2 h => csame_of_fo (by simpa only [FoTy, foTy] using hf.1) (FoKeys.set hf.2) h1 h2 h
    rcases h with h | h
    · cases h with
      | tr l hl h1 _ =>
        obtain ⟨_, _, _, _, e1, e2, hr, -⟩ := tr_setRel h1
        cases e1; cases e2
        exact mk hr fun x y sx sy h => h.2.2.elim
          (fun h => .step ⟨sx, sy, .inl (.tr l hl h (hl.symm world_self hFit _ _ _ h))⟩)
          (csame_of_ce hO _ T x y (Nat.lt_succ_self _) hT sx sy)
      | per on h =>
        obtain ⟨-, -, _, _, _, _, e1, e2, hr⟩ := (perT_set hf).1 (h O world_self)
        cases e1; cases e2
        exact mk hr fun x y sx sy h => .step ⟨sx, sy, .inl (.per on fun W hW => by
          obtain rfl := world_on on hW; exact h)⟩
    · obtain ⟨_, _, e, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      exact mk (evs_setR he) fun x y sx sy h => .step ⟨sx, sy, .inr h⟩

/-- The defaults of maps of one class are of one class. -/
theorem csame_map_dflt {K V : Ty} (hc : countless K = true) {a b : Value} (h : CSame O P (.MapType K V) a b) :
    ∃ k t xs d k' t' ys d', a = .MapV k t xs d ∧ b = .MapV k' t' ys d' ∧ CSame O P V d d' := by
  induction h with
  | symm _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩ := ih
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, .symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩ := ih1
    obtain ⟨_, _, _, _, _, _, _, _, e, rfl, h'⟩ := ih2
    cases e
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, .trans h h'⟩
  | step h =>
    have h0 := h
    obtain ⟨ha, hb, h⟩ := h
    obtain ⟨k, t, xs, d, rfl, -, hd, -⟩ := val_map (SelfT.val ha)
    obtain ⟨k', t', ys, d', rfl, -, hd', -⟩ := val_map (SelfT.val hb)
    refine ⟨k, t, xs, d, k', t', ys, d', rfl, rfl, ?_⟩
    by_cases hf : foI P (.MapType K V)
    · exact csame_of_fo (by have h := hf.1; simp only [foTy, Bool.and_eq_true] at h; exact h.2) hf.2.mapV hd.selfT hd'.selfT
        (canonD_map_iff.mp (csame_fo hf.1 hf.2 (.step h0))).1
    rcases h with h | h
    · cases h with
      | tr l hl h1 h2 =>
        have dr : ∀ {k t k' t' xs ys d d'}, TRq (World O P) P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') →
            TRq (World O P) P l V d d' := fun h => by
          cases h with
          | base h => simp [baseV] at h
          | perm hF hk => exact absurd ⟨hF, hk⟩ hf
          | permK hF hk ha hb hc' => exact (permK_map_inf hc hF hk ha hb hc').1
          | map _ hd _ => exact hd
          | mapS _ _ _ _ hd _ => exact hd
        exact .step ⟨hd.selfT, hd'.selfT, .inl (.tr l hl (dr h1) (dr h2))⟩
      | per on h =>
        obtain ⟨-, -, -, _, _, _, _, _, _, _, _, e1, e2, h, -⟩ := (perT_map hf).1 (h O world_self)
        cases e1; cases e2
        exact .step ⟨hd.selfT, hd'.selfT, .inl (.per on fun W hW => by
          obtain rfl := world_on on hW; exact h)⟩
    · obtain ⟨_, _, _, _, e, -, -, -, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      exact .step ⟨hd.selfT, hd'.selfT, .inr h⟩

omit [ByResults] in
/-- What entries of one class of keys give, or the defaults where there are none, is related where the
classes are. -/
theorem lookupK_relC {R : Ty → Value → Value → Prop} {K V : Ty} {κ : Int} {xs ys : List MapEntry}
    {d d' : Value} (h : RelC P R K V d d' (clsE κ xs) (clsE κ ys)) (hd : R V d d') :
    R V (lookupK κ xs d) (lookupK κ ys d') := by
  unfold lookupK
  generalize clsE κ xs = l1 at h ⊢
  generalize clsE κ ys = l2 at h ⊢
  rcases h with h | ⟨-, _, _, rfl, rfl, -, h⟩ | ⟨-, _, _, rfl, rfl, -, h⟩
  · match l1, l2, h with
    | [], [], _ => exact hd
    | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h => exact h.2.1
  · exact h
  · exact h

/-- Maps of one class give values of one class to each class of keys. -/
theorem csame_map_lookup {K V : Ty} (hKp : perFo P K = true) (hc : countless K = true) {a b : Value} (h : CSame O P (.MapType K V) a b) :
    ∃ k t xs d k' t' ys d', a = .MapV k t xs d ∧ b = .MapV k' t' ys d' ∧
      ∀ κ, CSame O P V (lookupK κ xs d) (lookupK κ ys d') := by
  induction h with
  | symm _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩ := ih
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun κ => .symm (h κ)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩ := ih1
    obtain ⟨_, _, _, _, _, _, _, _, e, rfl, h'⟩ := ih2
    cases e
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun κ => .trans (h κ) (h' κ)⟩
  | step h =>
    have h0 := h
    obtain ⟨ha, hb, h⟩ := h
    obtain ⟨k, t, xs, d, rfl, hx, hd, -⟩ := val_map (SelfT.val ha)
    obtain ⟨k', t', ys, d', rfl, hy, hd', -⟩ := val_map (SelfT.val hb)
    refine ⟨k, t, xs, d, k', t', ys, d', rfl, rfl, fun κ => ?_⟩
    have lk : ∀ {zs : List MapEntry} {δ : Value}, (∀ k w, MapEntry.MapEntry k w ∈ zs →
        CVal O P K k ∧ CVal O P V w) → CVal O P V δ → SelfT O P V (lookupK κ zs δ) := fun hz hδ => by
      rcases lookupK_mem κ _ _ with h | ⟨⟨k, w⟩, hm, h⟩
      · rw [h]; exact hδ.selfT
      · rw [h]; exact (hz _ _ hm).2.selfT
    by_cases hf : foI P (.MapType K V)
    · exact csame_of_fo (by have h := hf.1; simp only [foTy, Bool.and_eq_true] at h; exact h.2) hf.2.mapV (lk hx hd) (lk hy hd')
        ((canonD_map_iff.mp (csame_fo hf.1 hf.2 (.step h0))).2 κ)
    rcases h with h | h
    · cases h with
      | tr l hl h1 h2 =>
        have dr : ∀ {k t k' t' xs ys d d'}, TRq (World O P) P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') →
            TRq (World O P) P l V (lookupK κ xs d) (lookupK κ ys d') := fun h => by
          cases h with
          | base h => simp [baseV] at h
          | perm hF hk => exact absurd ⟨hF, hk⟩ hf
          | permK hF hk ha hb hc' => exact (permK_map_inf hc hF hk ha hb hc').2 κ
          | map h hd _ => exact lookupK_rel (.same (trm_cls (perFo_fo hKp) (perFo_keys hKp) h κ)) hd
          | mapS _ _ _ h hd _ => exact lookupK_rel (h κ) hd
        exact .step ⟨lk hx hd, lk hy hd', .inl (.tr l hl (dr h1) (dr h2))⟩
      | per on h =>
        obtain ⟨-, -, -, _, _, _, _, _, _, _, _, e1, e2, h, -, hc⟩ := (perT_map hf).1 (h O world_self)
        cases e1; cases e2
        exact .step ⟨lk hx hd, lk hy hd', .inl (.per on fun W hW => by
          obtain rfl := world_on on hW; exact lookupK_relC (hc κ) h)⟩
    · obtain ⟨_, _, _, _, e, -, -, hm, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      exact .step ⟨lk hx hd, lk hy hd', .inr (lookupK_relC (.inl (relM_cls κ (em_rel hKp
        (fun k w hm => ⟨(hx k w hm).1.1, (hx k w hm).2.1⟩) (fun k w hm => ⟨(hy k w hm).1.1, (hy k w hm).2.1⟩) hm)))
        ⟨hd.1, hd'.1, h⟩).2.2⟩

end Inox.Joined
