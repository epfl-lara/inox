/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedValues
public import Inox.Joined.ExtFo
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.TypedTy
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
# The types that the lowering of a value decides

Where two values of one type without contracts are lowered to one value of the query, and one of them
is of a type with contracts, so is the other (`typed_of_low`): for contracts at any depth in the
elements of sets, in the values of maps and in the components of tuples, down to the types of
`ctOk`, whose contracts say the same of all values of one class. The values may hold function
values, which are lowered to their codes at the types of their places (`Coded`).

Unlike `has_type_csame` this doesn't speak of two sets or maps of one class, which don't have to be of
classes of elements: the elements are matched by their lowerings.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.Encoded

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} {cd : Ty → Value → Int} {K : CMap} {CT CT' : DCodes}
  {dt : Ty → Prop} {br : ByResults} [NotByResults]

/-! ## The parts of coded values -/

/-- The components of a tuple that is lowered with the codes of its function values. -/
theorem coded_tuple {Ts : List Ty} {ys : List Value} {b : Value}
    (h : Coded O P cd K CT dt (.TupleType Ts) (.TupleV ys) b) (hl : ys.length = Ts.length) :
    ∃ bs, TupleOf b bs ∧ CodedL O P cd K CT dt Ts ys bs := by
  have go : ∀ {Ts : List Ty} {ks : List LK} {ys bs : List Value},
      (∀ T ∈ Ts, ∀ k ∈ ks, ∀ y b, Own.VK K (codesT O P cd) k y b CT → Coded O P cd K CT dt T y b) →
      ys.length = Ts.length → Own.VKs K (codesT O P cd) ks ys bs CT → CodedL O P cd K CT dt Ts ys bs := by
    intro Ts
    induction Ts with
    | nil =>
      intro ks ys bs _ hl h
      cases ys <;> simp at hl
      cases ks <;> cases bs <;> simp only [Own.VKs] at h
      exact .nil
    | cons T Ts ih =>
      intro ks ys bs hT hl h
      cases ys <;> simp at hl
      cases ks <;> cases bs <;> simp only [Own.VKs] at h
      exact .cons (hT T (.head _) _ (.head _) _ _ h.1)
        (ih (fun U hU k hk => hT U (.tail _ hU) k (.tail _ hk)) hl h.2)
  cases h with
  | fo hT hk h ht =>
    obtain ⟨ks, bs, hb, h, t1⟩ := low_tupleT ht h
    exact ⟨bs, hb, go (fun T hm k hk' _ _ r => .fo (foTys_mem hT T hm) (hk.tuple T hm) r
      (LK.tabFrees_iff.mp t1 k hk')) hl h⟩
  | same hT h =>
    obtain ⟨ks, bs, hb, h⟩ := low_tuple h
    exact ⟨bs, hb, go (fun T hm _ _ _ _ r => .same (hT.step T hm) r) hl h⟩
  | tuple hb h => exact ⟨_, hb, h⟩

/-- The elements of a set that is lowered with the codes of its function values. -/
theorem coded_set {T t : Ty} {ys : List Value} {b : Value}
    (h : Coded O P cd K CT dt (.SetType T) (.SetV t ys) b) :
    ∃ t' bs, b = .SetV t' bs ∧ Pm (Coded O P cd K CT dt T) ys bs := by
  cases h with
  | fo hT hk h ht =>
    obtain ⟨e, t', bs, rfl, h1, te⟩ := low_setT ht h
    exact ⟨t', bs, rfl, fun x hx => let ⟨a, ha, r⟩ := h1.1 x hx; ⟨a, ha, .fo hT hk.set r te⟩,
      fun a ha => let ⟨x, hx, r⟩ := h1.2 a ha; ⟨x, hx, .fo hT hk.set r te⟩⟩
  | same hT h => exact absurd hT.step (by simp [ToldStep, scalarT])
  | set hT hR h =>
    exact ⟨_, _, rfl, fun x hx => let ⟨a, ha, r⟩ := h.1 x hx; ⟨a, ha, hR _ _ r⟩,
      fun a ha => let ⟨x, hx, r⟩ := h.2 a ha; ⟨x, hx, hR _ _ r⟩⟩

/-- The lookups of a map that is lowered with the codes of its function values. -/
theorem coded_map {A B t u : Ty} {ys : List MapEntry} {d b : Value}
    (h : Coded O P cd K CT dt (.MapType A B) (.MapV t u ys d) b) :
    ∃ t' u' bs δ, b = .MapV t' u' bs δ ∧ ∃ (k : LK) (R : Value → Value → Prop),
      (∀ x a, R x a → Coded O P cd K CT dt B x a) ∧
      Looks (fun a b => Own.VK K (codesT O P cd) k a b CT) R ys d bs δ ∧
      (∀ x, ValOf ys d x → canonD x = canonD d → R x δ) ∧ k.tabFree = true := by
  cases h with
  | fo hT hk h ht =>
    obtain ⟨_, e, w, t', u', bs, δ, rfl, h1, l1, te, tw⟩ := low_mapT ht h
    simp only [FoTy, foTy, Bool.and_eq_true] at hT
    exact ⟨t', u', bs, δ, rfl, e, _, fun x a r => .fo hT.2 hk.mapV r.2 tw, looks_of_mapLooks l1 h1,
      fun x hx he => ⟨hx, Own.vk_leftD w _ _ _ (mapLooks_default l1 h1) he.symm⟩, te⟩
  | same hT h => exact absurd hT.step (by simp [ToldStep, scalarT])
  | map hA _ hB hR h hd hk => exact ⟨_, _, _, _, rfl, _, _, hR, h, hd, hk⟩

/-! ## Keys of maps -/

/-- The value of an entry is what its key finds, where the keys are distinct. -/
theorem mget_of_mem {xs : List MapEntry} {d k w : Value}
    (h : (map_keys xs).Pairwise fun a b => canonD a ≠ canonD b) (hm : MapEntry.MapEntry k w ∈ xs) :
    mget xs d k = w := by
  classical
  induction xs with
  | nil => cases hm
  | cons e xs ih =>
    obtain ⟨a, v⟩ := e
    simp only [map_keys, List.pairwise_cons] at h
    have hc : mget (.MapEntry a v :: xs) d k = if canonD k = canonD a then v else mget xs d k := by
      by_cases h : canonD k = canonD a
      · simp [mget, Lowered.keyCls, entryKey, clsVal, entryVal, h]
      · simp [mget, Lowered.keyCls, entryKey, h, Ne.symm h]
    rw [hc]
    rcases List.mem_cons.mp hm with he | hm
    · cases he; rw [ite_eq_left rfl]
    · rw [ite_eq_right fun he => h.1 k (by rw [map_keys_eq]; exact List.mem_map.mpr ⟨_, hm, rfl⟩) he.symm]
      exact ih h.2 hm

/-! ## Integers that are the code of no function value -/

mutual
theorem fo_noDflt : ∀ {T : Ty} {v a : Value}, DfltIn O P cd dt T v a → ¬ FoTy P T
  | _, _, _, .here _ _ _, hT => by simp [FoTy, foTy] at hT
  | _, _, _, .tuple _ h, hT => fos_noDflt h (by simpa only [FoTy, foTy] using hT)
  | _, _, _, .adt hF h, hT => fos_noDflt h (ctorTys_foTys hF hT)
  | _, _, _, .set _ _ h, hT => fo_noDflt h (by simpa only [FoTy, foTy] using hT)
  | _, _, _, .map _ _ h, hT => fo_noDflt h (by
      simp only [FoTy, foTy, Bool.and_eq_true] at hT; exact hT.2)
theorem fos_noDflt : ∀ {Ts : List Ty} {vs as : List Value}, DfltInL O P cd dt Ts vs as →
    ¬ foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true
  | _, _, _, .head h, hT => fo_noDflt h (by simp only [foTys, Bool.and_eq_true] at hT; exact hT.1)
  | _, _, _, .tail h, hT => fos_noDflt h (by simp only [foTys, Bool.and_eq_true] at hT; exact hT.2)
end

mutual
/-- No integer in the lowering of a value of a type of `noDflt` is the code of no function value. -/
theorem noDflt_ok {qf : Ty → Bool} : ∀ {T : Ty} {v a : Value},
    DfltIn O P cd (qf · = true) T v a → ¬ noDflt (pCs P) (pSs P) qf T = true
  | _, _, _, .here _ hq _, hT => by simp only [noDflt, hq] at hT; cases hT
  | _, _, _, .tuple _ h, hT => noDflts_ok h (by simpa only [noDflt] using hT)
  | _, _, _, .adt hF h, hT => fos_noDflt h (ctorTys_foTys hF (by simpa only [noDflt] using hT))
  | _, _, _, .set _ _ h, hT => noDflt_ok h (by simpa only [noDflt] using hT)
  | _, _, _, .map _ _ h, hT => noDflt_ok h (by simpa only [noDflt] using hT)
theorem noDflts_ok {qf : Ty → Bool} : ∀ {Ts : List Ty} {vs as : List Value},
    DfltInL O P cd (qf · = true) Ts vs as → ¬ noDflts (pCs P) (pSs P) qf Ts = true
  | _, _, _, .head h, hT => noDflt_ok h (by simp only [noDflts, Bool.and_eq_true] at hT; exact hT.1)
  | _, _, _, .tail h, hT => noDflts_ok h (by simp only [noDflts, Bool.and_eq_true] at hT; exact hT.2)
end

section Main
variable [FunTyping]
attribute [local instance] FunCodes.classes

variable [KeepsAdmitted O P]
variable (hO : O.Sound) (hTW : O.TypingWF P) (hC : ClassCodes O P cd)
  (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hKt0 : ∀ c tps s ks, K.kinds c tps = some (s, ks) → LK.tabFrees ks = true)
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (hF : HasTyFields P) {opn : Bool} (hX : opn = true → ¬IsExt P)
  {nf : Bool} (hNF : nf = true → O.NoOpaque P)
include hNF hO hTW hC hK hKt0 hGT hF hX

/-- `typed_of_low` for the types of `ctOk`, whose contracts say the same of all values of one class. -/
theorem typed_of_low_class {E : List Binding} {T : Ty}
    (hT : ctOk (pCs P) (pSs P) GT (totalFns P) nf opn T = true)
    (ht : HasTyOk (pSs P) T = true) (hQ : EqCov P (erase T)) {k : LK} {u v a b : Value}
    (hu : O.has_type P (.Env [] E) u T = true) (hv : O.has_type P (.Env [] E) v (erase T) = true)
    (ha : Own.VK K (codesT O P cd) k u a CT') (hk : k.tabFree = true)
    (hb : Coded O P cd K CT dt (erase T) v b)
    (hn : ¬ DfltIn O P cd dt (erase T) v b) (hc : canonD a = canonD b) :
    O.has_type P (.Env [] E) v T = true := by
  have tv := tcv_of_has_type_nil hO hTW hF ((hasTyOk_erase _).trans ht) (by rwa [erase_erase]) hv
  rw [erase_erase] at tv
  have tu := tcv_of_has_type_nil hO hTW hF ht hQ hu
  exact has_type_of_csame hO hTW hNF hX hGT (Γ := []) (fun _ => envV_nil _)
    (ctOk_sound hT) ((coded_csame hO hC hK hKt0 (erase_erase T) (.off tu) (.off tv) ha hk hb hc).resolve_right hn)
    tv hu hv

mutual
/-- **The lowering of a value decides its contracts at any depth**: a value `v` of the type `T` without
its contracts that is lowered to what a value `u` of `T` is lowered to is of `T`. -/
theorem typed_of_low {E : List Binding} : ∀ {T : Ty},
    deepOk (pCs P) (pSs P) GT (totalFns P) nf opn T = true →
    HasTyOk (pSs P) T = true → EqCov P (erase T) → ∀ {k : LK} {u v a b : Value},
      O.has_type P (.Env [] E) u T = true → O.has_type P (.Env [] E) v (erase T) = true →
      Own.VK K (codesT O P cd) k u a CT' → k.tabFree = true → Coded O P cd K CT dt (erase T) v b →
      ¬ DfltIn O P cd dt (erase T) v b →
      canonD a = canonD b → O.has_type P (.Env [] E) v T = true := by
  intro T hT ht hQ k u v a b hu hv ha hk hb hn hc
  match T, hT with
  | .RefinementType x B p, hT =>
    simp only [deepOk, Bool.and_eq_true] at hT
    simp only [HasTyOk] at ht
    simp only [erase] at hv hb hn
    rw [has_type_ref hO hTW] at hu ⊢
    simp only [erase] at hQ
    refine ⟨typed_of_low hT.1 ht hQ hu.1 hv ha hk hb hn hc, ?_⟩
    have tv := tcv_of_has_type_nil hO hTW hF ((hasTyOk_erase _).trans ht) (by rwa [erase_erase]) hv
    rw [erase_erase] at tv
    have tu := tcv_of_has_type_nil hO hTW hF ht hQ hu.1
    have hs := (coded_csame hO hC hK hKt0 (erase_erase B) (.off tu) (.off tv) ha hk hb hc).resolve_right hn
    have hE : CEnv (.admitted O P) O P [] E E := cenv_nil _ _
    have hE' := cenv_cons hE x (sameW_mono (fun _ hW => .inl hW) hs)
    obtain ⟨hp, hpure, hfv⟩ := predCheck_sound hT.2
    have hself := cenv_self hE'
    simp only [env_bind] at hu ⊢
    exact (holds_iff_evals hO hTW hGT hp hself.2.tenvq).2
      ((evals_cenv NotByResults.off (runs_of_sound hO hTW) hGT hp (KeepsAdmitted.lamsOk hO hGT hpure) hfv hE').1
        ((holds_iff_evals hO hTW hGT hp hself.1.tenvq).1 hu.2))
  | .TupleType Ts, hT =>
    simp only [deepOk] at hT
    simp only [HasTyOk] at ht
    simp only [erase] at hv hb hn
    obtain ⟨xs, rfl, hus⟩ := (has_type_tuple hO hTW).mp hu
    obtain ⟨ys, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    obtain ⟨ks, as, haT, ha, t1⟩ := low_tupleT hk ha
    obtain ⟨bs, hbT, hb⟩ := coded_tuple hb hvs.length_eq
    simp only [erase] at hQ
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, typeds_of_low hT ht
      (fun T hm => hQ.tuple _ (mem_erase_all_of hm)) hus hvs ha t1 hb
      (fun h => hn (.tuple hbT h)) (tupleOf_canonD haT hbT hc)⟩
  | .SetType A, hT =>
    simp only [deepOk] at hT
    simp only [HasTyOk] at ht
    simp only [erase] at hv hb hn
    obtain ⟨_, xs, rfl, -, hus, -⟩ := (has_type_set hO hTW).mp hu
    obtain ⟨_, ys, rfl, hbt, hvs, hd⟩ := (has_type_set hO hTW).mp hv
    obtain ⟨_, _, as, rfl, has, te⟩ := low_setT hk ha
    obtain ⟨_, bs, rfl, hbs⟩ := coded_set hb
    refine (has_type_set hO hTW).mpr ⟨_, _, rfl, ?_, fun y hy => ?_, hd⟩
    · simpa only [env_types, resolve_empty hO, erase_erase] using hbt
    · obtain ⟨b, hbm, r2⟩ := hbs.1 y hy
      obtain ⟨a, ham, he⟩ := (canonD_set_eq.mp hc).2 b hbm
      obtain ⟨x, hx, r1⟩ := has.2 a ham
      exact typed_of_low hT ht (by simp only [erase] at hQ; exact hQ.set) (hus x hx) (hvs y hy) r1 te r2
        (fun h => hn (.set hy hbm h)) he
  | .MapType A B, hT =>
    simp only [deepOk, Bool.and_eq_true] at hT
    obtain ⟨⟨hA, hFA, hFk⟩, hB⟩ := hT
    have hA := isErased_eq hA
    simp only [HasTyOk, Bool.and_eq_true] at ht
    simp only [erase] at hv hb hn hQ
    obtain ⟨_, _, xs, d, rfl, -, -, hud, hue, -⟩ := (has_type_map hO hTW).mp hu
    obtain ⟨_, _, ys, d', rfl, hkt, hvt, hvd, hve, hdist⟩ := (has_type_map hO hTW).mp hv
    obtain ⟨_, e, w, _, _, as, δ, rfl, h1, l1, te, tw⟩ := low_mapT hk ha
    obtain ⟨_, _, bs, δ', rfl, e', R, hR, h2, hd2, te'⟩ := coded_map hb
    rw [hA] at hve hkt
    have valU : ∀ {x}, ValOf xs d x → O.has_type P (.Env [] E) x B = true := fun h =>
      h.elim (fun h => h ▸ hud) fun ⟨_, h⟩ => (hue _ _ h).2
    have valV : ∀ {y}, ValOf ys d' y → O.has_type P (.Env [] E) y (erase B) = true := fun h =>
      h.elim (fun h => h ▸ hvd) fun ⟨_, h⟩ => (hve _ _ h).2
    have hAt : HasTyOk (pSs P) A = true := ht.1
    have keyU : ∀ {k w}, MapEntry.MapEntry k w ∈ xs → TCV O P A k := fun h => by
      have := tcv_of_has_type_nil hO hTW hF hAt hQ.mapK (hue _ _ h).1; rwa [hA] at this
    have keyV : ∀ {k w}, MapEntry.MapEntry k w ∈ ys → TCV O P A k := fun h => by
      have := tcv_of_has_type_nil hO hTW hF hAt hQ.mapK (hve _ _ h).1; rwa [hA] at this
    have H := look_match_eqv (E := fun x y => O.has_type P (.Env [] E) x B = true ↔
        O.has_type P (.Env [] E) y B = true) (fun h => h.symm) (fun h h' => h.trans h')
      (looks_of_mapLooks l1 h1) h2 hc (Own.vk_leftD e) (Own.vk_leftD e')
      (fun p hp q hq c c' r1 r2 h => by
        obtain ⟨_, hm⟩ := entryKeys_mem hp
        obtain ⟨_, hm'⟩ := entryKeys_mem hq
        exact low_canonD hK hKt0 hFA hA (keyU hm) (keyV hm') r1 te r2 te' h)
      (fun x hx he => ⟨hx, Own.vk_leftD w _ _ _ (mapLooks_default l1 h1) he.symm⟩) hd2
      fun x y c c' hx hy _ hc' r1 r2 h => ⟨fun _ => typed_of_low hB ht.2 hQ.mapV (valU hx) (valV hy) r1.2 tw
        (hR _ _ r2) (fun h => hn (.map hy hc' h)) h, fun _ => valU hx⟩
    have hdt : O.has_type P (.Env [] E) d' B = true := typed_of_low hB ht.2 hQ.mapV hud hvd
      (mapLooks_default l1 h1) tw (hR _ _ h2.1)
      (fun h => hn (.map (.inl rfl) (.inl rfl) h)) (canonD_map_cls.mp hc).1
    obtain ⟨n, hdist⟩ := hdist
    have hpw := distinct_fo hO.toSoundRest hFA (FoKeys.of_foKeys hFk) (fun x hx => by
      rw [map_keys_eq] at hx
      obtain ⟨⟨k, w⟩, hm, rfl⟩ := List.mem_map.mp hx
      exact tcv_valTy (keyV hm)) hdist
    refine (has_type_map hO hTW).mpr ⟨_, _, _, _, rfl, ?_, ?_, hdt, fun k w hm => ⟨(hve _ _ hm).1, ?_⟩,
      _, hdist⟩
    · exact hkt
    · simpa only [env_types, resolve_empty hO, erase_erase] using hvt
    · rw [← mget_of_mem (d := d') hpw hm]
      exact (H k).mp (valU (mget_valOf _ _ _))
  | .IntegerType, hT | .BooleanType, hT | .UnitType, hT | .CharType, hT | .RealType, hT
  | .StringType, hT | .BVType _ _, hT | .FPType _ _, hT | .RoundingModeType, hT | .TypeParameter _, hT
  | .BagType _, hT | .ADTType _ _, hT | .PropType, hT | .FunctionType _ _, hT | .PiType _ _, hT
  | .SigmaType _ _, hT =>
    exact typed_of_low_class hO hTW hC hK hKt0 hGT hF hX hNF (by simpa only [deepOk] using hT) ht hQ hu hv ha hk hb hn hc
/-- `typed_of_low` position by position. -/
theorem typeds_of_low {E : List Binding} : ∀ {Ts : List Ty},
    deepOks (pCs P) (pSs P) GT (totalFns P) nf opn Ts = true →
    HasTysOk (pSs P) Ts = true → (∀ T ∈ Ts, EqCov P (erase T)) →
    ∀ {ks : List LK} {us vs as bs : List Value},
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) us Ts →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs (erase_all Ts) →
      Own.VKs K (codesT O P cd) ks us as CT' → LK.tabFrees ks = true → CodedL O P cd K CT dt (erase_all Ts) vs bs →
      ¬ DfltInL O P cd dt (erase_all Ts) vs bs → canonDs as = canonDs bs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, _, _, hv, _, _, _, _, _ => by
    simp only [erase_all] at hv; cases hv; exact .nil
  | T :: Ts, hT, ht, hQ, ks, _, _, as, _, hu, hv, ha, hk, hb, hn, hc => by
    simp only [deepOks, Bool.and_eq_true] at hT
    simp only [HasTysOk, Bool.and_eq_true] at ht
    simp only [erase_all] at hv hb hn
    cases hu with | cons hu hus => cases hv with | cons hv hvs => cases hb with | cons hb hbs =>
    cases ks <;> cases as <;> simp only [Own.VKs] at ha
    simp only [LK.tabFrees, Bool.and_eq_true] at hk
    simp only [canonDs, List.cons.injEq] at hc
    exact .cons (typed_of_low hT.1 ht.1 (hQ T List.mem_cons_self) hu hv ha.1 hk.1 hb (fun h => hn (.head h)) hc.1)
      (typeds_of_low hT.2 ht.2 (fun U hU => hQ U (List.mem_cons_of_mem _ hU)) hus hvs ha.2 hk.2 hbs
        (fun h => hn (.tail h)) hc.2)
end

end Main

end Inox.Joined
