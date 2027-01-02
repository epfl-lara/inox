/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassLow
public import Inox.Joined.CollLow
public import Inox.Joined.FnLink
public import Inox.Joined.TypedOfTy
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
# Results of function values that are lowered along their types

A result of an application of a function value may be a set, a map or a value of a datatype with
function values inside, at any depth. Such results have the kind of their type (`Link.fnK`) and are
lowered along the type (`Link.lowK`). This file shows what the applications need of them: the kind
relates a value to every lowering of the normal form of its own (`fnK_vk_right`), the lowering is a
value of the type that Logos has (`lowHasV_link`), and the values of one class have lowerings of one
normal form (`fnK_csame`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)

variable {L : Link} {R : InputRead} {br : ByResults}

/-- The kind of a type relates a value of the type to the lowering of each value of the type that has
the normal form of its own. -/
theorem fnK_vk_right (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {O : Oracle} {CT : DCodes}
    {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]
    {T : Ty} {k : LK} (h : L.fnK R T = some k)
    (hC : ∀ F h ps b e, L.cgFn R (erase F) = some h →
      VK (L.sig R).cmap (codesT O R.program cd) (.code h) (.ClosureV ps b e)
        (.IntV (cd F (.ClosureV ps b e))) CT)
    {y z : Value} (hy : Rep R.ctors R.sorts T y) (hz : Rep R.ctors R.sorts T z)
    (he : canonD (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T z) =
      canonD (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T y)) :
    VK (L.sig R).cmap (codesT O R.program cd) k y
      (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T z) CT := by
  have hEl := link_elKinds L R
  exact vk_rightD hK hEl.1 (fun k hf => vk_keepsD codesT_plain hK (ElCtors.fo hEl) hf)
    (fun c s tps ks hks hE => kfP_keys (fnK_spec h).1 hks hE) codesT_plain (fnK_spec h).2.2 _ _ _ _
    (fnK_vk hK h hC hy) (fnK_vk hK h hC hz) he.symm

/-- The results that are lowered along their types are lowered to values of the types that Logos has
for them. -/
theorem lowHasV_link [FunTyping] {D : List Data} (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true)
    {cd : Ty → Value → Int} :
    LowHasV cd (L.sig R).ctors R.ctors R.sorts D L.τ L.τs L.μ (L.ds R) :=
  fun hk hok hv => fnK_hasV hF hrm (lowK_spec hk) hok (rep_self hv)

section
variable {O : Oracle} {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]

/-- The fields of the datatypes of `kf` have kinds without maps over Booleans or bit-vectors. -/
theorem kfNoFin_spec (h : L.kfNoFin R = true) {s : Id} {tps : List Ty} (hd : L.kfdom s tps = true)
    {c : Id} {fs : List Param} (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) {ks : List LK}
    (hks : kAs L.τ L.kfdom L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s tps c) = some ks) :
    LK.noFinKeyss ks = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp h _ (kfdom_mem hd)) _
    (Inox.Simplified.lookup_ctor_mem hc).1
  simpa only [bne_self_eq_false, Bool.false_or, hks] using h

/-- The parts of a type with a kind without maps over Booleans or bit-vectors have such kinds, and
the lowering of the keys of maps keeps their equality. -/
theorem lowParts_link (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {CT : DCodes}
    (hC : ∀ F h ps b e, L.cgFn R (erase F) = some h →
      VK (L.sig R).cmap (codesT O R.program cd) (.code h) (.ClosureV ps b e)
        (.IntV (cd F (.ClosureV ps b e))) CT) (hkn : L.kfNoFin R = true) :
    LowParts O R.program cd (L.sig R).ctors L.τ τs L.μ
      fun T => ∃ k, L.fnK R T = some k ∧ k.noFinKeys = true := by
  have mk : ∀ {T k}, L.kfOk R = true → kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k →
      keysFo (L.sig R).eqSorts (L.kfP R) k = true → k.noFinKeys = true →
      ∃ k, L.fnK R T = some k ∧ k.noFinKeys = true :=
    fun {T k} h h1 h2 h3 => ⟨k, by
      show (if L.kfOk R then _ else none) = _
      rw [ite_eq_left h, h1]
      exact Option.filter_eq_some_iff.mpr ⟨rfl, h2⟩, h3⟩
  have mks : L.kfOk R = true → ∀ {Ts : List Ty} {ks : List LK},
      kAs L.τ L.kfdom L.nmE (L.cgFn R) Ts = some ks →
      keysFos (L.sig R).eqSorts (L.kfP R) ks = true → LK.noFinKeyss ks = true →
      ∀ T ∈ Ts, ∃ k, L.fnK R T = some k ∧ k.noFinKeys = true := by
    intro hk Ts
    induction Ts with
    | nil => simp
    | cons T Ts ih =>
      intro ks h1 h2 h3
      simp only [kAs] at h1
      split at h1 <;> cases h1
      next h1 hks =>
      simp only [keysFos, Bool.and_eq_true] at h2
      simp only [LK.noFinKeyss, Bool.and_eq_true] at h3
      exact List.forall_mem_cons.mpr ⟨mk hk h1 h2.1 h3.1, ih hks h2.2 h3.2⟩
  have hEl := link_elKinds L R
  constructor
  case refine =>
    rintro x T p ⟨k, h, hn⟩
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    exact mk hk (by simpa only [kA] using h1) h2 hn
  case tuple =>
    rintro Ts ⟨k, h, hn⟩
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    simp only [kA] at h1
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact mks hk hks h2 (by simpa only [LK.noFinKeys] using hn)
  case set =>
    rintro A ⟨k, h, hn⟩
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    simp only [kA] at h1
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact mk hk he h2 (by simpa only [LK.noFinKeys] using hn)
  case map =>
    rintro A B ⟨k, h, hn⟩
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    simp only [kA] at h1
    split at h1 <;> cases h1
    next kk w h1 hw =>
    simp only [keysFo, Bool.and_eq_true] at h2
    simp only [LK.noFinKeys, Bool.and_eq_true] at hn
    obtain ⟨⟨hf, hkk⟩, hww⟩ := h2
    obtain ⟨k', hk', hn'⟩ := mk hk h1 hkk hn.1.2
    obtain rfl : kk = k' := Option.some.inj (h1.symm.trans (fnK_spec hk').2.1)
    refine ⟨⟨_, hk', hn'⟩, mk hk hw hww hn.2, fun a b ha hb => ?_⟩
    have ha : Rep R.ctors R.sorts A a := rep_self (ofTy_of_tcv ha)
    have hb : Rep R.ctors R.sorts A b := rep_self (ofTy_of_tcv hb)
    have fo : ∀ {y}, Rep R.ctors R.sorts A y → FoV y := fun {y} hy =>
      lowA_foV (E := (L.sig R).eqSorts) (fun s tps hd he c fs hc => by
        obtain ⟨_, _, _, _, _, _, _, -, -, hf⟩ := kfOk_spec hk hd
        obtain ⟨-, ks, h1, h2, -⟩ := hf c fs hc
        exact ⟨ks, h2, elKs_foKs (hEl.2 _ _ _ _ h1 he)⟩) _ y A (Nat.lt_succ_self _) hy h1 hf
    exact (vk_keepsD codesT_plain hK (ElCtors.fo hEl) hf _ _ _ _ (fo ha) (fo hb)
      (fnK_vk (τs := τs) hK hk' hC ha) (fnK_vk (τs := τs) hK hk' hC hb)).symm
  case adt =>
    rintro s tps ⟨k, h, -⟩ c Fs hF
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    simp only [kA] at h1
    split at h1 <;> cases h1
    next hd =>
    obtain ⟨tparams, inv, eq, hs, hl, _, _, -, -, hf⟩ := kfOk_spec hk hd
    obtain ⟨fs, hc, hFs⟩ : ∃ fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
        Fs = (param_types fs).map (esubst fun x => (tparams.zip (erase_all tps)).lookup x) := by
      have hs' : lookup_sort (pSs R.program) s = .Ok (.Sort s tparams inv eq) := hs
      unfold ctorTys at hF
      rw [hs'] at hF
      split at hF
      · next c' s' fs tp _ _ _ hc h' =>
        cases h'
        split at hF <;> cases hF
        next hb =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨rfl, -⟩ := hb
        obtain ⟨_, _, he⟩ := (Inox.Simplified.lookup_ctor_mem hc).2
        cases he
        exact ⟨fs, hc, rfl⟩
      · cases hF
    obtain ⟨-, ks, -, h2, h3⟩ := hf c fs hc
    refine ⟨mks hk h2 h3 (kfNoFin_spec hkn hd hc h2), ?_⟩
    rw [hFs]
    exact erase_fieldsAt (kindsF_link hk) hd hc hs
  case prop => rintro ⟨k, h, -⟩; simpa [kA] using (fnK_spec h).2.1
  case bag => rintro A ⟨k, h, -⟩; simpa [kA] using (fnK_spec h).2.1
  case sigma =>
    rintro ps B ⟨k, h, hn⟩
    obtain ⟨hk, h1, h2⟩ := fnK_spec h
    exact mk hk (by rwa [kA_sigma] at h1) h2 hn
  case fin =>
    rintro A B ⟨k, h, hn⟩
    obtain ⟨-, h1, -⟩ := fnK_spec h
    simp only [kA] at h1
    split at h1 <;> cases h1
    simp only [LK.noFinKeys, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at hn
    rw [erase_erase] at hn
    exact hn.1.1

/-- **The values of one class at a type with a kind have lowerings of one normal form**, whatever
sets, maps and datatypes of function values the type has inside. -/
theorem fnK_csame (hFit : Fits (World O R.program) (.admitted O R.program) R.program) (hCC : ClassCd O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {CT : DCodes}
    (hC : ∀ F h ps b e, L.cgFn R (erase F) = some h →
      VK (L.sig R).cmap (codesT O R.program cd) (.code h) (.ClosureV ps b e)
        (.IntV (cd F (.ClosureV ps b e))) CT)
    {T : Ty} {k : LK} (h : L.fnK R T = some k) (hn : k.noFinKeys = true) (hkn : L.kfNoFin R = true)
    {a b : Value} (hab : CSame O R.program (erase T) a b) :
    canonD (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T a) =
      canonD (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T b) := by
  refine lowEq_of_csame (lowParts_link (O := O) hK hC hkn) (fun T a b ha hG hs => ?_) hFit ⟨k, h, hn⟩ hab
  obtain ⟨-, c, rfl, hF⟩ := hCC
  cases T <;> simp only [isArrow, Bool.false_eq_true] at ha
  · refine hF _ _ a b ?_ hs
    rw [← erase, erase_erase]
  · next ps B =>
    refine hF _ _ a b ?_ hs
    have := erase_erase (.PiType ps B)
    simpa only [erase] using this
end

end Inox.Joined
