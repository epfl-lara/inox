/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GuardElem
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
# Typing symbols guard the parameters of maps over Booleans and bit-vectors

A map over Booleans or bit-vectors is a table: the equality of the semantics compares two such maps
key by key (`canonK`), and not by their defaults. Its type has no kind of elements (`ekOf`), but one of
`tabK`, where the kind of its keys is one of tables (`LK.isTab`). A value `w` of the sort of such a
type at which the typing symbol of the type is `true` has the SMT value of what a value `v` of the type
is lowered to, so the two look up the same values at each key of the type (`mget_canonK_fin`). So `w`
is what `v` is lowered to (`tab_rightK`), where the default of `w` and the values of its entries are
what some values are lowered to, as `ontoTy` of the type of the values says (`guardUp_tab`). The keys
that `w` stores are values of the lowered type of the keys: keys of the table, which keys are lowered
to, or keys that no key is lowered to (`LK.tabExtra`), which no lookup of the map reads.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)
open Inox.Encoded (IsPrim)

/-- Maps over Booleans or bit-vectors of one type that have the same normal form for `canonK` look
up values of the same normal form at each key of the type. -/
theorem mget_canonK_fin {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = true) (he : erase k' = erase k)
    (h : canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e)) :
    ∀ κ ∈ tagKeys (erase k), canonK (mget xs d κ) = canonK (mget ys e κ) := by
  intro κ hκ
  have hp := tagKeys_prim hκ
  have h1 : canonK κ = κ := by cases κ <;> simp_all [IsPrim, canonK]
  have h2 := (canonK_map_fin hk he).mp h κ hκ
  rw [lookupC_clsK, lookupC_clsK] at h2
  rw [← mgetK_prim hp, ← mgetK_prim hp]
  simpa only [mgetK, h1] using h2

/-- `tab_right` where the maps look up values of the same normal form at the keys of the table,
whatever their defaults: the default of the map of the right is what some value is related to. -/
theorem tab_rightK {Rk Rw : Value → Value → Prop} {L X : List Value} (hLp : ∀ a ∈ L, IsPrim a = true)
    (hLm : ∀ a a', Rk a a' → a' ∈ L) {xs xs' ys : List MapEntry} {d d' e : Value}
    (hx : TabRel Rk Rw L X xs d xs' d')
    (hg : ∀ a', a' ∈ L ∨ a' ∈ X → canonD (mget xs' d' a') = canonD (mget ys e a'))
    (hd : ∀ a', ∀ v v', Rw v v' → canonD v' = canonD (mget ys e a') → Rw v (mget ys e a'))
    (hu : ∃ u, Rw u e)
    (hy : ∀ a' ∈ entryKeys ys, (∃ a, FoV a ∧ Rk a a') ∨ a' ∈ X)
    (hn : ((entryKeys ys).map canonD).Nodup) :
    TabRel Rk Rw L X xs d ys e := by
  have hT : ∀ {v a'}, a' ∈ L ∨ a' ∈ X → Rw v (mget xs' d' a') → Rw v (mget ys e a') :=
    fun {v a'} ha h => hd a' _ _ h (hg a' ha)
  rw [tabRel_iff hLp] at hx ⊢
  have hkL : ∀ a' ∈ entryKeys ys, a' ∈ L ∨ a' ∈ X := fun a' ha =>
    (hy a' ha).imp (fun ⟨_, _, r⟩ => hLm _ _ r) id
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, hkL, hu, fun a' b' hm => ?_⟩
  · obtain ⟨a, fa, r1, r2⟩ := hx.1 a' ha
    exact ⟨a, fa, r1, hT (.inl ha) r2⟩
  · obtain ⟨a', hm, r1, r2⟩ := hx.2.1 a ha hn
    exact ⟨a', hm, r1, hT (.inl hm) r2⟩
  · have hL := hkL a' (mem_entryKeys hm)
    obtain ⟨b, r⟩ : ∃ b, Rw b (mget xs' d' a') := by
      rcases mget_mem xs' d' a' with h | ⟨c, hc, -⟩
      · rw [h]; exact hx.2.2.2.1
      · exact hx.2.2.2.2 _ _ hc
    have r' := hT hL r
    rw [mget_of_nodup hn hm] at r'
    exact ⟨_, r'⟩

/-- The types of keys compared key by key are closed. -/
theorem tyClosed_of_finTag {T : Ty} (h : finTag T = true) : Inox.Local.tyClosed T = true := by
  cases T <;> simp [finTag] at h <;> rfl

/-- The kind of a map of `tabK` is that of `kA`. -/
theorem tabK_kA {τ : List (Id × Id)} {ds : Insts} {cg : Ty → Option Id}
    (hn : ∀ s, ds s = true → ds.name s [] = s) {A B : Ty} {k : LK} (h : tabK τ ds A B = some k) :
    kA τ ds.dom ds.nm cg (.MapType A B) = some k := by
  obtain ⟨kk, kw, hk, hw, -, rfl⟩ := tabK_spec h
  simp only [kA, ekOf_kA hn hk, ekOf_kA hn hw]

/-- `ek_ofTy` of a map of `tabK`. -/
theorem tab_ofTy [FunTyping] {O : Oracle} {P : Program} {vars : List Binding} {τ : List (Id × Id)}
    {ds : Insts} (hO : O.Sound) (hTW : O.TypingWF P)
    (hn : ∀ s, ds s = true → ds.name s [] = s) (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ vars v,
      O.has_type P (.Env [] vars) v (.ADTType s Us) = true → OfTy (pCs P) (pSs P) (.ADTType s Us) v)
    {A B : Ty} {k : LK} (h : tabK τ ds A B = some k) {v : Value}
    (hv : O.has_type P (.Env [] vars) v (.MapType A B) = true) : OfTy (pCs P) (pSs P) (.MapType A B) v := by
  have := kA_ofTyE (n := sizeOf v + 1) (Q := fun E => env_types E = []) hO hTW
    (fun tys vs x y u uenv hE hl => by cases hE; simp [lookup_type] at hl)
    (fun E x v hE => by rw [Inox.Simplified.env_types_bind, hE])
    (fun s args E hE he v _ hv => by
      obtain ⟨tys, vars⟩ := E
      cases hE
      simp only [env_types, resolve_all_empty hO] at he ⊢
      exact hd s args _ (ekOf_dom hn he) vars v hv) _ (.MapType A B) (.Env [] vars) v (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) rfl hv (k := k) (by simpa only [env_types, resolve_empty hO] using tabK_kA hn h)
  simpa only [env_types, resolve_empty hO] using this

/-- `vk_elK_codes` at the kind of a map whose keys and values are of kinds of elements. -/
theorem vk_tab_codes {K : CMap} {C C' : Codes} {CT CT' : DCodes} {E : Id → Bool}
    (hE : ElCtors E K.kinds) (hrep : C.rep = C'.rep) {A B : Option Ty} {k w : LK} (hk : elK E k = true)
    (hw : elK E w = true) {v v' : Value} (h : VK K C (.mmap A B k w) v v' CT) :
    VK K C' (.mmap A B k w) v v' CT' := by
  obtain ⟨u, r, h⟩ := vk_rep.mp h
  refine vk_rep.mpr ⟨u, hrep ▸ r, ?_⟩
  cases u <;> cases v' <;> try exact h.elim
  simp only [Own.VK] at h ⊢
  exact ⟨h.1, mapLooks_mono (fun _ _ h => own_elK_codes hE hk h) (fun _ _ h => own_elK_codes hE hw h) h.2⟩

theorem tabElemK_spec {τ : List (Id × Id)} {ds : Insts} {T : Ty} {k : LK} (h : tabElemK τ ds T = some k) :
    ∃ A B kk, T = .MapType A B ∧ ekOf τ ds A = some kk ∧ kk.isTab = true ∧ tabK τ ds A B = some k := by
  cases T <;> simp only [tabElemK, reduceCtorEq] at h
  rename_i A B
  split at h
  · next hA =>
    obtain ⟨kk, hkk, ht⟩ := (Option.any_eq_true _ _).mp hA
    exact ⟨A, B, kk, rfl, hkk, ht, h⟩
  · cases h

variable [FunTyping] [FunCodes]

/-- `guardUp_ek` at a map over keys of a kind of tables (`tabElemK`), whose values are of a kind of
elements and given by values of the input (`ontoTy`): a value `w` of the sort of its type at which the
typing symbol is `true` has the SMT value of what a value `v` of the type is lowered to, so the two
look up values of the same normal form at each key of the type (`mget_canonK_fin`), which these values,
with no maps over Booleans or bit-vectors (`finFreeD`), have for `canonD` too. So `w` is what `v` is
lowered to (`tab_rightK`, with `kA_right` of its values and `kA_onto` of its keys and default). -/
theorem guardUp_tab {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) {D : List Data} (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {S : LSig} {C C' : Codes} (hrep : C'.rep = C.rep) (hrp : C.Plain) {Cd : Vals} {CT : DCodes} {cd : Ty → Value → Int}
    {τ τs : List (Id × Id)} {ds : Insts} {dk : Id → List Ty → Bool} {ky : Ty → Bool} {E : Id → Bool}
    {M : List (Ty × Id)} {ns : List Id}
    (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ vars v,
      O.has_type Ps (.Env [] vars) v (.ADTType s Us) = true → OfTy (pCs Ps) (pSs Ps) (.ADTType s Us) v)
    [LowKeys S.cmap τs M]
    (hU : ∀ n, DataOnto O P S.cmap C Cd CT τ τs ds.dom ds.nm E dk M n) {dr : Id → List Ty → Bool}
    (hUr : ∀ n, DataRight O P D S.cmap C CT ds.dom ds.nm dr M n)
    (hnm : ∀ s, ds s = true → ds.name s [] = s)
    (hky : ∀ A k, kA τ ds.dom ds.nm (fun _ => none) A = some k → ky A = true → foK E k = true)
    (hE : ElCtors E S.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hK : ∀ c tps d tps' c', S.cmap c tps = some c' → S.cmap d tps' = some c' → c = d)
    (hDt : DataHas cd Cd S.cmap C CT (pCs Ps) (pSs Ps) τ τs M ds)
    (hns : fieldDataN ns D = true) {g : Id} {T : Ty} {k : LK} (hk : tabElemK τ ds T = some k)
    (hDc : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → HasColls Cd.coll v)
    (hok : tabTyOk D τ τs M T = true)
    (hm : ∀ A B, T = .MapType A B → ky A = true ∧
      ontoTy τs dk (fun _ => false) ky B = true ∧ rightTy (ontoTy τs dk (fun _ => false) ky) ky dr B = true ∧
      finFreeD D (lowTy τs M B) = true)
    (hn : fieldTyN ns (lowTy τs M T) = true)
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy τs M T))) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = some (lowTy τs M T)) {Sk : List Id} (hSk : Sk.all (keysCData D Sk) = true)
    (htg : tagsB S Sk k (lowTy τs M T) = true)
    (hG : G g = some (typingGB m D O Ps S.cmap C' (.Env [] []) k T)) :
    GuardUp G O Ps P S C Cd CT (some g) T (lowTy τs M T) k := by
  obtain ⟨A, B, kk, rfl, hkk, hkt, hk⟩ := tabElemK_spec hk
  obtain ⟨-, hoB, hrB, hfB⟩ := hm A B rfl
  obtain ⟨kk', kw, hkk', hkw, hfA0, rfl⟩ := tabK_spec hk
  cases hkk.symm.trans hkk'
  have helk : elK E kk = true := ekOf_elK hdE hkk
  have helw : elK E kw = true := ekOf_elK hdE hkw
  have hwA := ekOf_kA (cg := fun _ => none) hnm hkw
  obtain ⟨hfin, htk⟩ := ekOf_tabKeys (τs := τs) (M := M) hkk hkt
  have hL : Lowered.tabAt (some (erase A)) kk = some kk.tabKeys := by
    simp only [Lowered.tabAt, Lowered.tabAtB, Option.any_some, erase_erase, hfA0, hkt, Bool.and_self,
      ite_true]
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨_, Inox.Lowered.guardVal_graph hG rfl, fun hb E0 hE0 => ?_⟩⟩
  have hw : HasV D w (lowTy τs M (.MapType A B)) := hasV_of_has_type_k hO hD hns hPD (sizeOf w + 1) w _ E'
    (Nat.lt_succ_self _) hn (tab_frag hF hok) (hwf E' w) hwt
  obtain ⟨v', htr, hv', k2, hlk, v, ht, hvk⟩ :=
    typingGB_typed rfl hty hD.nodup hSk (tagsAt_of_tagsB _ _ htg) hw
      (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  have hnf : (LK.mmap (some (erase A)) (some (erase B)) kk kw).noFn = true := by
    simp only [LK.noFn, noFn_foK (elK_foK helk), noFn_foK (elK_foK helw), Bool.and_self]
  cases like_eq hnf hlk
  have hof := tab_ofTy hO hTW hnm hd hk ht
  have hvk := vk_tab_codes (C' := C) (CT' := CT) hE hrep helk helw hvk
  have hc := (trV_canonK_eq hD (tab_eq hF hok) hv' hw).mp htr
  have hvw : VK S.cmap C (.mmap (some (erase A)) (some (erase B)) kk kw) v w CT := by
    simp only [lowTy] at hwt hw hv'
    obtain ⟨kt, vt, es, e, rfl, hkt', -, hde, hes, fuel, hdi⟩ := (has_type_map hO hTP).mp hwt
    rw [Inox.Local.resolve_closed hO _ (tyClosed_of_finTag hfin)] at hkt'
    have hEq : EqTy D (lowTy τs M A) := ek_eq hF (by
      simp only [tabTyOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1)
    have hfk : finFreeD D (lowTy τs M A) = true := by
      simp only [tabTyOk, Bool.and_eq_true] at hok; exact hok.2
    obtain ⟨A₁, B₁, es₁, e₁, he₁, hA₁, -, -, -, -, hVd, hVe⟩ := hasV_map hw
    cases he₁
    obtain ⟨A₂, B₂, xs', d', rfl, hA₂, -, -, -, -, hVd', hVe'⟩ := hasV_map hv'
    have hs := fun a b (h : MapEntry.MapEntry a b ∈ es) => sizeOf_entries h
    simp only [entKey, entVal] at hs
    have hsz : sizeOf (Value.MapV kt vt es e) < sizeOf (Value.MapV kt vt es e) + 1 := Nat.lt_succ_self _
    simp only [Value.MapV.sizeOf_spec] at hsz
    have hB : ∀ b, b = e ∨ (∃ a, MapEntry.MapEntry a b ∈ es) → sizeOf b < 1 + sizeOf kt + sizeOf vt +
        sizeOf es + sizeOf e + 1 ∧ O.has_type P E' b (lowTy τs M B) = true ∧ HasV D b (lowTy τs M B) := by
      rintro b (rfl | ⟨a, hm⟩)
      · exact ⟨by omega, hde, hVd⟩
      · exact ⟨by have := hs a b hm; omega, (hes a b hm).2, (hVe _ hm).2⟩
    have hmB : ∀ a', mget es e a' = e ∨ ∃ a, MapEntry.MapEntry a (mget es e a') ∈ es := fun a' => by
      rcases mget_mem es e a' with h | ⟨b, h, -⟩
      · exact .inl h
      · exact .inr ⟨b, h⟩
    have hmB' : ∀ a', HasV D (mget xs' d' a') (lowTy τs M B) := fun a' => by
      rcases mget_mem xs' d' a' with h | ⟨b, h, -⟩
      · rw [h]; exact hVd'
      · exact (hVe' _ h).2
    rw [vk_own hrp] at hvk ⊢
    cases v <;> simp only [Own.VK] at hvk ⊢
    simp only [← vk_own hrp] at hvk ⊢
    rw [mapLooks_some hL] at hvk ⊢
    refine ⟨LowKeys.keyTag_erase hkt', tab_rightK (fun _ => tabAt_prim hL) (fun _ _ r => Own.vk_tab_mem hL ((vk_own hrp).mp r))
      hvk.2 (fun a' ha => ?_) (fun a' x x' h1 h2 => ?_) ?_ (fun a' ha => ?_) ?_⟩
    · have hA := hA₂.trans hA₁.symm
      have hfA : finTag (erase A₂) = true := by rw [hA₂]; exact hfin
      have := mget_canonK_fin hfA hA.symm hc a' (by rw [hA₂]; exact (htk a').mpr ha)
      rwa [canonK_eq_canonD (noFin_hasV hfB (hmB' a')),
        canonK_eq_canonD (noFin_hasV hfB (let ⟨h1, h2, h3⟩ := hB _ (hmB a'); h3))] at this
    · obtain ⟨h3, h4, h5⟩ := hB _ (hmB a')
      exact kA_right (E := E) (Q := E) (cg := fun _ => none) hO hTP hrp (hU _) hD hPD (hUr _)
        (fun _ _ _ h => by cases h) hK hE.fo hky
        (fun s Us hd _ => by simpa only [elK] using hdE s Us _ (ekOf_dom hnm hd)) hE.1
        (fun c s tps ks hks hs => keysFos_of_el (hE.2 _ _ _ _ hks hs)) hwA hrB h3 h4 h5 h1 h2
    · obtain ⟨x, -, -, h⟩ := kA_onto (E := E) (cg := fun _ => none) hO hTP hrp (hU _)
        (fun _ _ _ h => by cases h) hK hE.fo hky hwA hoB (n := sizeOf e + 1) (Nat.lt_succ_self _) hde
      exact ⟨x, h⟩
    · obtain ⟨b, hm⟩ := entryKeys_mem ha
      rcases (htk a').mp (mem_tagKeys hfin (hVe _ hm).1) with hL' | hX
      · obtain ⟨x, hx, r⟩ := Own.vk_tab_pre (K := S.cmap) (C := C) (CT := CT) hL hL'
        exact .inl ⟨x, .prim hx, (vk_own hrp).mpr r⟩
      · exact .inr hX
    · refine canonD_nodup_of_distinct hO hD hPD hEq hfk hdi fun x hx => ?_
      obtain ⟨b, hm⟩ := entryKeys_mem hx
      exact (hVe _ hm).1
  suffices h : O.has_type Ps E0 v (.MapType A B) = true from
    ⟨v, hTW.not_false (q := .has_type Ps E0 v (.MapType A B)) h, tab_has hDt hk hof (hDc _ _ ht), hvw,
      .inl h⟩
  obtain ⟨tys0, vars⟩ := E0
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := v) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this
  exact this.symm.trans ht

end Inox.Joined
