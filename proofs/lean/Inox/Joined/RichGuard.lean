/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Joined.LinkRich
public import Inox.Joined.MapFree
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
# The typing of the datatypes that are lowered along the types of their fields

A value of the query that has the SMT value of what a value of a datatype of `Link.kd` is lowered to has
the SMT value of a value that the program of the query types: that of its lowering by the types of its
fields (`lowA`), whatever the refinements of the fields are, where the datatype has no maps.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

/-- The datatypes of Logos of `Link.mapFree` are those of values of the types of the link. -/
theorem mapFree_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} {i : Id} (h : i ∈ L.mapFree R r) {s : Id} {Us : List Ty}
    (hd : L.kdom s Us = true) {vars : List Binding} {v : Value}
    (hv : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    OfTy R.ctors R.sorts (.ADTType s Us) v := by
  unfold Link.mapFree at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    exact ofTy_of_tcv (P := R.program)
      (tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hc.1) (hc.2 _ (kdom_mem hd)).1
        (by simpa only [erase] using eqCovB_ok (hc.2 _ (kdom_mem hd)).2) hv)
  · cases h

theorem rich_guard [FunTyping] [FunCodes] {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} {P : Program} {cd : Ty → Value → Int}
    {C : Codes} (hrp : C.Plain) {CT : DCodes} (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hmf : mapFreeD (dataOf r) (L.mapFree R r) = true)
    (hT : ∀ s Us, L.kdom s Us = true → L.kdOk R = true → ∀ vars v,
      O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true →
      OfTy R.ctors R.sorts (.ADTType s Us) v → ekTyOk (dataOf r) L.τ L.τs L.μ (.ADTType s Us) = true →
      ∀ env', O.has_type P env' (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s Us) v)
        (lowTy L.τs L.μ (.ADTType s Us)) = true) :
    ∀ s Us, (L.ds R).rich s Us = true →
      mapFreeIn (L.mapFree R r) (lowTy L.τs L.μ (.ADTType s Us)) = true →
      ekTyOk (dataOf r) L.τ L.τs L.μ (.ADTType s Us) = true → ∀ vars v v' w,
      O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true →
      VK (L.sig R).cmap C (.data ((L.ds R).name s (erase_all Us))) v v' CT →
      trV (dataOf r) v' = trV (dataOf r) w → HasV (dataOf r) w (lowTy L.τs L.μ (.ADTType s Us)) →
      ∃ u, TypedAs (dataOf r) O P (lowTy L.τs L.μ (.ADTType s Us)) w u := by
  intro s Us hr hm hok vars v v' w hv hk ht hw
  obtain ⟨hd, -, hkd, hE⟩ := richAt_spec hr
  have hof := mapFree_ofTy hO hTW (List.contains_iff_mem.mp hm) hd hv
  have hvk := kdom_vk (cd := cd) (τs := L.τs) (C := C) (CT := CT) hK hrp hkd hd (rep_self hof)
  have hu := kdom_hasV (cd := cd) hFo hrm hkd hd (rep_self hof)
  have hEl := link_elKinds L R
  have hf : elK (L.sig R).eqSorts (.data (L.nmE s Us)) = true := hE
  have fv := has_foV (ElCtors.fo hEl)
    (kdom_has (Cd := ⟨fun _ _ => False, fun _ => True, fun _ => True⟩) hkd hd (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ => by unfold Vals.CollOf; split <;> trivial) hof)
    (elK_foK hf)
  have hc := (vk_keepsD hrp hK (ElCtors.fo hEl) (elK_foK hf) _ _ _ _ fv fv hk hvk).mp rfl
  exact ⟨_, trV_of_canonD hDo (mapFreeD_spec hmf) hm (ek_eq hFo hok) hu hw hc ht, hu,
    hT s Us hd hkd vars v hv hof hok⟩

end Inox.Joined
