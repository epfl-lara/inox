/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ElemOfTy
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
# The values of datatypes with fields of any type of elements

The values of a datatype at type arguments whose constructors have fields of kinds of elements
(`KindsA`), such as sets and maps, are lowered along the types of these fields. By induction on the
size of the values, those that Inox types are of `OfTy` (`kind_ofTy`), and those of the query are what
values are lowered to (`kind_onto`), where the constructors of the query are those of the input.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys substParams)

/-- The constructor that a list of constructors has at a name is of this name. -/
theorem ctor_name_of_lookup {cs : List Constructor} {c c' s : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) : c' = c := by
  obtain ⟨_, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem h
  cases he; rfl

/-- The fields of a constructor of the query are of their types, without their refinements. -/
theorem paramsTyped_plain {O : Oracle} (hO : O.Sound) {PW P : Program} (hTW : O.TypingWF PW)
    {Rf : List Refinement} {c : Id} : ∀ {fs : List (Id × Ty)} {ws : List Value} {E : Env},
      ParamsTyped O P E ws (refineParams Rf c fs) →
        List.Forall₂ (fun w T => ∃ env, O.has_type P env w T = true) ws (fs.map Prod.snd)
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | (f, T) :: fs, w :: ws, E, ⟨h, hs⟩ => by
    refine .cons ⟨E, ?_⟩ (paramsTyped_plain hO hTW (fs := fs) hs)
    simp only [refineTy] at h
    split at h
    · exact ((has_type_ref hO hTW).mp h).1
    · exact h

variable [FunTyping] [FunCodes]

section
variable {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {O : Oracle}
  {τ τs : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
  {dk : Id → List Ty → Bool} {M : List (Ty × Id)} {cs : List Constructor} {ss : List ADTSort}

/-- The values that Inox gives a datatype of `dom` are of it for `OfTy`. -/
theorem kind_ofTy {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hA : KindsA (pCs P) (pSs P) K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none)) :
    ∀ (n : Nat) (s : Id) (args : List Ty) (E : Env) (v : Value),
      dom s (O.resolve_all (env_types E) args) = true → sizeOf v < n →
        O.has_type P E v (.ADTType s args) = true →
          OfTy (pCs P) (pSs P) (.ADTType s (O.resolve_all (env_types E) args)) v
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, args, E, v, hd, hs, hv => by
    obtain ⟨fns, cs, ss, is, fe, ft⟩ := P
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hlc, hls, htps, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hv
    obtain ⟨tparams', _, _, hls', hlen⟩ := hA.srt s _ hd
    have hls1 : lookup_sort ss s = _ := hls'
    rw [hls] at hls1; cases hls1
    obtain rfl := (ctor_name_of_lookup hlc).symm
    obtain ⟨ks, hks, -⟩ := hA.fwd s _ hd c fields hlc
    subst htps
    refine .adt hlc hls hlen ?_
    have hsz : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hs
      omega
    simp only [fieldsAt, show lookup_ctor (pCs (.Program fns cs ss is fe ft)) c = _ from hlc,
      show lookup_sort (pSs (.Program fns cs ss is fe ft)) s = _ from hls] at hks
    have key : ∀ (fs : List Param) (vs : List Value) (E' : Env) (ks : List LK),
        env_types E' = bind_types tparams args (env_types E) → (∀ x ∈ vs, sizeOf x < n) →
        ParamsTyped O (.Program fns cs ss is fe ft) E' vs fs →
        kAs τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none)
          ((substParams (tparams.zip (O.resolve_all (env_types E) args)) fs).map paramTy) = some ks →
        OfTys cs ss (substParams (tparams.zip (O.resolve_all (env_types E) args)) fs) vs := by
      intro fs
      induction fs with
      | nil => intro vs _ _ _ _ h _; cases vs with | nil => exact .nil | cons => exact h.elim
      | cons p fs ih =>
        obtain ⟨f, T⟩ := p
        intro vs E' ks hE hsz h hks
        cases vs with
        | nil => exact h.elim
        | cons v vs =>
        obtain ⟨hv, hvs⟩ := h
        simp only [substParams, List.map_cons, paramTy, kAs] at hks
        split at hks <;> cases hks
        next hk1 hks =>
        rw [← resolve_inst hO tparams args (env_types E) T, ← hE] at hk1
        have h1 := kA_ofTyE (n := n) (Q := fun _ => True) hO hTW (fun _ _ _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ => trivial) (fun s args E _ he v hv ht => kind_ofTy hO hTW hA n s args E v he hv ht)
          _ T E' v (Nat.lt_succ_self _) (hsz v (.head _)) trivial hv hk1
        rw [hE, resolve_inst hO tparams args (env_types E) T] at h1
        exact .cons h1 (ih vs (env_bind E' f v) _ (by rw [Inox.Simplified.env_types_bind]; exact hE)
          (fun x hx => hsz x (.tail _ hx)) hvs hks)
    exact key fields vs _ ks rfl hsz hpv hks

omit [FunTyping] [FunCodes] in
/-- The constructor of the input and the fields that `KindsA` gives a construction of the kind of a
datatype of `dom`. -/
theorem kind_ctor {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    (hA : KindsA cs ss K.kinds τ dom nm cg)
    (hDA : DataTyA cs ss D K.name τ τs M dom) {s : Id} {Us : List Ty} (hd : dom s Us = true)
    {c c' : Id} {tps : List Ty} {ks : List LK} (hc : K c tps = some c')
    (hk : K.kinds c tps = some (nm s Us, ks)) :
    ∃ fs d i fs', lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      kAs τ dom nm cg (fieldsAt cs ss s Us c) = some ks ∧
      findCtor D c' = some (d, i, fs') ∧ d.name = lowData M s Us ∧
      fs'.map Prod.snd = lowTys τs M (fieldsAt cs ss s Us c) ∧
      fieldsEkOk D τ τs M (fieldsAt cs ss s Us c) = true := by
  obtain ⟨rfl, fs, hlc⟩ := hA.bwd s Us hd c tps ks hk
  obtain ⟨ks', hks, hk'⟩ := hA.fwd s Us hd c fs hlc
  rw [hk] at hk'; cases hk'
  obtain ⟨d, i, fs', hf, hn, hfs, hok⟩ := hDA s Us hd c fs hlc
  have hc0 : K.name c (erase_all Us) = some c' := hc
  rw [hc0] at hf
  exact ⟨fs, d, i, fs', hlc, hks, hf, hn, hfs, hok⟩

/-- The values of the query of the datatypes of `dk`, whose constructors are those that the
constructors of the input are lowered to, with fields of types of `ontoTy`, are what values of the
input are lowered to. -/
theorem kind_onto [LowKeys K τs M] {PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW) {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} {fn ky : Ty → Bool}
    {Cd : Vals} (hrp : C.Plain) (hdat : ∀ v, Cd.data v) (hA : KindsA cs ss K.kinds τ dom nm cg)
    (hDA : DataTyA cs ss D K.name τ τs M dom) (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {E : Id → Bool}
    (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hdk : ∀ s Us, dom s Us = true → dk s Us = true →
      (∀ c' d i fs', findCtor D c' = some (d, i, fs') → d.name = lowData M s Us →
        ∃ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧ K c (erase_all Us) = some c') ∧
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        ontoTys τs dk fn ky (fieldsAt cs ss s Us c) = true)
    (hwrap : ∀ a c s, τ.lookup a = some c → τs.lookup a = some s → ∀ E w,
      O.has_type (programWithR D Rf eqs extra fe) E w (.ADTType s []) = true →
        ∃ i tps, w = .ADTV c tps [.IntV i]) (hcoll : ∃ Q, (∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) ∧
      CollOfHas O (programWithR D Rf eqs extra fe) K C CT Cd Q) :
    ∀ n, DataOnto O (programWithR D Rf eqs extra fe) K C Cd CT τ τs dom nm E dk M n
  | 0 => ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), hwrap, hcoll⟩
  | n + 1 => ⟨fun s Us hd hk E' w hs hw => by
    obtain ⟨c', tps, ws, c0, fields, s0, tparams, inv, eq, rfl, hlc', hls, -, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hw
    obtain rfl := (ctor_name_of_lookup hlc').symm
    obtain ⟨d, i, fs', hf⟩ := findCtor_of_lookupR Rf hlc'
    have hlc2 := lookup_ctor_ofR Rf hf
    rw [show lookup_ctor _ c' = _ from hlc'] at hlc2
    simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hlc2
    obtain ⟨hdn, rfl⟩ := hlc2
    obtain ⟨hon, hup⟩ := hdk s Us hd hk
    obtain ⟨c, fs, hlc, hc⟩ := hon _ _ _ _ hf hdn.symm
    obtain ⟨ks, hks, hkk⟩ := hA.fwd s Us hd c fs hlc
    obtain ⟨_, _, _, _, _, hek, hf', _, hfs, _⟩ := kind_ctor hA hDA hd hc hkk
    rw [hf] at hf'; cases hf'
    have ht := paramsTyped_plain hO hTW hpv
    rw [hfs] at ht
    obtain ⟨xs, hx, ht', hv⟩ := kAs_onto hO hTW hrp
      (kind_onto hO hTW hrp hdat hA hDA hfn hK hE hky hdk hwrap hcoll n) hfn hK hE hky hek (hup c fs hlc)
      (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) ht
    exact ⟨.ADTV c (erase_all Us) xs, fun h => .adt (hx (hE.2 _ _ _ _ hkk h)),
      .data hkk (has_tuple_of ht') (hdat _), vk_data.mpr (.mk hc hkk (by rw [hrp]; exact vks_rels.mp hv))⟩, hwrap, hcoll⟩

/-- The values of the query of the datatypes that those of `dr` are lowered to, with fields of types of
`rightTy`, are what the values of the input are lowered to that are lowered to a value of their normal
form (`DataRight`). -/
theorem kind_right [LowKeys K τs M] {PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW) {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} {fn ky : Ty → Bool} {dr : Id → List Ty → Bool}
    {Cd : Vals} (hrp : C.Plain) (hA : KindsA cs ss K.kinds τ dom nm cg)
    (hDA : DataTyA cs ss D K.name τ τs M dom) (hDk : DataOk D) {E Q : Id → Bool}
    (hD : ∀ n, DataOnto O (programWithR D Rf eqs extra fe) K C Cd CT τ τs dom nm E dk M n)
    (hfn : FnOnto K C Cd CT cg fn)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : FoCtors E K.kinds)
    (hky : ∀ A k, kA τ dom nm cg A = some k → ky A = true → foK E k = true)
    (hQ : ∀ s Us, dom s Us = true → dk s Us = true → Q (nm s Us) = true) (hFn : KindsFn K.kinds)
    (hKeys : ∀ c s tps ks, K.kinds c tps = some (s, ks) → Q s = true → keysFos E Q ks = true)
    (hdr : ∀ s Us, dom s Us = true → dr s Us = true → ∀ c fs,
      lookup_ctor cs c = .Ok (.Constructor c s fs) →
        rightTys (ontoTy τs dk fn ky) ky dr (fieldsAt cs ss s Us c) = true) :
    ∀ n, DataRight O (programWithR D Rf eqs extra fe) D K C CT dom nm dr M n
  | 0 => ⟨fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => ⟨fun s Us hd hr E' w hs hw hV v v' hv he => by
    obtain ⟨c', tps, ws, c0, fields, s0, tparams, inv, eq, rfl, hlc', -, -, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hw
    obtain rfl := (ctor_name_of_lookup hlc').symm
    obtain ⟨d, i, fs', hf⟩ := findCtor_of_lookupR Rf hlc'
    have hlc2 := lookup_ctor_ofR Rf hf
    rw [show lookup_ctor _ c' = _ from hlc'] at hlc2
    simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at hlc2
    obtain ⟨-, rfl⟩ := hlc2
    have hrr := vk_data.mp hv
    cases hrr with
    | @mk c c1 tps0 tps1 tps2 ks vs vs' hc hk hvs =>
    simp only [canonD, Value.ADTV.injEq, true_and] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨fs, _, _, _, hlc, hks, hf', _, hfs, _⟩ := kind_ctor hA hDA hd hc hk
    rw [hf] at hf'; cases hf'
    have ht := paramsTyped_plain hO hTW hpv
    rw [hfs] at ht
    simp only [HasV] at hV
    obtain ⟨-, _, _, _, hf2, -, hVs⟩ := hV
    rw [hf] at hf2; cases hf2
    rw [hfs] at hVs
    rw [hrp] at hvs
    refine vk_data.mpr (.mk hc hk ?_)
    rw [hrp]
    refine vks_rels.mp ?_
    exact kAs_right hO hTW hrp (hD n) hDk (progData_programWithR _ _ _ _ _)
      (kind_right hO hTW hrp hA hDA hDk hD hfn hK hE hky hQ hFn hKeys hdr n) hfn hK hE hky hQ hFn hKeys
      hks (hdr s Us hd hr c fs hlc)
      (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) ht (hasVs_iff.mp hVs) (vks_rels.mpr hvs) he⟩

end

end Inox.Joined
