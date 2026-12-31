/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkRich
public import Inox.Joined.LowTyped
public import Inox.Joined.LinkCodes
public import Inox.Joined.FnFields
public import Inox.Joined.LamHasType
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
# The values with function values inside of a link, lowered along their types

The datatypes of `Link.kf` have constructors of the kinds of the types of their fields, with the
codes of the function values inside (`kindsF_link`). The values of the types that `Link.fnK` gives a
kind are of the kind where what they capture type checks (`fnK_has`), are related by it to what they are
lowered to along the type (`fnK_vk`), and what they are lowered to is of the type of Logos that the
type is lowered to (`fnK_hasV`, `kA_typedNA`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)

variable {L : Link} {R : InputRead}

mutual
/-- The kinds of the fields of the datatypes of elements have maps with first-order keys only. -/
theorem keysFo_of_cl {E F : Id → Bool} (hF : ∀ i, E i = true → F i = true) :
    ∀ {k : LK}, clK E F k = true → keysFo E F k = true
  | .data _, h => h
  | .mset _ e, h => keysFo_of_cl hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [clK, Bool.and_eq_true] at h
    simp only [keysFo, elK_foK h.1.1, keysFo_of_elF hF h.1.1, keysFo_of_cl hF h.2, Bool.and_self]
  | .tuple ks, h => keysFos_of_cl hF (ks := ks) h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .code _, _ => rfl
  | .any, h | .prim, h | .fn _ _, h | .tupd _ _, h | .truth, h => by simp [clK] at h
theorem keysFos_of_cl {E F : Id → Bool} (hF : ∀ i, E i = true → F i = true) :
    ∀ {ks : List LK}, clKs E F ks = true → keysFos E F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [clKs, Bool.and_eq_true] at h
    simp only [keysFos, keysFo_of_cl hF h.1, keysFos_of_cl hF h.2, Bool.and_self]
end

theorem kfdom_mem {s : Id} {tps : List Ty} (h : L.kfdom s tps = true) : (s, tps) ∈ L.kf := by
  simp only [Link.kfdom, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s', tps'⟩, hm, rfl, he⟩ := h
  rw [← tysEqB_eq he]; exact hm

theorem kfOk_spec (h : L.kfOk R = true) {s : Id} {tps : List Ty} (hd : L.kfdom s tps = true) :
    ∃ tparams inv eq, lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) ∧
      tparams.length = tps.length ∧ L.srt (L.nmE s tps) = s ∧
      L.instTargs R (L.nmE s tps) = erase_all tps ∧ L.kfP R (L.nmE s tps) = true ∧
      R.clTy (.ADTType s tps) = true ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy (tparams.zip tps) T) =
          erase (esubst (fun x => (tparams.zip tps).lookup x) T)) ∧
        ∃ ks, L.ctorKinds R c (erase_all tps) = some (L.nmE s tps, ks) ∧
          kAs L.τ L.kfdom L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s tps c) = some ks ∧
          keysFos (L.sig R).eqSorts (L.kfP R) ks = true := by
  have hE : L.kfP R (L.nmE s tps) = true :=
    Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_, kfdom_mem hd, beq_self_eq_true _⟩))
  have h := List.all_eq_true.mp h _ (kfdom_mem hd)
  dsimp only [Link.kfOkAt, Link.kfOkAtBy] at h
  split at h
  · next s' tparams inv eq hs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, hl⟩, hsrt⟩, ht⟩, htc⟩, -⟩, hc⟩ := h
    refine ⟨tparams, inv, eq, hs, hl, hsrt, tysEqB_eq ht, hE, htc, fun c fs hlc => ?_⟩
    have hc := List.all_eq_true.mp hc _ (Inox.Simplified.lookup_ctor_mem hlc).1
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc
    obtain ⟨he, hk⟩ := hc
    refine ⟨fun f T hm => Inox.Lowered.tyEq_eq _ _ _ (List.all_eq_true.mp he _ hm), ?_⟩
    split at hk
    · next i ks ks' h1 h2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨rfl, hk⟩, hkey⟩ := hk
      cases LK.eqBs_eq _ _ hk
      exact ⟨ks, h1, h2, hkey⟩
    · cases hk
  · cases h

/-- The constructors of the datatypes of `kf` have the kinds of the types of their fields. -/
theorem kindsF_link (h : L.kfOk R = true) :
    KindsA R.ctors R.sorts (L.sig R).kinds L.τ L.kfdom L.nmE (L.cgFn R) where
  srt s tps hd := by
    obtain ⟨tparams, inv, eq, hs, hl, -⟩ := kfOk_spec h hd
    exact ⟨tparams, inv, eq, hs, hl⟩
  fwd s tps hd c fs hc := by
    obtain ⟨_, _, _, _, _, _, _, -, -, hk⟩ := kfOk_spec h hd
    obtain ⟨-, ks, h1, h2, -⟩ := hk c fs hc
    exact ⟨ks, h2, h1⟩
  bwd s tps hd c t ks hk := by
    obtain ⟨_, _, _, _, _, hsrt, ht, -⟩ := kfOk_spec h hd
    obtain ⟨fs, hc, -, ht', -⟩ := link_kinds_inv hk
    exact ⟨ht'.trans ht, fs, by rw [← hsrt]; exact hc⟩
  era s tps hd c fs tparams inv eq hc hs := by
    obtain ⟨_, _, _, hs', _, _, _, -, -, hk⟩ := kfOk_spec h hd
    rw [hs'] at hs; cases hs
    exact (hk c fs hc).1

/-- The equality of the sort of a datatype of `kf`, if it has one of its own, evaluates on the fields. -/
theorem kfdom_eqEv (h : L.kfOk R = true) : ∀ s tps, L.kfdom s tps = true →
    sortEq (pSs R.program) s = true → ∀ c Fs,
      ctorTys (pCs R.program) (pSs R.program) s (erase_all tps) c = some Fs →
        EqEv R.program s (erase_all tps) Fs := by
  intro s tps hd hs c Fs hF
  obtain ⟨_, _, _, -, -, -, -, -, htc, -⟩ := kfOk_spec h hd
  simp only [InputRead.clTy, Bool.and_eq_true, erase] at htc
  exact (eqCovB_ok htc.2).eqEv hF hs

/-- The fields of the datatypes of `kf` have kinds of their types. -/
theorem kFs_link (h : L.kfOk R = true) (s : Id) (tps : List Ty) (hd : L.kfdom s tps = true)
    (c : Id) (fs : List Param) (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) :
    ∃ ks, kAs L.τ L.kfdom L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s tps c) = some ks := by
  obtain ⟨_, _, _, _, _, _, _, _, -, hf⟩ := kfOk_spec h hd
  obtain ⟨-, ks, -, h2, -⟩ := hf c fs hc
  exact ⟨ks, h2⟩

/-- The datatypes of `kf` are lowered to the datatypes of Logos of the types of their fields. -/
theorem dataTyF_link {D : List Data}
    (h : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true) :
    DataTyA R.ctors R.sorts D (L.sig R).ctors L.τ L.τs L.μ L.kfdom := by
  intro s tps hd c fs hc
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (kfdom_mem hd))).2 _
    (Inox.Simplified.lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or] at h
  split at h
  · next d i fs' hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, i, fs', hf, h.1.1, tysEqB_eq h.1.2, h.2⟩
  · cases h

theorem fnK_spec {T : Ty} {k : LK} (h : L.fnK R T = some k) :
    L.kfOk R = true ∧ kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k ∧
      keysFo (L.sig R).eqSorts (L.kfP R) k = true := by
  unfold Link.fnK at h
  split at h
  · next hk =>
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨hk, h1, h2⟩
  · cases h

/-- The function values of a type with a graph are those of the type of the graph, where they and what
they capture type check, and Inox types them where it types those of the graph. -/
theorem cgFn_code {O : Oracle}
    [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {T : Ty} {g : Id}
    (hk : L.kfIn R = false) (h : L.cgFn R T = some g) {v : Value} (hv : TCV O R.program (erase T) v) :
    ∃ T', L.appTy R g = some T' ∧ FunPlain O R T' v ∧
      (L.clTyped R g = true → ∀ E, O.has_type R.program (.Env [] E) v (erase T') = true) := by
  obtain ⟨hg, hc⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
  have hp : FunPlain O R (.FunctionType Ts U) v := ⟨rfl, he ▸ hv⟩
  refine ⟨_, hT, hp, fun ht E => ?_⟩
  simp only [ht, hk, Bool.not_true, Bool.false_or, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact has_type_of_funPlain hO hTW hc.1 (he ▸ hc.2) hp E

/-- The kind of the values of the datatypes of `kf`. -/
theorem fnK_kfdom (h : L.kfOk R = true) {s : Id} {Us : List Ty} (hd : L.kfdom s Us = true) :
    L.fnK R (.ADTType s Us) = some (.data (L.nmE s Us)) := by
  obtain ⟨_, _, _, _, _, _, _, hE, -⟩ := kfOk_spec h hd
  simp only [Link.fnK, h, ite_true, kA, hd, Option.filter, keysFo, hE]

/-- The values that Inox gives a type of `InputRead.clTy` are of type-checked closures. -/
theorem tcv_of_clTy {O : Oracle}
    [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {T : Ty}
    (hT : R.clTy T = true) {E : List Binding} {v : Value}
    (h : O.has_type R.program (.Env [] E) v T = true) : TCV O R.program (erase T) v := by
  simp only [InputRead.clTy, Bool.and_eq_true] at hT
  exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hT.1.1) hT.1.2 (eqCovB_ok hT.2) h

/-- The codes of the dispatcher of the function values of a type are taken at its erasure. -/
theorem cgFn_dTy {T : Ty} {g : Id} (h : L.cgFn R (erase T) = some g) :
    erase T = erase (L.dTy R g) := by
  obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
  rw [Link.dTy, hT, Option.getD_some, he, erase_erase]

/-- The function values of the types that the values of a type `T` with a kind have inside are of the
code kinds, where these hold of the values of the types of their graphs. -/
theorem fnK_has {O : Oracle} {T : Ty} {k : LK} (h : L.fnK R T = some k)
    {Cd : Vals}
    (hC : ∀ F g ps b e, L.cgFn R (erase F) = some g →
      TCV O R.program (erase F) (.ClosureV ps b e) → Cd g (.ClosureV ps b e))
    (hCd : HasData R.ctors R.sorts Cd)
    (hcl : ∀ A x, OfTy R.ctors R.sorts A x → TCV O R.program (erase A) x → Cd.CollOf x)
    {x : Value} (hx : OfTy R.ctors R.sorts T x) (ht : TCV O R.program (erase T) x) :
    Has (L.sig R).kinds Cd k x := by
  obtain ⟨hk, h1, -⟩ := fnK_spec h
  have hA := kindsF_link hk
  exact kA_hasH (H := fun A v => TCV O R.program (erase A) v) (partsH_tcv (P := R.program) hA) hA hC hCd hcl _ x _
    (Nat.lt_succ_self _) hx ht h1

theorem clKs_eq_all (E F : Id → Bool) : ∀ ks : List LK, clKs E F ks = ks.all (clK E F)
  | [] => rfl
  | k :: ks => by simp only [clKs, List.all_cons, clKs_eq_all E F ks]

/-- The fields of the datatypes of `clSorts` are of kinds of `clK`. -/
theorem link_clKinds (L : Link) (R : InputRead) :
    ClCtors (L.sig R).eqSorts (L.sig R).clSorts (L.sig R).kinds := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  have e2 : (L.sig R).clSorts = fun s => (L.eqList R).contains s || (L.clList R).contains s := rfl
  rw [e1, e2]
  refine ⟨link_kindsFn L R, fun s hs => Bool.or_eq_true_iff.mpr (.inl hs),
    fun c s tps ks hk hs => ?_⟩
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · refine elKs_clKs (fun s h => Bool.or_eq_true_iff.mpr (.inl h)) ?_
    rw [elKs_eq_all]
    exact kinds_all hk hs (keptList_spec (chk := elK) hs).2
  · rw [clKs_eq_all]
    exact kinds_all hk hs (keptList_spec
      (chk := fun F => clK (L.eqList R).contains fun s => (L.eqList R).contains s || F s) hs).2

mutual
/-- `keysFo` of more datatypes. -/
theorem keysFo_mono {E F F' : Id → Bool} (hF : ∀ i, F i = true → F' i = true) :
    ∀ {k : LK}, keysFo E F k = true → keysFo E F' k = true
  | .data _, h => hF _ h
  | .mset _ e, h => keysFo_mono hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [keysFo, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, keysFo_mono hF h.1.2⟩, keysFo_mono hF h.2⟩
  | .tuple ks, h => keysFos_mono hF (ks := ks) h
  | .tupd _ ks, h => keysFos_mono hF (ks := ks) h
  | .int, h | .bool, h | .real, h | .bv _ _, h | .str, h | .char, h | .unit, h | .wrap _, h
  | .sbv _, h | .fp _ _, h | .rm, h | .any, h | .prim, h | .code _, h | .fn _ _, h | .truth, h => h
/-- `keysFos` of more datatypes. -/
theorem keysFos_mono {E F F' : Id → Bool} (hF : ∀ i, F i = true → F' i = true) :
    ∀ {ks : List LK}, keysFos E F ks = true → keysFos E F' ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [keysFos, Bool.and_eq_true] at h ⊢
    exact ⟨keysFo_mono hF h.1, keysFos_mono hF h.2⟩
end

/-- The kinds of the constructors of the instances of `kfP` have maps with keys of first-order kinds, and
datatypes of `kfP`. -/
theorem kfP_keys (hk : L.kfOk R = true) {c i : Id} {tps : List Ty} {ks : List LK}
    (hks : (L.sig R).kinds c tps = some (i, ks)) (hP : L.kfP R i = true) :
    keysFos (L.sig R).eqSorts (L.kfP R) ks = true := by
  rcases Bool.or_eq_true_iff.mp hP with hE | hP
  · have hCl := link_clKinds L R
    exact keysFos_mono (fun _ h => Bool.or_eq_true_iff.mpr (.inl h))
      (keysFos_of_cl hCl.2.1 (hCl.2.2 _ _ _ _ hks hE))
  · obtain ⟨⟨s, Us⟩, hm, hi⟩ := List.any_eq_true.mp hP
    obtain rfl : L.nmE s Us = i := beq_iff_eq.mp hi
    have hd : L.kfdom s Us = true := List.any_eq_true.mpr ⟨(s, Us), hm, by
      simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact tysBeq_refl Us⟩
    obtain ⟨rfl, fs, hc⟩ := (kindsF_link hk).bwd s Us hd c tps ks hks
    obtain ⟨_, _, _, _, _, _, _, -, -, hf⟩ := kfOk_spec hk hd
    obtain ⟨-, ks', h1, -, h3⟩ := hf c fs hc
    have h1 : (L.sig R).kinds c (erase_all Us) = some (L.nmE s Us, ks') := h1
    rw [h1] at hks; cases hks; exact h3

/-- The values of a type with a kind, and their normal forms, are related by the kind to what they
are lowered to along the type. -/
theorem fnK_vk [ByResults] (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {O : Oracle} {CT : DCodes}
    {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]
    {T : Ty} {k : LK} (h : L.fnK R T = some k)
    (hC : ∀ F h ps b e, L.cgFn R (erase F) = some h →
      VK (L.sig R).cmap (codesT O R.program cd) (.code h) (.ClosureV ps b e)
        (.IntV (cd F (.ClosureV ps b e))) CT)
    {y : Value} (hy : Rep R.ctors R.sorts T y) :
    VK (L.sig R).cmap (codesT O R.program cd) k y
      (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T y) CT := by
  obtain ⟨hk, h1, h2⟩ := fnK_spec h
  have hA := kindsF_link hk
  have hEl := link_elKinds L R
  refine lowA_vk codesT_plain (K := (L.sig R).cmap) (E := (L.sig R).eqSorts) (P := L.kfP R)
    (dom := L.kfdom) (nm := L.nmE) (cg := L.cgFn R) (fun s tps hd he c fs hc => ?_)
    (fun k hf => vk_keepsD codesT_plain hK (ElCtors.fo hEl) hf) (fun s tps hd c fs hc ks hks => ?_)
    hK hEl.1 (fun c s tps ks hks hE => kfP_keys hk hks hE)
    (dataVK_of codesT_plain (K := (L.sig R).cmap) hA fun s tps hd c fs hc => ?_)
    hC _ y _ (Nat.lt_succ_self _) hy h1 h2
  · obtain ⟨_, _, _, _, _, _, _, -, -, hf⟩ := kfOk_spec hk hd
    obtain ⟨-, ks, h1, h2, -⟩ := hf c fs hc
    exact ⟨ks, h2, elKs_foKs (hEl.2 _ _ _ _ h1 he)⟩
  · obtain ⟨_, _, _, _, _, _, _, -, -, hf⟩ := kfOk_spec hk hd
    obtain ⟨-, ks', -, h2, h3⟩ := hf c fs hc
    rw [h2] at hks; cases hks
    exact h3
  · obtain ⟨_, _, _, _, _, _, _, -, -, hf⟩ := kfOk_spec hk hd
    obtain ⟨-, ks, h1, -⟩ := hf c fs hc
    obtain ⟨c', hκ⟩ := link_kinds_κ (L := L) (R := R) h1
    show (L.ctorAt R c (erase_all tps)).isSome = true
    rw [ctorAt_eq hc]
    exact Option.isSome_iff_exists.mpr ⟨c', hκ⟩

/-- The values of a type with a kind, and their normal forms, are lowered to values of the type of
Logos that the type is lowered to. -/
theorem fnK_hasV [FunTyping] {D : List Data} (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true)
    {cd : Ty → Value → Int} {T : Ty} {k : LK} (h : L.fnK R T = some k)
    (hok : ekTyOk D L.τ L.τs L.μ T = true) {y : Value} (hy : Rep R.ctors R.sorts T y) :
    HasV D (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T y) (lowTy L.τs L.μ T) := by
  obtain ⟨hk, h1, -⟩ := fnK_spec h
  exact lowA_hasV hF (dataTyF_link hrm) (kFs_link hk) _ y _ (Nat.lt_succ_self _) hy h1 hok

mutual
theorem resolve_nil {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil hO u, resolve_nil hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_nil hO ts, resolve_nil hO u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil hO t, resolve_all_nil hO ts]
theorem resolve_params_nil {O : Oracle} (hO : O.Sound) :
    ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_nil hO t, resolve_params_nil hO ps]
end

mutual
/-- A value of a type with a kind is lowered to a value of the type of Logos that the type is lowered
to, where Inox types the components of a tuple, at any nesting, other than its function values
(`HasNA`), which are lowered to the integers of their codes. -/
theorem kA_typedNA [FunTyping] [FunCodes] {O : Oracle} (hO : O.Sound) {P P' : Program}
    (hTQ : O.TypingWF P') {Kc : Id → List Ty → Option Id} {cs : List Constructor}
    {ss : List ADTSort} {D : List Data} {cd : Ty → Value → Int} {τ τs : List (Id × Id)}
    {M : List (Ty × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    {H : Ty → Value → Prop} (hT : ∀ (T : Ty) (v : Value) (k : LK), kA τ dom nm cg T = some k → ekTyOk D τ τs M T = true →
      OfTy cs ss T v → H T v → O.has_type P (.Env [] []) v T = true → ∀ E',
      O.has_type P' E' (lowA cs ss cd Kc τ τs M T v) (lowTy τs M T) = true)
    (hH : PartsH cs ss dom H) (E' : Env) :
    ∀ {T : Ty} {v : Value} {k : LK}, kA τ dom nm cg T = some k → ekTyOk D τ τs M T = true →
      OfTy cs ss T v → H T v → HasNA O P T v →
      O.has_type P' E' (lowA cs ss cd Kc τ τs M T v) (lowTy τs M T) = true
  | .TupleType Ts, v, k, hk, hok, hv, hh, hn => by
    simp only [kA] at hk
    obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hk
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨vs, rfl, hvs⟩ := ofTy_tuple hv
    simp only [HasNA] at hn
    simp only [lowA, lowTy]
    exact (has_type_tuple hO hTQ).mpr ⟨_, rfl, kAs_typedNA hO hTQ hT hH E' hks hok.1 hvs (hH.tuple hh) hn⟩
  | .FunctionType _ _, v, k, _, _, hv, _, _ | .PiType _ _, v, k, _, _, hv, _, _ => by
    cases hv
    simp only [lowA, lowTy]
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    rfl
  | .RefinementType x B p, v, k, hk, hok, hv, hh, hn =>
    hT _ v k hk hok hv hh (hasNA_has (by simp) rfl hn) E'
  | .SetType _, v, k, hk, hok, hv, hh, hn | .MapType _ _, v, k, hk, hok, hv, hh, hn
  | .ADTType _ _, v, k, hk, hok, hv, hh, hn | .IntegerType, v, k, hk, hok, hv, hh, hn
  | .BooleanType, v, k, hk, hok, hv, hh, hn | .UnitType, v, k, hk, hok, hv, hh, hn
  | .CharType, v, k, hk, hok, hv, hh, hn | .RealType, v, k, hk, hok, hv, hh, hn
  | .StringType, v, k, hk, hok, hv, hh, hn | .BVType _ _, v, k, hk, hok, hv, hh, hn
  | .FPType _ _, v, k, hk, hok, hv, hh, hn | .RoundingModeType, v, k, hk, hok, hv, hh, hn
  | .TypeParameter _, v, k, hk, hok, hv, hh, hn | .BagType _, v, k, hk, hok, hv, hh, hn
  | .PropType, v, k, hk, hok, hv, hh, hn | .SigmaType _ _, v, k, hk, hok, hv, hh, hn =>
    hT _ v k hk hok hv hh (hasNA_has (by simp) rfl hn) E'
/-- `kA_typedNA` of each component. -/
theorem kAs_typedNA [FunTyping] [FunCodes] {O : Oracle} (hO : O.Sound) {P P' : Program}
    (hTQ : O.TypingWF P') {Kc : Id → List Ty → Option Id} {cs : List Constructor}
    {ss : List ADTSort} {D : List Data} {cd : Ty → Value → Int} {τ τs : List (Id × Id)}
    {M : List (Ty × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    {H : Ty → Value → Prop} (hT : ∀ (T : Ty) (v : Value) (k : LK), kA τ dom nm cg T = some k → ekTyOk D τ τs M T = true →
      OfTy cs ss T v → H T v → O.has_type P (.Env [] []) v T = true → ∀ E',
      O.has_type P' E' (lowA cs ss cd Kc τ τs M T v) (lowTy τs M T) = true)
    (hH : PartsH cs ss dom H) (E' : Env) :
    ∀ {Ts : List Ty} {vs : List Value} {ks : List LK}, kAs τ dom nm cg Ts = some ks →
      ekTysOk D τ τs M Ts = true → List.Forall₂ (OfTy cs ss) Ts vs → List.Forall₂ H Ts vs →
      HasNAs O P Ts vs →
      List.Forall₂ (fun v t => O.has_type P' E' v t = true) (lowAs cs ss cd Kc τ τs M Ts vs)
        (lowTys τs M Ts)
  | [], _, _, _, _, .nil, _, _ => by simp only [lowAs, lowTys]; exact .nil
  | T :: Ts, _, _, hk, hok, .cons hv hvs, .cons hh hhs, hn => by
    simp only [kAs] at hk
    split at hk <;> cases hk
    next h1 h2 =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [HasNAs] at hn
    simp only [lowAs, lowTys]
    exact .cons (kA_typedNA hO hTQ hT hH E' h1 hok.1 hv hh hn.1)
      (kAs_typedNA hO hTQ hT hH E' h2 hok.2 hvs hhs hn.2)
end

/-! ## The variables whose values are lowered along their types -/

/-- The types of the fields that `M` lowers by the names of constructors are none of `alongTy`. -/
theorem alongTy_field {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option Id}
    {D : List Data} {M : List (Ty × Id)} (hM : dataMapOk cs ss K D M = true) {T T' : Ty}
    (h : fieldTyOk M T T' = true) : alongTy M T = false := by
  cases T with
  | ADTType s Us => simpa only [alongTy] using richIn_field hM h
  | SetType | MapType | TupleType => simp [fieldTyOk] at h
  | _ => rfl

mutual
/-- `alongTy_field` of the types of tuples. -/
theorem alongTy_tup {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option Id}
    {D : List Data} {M : List (Ty × Id)} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T T' : Ty}, tupTyOk D M T T' = true → alongTy M T = false
  | .TupleType Ts, .TupleType Ts', h => by
    simp only [tupTyOk, Bool.and_eq_true] at h
    simpa only [alongTy] using alongTys_tup hM h.1
  | .TupleType _, .IntegerType, h | .TupleType _, .BooleanType, h | .TupleType _, .UnitType, h
  | .TupleType _, .CharType, h | .TupleType _, .RealType, h | .TupleType _, .StringType, h
  | .TupleType _, .BVType _ _, h | .TupleType _, .FPType _ _, h | .TupleType _, .RoundingModeType, h
  | .TupleType _, .TypeParameter _, h | .TupleType _, .SetType _, h | .TupleType _, .BagType _, h
  | .TupleType _, .MapType _ _, h | .TupleType _, .FunctionType _ _, h | .TupleType _, .ADTType _ _, h
  | .TupleType _, .RefinementType _ _ _, h | .TupleType _, .PiType _ _, h
  | .TupleType _, .SigmaType _ _, h | .TupleType _, .PropType, h => by simp [tupTyOk] at h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .ADTType _ _, _, h | .RefinementType _ _ _, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h | .PropType, _, h => by simp [tupTyOk] at h
/-- `alongTy_tup` of each component. -/
theorem alongTys_tup {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option Id}
    {D : List Data} {M : List (Ty × Id)} (hM : dataMapOk cs ss K D M = true) :
    ∀ {Ts Ts' : List Ty}, tupTysOk D M Ts Ts' = true → alongTys M Ts = false
  | [], _, _ => rfl
  | _ :: _, [], h => by simp [tupTysOk] at h
  | T :: Ts, T' :: Ts', h => by
    simp only [tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [alongTys, Bool.or_eq_false_iff]
    refine ⟨?_, alongTys_tup hM h.2⟩
    rcases h.1 with (h | h) | h
    · exact ⟨alongTy_field hM h, recodedTy_field h⟩
    · exact ⟨alongTy_tup hM h, by cases T <;> simp [tupTyOk] at h; rfl⟩
    · revert h; cases T <;> simp [isArrow, alongTy, recodedTy]
end

/-- `alongTy_field` of the types of tuples that are lowered to the constructions of a datatype. -/
theorem alongTy_td {cs : List Constructor} {ss : List ADTSort} {K : Id → List Ty → Option Id}
    {D : List Data} {M : List (Ty × Id)} (hM : dataMapOk cs ss K D M = true) {c : Id} {T T' : Ty}
    (h : tdTyOk D M c T T' = true) : alongTy M T = false := by
  obtain ⟨Ts, _, _, _, _, rfl, -, -, -, hTs⟩ := tdTyOk_spec h
  simpa only [alongTy] using alongTys_tup hM hTs

theorem fk_none {T : Ty} (h : alongTy L.μ T = false) : L.fk R T = none := by
  simp [Link.fk, h]

theorem fk_spec {T : Ty} {k : LK} (h : L.fk R T = some k) :
    alongTy L.μ T = true ∧ smKind L.τ (L.ds R) T = none ∧ R.clTy T = true ∧
      L.fnK R T = some k := by
  unfold Link.fk at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2, h⟩
  · cases h

/-- The types of `alongTy` are none of function values, nor of type parameters. -/
theorem alongTy_cases {M : List (Ty × Id)} {T : Ty} (h : alongTy M T = true) :
    isArrow T = false ∧ isFunArrow T = false ∧ isFnTy T = false ∧ (∀ τ, wrapTy τ T = none) ∧
      isPrimTy T = false ∧ isConvTy T = false := by
  cases T <;> simp_all [alongTy, isArrow, isFunArrow, isFnTy, wrapTy, isPrimTy, isConvTy]

/-- The datatypes of `Link.fk` are those of `Link.rich`. -/
theorem fk_rich {s : Id} {Us : List Ty} {k : LK} (h : L.fk R (.ADTType s Us) = some k) :
    L.rich (L.nm s (erase_all Us)) = true := by
  obtain ⟨hal, -, -, hfn⟩ := fk_spec h
  obtain ⟨hok, hk, -⟩ := fnK_spec hfn
  have hd : L.kfdom s Us = true := by
    simp only [kA] at hk
    split at hk
    · assumption
    · cases hk
  have h := List.all_eq_true.mp hok _ (kfdom_mem hd)
  dsimp only [Link.kfOkAt, Link.kfOkAtBy] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    have hr := h.1.2
    simp only [alongTy] at hal
    rwa [hal, Bool.not_true, Bool.false_or] at hr
  · cases h

/-- The values of a type of `Link.fk` are none of function values. -/
theorem typed_of_fk {T : Ty} {v : Value} {A B : Prop} {k : LK} {O : Oracle}
    (h : (OfTy R.ctors R.sorts T v ∧ A) ∨ (FunPlain O R T v ∧ B)) (hk : L.fk R T = some k) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · have := (alongTy_cases (fk_spec hk).1).1
    simp [FunPlain, this] at h

/-! ## Tuples that the query names by a datatype -/

/-- The kind of the type of tuples `Ts` is that of its components. -/
theorem fk_tuple {Ts : List Ty} {k : LK} (h : L.fk R (.TupleType Ts) = some k) :
    L.kfOk R = true ∧ ∃ ks, k = .tuple ks ∧ kAs L.τ L.kfdom L.nmE (L.cgFn R) Ts = some ks := by
  obtain ⟨hk, h1, -⟩ := fnK_spec (fk_spec h).2.2.2
  simp only [kA] at h1
  obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact ⟨hk, ks, rfl, hks⟩

/-- The components of a tuple are lowered to values of the types that theirs are lowered to. -/
theorem fk_tuple_hasVs [FunTyping] {D : List Data} (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true) (hk : L.kfOk R = true)
    {cd : Ty → Value → Int} {Ts : List Ty} {vs : List Value}
    (hv : List.Forall₂ (OfTy R.ctors R.sorts) Ts vs) : ∀ {ks : List LK},
      kAs L.τ L.kfdom L.nmE (L.cgFn R) Ts = some ks → ekTysOk D L.τ L.τs L.μ Ts = true →
      List.Forall₂ (HasV D) (lowAs R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ Ts vs)
        (lowTys L.τs L.μ Ts) := by
  induction hv with
  | nil => intro _ _ _; simp only [lowAs, lowTys]; exact .nil
  | cons h _ ih =>
    intro ks h1 h2
    simp only [kAs] at h1
    split at h1 <;> cases h1
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at h2
    simp only [lowAs, lowTys]
    exact .cons (lowA_hasV hF (dataTyF_link hrm) (kFs_link hk) _ _ _ (Nat.lt_succ_self _)
      (rep_self h) hk1 h2.1) (ih hks h2.2)

end Inox.Joined
