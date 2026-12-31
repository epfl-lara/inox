/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgLow
public import Inox.Joined.LowAll
public import Inox.Joined.KindClasses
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
# The datatypes of a link whose values are lowered along the types of their fields

The datatypes of `Link.kd` have constructors of the kinds of the types of their fields (`kindsA_link`),
so the kinds of the values of `Link.richAt` carry the types of the values (`richIn_link`), and the
values are of these kinds and are related by them to their lowering (`rich_has`, `rich_vk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)

variable {L : Link} {R : InputRead}

theorem mem_of_lookupB {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {c : α} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · next hc => cases h; rw [eq_of_beq hc]; exact .head _
    · exact .tail _ (mem_of_lookupB h)

theorem elKs_eq_all (E : Id → Bool) : ∀ ks : List LK, elKs E ks = ks.all (elK E)
  | [] => rfl
  | k :: ks => by simp only [elKs, List.all_cons, elKs_eq_all E ks]

/-- The kinds of the fields of a constructor are those that `fieldsAll` checks. -/
theorem kinds_all {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    {chk : LK → Bool} {l : Id → Bool} (hk : (L.sig R).kinds c tps = some (s, ks))
    (hl : l s = true) (h : L.fieldsAll R chk l = true) : ks.all chk = true := by
  obtain ⟨c', h1⟩ := link_kinds_κ hk
  obtain ⟨fs, h2, -, -, rfl⟩ := link_kinds_inv hk
  have := List.all_eq_true.mp h ((c, s), c') (mem_of_lookupB h1)
  simpa only [h2, hl, Bool.not_true, Bool.false_or] using this

/-- The fields of the datatypes of `eqSorts` are of kinds of `elK`. -/
theorem link_elKinds (L : Link) (R : InputRead) : ElCtors (L.sig R).eqSorts (L.sig R).kinds := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  rw [e1]
  refine ⟨link_kindsFn L R, fun c s tps ks hk hs => ?_⟩
  rw [elKs_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := elK) hs).2

/-- Without quotients, the sorts of `clSorts` are kept only where the sort of the instance has no
equality of its own. -/
theorem link_clSrc {L : Link} {R : InputRead} {s : Id} (hq : L.quots = none) (hs : (L.sig R).clSorts s = true) :
    L.ownEqNone R s = true := by
  have e2 : (L.sig R).clSorts = fun s => (L.eqList R).contains s || (L.clList R).contains s := rfl
  rw [e2] at hs
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · simpa only [hq, Option.isSome_none, Bool.false_or] using (keptList_spec (chk := elK) hs).1
  · simpa only [hq, Option.isSome_none, Bool.false_or] using (keptList_spec
      (chk := fun F => clK (L.eqList R).contains fun s => (L.eqList R).contains s || F s) hs).1

/-- Without quotients, the constructors of the datatypes of `clSorts` are of sorts without equalities
of their own. -/
theorem link_noOwnEq (L : Link) (R : InputRead) (hq : L.quots = none) :
    NoOwnEq (L.sig R).clSorts (L.sig R).kinds R.program := fun c s θ ks hk hs => by
  have h := link_clSrc hq hs
  obtain ⟨fs, hc, -⟩ := link_kinds_inv hk
  unfold Link.ownEqNone at h
  simp only [sort_equality, InputRead.program, hc]
  split
  · next h2 => rw [h2] at h; simpa using h
  · rfl

mutual
theorem foK_mono {E F : Id → Bool} (h : ∀ i, E i = true → F i = true) :
    ∀ {k : LK}, foK E k = true → foK F k = true
  | .data s, hk => h s hk
  | .mset _ e, hk => foK_mono h (k := e) hk
  | .mmap _ _ k w, hk => by
    simp only [foK, Bool.and_eq_true] at hk ⊢
    exact ⟨⟨foK_mono h hk.1.1, hk.1.2⟩, foK_mono h hk.2⟩
  | .tuple ks, hk => foKs_mono h (ks := ks) hk
  | .tupd _ ks, hk => foKs_mono h (ks := ks) hk
  | .int, hk | .bool, hk | .real, hk | .bv _ _, hk | .str, hk | .char, hk | .unit, hk | .wrap _, hk
  | .sbv _, hk | .fp _ _, hk | .rm, hk | .any, hk | .prim, hk | .code _, hk | .fn _ _, hk
  | .truth, hk => hk
theorem foKs_mono {E F : Id → Bool} (h : ∀ i, E i = true → F i = true) :
    ∀ {ks : List LK}, foKs E ks = true → foKs F ks = true
  | [], _ => rfl
  | k :: ks, hk => by
    simp only [foKs, Bool.and_eq_true] at hk ⊢
    exact ⟨foK_mono h hk.1, foKs_mono h hk.2⟩
end

/-- The constructors of the sorts of `foE` have fields of first-order kinds. -/
theorem foCtors_link
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    FoCtors (L.foE R) (L.sig R).kinds := by
  refine ⟨link_kindsFn L R, fun c s tps ks hk hs => ?_⟩
  rcases Bool.or_eq_true_iff.mp hs with h | h
  · exact foKs_mono (fun i h => Bool.or_eq_true_iff.mpr (.inl h)) ((foCtors_plain hS).2 c s tps ks hk h)
  · exact foKs_mono (fun i h => Bool.or_eq_true_iff.mpr (.inr h))
      ((link_elKinds L R).fo.2 c s tps ks hk h)

theorem kdom_mem {s : Id} {tps : List Ty} (h : L.kdom s tps = true) : (s, tps) ∈ L.kd := by
  simp only [Link.kdom, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s', tps'⟩, hm, rfl, he⟩ := h
  rw [← tysEqB_eq he]; exact hm

/-- What `kdOk` says of a datatype of `kd`, with the keys of the maps of the kinds of its fields. -/
theorem kdOk_full (h : L.kdOk R = true) {s : Id} {tps : List Ty} (hd : L.kdom s tps = true) :
    ∃ tparams inv eq, lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) ∧
      tparams.length = tps.length ∧ L.srt (L.nmE s tps) = s ∧
      L.instTargs R (L.nmE s tps) = erase_all tps ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy (tparams.zip tps) T) =
          erase (esubst (fun x => (tparams.zip tps).lookup x) T)) ∧
        ∃ ks, L.ctorKinds R c (erase_all tps) = some (L.nmE s tps, ks) ∧
          kAs L.τ L.kdom L.nmE (fun _ => none) (fieldsAt R.ctors R.sorts s tps c) = some ks ∧
          keysFos (L.sig R).eqSorts (L.kdP R) ks = true := by
  have h := List.all_eq_true.mp h _ (kdom_mem hd)
  dsimp only at h
  split at h
  · next s' tparams inv eq hs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, hl⟩, hsrt⟩, ht⟩, hc⟩ := h
    refine ⟨tparams, inv, eq, hs, hl, hsrt, tysEqB_eq ht, fun c fs hlc => ?_⟩
    have hc := List.all_eq_true.mp hc _ (Inox.Simplified.lookup_ctor_mem hlc).1
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc
    obtain ⟨he, hk⟩ := hc
    refine ⟨fun f T hm => Inox.Lowered.tyEq_eq _ _ _ (List.all_eq_true.mp he _ hm), ?_⟩
    split at hk
    · next i ks ks' h1 h2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨rfl, hk⟩, hy⟩ := hk
      cases LK.eqBs_eq _ _ hk
      exact ⟨ks, h1, h2, hy⟩
    · cases hk
  · cases h

theorem kdOk_spec (h : L.kdOk R = true) {s : Id} {tps : List Ty} (hd : L.kdom s tps = true) :
    ∃ tparams inv eq, lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) ∧
      tparams.length = tps.length ∧ L.srt (L.nmE s tps) = s ∧
      L.instTargs R (L.nmE s tps) = erase_all tps ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy (tparams.zip tps) T) =
          erase (esubst (fun x => (tparams.zip tps).lookup x) T)) ∧
        ∃ ks, L.ctorKinds R c (erase_all tps) = some (L.nmE s tps, ks) ∧
          kAs L.τ L.kdom L.nmE (fun _ => none) (fieldsAt R.ctors R.sorts s tps c) = some ks := by
  obtain ⟨tparams, inv, eq, hs, hl, hsrt, ht, hc⟩ := kdOk_full h hd
  refine ⟨tparams, inv, eq, hs, hl, hsrt, ht, fun c fs hlc => ?_⟩
  obtain ⟨he, ks, h1, h2, -⟩ := hc c fs hlc
  exact ⟨he, ks, h1, h2⟩

/-- The kinds of the fields of the datatypes of `kd` have maps with keys of first-order kinds. -/
theorem kdOk_keys (h : L.kdOk R = true) {s : Id} {tps : List Ty} (hd : L.kdom s tps = true) {c : Id}
    {fs : List Param} (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) {ks : List LK}
    (hks : kAs L.τ L.kdom L.nmE (fun _ => none) (fieldsAt R.ctors R.sorts s tps c) = some ks) :
    keysFos (L.sig R).eqSorts (L.kdP R) ks = true := by
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := kdOk_full h hd
  obtain ⟨-, ks', -, h2, h3⟩ := hf c fs hc
  rw [hks] at h2; cases h2; exact h3

/-- The lowering keeps the equality of the datatypes of `kd` where `kdEq` holds. -/
theorem kdEq_spec (h : L.kdEq R = true) {s : Id} {tps : List Ty} (hd : L.kdom s tps = true) :
    (L.sig R).eqSorts (L.nmE s tps) = true :=
  List.all_eq_true.mp h _ (kdom_mem hd)

/-- The constructors of the datatypes of `kd` have the kinds of the types of their fields. -/
theorem kindsA_link (h : L.kdOk R = true) :
    KindsA R.ctors R.sorts (L.sig R).kinds L.τ L.kdom L.nmE (fun _ => none) where
  srt s tps hd := by
    obtain ⟨tparams, inv, eq, hs, hl, -⟩ := kdOk_spec h hd
    exact ⟨tparams, inv, eq, hs, hl⟩
  fwd s tps hd c fs hc := by
    obtain ⟨_, _, _, _, _, _, _, hk⟩ := kdOk_spec h hd
    obtain ⟨-, ks, h1, h2⟩ := hk c fs hc
    exact ⟨ks, h2, h1⟩
  bwd s tps hd c t ks hk := by
    obtain ⟨_, _, _, _, _, hsrt, ht, -⟩ := kdOk_spec h hd
    obtain ⟨fs, hc, -, ht', -⟩ := link_kinds_inv hk
    exact ⟨ht'.trans ht, fs, by rw [← hsrt]; exact hc⟩
  era s tps hd c fs tparams inv eq hc hs := by
    obtain ⟨_, _, _, hs', _, _, _, hk⟩ := kdOk_spec h hd
    rw [hs'] at hs; cases hs
    exact (hk c fs hc).1

theorem richAt_spec {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true) :
    L.kdom s Us = true ∧ richIn L.μ s Us = true ∧ L.kdOk R = true ∧
      (L.sig R).eqSorts (L.nmE s Us) = true := by
  change L.richAt R s Us = true at h
  simp only [Link.richAt, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2⟩

theorem richAt_rich {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true) :
    L.rich (L.nm s (erase_all Us)) = true := by
  change L.richAt R s Us = true at h
  simp only [Link.richAt, Bool.and_eq_true] at h
  exact h.1.2

theorem kA_rich {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true) :
    kA L.τ L.kdom L.nmE (fun _ => none) (.ADTType s Us) =
      some (.data ((L.ds R).name s (erase_all Us))) := by
  simp only [kA, (richAt_spec h).1, ite_true]; rfl

/-- The values of the datatypes that are lowered along the types of their fields are of these datatypes
where they are of their kinds. -/
theorem richIn_link (L : Link) (R : InputRead) {fo : Ty → Bool} (hfo : ∀ T, fo T = true → R.fo T = true) :
    RichIn (L.ds R) R.ctors R.sorts (L.sig R).kinds (L.foE R) fo where
  of s Us h Cd x hx := kA_ofTy (kindsA_link (richAt_spec h).2.2.1) (fun _ _ _ h => by cases h) _ x _
    (Nat.lt_succ_self _) (kA_rich h) hx
  val s Us h hf x hx := by
    have hv := kA_valTy (kindsA_link (richAt_spec h).2.2.1) _ x _ (Nat.lt_succ_self _) hx (kA_rich h)
    exact ⟨hv, foV_of_fo (P := R.program) (InputRead.fo_fo (hfo _ hf)) hv⟩
  el s Us h := Bool.or_eq_true_iff.mpr (.inr (richAt_spec h).2.2.2)

/-- Without datatypes that are lowered along the types of their fields. -/
theorem richIn_none {cs : List Constructor} {ss : List ADTSort} {fo : Ty → Bool} :
    RichIn {} cs ss (fun _ _ => none) (fun _ => false) fo where
  of _ _ h := by cases h
  val _ _ h := by cases h
  el _ _ h := by cases h

/-- The values of a datatype that is lowered along the types of its fields are of its kind. -/
theorem rich_has {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true)
    {Cd : Vals} (hCd : HasData R.ctors R.sorts Cd) (hcl : ∀ A x, OfTy R.ctors R.sorts A x → Cd.CollOf x)
    {x : Value} (hx : OfTy R.ctors R.sorts (.ADTType s Us) x) :
    Has (L.sig R).kinds Cd (.data ((L.ds R).name s (erase_all Us))) x :=
  kA_has (kindsA_link (richAt_spec h).2.2.1) (fun _ _ _ _ _ h => by cases h) hCd hcl _ x _
    (Nat.lt_succ_self _) hx (kA_rich h)

mutual
/-- The kinds of elements have maps with first-order keys only. -/
theorem keysFo_of_el {E : Id → Bool} : ∀ {k : LK}, elK E k = true → keysFo E E k = true
  | .data _, h => h
  | .mset _ e, h => keysFo_of_el (k := e) h
  | .mmap _ _ k w, h => by
    simp only [elK, Bool.and_eq_true] at h
    simp only [keysFo, elK_foK h.1.1, keysFo_of_el h.1.1, keysFo_of_el h.2, Bool.and_self]
  | .tuple ks, h => keysFos_of_el (ks := ks) h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .any, h | .prim, h | .code _, h | .fn _ _, h | .tupd _ _, h | .truth, h => by simp [elK] at h
theorem keysFos_of_el {E : Id → Bool} : ∀ {ks : List LK}, elKs E ks = true → keysFos E E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elKs, Bool.and_eq_true] at h
    simp only [keysFos, keysFo_of_el h.1, keysFos_of_el h.2, Bool.and_self]
end

/-- The fields of the datatypes of `kd` have kinds of their types. -/
theorem kAs_link (h : L.kdOk R = true) (s : Id) (tps : List Ty) (hd : L.kdom s tps = true) (c : Id)
    (fs : List Param) (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) :
    ∃ ks, kAs L.τ L.kdom L.nmE (fun _ => none) (fieldsAt R.ctors R.sorts s tps c) = some ks := by
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := kdOk_spec h hd
  obtain ⟨-, ks, -, h2⟩ := hf c fs hc
  exact ⟨ks, h2⟩

/-- The datatypes of `kd` are lowered to the datatypes of Logos of the types of their fields. -/
theorem dataTyA_link {D : List Data}
    (h : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true) :
    DataTyA R.ctors R.sorts D (L.sig R).ctors L.τ L.τs L.μ L.kdom := by
  intro s tps hd c fs hc
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (kdom_mem hd))).2 _
    (Inox.Simplified.lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or] at h
  split at h
  · next d i fs' hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d, i, fs', hf, h.1.1, tysEqB_eq h.1.2, h.2⟩
  · cases h

/-- The kind that `kA` gives a datatype of `kd`. -/
theorem kA_kdom {s : Id} {Us : List Ty} (h : L.kdom s Us = true) :
    kA L.τ L.kdom L.nmE (fun _ => none) (.ADTType s Us) = some (.data (L.nmE s Us)) := by
  simp only [kA, h, ite_true]

/-- The values of the datatypes of `kd` are of their kinds. -/
theorem kdom_has (hk : L.kdOk R = true) {s : Id} {Us : List Ty} (h : L.kdom s Us = true)
    {Cd : Vals} (hCd : HasData R.ctors R.sorts Cd) (hcl : ∀ A x, OfTy R.ctors R.sorts A x → Cd.CollOf x)
    {x : Value} (hx : OfTy R.ctors R.sorts (.ADTType s Us) x) :
    Has (L.sig R).kinds Cd (.data (L.nmE s Us)) x :=
  kA_has (kindsA_link hk) (fun _ _ _ _ _ h => by cases h) hCd hcl _ x _ (Nat.lt_succ_self _) hx (kA_kdom h)

/-- The values of the datatypes of `kd` whose sets and maps are of `Cd.coll` are of their kinds. -/
theorem kdom_has_colls (hk : L.kdOk R = true) {s : Id} {Us : List Ty} (h : L.kdom s Us = true)
    {Cd : Vals} (hCd : HasData R.ctors R.sorts Cd) {x : Value}
    (hx : OfTy R.ctors R.sorts (.ADTType s Us) x) (hc : HasColls Cd.coll x) :
    Has (L.sig R).kinds Cd (.data (L.nmE s Us)) x :=
  has_of_colls (Cd := { Cd with coll := fun _ => True }) (Cd' := Cd) (fun _ _ h => h) (fun _ h => h)
    (kdom_has hk h (Cd := { Cd with coll := fun _ => True }) hCd
      (fun _ x _ => by unfold Vals.CollOf; split <;> trivial) hx) hc

mutual
/-- The kinds of elements have maps with first-order keys only, of datatypes of any `F` with those of
`E`. -/
theorem keysFo_of_elF {E F : Id → Bool} (hF : ∀ i, E i = true → F i = true) :
    ∀ {k : LK}, elK E k = true → keysFo E F k = true
  | .data _, h => hF _ h
  | .mset _ e, h => keysFo_of_elF hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [elK, Bool.and_eq_true] at h
    simp only [keysFo, elK_foK h.1.1, keysFo_of_elF hF h.1.1, keysFo_of_elF hF h.2, Bool.and_self]
  | .tuple ks, h => keysFos_of_elF hF (ks := ks) h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .any, h | .prim, h | .code _, h | .fn _ _, h | .tupd _ _, h | .truth, h => by simp [elK] at h
theorem keysFos_of_elF {E F : Id → Bool} (hF : ∀ i, E i = true → F i = true) :
    ∀ {ks : List LK}, elKs E ks = true → keysFos E F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elKs, Bool.and_eq_true] at h
    simp only [keysFos, keysFo_of_elF hF h.1, keysFos_of_elF hF h.2, Bool.and_self]
end

theorem kdom_of_mem {s : Id} {tps : List Ty} (h : (s, tps) ∈ L.kd) : L.kdom s tps = true :=
  List.any_eq_true.mpr ⟨(s, tps), h, by
    simp only [Bool.and_eq_true, beq_self_eq_true, true_and]; exact tysBeq_refl tps⟩

/-- The kinds of the constructors of the instances of `kdP` have maps with keys of first-order
kinds, and datatypes of `kdP`. -/
theorem kdP_keys (hk : L.kdOk R = true) {c i : Id} {tps : List Ty} {ks : List LK}
    (hks : (L.sig R).kinds c tps = some (i, ks)) (hP : L.kdP R i = true) :
    keysFos (L.sig R).eqSorts (L.kdP R) ks = true := by
  rcases Bool.or_eq_true_iff.mp hP with hE | hP
  · exact keysFos_of_elF (fun j h => Bool.or_eq_true_iff.mpr (.inl h)) ((link_elKinds L R).2 _ _ _ _ hks hE)
  · obtain ⟨⟨s, Us⟩, hm, hi⟩ := List.any_eq_true.mp hP
    obtain rfl : L.nmE s Us = i := beq_iff_eq.mp hi
    have hd := kdom_of_mem hm
    have hA := kindsA_link hk
    obtain ⟨rfl, fs, hc⟩ := hA.bwd s Us hd c tps ks hks
    obtain ⟨ks', h1, h2⟩ := hA.fwd s Us hd c fs hc
    rw [h2] at hks; cases hks
    exact kdOk_keys hk hd hc h1

/-- The values of a type with a kind whose maps have keys of first-order kinds and whose datatypes are
of `kdP`, given those of the datatypes of `kd`, and their normal forms, are related by the kind to what
they are lowered to. -/
theorem kA_vk (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {C : Codes} (hrp : C.Plain) {CT : DCodes}
    {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]
    (hk : L.kdOk R = true) {T : Ty} {k : LK}
    (h : kA L.τ L.kdom L.nmE (fun _ => none) T = some k)
    (hel : keysFo (L.sig R).eqSorts (L.kdP R) k = true)
    {y : Value} (hy : Rep R.ctors R.sorts T y) :
    VK (L.sig R).cmap C k y (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ T y) CT := by
  have hA := kindsA_link hk
  have hEl := link_elKinds L R
  refine lowA_vk hrp (K := (L.sig R).cmap) (E := (L.sig R).eqSorts) (P := L.kdP R)
    (dom := L.kdom) (nm := L.nmE) (cg := fun _ => none) (fun s tps hd hE c fs hc => ?_)
    (fun k hf => vk_keepsD hrp hK (ElCtors.fo hEl) hf) (fun s tps hd c fs hc ks hks => kdOk_keys hk hd hc hks)
    hK hEl.1 (fun c s tps ks hks hP => kdP_keys hk hks hP)
    (dataVK_of hrp (K := (L.sig R).cmap) hA fun s tps hd c fs hc => ?_)
    (fun _ _ _ _ _ h => by cases h) _ y _ (Nat.lt_succ_self _) hy h hel
  · obtain ⟨ks, h2, h1⟩ := hA.fwd s tps hd c fs hc
    exact ⟨ks, h2, elKs_foKs (hEl.2 _ _ _ _ h1 hE)⟩
  · obtain ⟨_, _, _, _, _, _, _, hf⟩ := kdOk_spec hk hd
    obtain ⟨-, ks, h1, -⟩ := hf c fs hc
    obtain ⟨c', hκ⟩ := link_kinds_κ (L := L) (R := R) h1
    show (L.ctorAt R c (erase_all tps)).isSome = true
    rw [ctorAt_eq hc]
    exact Option.isSome_iff_exists.mpr ⟨c', hκ⟩

/-- The values of the datatypes of `kd`, and their normal forms, are related by their kinds to what
they are lowered to. -/
theorem kdom_vk (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {C : Codes} (hrp : C.Plain) {CT : DCodes}
    {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]
    (hk : L.kdOk R = true) {s : Id} {Us : List Ty}
    (h : L.kdom s Us = true) {y : Value} (hy : Rep R.ctors R.sorts (.ADTType s Us) y) :
    VK (L.sig R).cmap C (.data (L.nmE s Us)) y
      (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ (.ADTType s Us) y) CT := by
  refine kA_vk hK hrp hk (kA_kdom h) ?_ hy
  show L.kdP R (L.nmE s Us) = true
  obtain ⟨⟨s', Us'⟩, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, he⟩ := he
  cases tysEqB_eq he
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_, hm, beq_self_eq_true _⟩))

/-- The values of a datatype that is lowered along the types of its fields, and their normal forms, are
related by its kind to what they are lowered to. -/
theorem rich_vk (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {C : Codes} (hrp : C.Plain) {CT : DCodes}
    {cd : Ty → Value → Int} {τs : List (Id × Id)} [LowKeys (L.sig R).cmap τs L.μ]
    {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true) {y : Value} (hy : Rep R.ctors R.sorts (.ADTType s Us) y) :
    VK (L.sig R).cmap C (.data ((L.ds R).name s (erase_all Us))) y
      (lowC R.ctors R.sorts cd (L.sig R).ctors L.τ τs L.μ (.ADTType s Us) y) CT := by
  simp only [lowC, (richAt_spec h).2.1, ite_true]
  exact kdom_vk hK hrp (richAt_spec h).2.2.1 (richAt_spec h).1 hy

/-- The values of the datatypes of `kd`, and their normal forms, are lowered to values of the
datatypes of Logos of these. -/
theorem kdom_hasV [FunTyping] {D : List Data} (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true)
    {cd : Ty → Value → Int} (hk : L.kdOk R = true) {s : Id} {Us : List Ty} (h : L.kdom s Us = true)
    {y : Value} (hy : Rep R.ctors R.sorts (.ADTType s Us) y) :
    HasV D (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s Us) y)
      (lowTy L.τs L.μ (.ADTType s Us)) :=
  lowA_hasV hF (dataTyA_link hrm) (kAs_link hk) _ y _ (Nat.lt_succ_self _) hy (kA_kdom h)
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrm _ (kdom_mem h))).1

/-- `kdom_hasV` of the datatypes of `rich`, of the lowering of elements. -/
theorem rich_hasV [FunTyping] {D : List Data} (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true)
    {cd : Ty → Value → Int} {s : Id} {Us : List Ty} (h : (L.ds R).rich s Us = true) {y : Value}
    (hy : Rep R.ctors R.sorts (.ADTType s Us) y) :
    HasV D (lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s Us) y)
      (lowTy L.τs L.μ (.ADTType s Us)) := by
  simp only [lowC, (richAt_spec h).2.1, ite_true]
  exact kdom_hasV hF hrm (richAt_spec h).2.2.1 (richAt_spec h).1 hy

/-- The values of the datatypes of the link and their normal forms are lowered to values of the
datatypes that `μ` matches with them. -/
theorem dataHasV_link [FunTyping] {D : List Data} {cd : Ty → Value → Int}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) (hF : FoData D)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true) :
    DataHasV cd (L.sig R).cmap R.ctors R.sorts D L.τ L.τs L.μ (L.ds R) :=
  dataHasV_of hdm (fun _ hs => (elemData_spec hs).2.2) fun _ _ h _ hy => rich_hasV hF hrm h hy

end Inox.Joined
