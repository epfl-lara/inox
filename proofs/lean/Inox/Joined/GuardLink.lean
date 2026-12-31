/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Joined.KindOnto
public import Inox.Joined.LinkRich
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
# The datatypes of a link in the types of the parameters of quantifiers

What the guards and the counterexamples of quantifiers need of the datatypes in the types of the
parameters holds of those of a link (`Link.witDs`): the values that Inox gives them are of `OfTy`
(`LinkInsts.ofTy`), and every value of their datatypes in the query is what one of theirs is lowered
to (`LinkInsts.dataOnto`), where the check of `Link.ontoData` accepts them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys substParams)

theorem filterFix_sub {α : Type} {ok : List α → α → Bool} : ∀ {n : Nat} {S : List α} {x : α},
    x ∈ filterFix ok n S → x ∈ S
  | 0, _, _, h => h
  | n + 1, S, x, h => by
    unfold filterFix at h
    dsimp only at h
    split at h
    · exact h
    · exact (List.mem_filter.mp (filterFix_sub h)).1

variable {L : Link} {R : InputRead} {r : TermSteps}

/-- The datatype `s` at the type arguments `Us` is of the list `l`. -/
def inInsts (l : List (Id × List Ty)) (s : Id) (Us : List Ty) : Bool :=
  l.any fun p => p.1 == s && Inox.Lowered.tysEqB p.2 Us

/-- The instances of `instFix` are of the list, and accepted by `chk` with these instances. -/
theorem instFix_spec {l : List (Id × List Ty)} {chk : (Id → List Ty → Bool) → Id → List Ty → Bool} {s : Id}
    {Us : List Ty} (h : instFix l chk s Us = true) :
    inInsts l s Us = true ∧ chk (instFix l chk) s Us = true := by
  have h0 := h
  simp only [instFix, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s', Us'⟩, hm, rfl, he⟩ := h
  cases tysEqB_eq he
  have h1 := List.all_eq_true.mp (filterFix_all (Nat.lt_succ_self _)) _ hm
  refine ⟨?_, h1⟩
  simp only [inInsts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨_, filterFix_sub hm, rfl, he⟩

theorem ctorFieldsAll_spec {s : Id} {Us : List Ty} {ok : List Ty → Bool}
    (h : ctorFieldsAll R s Us ok = true) {c : Id} {fs : List Param} (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) :
    ok (fieldsAt R.ctors R.sorts s Us c) = true := by
  simpa using List.all_eq_true.mp h _ (Inox.Simplified.lookup_ctor_mem hc).1

/-- What the checks of `Link.ontoIn` say of a datatype. -/
theorem ontoIn_spec {l : List (Id × List Ty)} {ok : Id → Bool} {cg : Ty → Option Id} {fn : Ty → Bool} {s : Id}
    {Us : List Ty} (h : L.ontoIn R r l ok cg fn s Us = true) :
    inInsts l s Us = true ∧
      (∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        ontoTys L.τs (L.ontoIn R r l ok cg fn) fn
          (foA (L.sig R).eqSorts L.τ (inInsts l) L.nmE cg) (fieldsAt R.ctors R.sorts s Us c) = true) ∧
      ∀ c' d i fs', findCtor (dataOf r) c' = some (d, i, fs') → d.name = lowData L.μ s Us →
        ∃ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
          (L.sig R).ctors c (erase_all Us) = some c' := by
  unfold Link.ontoIn at h
  obtain ⟨hd, h1⟩ := instFix_spec h
  simp only [Bool.and_eq_true] at h1
  refine ⟨hd, fun c fs hc => ctorFieldsAll_spec h1.1.2 hc, fun c' d i fs' hf hn => ?_⟩
  obtain ⟨hdm, hcm⟩ := findCtor_spec hf
  have h2 := List.all_eq_true.mp h1.2 d hdm
  simp only [hn, bne_self_eq_false, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 _ (List.mem_of_getElem? hcm)
  obtain ⟨⟨c, s1, fs1⟩, -, h4⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h4
  obtain ⟨h4, h5⟩ := h4
  split at h4
  · next c0 s0 fs hl =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨_, fs, hl, h5⟩
  · cases h4

/-- What the checks of `Link.ontoKd` say of a datatype. -/
theorem ontoKd_spec {s : Id} {Us : List Ty} (h : L.ontoKd R r s Us = true) :
    L.kdOk R = true ∧ L.kdom s Us = true ∧
      (∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        ontoTys L.τs (L.ontoKd R r) (fun _ => false)
          (foA (L.sig R).eqSorts L.τ L.kdom L.nmE fun _ => none) (fieldsAt R.ctors R.sorts s Us c) = true) ∧
      ∀ c' d i fs', findCtor (dataOf r) c' = some (d, i, fs') → d.name = lowData L.μ s Us →
        ∃ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
          (L.sig R).ctors c (erase_all Us) = some c' := by
  obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hk, hq⟩ := Bool.and_eq_true_iff.mp hk
  have he : L.ontoKd R r = L.ontoIn R r L.kd (fun _ => true) (fun _ => none) (fun _ => false) := by
    funext s tps; unfold Link.ontoKd; rw [hk, hq]; rfl
  rw [he]
  exact ⟨hk, ontoIn_spec h⟩

/-- The lowering keeps the equality of the datatypes of `kd` where `Link.ontoKd` holds of one. -/
theorem ontoKd_kdEq {s : Id} {Us : List Ty} (h : L.ontoKd R r s Us = true) : L.kdEq R = true := by
  simp only [Link.ontoKd, Bool.and_eq_true] at h
  exact h.1.2

/-- The values of the datatypes of `Link.ontoKf` are of one class where they are lowered to equal values. -/
theorem ontoKf_cl {s : Id} {Us : List Ty} (h : L.ontoKf R r s Us = true) : (L.sig R).clSorts (L.nmE s Us) = true := by
  have h := (Bool.and_eq_true_iff.mp h).2
  unfold Link.ontoIn at h
  have h1 := (instFix_spec h).2
  simp only [Bool.and_eq_true] at h1
  exact h1.1.1

/-- What the checks of `Link.ontoKf` say of a datatype. -/
theorem ontoKf_spec {s : Id} {Us : List Ty} (h : L.ontoKf R r s Us = true) :
    L.kfOk R = true ∧ L.kfdom s Us = true ∧
      (∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        ontoTys L.τs (L.ontoKf R r) (L.ontoFn R)
          (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)) (fieldsAt R.ctors R.sorts s Us c) = true) ∧
      ∀ c' d i fs', findCtor (dataOf r) c' = some (d, i, fs') → d.name = lowData L.μ s Us →
        ∃ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
          (L.sig R).ctors c (erase_all Us) = some c' := by
  obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
  have he : L.ontoKf R r = L.ontoIn R r L.kf (L.clS R) (L.cgFn R) (L.ontoFn R) := by
    funext s tps; unfold Link.ontoKf; rw [hk]; rfl
  rw [he]
  exact ⟨hk, ontoIn_spec h⟩

/-- What the checks of `Link.rightIn` say of a datatype. -/
theorem rightIn_spec {l : List (Id × List Ty)} {dk : Id → List Ty → Bool} {cg : Ty → Option Id}
    {fn : Ty → Bool} {s : Id} {Us : List Ty} (h : L.rightIn R l dk cg fn s Us = true) :
    inInsts l s Us = true ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        rightTys (ontoTy L.τs dk fn (foA (L.sig R).eqSorts L.τ (inInsts l) L.nmE cg))
          (foA (L.sig R).eqSorts L.τ (inInsts l) L.nmE cg) (L.rightIn R l dk cg fn)
          (fieldsAt R.ctors R.sorts s Us c) = true := by
  unfold Link.rightIn at h
  obtain ⟨hd, h1⟩ := instFix_spec h
  exact ⟨hd, fun c fs hc => ctorFieldsAll_spec h1 hc⟩

/-- What the checks of `Link.rightKd` say of a datatype. -/
theorem rightKd_spec {s : Id} {Us : List Ty} (h : L.rightKd R r s Us = true) :
    L.kdOk R = true ∧ L.kdom s Us = true ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        rightTys (ontoTy L.τs (L.ontoKd R r) (fun _ => false)
            (foA (L.sig R).eqSorts L.τ L.kdom L.nmE fun _ => none))
          (foA (L.sig R).eqSorts L.τ L.kdom L.nmE fun _ => none) (L.rightKd R r)
          (fieldsAt R.ctors R.sorts s Us c) = true := by
  obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
  have he : L.rightKd R r = L.rightIn R L.kd (L.ontoKd R r) (fun _ => none) (fun _ => false) := by
    funext s tps; unfold Link.rightKd; rw [hk]; rfl
  rw [he]
  exact ⟨hk, rightIn_spec h⟩

/-- What the checks of `Link.rightKf` say of a datatype. -/
theorem rightKf_spec {s : Id} {Us : List Ty} (h : L.rightKf R r s Us = true) :
    L.kfOk R = true ∧ L.kfdom s Us = true ∧
      ∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        rightTys (ontoTy L.τs (L.ontoKf R r) (L.ontoFn R)
            (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)))
          (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)) (L.rightKf R r)
          (fieldsAt R.ctors R.sorts s Us c) = true := by
  obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
  have he : L.rightKf R r = L.rightIn R L.kf (L.ontoKf R r) (L.cgFn R) (L.ontoFn R) := by
    funext s tps; unfold Link.rightKf; rw [hk]; rfl
  rw [he]
  exact ⟨hk, rightIn_spec h⟩

/-- The instances `ds` are named as the link names them, and those of `ds.rich` are of `Link.ds`. -/
structure LinkInsts (L : Link) (R : InputRead) (ds : Insts) : Prop where
  name : ds.name = L.nm
  rich : ds.rich = L.richAt R
  has : ∀ s, ds s = true → L.elemData R s = true

theorem linkInsts_wit : LinkInsts L R (L.witDs R) := ⟨rfl, rfl, fun s h => by
  simp only [Link.witDs, Link.witData, Bool.and_eq_true] at h; exact h.1⟩

theorem linkInsts_ds : LinkInsts L R (L.ds R) := ⟨rfl, rfl, fun _ h => h⟩

/-- The kinds of the instances of a link are those of `Link.ds`. -/
theorem LinkInsts.ds {ds : Insts} (h : LinkInsts L R ds) {s : Id} {Us : List Ty} {e : LK}
    (he : ekOf L.τ ds (.ADTType s Us) = some e) : ekOf L.τ (L.ds R) (.ADTType s Us) = some e := by
  simp only [ekOf, h.name, h.rich] at he ⊢
  split at he
  · next hr =>
    have hr' : (L.ds R).rich s Us = true := hr
    cases he; rw [ite_eq_left hr']; rfl
  · next hr =>
    split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true] at hs
    have h1 : (L.ds R).rich s Us = false := (Bool.not_eq_true _).mp hr
    have h2 : L.ds R s = true := h.has s hs.2
    simp [h1, h2, hs.1]

theorem LinkInsts.name_nil {ds : Insts} (h : LinkInsts L R ds) (s : Id) (hs : ds s = true) :
    ds.name s [] = s := by
  rw [h.name]; exact (elemData_spec (h.has s hs)).1.2.2.1

theorem LinkInsts.elK {ds : Insts} (h : LinkInsts L R ds) (s : Id) (Us : List Ty) (e : LK)
    (he : ekOf L.τ ds (.ADTType s Us) = some e) : Lowered.elK (L.sig R).eqSorts e = true := by
  simp only [ekOf, h.name, h.rich] at he
  split at he
  · next hr => cases he; exact (richAt_spec hr).2.2.2
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact (elemData_spec (h.has s hs.2)).2.1

variable [FunTyping] [FunCodes]

section
variable {O : Oracle} {C : Codes} {CT : DCodes}

omit [FunTyping] [FunCodes] in
/-- The datatypes with an equality are among those of closures. -/
theorem eqSorts_clSorts {i : Id} (h : (L.sig R).eqSorts i = true) : (L.sig R).clSorts i = true := by
  change (L.eqList R).contains i = true at h
  change ((L.eqList R).contains i || (L.clList R).contains i) = true
  rw [h, Bool.true_or]

omit [FunTyping] [FunCodes] in
/-- The datatypes of `ontoKd` are among those of closures. -/
theorem ontoKd_clSorts (s : Id) (Us : List Ty) (hd : L.kdom s Us = true)
    (h : L.ontoKd R r s Us = true) : (L.sig R).clSorts (L.nmE s Us) = true := by
  exact eqSorts_clSorts (kdEq_spec (ontoKd_kdEq h) hd)

/-- `DataOnto` of the instances of a link: the values of the datatypes of `ontoKd` are what values of
the input are lowered to by those of their fields (`kind_onto`), and those of the others by `UpOk`. -/
theorem LinkInsts.dataOnto {ds : Insts} (h : LinkInsts L R ds) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {Cd : Vals} {up : Value → Value}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (hrp : C.Plain) (hdat : ∀ v, Cd.data v) (hcoll : CollOfHas O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT Cd (L.sig R).clSorts)
    (n : Nat) :
    DataOnto O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C Cd CT L.τ L.τs ds.dom ds.nm
      (L.sig R).eqSorts (L.ontoData R r) L.μ n := by
  have hwrap : ∀ a c s, L.τ.lookup a = some c → L.τs.lookup a = some s → ∀ E w,
      O.has_type (programWithR (dataOf r) Rf eqs extra fe) E w (.ADTType s []) = true →
        ∃ i tps, w = .ADTV c tps [.IntV i] := fun a c s h1 h2 E w hw => by
    obtain ⟨i, rfl⟩ := hU.wrap w a c s E (by simp only [Link.sig, h1, h2]) hw
    exact ⟨i, [], rfl⟩
  have hnm : ∀ s Us, ds.nm s Us = L.nmE s Us := fun s Us => by simp only [Insts.nm, h.name, Link.nmE]
  have hle : ∀ i, (L.sig R).eqSorts i = true → (L.sig R).clSorts i = true := fun _ => eqSorts_clSorts
  have hkd := ontoKd_clSorts (L := L) (R := R) (r := r)
  refine ⟨fun s Us _ hd => ?_, hwrap, ⟨(L.sig R).clSorts, fun s Us _ hd => ?_, hcoll⟩⟩
  rotate_left
  · simp only [Link.ontoData, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.isEmpty_iff,
      beq_iff_eq] at hd
    rw [hnm]
    rcases hd with hd | ⟨⟨rfl, hs⟩, ⟨s0, Ts, s'⟩, hm, ⟨hs0, hTs⟩, hs'⟩
    · exact hkd s Us (ontoKd_spec hd).2.1 hd
    · obtain ⟨hn, hel, -⟩ := elemData_spec hs
      have hn0 : L.nmE s [] = s := by simpa only [Link.nmE, erase_all] using hn.2.2.1
      rw [hn0]; exact hle _ hel
  simp only [Link.ontoData, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.isEmpty_iff,
    beq_iff_eq] at hd
  rw [hnm]
  rcases hd with hd | ⟨⟨rfl, hs⟩, ⟨s0, Ts, s'⟩, hm, ⟨hs0, hTs⟩, hs'⟩
  · have hk := (ontoKd_spec hd).1
    exact (kind_onto (E := (L.sig R).eqSorts) hO hTW hrp hdat (kindsA_link hk) (dataTyA_link hrm)
      (fun _ _ _ h => by cases h) hK (ElCtors.fo (link_elKinds L R)) foA_spec
      (fun s Us _ h => ⟨(ontoKd_spec h).2.2.2, (ontoKd_spec h).2.2.1⟩) hwrap ⟨_, hkd, hcoll⟩ n).data s Us
      (ontoKd_spec hd).2.1 hd
  · obtain rfl : s0 = s := hs0
    obtain rfl : Ts = [] := hTs
    obtain rfl : s' = lowData L.μ s0 [] := hs'
    intro E w _ hw
    obtain ⟨hn, hel, -⟩ := elemData_spec hs
    have hn0 : L.nmE s0 [] = s0 := by simpa only [Link.nmE, erase_all] using hn.2.2.1
    obtain ⟨-, h1, h2⟩ := hU.data w s0 [] _ (.Env [] []) E hm rfl hw
    have hf : fieldKindOfTy (L.sig R).instOf (.ADTType s0 []) = .data s0 := by
      simp only [fieldKindOfTy, erase_all]; exact congrArg _ hn.2.2.1
    rw [hf] at h1 h2
    rw [hn0]
    exact ⟨up w, fun _ => has_foV (ElCtors.fo (link_elKinds L R)) h1
      (by simpa only [foK] using hel), h1, h2⟩

/-- `DataRight` of the instances of a link, for the datatypes of `rightKd` (`kind_right`). -/
theorem LinkInsts.dataRight {ds : Insts} (h : LinkInsts L R ds) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {Cd : Vals} {up : Value → Value} (hDk : DataOk (dataOf r))
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (hrp : C.Plain) (hdat : ∀ v, Cd.data v)
    (hcoll : CollOfHas O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT Cd (L.sig R).clSorts)
    (n : Nat) :
    DataRight O (programWithR (dataOf r) Rf eqs extra fe) (dataOf r) (L.sig R).cmap C CT ds.dom ds.nm
      (L.rightKd R r) L.μ n := by
  have hwrap : ∀ a c s, L.τ.lookup a = some c → L.τs.lookup a = some s → ∀ E w,
      O.has_type (programWithR (dataOf r) Rf eqs extra fe) E w (.ADTType s []) = true →
        ∃ i tps, w = .ADTV c tps [.IntV i] := fun a c s h1 h2 E w hw => by
    obtain ⟨i, rfl⟩ := hU.wrap w a c s E (by simp only [Link.sig, h1, h2]) hw
    exact ⟨i, [], rfl⟩
  have hnm : ∀ s Us, ds.nm s Us = L.nmE s Us := fun s Us => by simp only [Insts.nm, h.name, Link.nmE]
  refine ⟨fun s Us _ hd => ?_⟩
  rw [hnm]
  have hk := (rightKd_spec hd).1
  have hE := ElCtors.fo (link_elKinds L R)
  have hEl := link_elKinds L R
  have hfn : FnOnto (L.sig R).cmap C Cd CT (fun _ => none) (fun _ => false) := fun _ _ _ h => by cases h
  exact (kind_right (E := (L.sig R).eqSorts) (Q := (L.sig R).eqSorts) hO hTW hrp (kindsA_link hk)
    (dataTyA_link hrm) hDk
    (kind_onto (E := (L.sig R).eqSorts) hO hTW hrp hdat (kindsA_link hk) (dataTyA_link hrm)
      hfn hK hE foA_spec
      (fun s Us _ h => ⟨(ontoKd_spec h).2.2.2, (ontoKd_spec h).2.2.1⟩) hwrap
      ⟨_, ontoKd_clSorts, hcoll⟩)
    hfn hK hE foA_spec (fun s Us hd ho => kdEq_spec (ontoKd_kdEq ho) hd) hEl.1
    (fun c s tps ks hks hs => keysFos_of_el (hEl.2 _ _ _ _ hks hs))
    (fun s Us _ h => (rightKd_spec h).2.2) n).data s Us (rightKd_spec hd).2.1 hd

/-- The values that Inox gives a datatype of `kd` are of it for `OfTy`. -/
theorem kdom_ofTy (hO : O.Sound) (hTW : O.TypingWF R.program) (hk : L.kdOk R = true) {s : Id}
    {Us : List Ty} (hd : L.kdom s Us = true) {vars : List Binding} {v : Value}
    (h : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    OfTy R.ctors R.sorts (.ADTType s Us) v := by
  have := kind_ofTy (K := (L.sig R).cmap) (nm := L.nm) hO hTW (kindsA_link hk) _ s Us (.Env [] vars) v
    (by simpa only [env_types, resolve_all_empty hO] using hd) (Nat.lt_succ_self _) h
  simp only [env_types, resolve_all_empty hO] at this
  exact this

/-- The values that Inox gives the datatypes of the instances of a link are of them for `OfTy`. -/
theorem LinkInsts.ofTy {ds : Insts} (h : LinkInsts L R ds) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (ht : ∀ s, ds s = true → tcvTy R.sorts (tcvSorts R.ctors R.sorts) (.ADTType s []) = true)
    {s : Id} {Us : List Ty} {e : LK} (he : ekOf L.τ ds (.ADTType s Us) = some e)
    {vars : List Binding} {v : Value}
    (hv : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    OfTy R.ctors R.sorts (.ADTType s Us) v := by
  simp only [ekOf, h.rich] at he
  split at he
  · next hr =>
    obtain ⟨hd, -, hk, -⟩ := richAt_spec (L := L) (R := R) hr
    exact kdom_ofTy hO hTW hk hd hv
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨rfl, hs⟩ := hs
    exact ofTy_of_typed hO hTW
      (show tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (.ADTType s [])) = true by
        simpa [erase, erase_all] using ht s hs) hv

end

end Inox.Joined
