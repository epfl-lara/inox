/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DfltPer
public import Inox.Joined.FnLink
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardLink
public import Inox.Joined.ParamSyms
public import Inox.Joined.PerSelf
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
# Typing symbols guard the parameters of types whose values have function values inside

A value of the sort of a type with a kind along the type (`Link.fnK`), at which the typing symbol of the
type is `true`, is what a value of the type is lowered to (`guardUp_fn`): the symbol says that a code
inside of it stands for a function value of the type of its dispatcher (`Mng.ct`), and in the parts that it
says nothing of, those that no lookup in a map finds and the fields of datatypes, every integer does
(`FnOnto`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified

variable {L : Link} {R : InputRead} {br : ByResults}

theorem gk_spec {T : Ty} {k : LK} (h : L.gk R T = some k) :
    R.clTy T = true ∧ isFnTy T = false ∧ L.fnK R T = some k ∧ k.noFn = true := by
  unfold Link.gk at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨hc.1.1.1, hc.1.1.2, h1, h2⟩

theorem gk_inner {T : Ty} {k : LK} (h : L.gk R T = some k) : L.innerTy R T T = true := by
  unfold Link.gk at h
  exact (Bool.and_eq_true_iff.mp (Option.ite_none_right_eq_some.mp h).1).1 |> Bool.and_eq_true_iff.mp |>.2

variable [FunTyping] [FunCodes]

/-- `DataOnto` of the datatypes of `kf`: the values of those of `ontoKf` are what values of the input are
lowered to by those of their fields (`kind_onto`). -/
theorem dataOnto_kf {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {r : TermSteps} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {C : Codes} {CT : DCodes} {Cd : Vals} {up : Value → Value}
    (hrp : C.Plain) (hdat : ∀ v, Cd.data v)
    (hcoll : CollOfHas O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT Cd (L.sig R).clSorts)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hfn : FnOnto (L.sig R).cmap C Cd CT (L.cgFn R) (L.ontoFn R)) (hkf : L.kfOk R = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (n : Nat) :
    DataOnto O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C Cd CT L.τ L.τs L.kfdom L.nmE
      (L.sig R).eqSorts (L.ontoKf R r) L.μ n :=
  kind_onto (E := (L.sig R).eqSorts) hO hTW hrp hdat (kindsF_link hkf) (dataTyF_link hrm) hfn hK
    (ElCtors.fo (link_elKinds L R)) foA_spec
    (fun _ _ _ h => ⟨(ontoKf_spec h).2.2.2, (ontoKf_spec h).2.2.1⟩) (fun a c s h1 h2 E w hw => by
      obtain ⟨i, rfl⟩ := hU.wrap w a c s E (by simp only [Link.sig, h1, h2]) hw
      exact ⟨i, [], rfl⟩) ⟨_, fun s Us hd _ => by
        obtain ⟨_, _, _, _, _, _, _, hE, -⟩ := kfOk_spec hkf hd; exact hE, hcoll⟩ n

/-- `DataRight` of the datatypes of `kf`, for those of `rightKf` (`kind_right`). -/
theorem dataRight_kf {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {r : TermSteps} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {C : Codes} {CT : DCodes} {Cd : Vals} {up : Value → Value}
    (hDk : DataOk (dataOf r)) (hrp : C.Plain) (hdat : ∀ v, Cd.data v)
    (hcoll : CollOfHas O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT Cd (L.sig R).clSorts)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hfn : FnOnto (L.sig R).cmap C Cd CT (L.cgFn R) (L.ontoFn R)) (hkf : L.kfOk R = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (n : Nat) :
    DataRight O (programWithR (dataOf r) Rf eqs extra fe) (dataOf r) (L.sig R).cmap C CT L.kfdom L.nmE
      (L.rightKf R r) L.μ n :=
  have hEl := link_elKinds L R
  have hCl := link_clKinds L R
  kind_right (E := (L.sig R).eqSorts) (Q := (L.sig R).clSorts) hO hTW hrp (kindsF_link hkf)
    (dataTyF_link hrm) hDk (dataOnto_kf hO hTW hrp hdat hcoll hK hrm hfn hkf hU) hfn hK hEl.fo foA_spec
    (fun _ _ hd _ => (kfOk_spec hkf hd).choose_spec.choose_spec.choose_spec.2.2.2.2.1) hEl.1
    (fun _ _ _ _ hks hs => keysFos_of_cl hCl.2.1 (hCl.2.2 _ _ _ _ hks hs))
    (fun _ _ _ h => (rightKf_spec h).2.2) n

/-- `GuardUp` of a parameter of a type `T` lowered along it (`Link.gk`), where the graph answers its
typing symbol by `typingGB` at the kind of the type along it, with the meaning that the value it finds is
of the type of the parameter, and that its codes are those of the dispatchers, where the key types of that
type are of the kinds of keys of the kind (`tagsB`). -/
theorem guardUp_fn {G : Graph} {O : Oracle}
    [KeepsAdmitted O R.program] (hO : O.Sound) {P : Program} (hTW : O.TypingWF R.program)
    (hTP : O.TypingWF P) {D : List Data} (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Cd : Vals} {cd : Ty → Value → Int} {dk : Id → List Ty → Bool} {ns : List Id}
    (hfn : FnOnto (L.sig R).cmap (codesT O R.program cd) Cd (linkCT O cd R L) (L.cgFn R) (L.ontoFn R))
    (hU : ∀ n, DataOnto O P (L.sig R).cmap (codesT O R.program cd) Cd (linkCT O cd R L) L.τ L.τs L.kfdom L.nmE
      (L.sig R).eqSorts dk L.μ n) {dr : Id → List Ty → Bool}
    (hUr : ∀ n, DataRight O P D (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.kfdom L.nmE dr L.μ n)
    (hdk : ∀ s Us, dk s Us = true → L.kfdom s Us = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hns : fieldDataN ns D = true) {g : Id} {T : Ty} {k : LK} (hk : L.gk R T = some k)
    (hHas : ∀ {x E}, O.has_type R.program (.Env [] E) x T = true → Has (L.sig R).kinds Cd k x)
    (hok : ekTyOk D L.τ L.τs L.μ T = true)
    (hm : rightTy (ontoTy L.τs dk (L.ontoFn R) (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)))
      (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R)) dr T = true)
    (hn : fieldTyN ns (lowTy L.τs L.μ T) = true)
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy L.τs L.μ T))) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = some (lowTy L.τs L.μ T)) (hct : m.ct = linkCT O cd R L)
    {Sk : List Id} (hSk : Sk.all (keysCData D Sk) = true)
    (htg : tagsB (L.sig R) Sk k (lowTy L.τs L.μ T) = true)
    (hG : G g = some (typingGB m D O R.program (L.sig R).cmap
      (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    GuardUp G O R.program P (L.sig R) (codesT O R.program cd) Cd (linkCT O cd R L) (some g) T
      (lowTy L.τs L.μ T) k := by
  obtain ⟨hclT, hnf, hfk, hnk⟩ := gk_spec hk
  obtain ⟨hkf, hkA, hkeys⟩ := fnK_spec hfk
  have hEl := link_elKinds L R
  have hCl := link_clKinds L R
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨_, Inox.Lowered.guardVal_graph hG rfl, fun hb E0 hE0 => ?_⟩⟩
  have hw : HasV D w (lowTy L.τs L.μ T) := hasV_of_has_type_k hO hD hns hPD (sizeOf w + 1) w _ E'
    (Nat.lt_succ_self _) hn (ek_frag hF hok) (hwf E' w) hwt
  obtain ⟨v', htr, hv', k2, hlk, v, ht, hvk⟩ :=
    typingGB_typed hnf hty hD.nodup hSk (tagsAt_of_tagsB _ _ htg) hw
      (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq hnk hlk
  rw [fnCodes_none (fnTyGraph_noFn hnf), hct] at hvk
  have htc : TCV O R.program (erase T) v := tcv_of_clTy hO hTW hclT ht
  have hc := (trV_canonD_eq hD (ek_eq hF hok) hv' hw).mp htr
  have hvw : VK (L.sig R).cmap (codesT O R.program cd) k v w (linkCT O cd R L) :=
    kA_right (E := (L.sig R).eqSorts) (Q := (L.sig R).clSorts) (cg := L.cgFn R) hO hTP codesT_plain (hU _) hD hPD (hUr _) hfn hK
      hEl.fo foA_spec
      (fun s Us _ h => by
        obtain ⟨_, _, _, _, _, _, _, hE, -⟩ := kfOk_spec hkf (hdk s Us h); exact hE) hEl.1
      (fun c s tps ks hks hs => keysFos_of_cl hCl.2.1 (hCl.2.2 _ _ _ _ hks hs)) hkA hm
      (Nat.lt_succ_self _) hwt hw hvk hc
  suffices h : O.has_type R.program E0 v T = true from
    ⟨v, hTW.not_false (q := .has_type R.program E0 v T) h, hHas ht, hvw, fun _ => h⟩
  obtain ⟨tys0, vars⟩ := E0
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := v) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this
  exact this.symm.trans ht

omit [FunTyping] [FunCodes] in
/-- The values of the types of `Link.typesTcv`, of type-checked closures that the classes speak of, are of
them as Inox types them. -/
theorem typesTcv_has {O : Oracle}
    [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hq : L.qt = true → ByResults.on)
    (hlo : ByResults.on → ByResults.looses = R.loosePats) {T : Ty}
    (h : L.typesTcv R T = true) : erase T = T ∧ ∀ (E : List Binding) (v : Value),
      TCV O R.program T v → (ByResults.on → perTy R.program T = true → PerS O R.program T v v) →
        O.has_type R.program (.Env [] E) v T = true := by
  simp only [Link.typesTcv, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hE, h⟩ := h
  replace hE := Inox.Lowered.tyEq_eq _ _ _ hE
  refine ⟨hE, fun E v hv hs => ?_⟩
  rcases h with (⟨hP, h⟩ | h) | ⟨hQ, h⟩
  · exact typed_of_tcvIn hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hP])
      (dt := L.typedKf R) (fun s Us h => (instFix_spec h).2) _ v T (Nat.lt_succ_self _) h hE hv E
  · exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inr h) hE E hv)
  · refine (hR (hq hQ) T (hlo (hq hQ) ▸ h) E v).2 ⟨hv, fun on => hs on ?_⟩
    rcases toldTy_fo h with ⟨h, hk⟩ | h
    · exact perTy_of_fo _ h hk
    · exact perTy_of_knR _ h

omit [FunTyping] [FunCodes] in
/-- `GuardUp` of a parameter of a type `T` that needs no guard (`Link.freeElem`): every value of the
sort that `T` is lowered to is what a value of the kind along `T` is lowered to (`kA_onto`), one that
Inox types (`typesTcv_has`). -/
theorem guardUp_free {G : Graph} {O : Oracle}
    [KeepsAdmitted O R.program] (hO : O.Sound) {P : Program} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program) (hq : L.qt = true → ByResults.on)
    (hlo : ByResults.on → ByResults.looses = R.loosePats)
    (hTP : O.TypingWF P) {Cd : Vals} {C : Codes} (hrp : C.Plain) {CT : DCodes} {r : TermSteps}
    (hfn : FnOnto (L.sig R).cmap C Cd CT (L.cgFn R) (L.ontoFn R))
    (hU : ∀ n, DataOnto O P (L.sig R).cmap C Cd CT L.τ L.τs L.kfdom L.nmE (L.sig R).eqSorts
      (L.ontoKf R r) L.μ n)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hCl : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hCd : ∀ F g v, L.cgFn R (erase F) = some g → Cd g v → CVal O R.program (erase F) v)
    (hcl : ∀ xs, Cd.coll xs → Dist O R.program xs)
    {T T' : Ty} {k : LK} (h : L.freeElem R r T = some (T', k))
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy L.τs L.μ T))) :
    GuardUp G O R.program P (L.sig R) C Cd CT none T T' k := by
  unfold Link.freeElem at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
  obtain ⟨k0, hk, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hty, -⟩, hon⟩ := hc
  obtain ⟨hE, hht⟩ := typesTcv_has hO hTW hR hq hlo hty
  obtain ⟨hkf, hkA, -⟩ := fnK_spec hk
  have hA := kindsF_link hkf
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨true, rfl, fun _ E0 hE0 => ?_⟩⟩
  obtain ⟨x, -, hx, hv⟩ := kA_onto (E := (L.sig R).eqSorts) hO hTP hrp (hU _) hfn hK
    (ElCtors.fo (link_elKinds L R)) foA_spec hkA hon (Nat.lt_succ_self _) hwt
  have ho := kA_ofTy hA (fun _ g v _ => hCl g v) _ x T (Nat.lt_succ_self _) hkA hx
  have ht := kA_tcv (P := R.program) hA (kfdom_eqEv hkf)
    (fun F g v h1 h2 => (hCd F g v h1 h2).1) hcl _ x T (Nat.lt_succ_self _) hkA hx ho
  obtain ⟨tys0, vars⟩ := E0
  cases hE0
  have h := hht vars x (hE ▸ ht) fun on hp => by
    have := kA_per (P := R.program) hA (kfdom_eqEv hkf) (fun F g v h1 h2 => (hCd F g v h1 h2).2 on) hcl _ x T
      (Nat.lt_succ_self _) hkA hx ho (by rwa [hE])
    rwa [hE] at this
  exact ⟨x, hTW.not_false (q := .has_type R.program (.Env [] vars) x T) h, hx, hv, fun _ => h⟩

end Inox.Joined
