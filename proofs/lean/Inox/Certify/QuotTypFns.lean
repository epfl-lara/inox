/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.OwnFns
public import Inox.Joined.Typings
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Typing functions next to quotients

The typing functions of a link (`Link.typFns`), which the query states of the values of the sorts of type
parameters at refined instances, are lowered next to quotients as in the audited line (`typing_total`,
`up_guarded`), where their sorts are read as they are: no constructor of them, nor of the sorts that the
values of their fields are lowered from (`typPairs`), has an equality. The values of the query of their
datatypes then stand for their `upV` (`quotPairs_upT`), and the others for the values that `quotPairs_up`
chooses. Other functions say that the quotients in the values of the query are their own classes
(`Inox/Certify/OwnFns.lean`).
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined

/-- No constructor of the sort `s` of the input has an equality: its values are read as they are. -/
def plainSortB (R : InputRead) (s : Id) : Bool :=
  R.ctors.all fun | .Constructor c s0 _ => s0 != s || (sort_equality R.program c).isNone

/-- The pairs of `quotPairs` of sorts without equalities that `dataPairOk` keeps. -/
def typPairs (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (Id × List Ty × Id) :=
  keptPairs R L (linkProgram R r L) ((quotPairs R r L es).filter fun m => plainSortB R m.1)

/-- The datatype `s'` of Logos is that of one of the typing functions `A`. -/
def typSortB (A : List (Ty × Id × Id)) (s' : Id) : Bool := A.any fun t => t.2.2 == s'

/-- The typing functions of the link are those of their instances over `typPairs` (`typFnOk`), which the graph
doesn't answer, of sorts without equalities, and the pairs of `quotPairs` of their datatypes are among
`typPairs`; or they say of the values of quotients, and of datatypes that hold them, that the quotients are their own
classes (`ownFnsCheck`). -/
def typFnsQuotCheck (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : Bool :=
  match L.quots with
  | some Q =>
    let A := plainFns R r L Q es
    L.typFnsK.isEmpty && typFnOk R L (linkProgram R r L) (typPairs R r L es) A &&
    A.all (fun t => noAnswerB R L t.2.1 && match t.1 with
      | .ADTType s _ => plainSortB R s
      | _ => false) &&
    ((quotPairs R r L es).all fun m => !typSortB A m.2.2 ||
      (typPairs R r L es).any fun m' => m'.1 == m.1 && tysEqB m'.2.1 m.2.1 && m'.2.2 == m.2.2) &&
    ownFnsCheck R r L Q es
  | none => false

theorem keptPairs_sub {R : InputRead} {L : Link} {P : Program} {M : List (Id × List Ty × Id)}
    {m : Id × List Ty × Id} (h : m ∈ keptPairs R L P M) : m ∈ M := by
  unfold keptPairs at h
  split at h
  · exact h
  · simp only [] at h
    split at h
    · have key : ∀ (n : List Nat) (M0 : List (Id × List Ty × Id)), (∀ x ∈ M0, x ∈ M) →
          ∀ x ∈ n.foldl (fun M _ => M.filter (dataPairOk R L P M)) M0, x ∈ M := by
        intro n
        induction n with
        | nil => intro M0 h0 x hx; exact h0 x hx
        | cons a n ih => intro M0 h0 x hx; exact ih _ (fun y hy => h0 y (List.mem_filter.mp hy).1) x hx
      exact key _ M (fun _ h => h) m h
    · cases h

/-- The lowering reads the values of a sort without equalities as they are. -/
theorem plainSort_rep [ByResults] {R : InputRead} {E : Bool → Id → Bool} {O : Oracle} {cd : Ty → Value → Int} {s : Id}
    (hp : plainSortB R s = true) {c : Id} {fs : List Param} (h : lookup_ctor R.ctors c = .Ok (.Constructor c s fs))
    (tps : List Ty) (vs : List Value) : (linkCodes E O R.program cd).rep c tps vs = vs := by
  obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem h
  have h1 := List.all_eq_true.mp hp _ hmem
  simp only [bne_self_eq_false, Bool.false_or, Option.isNone_iff_eq_none] at h1
  unfold linkCodes
  split
  · exact chosenRep_own h1 tps vs
  · rfl

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

omit [FunTyping] in
/-- The values that the link lowers are constructions of the sorts they are of. -/
theorem quotVals_typed (hO : O.Sound) (hTW : O.TypingWF R.program) {E : Bool → Id → Bool} :
    (quotVals E O R L es F).Typed O R.program := by
  intro env c tps vs s args h c' tps' vs' s0 ks he _ _
  cases he
  refine ⟨s, env, args, ?_, h⟩
  have hA := hTW.toAnswered
  have h' := h
  rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at h'
  revert h'
  generalize R.program = P
  intro h'
  cases P with
  | Program fs cs ss is fe ft =>
  dsimp only at h'
  simp only [Inox.Quotient.ctorSort]
  split at h'
  · next c1 s2 fields hc =>
    rw [hc]
    split at h'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [h'.1.1]
    · cases h'
  · cases h'

/-- **The values of the query of the datatypes of `quotPairs` stand for values of the input, which are their
`upV` at the datatypes of the typing functions**, where these are lowered from values of their types. -/
theorem quotPairs_upT (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L))
    (hsrc : sourceCheck r = true) (hty : quotTypesCheck R L es = true)
    (hM : matchOk R r L (quotPairs R r L es) = true) (hQ : L.quots = some Q)
    (hT : typFnsQuotCheck R r L es = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F) :
    ∃ up, UpPairs O R.program (linkProgram R r L) (L.sig R)
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up (quotPairs R r L es) ∧
      TypFnsUp (baseGraph (cmpSorts R.program) O R r L Q es F) O R.program (linkProgram R r L) (L.sig R)
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up ∧
      TypFnsUp (linkGraph (cmpSorts R.program) O R r L Q es F) O R.program (linkProgram R r L) (L.sig R)
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up := by
  unfold typFnsQuotCheck at hT
  rw [hQ] at hT
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hT
  obtain ⟨⟨⟨⟨hK0, htf⟩, hA⟩, hP⟩, hOc⟩ := hT
  have hW : ∀ t ∈ ownFns R r L Q es, noAnswerB R L t.2.1 = true ∧
      (∀ t' ∈ ownFns R r L Q es, t'.2.2 = t.2.2 → t'.1 = t.1) ∧ (∀ m ∈ quotPairs R r L es, m.2.2 ≠ t.2.2) ∧
        ∀ t' ∈ plainFns R r L Q es, t'.2.2 ≠ t.2.2 := by
    intro t ht
    have h := hOc
    unfold ownFnsCheck at h
    dsimp only at h
    rw [Bool.or_eq_true] at h
    have h := h.resolve_left fun h => by rw [List.isEmpty_iff.mp h] at ht; cases ht
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ ht
    simp only [ownFnOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1.1.1.1, fun t' ht' e => Inox.Lowered.tyEq_eq _ _ _ ((h.1.1.2 t' ht').resolve_left fun hn => hn e),
      h.1.2, h.2⟩
  have hdl := keptPairs_ok R L (linkProgram R r L) ((quotPairs R r L es).filter fun m => plainSortB R m.1)
  have hrep : ∀ m ∈ typPairs R r L es, ∀ c fs tps vs, lookup_ctor R.ctors c = .Ok (.Constructor c m.1 fs) →
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c tps vs = vs :=
    fun m hm c fs tps vs h => plainSort_rep (List.mem_filter.mp (keptPairs_sub hm)).2 h tps vs
  have hrepG : ∀ m ∈ plainFns R r L Q es, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c tps vs = vs := by
    intro m hm s Ts he c fs tps vs h
    have h1 := (hA m hm).2
    simp only [he] at h1
    exact plainSort_rep h1 h tps vs
  have hCd := quotVals_typed (L := L) (es := es) (F := F) (E := cmpSorts R.program) hO hTW
  have hNA : ∀ t ∈ L.typFns, noAnswerB R L t.2.1 = true := fun t ht => by
    cases hp : isOwnFn R r L Q es t with
    | false => exact (hA t (List.mem_filter.mpr ⟨ht, by simp [hp]⟩)).1
    | true => exact (hW t (List.mem_filter.mpr ⟨ht, hp⟩)).1
  have hGl : ∀ T g s', (T, g, s') ∈ L.typFns → linkGraph (cmpSorts R.program) O R r L Q es F g = none :=
    fun T g s' hm => linkGraph_none hQ (hNA _ hm)
  have hGb : ∀ T g s', (T, g, s') ∈ L.typFns → baseGraph (cmpSorts R.program) O R r L Q es F g = none := by
    intro T g s' hm
    have h1 := hNA _ hm
    have h2 := hGl T g s' hm
    unfold noAnswerB at h1
    rw [hQ] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [← h2]
    exact (ansGraph_none h1.1.1.1.1.1.1.1.1).symm
  have hD : DataOk (dataOf r) := by
    unfold sourceCheck at hsrc
    simp only [Bool.and_eq_true] at hsrc
    exact dataOk_of_check hsrc.1.1.1.1
  let Own (v' v : Value) : Prop := ∃ T g s' E', (T, g, s') ∈ ownFns R r L Q es ∧
    O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true ∧ LowOf O R L es F T v v'
  let u0 (v' : Value) : Value := open Classical in if h : ∃ v, Own v' v then h.choose else upV L L.targs v'
  have hu1 : ∀ v' T g s' E' v, (T, g, s') ∈ ownFns R r L Q es →
      O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true → LowOf O R L es F T v v' → LowOf O R L es F T (u0 v') v' := by
    intro v' T g s' E' v hm ht hg
    have h : ∃ v, Own v' v := ⟨v, T, g, s', E', hm, ht, hg⟩
    have h0 : u0 v' = h.choose := dite_eq_left h
    obtain ⟨T1, g1, s1, E1, hm1, ht1, hg1⟩ := h.choose_spec
    obtain ⟨-, rfl⟩ := sort_unique hO hTQ ht ht1
    obtain rfl : T1 = T := (hW _ hm).2.1 _ hm1 rfl
    rw [h0]; exact hg1
  have hu2 : ∀ v' s' E', typSortB (plainFns R r L Q es) s' = true →
      O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true → u0 v' = upV L L.targs v' := by
    intro v' s' E' hs ht
    refine dite_eq_right ?_
    rintro ⟨v, T1, g1, s1, E1, hm1, ht1, -⟩
    obtain ⟨-, rfl⟩ := sort_unique hO hTQ ht ht1
    obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hs
    exact (hW _ hm1).2.2.2 t ht (by simpa using he)
  obtain ⟨up, hU, hup⟩ := quotPairs_up hO hTW hTQ hsrc hty hM H
    (fun s' => typSortB (plainFns R r L Q es) s' = true ∨ ∃ t ∈ ownFns R r L Q es, t.2.2 = s') u0
    (fun m hm hd v' E' ht => by
      have hd : typSortB (plainFns R r L Q es) m.2.2 = true := hd.resolve_right fun ⟨t, ht, he⟩ => (hW t ht).2.2.1 m hm he.symm
      rw [hu2 v' _ E' hd ht]
      have h1 := hP m hm
      simp only [hd, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨m', hm', ⟨e1, e2⟩, e3⟩ := h1
      have hmT : m ∈ typPairs R r L es := by
        have : m' = m := Prod.ext e1 (Prod.ext (tysEqB_eq e2) e3)
        exact this ▸ hm'
      obtain ⟨s, Ts, s'⟩ := m
      have hc := List.all_eq_true.mp hdl _ hmT
      simp only [dataPairOk, dataEntry, Bool.and_eq_true] at hc
      have key := fun (E : Env) (hE : env_types E = []) =>
        up_typed (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (Cd := quotVals (cmpSorts R.program) O R L es F) (CT := linkCT O (linkCd O R.program) R L)
          hO hTW hTQ hdl hCd hrep (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hmT
          (by rw [hE]; exact resolve_argTys hO hc.1.1.1) ht
      exact ⟨fun E hE => (key E hE).1, (key (.Env [] []) rfl).2.2.1, (key (.Env [] []) rfl).2.1⟩)
  have tf : ∀ (G : Graph) [G.Reads], (∀ T g s', (T, g, s') ∈ L.typFns → G g = none) →
      (∀ g, baseGraph (cmpSorts R.program) O R r L Q es F g = linkGraph (cmpSorts R.program) O R r L Q es F g →
        G g = linkGraph (cmpSorts R.program) O R r L Q es F g) →
      TypFnsUp G O R.program (linkProgram R r L) (L.sig R)
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up := by
    intro G _ hG hGq
    -- a function of the link that says of the quotients of a value whether they are their own classes
    have own : ∀ {T : Ty} {g s' : Id}, (T, g, s') ∈ L.typFns → isOwnFn R r L Q es (T, g, s') = true → ∀ {v' : Value} {E' : Env},
        O.has_type (linkProgram R r L) E' v' (.ADTType s' []) = true → ∀ tenv, ∃ b f0, (∀ f, f0 ≤ f →
          fcall G O (linkProgram R r L) f g [] tenv [v'] = .Ok (.BoolV b)) ∧ (b = true → LowOf O R L es F T (u0 v') v') := by
      intro T g s' hm hp v' E' ht tenv
      have hm' : (T, g, s') ∈ ownFns R r L Q es := List.mem_filter.mpr ⟨hm, hp⟩
      obtain ⟨b, f0, h1, h2⟩ := ownFn_ok hO hTW hTQ hD hty H hOc
        (fun t ht => hG t.1 t.2.1 t.2.2 (List.mem_filter.mp ht).1) hGq hm' ht tenv
      exact ⟨b, f0, h1, fun hb => let ⟨v, hv⟩ := h2 hb; hu1 v' T g s' E' v hm' ht hv⟩
    refine ⟨fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_⟩
    · simp only [Link.sig, hK0, List.append_nil] at hm
      cases hp : isOwnFn R r L Q es (T, g, s') with
      | false =>
        exact typing_total hO hTQ htf (fun T g s' h => hG T g s' (List.mem_filter.mp h).1) (sizeOf v' + 1) v' (by omega) T g s' E tenv
          (List.mem_filter.mpr ⟨hm, by simp [hp]⟩) h
      | true =>
        obtain ⟨b, f0, h1, -⟩ := own hm hp h tenv
        exact ⟨b, f0, h1⟩
    · simp only [Link.sig, hK0, List.append_nil] at hm
      cases hp : isOwnFn R r L Q es (T, g, s') with
      | true =>
        obtain ⟨f, tenv, hf⟩ := hf
        obtain ⟨b, f0, h1, h2⟩ := own hm hp h tenv
        have e1 := (Inox.FMono.fcall_mono_all hO (m := max f f0) (by omega) g [] tenv [v']).ok hf
        rw [h1 _ (by omega)] at e1
        cases e1
        rw [hup v' s' E' (.inr ⟨_, List.mem_filter.mpr ⟨hm, hp⟩, rfl⟩) h]
        exact ⟨(h2 rfl).1 E hE, (h2 rfl).2⟩
      | false =>
      have hm : (T, g, s') ∈ plainFns R r L Q es := List.mem_filter.mpr ⟨hm, by simp [hp]⟩
      have hG := fun T g s' (h : (T, g, s') ∈ plainFns R r L Q es) => hG T g s' (List.mem_filter.mp h).1
      have hc := List.all_eq_true.mp htf _ hm
      simp only [typFnEntryOk] at hc
      have hs : typSortB (plainFns R r L Q es) s' = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
      rw [hup v' s' E' (.inl hs) h, hu2 v' s' E' hs h]
      cases T with
      | ADTType s Ts =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, -⟩ := up_guarded (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (Cd := quotVals (cmpSorts R.program) O R L es F) hO hTW hTQ hdl htf hG hCd hrep hrepG
          (fun _ h => h) (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO hc.1.1.1.1.1.1) h hf
        exact ⟨a1, a3, a2⟩
      | _ => simp at hc
  exact ⟨up, hU, tf _ hGb fun _ h => h, tf _ hGl fun _ _ => rfl⟩

end Inox.Certify
