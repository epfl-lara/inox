/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CallLink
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
chooses.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined

/-- No constructor of the sort `s` of the input has an equality: its values are read as they are. -/
def plainSortB (R : InputRead) (s : Id) : Bool :=
  R.ctors.all fun | .Constructor c s0 _ => s0 != s || (sort_equality R.program c).isNone

/-- The pairs of `quotPairs` of sorts without equalities that `dataPairOk` keeps. -/
def typPairs (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (Id × List Ty × Id) :=
  keptPairs R L (linkProgram R r L) ((quotPairs R r L es).filter fun m => plainSortB R m.1)

/-- The datatype `s'` of Logos is that of a typing function of the link. -/
def typSortB (L : Link) (s' : Id) : Bool := L.typFns.any fun t => t.2.2 == s'

/-- The typing functions of the link are those of their instances over `typPairs` (`typFnOk`), which the graph
doesn't answer, of sorts without equalities, and the pairs of `quotPairs` of their datatypes are among
`typPairs`. -/
def typFnsQuotCheck (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : Bool :=
  typFnOk R L (linkProgram R r L) (typPairs R r L es) L.typFns &&
  L.typFns.all (fun t => noAnswerB R L t.2.1 && match t.1 with
    | .ADTType s _ => plainSortB R s
    | _ => false) &&
  (quotPairs R r L es).all fun m => !typSortB L m.2.2 ||
    (typPairs R r L es).any fun m' => m'.1 == m.1 && tysEqB m'.2.1 m.2.1 && m'.2.2 == m.2.2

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
  simp only [typFnsQuotCheck, Bool.and_eq_true, List.all_eq_true] at hT
  obtain ⟨⟨htf, hA⟩, hP⟩ := hT
  have hdl := keptPairs_ok R L (linkProgram R r L) ((quotPairs R r L es).filter fun m => plainSortB R m.1)
  have hrep : ∀ m ∈ typPairs R r L es, ∀ c fs tps vs, lookup_ctor R.ctors c = .Ok (.Constructor c m.1 fs) →
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c tps vs = vs :=
    fun m hm c fs tps vs h => plainSort_rep (List.mem_filter.mp (keptPairs_sub hm)).2 h tps vs
  have hrepG : ∀ m ∈ L.typFns, ∀ s Ts, m.1 = .ADTType s Ts → ∀ c fs tps vs,
      lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c tps vs = vs := by
    intro m hm s Ts he c fs tps vs h
    have h1 := hA m hm
    rw [he] at h1
    exact plainSort_rep h1.2 h tps vs
  have hCd := quotVals_typed (L := L) (es := es) (F := F) (E := cmpSorts R.program) hO hTW
  have hGl : ∀ T g s', (T, g, s') ∈ L.typFns → linkGraph (cmpSorts R.program) O R r L Q es F g = none :=
    fun T g s' hm => linkGraph_none hQ (hA _ hm).1
  have hGb : ∀ T g s', (T, g, s') ∈ L.typFns → baseGraph (cmpSorts R.program) O R r L Q es F g = none := by
    intro T g s' hm
    have h1 := (hA _ hm).1
    have h2 := hGl T g s' hm
    unfold noAnswerB at h1
    rw [hQ] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    rw [← h2]
    exact (ansGraph_none h1.1.1.1.1.1).symm
  obtain ⟨up, hU, hup⟩ := quotPairs_up hO hTW hTQ hsrc hty hM H (fun s' => typSortB L s' = true) (upV L L.targs)
    (fun m hm hd v' E' ht => by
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
      TypFnsUp G O R.program (linkProgram R r L) (L.sig R)
        (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) up := by
    intro G _ hG
    refine ⟨fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_⟩
    · simp only [Link.sig] at hm
      exact typing_total hO hTQ htf hG (sizeOf v' + 1) v' (by omega) T g s' E tenv hm h
    · simp only [Link.sig] at hm
      have hc := List.all_eq_true.mp htf _ hm
      simp only [typFnEntryOk] at hc
      rw [hup v' s' E' (List.any_eq_true.mpr ⟨_, hm, by simp⟩) h]
      cases T with
      | ADTType s Ts =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, -⟩ := up_guarded (C := linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
          (Cd := quotVals (cmpSorts R.program) O R L es F) hO hTW hTQ hdl htf hG hCd hrep hrepG
          (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO hc.1.1.1.1.1) h hf
        exact ⟨a1, a3, a2⟩
      | _ => simp at hc
  exact ⟨up, hU, tf _ hGb, tf _ hGl⟩

end Inox.Certify
