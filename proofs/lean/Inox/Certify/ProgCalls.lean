/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.QuotientClauses
public import Inox.Joined.TotalRules
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The calls of the functions that a query doesn't define have values

A query calls functions that no equation defines, whose bodies the program of the link has. A call of such a
function has a value where the calls of its body have some (`called_of_body`), as one of a function with an
equation does (`Inox.Rules.called_of_defConds`). `progCalls` finds these calls, given those that have values
and those that some check says have values at any arguments, such as the calls of class functions.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Inox.Rules

/-- The body of the function `s` in the program `P`, where it has the parameters and the result of `s`. -/
def progBody (P : Program) (s : Sig) : Option Expr :=
  match P with
  | .Program fs _ _ _ _ _ => match lookup_fun fs s.name with
    | .Ok (.FunDef f tps ps Ts U b) =>
      if f = s.name && tps.isEmpty && decide (ps = s.params.map Prod.fst) &&
          tyBeq (.TupleType Ts) (.TupleType (s.params.map Prod.snd)) && tyBeq U s.ret then some b else none
    | _ => none

theorem progBody_spec {G : Graph} {P : Program} {s : Sig} {b : Expr} (h : progBody P s = some b)
    (hG : G s.name = none) : HasBody G P s b := by
  unfold progBody at h
  split at h
  next fs cs ss is fe ft =>
  split at h
  swap
  · cases h
  next f tps ps Ts U b' hl =>
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hT⟩, hU⟩ := hc
  have hT := tyBeq_eq _ _ hT
  cases hT
  cases tyBeq_eq _ _ hU
  exact ⟨hG, by simpa only [wrapRefs] using hl⟩

/-- The function of `S` that `c` calls, with its body in `P`, where it is one of `no`, no predicate, and
applies no function value. -/
def progDef (D : List Data) (S : List Sig) (P : Program) (no : Id → Bool) (c : SmtTerm) :
    Option (Sig × Expr) :=
  match S.find? fun s => no s.name && !s.prop && !s.app && (smtArgs c).length == s.params.length &&
      decide (smtHead c = .UConst (nm s.name) (s.toDef D).ty) with
  | some s => (progBody P s).map (s, ·)
  | none => none

/-- The body of the function `s` at the terms `us`. -/
def atBody (D : List Data) (S : List Sig) (s : Sig) (b : Expr) (us : List SmtTerm) : SmtTerm :=
  substSmt (bindParams (ptys D s.params) us) (tr D S s.params b)

/-- The terms `us` hold values of the types `As`, which reach no reals nor functions. -/
def argsInv (D : List Data) : List SmtTerm → List Ty → Bool
  | [], [] => true
  | u :: us, A :: As => invTyB D A && decide (__smtx_typeof u = trT D A) && argsInv D us As
  | _, _ => false

/-- The calls among the terms `C` of the functions `no` of `S`, which the graph doesn't answer, each with a
guard where the calls of the body in `P` have values, given that those of `J` have some where their guards
hold, that the functions `Rs` have values at all values of the same SMT values (`RespOk`), and that those that `V` finds in the body do. -/
def progCalls (D : List Data) (S : List Sig) (P : Program) (Rs : List Id)
    (no : Id → Bool) (V : List SmtTerm → List (SmtTerm × SmtTerm)) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  if dataCheck D then C.filterMap fun c => match progDef D S P no c with
    | some (s, b) =>
      let us := smtArgs c
      if decide (spine (smtHead c) us = c) && paramsB (ptys D s.params) us &&
          argsInv D us (s.params.map Prod.snd) && (infer D S s.params b).isSome then
        let w := substSmt (bindParams (ptys D s.params) us)
        let G := valC D S (J ++ V (distinctTerms (quotSubterms (atBody D S s b us)))) Rs s.params w b
        if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none
  else []

/-- The terms `C`, and the calls of the functions `no` in the bodies of those that they call, `n` times over. -/
def progCands (D : List Data) (S : List Sig) (P : Program) (no : Id → Bool) : Nat → List SmtTerm → List SmtTerm
  | 0, C => C
  | n + 1, C => progCands D S P no n (C ++ C.flatMap fun c => match progDef D S P no c with
      | some (s, b) => (quotSubterms (atBody D S s b (smtArgs c))).filter fun c => (progDef D S P no c).isSome
      | none => []).eraseDups

/-- The calls of `progCalls` among `C`, `n` times over. -/
def progIter (D : List Data) (S : List Sig) (P : Program) (Rs : List Id)
    (no : Id → Bool) (V : List SmtTerm → List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, _ => []
  | n + 1, J =>
    let B := (progCalls D S P Rs no V J C).filter fun q => !J.contains q
    if B.isEmpty then [] else B ++ progIter D S P Rs no V C n (J ++ B)

section Sound
variable [FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [G.Reads] in
theorem argsInv_ok (hty : LogosTyping) (hD : DataOk D) {M : SmtModel} (hw : model_wf M) :
    ∀ {us : List SmtTerm} {ps : List (Id × Ty)}, argsInv D us (ps.map Prod.snd) = true →
      (∀ p ∈ ps, FragTy D p.2) →
        ∃ vs, us.map (__smtx_model_eval M) = vs.map (trV D) ∧ List.Forall₂ (HasV D) vs (ps.map Prod.snd)
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | u :: us, p :: ps, h, hF => by
    simp only [List.map_cons, argsInv, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hu⟩, h⟩ := h
    have hT := hF p (.head _)
    obtain ⟨h1, h2⟩ := hty.1 M u hw (hu ▸ trT_ne hD hT)
    obtain ⟨v, hv, he⟩ := typed_invB hD hT hi (h1.trans hu) h2
    obtain ⟨vs, hus, hvs⟩ := argsInv_ok hty hD hw h fun q hq => hF q (.tail _ hq)
    exact ⟨v :: vs, by rw [List.map_cons, List.map_cons, he, hus], .cons hv hvs⟩

/-- **A call of a function has a value where its body has one**: at terms that hold values of the types of its
parameters, unless one of the conditions of its body holds. -/
theorem called_of_body (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Rs : List Id} (hR : RespOk G O P D S Rs)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {s : Sig} (hs : s ∈ S) (hp : s.prop = false)
    {b : Expr} (hb : HasBody G P s b) {T : Ty} (hbT : HasTy D S s.params b T) {us : List SmtTerm}
    (hpar : paramsB (ptys D s.params) us = true) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) :
    Hit M (valC D S J Rs s.params (substSmt (bindParams (ptys D s.params) us)) b) ∨
      Called G O P D S M (spine (.UConst (nm s.name) (s.toDef D).ty) us) := by
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  obtain ⟨N, hA⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC (hS.fresh _ hs) hpar hvs hus hbs
  rcases valC_ok hO hty hS hP hw hJ hR hbT hA with h | ⟨n, v, hv⟩
  · exact .inl h
  refine .inr ⟨s, hs, us, vs, rfl, hus, hvs, max n 0 + 1, v, .inl ⟨hp, ?_⟩⟩
  rw [fcall_body hb (by omega), hbs]
  exact ev_mono hO (by omega) hv

/-- The calls of `progCalls` have values where their guards hold. -/
theorem inv_progCalls (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {no : Id → Bool}
    (hno : ∀ g, no g = true → G g = none) {V : List SmtTerm → List (SmtTerm × SmtTerm)}
    (hV : ∀ C, Inv G O P D S M (V C)) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (C : List SmtTerm) : Inv G O P D S M (progCalls D S P Rs no V J C) := by
  rintro ⟨g, c⟩ hq hg
  unfold progCalls at hq
  split at hq
  swap
  · cases hq
  next hD =>
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next s b hd =>
  simp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  split at hq
  · cases hq
  cases hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hsp, hpar⟩, hat⟩, hi⟩ := hc
  unfold progDef at hd
  split at hd
  swap
  · cases hd
  next s' hs =>
  obtain ⟨b', hb, he⟩ := Option.map_eq_some_iff.mp hd
  cases he
  have hsS := List.mem_of_find?_eq_some hs
  have hh := List.find?_some hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hn, hp⟩, -⟩, -⟩, hh⟩ := hh
  obtain ⟨vs, hus, hvs⟩ := argsInv_ok hty hS.data hw hat (hS.params _ hsS)
  have hJ' := inv_append hJ (hV (distinctTerms (quotSubterms (atBody D S s b (smtArgs c)))))
  obtain ⟨k, hi⟩ := Option.isSome_iff_exists.mp hi
  rcases called_of_body hO hty hS hP hw hC hR hJ' hsS hp (progBody_spec hb (hno _ hn))
    (infer_sound hS.data (foData_of_check hD) S _ _ _ hi) hpar hvs hus with ⟨x, hx, h⟩ | h
  · exact absurd h (guardOf_sound hg x hx)
  · rwa [← hh, hsp] at h

theorem inv_progIter (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {no : Id → Bool}
    (hno : ∀ g, no g = true → G g = none) {V : List SmtTerm → List (SmtTerm × SmtTerm)}
    (hV : ∀ C, Inv G O P D S M (V C)) (C : List SmtTerm) :
    ∀ (n : Nat) {J : List (SmtTerm × SmtTerm)}, Inv G O P D S M J →
      Inv G O P D S M (progIter D S P Rs no V C n J)
  | 0, _, _ => fun _ h => by cases h
  | n + 1, J, hJ => by
    unfold progIter
    simp only
    split
    · exact fun _ h => by cases h
    · have hB : Inv G O P D S M ((progCalls D S P Rs no V J C).filter fun q => !J.contains q) :=
        fun q hq => inv_progCalls hO hty hS hP hw hC hR hno hV hJ C q (List.mem_of_mem_filter hq)
      exact inv_append hB (inv_progIter hO hty hS hP hw hC hR hno hV C n (inv_append hJ hB))

end Sound

end Inox.Certify
