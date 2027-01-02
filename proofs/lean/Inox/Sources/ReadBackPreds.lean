/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackProps
public import Inox.Sources.ReadBackSafe
public import Inox.Sources.ReadBackQ
public import Inox.Joined.LinkPreds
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
# Printed predicate queries read back

The converse of `predsCheckP` (`Inox/Joined/LinkPreds.lean`): the check accepts the certificates
whose query Inox prints (`predsCheckP_of_prints`).

Each term of the query is one that Inox prints of an expression of `QTy` (`PrintsQ`, read back by
`qReads` of `Inox/Sources/ReadBackQ.lean`) or of a proposition of the fragment (`PrintsP`). A
printed proposition reads back as one of the fragment of the same translation (`propReads` of
`Inox/Sources/ReadBackProps.lean`); this file adds what `propQueryB` asks of the reading besides
(`quantsReads`):

* its quantifiers, those of the propositions that it assumes (`pcondsE`) included, have parameters
  that `ok` accepts where those of the proposition, in the conditions of its assumptions too, have
  (`quantsAll`), as the reader keeps the parameters of the quantifiers (`forallReads`) and assumes
  the conjuncts of a condition in turn (`assumeEach`);
* where the proposition is a chain of assumptions around a proposition of the form of `propForm`
  (`propChain`), so is its reading (`qchain`), unless it reads as a Boolean, which `inferQ`
  accepts (`printsP_reads`).

So `propQueryB` or `inferQ` accepts each term of the query, and each base clause that is the
translation of an expression of `QTy` of the query, of a condition of its assumptions (`BaseOf`),
or of a printed proposition of the query passes `plainBaseB` or `propBaseQ`.

What this leaves out: a base clause that is the translation of a proposition that a printed
proposition of the query assumes (`pcondsE` of the reading), and a query that is a bare call of a
predicate or a chain of assumptions around one (`propChain` excludes them), which `qchain` refuses
and `inferQ` too.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

variable [FunTyping] [FunCodes]

/-! ## Quantifiers and chains of the source -/

mutual
/-- `ok` holds of the parameters of the quantifiers of the proposition `e`, those of the
conditions of its assumptions included (`quantsB` leaves them out). -/
def quantsAll (ok : List Param → Bool) : Expr → Bool
  | .Forall ps _ => ok ps
  | .PropAnd es | .PropOr es => quantsAllL ok es
  | .PropNot a => quantsAll ok a
  | .PropImplies a b | .PropEquals a b => quantsAll ok a && quantsAll ok b
  | .PropIf c a b => quantsAll ok c && quantsAll ok a && quantsAll ok b
  | .PropAssume p b => quantsAll ok p && quantsAll ok b
  | _ => true
/-- `quantsAll` of each of the propositions `es`. -/
def quantsAllL (ok : List Param → Bool) : List Expr → Bool
  | [] => true
  | e :: es => quantsAll ok e && quantsAllL ok es
end

theorem quantsAllL_mem {ok : List Param → Bool} :
    ∀ {es : List Expr}, quantsAllL ok es = true → ∀ e ∈ es, quantsAll ok e = true
  | [], _, _, h => by cases h
  | e :: es, h, e', he' => by
    simp only [quantsAllL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · exact quantsAllL_mem h.2 e' he'

theorem quantsAllB_of {ok : List Param → Bool} :
    ∀ {es : List Expr}, (∀ e ∈ es, quantsB ok e = true) → quantsAllB ok es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [quantsAllB, Bool.and_eq_true]
    exact ⟨h e List.mem_cons_self, quantsAllB_of fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- The proposition `e` is a chain of assumptions around a proposition of the form of `propForm`
or a call of a function of no type arguments. -/
def propChain : Expr → Bool
  | .PropAssume _ b => propChain b
  | .FunctionInvocation _ [] _ => true
  | e => Inox.FMono.propForm e

/-! ## Quantifiers of the readings -/

/-- `quantsB ok` holds of `x` and of the propositions that it assumes around it (`pcondsE`). -/
def QOK (ok : List Param → Bool) (x : Expr) : Prop :=
  quantsB ok x = true ∧ ∀ p ∈ pcondsE x, quantsB ok p = true

/-- `QOK` of `x` and, where it is a conjunction, of its conjuncts, which the reader assumes in
turn where `x` is a condition (`assumeEach`). -/
def QOKC (ok : List Param → Bool) (x : Expr) : Prop :=
  QOK ok x ∧ ∀ es, (x = .And es ∨ x = .PropAnd es) → ∀ y ∈ es, QOK ok y

section Reads

variable {ok : List Param → Bool}

mutual
theorem pconjs_quantsB : ∀ {y : Expr}, quantsB ok y = true → ∀ z ∈ pconjs y, quantsB ok z = true
  | y, h, z, hz => by
    cases y
    case PropAnd es =>
      simp only [pconjs, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h
      · exact pconjsL_quantsB (by simpa only [quantsB] using h) z hz
    all_goals (simp only [pconjs, List.mem_singleton] at hz; subst hz; exact h)
theorem pconjsL_quantsB :
    ∀ {es : List Expr}, quantsAllB ok es = true → ∀ z ∈ pconjsL es, quantsB ok z = true
  | [], _, z, hz => by simp [pconjsL] at hz
  | e :: es, h, z, hz => by
    simp only [quantsAllB, Bool.and_eq_true] at h
    simp only [pconjsL, List.mem_append] at hz
    rcases hz with hz | hz
    · exact pconjs_quantsB h.1 z hz
    · exact pconjsL_quantsB h.2 z hz
end

theorem forallOf_quantsB {y q : Expr} (h : QOK ok y) (hq : forallOf y = some q) :
    quantsB ok q = true := by
  unfold forallOf at hq
  split at hq
  · cases hq; exact h.1
  · cases hq; exact h.2 _ (by simp [pcondsE, pconjs])
  · cases hq

theorem qok_propAssume {p b : Expr} (hp : quantsB ok p = true) (hb : QOK ok b) :
    QOK ok (.PropAssume p b) := by
  refine ⟨by simpa only [quantsB] using hb.1, fun x hx => ?_⟩
  simp only [pcondsE, List.mem_append] at hx
  rcases hx with hx | hx
  · exact pconjs_quantsB hp x hx
  · exact hb.2 x hx

theorem qok_assumeOf (al : BackHints) {p b : Expr} (hp : QOK ok p) (hb : QOK ok b) :
    QOK ok (assumeOf al p b) := by
  unfold assumeOf
  split
  · rename_i q hq
    exact qok_propAssume (forallOf_quantsB hp hq) hb
  · split
    · exact qok_propAssume hp.1 hb
    · exact ⟨by simp [quantsB], fun x hx => by simp [pcondsE] at hx⟩

theorem qok_foldr (al : BackHints) {b : Expr} (hb : QOK ok b) :
    ∀ {ps : List Expr}, (∀ p ∈ ps, QOK ok p) → QOK ok (ps.foldr (assumeOf al) b)
  | [], _ => hb
  | p :: _, hp => qok_assumeOf al (hp p List.mem_cons_self)
      (qok_foldr al hb fun x hx => hp x (List.mem_cons_of_mem _ hx))

theorem qok_assumeEach (al : BackHints) {b : Expr} (hb : QOK ok b) :
    ∀ {ps : List Expr}, (∀ p ∈ ps, QOK ok p) → QOK ok (assumeEach al ps b)
  | [], _ => hb
  | p :: ps, hp => by
    simp only [assumeEach]
    split
    · rename_i q hq
      exact qok_propAssume (forallOf_quantsB (hp p List.mem_cons_self) hq)
        (qok_foldr al hb fun x hx => hp x (List.mem_cons_of_mem _ hx))
    · exact qok_propAssume (hp p List.mem_cons_self).1
        (qok_assumeEach al hb fun x hx => hp x (List.mem_cons_of_mem _ hx))

/-! ## Chains of the readings -/

theorem propE_foldr (al : BackHints) (b : Expr) :
    ∀ ps : List Expr, al.propE (ps.foldr (assumeOf al) b) = al.propE b
  | [] => rfl
  | p :: ps => by simp only [List.foldr_cons, propE_assumeOf, propE_foldr al b ps]

theorem qchain_assumeOf (al : BackHints) (p : Expr) {b : Expr} (h : qchain b = true)
    (hb : al.propE b = true) : qchain (assumeOf al p b) = true := by
  unfold assumeOf
  split
  · simpa only [qchain] using h
  · rw [if_pos (by simp [hb])]; simpa only [qchain] using h

theorem qchain_foldr (al : BackHints) {b : Expr} (h : qchain b = true) (hb : al.propE b = true) :
    ∀ ps : List Expr, qchain (ps.foldr (assumeOf al) b) = true
  | [] => h
  | p :: ps => qchain_assumeOf al p (qchain_foldr al h hb ps) (by rw [propE_foldr]; exact hb)

theorem qchain_assumeEach (al : BackHints) {b : Expr} (h : qchain b = true)
    (hb : al.propE b = true) : ∀ ps : List Expr, qchain (assumeEach al ps b) = true
  | [] => h
  | p :: ps => by
    simp only [assumeEach]
    split
    · simpa only [qchain] using qchain_foldr al h hb ps
    · simpa only [qchain] using qchain_assumeEach al h hb ps

/-- A chain of assumptions around a proposition, or around a call of a predicate (`propE`), holds
in the reading `QH` only as it evaluates: the signatures of the predicates say nothing of where the
applications of function values fail (`hF`). -/
theorem qhOnly_of_qchain {al : BackHints} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    (hP : ∀ f s, findSig S f = some s → s.prop = false → al.props.contains f = false)
    (hF : ∀ f s, findSig S f = some s → s.prop = true → s.fail = false ∧ s.codeFail = false) :
    ∀ {x : Expr}, qchain x = true → al.propE x = true → qhOnly D S Γ x = false
  | x, h, he => by
    cases x
    case PropAssume p b =>
      have := qhOnly_of_qchain (D := D) (S := S) (Γ := Γ) hP hF (x := b)
        (by simpa only [qchain] using h) (by simpa only [BackHints.propE] using he)
      simp only [qhOnly, Bool.or_eq_false_iff] at this ⊢
      exact ⟨by simpa only [hasFnEq] using this.1, by simp [reflQ]⟩
    case FunctionInvocation f tps args =>
      cases tps with
      | cons _ _ => simp [BackHints.propE] at he
      | nil =>
        simp only [BackHints.propE] at he
        have hfs : failS S f = false ∧ codeFailS S f = false := by
          simp only [failS, codeFailS]
          cases hs : findSig S f with
          | none => exact ⟨rfl, rfl⟩
          | some s =>
            have hp : s.prop = true := by
              cases hsp : s.prop
              · rw [hP f s hs hsp] at he; cases he
              · rfl
            exact hF f s hs hp
        simp [qhOnly, hasFnEq, reflQ, hfs.1, hfs.2]
    all_goals (simp only [qchain, Inox.FMono.propForm] at h; first | (simp [qhOnly, hasFnEq, reflQ]; done) | rfl | cases h)

end Reads

/-! ## The round trip of the propositions -/

section Round

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- The quantifiers that Inox prints are safe where the facts of their readings hold
(`quantSafe`). -/
theorem quantsSafe (hR : ReadsBack tl al D S Γ) : QuantsSafe tl al D S Γ :=
  fun _ _ hq hf => quantSafe hR hq hf

/-- **The round trip of the propositions.** A proposition of the fragment that Inox prints, which
is of the fragment where the facts `Φ` hold, reads back from the term that Inox prints of it as a
proposition of the fragment where the readings `Φ'` of the facts hold, which translates to the same
term; and its facts read as those of its reading. -/
theorem propReads (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : PPrintable tl al D S Γ e)
    {pc : Bool} {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ e = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : PReads tl al D S Γ pc Φ' e :=
  propReadsQ hR (quantsSafe hR) hp hf hΦ

/-- `propReads`, of a proposition read where no facts hold (`pinfer`). -/
theorem pinferReads (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : PPrintable tl al D S Γ e)
    {pc : Bool} (hf : pinfer D S pc Γ e = true) :
    pinfer D S pc Γ (back tl al (trM D S Γ e)) = true ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e :=
  pinferReadsQ hR (quantsSafe hR) hp hf

end Round

/-! ## Readings of printed propositions -/

section Props

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {ok : List Param → Bool}

theorem paramPairs_inj : ∀ {ps ps' : List Param}, paramPairs ps = paramPairs ps' → ps = ps'
  | [], [], _ => rfl
  | [], p :: _, h => by cases p; simp [paramPairs] at h
  | p :: _, [], h => by cases p; simp [paramPairs] at h
  | p :: ps, p' :: ps', h => by
    cases p; cases p'
    simp only [paramPairs, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [paramPairs_inj h]

theorem qokc_leaf {x : Expr} (hq : quantsB ok x = true) (hc : pcondsE x = [])
    (hn : ∀ es, x ≠ .And es ∧ x ≠ .PropAnd es) : QOKC ok x :=
  ⟨⟨hq, by rw [hc]; simp⟩, fun es h => by
    rcases h with h | h
    · exact absurd h (hn es).1
    · exact absurd h (hn es).2⟩

theorem quantsB_of_bool : ∀ {x : Expr}, infer D S Γ x = some .bool → quantsB ok x = true
  | x, h => by
    cases x
    case PropAssume p b =>
      simp only [quantsB]
      simp only [infer] at h
      split at h
      · exact quantsB_of_bool h
      · cases h
    all_goals first | (simp only [quantsB]; done) | rfl | (simp [infer] at h)

theorem pcondsE_nil_of {z : Expr} (h : ∀ x y, z ≠ .PropAssume x y) : pcondsE z = [] := by
  cases z <;> first | rfl | exact absurd rfl (h _ _)

theorem qok_bool0 (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) : QOK ok (rd tl al D S Γ e) :=
  ⟨quantsB_of_bool (by simpa [K.unsign] using (readsAsTop hR hp hk).1), by
    rw [pcondsE_nil_of (fun x y h => rd_propAssume_absurd hR hp hk h)]; simp⟩

/-- The reading of a printed Boolean, and those of its conjuncts, have no quantifiers but those
of the Booleans that they assume. -/
theorem qokc_bool (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) : QOKC ok (rd tl al D S Γ e) := by
  refine ⟨qok_bool0 hR hp hk, fun es h y hy => ?_⟩
  have hpe := (readsAsTop hR hp hk).2.2.1
  rcases h with h | h
  · obtain ⟨es', rfl⟩ := rd_and_inv hR hp hk h
    by_cases hne : es' = []
    · subst hne; simp [rd, back, trM, trsM, andT, backG] at h
    · rw [rd_and hR hne hp hk] at h
      cases h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact qok_bool0 hR (hp.sub x (by simpa [readSubs] using hx)) (infer_and_bool hk x hx)
  · rw [h] at hpe; simp [BackHints.propE] at hpe

/-- A call of a predicate of the hints reads as itself. -/
theorem rd_call (hR : ReadsBack tl al D S Γ) {f : Id} {args : List Expr}
    (hprop : al.props.contains f = true) (happ : al.apps.contains f = false) {pc : Bool}
    {Φ : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.FunctionInvocation f [] args) = true) :
    rd tl al D S Γ (.FunctionInvocation f [] args) =
      .FunctionInvocation f [] (args.map (rd tl al D S Γ)) := by
  simp only [pinferF, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_nil, Bool.true_and,
    Bool.and_eq_true] at hf
  rcases hf with hf | ⟨_, hf⟩
  · simp only [infer] at hf
    split at hf
    · rename_i s hs
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rw [hR.props f s hs hc.1] at hprop; cases hprop
      · cases hf
    · cases hf
  split at hf
  · rename_i s hs
    simp only [Bool.and_eq_true] at hf
    obtain ⟨-, hia⟩ := hf
    obtain ⟨hsS, hsn⟩ := findSig_spec hs
    cases args with
    | nil =>
      have hps : s.params = [] := by
        have := inferArgs_nil hia; simpa using this
      have hcall := hR.calls s hsS hps
      rw [hsn] at hcall
      simp only [rd, back, trM, hs, trsM, spine, backG, hcall, ↓reduceIte, idOf_nm, List.map_nil]
    | cons a rest =>
      have hne : trsM D S Γ (a :: rest) ≠ [] := by simp [trsM]
      simp only [rd, back, trM, hs]
      rw [backG_spine_call tl al al.calls _ _ hne (by rw [idOf_nm]; exact happ), idOf_nm,
        trsM_eq, List.map_map]
      rfl
  · cases hf

/-- The reading of `e` has the quantifiers that `ok` accepts, in the propositions that it assumes
and in its conjuncts too, where `e` has (`quantsAll`), and it is a chain of assumptions around a
proposition (`qchain`) where `e` is (`propChain`) and it reads as a proposition. -/
def QR (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  (∀ ok, quantsAll ok e = true → QOKC ok (rd tl al D S Γ e)) ∧
    (propChain e = true → al.propE (rd tl al D S Γ e) = true → qchain (rd tl al D S Γ e) = true)

/-- `QR` of the propositions below the size `n`. -/
def QBelow (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (n : Nat) : Prop :=
  ∀ e, sizeOf e < n → PPrintable tl al D S Γ e → ∀ pc Φ Φ', pinferF D S pc Φ Γ e = true →
    FactsRead tl al D S Γ Φ Φ' → QR tl al D S Γ e

theorem qchain_propForm {x : Expr} (h : Inox.FMono.propForm x = true) : qchain x = true := by
  cases x <;> simp_all [qchain, Inox.FMono.propForm]

theorem qr_seq (hR : ReadsBack tl al D S Γ) {n : Nat} (ih : QBelow tl al D S Γ n) {pc r : Bool} :
    ∀ {es : List Expr} {Φ Φ' : List (Expr × Bool)}, (∀ e ∈ es, sizeOf e < n ∧ PPrintable tl al D S Γ e) →
      pinferSeq D S pc r Φ Γ es = true → FactsRead tl al D S Γ Φ Φ' → ∀ e ∈ es, QR tl al D S Γ e
  | [], _, _, _, _, _ => by simp
  | e :: es, Φ, Φ', h, hs, hΦ => by
    simp only [pinferSeq, Bool.and_eq_true] at hs
    have r1 := (propReads hR (h e List.mem_cons_self).2 hs.1 hΦ).2.2.2.2 r
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih x (h x List.mem_cons_self).1 (h x List.mem_cons_self).2 pc Φ Φ' hs.1 hΦ
    · exact qr_seq hR ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hs.2 (r1.append hΦ) x hx

theorem qr_and (hR : ReadsBack tl al D S Γ) {es : List Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropAnd es))) (hp : ∀ e ∈ es, PPrintable tl al D S Γ e)
    {pc : Bool} {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropAnd es) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : QR tl al D S Γ (.PropAnd es) := by
  simp only [pinferF] at hf
  have g := qr_seq hR ih (fun e he => ⟨by have := List.sizeOf_lt_of_mem he; simp; omega,
    hp e he⟩) hf hΦ
  by_cases hne : es = []
  · subst hne
    have hrd : rd tl al D S Γ (.PropAnd []) = .BooleanLiteral true := by
      simp [rd, back, trM, trsM, andT, backG]
    simp only [QR]; rw [hrd]
    exact ⟨fun ok _ => qokc_leaf rfl rfl (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩
  simp only [QR]; rw [rd_propAnd hne]
  have hq : ∀ ok, quantsAll ok (.PropAnd es) = true → ∀ y ∈ es.map (rd tl al D S Γ), QOK ok y :=
    fun ok h y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ((g x hx).1 ok (quantsAllL_mem (by simpa only [quantsAll] using h) x hx)).1
  split_ifs
  · refine ⟨fun ok h => ⟨⟨by simp only [quantsB]; exact quantsAllB_of fun y hy => (hq ok h y hy).1,
      by simp [pcondsE]⟩, fun es' h' => ?_⟩, fun _ _ => rfl⟩
    rcases h' with h' | h' <;> cases h'
    exact hq ok h
  · refine ⟨fun ok h => ⟨⟨by simp [quantsB], by simp [pcondsE]⟩, fun es' h' => ?_⟩,
      fun _ h => by simp [BackHints.propE] at h⟩
    rcases h' with h' | h' <;> cases h'
    exact hq ok h

theorem qr_or (hR : ReadsBack tl al D S Γ) {es : List Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropOr es))) (hp : ∀ e ∈ es, PPrintable tl al D S Γ e)
    {pc : Bool} {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropOr es) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : QR tl al D S Γ (.PropOr es) := by
  simp only [pinferF] at hf
  have g := qr_seq hR ih (fun e he => ⟨by have := List.sizeOf_lt_of_mem he; simp; omega,
    hp e he⟩) hf hΦ
  by_cases hne : es = []
  · subst hne
    have hrd : rd tl al D S Γ (.PropOr []) = .BooleanLiteral false := by
      simp [rd, back, trM, trsM, orT, backG]
    simp only [QR]; rw [hrd]
    exact ⟨fun ok _ => qokc_leaf rfl rfl (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩
  simp only [QR]; rw [rd_propOr hne]
  split_ifs
  · refine ⟨fun ok h => qokc_leaf ?_ (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
    simp only [quantsB]
    refine quantsAllB_of fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ((g x hx).1 ok (quantsAllL_mem (by simpa only [quantsAll] using h) x hx)).1.1
  · exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩

theorem qr_not (hR : ReadsBack tl al D S Γ) {a : Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropNot a))) (hp : PPrintable tl al D S Γ a) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropNot a) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : QR tl al D S Γ (.PropNot a) := by
  simp only [pinferF] at hf
  have q1 := (propReads hR hp hf hΦ).2.2.2.1
  have g := ih a (by simp) hp pc Φ Φ' hf hΦ
  have hrd : rd tl al D S Γ (.PropNot a) =
      if al.propE (rd tl al D S Γ a) then .PropNot (rd tl al D S Γ a) else .Not (rd tl al D S Γ a) := by
    simp only [rd, back, trM, backG_not_plain _ q1]; rfl
  simp only [QR]; rw [hrd]
  split_ifs
  · exact ⟨fun ok h => qokc_leaf (by simpa only [quantsB] using (g.1 ok (by simpa only [quantsAll] using h)).1.1)
      (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
  · exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩

theorem qr_implies (hR : ReadsBack tl al D S Γ) {a b : Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropImplies a b))) (hpa : PPrintable tl al D S Γ a)
    (hpb : PPrintable tl al D S Γ b) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropImplies a b) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    QR tl al D S Γ (.PropImplies a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  have r1 := (propReads hR hpa hf.1 hΦ).2.2.2.2 true
  have ga := ih a (by first | (simp; done) | (simp; omega)) hpa pc Φ Φ' hf.1 hΦ
  have gb := ih b (by first | (simp; done) | (simp; omega)) hpb pc _ _ hf.2 (r1.append hΦ)
  have hrd : rd tl al D S Γ (.PropImplies a b) =
      if al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b) then
        .PropImplies (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .Implies (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG]; rfl
  simp only [QR]; rw [hrd]
  split_ifs
  · refine ⟨fun ok h => qokc_leaf ?_ (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
    simp only [quantsAll, Bool.and_eq_true] at h
    simp only [quantsB, (ga.1 ok h.1).1.1, (gb.1 ok h.2).1.1, Bool.and_self]
  · exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩

theorem qr_equals (_hR : ReadsBack tl al D S Γ) {a b : Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropEquals a b))) (hpa : PPrintable tl al D S Γ a)
    (hpb : PPrintable tl al D S Γ b) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropEquals a b) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    QR tl al D S Γ (.PropEquals a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  have ga := ih a (by first | (simp; done) | (simp; omega)) hpa pc Φ Φ' hf.1 hΦ
  have gb := ih b (by first | (simp; done) | (simp; omega)) hpb pc Φ Φ' hf.2 hΦ
  have hrd : rd tl al D S Γ (.PropEquals a b) =
      if al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b) then
        .PropEquals (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .Equals (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG]; rfl
  simp only [QR]; rw [hrd]
  split_ifs
  · refine ⟨fun ok h => qokc_leaf ?_ (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
    simp only [quantsAll, Bool.and_eq_true] at h
    simp only [quantsB, (ga.1 ok h.1).1.1, (gb.1 ok h.2).1.1, Bool.and_self]
  · exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩

theorem qr_ite (hR : ReadsBack tl al D S Γ) {c a b : Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropIf c a b))) (hpc : PPrintable tl al D S Γ c)
    (hpa : PPrintable tl al D S Γ a) (hpb : PPrintable tl al D S Γ b) {pc : Bool}
    {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ (.PropIf c a b) = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : QR tl al D S Γ (.PropIf c a b) := by
  simp only [pinferF, Bool.and_eq_true] at hf
  obtain ⟨⟨hfc, hfa⟩, hfb⟩ := hf
  have pc0 := propReads hR hpc hfc hΦ
  have q0 := pc0.2.2.2.1
  have g0 := ih c (by first | (simp; done) | (simp; omega)) hpc pc Φ Φ' hfc hΦ
  have g1 := ih a (by first | (simp; done) | (simp; omega)) hpa pc _ _ hfa ((pc0.2.2.2.2 true).append hΦ)
  have g2 := ih b (by first | (simp; done) | (simp; omega)) hpb pc _ _ hfb ((pc0.2.2.2.2 false).append hΦ)
  have hrd : rd tl al D S Γ (.PropIf c a b) =
      if al.propE (rd tl al D S Γ c) || al.propE (rd tl al D S Γ a) || al.propE (rd tl al D S Γ b)
      then .PropIf (rd tl al D S Γ c) (rd tl al D S Γ a) (rd tl al D S Γ b)
      else .IfExpr (rd tl al D S Γ c) (rd tl al D S Γ a) (rd tl al D S Γ b) := by
    simp only [rd, back, trM, backG_ite_plain _ q0]; rfl
  simp only [QR]; rw [hrd]
  split_ifs
  · refine ⟨fun ok h => qokc_leaf ?_ (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
    simp only [quantsAll, Bool.and_eq_true] at h
    simp only [quantsB, (g0.1 ok h.1.1).1.1, (g1.1 ok h.1.2).1.1, (g2.1 ok h.2).1.1, Bool.and_self]
  · exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ h => by simp [BackHints.propE] at h⟩

/-- The conditions of printed assumptions read with the quantifiers that `ok` accepts where
theirs are. -/
theorem qokc_of_pcond (hR : ReadsBack tl al D S Γ) {n : Nat} (ih : QBelow tl al D S Γ n) :
    ∀ (m : Nat) (p : Expr), sizeOf p < m → sizeOf p < n → PCond tl al D S Γ p →
      ∀ ok, quantsAll ok p = true → QOKC ok (rd tl al D S Γ p)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, p, hm, hn, hc => by
    cases hc with
    | prop hp hpf => exact (ih p hn hp true [] [] hpf (FactsRead.nil _)).1
    | all hq hfc =>
      intro ok h
      obtain ⟨ps', q', hrd, hpp, -, -⟩ := forallReads hR hq hfc
      obtain rfl := paramPairs_inj hpp
      simp only [rd]; rw [hrd]
      exact qokc_leaf (by simpa only [quantsB, quantsAll] using h) (by simp [pcondsE])
        (fun _ => ⟨by simp, by simp⟩)
    | and hes =>
      rename_i es
      intro ok h
      by_cases hne : es = []
      · subst hne
        have hrd : rd tl al D S Γ (.PropAnd []) = .BooleanLiteral true := by
          simp [rd, back, trM, trsM, andT, backG]
        rw [hrd]
        exact qokc_leaf rfl rfl (fun _ => ⟨by simp, by simp⟩)
      have hel : ∀ y ∈ es.map (rd tl al D S Γ), QOK ok y := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (qokc_of_pcond hR ih m x (by have := List.sizeOf_lt_of_mem hx; simp at hm; omega)
          (by have := List.sizeOf_lt_of_mem hx; simp at hn; omega) (hes x hx) ok
          (quantsAllL_mem (by simpa only [quantsAll] using h) x hx)).1
      rw [rd_propAnd hne]
      split_ifs
      · refine ⟨⟨by simp only [quantsB]; exact quantsAllB_of fun y hy => (hel y hy).1,
          by simp [pcondsE]⟩, fun es' h' => ?_⟩
        rcases h' with h' | h' <;> cases h'
        exact hel
      · refine ⟨⟨by simp [quantsB], by simp [pcondsE]⟩, fun es' h' => ?_⟩
        rcases h' with h' | h' <;> cases h'
        exact hel

theorem qr_assume (hR : ReadsBack tl al D S Γ) {p b : Expr}
    (ih : QBelow tl al D S Γ (sizeOf (Expr.PropAssume p b))) (hc : PCond tl al D S Γ p)
    (hb : PPrintable tl al D S Γ b) {pc : Bool} {Φ Φ' : List (Expr × Bool)}
    (hf : pinferF D S pc Φ Γ (.PropAssume p b) = true) (hΦ : FactsRead tl al D S Γ Φ Φ') :
    QR tl al D S Γ (.PropAssume p b) := by
  have hfb : pinferF D S pc Φ Γ b = true := by
    simp only [pinferF, Bool.or_eq_true, decide_eq_true_eq] at hf
    rcases hf with hf | hf
    · refine pinferF_of_infer ?_
      simp only [infer] at hf; split at hf
      · exact hf
      · cases hf
    · exact hf
  have gb := ih b (by simp) hb pc Φ Φ' hfb hΦ
  have gp := qokc_of_pcond hR ih _ p (Nat.lt_succ_self _) (by simp; omega) hc
  simp only [QR, rd, back] at gb gp ⊢
  simp only [trM, backG]
  generalize backG tl al al.calls (trM D S Γ p) = p' at gp
  generalize backG tl al al.calls (trM D S Γ b) = b' at gb
  constructor
  · intro ok h
    simp only [quantsAll, Bool.and_eq_true] at h
    have hp' := gp ok h.1
    have hb' := (gb.1 ok h.2).1
    split
    · rename_i es
      split_ifs with hany
      · obtain ⟨x, y, hxy⟩ := assumeEach_cases al (any_ne_nil hany) b'
        refine ⟨qok_assumeEach al hb' (hp'.2 es (.inl rfl)), fun _ h' => ?_⟩
        rw [hxy] at h'; rcases h' with h' | h' <;> cases h'
      · refine ⟨qok_assumeOf al hp'.1 hb', fun _ h' => ?_⟩
        rcases assumeOf_cases al (.And es) b' with ⟨x, y, hxy⟩ | ⟨x, y, hxy⟩ <;> rw [hxy] at h' <;>
          rcases h' with h' | h' <;> cases h'
    · rename_i es
      split_ifs with hany
      · obtain ⟨x, y, hxy⟩ := assumeEach_cases al (any_ne_nil hany) b'
        refine ⟨qok_assumeEach al hb' (hp'.2 es (.inr rfl)), fun _ h' => ?_⟩
        rw [hxy] at h'; rcases h' with h' | h' <;> cases h'
      · exact ⟨qok_propAssume hp'.1.1 hb', fun _ h' => by rcases h' with h' | h' <;> cases h'⟩
    · refine ⟨qok_assumeOf al hp'.1 hb', fun _ h' => ?_⟩
      rcases assumeOf_cases al p' b' with ⟨x, y, hxy⟩ | ⟨x, y, hxy⟩ <;> rw [hxy] at h' <;>
        rcases h' with h' | h' <;> cases h'
  · intro hch
    have hch' : propChain b = true := by simpa only [propChain] using hch
    split
    · split_ifs
      · intro hpe; rw [propE_assumeEach] at hpe; exact qchain_assumeEach al (gb.2 hch' hpe) hpe _
      · intro hpe; rw [propE_assumeOf] at hpe; exact qchain_assumeOf al _ (gb.2 hch' hpe) hpe
    · split_ifs
      · intro hpe; rw [propE_assumeEach] at hpe; exact qchain_assumeEach al (gb.2 hch' hpe) hpe _
      · intro hpe; simp only [BackHints.propE] at hpe; simpa only [qchain] using gb.2 hch' hpe
    · intro hpe; rw [propE_assumeOf] at hpe; exact qchain_assumeOf al _ (gb.2 hch' hpe) hpe

private theorem qr_step (hR : ReadsBack tl al D S Γ) {n : Nat} (ih : QBelow tl al D S Γ n) :
    QBelow tl al D S Γ (n + 1) := by
  intro e he hp pc Φ Φ' hf hΦ
  have ih' : QBelow tl al D S Γ (sizeOf e) := fun e' he' => ih e' (by omega)
  cases hp with
  | bool hp hk =>
    exact ⟨fun ok _ => qokc_bool hR hp hk, fun _ h => by rw [(readsAsTop hR hp hk).2.2.1] at h; cases h⟩
  | all hq =>
    simp only [pinferF, Bool.and_eq_true] at hf
    obtain ⟨ps', q', hrd, hpp, -, -⟩ := forallReads hR hq hf.1.1
    obtain rfl := paramPairs_inj hpp
    simp only [QR, rd]; rw [hrd]
    exact ⟨fun ok h => qokc_leaf (by simpa only [quantsB, quantsAll] using h) (by simp [pcondsE])
      (fun _ => ⟨by simp, by simp⟩), fun _ _ => rfl⟩
  | and hes => exact qr_and hR ih' hes hf hΦ
  | or hes => exact qr_or hR ih' hes hf hΦ
  | not ha => exact qr_not hR ih' ha hf hΦ
  | implies ha hb => exact qr_implies hR ih' ha hb hf hΦ
  | equals ha hb => exact qr_equals hR ih' ha hb hf hΦ
  | ite hc ha hb => exact qr_ite hR ih' hc ha hb hf hΦ
  | call hprop happ _ =>
    simp only [QR]; rw [rd_call hR hprop happ hf]
    exact ⟨fun ok _ => qokc_leaf (by simp [quantsB]) (by simp [pcondsE]) (fun _ => ⟨by simp, by simp⟩),
      fun _ _ => rfl⟩
  | assume hc hb => exact qr_assume hR ih' hc hb hf hΦ

private theorem qr_below (hR : ReadsBack tl al D S Γ) : ∀ n, QBelow tl al D S Γ n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => qr_step hR (qr_below hR n)

/-- **The quantifiers and the chains of the readings.** A printed proposition of the fragment
reads with quantifiers that `ok` accepts, in the propositions that it assumes and in its conjuncts
too, where its own quantifiers and those of its conditions are (`quantsAll`); and, where it is a
chain of assumptions around a proposition (`propChain`) that reads as a proposition, its reading is
one too (`qchain`). -/
theorem quantsReads (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : PPrintable tl al D S Γ e)
    {pc : Bool} {Φ Φ' : List (Expr × Bool)} (hf : pinferF D S pc Φ Γ e = true)
    (hΦ : FactsRead tl al D S Γ Φ Φ') : QR tl al D S Γ e :=
  qr_below hR (sizeOf e + 1) e (Nat.lt_succ_self _) hp pc Φ Φ' hf hΦ

end Props

/-! ## The converse of `predsCheckP` -/

section Check

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {ok : List Param → Bool}

/-- The term `s` of the query is one that Inox prints of a proposition `e` of the fragment
(`PPrintable`, `pinfer`) whose quantifiers, those of the conditions of its assumptions included,
have parameters that `ok` accepts (`quantsAll`), and which is a chain of assumptions around a
proposition (`propChain`). -/
def PrintsP (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ok : List Param → Bool) (s : Term) (e : Expr) : Prop :=
  __eo_to_smt s = trM D S Γ e ∧ PPrintable tl al D S Γ e ∧ pinfer D S true Γ e = true ∧
    quantsAll ok e = true ∧ propChain e = true

/-- A printed proposition of the query reads as an expression of `QTy` (`inferQ`) or as one
that passes the checks of `propQueryB`, of the translation of the proposition. -/
theorem printsP_reads (hR : ReadsBack tl al D S Γ)
    (hF : ∀ f s, findSig S f = some s → s.prop = true → s.fail = false ∧ s.codeFail = false)
    {s : Term} {e : Expr}
    (h : PrintsP tl al D S Γ ok s e) :
    ((inferQ D S Γ (back tl al (__eo_to_smt s))).isSome = true ∨
      (qchain (back tl al (__eo_to_smt s)) && pinfer D S true Γ (back tl al (__eo_to_smt s)) &&
        quantsB ok (back tl al (__eo_to_smt s)) &&
        (pcondsE (back tl al (__eo_to_smt s))).all (quantsB ok) &&
        !qhOnly D S Γ (back tl al (__eo_to_smt s))) = true) ∧
      tr D S Γ (back tl al (__eo_to_smt s)) = tr D S Γ e := by
  obtain ⟨hs, hp, hf, hq, hc⟩ := h
  rw [hs]
  have pr := propReads hR hp (Φ' := []) hf (FactsRead.nil _)
  have qr := quantsReads hR hp (Φ' := []) hf (FactsRead.nil _)
  refine ⟨?_, pr.2.1⟩
  by_cases hpe : al.propE (rd tl al D S Γ e) = true
  · right
    have hch := qr.2 hc hpe
    have hqk := (qr.1 ok hq).1
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨⟨hch, pr.1⟩, hqk.1⟩, hqk.2⟩, qhOnly_of_qchain hR.props hF hch hpe⟩
  · left
    have i := pr.2.2.1.1.resolve_left hpe
    simp only [rd] at i
    rw [inferQ_of_infer i]; rfl

/-- The predicates of the certificate say nothing of where the applications of function values
fail: their signatures are those of their equations (`sigOf`). -/
theorem sigsR_propFail (r : TermSteps) :
    ∀ f s, findSig (sigsR r) f = some s → s.prop = true → s.fail = false ∧ s.codeFail = false := by
  intro f s hs hp
  have hm := (findSig_spec hs).1
  simp only [sigsR, List.mem_append] at hm
  rcases hm with hm | hm
  · simp only [sigsOf, List.mem_map] at hm
    obtain ⟨e, -, rfl⟩ := hm
    simp only [sigOf]; split <;> exact ⟨rfl, rfl⟩
  · rw [freeSigs_prop r s hm] at hp; cases hp

/-- **The converse of `predsCheckP`.** Where the predicates' bodies have quantifiers that `ok`
accepts, each term of the query is one that Inox prints of an expression of `QTy` (`PrintsQ`) or
of a proposition of the fragment (`PrintsP`), and each base clause is the translation of an
expression of `QTy` of the query or of a condition of its assumptions (`BaseOf`), or of a printed
proposition of the query, `predsCheckP` accepts the certificate. -/
theorem predsCheckP_of_prints {r : TermSteps} (hT : r.tuples = tl) (hA : appIds r = al)
    (hD : dataOf r = D) (hS : sigsR r = S)
    (hG : varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query = Γ)
    (hR : ReadsBack tl al D S Γ)
    (heq : ∀ e ∈ r.equations, (sigOf e).prop = true → quantsB ok (bodyOf e) = true)
    (hq : ∀ s ∈ r.query, (∃ e, PrintsQ tl al D S Γ s e) ∨ ∃ e, PrintsP tl al D S Γ ok s e)
    (hb : ∀ t ∈ r.base, (∃ s ∈ r.query, ∃ e, PrintsQ tl al D S Γ s e ∧ BaseOf D S Γ t e) ∨
      ∃ s ∈ r.query, ∃ e, PrintsP tl al D S Γ ok s e ∧ __eo_to_smt t = tr D S Γ e) :
    predsCheckP ok r = true := by
  subst hT hA hD hS hG
  simp only [predsCheckP, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨fun e he => ?_, fun q hq' => ?_⟩, fun t ht => ?_⟩
  · by_cases h : (sigOf e).prop = true
    · simp [h, heq e he h]
    · simp [h]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq'
    rcases hq s hs with ⟨e, he⟩ | ⟨e, he⟩
    · exact .inl (inferQ_back_of hR he)
    · rcases (printsP_reads hR (sigsR_propFail r) he).1 with h | h
      · exact .inl h
      · exact .inr (by simpa only [propQueryB] using h)
  · rcases hb t ht with ⟨s, hs, e, he, hbt⟩ | ⟨s, hs, e, he, hte⟩
    · exact .inl (plainBaseB_of hR hs he hbt)
    · obtain ⟨h1, h2⟩ := printsP_reads hR (sigsR_propFail r) he
      rcases h1 with h | h
      · left
        simp only [plainBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨s, hs, h, .inl (by rw [hte, h2])⟩
      · right
        simp only [Bool.and_eq_true] at h
        simp only [propBaseQ, propQueryB, propBaseB, List.any_eq_true,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_cons, List.any_nil,
          Bool.or_false]
        exact ⟨s, hs, h, h.1.1.1.2, .inl (by rw [hte, h2])⟩

/-- The term `s` of the query is one that Inox prints of a proposition `e` of the fragment
(`PPrintable`, `pinfer`). -/
def PrintsPr (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (s : Term) (e : Expr) : Prop :=
  __eo_to_smt s = trM D S Γ e ∧ PPrintable tl al D S Γ e ∧ pinfer D S true Γ e = true

/-- **The converse of `baseCheck`, with propositions.** Where each term of the query is one that
Inox prints of an expression of `QTy` (`PrintsQ`) or of a proposition of the fragment (`PrintsPr`),
and each base clause is the translation of an expression of `QTy` of the query or of a condition of
its assumptions (`BaseOf`), or of a printed proposition of the query, `baseCheck` accepts them. -/
theorem baseCheck_of_prints (hR : ReadsBack tl al D S Γ) {base query : List Term}
    (hq : ∀ s ∈ query, (∃ e, PrintsQ tl al D S Γ s e) ∨ ∃ e, PrintsPr tl al D S Γ s e)
    (hb : ∀ t ∈ base, (∃ s ∈ query, ∃ e, PrintsQ tl al D S Γ s e ∧ BaseOf D S Γ t e) ∨
      ∃ s ∈ query, ∃ e, PrintsPr tl al D S Γ s e ∧ __eo_to_smt t = tr D S Γ e) :
    baseCheck tl al D S Γ base query = true := by
  have hr : ∀ {s e}, PrintsPr tl al D S Γ s e →
      pinfer D S true Γ (back tl al (__eo_to_smt s)) = true ∧
        tr D S Γ (back tl al (__eo_to_smt s)) = tr D S Γ e := fun {s e} h => by
    rw [h.1]; exact pinferReads hR h.2.1 h.2.2
  refine baseCheck_of hR (fun s hs => ?_) (fun t ht => ?_)
  · rcases hq s hs with h | ⟨e, he⟩
    · exact .inl h
    · exact .inr (hr he).1
  · rcases hb t ht with h | ⟨s, hs, e, he, hte⟩
    · exact .inl h
    · right
      simp only [propBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨s, hs, (hr he).1, .inl (by rw [hte, (hr he).2])⟩

end Check

end Inox.Bridge
