/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Witnesses
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The witnesses that the certificate names where sets and maps aren't of their types

`collsOf` are the constants that the typings of sets of the query read as elements of these, and those
that the typings of maps read as keys (`Inox.TypedTerms.CollWit`). The model of the query that takes
the arguments where function values aren't of their types (`wits_model`) takes these too
(`colls_model`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The checks of the keys of maps that the conclusions of typings read (`linkBuild`). -/
def collKey (R : InputRead) (L : Link) : KeyChk where
  ok := fun tenv U k => cmpTy false (cmpSorts false R.ctors R.sorts) cmpDepth tenv U && foK (L.sig R).eqSorts k
  tag := (L.sig R).keyTyB

/-- No assumption of the query, no function or variable of it and none of the arguments `ws` mentions
the constants of `w`, and the constants of the steps of `r` are apart from them and from the set or the
map of `w`. -/
def collApart (r : TermSteps) (names : Std.HashSet native_String) (ws : List ArgWit) (w : CollWit) :
    Bool :=
  (w.consts (dataOf r)).all (fun p => !names.contains p.1 &&
    ((sigsR r).all fun g => !decide (nm g.name = p.1 ∧ (g.toDef (dataOf r)).ty = p.2)) &&
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).all fun q =>
      !decide (nm q.1 = p.1 ∧ trT (dataOf r) q.2 = p.2)) &&
    ws.all fun a => a.free (dataOf r) p.1 p.2) &&
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, S) => w.free s S
    | none => true

/-- Those of `es` that a model can take one after the other: each is of constants that nothing else
reads. -/
def takeColls (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String)
    (ws : List ArgWit) : List CollWit → List CollWit
  | [] => []
  | w :: es =>
    let es' := takeColls R r L names ws es
    if w.ok (dataOf r) (collKey R L) && collApart r names ws w &&
        es'.all fun w' => (w.consts (dataOf r)).all fun p => w'.free p.1 p.2
    then w :: es' else es'

theorem takeColls_spec {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String} {ws : List ArgWit} :
    ∀ {es : List CollWit},
    (∀ w ∈ takeColls R r L names ws es, w.ok (dataOf r) (collKey R L) = true ∧ collApart r names ws w = true) ∧
    (takeColls R r L names ws es).Pairwise (fun w w' =>
      (w.consts (dataOf r)).all (fun p => w'.free p.1 p.2) = true)
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩
  | w :: es => by
    obtain ⟨h1, h2⟩ := takeColls_spec (R := R) (r := r) (L := L) (names := names) (ws := ws) (es := es)
    simp only [takeColls]
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true (p := fun w' : CollWit => _)] at hc
      refine ⟨fun w' hw' => ?_, List.pairwise_cons.mpr ⟨hc.2, h2⟩⟩
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact hc.1
      · exact h1 w' hw'
    · exact ⟨h1, h2⟩

/-- `takeColls`, of the datatypes `D` of the query. -/
def takeCollsD (D : List Data) (R : InputRead) (r : TermSteps) (L : Link)
    (names : Std.HashSet native_String) (ws : List ArgWit) : List CollWit → List CollWit
  | [] => []
  | w :: es =>
    let es' := takeCollsD D R r L names ws es
    if w.ok D (collKey R L) && collApart r names ws w &&
        es'.all fun w' => (w.consts D).all fun p => w'.free p.1 p.2
    then w :: es' else es'

/-- `takeColls`, which reads the datatypes of the query once. -/
def takeCollsOnce (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String)
    (ws : List ArgWit) (es : List CollWit) : List CollWit :=
  takeCollsD (dataOf r) R r L names ws es

omit [ByResults] in
@[csimp] theorem takeColls_eq_once : @takeColls = @takeCollsOnce := by
  funext R r L names ws es
  induction es with
  | nil => rfl
  | cons w es ih =>
    simp only [takeCollsOnce, takeCollsD] at ih ⊢
    simp only [takeColls, ih]

/-- The constants that the script says members of the sets, or keys of the maps, that the typing symbols of
types of sets and of maps are called on, with the constants that may say that a map isn't of the type
(`choiceConsts`). -/
def collCands (r : TermSteps) (L : Link) : List CollWit :=
  let D := dataOf r
  let Sg := sigsR r
  let names := witNames r
  let ms := (scriptTerms r).filterMap fun
    | .set_member (.UConst n T) z => some (n, T, z, [])
    | .select z (.UConst n T) => some (n, T, z, choiceConsts r names (.select z (.UConst n T)))
    | _ => none
  if ms.isEmpty then [] else
  (symCalls r).flatMap fun
    | .Apply h z => L.tys.flatMap fun (g, k, T) =>
      match Sg.find? (fun s => s.name == g) with
      | some s => if h = .UConst (nm s.name) (s.toDef D).ty then
          match T, s.params.map Prod.snd with
          | .SetType U, [.SetType A] => ms.filterMap fun (n, S, z', _) =>
            if z' = z ∧ S = trT D A then some (.elem ⟨n, z, k, U, A⟩) else none
          | .MapType U W, [.MapType A B] => ms.flatMap fun (n, S, z', cs) =>
            if z' = z ∧ S = trT D A then cs.map fun c => .key ⟨c, n, z, k, U, W, A, B⟩ else []
          | _, _ => []
        else []
      | none => []
    | _ => []

/-- The witnesses that the model of the query takes, where the sets and the maps that the typing symbols
are called on aren't of their types. -/
def collsOf [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List CollWit :=
  takeColls R r L (witNames r) (witsOf R r L) (collCands r L)

theorem collsOf_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    collsOf { R with interps := is } r L = collsOf R r L := by
  have h : ∀ names ws es,
      takeColls { R with interps := is } r L names ws es = takeColls R r L names ws es := by
    intro names ws es
    induction es with
    | nil => rfl
    | cons w es ih => simp only [takeColls, ih]; rfl
  simp only [collsOf, witsOf_interps, h]

/-- What a model that takes the witnesses `es` says of them. -/
def CollsOk [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (es : List CollWit) (M : SmtModel) : Prop :=
  ∀ w ∈ es, CollOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w

/-- The constants of the steps keep the witnesses that a model takes. -/
theorem collsOk_keeps [Inox.Bridge.FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {names : Std.HashSet native_String} {ws : List ArgWit} {es : List CollWit} :
    ∀ st ∈ r.fresh, KeepsConst (CollsOk O R r L (takeColls R r L names ws es)) st.const := by
  intro st hst s T hc M v h w hw
  have ha := (takeColls_spec.1 w hw).2
  simp only [collApart, Bool.and_eq_true] at ha
  have := List.all_eq_true.mp ha.2 st hst
  simp only [hc, asConst] at this
  exact CollOk.keeps this M v (h w hw)

/-- **A model of the query takes the witnesses** where the sets and the maps of `es` aren't of their types:
from a model that agrees with the graph of the link, satisfies the query, takes the arguments `ws` and
reads the symbols of `silents` as `Silent` says, one that does too and takes them. -/
theorem colls_model [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} (hD : DataOk (dataOf r))
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) {env : Env} {P : Program}
    {ws : List ArgWit} {es : List CollWit}
    {M : SmtModel} (hM : Agrees G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hws : WitsOk O R r L ws M) (hsat : Satisfies M r.base)
    {Kp : SmtModel → Prop}
    (hKp : ∀ s T, (∀ s' ∈ sigsR r, ¬(nm s'.name = s ∧ (s'.toDef (dataOf r)).ty = T)) → Keeps Kp s T) (hKM : Kp M)
    (hQ : Silent (silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M) :
    ∃ M', Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M' ∧ Kp M' ∧
      WitsOk O R r L ws M' ∧ CollsOk O R r L (takeColls R r L (witNames r) ws es) M' ∧
      Satisfies M' r.base ∧ Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M' := by
  obtain ⟨h1, h2⟩ := takeColls_spec (R := R) (r := r) (L := L) (names := witNames r) (ws := ws) (es := es)
  have hkey : KeyOk O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (collKey R L) :=
    linkBuild_key (r := r) (V := linkVals R r L []) hO hTW codesT_plain hK
  obtain ⟨M', ⟨h3, h4, h7, h8, h9⟩, h5, h6⟩ := choose_colls hO hTW codesT_plain hD hkey
    (CT := linkCT O (linkCd O R.program) R L)
    (Good := fun M => Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M ∧
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) ∧
      Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M ∧ WitsOk O R r L ws M ∧ Kp M)
    (fun w hw => (h1 w hw).1) h2
    (fun w hw p hp M v ⟨hA, hb, hq, hwt, hkm⟩ => by
      obtain ⟨hok, ha⟩ := h1 w hw
      simp only [collApart, Bool.and_eq_true] at ha
      have hp' := List.all_eq_true.mp ha.1 p hp
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp'
      obtain ⟨⟨⟨hn, hs⟩, hvr⟩, hwf⟩ := hp'
      have hu : Unreserved p.1 := CollWit.unreserved hok p hp
      have hno : ¬ (witNames r).contains p.1 = true := by rw [hn]; decide
      rw [mem_witNames, not_or] at hno
      refine ⟨agrees_keeps hs hvr M v hA, fun a haB => ?_, hq.set silents_ok hu
        (fun o ho => hno.2 ⟨((p.1, p.2), o), mem_silents ho, rfl⟩) hvr v, fun a haw =>
        WitOk.keeps (hwf a haw) M v (hwt a haw), hKp _ _ hs M v hkm⟩
      rw [eval_setConst hu M v _ (by
        cases hm : mentions p.1 p.2 (__eo_to_smt a) with
        | false => rfl
        | true =>
          have := namesCover_base r.base a haB _ _ hm
          exact absurd this hno.1)]
      exact hb a haB) hsat.1 ⟨hM, hsat.2, hQ, hws, hKM⟩
  exact ⟨M', h3, h9, h8, h6, ⟨h5, h4⟩, h7⟩

end Inox.Certify
