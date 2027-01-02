/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamPairs
public import Inox.Certify.QuotLams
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
import all Inox.FEval

@[expose] public section

/-!
# Lambdas next to quotients that are equal where what they capture is

The query names the lambdas of an input with quotients by constants (`Link.lc`), and those of the bodies of
functions by calls of the functions that lift them (`Link.lf`). `quotLamEqX` states that two of these are
equal where the terms of the variables that they capture are, if their lambdas are the same up to the names of
the variables (`quotRefPairs`). Values of a quotient that are equal may have other representations in the
input, so equal terms needn't stand for equal values of the captured variables. But the query gives a lambda the
code of its closure in any values that are lowered to those that it captures (`QRef.At`), so both lambdas have
the code of their closures in the same values, which are then equivalent (`quotLamEqX_hold`).
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered
open Inox.Rules (LamName LamsEq lamEqClauses lamEqClauses_hold)
open Inox.Quotient (mapBind)

/-- A lambda that the query names next to quotients: the constant or the function `c` of the link, which
the dispatcher `g` applies, with the parameters and the body of the lambda, and what it captures. -/
structure QRef where
  c : Id
  ps : List Param
  b : Expr
  g : Id
  caps : List LiftCap

/-- The lambda of the constant `c` of `Link.lc`, which captures variables of types whose values the values of
Logos tell apart. -/
def quotVarRef (r : TermSteps) (L : Link) (c : Id) : Option (LamName QRef) :=
  match L.lc.lookup c, (queryVars r).lookup c with
  | some (ps, b, g), some .IntegerType =>
    let caps := (lamCaps L c).map fun p =>
      let T := ((queryVars r).lookup p.2).getD .IntegerType
      LiftCap.mk p.1 p.2 T (.UConst (nm p.2) (trT (dataOf r) T))
    if (lamCaps L c).all (fun p => ((queryVars r).lookup p.2).any (plainQField (plainDatas (dataOf r)))) &&
        decide (caps.map LiftCap.src).Nodup then
      some ⟨.Boolean true, .UConst (nm c) (trT (dataOf r) .IntegerType), c, ps, b, g, caps⟩
    else none
  | _, _ => none

/-- The lambda that the call of a function of `Link.lf` lifts, where the link lifts no let with it. -/
def quotCallRef (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (l : LiftLam) : Option (LamName QRef) :=
  match L.lf.lookup l.sig.name with
  | some (ps, b, g) =>
    if (L.ld.lookup l.sig.name).isNone && decide ((lamCaps L l.sig.name).map Prod.fst = l.caps.map LiftCap.src) &&
        decide (l.caps.map LiftCap.src).Nodup &&
        l.caps.all (fun p => capValB (dataOf r) (queryVars r) p.ty p.tm ||
          quotCapB R r L es l.defs 1000 ((L.sig R).lamKind l.sig.name p.src) p.ty p.tm) &&
        (sigsR r).any (fun s => decide (s.name = l.sig.name) &&
          decide ((s.toDef (dataOf r)).ty = (l.sig.toDef (dataOf r)).ty) &&
          !s.prop && tysBeq (s.params.map Prod.snd) (l.caps.map LiftCap.ty)) then
      some ⟨(l.code (dataOf r) []).guard, (l.code (dataOf r) []).code, l.sig.name, ps, b, g, l.caps⟩
    else none
  | none => none

/-- The names of the lambdas in the query of an input with quotients. -/
def quotLamNames (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (LamName QRef) :=
  (L.lc.map Prod.fst).eraseDups.filterMap (quotVarRef r L) ++
    ((liftLams r (sigsR r) L).map fun l => { l with place := [] }).filterMap (quotCallRef R r L es)

/-- The terms of the captured variables `x` of `s1` and `y` of `s2`, if they are of one kind and one type. -/
def quotCapPair (R : InputRead) (L : Link) (s1 s2 : QRef) : IdPair → Option (SmtTerm × SmtTerm)
  | .IdPair x y => match s1.caps.find? (·.src == x), s2.caps.find? (·.src == y) with
    | some p1, some p2 =>
      if ((L.sig R).lamKind s1.c x).eqB ((L.sig R).lamKind s2.c y) && tyBeq p1.ty p2.ty then some (p1.tm, p2.tm)
      else none
    | _, _ => none

/-- The pairs of terms whose equalities make the lambdas `s1` and `s2` equal, if they are the same up to the names of the
variables, and every variable that they capture is one of a pair. -/
def quotRefPairs (R : InputRead) (L : Link) (s1 s2 : QRef) : List (List (SmtTerm × SmtTerm)) :=
  if s1.g == s2.g && !L.jfTy (erase (L.dTy R s1.g)) then
    match lamPairsOf (.Lambda s1.ps s1.b) (.Lambda s2.ps s2.b) with
    | some xs => if xs.all (fun p => (quotCapPair R L s1 s2 p).isSome) &&
        s1.caps.all (fun c => xs.any fun | .IdPair x _ => x == c.src) &&
        s2.caps.all (fun c => xs.any fun | .IdPair _ y => y == c.src) then
        [xs.filterMap (quotCapPair R L s1 s2)] else []
    | none => []
  else []

/-- The equalities of the lambdas of `quotLamNames` that the equalities of what they capture imply. -/
def quotLamEqX (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List SmtTerm :=
  (lamEqClauses (quotLamNames R r L es) (quotRefPairs R L)).eraseDups

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The value `v` of the type `T`, of the value `s` of Logos, is what the value `w` of the kind `k` is lowered to. -/
def LowAt (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (F : Value → Prop)
    (k : LK) (T : Ty) (s : SmtValue) (w v : Value) : Prop :=
  HasV (dataOf r) v T ∧ trV (dataOf r) v = s ∧ Has (L.sig R).kinds (quotVals E O R L es F) k w ∧
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k w v (linkCT O (linkCd O R.program) R L)

/-- The term `u` has the code that the dispatcher of the lambda `s` takes for its closure, in any values of the
input that are lowered to those of the terms of what it captures, and it has the value `-1` where there are none. -/
def QRef.At (s : QRef) (E : Bool → Id → Bool) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (es : List Id)
    (F : Value → Prop) (M : SmtModel) (u : SmtTerm) : Prop :=
  (s.caps.map LiftCap.src).Nodup ∧ (∀ p ∈ s.caps, ∀ r, __smtx_model_eval M p.tm ≠ .RegLan r) ∧ ∃ j, __smtx_model_eval M u = .Numeral j ∧
    (∀ w v : LiftCap → Value, (∀ p ∈ s.caps, LowAt E O R r L es F ((L.sig R).lamKind s.c p.src) p.ty
        (__smtx_model_eval M p.tm) (w p) (v p)) →
      TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) s.g j (lamClo s.ps s.b []
          ((Inox.Classes.zipBind (s.caps.map LiftCap.src) (s.caps.map w)).map (mapBind (linkCap E O R F))))) ∧
    ((¬ ∃ w v : LiftCap → Value, ∀ p ∈ s.caps, LowAt E O R r L es F ((L.sig R).lamKind s.c p.src) p.ty
        (__smtx_model_eval M p.tm) (w p) (v p)) → j = -1)

omit [FunTyping] in
/-- Two codes that a dispatcher takes for function values of one class are the same. -/
theorem takesCode_same {E : Bool → Id → Bool} {es : List Id} {F : Value → Prop} {g : Id} {j1 j2 : Int} {w1 w2 : Value}
    (hq : L.jfTy (erase (L.dTy R g)) = false)
    (h1 : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j1 w1)
    (h2 : TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j2 w2) (hev : Inox.Equivalent.EV w1 w2) : j1 = j2 := by
  have key : ∀ {j w}, TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) g j w → SelfT O R.program (erase (L.dTy R g)) w ∧
        chainCodeT O R.program (erase (L.dTy R g)) w = j := by
    intro j w ⟨hv, B, hB, hw⟩
    obtain ⟨T, hT, hf, -, hper⟩ := hv.1
    have hd : L.dTy R g = T := by simp only [Link.dTy, hT, Option.getD_some]
    refine ⟨hd ▸ CVal.selfT ⟨hf.2, hper⟩, ?_⟩
    simp only [codesAt] at hB
    obtain ⟨B', -, rfl⟩ := Option.map_eq_some_iff.mp hB
    have hct := hw.2
    simp only [linkCT, decide_eq_true_eq, hq, Bool.false_eq_true, false_and, or_false] at hct
    obtain ⟨T', he, hc⟩ := hct
    rw [← he]; exact hc
  obtain ⟨s1, c1⟩ := key h1
  obtain ⟨s2, c2⟩ := key h2
  rw [← c1, ← c2]
  exact chainCodeT_eq (.step ⟨s1, s2, .inr hev⟩)

/-- **Lambdas of `quotRefPairs` whose terms are equal have one code.** -/
theorem quotRefPairs_eq {E : Bool → Id → Bool} {es : List Id} {F : Value → Prop} {M : SmtModel} {s1 s2 : QRef}
    {u1 u2 : SmtTerm} (h1 : s1.At E O R r L es F M u1) (h2 : s2.At E O R r L es F M u2)
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ quotRefPairs R L s1 s2)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  unfold quotRefPairs at hts
  split at hts
  swap
  · cases hts
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨hg, hq⟩ := hc
  split at hts
  swap
  · cases hts
  next xs hxs =>
  split at hts
  swap
  · cases hts
  next hp =>
  cases List.mem_singleton.mp hts
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hp
  obtain ⟨⟨hp, ha1⟩, ha2⟩ := hp
  obtain ⟨hn1, -, j1, he1, hl1, hd1⟩ := h1
  obtain ⟨hn2, hv2, j2, he2, hl2, hd2⟩ := h2
  have pair : ∀ x y, IdPair.IdPair x y ∈ xs → ∃ p1 ∈ s1.caps, ∃ p2 ∈ s2.caps, p1.src = x ∧ p2.src = y ∧
      (L.sig R).lamKind s1.c p1.src = (L.sig R).lamKind s2.c p2.src ∧ p1.ty = p2.ty ∧
      __smtx_model_eval M p1.tm = __smtx_model_eval M p2.tm := by
    intro x y hm
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp (hp _ hm)
    have htt := ht t (List.mem_filterMap.mpr ⟨_, hm, h⟩)
    simp only [quotCapPair] at h
    split at h
    swap
    · cases h
    next p1 p2 hf1 hf2 =>
    split at h
    swap
    · cases h
    next hc =>
    cases h
    simp only [Bool.and_eq_true] at hc
    have m1 := List.mem_of_find?_eq_some hf1
    have m2 := List.mem_of_find?_eq_some hf2
    have e1 : p1.src = x := by simpa using List.find?_some hf1
    have e2 : p2.src = y := by simpa using List.find?_some hf2
    exact ⟨p1, m1, p2, m2, e1, e2, by rw [e1, e2]; exact LK.eqB_eq _ _ hc.1, tyBeq_eq _ _ hc.2, htt (hv2 p2 m2)⟩
  have p1' : ∀ p1 ∈ s1.caps, ∃ p2 ∈ s2.caps, IdPair.IdPair p1.src p2.src ∈ xs ∧
      (L.sig R).lamKind s1.c p1.src = (L.sig R).lamKind s2.c p2.src ∧ p1.ty = p2.ty ∧
      __smtx_model_eval M p1.tm = __smtx_model_eval M p2.tm := by
    intro p1 m1
    obtain ⟨⟨x, y⟩, hm, hx⟩ := ha1 p1 m1
    have hx : x = p1.src := by simpa using hx
    obtain ⟨p, mp, p2, m2, e1, e2, h⟩ := pair x y hm
    obtain rfl := List.inj_on_of_nodup_map hn1 mp m1 (e1.trans hx)
    exact ⟨p2, m2, by rw [e1, e2]; exact hm, h⟩
  have p2' : ∀ p2 ∈ s2.caps, ∃ p1 ∈ s1.caps, IdPair.IdPair p1.src p2.src ∈ xs ∧
      (L.sig R).lamKind s1.c p1.src = (L.sig R).lamKind s2.c p2.src ∧ p1.ty = p2.ty ∧
      __smtx_model_eval M p1.tm = __smtx_model_eval M p2.tm := by
    intro p2 m2
    obtain ⟨⟨x, y⟩, hm, hy⟩ := ha2 p2 m2
    have hy : y = p2.src := by simpa using hy
    obtain ⟨p1, m1, p, mp, e1, e2, h⟩ := pair x y hm
    obtain rfl := List.inj_on_of_nodup_map hn2 mp m2 (e2.trans hy)
    exact ⟨p1, m1, by rw [e1, e2]; exact hm, h⟩
  have : Nonempty Value := ⟨.UnitV⟩
  rw [he1, he2]
  congr 1
  by_cases hlow : ∀ p ∈ s1.caps, ∃ wv : Value × Value, LowAt E O R r L es F ((L.sig R).lamKind s1.c p.src) p.ty
      (__smtx_model_eval M p.tm) wv.1 wv.2
  · -- the values of the input are chosen by the kind, the type and the value of the query
    let ch : LK → Ty → SmtValue → Value × Value := fun k T s =>
      Classical.epsilon fun wv : Value × Value => LowAt E O R r L es F k T s wv.1 wv.2
    have h1 := hl1 (fun p => (ch ((L.sig R).lamKind s1.c p.src) p.ty (__smtx_model_eval M p.tm)).1)
      (fun p => (ch ((L.sig R).lamKind s1.c p.src) p.ty (__smtx_model_eval M p.tm)).2)
      fun p hp => Classical.epsilon_spec (hlow p hp)
    have h2 := hl2 (fun p => (ch ((L.sig R).lamKind s2.c p.src) p.ty (__smtx_model_eval M p.tm)).1)
      (fun p => (ch ((L.sig R).lamKind s2.c p.src) p.ty (__smtx_model_eval M p.tm)).2)
      fun p hp => by
        obtain ⟨p1, m1, -, hk, hT, he⟩ := p2' p hp
        have := hlow p1 m1
        rw [hk, hT, he] at this
        exact Classical.epsilon_spec this
    refine takesCode_same hq h1 (hg ▸ h2) ?_
    refine clo_ev_pairs (lamPairsOf_eq hxs) fun x y hm => ?_
    obtain ⟨q1, m1, q2, m2, rfl, rfl, hk, hT, he⟩ := pair x y hm
    have hfree := Inox.Equivalent.fr_expr (lamPairsOf_eq hxs) hm
    have look : ∀ {s : QRef} {w : LiftCap → Value}, (s.caps.map LiftCap.src).Nodup → ∀ p ∈ s.caps,
        occurs_free p.src (.Lambda s.ps s.b) = true →
        lookup_var (sort_bindings (trim_vars (.Lambda s.ps s.b) [] ((Inox.Classes.zipBind (s.caps.map LiftCap.src)
          (s.caps.map w)).map (mapBind (linkCap E O R F))))) p.src = .Ok (linkCap E O R F (w p)) := by
      intro s w hn p hp hoc
      obtain ⟨v, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind LiftCap.src hn
        (Inox.Joined.forall₂_of_map (P := fun a v => v = w a) w s.caps fun _ _ => rfl)) p hp
      refine (Inox.Canon.lookup_sort_trim hoc _).trans ?_
      rw [Inox.Quotient.lookup_mapBind, h1]
    rw [look hn1 q1 m1 hfree.1, look hn2 q2 m2 hfree.2, hk, hT, he]
    exact Inox.Equivalent.eqv_refl _
  · rw [hd1 fun ⟨w, v, h⟩ => hlow fun p hp => ⟨(w p, v p), h p hp⟩, hd2 fun ⟨w, v, h⟩ => hlow fun p hp => by
      obtain ⟨p2, m2, -, hk, hT, he⟩ := p1' p hp
      exact ⟨(w p2, v p2), by rw [hk, hT, he]; exact h p2 m2⟩]

omit [FunTyping] [ByResults] in
/-- The datatypes of `plainDatas` are ones that `plainData` holds of. -/
theorem plainDataOf_all {D : List Data} : ∀ {n : Nat} {S : List Id}, S.length < n →
    (plainDataOf D n S).all (plainData D (plainDataOf D n S)) = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, S, h => by
    unfold plainDataOf
    dsimp only
    split
    · next he => exact List.all_eq_true.mpr (List.length_filter_eq_length_iff.mp (by simpa using he))
    · next he =>
      refine plainDataOf_all ?_
      have h1 := List.length_filter_le (plainData D S) S
      have h2 : (S.filter (plainData D S)).length ≠ S.length := by simpa using he
      omega

/-- What `QRef.At` says of the lambda of a constant of `Link.lc`. -/
theorem quotVarRef_at {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hsrc : sourceCheck r = true) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {c : Id} {n : LamName QRef}
    (h : quotVarRef r L c = some n) : n.ref.At E O R r L es F M n.code := by
  have hD : DataOk (dataOf r) := by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact dataOk_of_check hsrc.1.1.1.1
  unfold quotVarRef at h
  split at h
  swap
  · cases h
  next ps b g hlc hc =>
  dsimp only at h
  split at h
  swap
  · cases h
  next hk =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  obtain ⟨hp, hn⟩ := hk
  obtain ⟨bs, bs1, hb1, -, -, hlam⟩ := H.vars
  cases hb1.symm.trans hbs
  obtain ⟨-, hld, -, -, j, hcj, -, ws, hws1, hws2, hgg⟩ := hlam.1 c ps b g hlc
  obtain ⟨gg, hg, hL⟩ := H.lifts c ps b g (by rw [hlc]; rfl)
  have hgw := hgg gg hg
  have hcap : ∀ p ∈ lamCaps L c, ∃ T v, (queryVars r).lookup p.2 = some T ∧ plainQField (plainDatas (dataOf r)) T = true ∧
      lookup_var bs' p.2 = .Ok v ∧ HasV (dataOf r) v T ∧
      __smtx_model_eval M (.UConst (nm p.2) (trT (dataOf r) T)) = trV (dataOf r) v := by
    intro p hm
    have h := hp p hm
    cases hT : (queryVars r).lookup p.2 with
    | none => rw [hT] at h; cases h
    | some T =>
    rw [hT] at h
    have hpT : plainQField (plainDatas (dataOf r)) T = true := h
    obtain ⟨v, hv⟩ := Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hT))
    exact ⟨T, v, rfl, hpT, hv, hEnv _ _ hT v hv, hV _ _ hT v hv⟩
  refine ⟨hn, fun p hm => ?_, j, hV c _ hc _ hcj, fun w v hwv => ?_, fun hno => (hno ?_).elim⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨T, v, hT, -, -, -, he⟩ := hcap q hq
    simp only [hT, Option.getD_some]
    rw [he]
    exact fun r => trV_ne_regLanV _ v r
  · have hwsv : ws = (lamCaps L c).map fun p => v ⟨p.1, p.2, ((queryVars r).lookup p.2).getD .IntegerType,
        .UConst (nm p.2) (trT (dataOf r) (((queryVars r).lookup p.2).getD .IntegerType))⟩ := by
      have : ∀ {l : List (Id × Id)} {ws : List Value}, (∀ p ∈ l, p ∈ lamCaps L c) →
          List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') l ws →
          ws = l.map fun p => v ⟨p.1, p.2, ((queryVars r).lookup p.2).getD .IntegerType,
            .UConst (nm p.2) (trT (dataOf r) (((queryVars r).lookup p.2).getD .IntegerType))⟩ := by
        intro l ws hl h
        induction h with
        | nil => rfl
        | @cons p x l ws hx _ ih =>
          rw [List.map_cons, ← ih fun p hp => hl p (.tail _ hp)]
          congr 1
          obtain ⟨T, x', hT, hpT, hx', hxT, he⟩ := hcap p (hl p (.head _))
          cases hx.symm.trans hx'
          obtain ⟨h1, h2, -⟩ := hwv _ (List.mem_map_of_mem (hl p (.head _)))
          simp only [hT, Option.getD_some] at h1 h2 ⊢
          exact trV_inj_plain hD (plainDataOf_all (by simp)) _ _ T hpT hxT h1 (by rw [h2, he])
      exact this (fun _ h => h) hws1
    obtain ⟨-, -, j', hj', ht⟩ := hL ws _ (by
      rw [hwsv]
      refine Inox.Joined.forall₂_of_map _ _ fun p hm => ?_
      obtain ⟨x, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind LiftCap.src hn
        (Inox.Joined.forall₂_of_map (P := fun a v => v = w a) w _ fun _ _ => rfl)) _ (List.mem_map_of_mem hm)
      obtain ⟨-, -, h3, h4⟩ := hwv _ (List.mem_map_of_mem hm)
      exact ⟨_, h1, h3, h4⟩)
    cases hgw.symm.trans hj'
    rw [hld, Option.getD_none, letsFn_nil hO] at ht
    exact ht
  · have hex : ∀ p ∈ lamCaps L c, ∃ w v, lookup_var bs' p.2 = .Ok v ∧
        LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
          (quotVals E O R L es F) c p.1 w v := by
      have : ∀ {l : List (Id × Id)} {ws : List Value}, List.Forall₂ (fun p w' => lookup_var bs' p.2 = .Ok w') l ws →
          List.Forall₂ (fun p w' => ∃ w, lookup_var bs p.1 = .Ok w ∧
            LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
              (quotVals E O R L es F) c p.1 w w') l ws → ∀ p ∈ l, ∃ w v, lookup_var bs' p.2 = .Ok v ∧
            LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (linkCodes E O R.program (linkCd O R.program))
              (quotVals E O R L es F) c p.1 w v := by
        intro l ws h1 h2 p hp
        induction h1 with
        | nil => cases hp
        | cons hx _ ih =>
          cases h2 with
          | cons hy h2 =>
            rcases List.mem_cons.mp hp with rfl | hp
            · obtain ⟨w, -, h⟩ := hy; exact ⟨w, _, hx, h⟩
            · exact ih h2 hp
      exact this hws1 hws2
    have : Nonempty Value := ⟨.UnitV⟩
    choose! w v hv hlow using hex
    refine ⟨fun p => w (p.src, p.id), fun p => v (p.src, p.id), fun p hm => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨T, x, hT, -, hx, hxT, he⟩ := hcap q hq
    cases hx.symm.trans (hv q hq)
    simp only [hT, Option.getD_some]
    exact ⟨hxT, he.symm, (hlow q hq).1, (hlow q hq).2⟩

/-- What `QRef.At` says of the lambda of a call of a function of `Link.lf`. -/
theorem quotCallRef_at {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {l : LiftLam} {n : LamName QRef}
    (h : quotCallRef R r L es l = some n) (hg : __smtx_model_eval M n.guard = .Boolean true) :
    n.ref.At E O R r L es F M n.code := by
  have hD : dataCheck (dataOf r) = true := by
    simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1
  unfold quotCallRef at h
  split at h
  swap
  · cases h
  next ps b g hlf =>
  split at h
  swap
  · cases h
  next hk =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hk
  obtain ⟨⟨⟨⟨hld, hla⟩, hns⟩, hcaps⟩, s, hs, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩ := hk
  have hst := tysBeq_eq _ _ hst
  have : Nonempty Value := ⟨.UnitV⟩
  have hval : ∀ p ∈ l.caps, ∃ v, HasV (dataOf r) v p.ty ∧ __smtx_model_eval M p.tm = trV (dataOf r) v := by
    intro p hp
    rcases Bool.or_eq_true_iff.mp (hcaps p hp) with h | h
    · exact capVal_spec hty hD hw hEnv hV (fun x T hx =>
        Inox.Joined.bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hx))) h
    · obtain ⟨v, -, h1, h2, -⟩ := quotCap_spec H hO hTW hqt hty hD hbs hEnv hw hcalls hV (guard_defs hg).1 h
      exact ⟨v, h1, h2⟩
  choose! f0 hf0 hfe0 using hval
  -- the code in any values that are lowered to those of the terms
  have live : ∀ w v : LiftCap → Value, (∀ p ∈ l.caps, LowAt E O R r L es F ((L.sig R).lamKind l.sig.name p.src) p.ty
      (__smtx_model_eval M p.tm) (w p) (v p)) → ∃ j, __smtx_model_eval M (l.code (dataOf r) []).code = .Numeral j ∧
      TakesCode (linkCT O (linkCd O R.program) R L) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) g j (lamClo ps b []
          ((Inox.Classes.zipBind (l.caps.map LiftCap.src) (l.caps.map w)).map (mapBind (linkCap E O R F)))) := by
    intro w v hwv
    obtain ⟨-, -, -, j, hj, hcode, -, -⟩ := quotCall_spec H.toQuotBase hcalls hs hsp (hsn ▸ hlf) (hsn ▸ hla) hst hns
      (f := v) (wf := w) (tm := LiftCap.tm) (fun p hp => (hwv p hp).1) (fun p hp => (hwv p hp).2.1.symm)
      fun p hp => hsn ▸ ⟨(hwv p hp).2.2.1, (hwv p hp).2.2.2⟩
    rw [hsd, hsn] at hcode
    rw [hsn, hld, Option.getD_none, letsFn_nil hO] at hj
    exact ⟨j, hcode, hj⟩
  refine ⟨hns, fun p hp r => by rw [hfe0 p hp]; exact trV_ne_regLanV _ _ r, ?_⟩
  by_cases hlow : ∃ w v : LiftCap → Value, ∀ p ∈ l.caps, LowAt E O R r L es F ((L.sig R).lamKind l.sig.name p.src) p.ty
      (__smtx_model_eval M p.tm) (w p) (v p)
  · obtain ⟨w, v, hwv⟩ := id hlow
    obtain ⟨j, hj, -⟩ := live w v hwv
    refine ⟨j, hj, fun w v hwv => ?_, fun h => (h hlow).elim⟩
    obtain ⟨j', hj', h⟩ := live w v hwv
    cases hj.symm.trans hj'
    exact h
  · have hcode := quotCall_dead H.toQuotBase hS hcalls hs hsp (hsn ▸ hlf) (hsn ▸ hla) hst hns hf0 hfe0
      fun ⟨f', wf, h⟩ => hlow ⟨wf, f', fun p hp => ⟨(h p hp).1, (h p hp).2.1.trans (hfe0 p hp).symm,
        hsn ▸ (h p hp).2.2.1, hsn ▸ (h p hp).2.2.2⟩⟩
    rw [hsd, hsn] at hcode
    exact ⟨-1, hcode, fun w v h => (hlow ⟨w, v, h⟩).elim, fun _ => rfl⟩

/-- **The clauses of `quotLamEqX` hold** in the models of the query of an input with quotients that have the values of
its variables. -/
theorem quotLamEqX_hold {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hqt : quotTypesCheck R L es = true) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) :
    ∀ c ∈ quotLamEqX R r L es, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  have hat : ∀ n ∈ quotLamNames R r L es, __smtx_model_eval M n.guard = .Boolean true →
      n.ref.At E O R r L es F M n.code := by
    intro n hn hg
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨c, -, hn⟩ := List.mem_filterMap.mp hn
      exact quotVarRef_at H hO hsrc hbs hEnv hV hn
    · obtain ⟨l, -, hn⟩ := List.mem_filterMap.mp hn
      exact quotCallRef_at H hO hTW hqt hty hsrc hS hbs hEnv hw hcalls hV hn hg
  exact lamEqClauses_hold hty hw (fun n1 h1 n2 h2 g1 g2 ts hts ht =>
    quotRefPairs_eq (hat n1 h1 g1) (hat n2 h2 g2) hts ht) c (List.mem_eraseDups.mp hc)

end

end Inox.Certify
