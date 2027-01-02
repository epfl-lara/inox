/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Joined.BodyVal
public import Inox.Joined.Bounds
public import Inox.Joined.MemberLaws
public import Inox.Rules.RefFacts
public import Inox.TypedTerms.Values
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
# Functions that recurse on parts of an argument

A function whose recursive calls are each at a field of a datatype value that one of its arguments
holds, at any depth, has a value at all arguments: datatype values are finite. So does one whose recursive calls are at
smaller integers where the parameter is positive. `structAt` checks this of
the body of a function: that the conditions under which it may have no value (`defCondsOf`) are
contradictory, given that the recursive calls at smaller arguments, and all calls of the functions
that are known to be total, have values, and that each datatype value is of one of its constructors
(`exhaustClauses`), with what the comparisons of the parameter with numerals say of each other (`boundClauses`). Such a
value is that of the body of the function, and what the
type of the result says of it holds (`callFacts`), so that a refinement of the result may be proved by
the same induction, as may one that reads the elements of a set that the body builds
(`memClauses`). `structFns` finds the functions of the query that it accepts,
those that others call first, and `structCalls` are their calls.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (FnDef DefOk guardOf guardOf_sound defCondsOf called_of_defCondsOf at_params RespOk)

/-- The conditions under which the value of the term may not be a part of that of `x`: a field of a
datatype value or a component of a tuple that it holds, at any depth. -/
def partC (c : ValSig) (x : SmtTerm) : SmtTerm → Option (List SmtTerm)
  | .Apply (.DtSel s dd i j) a =>
    ((c.data.find? fun d => decide (nm d.name = s ∧ d.decl = dd)).bind fun d =>
      (d.ctors[i]?).bind fun k => (k.2[j]?).map Prod.snd).bind fun T =>
        (valSel c c.vals T s dd i j a).bind fun L =>
          if a = x then some L else (partC c x a).map (L ++ ·)
  | _ => none

/-- The conditions under which the value of the term may not be a smaller integer than that of `x`, or that of `x` may not
be positive. -/
def lessC (x : SmtTerm) : SmtTerm → Option (List SmtTerm)
  | .neg y (.Numeral c) =>
    if y = x ∧ 0 < c ∧ __smtx_typeof x = .Int then some [.leq x (.Numeral 0)] else none
  | _ => none

/-- The conditions under which the value of the term may not be smaller than that of `x`: a smaller integer, for `i`
(`lessC`), or a part (`partC`). -/
def smallC (i : Bool) (c : ValSig) (x z : SmtTerm) : Option (List SmtTerm) :=
  if i then lessC x z else partC c x z

/-- What recursion on an argument decreases: the integer that it is, for `i`, or its size. -/
noncomputable def rankS (i : Bool) (v : SmtValue) : Nat :=
  if i then match v with
    | .Numeral n => n.toNat
    | _ => 0
  else sizeOf v

/-- The function of the query that `c` calls, to all its arguments. -/
def sigCall (D : List Data) (S : List Sig) (c : SmtTerm) : Option Sig :=
  S.find? fun s => decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c))

/-- The constants of the parameters of the function `s`. -/
def paramConsts (D : List Data) (s : Sig) : List SmtTerm :=
  (ptys D s.params).map fun q => .UConst q.1 q.2

/-- The calls among `C`, in the body of the function `s`, of the functions `T`, which are total, and
those of `s` itself where the argument of index `k` is smaller than the parameter of index `k` (`smallC`), each with a
guard where its arguments have values, given that the calls of `J` have some where their guards
hold. -/
def recCalls (D : List Data) (S : List Sig) (T : List Id) (s : Sig) (k : Nat) (i : Bool)
    (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let V := queryVals D S (fun _ => none) s.params J
  C.filterMap fun c => (sigCall D S c).bind fun s' =>
    (valArgs V.vals (s'.params.map Prod.snd) (smtArgs c)).bind fun A =>
      if T.contains s'.name then some (guardOf A, c)
      else if s'.name == s.name then
        ((paramConsts D s)[k]?).bind fun x => ((smtArgs c)[k]?).bind fun a =>
          (smallC i V x a).map fun B => (guardOf (A ++ B), c)
      else none

/-- `recCalls` with the calls that it finds before, `n` times over. -/
def recIter (D : List Data) (S : List Sig) (T : List Id) (s : Sig) (k : Nat) (i : Bool) (C : List SmtTerm) :
    Nat → List (SmtTerm × SmtTerm)
  | 0 => []
  | n + 1 =>
    let J := recIter D S T s k i C n
    J ++ (recCalls D S T s k i J C).filter fun q => !J.contains q

/-- What holds of the call `q.2` where its guard `q.1` does, as it has a value then: that of the body of
the function, one of those of `es`, where `eqs` asks for it, and the refinements of its result.
Nothing of the calls that the graph may answer (`Equation.answered`). -/
def callFacts (D : List Data) (S : List Sig) (es : List FnDef) (eqs : Bool) (q : SmtTerm × SmtTerm) :
    List SmtTerm :=
  match es.find? fun e => decide (q.2 = spine (.UConst (nm e.sig.name) (e.sig.toDef D).ty)
      (smtArgs q.2)) with
  | some e =>
    let s := e.sig
    let us := smtArgs q.2
    if !e.answered && !s.app && paramsB (ptys D s.params) us then
      let R : List SmtTerm := e.refs.filterMap fun (y, p) =>
        let Γ := resultFirst s y
        if !Inox.FMono.propForm p && S.all (fun s' => y != s'.name) &&
            paramsB (ptys D Γ) (q.2 :: us) && decide (infer D S Γ p = some .bool) then
          some (.imp q.1 (substSmt (bindParams (ptys D Γ) (q.2 :: us)) (tr D S Γ p)))
        else none
      let E : List SmtTerm := if eqs then [.imp q.1 (.eq q.2 (substSmt
        (bindParams (ptys D s.params) us) (tr D S s.params e.body)))] else []
      (E ++ R).filter fun t => decide (__smtx_typeof t = .Bool)
    else []
  | none => []

/-- Which elements the sets of the terms `ts` have, where the terms, or the bodies of the calls that the
facts `F` equate them with, build them. -/
def memClauses (F ts : List SmtTerm) : List SmtTerm :=
  ts.flatMap fun t => match t with
    | .set_member x A =>
      let T := __smtx_typeof x
      if decide (T ≠ .None) && decide (T ≠ .RegLan) && decide (__smtx_typeof A = .Set T) then
        .eq t (memT x A) :: F.filterMap fun
          | .imp g (.eq c b) =>
            if c = A && decide (__smtx_typeof b = .Set T) && decide (__smtx_typeof g = .Bool) then
              some (.imp g (.eq t (memT x b))) else none
          | _ => none
      else []
    | _ => []

/-- The term `g` is true in no model of the clauses `C`. -/
def neverB (C : List SmtTerm) (g : SmtTerm) : Bool :=
  entailedBy [] C [] (.not g) || entailedBy [] (g :: C) [] (.Boolean false)

/-- The applications among which `structAt` looks for calls of the function `e`: those of its body, of the refinements of its
result, and of the conditions under which the body may have no value, as those of what it assumes. -/
def structTerms (D : List Data) (S : List Sig) (Rs : List Id) (e : FnDef) : List SmtTerm :=
  let s := e.sig
  let xs := paramConsts D s
  (appTerms (tr D S s.params e.body) ++ (e.refs.flatMap fun (y, p) =>
    (appTerms (tr D S (resultFirst s y) p)).map
      (substSmt (bindParams (ptys D (resultFirst s y)) (tr D S s.params e.body :: xs)))) ++
    (defCondsOf D S [] Rs e xs).flatMap appTerms).eraseDups

/-- The function `e`, one of those of `es`, has a value at all arguments, by
recursion on that of index `k`, an integer for `i`, where the functions `T` do. -/
def structAt (D : List Data) (S : List Sig) (es : List FnDef) (Rs T : List Id) (e : FnDef)
    (k : Nat) (i : Bool) : Bool :=
  let s := e.sig
  let xs := paramConsts D s
  let J := recIter D S T s k i (structTerms D S Rs e) 3
  let G := defCondsOf D S J Rs e xs
  !e.answered && paramsB (ptys D s.params) xs && !G.contains (.Boolean true) && (G.all (neverB []) ||
    let F := J.flatMap (callFacts D S es true) ++ exhaustClauses D G
    let ts := (Inox.Rules.groundsSmt (G ++ F)).uniqT
    let B := if i then ((xs[k]?).map fun x => boundClauses x ts).getD [] else []
    G.all (neverB ((F ++ B) ++ memClauses F ts)))

/-- The functions among those of `es` that `structAt` accepts, after `T`, `n` times
over. -/
def structFns (D : List Data) (S : List Sig) (es : List FnDef) (Rs : List Id) : Nat → List Id → List Id
  | 0, T => T
  | n + 1, T =>
    let N := es.filter fun e => !T.contains e.sig.name &&
      (List.range (e.sig.params.length + 1)).any fun k => structAt D S es Rs T e k false ||
        (match (e.sig.params[k]?).map Prod.snd with
          | some .IntegerType => structAt D S es Rs T e k true
          | _ => false)
    if N.isEmpty then T else structFns D S es Rs n (T ++ N.map fun e => e.sig.name)

/-- The calls among `C` of the functions `T`, each with a guard where its arguments have values, as
`V` tells. -/
def structCalls (D : List Data) (S : List Sig) (T : List Id) (V : ValSig) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  C.filterMap fun c => (sigCall D S c).bind fun s =>
    if T.contains s.name then
      (valArgs V.vals (s.params.map Prod.snd) (smtArgs c)).map fun A => (guardOf A, c)
    else none

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] in
theorem sizeOf_applyVs : ∀ (as : List SmtValue) (f : SmtValue),
    sizeOf f ≤ sizeOf (applyVs f as) ∧ ∀ a ∈ as, sizeOf a < sizeOf (applyVs f as)
  | [], _ => ⟨le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | b :: as, f => by
    obtain ⟨h1, h2⟩ := sizeOf_applyVs as (.Apply f b)
    have h3 : sizeOf f < sizeOf (SmtValue.Apply f b) ∧ sizeOf b < sizeOf (SmtValue.Apply f b) := by
      simp only [SmtValue.Apply.sizeOf_spec]; omega
    show _ ≤ sizeOf (applyVs (.Apply f b) as) ∧ ∀ a ∈ b :: as, _ < sizeOf (applyVs (.Apply f b) as)
    refine ⟨by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h2 a ha

/-- The value of a selection is smaller than that of the datatype value or the tuple that it reads,
unless one of the conditions of `valSel` holds. -/
theorem valSel_part (hD : DataOk D) {M : SmtModel} {c : ValSig} (hc : c.data = D)
    {rec : Ty → SmtTerm → Option (List SmtTerm)} (hrec : ValsOk D M rec) {A : Ty} {s : native_String}
    {dd : SmtDatatypeDecl} {i j : Nat} {a : SmtTerm} {L : List SmtTerm}
    (h : valSel c rec A s dd i j a = some L) :
    Or1 M L (sizeOf (__smtx_model_eval M (.Apply (.DtSel s dd i j) a)) <
      sizeOf (__smtx_model_eval M a)) := by
  subst hc
  unfold valSel at h
  split at h
  · cases h
  next d hd =>
  have hm := List.mem_of_find?_eq_some hd
  have hp := List.find?_some hd
  simp only [decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  split at h
  · cases h
  next cn fs hi =>
  split at h
  · cases h
  next x T hj =>
  have hlt : j < fs.length := (List.getElem?_eq_some_iff.mp hj).1
  simp only at h
  split at h
  · split at h
    swap
    · cases h
    next hT =>
    obtain ⟨rfl, hT⟩ := hT
    refine (hrec _ _ _ h).imp_right fun ⟨w, hw, he⟩ => ?_
    obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
    have hlen := hvs.length_eq
    simp only [List.length_set, List.length_map] at hlen
    have hw1 : ws[j]? = some (ws[j]'(by omega)) := List.getElem?_eq_getElem _
    rw [eval_tupSel hD he hw hT hw1, he]
    obtain ⟨-, d', hf, -, -, -⟩ := fragTy_tuple (hasV_fragTy hw)
    rw [trV_tuple hD hf hvs]
    exact (sizeOf_applyVs _ _).2 _ (List.mem_map_of_mem (List.getElem_mem _))
  · split at h
    swap
    · cases h
    next hTA =>
    cases tyBeq_eq _ _ hTA
    obtain ⟨L1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases hrec _ _ _ h1 with ⟨g, hg, hgt⟩ | ⟨w, hw, he⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hw
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    have hdd : d' = d := data_eq_of_name hD.nodup hd' hm hname
    subst hdd
    by_cases hii : i' = i
    · subst hii
      have ht : __smtx_model_eval_dt_tester (nm d'.name) d'.decl i'
          (trV c.data (.ADTV c' [] vs)) = .Boolean true := by
        simp [__smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
          __smtx_apply_head_value, native_veq]
      rw [hi'] at hi
      cases hi
      obtain ⟨v, hv, hs⟩ := (eval_sel_of_tester (M := M) (j := j) hD hm hc' hvs ht).2.2 _ _ hj
      refine .inr ?_
      have hz : __smtx_model_eval M (.Apply (.DtSel (nm d'.name) d'.decl i' j) a) = trV c.data v := by
        simp only [__smtx_model_eval, he]
        exact hs
      rw [hz, he]
      simp only [trV, hc', trVs_eq]
      exact (sizeOf_applyVs _ _).2 _ (List.mem_map_of_mem (List.mem_of_getElem? hv))
    · left
      split
      · next h1 =>
        have a1 := (List.getElem?_eq_some_iff.mp hi).1
        have a2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
        simp only [__smtx_model_eval, he, __smtx_model_eval_dt_tester, trV, hc', trVs_eq,
          head_applyVs, __smtx_apply_head_value, native_veq]
        simp [__smtx_model_eval_not, native_not, hii]

/-- The value of a part is smaller, unless one of the conditions of `partC` holds. -/
theorem partC_ok (hD : DataOk D) {M : SmtModel} {c : ValSig} (hc : c.data = D)
    (hvals : ValsOk D M c.vals) (x : SmtTerm) : ∀ (z : SmtTerm) {L : List SmtTerm},
      partC c x z = some L →
        Or1 M L (sizeOf (__smtx_model_eval M z) < sizeOf (__smtx_model_eval M x)) := by
  intro z
  fun_induction partC c x z with
  | case1 s dd i j a ih =>
    intro L h
    obtain ⟨T, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨L1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    have hs := valSel_part hD hc hvals h1
    split at h
    · next hax => cases h; subst hax; exact hs
    · obtain ⟨L2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or1.bind hs fun hs => (ih h2).imp_right fun h => hs.trans h
  | case2 => intro L h; cases h

omit [FunTyping] in
theorem lessC_ok (hty : LogosTyping) [Inox.Bridge.FunCodes] {M : SmtModel} (hw : model_wf M) {x z : SmtTerm} {L : List SmtTerm} (h : lessC x z = some L) :
    Or1 M L (rankS true (__smtx_model_eval M z) < rankS true (__smtx_model_eval M x)) := by
  unfold lessC at h
  split at h
  swap
  · cases h
  next y c =>
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨rfl, hc, hT⟩ := hc
  obtain ⟨n, hn⟩ := Inox.Bridge.int_of_typeof (w := __smtx_model_eval M y) (by
    rw [(hty.1 M y hw (by rw [hT]; simp)).1, hT])
  by_cases h0 : n ≤ 0
  · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    simp [__smtx_model_eval, hn, __smtx_model_eval_leq, native_zleq, h0]
  · refine .inr ?_
    have h1 : 0 < n := Int.not_le.mp h0
    have hc : 0 < c := hc
    show rankS true (__smtx_model_eval M (.neg y (.Numeral c))) < _
    have he : __smtx_model_eval M (.neg y (.Numeral c)) = .Numeral (n - c) := by
      simp only [__smtx_model_eval, hn]
      simp [__smtx_model_eval__, native_zplus, native_zneg, Int.sub_eq_add_neg]
    rw [he, hn]
    simp only [rankS, ite_true]
    exact (Int.toNat_lt_toNat h1).mpr (Int.sub_lt_self n hc)

/-- The value of a term is smaller, unless one of the conditions of `smallC` holds. -/
theorem smallC_ok (hty : LogosTyping) (hD : DataOk D) {M : SmtModel} (hw : model_wf M) {c : ValSig} (hc : c.data = D)
    (hvals : ValsOk D M c.vals) {i : Bool} {x z : SmtTerm} {L : List SmtTerm} (h : smallC i c x z = some L) :
    Or1 M L (rankS i (__smtx_model_eval M z) < rankS i (__smtx_model_eval M x)) := by
  cases i with
  | true => exact lessC_ok hty hw h
  | false => exact partC_ok hD hc hvals x z h

omit [FunTyping] in
theorem neverB_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = .Boolean true) {g : SmtTerm}
    (h : neverB C g = true) : __smtx_model_eval M g ≠ .Boolean true := by
  intro hg
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have := entailedBy_sound hty (eqs := []) (M := M) (fun _ h => absurd h List.not_mem_nil) hw
      hC (fun _ h => absurd h List.not_mem_nil) h
    simp [__smtx_model_eval, hg, __smtx_model_eval_not, native_not] at this
  · have := entailedBy_sound hty (eqs := []) (M := M) (fun _ h => absurd h List.not_mem_nil) hw
      (fun c hc => (List.mem_cons.mp hc).elim (fun h => by rw [h]; exact hg) (hC c))
      (fun _ h => absurd h List.not_mem_nil) h
    simp [__smtx_model_eval] at this

/-- The function `s` has a value at all arguments of the types of its parameters: at some with the same
SMT values. -/
def TotalSig (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) : Prop :=
  ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∃ vs', vs'.map (trV D) = vs.map (trV D) ∧
    List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs' v

theorem called_of_vals {M : SmtModel} {s : Sig} (hs : s ∈ S) {c : SmtTerm}
    (hc : c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c)) {vs : List Value}
    (hus : (smtArgs c).map (__smtx_model_eval M) = vs.map (trV D))
    (h : ∃ vs', vs'.map (trV D) = vs.map (trV D) ∧
      List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs' v) :
    Called G O P D S M c := by
  obtain ⟨vs', he, hvs', hr⟩ := h
  exact ⟨s, hs, _, vs', hc, hus.trans he.symm, hvs', hr⟩

omit [FunTyping] in
theorem sigCall_ok {c : SmtTerm} {s : Sig} (h : sigCall D S c = some s) :
    s ∈ S ∧ c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c) :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The calls of `recCalls` have values where their guards hold, in a model of values of the parameters,
where the function has values at the arguments whose value at `k` is smaller. -/
theorem inv_recCalls (hty : LogosTyping) (hS : SigOk D S) {T : List Id} (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s)
    {s : Sig} (hs : s ∈ S) {k : Nat} {i : Bool} {N : SmtModel} (hw : model_wf N) {J : List (SmtTerm × SmtTerm)}
    (hvals : ValsOk D N (queryVals D S (fun _ => none) s.params J).vals) {ws : List SmtValue}
    (hws : (paramConsts D s).map (__smtx_model_eval N) = ws)
    (ih : ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      (∀ w, ws[k]? = some w → ∀ v, (vs.map (trV D))[k]? = some v → rankS i v < rankS i w) →
      (∃ w, ws[k]? = some w) → ∃ vs', vs'.map (trV D) = vs.map (trV D) ∧
        List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs' v)
    (C : List SmtTerm) : Inv G O P D S N (recCalls D S T s k i J C) := by
  rintro ⟨g, c⟩ hq hg
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨s', hsc, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨hs', hc⟩ := sigCall_ok hsc
  obtain ⟨A, hA, hq⟩ := Option.bind_eq_some_iff.mp hq
  have hargs := valArgs_ok hvals hA
  split at hq
  · next hTs =>
    cases hq
    rcases hargs with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
    · exact absurd h (guardOf_sound hg x hx)
    · exact called_of_vals hs' hc hus (hT s' hs' (by simpa using hTs) vs hvs)
  split at hq
  swap
  · cases hq
  next hnm =>
  obtain rfl : s' = s := sig_eq_of_name hS.nodup hs' hs (by simpa using hnm)
  obtain ⟨x, hx, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨a, ha, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨B, hB, he⟩ := Option.map_eq_some_iff.mp hq
  cases he
  rcases hargs with ⟨y, hy, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (guardOf_sound hg y (List.mem_append_left _ hy))
  rcases smallC_ok hty hS.data hw rfl hvals hB with ⟨y, hy, h⟩ | hlt
  · exact absurd h (guardOf_sound hg y (List.mem_append_right _ hy))
  have hxw : ws[k]? = some (__smtx_model_eval N x) := by rw [← hws, List.getElem?_map, hx]; rfl
  refine called_of_vals hs' hc hus (ih vs hvs (fun w hw v hv => ?_) ⟨_, hxw⟩)
  rw [hxw] at hw
  cases hw
  rw [← hus, List.getElem?_map, ha] at hv
  cases hv
  exact hlt

theorem inv_recIter (hty : LogosTyping) (hS : SigOk D S) {T : List Id} (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s)
    {s : Sig} (hs : s ∈ S) {k : Nat} {i : Bool} {N : SmtModel} (hw : model_wf N)
    (hvals : ∀ J, Inv G O P D S N J →
      ValsOk D N (queryVals D S (fun _ => none) s.params J).vals) {ws : List SmtValue}
    (hws : (paramConsts D s).map (__smtx_model_eval N) = ws)
    (ih : ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      (∀ w, ws[k]? = some w → ∀ v, (vs.map (trV D))[k]? = some v → rankS i v < rankS i w) →
      (∃ w, ws[k]? = some w) → ∃ vs', vs'.map (trV D) = vs.map (trV D) ∧
        List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) ∧ ∃ n v, SRes G O P n s vs' v)
    (C : List SmtTerm) : ∀ n, Inv G O P D S N (recIter D S T s k i C n)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | n + 1 => by
    have h := inv_recIter hty hS hT hs hw hvals hws ih C n
    exact inv_append h fun q hq =>
      inv_recCalls hty hS hT hs hw (hvals _ h) hws ih C q (List.mem_filter.mp hq).1

omit [FunTyping] in
/-- An implication holds where its conclusion does where its premise does. -/
theorem imp_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {g t : SmtTerm}
    (hb : __smtx_typeof (.imp g t) = .Bool)
    (h : __smtx_model_eval M g = .Boolean true → __smtx_model_eval M t = .Boolean true) :
    __smtx_model_eval M (.imp g t) = .Boolean true := by
  obtain ⟨h1, h2⟩ := typeof_imp_bool hb
  obtain ⟨b1, e1⟩ := eval_bool hty hw h1
  obtain ⟨b2, e2⟩ := eval_bool hty hw h2
  cases b1 with
  | true => simp [__smtx_model_eval, e1, h e1, __smtx_model_eval_imp, __smtx_model_eval_not,
      __smtx_model_eval_or, native_not, native_or]
  | false => simp [__smtx_model_eval, e1, e2, __smtx_model_eval_imp, __smtx_model_eval_not,
      __smtx_model_eval_or, native_not, native_or]

/-- The facts of `callFacts` hold where the calls have values. -/
theorem callFacts_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {es : List FnDef} (hE : ∀ e ∈ es, DefOk G O P D S e) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) (eqs : Bool) :
    ∀ t ∈ J.flatMap (callFacts D S es eqs), __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨⟨g, c⟩, hq, ht⟩ := List.mem_flatMap.mp ht
  unfold callFacts at ht
  split at ht
  swap
  · cases ht
  next e he =>
  have hc := List.find?_some he
  simp only [decide_eq_true_eq] at hc
  obtain ⟨hes, hbody, hbty, hprop⟩ := hE e (List.mem_of_find?_eq_some he)
  simp only at ht
  split at ht
  swap
  · cases ht
  next hap =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hap
  obtain ⟨⟨hna, happ⟩, hpar⟩ := hap
  rw [hna] at hbody
  replace hbody := hbody.hasBodyW
  obtain ⟨ht, hb⟩ := List.mem_filter.mp ht
  simp only [decide_eq_true_eq] at hb
  -- where the guard holds, the call has a value, that of the body with the checks of its result
  have key : __smtx_model_eval M g = .Boolean true → ∃ n v vs bs, List.Forall₂ (HasV D) vs
      (e.sig.params.map Prod.snd) ∧ (smtArgs c).map (__smtx_model_eval M) = vs.map (trV D) ∧
      bind_all (e.sig.params.map Prod.fst) vs = .Ok bs ∧
      feval G O P n (.Env (bind_types [] [] []) bs) (wrapRefs e.refs e.body) =
        .Ok v ∧ HasV D v e.sig.ret ∧ __smtx_model_eval M c = trV D v := by
    intro hg
    obtain ⟨s', hs', us, vs, hc', hus, hvs, n, v, hr⟩ := hJ _ hq hg
    simp only at hc'
    have hcc := hc.symm.trans hc'
    have hh := congrArg smtHead hcc
    have ha := congrArg smtArgs hcc
    rw [Inox.Bridge.smtHead_uconst_spine, Inox.Bridge.smtHead_uconst_spine] at hh
    rw [Inox.Bridge.smtArgs_uconst_spine, Inox.Bridge.smtArgs_uconst_spine] at ha
    obtain rfl := sig_eq_of_name hS.nodup hes hs' (nm_inj (by injection hh))
    subst ha
    rcases hr with ⟨hpr, hr⟩ | ⟨ha, -⟩
    swap
    · rw [ha] at happ; cases happ
    have hn0 : ¬n ≤ 0 := by
      intro hn0
      rw [fcall_zero hn0] at hr
      cases hr
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := e.sig.params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    refine ⟨n - 1, v, vs, bs, hvs, hus, hbs, ?_,
      (call_ty' hO hty hS hP n).1 _ hes hpr [] vs v hvs hr, ?_⟩
    · rw [fcall_bodyW hbody hn0, hbs] at hr
      exact hr
    · conv => lhs; rw [hc]
      rw [eval_spine M _ _ rfl, hus]
      exact (hC n).1 _ hes hpr [] vs v hvs hr
  rcases List.mem_append.mp ht with ht | ht
  · cases eqs with
    | false => cases ht
    | true =>
    obtain rfl := List.mem_singleton.mp ht
    refine imp_hold hty hw hb fun hg => ?_
    obtain ⟨n, v, vs, bs, hvs, hus, hbs, hv, -, hcv⟩ := key hg
    obtain ⟨N, hA⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC (hS.fresh _ hes) hpar hvs hus
      hbs
    obtain ⟨-, h⟩ := hA.val hO hty hS hP hbty (feval_wrapRefs_ok _ hv)
    rw [eval_eq_term, hcv, h]
    exact Inox.Fresh.eval_eq_self _
  · obtain ⟨⟨y, p⟩, hyp, ht⟩ := List.mem_filterMap.mp ht
    simp only at ht
    split at ht
    swap
    · cases ht
    next hcd =>
    cases ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne] at hcd
    obtain ⟨⟨⟨hpf, hy⟩, hpar'⟩, hinf⟩ := hcd
    refine imp_hold hty hw hb fun hg => ?_
    obtain ⟨n, v, vs, bs, hvs, hus, hbs, hv, hvT, hcv⟩ := key hg
    have hck := Inox.Bridge.feval_wrapRefs_checks hO _ hv _ hyp
    unfold CheckHolds at hck
    simp only [hpf, Bool.false_eq_true, ite_false] at hck
    obtain ⟨N', hA'⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC
      (Γ := resultFirst e.sig y) (fun q hq s' hs' => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hy s' hs'
        · exact hS.fresh _ hes q hq s' hs') hpar' (vs := v :: vs) (.cons hvT hvs)
      (by simp only [List.map_cons, hcv, hus]) (bs := .Binding y v :: bs)
      (by simp [resultFirst, bind_all, hbs])
    obtain ⟨-, h⟩ := hA'.val hO hty hS hP (infer_sound hS.data hF S _ p _ hinf) (fevalA_of_boolA hck)
    exact h

omit [FunTyping] in
theorem holds_append {M : SmtModel} {A B : List SmtTerm} (hA : ∀ t ∈ A, __smtx_model_eval M t = .Boolean true)
    (hB : ∀ t ∈ B, __smtx_model_eval M t = .Boolean true) : ∀ t ∈ A ++ B, __smtx_model_eval M t = .Boolean true :=
  fun t ht => (List.mem_append.mp ht).elim (hA t) (hB t)

omit [FunTyping] in
/-- The clauses of `memClauses` hold where the facts that they read do. -/
theorem memClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {F : List SmtTerm}
    (hF : ∀ t ∈ F, __smtx_model_eval M t = .Boolean true) (ts : List SmtTerm) :
    ∀ t ∈ memClauses F ts, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨u, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next x A =>
  simp only at ht
  split at ht
  swap
  · cases ht
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hT, hR⟩, hA⟩ := hc
  have hm : ∀ B, __smtx_typeof B = .Set (__smtx_typeof x) →
      __smtx_model_eval M A = __smtx_model_eval M B →
        __smtx_model_eval M (.eq (.set_member x A) (memT x B)) = .Boolean true := by
    intro B hB hAB
    have h1 : __smtx_model_eval M (.set_member x A) = __smtx_model_eval M (.set_member x B) := by
      simp only [__smtx_model_eval, hAB]
    obtain ⟨m, hm, -, -, -, hl⟩ := set_val hty hw hB
    obtain ⟨b, hb⟩ := hl (__smtx_model_eval M x)
    have h2 : __smtx_model_eval M (.set_member x B) = .Boolean b := by
      simp only [__smtx_model_eval, hm, __smtx_model_eval_set_member, __smtx_map_select, hb]
    rw [eval_eq_term, eval_memT hty hw rfl hT hR B hB, h1, h2]
    simp [__smtx_model_eval_eq, native_veq]
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hm A hA rfl
  obtain ⟨f, hf, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next g c b =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨rfl, hb⟩, hg⟩ := hc
  have hf := hF _ hf
  obtain ⟨bg, hbg⟩ := eval_bool hty hw hg
  have hcase : bg = true → __smtx_model_eval M c = __smtx_model_eval M b := by
    rintro rfl
    obtain ⟨m1, h1, -⟩ := set_val hty hw hA
    obtain ⟨m2, h2, -⟩ := set_val hty hw hb
    rw [show __smtx_model_eval M (.imp g (.eq c b)) = __smtx_model_eval_imp (__smtx_model_eval M g)
      (__smtx_model_eval M (.eq c b)) by simp only [__smtx_model_eval], hbg, eval_eq_term, h1, h2] at hf
    rw [h1, h2]
    simpa [__smtx_model_eval_eq, native_veq, __smtx_model_eval_imp, __smtx_model_eval_not,
      __smtx_model_eval_or, native_not, native_or] using hf
  rw [show __smtx_model_eval M (.imp g (.eq (.set_member x c) (memT x b))) = __smtx_model_eval_imp
    (__smtx_model_eval M g) (__smtx_model_eval M (.eq (.set_member x c) (memT x b))) by
      simp only [__smtx_model_eval], hbg]
  cases bg with
  | true =>
    rw [hm b hb (hcase rfl)]
    rfl
  | false =>
    rw [eval_eq_term]
    obtain ⟨z, hz⟩ := Inox.Bridge.eval_eq_bool (__smtx_model_eval M (.set_member x c))
      (__smtx_model_eval M (memT x b))
    rw [hz]
    rfl

/-- A function that `structAt` accepts is total. -/
theorem tot_of_structAt [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {es : List FnDef} (hE : ∀ e ∈ es, DefOk G O P D S e)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {T : List Id}
    (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s) {e : FnDef} (he : DefOk G O P D S e)
    {k : Nat} {i : Bool} (h : structAt D S es Rs T e k i = true) : TotalSig G O P D e.sig := by
  have hes : e.sig ∈ S := he.1
  simp only [structAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hna, hpar⟩, -⟩, hnev⟩ := h
  have key : ∀ (m : Nat) (vs : List Value), List.Forall₂ (HasV D) vs (e.sig.params.map Prod.snd) →
      (∀ w, (vs.map (trV D))[k]? = some w → rankS i w < m) → ∃ vs', vs'.map (trV D) = vs.map (trV D) ∧
        List.Forall₂ (HasV D) vs' (e.sig.params.map Prod.snd) ∧
          ∃ n v, SRes G O P n e.sig vs' v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro vs hvs hm
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := e.sig.params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    obtain ⟨hw', hc', hV'⟩ := bound_model' (G := G) (O := O) (P := P) hS (hS.fresh _ hes) hw hvs
    have hxs : (paramConsts D e.sig).map (__smtx_model_eval (setConsts M
        (bindValues (ptys D e.sig.params) (vs.map (trV D))))) = vs.map (trV D) := by
      have := eval_consts M (ptys D e.sig.params) (vs.map (trV D)) [] (by
        have h := hS.pnodup _ hes
        simp only [ptys, List.map_map]
        rw [show (Prod.fst ∘ fun p : Id × Ty => (nm p.1, trT D p.2)) = nm ∘ Prod.fst from rfl,
          ← List.map_map]
        exact h.map fun _ _ h => nm_inj h) (by simpa [ptys] using hvs.length_eq)
        (fun _ h => absurd h List.not_mem_nil)
      simpa [paramConsts] using this
    revert hw' hc' hV' hxs
    generalize setConsts M (bindValues (ptys D e.sig.params) (vs.map (trV D))) = N
    intro hw' hc' hV' hxs
    have hEnv : EnvTy D e.sig.params (.Env (bind_types [] [] []) bs) := by
      intro x A hx v hv
      obtain ⟨u, hu, huT⟩ := Inox.Bridge.bind_lookup _ vs bs hbs hvs x A hx
      rw [lookup_var_det hv hu]
      exact huT
    have hvals : ∀ J, Inv G O P D S N J →
        ValsOk D N (queryVals D S (fun _ => none) e.sig.params J).vals := fun J hJ =>
      queryVals_ok hO hty hS hF hP hw' (fun n => hc' n (hC n)) hEnv (hV' _ hbs)
        (fun x A hx => by
          obtain ⟨u, hu, -⟩ := Inox.Bridge.bind_lookup _ vs bs hbs hvs x A hx
          exact ⟨u, hu⟩) hJ (fun _ _ _ h => by cases h)
    have hJ' := inv_recIter hty hS hT hes (k := k) (i := i) hw' hvals hxs (fun us hus hlt ⟨w, hw⟩ => by
      refine ihm (rankS i w) (hm w hw) us hus fun v hv => hlt w hw v hv)
      (structTerms D S Rs e) 3
    rcases called_of_defCondsOf hO hty hF hS hP hw' (fun n => hc' n (hC n)) hJ' hR he hna hpar hvs hxs with
      ⟨g, hg, h⟩ | ⟨s', hs', us, vs', hc, hus, hvs', hr⟩
    · refine absurd h ?_
      rcases Bool.or_eq_true _ _ ▸ hnev with hnev | hnev
      · exact neverB_ok hty hw' (fun _ h => absurd h List.not_mem_nil) (List.all_eq_true.mp hnev g hg)
      · have hF := fun us => holds_append (callFacts_hold hO hty hF hS hP hw' (fun n => hc' n (hC n)) hE hJ' true)
          (eval_exhaustClauses hty hw' hS.data us)
        have hB : ∀ xs' : Option SmtTerm, ∀ ts, ∀ c ∈ (if i then (xs'.map fun x => boundClauses x ts).getD [] else []),
            __smtx_model_eval N c = .Boolean true := by
          intro x ts c hc
          split at hc
          · cases x with
            | none => cases hc
            | some x => exact boundClauses_hold hty hw' x ts c hc
          · cases hc
        exact neverB_ok hty hw' (fun c hc => (List.mem_append.mp hc).elim (holds_append (hF _) (hB _ _) c)
          (memClauses_hold hty hw' (hF _) _ c)) (List.all_eq_true.mp hnev g hg)
    have hh := congrArg smtHead hc
    have ha := congrArg smtArgs hc
    rw [Inox.Bridge.smtHead_uconst_spine, Inox.Bridge.smtHead_uconst_spine] at hh
    rw [Inox.Bridge.smtArgs_uconst_spine, Inox.Bridge.smtArgs_uconst_spine] at ha
    obtain rfl := sig_eq_of_name hS.nodup hes hs' (nm_inj (by injection hh))
    subst ha
    exact ⟨vs', by rw [← hus, hxs], hvs', hr⟩
  intro vs hvs
  exact key ((((vs.map (trV D))[k]?).elim 0 (rankS i)) + 1) vs hvs fun w hw => by
    rw [hw]; exact Nat.lt_succ_self _

/-- The functions of `structFns` are total. -/
theorem structFns_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {es : List FnDef} (hE : ∀ e ∈ es, DefOk G O P D S e)
    {Rs : List Id} (hR : RespOk G O P D S Rs) : ∀ (n : Nat) {T : List Id},
      (∀ s ∈ S, s.name ∈ T → TotalSig G O P D s) → ∀ s ∈ S, s.name ∈ structFns D S es Rs n T → TotalSig G O P D s
  | 0, _, hT => hT
  | n + 1, T, hT => by
    simp only [structFns]
    split
    · exact hT
    refine structFns_ok hO hty hF hS hP hw hC hE hR n fun s hs hn => ?_
    rcases List.mem_append.mp hn with hn | hn
    · exact hT s hs hn
    obtain ⟨e, he, hne⟩ := List.mem_map.mp hn
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true] at hc
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hc.2
    obtain rfl := sig_eq_of_name hS.nodup (hE e he).1 hs hne
    rcases Bool.or_eq_true _ _ ▸ hk with hk | hk
    · exact tot_of_structAt hO hty hF hS hP hw hC hE hR hT (hE e he) hk
    split at hk
    · exact tot_of_structAt hO hty hF hS hP hw hC hE hR hT (hE e he) hk
    · cases hk

/-- The calls of `structCalls` have values where their guards hold. -/
theorem inv_structCalls {T : List Id} (hT : ∀ s ∈ S, s.name ∈ T → TotalSig G O P D s) {M : SmtModel}
    {V : ValSig} (hvals : ValsOk D M V.vals) (C : List SmtTerm) :
    Inv G O P D S M (structCalls D S T V C) := by
  rintro ⟨g, c⟩ hq hg
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨s, hsc, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨hs, hc⟩ := sigCall_ok hsc
  split at hq
  swap
  · cases hq
  next hTs =>
  obtain ⟨A, hA, he⟩ := Option.map_eq_some_iff.mp hq
  cases he
  rcases valArgs_ok hvals hA with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (guardOf_sound hg x hx)
  · exact called_of_vals hs hc hus (hT s hs (by simpa using hTs) vs hvs)

end Sound

end Inox.Joined
