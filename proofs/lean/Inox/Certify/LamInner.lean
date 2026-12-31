/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamHoles
public import Inox.Joined.SimpHoles
import all Inox.FEval
import all Inox.Rules.LamCheck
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
# Lambdas that are equal where the lambdas in their bodies are

`srcPairs` compares the bodies of two lambdas. Where these have lambdas themselves, which the query names
too, `innerPairs` puts variables in the place of these (`Inox.Joined.cutBy`), and compares what is left:
the two lambdas are then equal where the named ones are, and the terms of the other variables that they
capture (`innerPairs_eq`), as a lambda whose body type checks has one code in any values of one class of
the variables that it captures (`Inox.Joined.lamWf_letsFn`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-! ## The checks -/

/-- The lambdas of `e` that no other lambda of `e` is around, `n` deep. -/
def topLams : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List Expr := es.flatMap (topLams n)
    match e with
    | .Lambda ps b => [.Lambda ps b]
    | .Let _ a b => all [a, b]
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => topLams n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match Inox.Joined.operands e with
      | some (_, es) => all es
      | none => []

/-- The terms of the variables that the lambda `l`, in the body of the lambda `s1`, and the lambda `s2`
capture, where these match: their equalities make the values of the lambdas the same. -/
def srcTerms (D : List Data) (s1 : LamSrc) (l : Expr) (s2 : LamSrc) : Option (List (SmtTerm × SmtTerm)) :=
  match lamPairsOf l (.Lambda s2.ps s2.b) with
  | some xs => if pairsFn xs && xs.all fun p => (capPair D s1 s2 p).isSome then
      some (xs.filterMap (capPair D s1 s2)) else none
  | none => none

/-- A lambda that the query names, with what the link says of it. -/
structure NamedSrc where
  name : LamName LamRef
  src : LamSrc

/-- A variable `x` in the place of the lambdas `l1` and `l2` of the bodies of two lambdas, which the
query names. -/
structure InnerLam where
  x : Id
  l1 : Expr
  l2 : Expr
  n1 : NamedSrc
  n2 : NamedSrc

/-- The type of a captured variable of the kind `k`, where the kind tells it, and the classes speak of
its values. -/
def capKTy (R : InputRead) (L : Link) (k : LK) : Option Ty :=
  (capDTy R L k).bind fun T => if !ByResults.on || perTy R.program (erase T) ||
      (match k with | .code _ | .fn _ _ => true | _ => false) then some T else none

theorem capKTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capKTy { R with interps := is } L = capKTy R L := by
  funext k
  simp only [capKTy, capDTy_interps, perTy_interps]

/-- The types of the variables that the body of `s` with the variables of `Hs` in the place of its lambdas
reads. -/
def innerCtx (R : InputRead) (L : Link) (s : LamSrc) (Hs : List InnerLam) : List (Id × Ty) :=
  s.caps.filterMap (fun p => (capKTy R L (s.kd p.src)).map (p.src, ·)) ++
    Hs.map fun h => (h.x, L.dTy R h.n1.src.h)

/-- The terms whose equalities make the values of the lambdas of the hole `h` of `s1` and `s2` the same. -/
def InnerLam.terms (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) (h : InnerLam) :
    Option (List (SmtTerm × SmtTerm)) :=
  if !h.n1.src.clo && !h.n2.src.clo && h.n1.src.h == h.n2.src.h && !L.jfTy (erase (L.dTy R h.n1.src.h)) then
    match srcTerms D s1 h.l1 h.n1.src, srcTerms D s2 h.l2 h.n2.src with
    | some t1, some t2 => some ((h.n1.name.guard, .Boolean true) :: (h.n2.name.guard, .Boolean true) ::
        (h.n1.name.code, h.n2.name.code) :: (t1 ++ t2))
    | _, _ => none
  else none

/-- The terms whose equalities make the lambdas `s1` and `s2`, of the bodies `c1` and `c2`, equal, with the
variables of `Hs` in the place of lambdas of these. -/
def innerTerms (R : InputRead) (L : Link) (D : List Data) (s1 s2 : LamSrc) (Ts : List Ty) (U : Ty)
    (c1 c2 : Expr) (Hs : List InnerLam) : Option (List (SmtTerm × SmtTerm)) :=
  let H1 := Hs.map fun h => (h.x, h.l1)
  let H2 := Hs.map fun h => (h.x, h.l2)
  let X := Hs.map InnerLam.x
  match cutBy H1 c1, cutBy H2 c2 with
  | some t1, some t2 => match lamPairsOf (.Lambda s1.ps t1) (.Lambda s2.ps t2), Hs.mapM (InnerLam.terms R L D s1 s2) with
    | some xs, some tss =>
      let ys := xs.filter fun | .IdPair x y => !(x == y && X.contains x)
      if decide X.Nodup && cutOkB s1.ps H1 && cutOkB s2.ps H2 && pairsFn ys &&
          ys.all (fun p => (capPair D s1 s2 p).isSome && match p with
            | .IdPair x y => !X.contains x && !X.contains y) &&
          s1.caps.all (fun p => !X.contains p.src) &&
          lamWfC R (innerCtx R L s1 Hs) (.Lambda s1.ps t1) (.FunctionType Ts U) then
        some (tss.flatten ++ ys.filterMap (capPair D s1 s2)) else none
    | _, _ => none
  | _, _ => none

/-- The holes for the lambdas in the places of `ls`, by the lambdas `Ns` that the query names. -/
def findInner (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (s1 s2 : LamSrc)
    (ls : List (Expr × Expr)) : Option (List InnerLam) :=
  ls.zipIdx.mapM fun ((l1, l2), i) =>
    let c1 := Ns.filter fun n => (srcTerms D s1 l1 n.src).isSome
    let c2 := Ns.filter fun n => (srcTerms D s2 l2 n.src).isSome
    c1.findSome? fun n1 => (c2.map fun n2 => (⟨"hole$" ++ toString i, l1, l2, n1, n2⟩ : InnerLam)).find? fun h =>
      (h.terms R L D s1 s2).isSome

/-- The lists of pairs of terms whose equalities make the lambdas `s1` and `s2` equal, by the lambdas
`Ns` that the query names, where the bodies have lambdas that don't match. -/
def innerPairs (R : InputRead) (L : Link) (D : List Data) (Ns : List NamedSrc) (s1 s2 : LamSrc) :
    List (List (SmtTerm × SmtTerm)) :=
  match L.appTy R s1.h with
  | some (.FunctionType Ts U) =>
    if s1.clo == s2.clo && s1.h == s2.h && decide (s1.ps.length = s2.ps.length) &&
        !L.jfTy (erase (L.dTy R s1.h)) &&
        resOkB R U &&
        s1.okB && s2.okB && !(topLams 1000 s1.b).isEmpty && !(topLams 1000 s2.b).isEmpty then
      let c2s := sameBodies R (s2.tys R L Ts) (s2.facts R L Ts) s2.ps s2.b
      (sameBodies R (s1.tys R L Ts) (s1.facts R L Ts) s1.ps s1.b).flatMap fun c1 => c2s.filterMap fun c2 =>
        let ls := ((topLams 1000 c1).zip (topLams 1000 c2)).foldl (fun acc (l1, l2) =>
          if acc.any fun q => exprEq 1000 q.1 l1 && exprEq 1000 q.2 l2 then acc else acc ++ [(l1, l2)]) []
        let ls := ls.filter fun (l1, l2) => match lamPairsOf l1 l2 with
          | some xs => !xs.all fun p => (capPair D s1 s2 p).isSome
          | none => true
        if ls.isEmpty then none else
          (findInner R L D Ns s1 s2 ls).bind (innerTerms R L D s1 s2 Ts U c1 c2)
    else []
  | _ => []

theorem findInner_mem {R : InputRead} {L : Link} {D : List Data} {Ns : List NamedSrc} {s1 s2 : LamSrc}
    {ls : List (Expr × Expr)} {Hs : List InnerLam} (h : findInner R L D Ns s1 s2 ls = some Hs) :
    ∀ h ∈ Hs, h.n1 ∈ Ns ∧ h.n2 ∈ Ns := by
  intro k hk
  obtain ⟨⟨⟨l1, l2⟩, i⟩, -, hq⟩ := Inox.TypedTerms.mapM_mem' h k hk
  obtain ⟨n1, hn1, hq⟩ := List.exists_of_findSome?_eq_some hq
  have hm := List.mem_of_find?_eq_some hq
  obtain ⟨n2, hn2, rfl⟩ := List.mem_map.mp hm
  exact ⟨(List.mem_filter.mp hn1).1, (List.mem_filter.mp hn2).1⟩

/-! ## The values of the captured variables -/

section
variable [inst : Inox.Bridge.FunTyping]

/-- The values `w` of the variables that `s` captures and those of the query, `v`, are as the terms of
`s` have them in the model `M`. -/
def LamSrc.Vals (s : LamSrc) (R : InputRead) (L : Link) (O : Oracle) (D : List Data) (bs : List Binding)
    (M : SmtModel) (w v : LiftCap → Value) : Prop :=
  ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
    HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p) ∧
    (s.qry p.src = true → ∃ u, lookup_var bs p.id = .Ok u ∧ (v p = u ∨ EqTyF D p.ty))

/-- `v'` are the values `v` of the variables that `s` captures, up to the equality of Logos. -/
def LamSrc.SameV (s : LamSrc) (D : List Data) (v v' : LiftCap → Value) : Prop :=
  ∀ p ∈ s.caps, v' p = v p ∨ EqTyF D p.ty ∧ HasV D (v' p) p.ty ∧ trV D (v' p) = trV D (v p)

/-- The values of the variables of `s2` that are paired with variables of `s1` whose terms are equal can
be those of these. -/
theorem pick_vals {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc} (ok2 : s2.okB = true) {w1 v1 w2 v2 : LiftCap → Value}
    (h1 : s1.Vals R L O D bs M w1 v1) (h2 : s2.Vals R L O D bs M w2 v2) {xs : List IdPair}
    (hfn : pairsFn xs = true) (hp : ∀ p ∈ xs, (capPair D s1 s2 p).isSome = true)
    (ht : ∀ t ∈ xs.filterMap (capPair D s1 s2), (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    ∃ w' v', s2.Vals R L O D bs M w' v' ∧ s2.SameV D v2 v' ∧
      ∀ x y, IdPair.IdPair x y ∈ xs → ∃ p1 ∈ s1.caps, ∃ p2 ∈ s2.caps, p1.src = x ∧ p2.src = y ∧
        w' p2 = w1 p1 := by
  have hn2 := ok2
  simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at hn2
  have pair : ∀ x y, IdPair.IdPair x y ∈ xs → ∃ p1 ∈ s1.caps, ∃ p2 ∈ s2.caps, p1.src = x ∧ p2.src = y ∧
      s1.kd x = s2.kd y ∧ p1.ty = p2.ty ∧ trV D (v1 p1) = trV D (v2 p2) ∧
      (EqTyF D p1.ty ∨ v1 p1 = v2 p2) := by
    intro x y hm
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp (hp _ hm)
    have htt := ht t (List.mem_filterMap.mpr ⟨_, hm, h⟩)
    simp only [capPair] at h
    split at h
    swap
    · cases h
    next p1 p2 hf1 hf2 =>
    split at h
    swap
    · cases h
    next hc =>
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hk, hty⟩, hc⟩ := hc
    have hty := tyBeq_eq _ _ hty
    have m1 := List.mem_of_find?_eq_some hf1
    have m2 := List.mem_of_find?_eq_some hf2
    obtain ⟨-, -, e1, l1⟩ := h1 p1 m1
    obtain ⟨-, -, e2, l2⟩ := h2 p2 m2
    refine ⟨p1, m1, p2, m2, by simpa using List.find?_some hf1, by simpa using List.find?_some hf2,
      LK.eqB_eq _ _ hk, hty, ?_, ?_⟩
    · rw [← e1, ← e2]
      exact htt fun r => by rw [e2]; exact trV_ne_regLanV D _ r
    · rcases hc with hc | ⟨⟨q1, q2⟩, hid⟩
      · exact .inl ⟨eqTy_of_check hD hc.1, hc.2⟩
      · obtain ⟨u1, a1, b1⟩ := l1 q1
        obtain ⟨u2, a2, b2⟩ := l2 q2
        rw [hid, a2] at a1
        cases a1
        rcases b1 with b1 | b1
        · rcases b2 with b2 | b2
          · exact .inr (b1.trans b2.symm)
          · exact .inl (hty ▸ b2)
        · exact .inl b1
  have hw : ∀ p2 ∈ s2.caps, ∃ w v, (CapVal (L.sig R) (codesT O R.program (linkCd O R.program))
        (CodeTy O R L) (linkCT O (linkCd O R.program) R L) s2.kd p2.src w v ∧
        HasV D v p2.ty ∧ (v = v2 p2 ∨ EqTyF D p2.ty ∧ HasV D v p2.ty ∧ trV D v = trV D (v2 p2))) ∧
      ∀ x, IdPair.IdPair x p2.src ∈ xs → ∃ p1 ∈ s1.caps, p1.src = x ∧ w = w1 p1 := by
    intro p2 m2
    by_cases hx : ∃ x, IdPair.IdPair x p2.src ∈ xs
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨p1, m1, p2', m2', rfl, hs, hk, hty, htr, hor⟩ := pair x _ hx
      obtain rfl := List.inj_on_of_nodup_map hn2.1.2 m2' m2 hs
      refine ⟨w1 p1, v1 p1, ⟨?_, hty ▸ (h1 p1 m1).2.1, ?_⟩, fun x' hx' => ⟨p1, m1, ?_, rfl⟩⟩
      · have := (h1 p1 m1).1
        simpa only [CapVal, hk] using this
      · rcases hor with h | h
        · exact .inr ⟨hty ▸ h, hty ▸ (h1 p1 m1).2.1, htr⟩
        · exact .inl h
      · have := List.all_eq_true.mp (List.all_eq_true.mp hfn _ hx) _ hx'
        simpa using this
    · exact ⟨w2 p2, v2 p2, ⟨(h2 p2 m2).1, (h2 p2 m2).2.1, .inl rfl⟩, fun x h => absurd ⟨x, h⟩ hx⟩
  have : Nonempty Value := ⟨.UnitV⟩
  choose! w' v' hwv hwx using hw
  refine ⟨w', v', fun p2 m2 => ?_, fun p2 m2 => (hwv p2 m2).2.2, fun x y hm => ?_⟩
  · obtain ⟨a, b, c⟩ := hwv p2 m2
    obtain ⟨-, -, e2, l2⟩ := h2 p2 m2
    refine ⟨a, b, e2.trans ?_, fun hq => ?_⟩
    · rcases c with c | c
      · rw [c]
      · exact c.2.2.symm
    · obtain ⟨u, hu, h⟩ := l2 hq
      rcases c with c | c
      · exact ⟨u, hu, c ▸ h⟩
      · exact ⟨u, hu, .inr c.1⟩
  · obtain ⟨p1, m1, p2, m2, rfl, rfl, -⟩ := pair x y hm
    obtain ⟨p1', m1', hs, he⟩ := hwx p2 m2 _ hm
    exact ⟨p1', m1', p2, m2, hs, rfl, he⟩

/-- The values of `LamSrc.At`, and that its code is that of the closures of these up to the equality of
Logos. -/
theorem LamSrc.At.vals {s : LamSrc} {R : InputRead} {L : Link} {O : Oracle} {D : List Data}
    {bs : List Binding} {M : SmtModel} {u : SmtTerm} (h : s.At R L O D bs M u) :
    ∃ (w v : LiftCap → Value) (j : Int), s.Vals R L O D bs M w v ∧
      __smtx_model_eval M u =
        trV D ((if s.clo then mkClo s.h (Inox.Lowered.fnParams s.ps.length) else .IntV) j) ∧
      ∀ w' v', s.Vals R L O D bs M w' v' → s.SameV D v v' →
        ∃ B, codesAt (linkCT O (linkCd O R.program) R L) s.h
            (codesT O R.program (linkCd O R.program)) j = some B ∧
          B (s.closure w') ∧ CodeTy O R L s.h (s.closure w') := by
  obtain ⟨w, v, j, h1, h2, h3⟩ := h
  exact ⟨w, v, j, fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, (h1 p hp).2.2.1, fun hq =>
    ⟨_, (h1 p hp).2.2.2 hq, .inl rfl⟩⟩, h2, fun w' v' hv hs => h3 w' v' fun p hp => ⟨(hv p hp).1, hs p hp⟩⟩

/-- `clo_ev`, for the second closure in the environment that the lambda captures. -/
theorem clo_ev_cap {ps : List Param} {b : Expr} {vs1 vs2 : List Binding}
    (h : ∀ z, occurs_free z (.Lambda ps b) = true →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs1 z) (lookup_var vs2 z)) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env [] vs1))
      (.ClosureV ps b (capture (.Env [] vs2) (.Lambda ps b))) :=
  clo_ev fun z hz => by rw [Inox.Canon.lookup_sort_trim hz]; exact h z hz

/-- The code of a function value of a dispatcher is that of its class. -/
theorem code_chain {O : Oracle} {R : InputRead} {L : Link} {h : Id}
    (hqf : L.jfTy (erase (L.dTy R h)) = false) {j : Int} {B : Value → Prop} {f : Value}
    (hj : codesAt (linkCT O (linkCd O R.program) R L) h
      (codesT O R.program (linkCd O R.program)) j = some B) (hb : B f) :
    chainCodeT O R.program (erase (L.dTy R h)) f = j := by
  rcases standsFor_codesAt hj hb with ⟨T', hT', hcd⟩ | ⟨h, -⟩
  · rw [← hcd, linkCd, hT']
  · rw [hqf] at h
    cases h

/-- The value of a lambda in the body of `s1` is that of the lambda `s2` that the query names, where
the terms of `srcTerms` are equal: the closures are equivalent for values that the code of `s2` is
of. -/
theorem srcTerms_eq {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc} (ok1 : s1.okB = true) (ok2 : s2.okB = true)
    {u : SmtTerm} {w1 v1 : LiftCap → Value} (h1 : s1.Vals R L O D bs M w1 v1) (h2 : s2.At R L O D bs M u)
    {l : Expr} {ts : List (SmtTerm × SmtTerm)} (hts : srcTerms D s1 l s2 = some ts)
    (hl : ∃ ps b, l = .Lambda ps b)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    ∃ w j B, __smtx_model_eval M u =
        trV D ((if s2.clo then mkClo s2.h (Inox.Lowered.fnParams s2.ps.length) else .IntV) j) ∧
      codesAt (linkCT O (linkCd O R.program) R L) s2.h
        (codesT O R.program (linkCd O R.program)) j = some B ∧
      B (s2.closure w) ∧ CodeTy O R L s2.h (s2.closure w) ∧
      Inox.Equivalent.EV (lamVal (env_vars (capture (.Env [] (s1.vars w1)) (.Lambda s1.ps s1.b))) l)
        (s2.closure w) := by
  unfold srcTerms at hts
  split at hts
  swap
  · cases hts
  next xs hxs =>
  split at hts
  swap
  · cases hts
  next hc =>
  cases hts
  obtain ⟨hfn, hp⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨w2, v2, j, hv2, hu, hB⟩ := h2.vals
  obtain ⟨w, v, hv, hs, hx⟩ := pick_vals hD ok2 h1 hv2 hfn (List.all_eq_true.mp hp) ht
  obtain ⟨B, hj, hb, hc⟩ := hB w v hv hs
  refine ⟨w, j, B, hu, hj, hb, hc, ?_⟩
  obtain ⟨ps, b, rfl⟩ := hl
  have hpe := lamPairsOf_eq hxs
  refine clo_ev_pairs hpe fun x y hm => ?_
  obtain ⟨p1, m1, p2, m2, rfl, rfl, he⟩ := hx x y hm
  have l1 := LamSrc.lookup_captured ok1 w1 p1 m1
  have l2 := LamSrc.lookup_captured ok2 w p2 m2
  obtain ⟨f1, -⟩ := Inox.Equivalent.fr_expr hpe hm
  rw [Inox.Canon.lookup_sort_trim f1, l1]
  simp only [capture, env_vars] at l2
  rw [l2, he]
  exact Inox.Equivalent.eqv_refl _

/-! ## The lambdas -/

/-- The value that `f` gives the hole of the variable `x`. -/
def innerVal (Hs : List InnerLam) (f : InnerLam → Value) (x : Id) : Value :=
  ((Hs.find? (·.x == x)).map f).getD .UnitV

theorem innerVal_eq {Hs : List InnerLam} (hn : (Hs.map InnerLam.x).Nodup) (f : InnerLam → Value) {h : InnerLam}
    (hh : h ∈ Hs) : innerVal Hs f h.x = f h := by
  have : Hs.find? (·.x == h.x) = some h := by
    cases hf : Hs.find? (·.x == h.x) with
    | none => exact absurd (List.find?_eq_none.mp hf h hh) (by simp)
    | some h' =>
      have h1 := List.find?_some hf
      exact congrArg _ (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hf) hh (by simpa using h1))
  simp [innerVal, this]

/-- A value of the kind `k` is of the type that `capKTy` tells, one that the classes speak of. -/
theorem self_of_kind {O : Oracle} {R : InputRead} {L : Link} [CloOk R L] {k : LK} {T : Ty}
    (hk : capKTy R L k = some T) {v : Value} (hv : Has (L.sig R).kinds (CodeTy O R L) k v) :
    SelfT O R.program (erase T) v := by
  obtain ⟨T', hT, hk⟩ := Option.bind_eq_some_iff.mp hk
  rw [Option.ite_none_right_eq_some] at hk
  obtain ⟨hc, hk⟩ := hk
  cases hk
  have ht := (tcv_of_cap hv).1 _ hT
  refine selfT_of_tcv ht fun on => ?_
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
  have key : ∀ {g : Id}, L.appTy R g = some T → CodeTy O R L g v → PerS O R.program (erase T) v v := by
    intro g hg h
    have := (codeTy_val h).2 on
    simpa only [Link.dTy, hg, Option.getD_some] using this
  rcases hc with (hc | hc) | hc
  · rw [on] at hc; cases hc
  · exact (per_of_cap hv on).1 _ hT hc
  · split at hc
    · exact key (by simpa only [capDTy, capTyOf, kindVTyOf] using hT) (by cases hv; assumption)
    · exact key (by simpa only [capDTy, capTyOf, kindVTyOf] using hT) (by cases hv; assumption)
    · cases hc

/-- **Lambdas whose terms of `innerTerms` are equal have one code.** -/
theorem innerTerms_eq {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L] {D : List Data} (hD : DataOk D)
    {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc}
    {u1 u2 : SmtTerm} (h1 : s1.At R L O D bs M u1) (h2 : s2.At R L O D bs M u2) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s1.h = some (.FunctionType Ts U)) (hclo : s1.clo = s2.clo) (hh : s1.h = s2.h)
    (hlen : s1.ps.length = s2.ps.length) (hqf : L.jfTy (erase (L.dTy R s1.h)) = false)
    (hU : resOkB R U = true)
    (ok1 : s1.okB = true) (ok2 : s2.okB = true) {c1 c2 : Expr}
    (hc1 : c1 ∈ sameBodies R (s1.tys R L Ts) (s1.facts R L Ts) s1.ps s1.b)
    (hc2 : c2 ∈ sameBodies R (s2.tys R L Ts) (s2.facts R L Ts) s2.ps s2.b) {Hs : List InnerLam}
    (hHs : ∀ h ∈ Hs, h.n1.src.okB = true ∧ h.n2.src.okB = true ∧
      (__smtx_model_eval M h.n1.name.guard = .Boolean true →
        h.n1.src.At R L O D bs M h.n1.name.code) ∧
      (__smtx_model_eval M h.n2.name.guard = .Boolean true → h.n2.src.At R L O D bs M h.n2.name.code))
    {ts : List (SmtTerm × SmtTerm)} (hts : innerTerms R L D s1 s2 Ts U c1 c2 Hs = some ts)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  unfold innerTerms at hts
  dsimp only at hts
  split at hts
  swap
  · cases hts
  next t1 t2 hcut1 hcut2 =>
  split at hts
  swap
  · cases hts
  next xs tss hxs htss =>
  rw [Option.ite_none_right_eq_some] at hts
  obtain ⟨hc, hts⟩ := hts
  cases hts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hnd, hk1⟩, hk2⟩, hfn⟩, hys⟩, hcx⟩, hwf⟩ := hc
  obtain ⟨w1, v1, j1, hv1, he1, hB1⟩ := h1.vals
  obtain ⟨w2, v2, j2, hv2, he2, hB2⟩ := h2.vals
  have hys := List.all_eq_true.mp hys
  obtain ⟨w', v', hv', hsv, hpick⟩ := pick_vals hD ok2 hv1 hv2 hfn
    (fun p hp => (Bool.and_eq_true_iff.mp (hys p hp)).1)
    fun t h => ht t (List.mem_append_right _ h)
  -- the values of the lambdas in the bodies
  have hholes : ∀ h ∈ Hs, ∃ a1 a2, CSame O R.program (erase (L.dTy R h.n1.src.h)) a1 a2 ∧
      Inox.Equivalent.EV (lamVal (env_vars (capture (.Env [] (s1.vars w1)) (.Lambda s1.ps s1.b))) h.l1) a1 ∧
      Inox.Equivalent.EV (lamVal (env_vars (capture (.Env [] (s2.vars w')) (.Lambda s2.ps s2.b))) h.l2) a2 := by
    intro h hm
    obtain ⟨hs1, hs2, ha1, ha2⟩ := hHs h hm
    obtain ⟨ts, htsm, hte⟩ := Inox.TypedTerms.mapM_mem htss h hm
    have ht' : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
        __smtx_model_eval M t.1 = __smtx_model_eval M t.2 := fun t h =>
      ht t (List.mem_append_left _ (List.mem_flatten.mpr ⟨ts, htsm, h⟩))
    unfold InnerLam.terms at hte
    split at hte
    swap
    · cases hte
    next hg =>
    split at hte
    swap
    · cases hte
    next r1 r2 hr1 hr2 =>
    cases hte
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
    obtain ⟨⟨⟨hn1, hn2⟩, hhh⟩, hq⟩ := hg
    have tr : __smtx_model_eval M (.Boolean true) = .Boolean true := by simp only [__smtx_model_eval]
    have a1 := ha1 ((ht' _ (.head _) fun r => by simp [__smtx_model_eval]).trans tr)
    have a2 := ha2 ((ht' _ (.tail _ (.head _)) fun r => by simp [__smtx_model_eval]).trans tr)
    have hl : ∀ {H : List (Id × Expr)} {ps : List Param}, cutOkB ps H = true → ∀ p ∈ H,
        ∃ ps b, p.2 = .Lambda ps b := by
      intro H ps hk p hp
      simp only [cutOkB, List.all_eq_true, Bool.and_eq_true] at hk
      have := (hk p hp).1.1.2
      split at this
      · next ps b h => exact ⟨ps, b, h⟩
      · cases this
    obtain ⟨x1, i1, B1, hu1, hj1, hb1, hc1, hev1⟩ := srcTerms_eq hD ok1 hs1 hv1 a1 hr1
      (hl hk1 _ (List.mem_map_of_mem (f := fun h : InnerLam => (h.x, h.l1)) hm)) fun t h => ht' t (by simp [h])
    obtain ⟨x2, i2, B2, hu2, hj2, hb2, hc2, hev2⟩ := srcTerms_eq hD ok2 hs2 hv' a2 hr2
      (hl hk2 _ (List.mem_map_of_mem (f := fun h : InnerLam => (h.x, h.l2)) hm)) fun t h => ht' t (by simp [h])
    simp only [hn1, Bool.false_eq_true, ite_false, trV] at hu1
    simp only [hn2, Bool.false_eq_true, ite_false, trV] at hu2
    have hi : i1 = i2 := by
      have := ht' (h.n1.name.code, h.n2.name.code) (.tail _ (.tail _ (.head _))) fun r => by
        simp only [hu2]; intro h; cases h
      rw [hu1, hu2] at this
      cases this
      rfl
    refine ⟨_, _, chainCodeT_inv hO.toSoundRest (T := erase (L.dTy R h.n1.src.h))
      (T' := erase (L.dTy R h.n2.src.h)) (erase_erase _)
      (erase_erase _) (erase_erase _) ?_ (codeTy_val hc1).selfT (hhh ▸ (codeTy_val hc2).selfT), hev1, hev2⟩
    rw [code_chain hq hj1 hb1, code_chain (hhh ▸ hq) hj2 hb2, hi]
  have : Nonempty Value := ⟨.UnitV⟩
  choose! a1 a2 ha hev1 hev2 using hholes
  obtain ⟨B1, hj1, hb1, hc1'⟩ := hB1 w1 v1 hv1 fun p _ => .inl rfl
  obtain ⟨B2, hj2, hb2, hc2'⟩ := hB2 w' v' hv' hsv
  have hdT : erase (L.dTy R s1.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  generalize hE1 : env_vars (capture (.Env [] (s1.vars w1)) (.Lambda s1.ps s1.b)) = E1 at *
  generalize hE2 : env_vars (capture (.Env [] (s2.vars w')) (.Lambda s2.ps s2.b)) = E2 at *
  have hf1 : s1.closure w1 = .ClosureV s1.ps s1.b (.Env [] E1) := by rw [← hE1]; rfl
  have hf2 : s2.closure w' = .ClosureV s2.ps s2.b (.Env [] E2) := by rw [← hE2]; rfl
  have hX : ∀ {f : InnerLam → Expr}, (Hs.map fun h => (h.x, f h)).map Prod.fst = Hs.map InnerLam.x := by
    intro f; simp [List.map_map, Function.comp_def]
  let V (a : InnerLam → Value) (E : List Binding) := bindBy (innerVal Hs a) (Hs.map InnerLam.x) E
  have hVh : ∀ a E, ∀ h ∈ Hs, lookup_var (V a E) h.x = .Ok (a h) := fun a E h hm => by
    simp only [V, lookup_bindBy, List.mem_map_of_mem (f := InnerLam.x) hm, ite_true, innerVal_eq hnd a hm]
  have hVn : ∀ a E x, x ∉ Hs.map InnerLam.x → lookup_var (V a E) x = lookup_var E x := fun a E x hx => by
    simp only [V, lookup_bindBy, hx, ite_false]
  have hcap : ∀ p ∈ s1.caps, p.src ∉ Hs.map InnerLam.x := fun p hp => by
    simpa using List.all_eq_true.mp hcx p hp
  -- the first lambda with the values of the holes captured has one code for both of these
  have hwf := lamWfC_spec hwf
  have hself : ∀ p ∈ s1.caps, ∀ T, capKTy R L (s1.kd p.src) = some T → SelfT O R.program (erase T) (w1 p) :=
    fun p hp T hk => self_of_kind hk (hv1 p hp).1.1
  have hlook : ∀ a, ∀ p ∈ s1.caps, lookup_var (V a E1) p.src = .Ok (w1 p) := fun a p hp => by
    rw [hVn _ _ _ (hcap p hp), ← hE1]; exact LamSrc.lookup_captured ok1 w1 p hp
  have hbd : ∀ p ∈ innerCtx R L s1 Hs, ∃ v, lookup_var (V a1 E1) p.1 = .Ok v := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, hp⟩ := List.mem_filterMap.mp hp
      obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨_, hlook _ q hq⟩
    · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
      exact ⟨_, hVh _ _ h hm⟩
  have hsame : EnvSame O R.program (innerCtx R L s1 Hs) (V a1 E1) (V a2 E1) := by
    intro x T hx
    rcases List.mem_append.mp (ibVarTy_pair hx) with hp | hp
    · obtain ⟨q, hq, hp⟩ := List.mem_filterMap.mp hp
      obtain ⟨T, hk, hp⟩ := Option.map_eq_some_iff.mp hp
      cases hp
      exact .inl ⟨_, _, hlook _ q hq, hlook _ q hq, .step (cstep_self (hself q hq _ hk))⟩
    · obtain ⟨h, hm, hp⟩ := List.mem_map.mp hp
      cases hp
      exact .inl ⟨_, _, hVh _ _ h hm, hVh _ _ h hm, ha h hm⟩
  obtain ⟨⟨g1p, g1s⟩, hcode⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf hbd hsame
  obtain ⟨⟨g2p, g2s⟩, -⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf
    (envRel_bound hsame hbd) (vs2 := V a2 E1) (fun x T hx => (hsame x T hx).imp
      (fun ⟨a, a', _, h2, h3⟩ => ⟨a', a', h2, h2, .trans (.symm h3) h3⟩) fun h => ⟨h.2, h.2⟩)
  rw [letsFn_nil hO, letsFn_nil hO] at hcode
  rw [letsFn_nil hO] at g1p g1s g2p g2s
  have G1 := selfT_of_tcv g1p.2 g1s
  have G2 := selfT_of_tcv g2p.2 g2s
  have mid := chainCodeT_inv hO.toSoundRest (erase_erase _) (erase_erase _) (erase_erase _) hcode G1 G2
  simp only [erase] at G1 G2 mid
  have F1 := hdT ▸ (codeTy_val hc1').selfT
  have F2 := hdT ▸ (hh ▸ codeTy_val hc2').selfT
  rw [hf1] at F1
  rw [hf2] at F2
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s1.closure w1)
      (s2.closure w') := by
    rw [hf1, hf2]
    refine .trans ?_ (.trans mid ?_)
    · refine csame_of_apply hO hTW (resOkB_spec hU) F1 G1 (g1 := .ClosureV s1.ps t1 (.Env [] (V (fun h => lamVal E1 h.l1) E1)))
        (fun w ys hys r => ?_) (fun _ _ _ _ => Iff.rfl) (clo_ev_cap fun z _ => ?_)
      · rw [apply_sameBodies hO (fun e => stepGt_ext (instsOf_ok hO hTW) e) hc1
          (fun bx hbx => by rw [← hE1]; exact LamSrc.ctxH ok1 (fun p hp => (hv1 p hp).1.1) hys hbx)
          (fun bx hbx => by rw [← hE1]; exact LamSrc.factsH ok1 (fun p hp => (hv1 p hp).1.1) hys hbx) w]
        refine exists_congr fun n => ?_
        rw [cutBy_apply hcut1 hk1 (φ := innerVal Hs fun h => lamVal E1 h.l1) (fun p hp => ?_) w, hX]
        obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
        exact innerVal_eq hnd _ hm
      · by_cases hz : z ∈ Hs.map InnerLam.x
        · obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hz
          rw [hVh _ _ h hm, hVh _ _ h hm]
          exact hev1 h hm
        · rw [hVn _ _ _ hz, hVn _ _ _ hz]
          exact Inox.Equivalent.RR.refl_ev _
    · refine .symm (csame_of_apply hO hTW (resOkB_spec hU) F2 G2
        (g1 := .ClosureV s2.ps t2 (.Env [] (V (fun h => lamVal E2 h.l2) E2)))
        (fun w ys hys r => ?_) (fun _ _ _ _ => Iff.rfl) (Inox.Equivalent.eqv_symm ?_))
      · rw [apply_sameBodies hO (fun e => stepGt_ext (instsOf_ok hO hTW) e) hc2
          (fun bx hbx => by rw [← hE2]; exact LamSrc.ctxH ok2 (fun p hp => (hv' p hp).1.1) hys hbx)
          (fun bx hbx => by rw [← hE2]; exact LamSrc.factsH ok2 (fun p hp => (hv' p hp).1.1) hys hbx) w]
        refine exists_congr fun n => ?_
        rw [cutBy_apply hcut2 hk2 (φ := innerVal Hs fun h => lamVal E2 h.l2) (fun p hp => ?_) w, hX]
        obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hp
        exact innerVal_eq hnd _ hm
      · have hpe := lamPairsOf_eq hxs
        refine clo_ev_pairs hpe fun x y hm => ?_
        obtain ⟨f1, -⟩ := Inox.Equivalent.fr_expr hpe hm
        rw [Inox.Canon.lookup_sort_trim f1]
        by_cases hy : IdPair.IdPair x y ∈ xs.filter fun | .IdPair x y => !(x == y && (Hs.map InnerLam.x).contains x)
        · obtain ⟨p1, m1, p2, m2, rfl, rfl, he⟩ := hpick x y hy
          have hn := (Bool.and_eq_true_iff.mp (hys _ hy)).2
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
          rw [hVn _ _ _ hn.1, hVn _ _ _ hn.2, ← hE1, ← hE2, LamSrc.lookup_captured ok1 w1 p1 m1,
            LamSrc.lookup_captured ok2 w' p2 m2, he]
          exact Inox.Equivalent.eqv_refl _
        · have hy : x = y ∧ x ∈ Hs.map InnerLam.x := by simpa [List.mem_filter, hm] using hy
          obtain ⟨rfl, hx⟩ := hy
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
          rw [hVh _ _ h hh, hVh _ _ h hh]
          exact Inox.Equivalent.eqv_symm (hev2 h hh)
  have hj : j1 = j2 := by
    rw [← hh] at hj2
    rw [← code_chain hqf hj1 hb1, ← code_chain hqf hj2 hb2, hdT, chainCodeT_eq hcs]
  rw [he1, he2, hclo, hh, hlen, hj]

/-- **Lambdas whose terms of `innerPairs` are equal have one code.** -/
theorem innerPairs_eq {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L] {D : List Data} (hD : DataOk D)
    {bs : List Binding} {M : SmtModel} {s1 s2 : LamSrc}
    {u1 u2 : SmtTerm} (h1 : s1.okB = true → s1.At R L O D bs M u1)
    (h2 : s2.okB = true → s2.At R L O D bs M u2) {Ns : List NamedSrc}
    (hNs : ∀ n ∈ Ns, n.src.okB = true ∧ (__smtx_model_eval M n.name.guard = .Boolean true →
      n.src.At R L O D bs M n.name.code))
    {ts : List (SmtTerm × SmtTerm)} (hts : ts ∈ innerPairs R L D Ns s1 s2)
    (ht : ∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  unfold innerPairs at hts
  split at hts
  swap
  · cases hts
  next Ts U hT =>
  split at hts
  swap
  · cases hts
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hclo, hh⟩, hlen⟩, hqf⟩, hU⟩, ok1⟩, ok2⟩, -⟩, -⟩ := hc
  obtain ⟨c1, hc1, hts⟩ := List.mem_flatMap.mp hts
  obtain ⟨c2, hc2, hts⟩ := List.mem_filterMap.mp hts
  dsimp only at hts
  split at hts
  · cases hts
  obtain ⟨Hs, hHs, hts⟩ := Option.bind_eq_some_iff.mp hts
  refine innerTerms_eq hO hTW hR hD (h1 ok1) (h2 ok2) hT hclo hh hlen hqf hU ok1 ok2 hc1 hc2 (fun h hm => ?_) hts ht
  obtain ⟨m1, m2⟩ := findInner_mem hHs h hm
  exact ⟨(hNs _ m1).1, (hNs _ m2).1, (hNs _ m1).2, (hNs _ m2).2⟩

end

theorem innerPairs_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R = L.instTargs R) (h4 : capDTy R L' = capDTy R L)
    (h5 : L'.appTy R = L.appTy R) (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R) (D : List Data) :
    innerPairs R L' D = innerPairs R L D := by
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  have ht : ∀ s1 s2, InnerLam.terms R L' D s1 s2 = InnerLam.terms R L D s1 s2 := fun s1 s2 => by
    funext h
    simp only [InnerLam.terms, h6, h7]
  have hF : ∀ Ns s1 s2 ls, findInner R L' D Ns s1 s2 ls = findInner R L D Ns s1 s2 ls :=
    fun Ns s1 s2 ls => by
      unfold findInner
      simp only [ht]
  have hT : innerTerms R L' D = innerTerms R L D := by
    funext s1 s2 Ts U c1 c2 Hs
    unfold innerTerms innerCtx capKTy
    simp only [ht, h4, h7]
  funext Ns s1 s2
  unfold innerPairs
  simp only [hF, hT, hf, LamSrc.tys, h4, h5, h6, h7]

theorem innerPairs_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data) :
    innerPairs { R with interps := is } L D = innerPairs R L D := by
  have h : ∀ s : LamSrc, s.facts { R with interps := is } L = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, capDTy_interps, kindClass_congr (R := R) (R' := { R with interps := is }) (L := L)
      (L' := L) rfl rfl rfl]
  have h' : ∀ s : LamSrc, s.tys { R with interps := is } L = s.tys R L := fun s => by
    funext Ts
    simp only [LamSrc.tys, capDTy_interps]
  have hT : innerTerms { R with interps := is } L D = innerTerms R L D := by
    funext s1 s2 Ts U c1 c2 Hs
    unfold innerTerms innerCtx capKTy
    simp only [capDTy_interps, perTy_interps]
    rfl
  funext Ns s1 s2
  simp only [innerPairs, sameBodies_interps, h, h', hT]
  rfl

end Inox.Certify
