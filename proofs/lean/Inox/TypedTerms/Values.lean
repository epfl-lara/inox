/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
public import Inox.Rules.LamMeaning
public import Inox.Rules.Equality
public import Inox.Reached.Sound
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
# The terms that have values of Inox

A value of a model at the sort of a type needs not be that of a value of the type: a real needs not be
a fraction, nor an integer the code of a function value. `valT` gives the conditions under which the
value of a term may not be one of a value of a type (`valT_ok`):

- none, for a term of the sort of a type that reaches no real nor function, in the fields of its
  datatypes neither (`invTy`, `atTy_of_invTy`);
- those that `base` gives, for the variables and the calls of the query;
- those of its parts for an operation whose value is one of Inox where those of its parts are: the
  arithmetic of the reals, but for a division by zero, the constructions of datatypes and tuples, the
  selections of their fields, but for those of another constructor, and the operations of sets and
  maps;
- those of its branches, each where it is taken, for a conditional.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Rules

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! ## The conditions -/

/-- The conditions of the terms `zs`, of the types `Ts`. -/
def valArgs (rec : Ty → SmtTerm → Option (List SmtTerm)) :
    List Ty → List SmtTerm → Option (List SmtTerm)
  | [], [] => some []
  | T :: Ts, z :: zs => (rec T z).bind fun L => (valArgs rec Ts zs).map (L ++ ·)
  | _, _ => none

/-- What `valT` reads: the datatypes, the types of `invTy`, the conditions of the variables and of the
calls, the arguments of the constant maps of a type, and the types of maps of the query. -/
structure ValSig where
  data : List Data
  inv : List Id
  base : Ty → SmtTerm → Option (List SmtTerm)
  cst : Ty → Ty → SmtTerm → Option SmtTerm
  maps : List (Ty × Ty)

/-- The conditions of the term `z`, a selection of a field of the term `a`. -/
def valSel (c : ValSig) (rec : Ty → SmtTerm → Option (List SmtTerm)) (A : Ty) (s : native_String)
    (dd : SmtDatatypeDecl) (i j : Nat) (a : SmtTerm) : Option (List SmtTerm) :=
  match c.data.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
  | none => none
  | some d => match d.ctors[i]? with
    | none => none
    | some (_, fs) => match fs[j]? with
      | none => none
      | some (_, T) =>
        let As := (fs.map Prod.snd).set j A
        if d.tuple then
          if i = 0 ∧ trT c.data (.TupleType As) = .Datatype s dd then rec (.TupleType As) a else none
        else if tyBeq T A then (rec (.ADTType d.name []) a).map
          ((if d.ctors.length = 1 then [] else [.not (.Apply (.DtTester s dd i) a)]) ++ ·)
        else none

/-- The conditions of the construction `z`. -/
def valMk (c : ValSig) (rec : Ty → SmtTerm → Option (List SmtTerm)) (A : Ty) (z : SmtTerm) :
    Option (List SmtTerm) :=
  match smtHead z, A with
  | .DtCons s dd i, .ADTType n [] =>
    match c.data.find? fun d => decide (d.name = n ∧ nm d.name = s ∧ d.decl = dd) with
    | none => none
    | some d => match d.ctors[i]? with
      | none => none
      | some (_, fs) => valArgs rec (fs.map Prod.snd) (smtArgs z)
  | .DtCons s dd 0, .TupleType As =>
    if (kind c.data (.TupleType As)).isSome ∧ trT c.data (.TupleType As) = .Datatype s dd then
      valArgs rec As (smtArgs z) else none
  | _, _ => none

/-- The conditions of the operation `z` on reals, sets, maps and fields. -/
def valOp (c : ValSig) (rec : Ty → SmtTerm → Option (List SmtTerm)) (A : Ty) (z : SmtTerm) :
    Option (List SmtTerm) :=
  let both := fun A a B b => (rec A a).bind fun L => (rec B b).map (L ++ ·)
  match z, A with
  | .ite g a b, A =>
    if __smtx_typeof g = .Bool then (rec A a).bind fun L => (rec A b).map fun L' =>
      L.map (.and g ·) ++ L'.map (.and (.not g) ·)
    else none
  | .Rational _, .RealType => some []
  | .plus a b, .RealType | .neg a b, .RealType | .mult a b, .RealType | .qdiv_total a b, .RealType =>
    both .RealType a .RealType b
  | .qdiv a b, .RealType =>
    (both .RealType a .RealType b).map (.eq b (.Rational 0) :: ·)
  | .uneg a, .RealType | .abs a, .RealType => rec .RealType a
  | .to_real a, .RealType => if __smtx_typeof a = .Int then some [] else none
  | .set_empty T, .SetType B =>
    if (kind c.data (.SetType B)).isSome ∧ T = trT c.data B then some [] else none
  | .set_singleton a, .SetType B => if (kind c.data (.SetType B)).isSome then rec B a else none
  | .set_union a b, .SetType B | .set_inter a b, .SetType B | .set_minus a b, .SetType B =>
    both (.SetType B) a (.SetType B) b
  | .store m k v, .MapType K V => (rec (.MapType K V) m).bind fun L => (both K k V v).map (L ++ ·)
  | .select m k, A => c.maps.findSome? fun p =>
    if tyBeq p.2 A then both (.MapType p.1 A) m p.1 k else none
  | .Apply (.DtSel s dd i j) a, A => valSel c rec A s dd i j a
  | z, .MapType K V => match c.cst K V z with
    | some a => if (kind c.data (.MapType K V)).isSome then rec V a else none
    | none => none
  | _, _ => none

/-- The conditions under which the value of the term may not be one of a value of the type, for a term of
depth `n`. -/
def valT (c : ValSig) : Nat → Ty → SmtTerm → Option (List SmtTerm)
  | 0, _, _ => none
  | n + 1, A, z =>
    if invTy c.inv A && (kind c.data A).isSome &&
        decide (__smtx_typeof z = trT c.data A) then some []
    else (c.base A z).or ((valMk c (valT c n) A z).or (valOp c (valT c n) A z))

/-! ## They are sound -/

section
variable [FunTyping] {D : List Data} {M : SmtModel}

/-- A term of the sort of a type that reaches no real nor function has the value of one of its
values. -/
theorem atTy_of_invTy (hty : LogosTyping) (hw : model_wf M) (hD : DataOk D) {ns : List Id}
    (hns : invData D ns = true) {A : Ty} {z : SmtTerm} (hA : FragTy D A) (hi : invTy ns A = true)
    (hz : __smtx_typeof z = trT D A) : AtTy D M z A := by
  obtain ⟨h1, h2⟩ := canonical_of_typeof hty hw hz (trT_ne hD hA)
  obtain ⟨w, hw, he⟩ := typed_inv_of hD (invClosed_of hns) hA hi h1 h2
  exact ⟨w, hw, he⟩

/-- One of the conditions holds, or `p` does. -/
abbrev Or1 (M : SmtModel) (L : List SmtTerm) (p : Prop) : Prop :=
  (∃ g ∈ L, __smtx_model_eval M g = .Boolean true) ∨ p

theorem Or1.bind {L L' : List SmtTerm} {p q : Prop} (h : Or1 M L p) (f : p → Or1 M L' q) :
    Or1 M (L ++ L') q := by
  rcases h with ⟨g, hg, h⟩ | h
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  · rcases f h with ⟨g, hg, h⟩ | h
    · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
    · exact .inr h

theorem valArgs_ok {rec : Ty → SmtTerm → Option (List SmtTerm)} (hrec : ValsOk D M rec) :
    ∀ {Ts : List Ty} {zs L : List SmtTerm}, valArgs rec Ts zs = some L →
      Or1 M L (∃ vs, List.Forall₂ (HasV D) vs Ts ∧
        zs.map (__smtx_model_eval M) = vs.map (trV D))
  | [], [], _, _ => .inr ⟨[], .nil, rfl⟩
  | [], _ :: _, _, h => by simp [valArgs] at h
  | _ :: _, [], _, h => by simp [valArgs] at h
  | T :: Ts, z :: zs, L, h => by
    simp only [valArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L1, h1, L2, h2, rfl⟩ := h
    refine Or1.bind (hrec _ _ _ h1) fun ⟨v, hv, he⟩ => (valArgs_ok hrec h2).imp_right ?_
    rintro ⟨vs, hvs, hes⟩
    exact ⟨v :: vs, .cons hv hvs, by simp only [List.map_cons, he, hes]⟩

/-- The value of a construction whose arguments have values. -/
theorem eval_mk (hD : DataOk D) {z : SmtTerm} {s : native_String} {dd : SmtDatatypeDecl} {i : Nat}
    (hz : smtHead z = .DtCons s dd i) {vs : List Value} {Ts : List Ty}
    (hvs : List.Forall₂ (HasV D) vs Ts)
    (he : (smtArgs z).map (__smtx_model_eval M) = vs.map (trV D)) :
    __smtx_model_eval M z = applyVs (.DtCons s dd i) (vs.map (trV D)) := by
  conv => lhs; rw [← spine_head_args z, hz]
  rw [eval_spine M _ _ rfl, he]
  refine applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike]) fun a ha => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨T, _, hT⟩ := forall₂_left_of_mem hvs u hu
  exact trV_ne hD hT

theorem valMk_ok (hD : DataOk D) (hF : FoData D) {c : ValSig} (hc : c.data = D)
    {rec : Ty → SmtTerm → Option (List SmtTerm)} (hrec : ValsOk D M rec) :
    ValsOk D M (valMk c rec) := by
  subst hc
  intro A z L h
  unfold valMk at h
  split at h
  · next s dd i n hz =>
    split at h
    · cases h
    next d hd =>
    have hm := List.mem_of_find?_eq_some hd
    have hp := List.find?_some hd
    simp only [decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    split at h
    · cases h
    next cn fs hi =>
    refine (valArgs_ok hrec h).imp_right fun ⟨vs, hvs, he⟩ => ?_
    have hfc := findCtor_of hD hm hi
    exact ⟨.ADTV cn [] vs, hasV_adt hfc hvs, by
      rw [eval_mk hD hz hvs he]; simp only [trV, hfc, trVs_eq]⟩
  · next s dd As hz =>
    split at h
    swap
    · cases h
    next hk =>
    have hT := fragTy_of_kind hF hk.1
    obtain ⟨-, d, hf, -, -, hT'⟩ := fragTy_tuple hT
    have h2 := hk.2
    rw [hT'] at h2
    cases h2
    exact (valArgs_ok hrec h).imp_right fun ⟨vs, hvs, he⟩ => ⟨.TupleV vs, hasV_tuple_of hT hvs, by
      rw [eval_mk hD hz hvs he, trV_tuple hD hf hvs]⟩
  · cases h

theorem valSel_ok (hD : DataOk D) {c : ValSig} (hc : c.data = D)
    {rec : Ty → SmtTerm → Option (List SmtTerm)} (hrec : ValsOk D M rec) {A : Ty} {s : native_String}
    {dd : SmtDatatypeDecl} {i j : Nat} {a : SmtTerm} {L : List SmtTerm}
    (h : valSel c rec A s dd i j a = some L) :
    Or1 M L (AtTy D M (.Apply (.DtSel s dd i j) a) A) := by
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
    exact ⟨_, forall₂_getElem? hvs hw1 (by simp [hlt]), eval_tupSel hD he hw hT hw1⟩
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
      refine .inr ⟨v, forall₂_getElem? hvs hv (by simp [hj]), ?_⟩
      simp only [__smtx_model_eval, he]
      exact hs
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

/-- A real that is a fraction is that of a value. -/
theorem atTy_real {z : SmtTerm} (q : ℚ) (h : __smtx_model_eval M z = .Real (q : ℝ)) :
    AtTy D M z .RealType :=
  ⟨.RealV q.num q.den, hasV_real_of q, by rw [h]; simp only [trV, ratOf_num_den, native_rat_to_real]⟩

theorem real_of_atTy {z : SmtTerm} (h : AtTy D M z .RealType) :
    ∃ q : ℚ, __smtx_model_eval M z = .Real (q : ℝ) := by
  obtain ⟨w, hw, he⟩ := h
  obtain ⟨q, rfl⟩ := hasV_real hw
  exact ⟨q, by rw [he]; simp only [trV, ratOf_num_den, native_rat_to_real]⟩

/-- The operations of two reals, where the second isn't zero for a division. -/
theorem atTy_arith {a b z : SmtTerm} (ha : AtTy D M a .RealType) (hb : AtTy D M b .RealType)
    (hz : z = .plus a b ∨ z = .neg a b ∨ z = .mult a b ∨ z = .qdiv_total a b ∨
      z = .qdiv a b ∧ __smtx_model_eval M (.eq b (.Rational 0)) ≠ .Boolean true) :
    AtTy D M z .RealType := by
  obtain ⟨p, hp⟩ := real_of_atTy ha
  obtain ⟨q, hq⟩ := real_of_atTy hb
  rcases hz with rfl | rfl | rfl | rfl | ⟨rfl, h0⟩
  · exact atTy_real (p + q) (by
      simp [__smtx_model_eval, hp, hq, __smtx_model_eval_plus, native_rplus])
  · exact atTy_real (p - q) (by
      simp [__smtx_model_eval, hp, hq, __smtx_model_eval__, native_rplus, native_rneg,
        sub_eq_add_neg])
  · exact atTy_real (p * q) (by
      simp [__smtx_model_eval, hp, hq, __smtx_model_eval_mult, native_rmult])
  · exact atTy_real (p / q) (by
      simp [__smtx_model_eval, hp, hq, __smtx_model_eval_qdiv_total, native_rdiv_total])
  · have hq0 : (q : ℝ) ≠ 0 := fun h => h0 (by
      simp [__smtx_model_eval, hq, h, __smtx_model_eval_eq, native_veq, native_rat_to_real])
    exact atTy_real (p / q) (by
      simp [__smtx_model_eval, hp, hq, __smtx_to_real_coerce, __smtx_model_eval_eq, native_veq,
        native_mk_real, hq0, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
        native_rdiv_total])

/-- The operations of two sets. -/
theorem atTy_setOp (hD : DataOk D) {a b z : SmtTerm} {B : Ty} (ha : AtTy D M a (.SetType B))
    (hb : AtTy D M b (.SetType B))
    (hz : z = .set_union a b ∨ z = .set_inter a b ∨ z = .set_minus a b) :
    AtTy D M z (.SetType B) := by
  obtain ⟨v, hv, hea⟩ := ha
  obtain ⟨w, hw, heb⟩ := hb
  have hE : SetEl D B := (hasV_fragTy hv).2
  obtain ⟨B1, xs, rfl, hB1, hB, hxs⟩ := hasV_set hv
  obtain ⟨B2, ys, rfl, hB2, -, hys⟩ := hasV_set hw
  rw [trV_retag xs hB1 hB] at hea
  rw [trV_retag ys hB2 hB] at heb
  rcases hz with rfl | rfl | rfl
  · have hm : ∀ x ∈ xs ++ ys, HasV D x B := fun x hx =>
      (List.mem_append.mp hx).elim (hxs x) (hys x)
    exact ⟨.SetV B (xs ++ ys), hasV_set_of hB hE hm, by
      simp only [__smtx_model_eval, hea, heb]
      exact trV_union hD hB hxs hys hm fun w => by simp only [List.map_append, List.mem_append]⟩
  · exact ⟨_, hasV_set_of hB hE fun x hx => hxs x (List.mem_filter.mp hx).1, by
      simp only [__smtx_model_eval, hea, heb]
      exact trV_inter hD hB hxs hys⟩
  · exact ⟨_, hasV_set_of hB hE fun x hx => hxs x (List.mem_filter.mp hx).1, by
      simp only [__smtx_model_eval, hea, heb]
      exact trV_minus hD hB hxs hys⟩

/-- The value of a map at a key. -/
theorem atTy_select (hD : DataOk D) {m k : SmtTerm} {A B : Ty} (hm : AtTy D M m (.MapType A B))
    (hk : AtTy D M k A) : AtTy D M (.select m k) B := by
  obtain ⟨v, hv, hem⟩ := hm
  obtain ⟨x, hx, hex⟩ := hk
  obtain ⟨A', B', xs, d, rfl, hA', -, hA, -, hkA, hd, hxs⟩ := hasV_map hv
  rw [trV_map_retag (B := B) xs d hA' hA] at hem
  exact ⟨_, (getE_props hd hxs A B).1, by
    simp only [__smtx_model_eval, hem, hex]
    exact trV_select_ok hD hA hkA hd hxs hx⟩

/-- The store of a value at a key of a map. -/
theorem atTy_store (hD : DataOk D) {m k v : SmtTerm} {A B : Ty} (hm : AtTy D M m (.MapType A B))
    (hk : AtTy D M k A) (hv : AtTy D M v B) : AtTy D M (.store m k v) (.MapType A B) := by
  obtain ⟨w, hw, hem⟩ := hm
  obtain ⟨x, hx, hex⟩ := hk
  obtain ⟨y, hy, hey⟩ := hv
  have hE := (hasV_fragTy hw).2.2.2
  obtain ⟨A', B', xs, d, rfl, hA', -, hA, hB, hkA, hd, hxs⟩ := hasV_map hw
  rw [trV_map_retag (B := B) xs d hA' hA] at hem
  have hys : ∀ e ∈ MapEntry.MapEntry x y :: xs, HasV D (entKey e) A ∧ HasV D (entVal e) B :=
    fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hx, hy⟩
      · exact hxs e he
  exact ⟨_, hasV_map_of hA hB hkA hE.1 hE.2.1 hE.2.2 hd hys, by
    simp only [__smtx_model_eval, hem, hex, hey]
    exact trV_store_ok hD hA hkA hd hxs hys hx hy fun _ _ => rfl⟩

/-- A constant map of a type has the value of its argument. -/
def CstOk (D : List Data) (M : SmtModel) (cst : Ty → Ty → SmtTerm → Option SmtTerm) : Prop :=
  ∀ A B z a, cst A B z = some a → ∀ v, HasV D v B → __smtx_model_eval M a = trV D v →
    __smtx_model_eval M z = trV D (.MapV A B [] v)

theorem valOp_ok (hty : LogosTyping) (hw : model_wf M) (hD : DataOk D) (hF : FoData D) {c : ValSig}
    (hc : c.data = D) (hcst : CstOk D M c.cst) {rec : Ty → SmtTerm → Option (List SmtTerm)}
    (hrec : ValsOk D M rec) : ValsOk D M (valOp c rec) := by
  intro A z L h
  have both : ∀ {A a B b L}, ((rec A a).bind fun L => (rec B b).map (L ++ ·)) = some L →
      Or1 M L (AtTy D M a A ∧ AtTy D M b B) := by
    intro A a B b L h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L1, h1, L2, h2, rfl⟩ := h
    exact Or1.bind (hrec _ _ _ h1) fun ha => (hrec _ _ _ h2).imp_right fun hb => ⟨ha, hb⟩
  unfold valOp at h
  simp only at h
  split at h
  · next g a b A =>
    split at h
    swap
    · cases h
    next hg =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨L1, h1, L2, h2, rfl⟩ := h
    obtain ⟨t, hgt⟩ := Inox.Extend.eval_bool hty hw hg
    cases t with
    | true =>
      rcases hrec _ _ _ h1 with ⟨x, hx, hxt⟩ | ⟨v, hv, he⟩
      · exact .inl ⟨_, List.mem_append_left _ (List.mem_map_of_mem hx), by
          simp only [__smtx_model_eval, hgt, hxt]; rfl⟩
      · exact .inr ⟨v, hv, by simp only [__smtx_model_eval, hgt, he, __smtx_model_eval_ite]⟩
    | false =>
      rcases hrec _ _ _ h2 with ⟨x, hx, hxt⟩ | ⟨v, hv, he⟩
      · exact .inl ⟨_, List.mem_append_right _ (List.mem_map_of_mem hx), by
          simp only [__smtx_model_eval, hgt, hxt]; rfl⟩
      · exact .inr ⟨v, hv, by simp only [__smtx_model_eval, hgt, he, __smtx_model_eval_ite]⟩
  · next q => exact .inr (atTy_real q (by simp only [__smtx_model_eval, native_rat_to_real]))
  · exact (both h).imp_right fun h => atTy_arith h.1 h.2 (.inl rfl)
  · exact (both h).imp_right fun h => atTy_arith h.1 h.2 (.inr (.inl rfl))
  · exact (both h).imp_right fun h => atTy_arith h.1 h.2 (.inr (.inr (.inl rfl)))
  · exact (both h).imp_right fun h => atTy_arith h.1 h.2 (.inr (.inr (.inr (.inl rfl))))
  · next a b =>
    obtain ⟨L1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases both h1 with ⟨g, hg, h⟩ | h
    · exact .inl ⟨g, .tail _ hg, h⟩
    by_cases h0 : __smtx_model_eval M (.eq b (.Rational 0)) = .Boolean true
    · exact .inl ⟨_, .head _, h0⟩
    · exact .inr (atTy_arith h.1 h.2 (.inr (.inr (.inr (.inr ⟨rfl, h0⟩)))))
  · refine (hrec _ _ _ h).imp_right fun h => ?_
    obtain ⟨q, hq⟩ := real_of_atTy h
    exact atTy_real (-q) (by simp [__smtx_model_eval, hq, __smtx_model_eval_uneg, native_rneg])
  · refine (hrec _ _ _ h).imp_right fun h => ?_
    obtain ⟨q, hq⟩ := real_of_atTy h
    exact atTy_real |q| (by simp [__smtx_model_eval, hq, __smtx_model_eval_abs, native_rabs])
  · split at h
    swap
    · cases h
    next a ht =>
    obtain ⟨i, hi⟩ := int_value_canonical (canonical_of_typeof hty hw ht (by simp)).1
    exact .inr (atTy_real i (by
      simp [__smtx_model_eval, hi, __smtx_model_eval_to_real, native_int_to_real]))
  · split at h
    swap
    · cases h
    next T B hk =>
    obtain ⟨hk, rfl⟩ := hk
    subst hc
    have hT := fragTy_of_kind hF hk
    refine .inr ⟨.SetV B [], hasV_set_of hT.1 hT.2 (by simp), ?_⟩
    rw [eval_set_empty]
    simp only [trV, trVl, erase_frag hT.1]
    rfl
  · split at h
    swap
    · cases h
    next a B hk =>
    subst hc
    have hT := fragTy_of_kind hF hk
    refine (hrec _ _ _ h).imp_right fun ⟨v, hv, he⟩ =>
      ⟨.SetV B [v], hasV_set_of hT.1 hT.2 (by simpa using hv), ?_⟩
    simp only [__smtx_model_eval, he]
    exact trV_singleton hD hv
  · exact (both h).imp_right fun h => atTy_setOp hD h.1 h.2 (.inl rfl)
  · exact (both h).imp_right fun h => atTy_setOp hD h.1 h.2 (.inr (.inl rfl))
  · exact (both h).imp_right fun h => atTy_setOp hD h.1 h.2 (.inr (.inr rfl))
  · simp only [Option.bind_eq_some_iff (x := rec (.MapType _ _) _), Option.map_eq_some_iff] at h
    obtain ⟨L1, h1, L2, h2, rfl⟩ := h
    exact Or1.bind (hrec _ _ _ h1) fun hm => (both h2).imp_right fun h => atTy_store hD hm h.1 h.2
  · obtain ⟨p, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · exact (both h).imp_right fun h => atTy_select hD h.1 h.2
    · cases h
  · exact valSel_ok hD hc hrec h
  · split at h
    swap
    · cases h
    next K V _ _ _ _ _ a ha =>
    split at h
    swap
    · cases h
    next hk =>
    subst hc
    have hT := fragTy_of_kind hF hk
    simp only [FragTy] at hT
    exact (hrec _ _ _ h).imp_right fun ⟨v, hv, he⟩ => ⟨.MapV K V [] v,
      hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2 hv (by simp), hcst _ _ _ _ ha v hv he⟩
  · cases h

/-- The value of a term is one of the type, unless a condition of `valT` holds. -/
theorem valT_ok (hty : LogosTyping) (hw : model_wf M) (hD : DataOk D) (hF : FoData D) {c : ValSig}
    (hc : c.data = D) (hinv : invData D c.inv = true) (hbase : ValsOk D M c.base)
    (hcst : CstOk D M c.cst) : ∀ n, ValsOk D M (valT c n)
  | 0 => fun _ _ _ h => by cases h
  | n + 1 => by
    have ih := valT_ok hty hw hD hF hc hinv hbase hcst n
    intro A z L h
    unfold valT at h
    split at h
    · next hb =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      subst hc
      exact .inr (atTy_of_invTy hty hw hD hinv (fragTy_of_kind hF hb.1.2) hb.1.1 hb.2)
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact hbase _ _ _ h
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact valMk_ok hD hF hc ih _ _ _ h
      · exact valOp_ok hty hw hD hF hc hcst ih _ _ _ h

end

/-! ## The terms of a query -/

/-- The types of maps in a type. -/
def mapTys : Ty → List (Ty × Ty)
  | .MapType A B => (A, B) :: mapTys A ++ mapTys B
  | .SetType A => mapTys A
  | .TupleType Ts => mapTysL Ts
  | _ => []
where
  /-- `mapTys` of each type. -/
  mapTysL : List Ty → List (Ty × Ty)
    | [] => []
    | T :: Ts => mapTys T ++ mapTysL Ts

/-- The conditions of the terms that have values of the types of the query: none for the variables, and
that a call isn't made for the calls `J`. -/
def baseVal (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (J : List (SmtTerm × SmtTerm))
    (T : Ty) (u : SmtTerm) : Option (List SmtTerm) :=
  if Γ.any fun z => decide (u = .UConst (nm z.1) (trT D T)) &&
      match Γ.lookup z.1 with
      | some T' => tyBeq T' T
      | none => false then some []
  else (J.find? fun j => decide (j.2 = u) && decide (__smtx_typeof j.1 = .Bool) &&
      S.any fun s => tyBeq s.ret T && decide (smtHead u = .UConst (nm s.name) (s.toDef D).ty)).map
        fun j => if j.1 = .Boolean true then [] else [.not j.1]

/-- The conditions of the terms of a query of the variables `Γ`, of which the calls `J` have values where
their guards hold, and whose functions of `consts` give the constant maps. -/
def queryVals (D : List Data) (S : List Sig) (consts : Id → Option (Ty × Ty)) (Γ : List (Id × Ty))
    (J : List (SmtTerm × SmtTerm)) : ValSig :=
  { data := D, inv := invDatas D, base := baseVal D S Γ J, cst := constArg D S consts,
    maps := ((Γ.map Prod.snd ++ S.flatMap (fun s => s.ret :: s.params.map Prod.snd) ++
      D.flatMap fun d => d.ctors.flatMap fun k => k.2.map Prod.snd).flatMap mapTys).foldl
        (fun l p => if l.any fun q => tyBeq p.1 q.1 && tyBeq p.2 q.2 then l else p :: l) [] }

/-- The conditions of the terms of a query, to a depth that its terms rarely have. -/
abbrev ValSig.vals (c : ValSig) : Ty → SmtTerm → Option (List SmtTerm) := valT c 64

section
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The constants of the variables of `Γ` have values of their types. -/
def ConstsOk (D : List Data) (Γ : List (Id × Ty)) (M : SmtModel) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∃ v, HasV D v T ∧ __smtx_model_eval M (.UConst (nm x) (trT D T)) = trV D v

theorem constsOk_of {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hEnv : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hB : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) : ConstsOk D Γ M :=
  fun x T h => let ⟨v, hv⟩ := hB x T h
    ⟨v, hEnv x T h v hv, hV x T h v hv⟩

theorem baseVal_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) (hΓ : ConstsOk D Γ M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) : ValsOk D M (baseVal D S Γ J) := by
  intro T u L h
  unfold baseVal at h
  split at h
  · next hc =>
    obtain ⟨z, -, hz⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨hu, hz⟩ := hz
    split at hz
    · next T' hT' =>
      cases tyBeq_eq _ _ hz
      obtain ⟨v, hv, he⟩ := hΓ _ _ hT'
      exact .inr ⟨v, hv, by rw [hu]; exact he⟩
    · cases hz
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  have hjm := List.mem_of_find?_eq_some hj
  have hjs := List.find?_some hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hjs
  obtain ⟨⟨rfl, hb⟩, s, hs, hsT, hsu⟩ := hjs
  obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hw hb
  cases b with
  | false =>
    left
    split
    · next h => rw [h] at hb; simp [__smtx_model_eval] at hb
    · exact ⟨_, List.mem_singleton_self _, by simp only [__smtx_model_eval, hb]; rfl⟩
  | true =>
    obtain ⟨s', hs', us, vs, hc, hus, hvs, n, a, hres⟩ := hJ j hjm hb
    rw [hc, smtHead_spine] at hsu
    cases sig_eq_of_name hS.nodup hs' hs (nm_inj (uconst_inj hsu))
    refine .inr ⟨a, tyBeq_eq _ _ hsT ▸ sres_hasV hO hty hS hP hs hvs hres, ?_⟩
    rw [hc, eval_spine _ _ _ rfl, hus]
    exact eval_of_sres hC hs hvs hres

/-- The terms of a query have values of the types, unless a condition of `queryVals` holds, where the constants of
`Γ` have values of theirs. -/
theorem queryVals_consts [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) (hΓ : ConstsOk D Γ M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {consts : Id → Option (Ty × Ty)}
    (hcst : ∀ g K V, consts g = some (K, V) → G g = some (constG K V)) :
    ValsOk D M (queryVals D S consts Γ J).vals :=
  valT_ok hty hw hS.data hF rfl (invDatas_ok D)
    (baseVal_ok hO hty hS hP hw hC hΓ hJ)
    (fun _ _ _ _ h => constArg_ok hcst (hC 1) h) 64

/-- `queryVals_consts` for the variables of a query. -/
theorem queryVals_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) (hEnv : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hB : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {consts : Id → Option (Ty × Ty)}
    (hcst : ∀ g K V, consts g = some (K, V) → G g = some (constG K V)) :
    ValsOk D M (queryVals D S consts Γ J).vals :=
  queryVals_consts hO hty hS hF hP hw hC (constsOk_of hEnv hV hB) hJ hcst

end

end Inox.TypedTerms
