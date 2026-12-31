/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.NestClauses
public import Inox.Joined.QuotClasses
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
# The terms that lambdas capture next to quotients

A lambda that the body of a function creates captures terms of the query. The query says what its applications give by
those of a closure of the input, whose captured values are lowered to the values of these terms. `capSyn` gives the kinds
and the types of the terms that have such values by themselves: the variables of the input, and the components and the
fields that the query selects from them, of tuples and of datatypes of one constructor.
-/

namespace Inox.Certify

open Eo SmtEval Smtm
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

/-- The kind of the field `j` of the constructor `c'` of the query in the instance `s`, where the constructors of the input
that are lowered to it there agree on it. -/
def fieldKind (R : InputRead) (L : Link) (s c' : Id) (j : Nat) : Option LK :=
  let ks := (quotTab R L).filterMap fun e =>
    if e.2.2.1 = s ∧ L.ctorAt R e.1 e.2.1 = some c' then some e.2.2.2[j]? else none
  match ks with
  | some k :: ks' => if ks'.all (fun k' => k'.any k.eqB) then some k else none
  | _ => none

/-- The kind and the type of a term, a variable of the query that the link matches with one of the input, or a component
of a tuple or a field of a datatype of one constructor that is selected from such a term. -/
def capSyn (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : SmtTerm → Option (LK × Ty)
  | .UConst s A => R.vars.findSome? fun (x, _) => match L.ctx R x with
    | some (.Variable y, k) => match (queryVars r).lookup y with
      | some T => if s = nm y ∧ A = trT (dataOf r) T then some (k, T) else none
      | none => none
    | _ => none
  | .Apply (.DtSel s dd i j) a => match capSyn R r L es a with
    | some (.tuple ks, .TupleType Ts) => match findTuple (dataOf r) (trTs (dataOf r) Ts), ks[j]?, Ts[j]? with
      | some d, some k, some T => if s = nm d.name ∧ dd = d.decl ∧ i = 0 then some (k, T) else none
      | _, _, _ => none
    | some (.data t, .ADTType n []) => match (dataOf r).find? (·.name == n) with
      | some d => match d.ctors with
        | [(c, fs)] => match fieldKind R L t c j, fs[j]? with
          | some k, some f =>
            if s = nm d.name ∧ dd = d.decl ∧ i = 0 ∧ es.contains t = true then some (k, f.2) else none
          | _, _ => none
        | _ => none
      | none => none
    | _ => none
  | _ => none

section
variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Lowered.Codes} {CT : DCodes}

/-- The component `j` of a tuple is of its kind, and is lowered to that of the lowered tuple. -/
theorem has_vks_nth : ∀ {ks : List LK} {xs us : List Value} {j : Nat} {u : Value} {k : LK},
    Has T Cd (.tuple ks) (.TupleV xs) → VKs K C ks xs us CT → us[j]? = some u → ks[j]? = some k →
      ∃ x, Has T Cd k x ∧ VK K C k x u CT
  | [], _, _, _, _, _, _, _, _, hk => by simp at hk
  | k0 :: ks, xs, us, j, u, k, hx, hv, hu, hk => by
    cases hx with
    | tupleCons h1 h2 =>
    cases us with
    | nil => exact hv.elim
    | cons u0 us =>
      simp only [VKs] at hv
      cases j with
      | zero => cases hu; cases hk; exact ⟨_, h1, hv.1⟩
      | succ j => exact has_vks_nth h2 hv.2 (by simpa using hu) (by simpa using hk)

/-- A tuple of values of the kinds is lowered to one of what these are lowered to. -/
theorem has_vks_of : ∀ {ks : List LK} {us : List Value},
    List.Forall₂ (fun k u => ∃ x, Has T Cd k x ∧ VK K C k x u CT) ks us →
      ∃ xs, Has T Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs us CT
  | [], [], _ => ⟨[], .tupleNil, by simp [VKs]⟩
  | _ :: _, _ :: _, .cons ⟨x, h1, h2⟩ h => by
    obtain ⟨xs, h3, h4⟩ := has_vks_of h
    exact ⟨x :: xs, .tupleCons h1 h3, by simp only [VKs]; exact ⟨h2, h4⟩⟩

theorem vk_tuple_inv {ks : List LK} {w : Value} {us : List Value} (hw : Has T Cd (.tuple ks) w)
    (h : VK K C (.tuple ks) w (.TupleV us) CT) : ∃ xs, w = .TupleV xs ∧ VKs K C ks xs us CT := by
  cases hw with
  | tupleNil => exact ⟨_, rfl, by simpa only [VK] using h⟩
  | tupleCons _ _ => exact ⟨_, rfl, by simpa only [VK] using h⟩
end

section
variable [FunTyping] [ByResults] {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
  {Q : Quots} {es : List Id} {F : Value → Prop}

/-- The fields of the construction that a value of the instance `s` of the input is lowered to are lowerings of values of the
kinds of the fields: of the value, or of the representative of its class. -/
theorem low_fields (H : QuotBase E O R r L Q es F) {s c' : Id} {tps' : List Ty} {w : Value} {us : List Value}
    (hs : es.contains s = true) (hu : Has (L.sig R).kinds (quotVals E O R L es F) (.data s) w)
    (hv : VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) (.data s) w (.ADTV c' tps' us)
      (linkCT O (linkCd O R.program) R L)) :
    ∃ c tps ks xs, L.ctorAt R c tps = some c' ∧ L.ctorKinds R c tps = some (s, ks) ∧
      Has (L.sig R).kinds (quotVals E O R L es F) (.tuple ks) (.TupleV xs) ∧
      VKs (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) ks xs us (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨c1, tps, vs, c2, tps2, tps0, ks, vs', rfl, e, k1, k2, hvs⟩ := vk_data_inv hv
  cases e
  have hB := H.hyps.kinds.eqOk
  obtain ⟨ks1, hc1⟩ : ∃ ks, (L.sig R).cmap.kinds c1 tps = some (s, ks) := by
    cases hu with | data hc _ _ => exact ⟨_, hc⟩
  obtain rfl : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc1 hs).2
  refine ⟨c1, tps0, ks, _, k1, k2, ?_, hvs⟩
  rw [H.hyps.rep]
  cases hf : sort_equality R.program c1 with
  | none =>
    rw [chosenRep_own hf]
    cases hu with | data hc h _ => cases k2.symm.trans hc; exact h
  | some f =>
    obtain ⟨y, -, e2, e3, -⟩ := chosen_spec H.hyps.sound H.hyps.kinds H.hyps.reps H.hyps.laws hs hf hu
    rw [e2]
    cases e3 with | data hc h _ => cases k2.symm.trans hc; exact h

omit [FunTyping] [ByResults] in
theorem fieldKind_spec {s c' : Id} {j : Nat} {k : LK} (h : fieldKind R L s c' j = some k) {c : Id} {tps : List Ty}
    {ks : List LK} (h1 : L.ctorAt R c tps = some c') (h2 : L.ctorKinds R c tps = some (s, ks)) : ks[j]? = some k := by
  unfold fieldKind at h
  dsimp only at h
  have hm : ks[j]? ∈ (quotTab R L).filterMap fun e =>
      if e.2.2.1 = s ∧ L.ctorAt R e.1 e.2.1 = some c' then some e.2.2.2[j]? else none :=
    List.mem_filterMap.mpr ⟨_, quotTab_in R L _ _ _ _ h2, by simp [h1]⟩
  split at h
  swap
  · cases h
  next k0 ks' he =>
  split at h
  swap
  · cases h
  next ha =>
  cases h
  rw [he] at hm
  rcases List.mem_cons.mp hm with hm | hm
  · exact hm
  · have := List.all_eq_true.mp ha _ hm
    cases hj : ks[j]? with
    | none => rw [hj] at this; simp at this
    | some k' => rw [hj] at this; rw [LK.eqB_eq _ _ this]

variable (E O R r L es F) in
/-- The term `u` has in `M` the value of a value of the type `T`, which one of the input of the kind `k` is lowered to. -/
def CapVal (M : SmtModel) (k : LK) (T : Ty) (u : SmtTerm) : Prop :=
  ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
    Has (L.sig R).kinds (quotVals E O R L es F) k w ∧
    VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k w v (linkCT O (linkCd O R.program) R L)

/-- The terms that `capSyn` gives a kind and a type have the values of ones of the input. -/
theorem capSyn_spec {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hD : dataCheck (dataOf r) = true) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) :
    ∀ {u : SmtTerm} {k : LK} {T : Ty}, capSyn R r L es u = some (k, T) → CapVal E O R r L es F M k T u := by
  have hD' := dataOk_of_check hD
  intro u
  fun_induction capSyn R r L es u with
  | case1 s A =>
    intro k T h0
    obtain ⟨⟨x, Tx⟩, -, h⟩ := List.exists_of_findSome?_eq_some h0
    clear h0
    dsimp only at h
    split at h
    swap
    · cases h
    next y k' hctx =>
    split at h
    swap
    · cases h
    next T' hl =>
    split at h
    swap
    · cases h
    next he =>
    obtain ⟨rfl, rfl⟩ := he
    cases h
    obtain ⟨bs, bs1, hb1, hE, -⟩ := H.vars
    cases hb1.symm.trans hbs
    obtain ⟨w, -, hH, v, hv, hev⟩ := hE _ _ _ hctx
    have h1 := hev 1 (by decide)
    rw [fevalA] at h1
    exact ⟨v, w, hEnv _ _ hl v h1, hV _ _ hl v h1, hH, hv⟩
  | case2 s dd i j a ks Ts ha d k0 T0 hj hk hd he ih =>
    intro k T h
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h
    obtain ⟨v, w, h1, h2, h3, h4⟩ := ih ha
    obtain ⟨us, rfl, hus⟩ := hasV_tuple h1
    obtain ⟨xs, rfl, hvs⟩ := vk_tuple_inv h3 h4
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hl := hus.length_eq
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨x, a1, a2⟩ := has_vks_nth h3 hvs hw hk
    exact ⟨us[j], x, Inox.Bridge.forall₂_getElem? hus hw hj,
      eval_sel (tupSorts_spec (findTuple_spec hd).2).2 (by simp [trTs_eq, hl]) hw (h2.trans (trV_tuple hD' hd hus)), a1, a2⟩
  | case5 s dd i j a t n ha d hd c fs hdc k0 f hf hk he ih =>
    intro k T h
    obtain ⟨rfl, rfl, rfl, ht⟩ := he
    cases h
    obtain ⟨v, w, h1, h2, h3, h4⟩ := ih ha
    have hdm := List.mem_of_find?_eq_some hd
    have hn : d.name = n := by simpa using List.find?_some hd
    subst hn
    obtain ⟨c', us, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data h1
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain rfl : d' = d := data_eq_of_name hD'.nodup hd' hdm hname
    rw [hdc] at hi'
    obtain rfl : i' = 0 := by
      have := (List.getElem?_eq_some_iff.mp hi').1
      simpa using this
    cases hi'
    have hlen : us.length = fs.length := by simpa using hvs.length_eq
    have hjl := (List.getElem?_eq_some_iff.mp hf).1
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨c1, tps, ks, xs, b1, b2, b3, b4⟩ := low_fields H.toQuotBase ht h3 h4
    obtain ⟨x, a1, a2⟩ := has_vks_nth b3 b4 hw (fieldKind_spec hk b1 b2)
    exact ⟨us[j], x, Inox.Bridge.forall₂_getElem? hvs hw (by simp [hf]), eval_field hD' hc' hlen hw h2, a1, a2⟩
  | _ => intro k T h; cases h

omit [ByResults] in
/-- A construction of a tuple of terms that have the values of ones of the input has that of a tuple of the input. -/
theorem capTuple_spec [ByResults] (hD : dataCheck (dataOf r) = true) {M : SmtModel} {ks : List LK} {Ts : List Ty} {d : Data}
    (hd : findTuple (dataOf r) (trTs (dataOf r) Ts) = some d) {u : SmtTerm} (hu : smtHead u = .DtCons (nm d.name) d.decl 0)
    (h1 : (smtArgs u).length = Ts.length) (h2 : ks.length = Ts.length)
    (h : ∀ a ∈ (smtArgs u).zip (ks.zip Ts), CapVal E O R r L es F M a.2.1 a.2.2 a.1) :
    CapVal E O R r L es F M (.tuple ks) (.TupleType Ts) u := by
  have hD' := dataOk_of_check hD
  have key : ∀ (us : List SmtTerm) (ks : List LK) (Ts : List Ty), us.length = Ts.length → ks.length = Ts.length →
      (∀ a ∈ us.zip (ks.zip Ts), CapVal E O R r L es F M a.2.1 a.2.2 a.1) →
      ∃ vs, List.Forall₂ (HasV (dataOf r)) vs Ts ∧ us.map (__smtx_model_eval M) = vs.map (trV (dataOf r)) ∧
        List.Forall₂ (fun k u => ∃ x, Has (L.sig R).kinds (quotVals E O R L es F) k x ∧
          VK (L.sig R).cmap (linkCodes E O R.program (linkCd O R.program)) k x u
            (linkCT O (linkCd O R.program) R L)) ks vs := by
    intro us
    induction us with
    | nil =>
      intro ks Ts h1 h2 _
      cases Ts with
      | nil => cases ks with
        | nil => exact ⟨[], .nil, rfl, .nil⟩
        | cons => simp at h2
      | cons => simp at h1
    | cons u us ih =>
      intro ks Ts h1 h2 h
      cases Ts with
      | nil => simp at h1
      | cons T Ts => cases ks with
        | nil => simp at h2
        | cons k ks =>
          obtain ⟨v, w, a1, a2, a3, a4⟩ := h (u, k, T) (by simp)
          obtain ⟨vs, b1, b2, b3⟩ := ih ks Ts (by simpa using h1) (by simpa using h2)
            fun a ha => h a (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ ha)
          exact ⟨v :: vs, .cons a1 b1, by simp [a2, b2], .cons ⟨w, a3, a4⟩ b3⟩
  obtain ⟨vs, b1, b2, b3⟩ := key _ _ _ h1 h2 h
  obtain ⟨xs, c1, c2⟩ := has_vks_of b3
  refine ⟨.TupleV vs, .TupleV xs, ?_, ?_, c1, by simpa only [VK] using c2⟩
  · refine hasV_tuple_of ⟨fragTys_iff.mpr fun T hT => ?_, by simp [hd]⟩ b1
    obtain ⟨v, -, hv⟩ := forall₂_left_of_mem b1.flip T hT
    exact hasV_fragTy hv
  · rw [eval_ctorSpine hD' hu b1 b2, trV_tuple hD' hd b1]

omit [ByResults] in
/-- A conditional of two terms that have the values of ones of the input has one too. -/
theorem capIte_spec [ByResults] {M : SmtModel} {c a b : SmtTerm} (hc : ∃ x, __smtx_model_eval M c = .Boolean x) {k : LK} {T : Ty}
    (h1 : CapVal E O R r L es F M k T a) (h2 : CapVal E O R r L es F M k T b) :
    CapVal E O R r L es F M k T (.ite c a b) := by
  obtain ⟨x, hx⟩ := hc
  have he : __smtx_model_eval M (.ite c a b) = if x = true then __smtx_model_eval M a else __smtx_model_eval M b := by
    simp only [__smtx_model_eval, hx]
    cases x <;> rfl
  cases x with
  | true => obtain ⟨v, w, h1, h2, h3⟩ := h1; exact ⟨v, w, h1, by rw [he]; exact h2, h3⟩
  | false => obtain ⟨v, w, h1, h2, h3⟩ := h2; exact ⟨v, w, h1, by rw [he]; exact h2, h3⟩

end

end Inox.Certify
