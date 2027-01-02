/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.AppParts
public import Inox.Certify.PartLink
public import Inox.Certify.SetClauses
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
# The elements of the sets that a query reads

The solver unfolds the typing of a set into that of an element of it, `map_diff a ∅`, and that of the others,
`a \ {map_diff a ∅}`. What the values of the input are lowered to holds, at any depth, classes of quotients that are
their own and values of sorts that satisfy the invariants of these, also inside of the elements of its sets
(`GoodReach`). `elemClausesWith` states both of the terms of the steps that are elements of sets, or parts of these:
`goodTy` gives the types of such terms from those of the variables and of the applications of function values, through
selections, the elements that the steps choose of a set, sets without an element, and the symbols that the steps
define as such terms, with the tests that they are under. `elemPartsX` gives the clauses for the link of an input, and
`elemPartsX_holds` proves them.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (PartOf)

/-- The value `w`, of the type `U`, is inside of the value `v` of the type `T`: a part of it (`PartOf`), or a part of an
element of a set that is inside of it. -/
inductive Inside (D : List Data) (v : Value) (T : Ty) : Value → Ty → Prop
  | self : Inside D v T v T
  | field {c : Id} {us : List Value} {d : Data} {i j : Nat} {fs : List (Id × Ty)} {w : Value} {f : Id × Ty}
      (h : Inside D v T (.ADTV c [] us) (.ADTType d.name [])) (hc : findCtor D c = some (d, i, fs))
      (hw : us[j]? = some w) (hf : fs[j]? = some f) : Inside D v T w f.2
  | comp {us : List Value} {Ts : List Ty} {j : Nat} {w : Value} {U : Ty}
      (h : Inside D v T (.TupleV us) (.TupleType Ts)) (hw : us[j]? = some w) (hU : Ts[j]? = some U) : Inside D v T w U
  | elem {B : Ty} {xs : List Value} {w : Value} {U : Ty}
      (h : Inside D v T (.SetV B xs) (.SetType U)) (hw : w ∈ xs) : Inside D v T w U

theorem Inside.trans {D : List Data} {v : Value} {T : Ty} {w : Value} {U : Ty} (h : Inside D v T w U)
    {x : Value} {X : Ty} (h' : Inside D w U x X) : Inside D v T x X := by
  induction h' with
  | self => exact h
  | field _ hc hw hf ih => exact .field ih hc hw hf
  | comp _ hw hU ih => exact .comp ih hw hU
  | elem _ hw ih => exact .elem ih hw

theorem Inside.of_part {D : List Data} {v : Value} {T : Ty} {w : Value} {U : Ty} (h : PartOf D v T w U) :
    Inside D v T w U := by
  induction h with
  | self => exact .self
  | field _ hc hw hf ih => exact .field ih hc hw hf
  | comp _ hw hU ih => exact .comp ih hw hU

/-- A value inside of a value of a type is of its type. -/
theorem hasV_inside [FunTyping] {D : List Data} {v : Value} {T : Ty} (hT : HasV D v T) {w : Value} {U : Ty}
    (h : Inside D v T w U) : HasV D w U := by
  induction h with
  | self => exact hT
  | field _ hc hw hf ih => exact Inox.Joined.hasV_field ih hc hw hf
  | comp _ hw hU ih => exact Inox.Joined.hasV_comp ih hw hU
  | elem _ hw ih =>
    obtain ⟨_, _, e, -, -, hxs⟩ := hasV_set ih
    cases e
    exact hxs _ hw

/-- A value inside of a set, but for the set, is inside of one of its elements. -/
theorem inside_set {D : List Data} {B : Ty} {xs : List Value} {E : Ty} {w : Value} {U : Ty}
    (h : Inside D (.SetV B xs) (.SetType E) w U) : (w = .SetV B xs ∧ U = .SetType E) ∨ ∃ x ∈ xs, Inside D x E w U := by
  generalize hv : Value.SetV B xs = v at h
  generalize hT : Ty.SetType E = T at h
  induction h with
  | self => subst hv hT; exact .inl ⟨rfl, rfl⟩
  | field _ hc hw hf ih =>
    rcases ih with ⟨h, -⟩ | ⟨x, hx, h⟩
    · cases hv; cases h
    · exact .inr ⟨x, hx, .field h hc hw hf⟩
  | comp _ hw hU ih =>
    rcases ih with ⟨h, -⟩ | ⟨x, hx, h⟩
    · cases hv; cases h
    · exact .inr ⟨x, hx, .comp h hw hU⟩
  | elem _ hw ih =>
    rcases ih with ⟨h, h'⟩ | ⟨x, hx, h⟩
    · subst hv hT
      cases h; cases h'
      exact .inr ⟨_, hw, .self⟩
    · exact .inr ⟨x, hx, .elem h hw⟩

variable (D : List Data) in
/-- `P` holds of the values of datatypes that are inside of the value `v` of the type `T`. -/
def GoodInside (P : Value → Id → Prop) (v : Value) (T : Ty) : Prop :=
  ∀ w d, Inside D v T w (.ADTType d []) → P w d

section Check
variable (D : List Data)

/-- The term that `t` selects a part of. -/
def selBase : SmtTerm → SmtTerm
  | .Apply (.DtSel _ _ _ _) a => selBase a
  | t => t

/-- Whether the term is an element that the steps choose of a set, or selects a part of one, by the definitions
`defs`. -/
def usesElem (defs : List (SmtTerm × SmtTerm)) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, t => match selBase t with
    | .map_diff _ (.set_empty _) => true
    | .set_minus a (.set_singleton _) => usesElem defs n a
    | .UConst s A => defs.any fun p => decide (p.1 = .UConst s A) && usesElem defs n p.2
    | _ => false

/-- The type of a term, with the tests that it is under: of one that `B` gives a type, a selection from such a term, an
element chosen of a set that is one, such a set without an element, or a symbol that `defs` defines as one, at most `n`
steps away. -/
def goodTy (B : SmtTerm → Option (List SmtTerm × Ty)) (defs : List (SmtTerm × SmtTerm)) :
    Nat → SmtTerm → Option (List SmtTerm × Ty)
  | 0, _ => none
  | n + 1, t => match t with
    | .Apply (.DtSel s dd i j) a =>
      let b := selBase a
      match goodTy B defs n b with
      | some (gs, T) => (rootTy D (symTy [b] T) (.Apply (.DtSel s dd i j) a)).map fun p => (gs ++ p.1, p.2)
      | none => none
    | .map_diff a (.set_empty A) => match goodTy B defs n a with
      | some (gs, .SetType E) => if A = trT D E then some (.not (.eq a (.set_empty A)) :: gs, E) else none
      | _ => none
    | .set_minus a (.set_singleton e) => match goodTy B defs n a with
      | some (gs, .SetType E) =>
        if valTyB D E && decide (__smtx_typeof e = trT D E) then some (gs, .SetType E) else none
      | _ => none
    | t => (B t).or (defs.findSome? fun p => if p.1 = t then goodTy B defs n p.2 else none)

/-- The elements of sets, and the parts of these, among the terms `ts` that are of the quotient `q`, with their tests. -/
def goodItems (B : SmtTerm → Option (List SmtTerm × Ty)) (defs : List (SmtTerm × SmtTerm)) (q : ClassSig)
    (k : ClassShape) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.filterMap fun t => match goodTy D B defs 100 t with
    | some (gs, T) => if tyBeq T (.ADTType q.d []) then some (gs, t, k.sel t) else none
    | none => none

/-- The type that `Rs` gives the term, with its tests. -/
def elemMemTy (Rs : List (SmtTerm × List SmtTerm × Ty)) (t : SmtTerm) : Option (List SmtTerm × Ty) :=
  Rs.findSome? fun p => if p.1 = t then some p.2 else none

/-- The terms that one of `ts` states to be in a set that `goodTy` gives a type, with the type of its elements, under
this statement and the tests of the set. -/
def memTys (B : SmtTerm → Option (List SmtTerm × Ty)) (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) :
    List (SmtTerm × List SmtTerm × Ty) :=
  ts.filterMap fun t => match t with
    | .set_member e a => match goodTy D B defs 100 a with
      | some (gs, .SetType E) =>
        if valTyB D E && decide (__smtx_typeof e = trT D E) && decide (__smtx_typeof t = .Bool) then
          some (e, .set_member e a :: gs, E) else none
      | _ => none
    | _ => none

/-- The calls among the terms `ts` of the invariants `is` on the terms that `u` accepts. -/
def goodInvs (S : List Sig) (B : SmtTerm → Option (List SmtTerm × Ty)) (defs : List (SmtTerm × SmtTerm))
    (u : SmtTerm → Bool) (is : List (Id × Id)) (ts : List SmtTerm) : List SmtTerm :=
  let is := is.filterMap fun (i, d) => (S.find? fun s => s.name == i && !s.prop &&
    tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [.ADTType d []])).map (·, d)
  ts.filterMap fun t => match t with
    | .Apply f a => match is.find? fun p => decide (f = ClassShape.head D p.1) with
      | some (_, d) => if u a && decide (__smtx_typeof (.Apply f a) = .Bool) then
          match goodTy D B defs 100 a with
          | some (gs, T') => if tyBeq T' (.ADTType d []) then some (impsOf gs (.Apply f a)) else none
          | none => none
        else none
      | none => none
    | _ => none

/-- The clauses of the elements of sets, and of the parts of these, among the terms `ts`: those of the quotients `qs` are
their own classes, and those of the datatypes of `is` satisfy the invariants of these. -/
def elemClausesWith (S : List Sig) (Γ : List (Id × Ty)) (B : SmtTerm → Option (List SmtTerm × Ty)) (qs : List ClassSig)
    (is : List (Id × Id)) (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) : List SmtTerm :=
  if dataCheck D then
    let us := ts.filter (usesElem defs 100)
    let ms := memTys D B defs ts
    if us.isEmpty && ms.isEmpty then [] else
      -- the terms that are in sets, each with the parts that the steps select of it
      let ms := ms.map fun m => (m, ts.filter fun t => selBase t = m.1)
      goodInvs D S B defs (usesElem defs 100) is ts ++
        (ms.flatMap fun m => goodInvs D S (elemMemTy [m.1]) [] (fun a => selBase a = m.1.1) is ts) ++ qs.flatMap fun q => match classShape D S q with
        | none => []
        | some k =>
          let es := goodItems D B defs q k us ++ ms.flatMap fun m => goodItems D (elemMemTy [m.1]) [] q k m.2
          if es.isEmpty then [] else itemClauses D k es (es ++ testedItems D q k Γ [] ts)
  else []

/-- The types that `Rs` gives the terms of the applications of function values, under their guards. -/
def appTy (Rs : List (SmtTerm × List SmtTerm × Ty)) (t : SmtTerm) : Option (List SmtTerm × Ty) :=
  Rs.findSome? fun p => if p.2.1.any fun u => decide (u = t) then some (guardTests p.1, p.2.2) else none

end Check

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {I : Value → Id → Prop} {M : SmtModel}

variable (D M I) in
/-- The tests are Booleans, and where they hold the term has a value of the type that `I` holds inside of. -/
def GoodTerm (t : SmtTerm) (gs : List SmtTerm) (T : Ty) : Prop :=
  (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
    ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      ∃ v, HasV D v T ∧ GoodInside D I v T ∧ __smtx_model_eval M t = trV D v)

/-- The element that Logos chooses of a set that isn't empty is one of its elements. -/
theorem eval_chosen (hD : DataOk D) (hw : model_wf M) {a : SmtTerm} {B E : Ty} {xs : List Value}
    (h1 : HasV D (.SetV B xs) (.SetType E)) (h3 : __smtx_model_eval M a = trV D (.SetV B xs))
    (hne : __smtx_model_eval M (.not (.eq a (.set_empty (trT D E)))) = .Boolean true) :
    ∃ y ∈ xs, __smtx_model_eval M (.map_diff a (.set_empty (trT D E))) = trV D y := by
  obtain ⟨m, hm⟩ : ∃ m, trV D (.SetV B xs) = .Set m := ⟨_, by rw [trV]⟩
  have hem := h3.trans hm
  have h0 : m ≠ .default (trT D E) (.Boolean false) := fun h0 => by
    have : __smtx_model_eval M (.eq a (.set_empty (trT D E))) = .Boolean true := by
      show __smtx_model_eval_eq _ _ = _
      rw [hem, h0, Inox.TypedTerms.eval_set_empty]
      exact Inox.Fresh.eval_eq_self _
    have hn : __smtx_model_eval M (.not (.eq a (.set_empty (trT D E)))) = .Boolean false := by
      show __smtx_model_eval_not (__smtx_model_eval M (.eq a _)) = _
      rw [this]; rfl
    exact absurd (hn.symm.trans hne) (by simp)
  have hag := agrees_trV hD M.usortDom _ _ h1
  have h := choose_mem hw.2.2.2 (hm ▸ hag.1) (hm ▸ hag.2) h0
  obtain ⟨_, _, e', hB, -, -⟩ := hasV_set h1
  cases e'
  rw [trV, trVl_eq, hB, SmtValue.Set.injEq] at hm
  subst hm
  obtain ⟨y, hy, h⟩ := List.mem_map.mp (Inox.TypedTerms.mem_of_setOf h)
  exact ⟨y, hy, (Inox.TypedTerms.eval_choose (T := trT D E) hem).trans h.symm⟩

/-- The terms that `goodTy` gives a type are good where those of `B` are. -/
theorem goodTy_sound (hty : LogosTyping) (hD : dataCheck D = true) (hw : model_wf M)
    {B : SmtTerm → Option (List SmtTerm × Ty)} (hB : ∀ t gs T, B t = some (gs, T) → GoodTerm D I M t gs T)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm) (T : Ty), goodTy D B defs n t = some (gs, T) → GoodTerm D I M t gs T
  | 0, _, _, _, h => by simp [goodTy] at h
  | n + 1, t, gs, T, h => by
    have ih := goodTy_sound hty hD hw hB hdefs n
    have hD' := dataOk_of_check hD
    unfold goodTy at h
    split at h
    · next s dd i j a =>
      dsimp only at h
      split at h
      swap
      · cases h
      next gs1 T1 h1 =>
      obtain ⟨⟨gs2, T2⟩, h2, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨g1, g2⟩ := ih _ _ _ h1
      refine ⟨fun g hg => (List.mem_append.mp hg).elim (g1 g) (rootTy_tests _ h2 g), fun hg => ?_⟩
      obtain ⟨v, a1, a2, a3⟩ := g2 fun g h => hg g (List.mem_append_left _ h)
      have hs : ∀ u U, symTy [selBase a] T1 u = some U →
          ∃ v, HasV D v U ∧ GoodInside D I v U ∧ __smtx_model_eval M u = trV D v := by
        intro u U h
        unfold symTy at h
        split at h
        · next hm =>
          cases h
          simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hm
          exact ⟨v, a1, a2, hm ▸ a3⟩
        · cases h
      obtain ⟨T0, v0, w, b1, b2, b3, b4⟩ := (rootTy_sound hD' hs _ h2).2 fun g h => hg g (List.mem_append_right _ h)
      exact ⟨w, b3, fun x d hx => b1 x d ((Inside.of_part b2).trans hx), b4⟩
    · next a A =>
      split at h
      swap
      · cases h
      next gs1 E h1 =>
      split at h
      swap
      · cases h
      next hA =>
      cases h
      subst hA
      obtain ⟨g1, g2⟩ := ih _ _ _ h1
      refine ⟨List.forall_mem_cons.mpr ⟨?_, g1⟩, fun hg => ?_⟩
      · obtain ⟨b, hb⟩ := eval_eq_bool (__smtx_model_eval M a) (__smtx_model_eval M (.set_empty (trT D T)))
        exact ⟨!b, by simp only [__smtx_model_eval] at hb ⊢; rw [hb]; rfl⟩
      obtain ⟨hne, hg⟩ := List.forall_mem_cons.mp hg
      obtain ⟨v, a1, a2, a3⟩ := g2 hg
      obtain ⟨B1, xs, rfl, -, -, hxs⟩ := hasV_set a1
      obtain ⟨y, hy, he⟩ := eval_chosen hD' hw a1 a3 hne
      exact ⟨y, hxs y hy, fun x d hx => a2 x d ((Inside.self.elem hy).trans hx), he⟩
    · next a e =>
      split at h
      swap
      · cases h
      next gs1 E h1 =>
      split at h
      swap
      · cases h
      next he =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨g1, g2⟩ := ih _ _ _ h1
      refine ⟨g1, fun hg => ?_⟩
      obtain ⟨v, a1, a2, a3⟩ := g2 hg
      obtain ⟨B1, xs, rfl, -, -, -⟩ := hasV_set a1
      obtain ⟨v, hvT, hev⟩ := val_of_typed hty hD he.1 hw he.2
      obtain ⟨zs, b1, b2, b3⟩ := hasV_minus_of hD' (p := fun x => x ∈ xs) a1 (fun _ h => h) hvT
      refine ⟨_, b1, fun x d hx => ?_, b3 ▸ ?_⟩
      · rcases inside_set hx with ⟨-, h⟩ | ⟨y, hy, h⟩
        · cases h
        · exact a2 x d ((Inside.self.elem (b2 y hy)).trans h)
      · rw [__smtx_model_eval.eq_def]
        simp only
        rw [a3]
        conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
        simp only
        rw [hev]
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact hB _ _ _ h
      · obtain ⟨p, hp, h'⟩ := List.exists_of_findSome?_eq_some h
        clear h
        split at h'
        swap
        · cases h'
        next he =>
        subst he
        obtain ⟨g1, g2⟩ := ih _ _ _ h'
        refine ⟨g1, fun hg => ?_⟩
        obtain ⟨v, a1, a2, a3⟩ := g2 hg
        exact ⟨v, a1, a2, (eval_eq_true_eq (hdefs p hp) fun r hr => trV_ne_regLanV D _ _ (a3.symm.trans hr)).trans a3⟩

/-- A set whose value is that of a set of a type has the value that it states to be in it as one of its elements. -/
theorem eval_mem (_hD : DataOk D) {e a : SmtTerm} {B E : Ty} {xs : List Value}
    (h1 : HasV D (.SetV B xs) (.SetType E)) (h3 : __smtx_model_eval M a = trV D (.SetV B xs))
    (h : __smtx_model_eval M (.set_member e a) = .Boolean true) : ∃ y ∈ xs, __smtx_model_eval M e = trV D y := by
  obtain ⟨_, _, e', hB, -, -⟩ := hasV_set h1
  cases e'
  rw [__smtx_model_eval.eq_def] at h
  simp only at h
  rw [h3, trV, trVl_eq, hB] at h
  obtain ⟨y, hy, h⟩ := List.mem_map.mp (Inox.TypedTerms.mem_of_setOf h)
  exact ⟨y, hy, h.symm⟩

/-- The terms of `memTys` are good where those of `B` are. -/
theorem memTys_good (hty : LogosTyping) (hD : dataCheck D = true) (hw : model_wf M)
    {B : SmtTerm → Option (List SmtTerm × Ty)} (hB : ∀ t gs T, B t = some (gs, T) → GoodTerm D I M t gs T)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {ts : List SmtTerm} : ∀ p ∈ memTys D B defs ts, GoodTerm D I M p.1 p.2.1 p.2.2 := by
  intro p hp
  have hD' := dataOk_of_check hD
  obtain ⟨t, -, hp⟩ := List.mem_filterMap.mp hp
  split at hp
  swap
  · cases hp
  next e a =>
  split at hp
  swap
  · cases hp
  next gs E h1 =>
  split at hp
  swap
  · cases hp
  next he =>
  cases hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨g1, g2⟩ := goodTy_sound hty hD hw hB hdefs _ _ _ _ h1
  refine ⟨List.forall_mem_cons.mpr ⟨eval_bool hty hw he.2, g1⟩, fun h => ?_⟩
  obtain ⟨hm, hg⟩ := List.forall_mem_cons.mp h
  obtain ⟨w, a1, a2, a3⟩ := g2 hg
  obtain ⟨B1, xs, rfl, -, -, hxs⟩ := hasV_set a1
  obtain ⟨y, hy, he⟩ := eval_mem hD' a1 a3 hm
  exact ⟨y, hxs y hy, fun x d hx => a2 x d ((Inside.self.elem hy).trans hx), he⟩

variable (G O P D) in
/-- The value of the datatype `d` is its own class where `d` is of one of the quotients `qs`, and satisfies the invariants
of `is` of `d`. -/
def OwnOrHeld (qs : List ClassSig) (is : List (Id × Id)) (w : Value) (d : Id) : Prop :=
  (∀ q ∈ qs, q.d = d → ClassOf G O P D q w w) ∧
    ∀ i ∈ is, i.2 = d → ∃ n, fcall G O P n i.1 [] [] [w] = .Ok (.BoolV true)

/-- **The clauses of the elements of sets hold** in a model where the calls and the variables agree with a solution, and
where the terms that `B` gives a type have values with such parts and elements. -/
theorem elemClausesWith_hold (hty : LogosTyping) (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M) {Γ : List (Id × Ty)} {env : Env} (hV : VarsOk D Γ env M)
    {qs : List ClassSig} {is : List (Id × Id)} (hok : ∀ q ∈ qs, ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    {B : SmtTerm → Option (List SmtTerm × Ty)}
    (hB : ∀ t gs T, B t = some (gs, T) → GoodTerm D (OwnOrHeld G O P D qs is) M t gs T)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {ts : List SmtTerm} : ∀ c ∈ elemClausesWith D S Γ B qs is defs ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold elemClausesWith at hc
  split at hc
  swap
  · cases hc
  next hD =>
  dsimp only at hc
  split at hc
  · cases hc
  have hD' := dataOk_of_check hD
  have hm : ∀ m ∈ memTys D B defs ts, ∀ t gs T, elemMemTy [m] t = some (gs, T) →
      GoodTerm D (OwnOrHeld G O P D qs is) M t gs T := by
    intro m hm t gs T h
    simp only [elemMemTy, List.findSome?_cons, List.findSome?_nil] at h
    split at h
    · next h' =>
      split at h'
      · next he =>
        cases h
        have h0 := memTys_good hty hD hw hB hdefs m hm
        rw [he, Option.some.inj h'] at h0
        exact h0
      · cases h'
    · cases h
  have hinv : ∀ {B' : SmtTerm → Option (List SmtTerm × Ty)} {defs' : List (SmtTerm × SmtTerm)} {u : SmtTerm → Bool},
      (∀ t gs T, goodTy D B' defs' 100 t = some (gs, T) → GoodTerm D (OwnOrHeld G O P D qs is) M t gs T) →
      ∀ c ∈ goodInvs D S B' defs' u is ts, __smtx_model_eval M c = .Boolean true := by
    intro B' defs' u hs c hc
    obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    swap
    · cases hc
    next f a =>
    split at hc
    swap
    · cases hc
    next s d hsd =>
    split at hc
    swap
    · cases hc
    next hb =>
    split at hc
    swap
    · cases hc
    next gs' T' hT =>
    split at hc
    swap
    · cases hc
    next he =>
    cases hc
    cases tyBeq_eq _ _ he
    have hf := List.find?_some hsd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf hb
    subst hf
    obtain ⟨⟨i, d'⟩, him, hsi⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hsd)
    obtain ⟨s', hs', e⟩ := Option.map_eq_some_iff.mp hsi
    cases e
    have hsm := List.mem_of_find?_eq_some hs'
    have hsc := List.find?_some hs'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsc
    obtain ⟨⟨rfl, hsp⟩, hps⟩ := hsc
    obtain ⟨g1, g2⟩ := hs _ _ _ hT
    refine (impsOf_holds (eval_bool hty hw hb.2) g1).2 fun h => ?_
    obtain ⟨w, a4, a1, a5⟩ := g2 h
    obtain ⟨n, hn⟩ := (a1 w _ .self).2 _ him rfl
    have h := (hC n).1 s hsm hsp [] [w] _ (by rw [Ty.TupleType.inj (tyBeq_eq _ _ hps)]; exact .cons a4 .nil) hn
    simp only [List.map_cons, List.map_nil, applyAll] at h
    rw [ClassShape.head, eval_apply_plain M rfl, a5, h]
    rfl
  have hit : ∀ {B' : SmtTerm → Option (List SmtTerm × Ty)} {defs' : List (SmtTerm × SmtTerm)} {us : List SmtTerm},
      (∀ t gs T, goodTy D B' defs' 100 t = some (gs, T) → GoodTerm D (OwnOrHeld G O P D qs is) M t gs T) →
      ∀ q ∈ qs, ∀ k, classShape D S q = some k → ∀ p ∈ goodItems D B' defs' q k us, TestedOk G O P D q M p := by
    intro B' defs' us hs q hq k hk p hp
    obtain ⟨fx, hct, -⟩ := classShape_spec hk
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
    split at ht
    swap
    · cases ht
    next gs T hT =>
    split at ht
    swap
    · cases ht
    next he =>
    cases ht
    cases tyBeq_eq _ _ he
    obtain ⟨g1, g2⟩ := hs _ _ _ hT
    refine ⟨g1, fun h => ?_⟩
    obtain ⟨w, a4, a1, a5⟩ := g2 h
    have hww := (a1 w _ .self).1 q hq rfl
    obtain ⟨x, rfl⟩ := (hok q hq).shape w a4
    exact ⟨x, _, a4, hww, a4, hww, a5, eval_sel1 hD' hct a5⟩
  have hs := fun t gs T => goodTy_sound hty hD hw hB hdefs 100 t gs T
  have hsm := fun m hm' t gs T => goodTy_sound hty hD hw (hm m hm') (defs := []) (fun _ h => by cases h) 100 t gs T
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact hinv hs c hc
    · obtain ⟨m, hm', hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨m', hm0, rfl⟩ := List.mem_map.mp hm'
      exact hinv (hsm m' hm0) c hc
  · obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · cases hc
    next k hk =>
    split at hc
    · cases hc
    refine itemClauses_hold (hok q hq) hk hC hPC (fun p hp => ?_) (fun p hp => (List.mem_append.mp hp).elim (fun hp => ?_)
      (testedItems_ok hty (hok q hq) hvars (hown q hq) (fun y hy => by cases hy) hw hC hV hk p)) c hc
    all_goals
      rcases List.mem_append.mp hp with hp | hp
      · exact hit hs q hq k hk p hp
      · obtain ⟨m, hm', hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨m', hm0, rfl⟩ := List.mem_map.mp hm'
        exact hit (hsm m' hm0) q hq k hk p hp

end Sound

/-! ## The clauses of the link -/

open Inox.Joined Inox.Lowered

/-- The invariants of the kept instances of sorts (`instInvs`) but those of the datatypes of the tuples that variables of
the input are lowered to. -/
def elemInvs (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List (Id × Id) :=
  (instInvs R r L es).filter fun i => R.vars.all fun (x, _) => match L.ctx R x with
    | some (_, .tupd c _) => (findCtor (dataOf r) c).all (·.1.name != i.2)
    | _ => true

/-- The clauses of the elements of the sets that are in the variables of the input and in the results of the applications
of function values that have values. -/
def elemPartsX (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : OfCalls SmtTerm :=
  let D := dataOf r
  let ts := stepSubterms r
  let defs := stepDefs r
  if !instsApart R L es || ts.all (fun t => !(usesElem defs 100 t || t matches .set_member _ _)) then fun _ => [] else
  let qs := quotClasses R r L Q es
  let is := elemInvs R r L es
  let ps := partVars R L es
  let gs := appDisps R r L
  let norm := (Inox.Rules.pathsI r).normSel
  fun J =>
    let Rs := (appRoots D (sigsR r) gs (leastGuards J)).map fun (g, c, T) => (g, rootSyms norm ts defs c, T)
    elemClausesWith D (sigsR r) (queryVars r) (fun t => ((varTy D (queryVars r) ps t).map ([], ·)).or (appTy Rs t))
      qs is defs ts

section Link
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The graph of the link answers the dispatchers of `appDisps` with values that ones of the input are lowered to. -/
theorem appDisps_low (H : QuotBase (cmpSorts R.program) O R r L Q es F) {g : Id} (hg : g ∈ appDisps R r L) :
    ∃ gg, linkGraph (cmpSorts R.program) O R r L Q es F g = some gg ∧ ∀ vs v, gg vs = .Ok v → LowInst O R L es F v := by
  obtain ⟨s, -, hg⟩ := List.mem_filterMap.mp hg
  split at hg
  swap
  · cases hg
  next hs =>
  cases hg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨ks, k⟩, ha⟩ := Option.isSome_iff_exists.mp hs.1
  obtain ⟨gg, hgg⟩ := H.answers _ _ ha
  refine ⟨gg, hgg, fun vs v hv => ?_⟩
  obtain ⟨k', u, hk, hu, hvk, hw⟩ := H.disp _ ks k ha hs.2 gg hgg vs v hv
  exact ⟨k', u, hk, hu, hvk.vk, hw⟩

/-- What is inside of a value that one of the input is lowered to are such values. -/
theorem lowOf_inside (H : QuotBase (cmpSorts R.program) O R r L Q es F) {v : Value} {T : Ty}
    (h : LowInst O R L es F v) (hT : HasV (dataOf r) v T) {w : Value} {U : Ty}
    (hw : Inside (dataOf r) v T w U) : LowInst O R L es F w ∧ HasV (dataOf r) w U := by
  refine ⟨?_, hasV_inside hT hw⟩
  induction hw with
  | self => exact h
  | field _ hc hw hf ih => exact lowOf_field H ih hw
  | comp _ hw hU ih => exact lowOf_comp ih hw
  | elem _ hw ih => exact lowOf_elem ih _ hw

/-- What is inside of a tuple of values of the input that is lowered to a construction are the construction and such
values. -/
theorem lowOf_tupdInside (H : QuotBase (cmpSorts R.program) O R r L Q es F) {c : Id} {ks : List LK} {u : Value}
    {v : Value} {T : Ty} (hk : ks.all (fun k => repKind es.contains k && (wrapsIn k).all (tauWrap L)) = true)
    (hu : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tupd c ks) u)
    (hv : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.tupd c ks) u v
      (linkCT O (linkCd O R.program) R L)) {w : Value} {U : Ty} (hw : Inside (dataOf r) v T w U) :
    (w = v ∧ U = T) ∨ LowInst O R L es F w := by
  induction hw with
  | self => exact .inl ⟨rfl, rfl⟩
  | field _ hc hw hf ih =>
    rcases ih with ⟨e1, e2⟩ | ih
    · subst e1 e2
      exact .inr (lowOf_tupd hk hu hv hw)
    · exact .inr (lowOf_field H ih hw)
  | comp _ hw hU ih =>
    rcases ih with ⟨e1, -⟩ | ih
    · obtain ⟨tps, us, rfl⟩ := vk_tupd_adt hv
      cases e1
    · exact .inr (lowOf_comp ih hw)
  | elem _ hw ih =>
    rcases ih with ⟨e1, -⟩ | ih
    · obtain ⟨tps, us, rfl⟩ := vk_tupd_adt hv
      cases e1
    · exact .inr (lowOf_elem ih _ hw)

/-- The values that ones of the input are lowered to are their own classes and satisfy the invariants of the kept
instances of sorts. -/
theorem ownOrHeld_low (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    (hap : instsApart R L es = true) {w : Value} {d : Id} (hl : LowInst O R L es F w)
    (hwT : HasV (dataOf r) w (.ADTType d [])) :
    OwnOrHeld (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (quotClasses R r L Q es) (elemInvs R r L es) w d := by
  refine ⟨fun q hq e => lowInst_own H hq hap hl (e ▸ hwT), fun i hi e => ?_⟩
  obtain ⟨M, hM⟩ := inv_of_lowInst hO hTW hty hh H H.lowers H.source H.apps
    (List.mem_filter.mp (List.mem_filter.mp hi).1).2 hl (e ▸ hwT)
  exact ⟨M, hM M (Int.le_refl _)⟩

/-- **The variables of the input are good.** -/
theorem partVars_inside (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : quotTypesCheck R L es = true)
    (hh : heldOk R.funs R.ctors R.sorts = true) {vs' : List Value} {Own : Value → Ty → Prop}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs') {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') {y : Id} (hy : y ∈ partVars R L es)
    {T : Ty} {v : Value} (hv : lookup_var bs' y = .Ok v) (hT : HasV (dataOf r) v T) :
    GoodInside (dataOf r) (OwnOrHeld (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (quotClasses R r L Q es) (elemInvs R r L es)) v T := by
  intro w d hw
  have hy' := hy
  have hwT := hasV_inside hT hw
  obtain ⟨bs, bs1, e1, hE, -⟩ := H.vars
  rw [hbs] at e1; cases e1
  unfold partVars at hy
  split at hy
  swap
  · cases hy
  next hap =>
  obtain ⟨⟨x, T0⟩, hxm, hy⟩ := List.mem_filterMap.mp hy
  dsimp only at hy
  split at hy <;> try cases hy
  next y' k hx =>
  split at hy <;> cases hy
  next hk =>
  obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ hx
  have h0 := h0 0 (Int.le_refl _)
  rw [fevalA] at h0
  cases hv.symm.trans h0
  by_cases ht : ∃ c ks, k = .tupd c ks
  · obtain ⟨ct, ks, rfl⟩ := ht
    have hk' := hk
    simp only [Inox.Joined.partKind, Bool.and_eq_true] at hk
    rcases lowOf_tupdInside H.toQuotBase hk.1 hu hv' hw with ⟨rfl, rfl⟩ | h
    · refine ⟨fun q hq e => by
        subst e
        exact quotClasses_parts H hq hbs hy' hv hT (.inl .self), fun i hi e => ?_⟩
      -- the datatype of the tuple is not that of the invariant
      obtain ⟨tps, vs, rfl⟩ := vk_tupd_adt hv'
      obtain ⟨c', us, d1, i1, fs, e', hc', hd, -⟩ := hasV_data hT
      cases e'
      have := List.all_eq_true.mp (List.mem_filter.mp hi).2 _ hxm
      simp only [hx, hc', Option.all_some, bne_iff_ne, ne_eq] at this
      exact absurd (hd.trans e.symm) this
    · exact ownOrHeld_low hO hTW hty hh H.toQuotBase hap h hwT
  · have hk' : repKind es.contains k = true ∧ (wrapsIn k).all (tauWrap L) = true := by
      unfold Inox.Joined.partKind at hk
      split at hk
      · exact absurd ⟨_, _, rfl⟩ ht
      · simpa only [Bool.and_eq_true] using hk
    exact ownOrHeld_low hO hTW hty hh H.toQuotBase hap
      (lowOf_inside H.toQuotBase ⟨k, u, hk'.1, hu, hv', hk'.2⟩ hT hw).1 hwT

/-- **The clauses `elemPartsX` hold** in the intended models of a solution of the query that a solution of the input
gives. -/
theorem elemPartsX_holds (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hqt : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true) {vs' : List Value}
    {Own : Value → Ty → Prop} (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs') {bs : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {M : SmtModel} (hsat : Satisfies M (extend r.base r.fresh))
    (hnorm : ∀ t, __smtx_model_eval M ((Inox.Rules.pathsI r).normSel t) = __smtx_model_eval M t)
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ quotClasses R r L Q es, ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
      ∀ v, lookup_var bs x = .Ok v →
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hPC : ∀ m, PCallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ c ∈ elemPartsX R r L Q es J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold elemPartsX at hc
  dsimp only at hc
  split at hc
  · cases hc
  next hap =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hap
  have hap := hap.1
  refine elemClausesWith_hold hty hsat.1 hC hPC hV (fun q hq => quotClasses_ok hO hTW hqt H.toQuotBase hh hq) hvars hown
    (fun t gs T h => ?_) (stepDefs_hold hsat) c hc
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · obtain ⟨T', h, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v, h1, ⟨y, hy, h2, h3⟩, h4⟩ := varTy_sound hvars hV _ _ h
    exact ⟨fun _ h => (by cases h), fun _ => ⟨v, h1, partVars_inside hO hTW hqt hh H hbs hy h3 h1, h4⟩⟩
  · obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next ht =>
    cases h
    obtain ⟨⟨g, c1, T1⟩, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u, hu, e⟩ := List.any_eq_true.mp ht
    have e := of_decide_eq_true e
    subst e
    have hA : ∀ g ∈ appDisps R r L, ∃ gg, linkGraph (cmpSorts R.program) O R r L Q es F g = some gg ∧
        ∀ vs v, gg vs = .Ok v → ∀ T, HasV (dataOf r) v T → GoodInside (dataOf r)
          (OwnOrHeld (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
            (quotClasses R r L Q es) (elemInvs R r L es)) v T := by
      intro g hg
      obtain ⟨gg, h1, h2⟩ := appDisps_low H.toQuotBase hg
      exact ⟨gg, h1, fun vs v hv T hT w d hw => by
        obtain ⟨a1, a2⟩ := lowOf_inside H.toQuotBase (h2 vs v hv) hT hw
        exact ownOrHeld_low hO hTW hqt hh H.toQuotBase hap a1 a2⟩
    obtain ⟨hb, hg⟩ := appRoots_ok hO hty hS hP hC hA (fun p hp => hJ p (List.mem_of_mem_filter hp)) hnorm
      (stepDefs_hold hsat) (ts := stepSubterms r) hr
    refine ⟨guardTests_bool hty hsat.1 hb, fun h => ?_⟩
    obtain ⟨v, h1, h2, h3⟩ := hg (guardTests_true h)
    exact ⟨v, h1, h2, h3 _ hu⟩

end Link

end Inox.Certify
