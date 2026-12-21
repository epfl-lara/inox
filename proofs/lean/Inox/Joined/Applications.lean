/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.Joined.ChainLower
import Inox.Joined.ClassLower
import Inox.Joined.ClassExt
import Inox.Joined.Down
import Inox.Joined.Fails
import Inox.Joined.ForallData
import Inox.Joined.ForallRef
import Inox.Lowered.ConjunctsSound
import Inox.Lowered.SplitSound
import Inox.Joined.InvLow
import Inox.Joined.Held
import Inox.Joined.Mk
import Inox.Joined.LamCodes
import Inox.Joined.LamTy
import Inox.Joined.LamTyBody
import Inox.Joined.LamSame
import Inox.Joined.LamSafe
import Inox.Joined.LamExtEnv
import Inox.Joined.LamFCongr
import Inox.Joined.LamTCongr
import Inox.Joined.FnArgs
import Inox.Joined.FnTyErase
import Inox.Joined.FunRec
import Inox.Joined.FnClo
import Inox.Joined.PropCodes
import Inox.Joined.TypingGraphTy
import Inox.Joined.QueryGuards
import Inox.Joined.ForallTyped
import Inox.Joined.SetGuard
import Inox.Reached.Sound
import Inox.Rules.TypingPaths
import Inox.Joined.FalseSound
import Inox.Joined.WitVals
import Inox.Joined.PiDepSound
import Inox.Joined.WitFns
import Inox.Joined.SetArgs
import Inox.Joined.TupleSel
import Inox.Joined.TypeOfBridge
import Inox.Joined.LamCaps

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
/-- The bindings of the variables `xs` to the values `ws`, in order. -/
def zipB (xs : List Id) (ws : List Value) : List Binding :=
  (xs.zip ws).map fun (x, w) => .Binding x w

/-- The environment that the closures of the lambda of the parameters `ps` and the body `b` of
the link capture, where its variables `xs` have the values `ws`: the bindings of its free
variables, in the order of their names (`capture`). -/
def capEnv (ps : List Param) (b : Expr) (xs : List Id) (ws : List Value) : List Binding :=
  sort_bindings (trim_vars (.Lambda ps b) [] (zipB xs ws))

open Classical in
/-- A value of the code `j`, where there is one. -/
noncomputable def decode (cd : Value → Int) (j : Int) : Value :=
  if h : ∃ v, cd v = j then Classical.choose h else .IntV j

theorem cd_decode (cd : Value → Int) (v : Value) : cd (decode cd (cd v)) = cd v := by
  have h : ∃ u, cd u = cd v := ⟨v, rfl⟩
  simp only [decode, dite_eq_left h]
  exact Classical.choose_spec h

open Classical in
/-- A value of the code `j` at some type, where there is one. -/
noncomputable def decodeT (cd : Ty → Value → Int) (j : Int) : Value :=
  if h : ∃ v, ∃ T, cd T v = j then Classical.choose h else .IntV j

theorem cd_decodeT (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ T', cd T' (decodeT cd (cd T v)) = cd T v := by
  have h : ∃ u, ∃ T', cd T' u = cd T v := ⟨v, T, rfl⟩
  simp only [decodeT, dite_eq_left h]
  exact Classical.choose_spec h

/-- The values `ws` of the variables that a lambda captures, as the query passes them, where
those flagged by `fs` are function values passed as their codes, decoded. -/
noncomputable def decArgs (cd : Ty → Value → Int) : List Bool → List Value → List Value
  | true :: fs, .IntV j :: ws => decodeT cd j :: decArgs cd fs ws
  | _ :: fs, w :: ws => w :: decArgs cd fs ws
  | _, ws => ws

/-- The type at which the codes of the function values that the dispatcher `g` applies are
taken: the type of its function values. -/
def Link.dTy (L : Link) (R : InputRead) (g : Id) : Ty := (L.appTy R g).getD .UnitType

open Classical in
/-- The codes of the link: a dispatcher `h` takes the codes of function values made at a type
with the erasure of its type (`dTy`); the fields of a constructor are of the kinds of the
signature. -/
noncomputable def linkCT (cd : Ty → Value → Int) (R : InputRead) (L : Link) : DCodes where
  ct h j := decide (∃ T v, erase T = erase (L.dTy R h) ∧ cd T v = j)
  fk c := ((L.sig R).kinds c).map (·.2.2)
  plain := false
  wk := L.wkeys R

theorem linkCT_ct {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id} {T : Ty}
    (hT : erase T = erase (L.dTy R h)) (v : Value) : (linkCT cd R L).ct h (cd T v) = true := by
  simp only [linkCT, decide_eq_true_eq]
  exact ⟨T, v, hT, rfl⟩

theorem erase_all_baseTy : ∀ Ts : List Ty, erase_all (Ts.map baseTy) = erase_all Ts
  | [] => rfl
  | T :: Ts => by
    simp only [List.map_cons, erase_all_cons, erase_all_baseTy Ts, ← erase_baseTy T]


/-- The codes of the function values of the input in the link: the classes of values related
to themselves at the erasure of the type at which they are taken (`chainCodeT`). -/
noncomputable def linkCd (O : Oracle) (P : Program) : Ty → Value → Int :=
  fun T => chainCodeT O P (erase T)

theorem classCd_link {O : Oracle} {P : Program} : ClassCd O P (linkCd O P) := classCd_chain

/-- The type at which the code of the function value of the variable `x` of the input is taken:
that of its dispatcher. -/
def Link.xCodeTy (L : Link) (R : InputRead) (x : Id) : Ty :=
  match L.ψ.lookup x with
  | some g => L.dTy R g
  | none => .UnitType

/-- The variables that the lambda of the constant `c` of `Link.lc` captures that are function
values of the input, passed as their codes: those that `ψ` gives a dispatcher. -/
def Link.laFlags (L : Link) (as : List (Id × Id)) : List Bool :=
  as.map fun p => (L.ψ.lookup p.1).isSome


/-- The type at which the function values of the witness `y` are coded: the type of the
parameter it witnesses (`wkeys`). -/
def Link.witCodeTy (L : Link) (R : InputRead) (y : Id) : Ty :=
  ((L.wkeys R).lookup y).getD .UnitType

/-- The value of a witness of a quantifier of the integers: the witness `AW`, or `0`. -/
noncomputable def awVal (cd : Ty → Value → Int) (R : InputRead) (L : Link) (AW : List (Id × Value))
    (y : Id) : Value :=
  match AW.lookup y with
  | some v => lowerV (cd (L.witCodeTy R y)) (L.sig R).ctors v
  | none => .IntV 0

/-- The value that the query gives to the variable `p.2` that stands for the variable `p.1` that a
lambda of `Link.lc` captures: the code of the function value of the input, for a variable of a
function, the value of the variable of the input that `p.2` stands for, as `queryVal` gives it,
and otherwise the witness of `awVal`. -/
noncomputable def laVal (cd : Ty → Value → Int) (R : InputRead) (L : Link) (bs : List Binding)
    (AW : List (Id × Value)) (p : Id × Id) : Value :=
  if (L.ψ.lookup p.1).isSome then match lookup_var bs p.1 with
    | .Ok v => .IntV (cd (L.xCodeTy R p.1) v)
    | _ => .IntV 0
  else match L.pre p.2 with
    | some x => match R.vars.lookup x, lookup_var bs x with
      | some T, .Ok v =>
        if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
        else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v
      | _, _ => .UnitV
    | none => awVal cd R L AW p.2

/-- The distinct integers of the set of the variable `x` of the input. -/
def sdInts (bs : List Binding) (x : Id) : List Int :=
  match lookup_var bs x with
  | .Ok (.SetV _ xs) => (xs.filterMap fun | .IntV i => some i | _ => none).dedup
  | _ => []

/-- The first of the integers of the set of the variable of the input that `sd` names the
variable `y` of the query for an element of. -/
def sdElem (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, e, _) => if e == y then
    (match sdInts bs x with
      | i :: _ => some (.IntV i)
      | [] => none) else none

/-- The set of the other integers of the set of the variable of the input that `sd` names the
variable `y` of the query for the rest of. -/
def sdRest (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, _, rest) => if rest == y then
    (match sdInts bs x with
      | _ :: is => some (.SetV .IntegerType (is.map .IntV))
      | [] => none) else none

theorem sdInts_nodup (bs : List Binding) (x : Id) : (sdInts bs x).Nodup := by
  unfold sdInts
  split
  · exact List.nodup_dedup _
  · exact List.nodup_nil

/-- A set of distinct integers is of the type of sets of integers. -/
theorem has_type_intSet {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} (env : Env) {is : List Int} (hn : is.Nodup) :
    O.has_type P env (.SetV .IntegerType (is.map .IntV)) (.SetType .IntegerType) = true := by
  refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨_, _, rfl, ?_, fun x hx => ?_, 0, ?_⟩
  · rw [hO.resolve]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
  · rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
      (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [has_closure])
      fun a ha b hb => ?_]
    · simpa [List.map_map, Function.comp_def] using hn
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      rw [hO.value_eq]; simp

theorem sdElem_getD (L : Link) (bs : List Binding) (y : Id) (j : Int) :
    ∃ i, (sdElem L bs y).getD (.IntV j) = .IntV i := by
  cases h : sdElem L bs y with
  | none => exact ⟨j, rfl⟩
  | some v =>
    unfold sdElem at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next i _ _ => cases hf; exact ⟨i, rfl⟩
      · cases hf
    · cases hf

theorem sdRest_getD (L : Link) (bs : List Binding) (y : Id) :
    ∃ is : List Int, is.Nodup ∧
      (sdRest L bs y).getD (.SetV .IntegerType []) = .SetV .IntegerType (is.map .IntV) := by
  cases h : sdRest L bs y with
  | none => exact ⟨[], List.nodup_nil, rfl⟩
  | some v =>
    unfold sdRest at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next is hs =>
        cases hf
        have hn := sdInts_nodup bs x
        rw [hs] at hn
        exact ⟨is, (List.nodup_cons.mp hn).2, rfl⟩
      · cases hf
    · cases hf

/-- Renaming the variable of a predicate of `pShape` of no other variable keeps its value. -/
theorem peval_pRen {y z : Id} {w : Value} : ∀ (p : Expr), pShape p = true →
    (∀ v ∈ pVars p, v = y) → peval z w (pRen y z p) = peval y w p
  | .IntegerLiteral _, _, _ => rfl
  | .BooleanLiteral _, _, _ => rfl
  | .Variable x, _, hv => by
    have hx : x = y := hv x (by simp [pVars])
    subst hx
    simp [pRen, peval]
  | .LessThan a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .GreaterThan a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .LessEquals a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .GreaterEquals a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .Not a, hs, hv => by
    simp only [pShape] at hs
    simp only [pRen, peval, peval_pRen a hs (fun v h => hv v (by simp [pVars, h]))]

theorem erase_resolve_ref {O : Oracle} (hO : O.Sound) (z : Id) (p : Expr) :
    erase (O.resolve [] (.RefinementType z .IntegerType p)) = erase (O.resolve [] .IntegerType) := by
  have h2 : O.resolve [] .IntegerType = .IntegerType := by rw [hO.resolve]
  rw [hO.resolve]
  simp [erase, h2]


/-- The unfolded typing of a set of integers holds where the value of the set is that of its
integers `is0`, and, where they are some, its element and its rest are one of them and the
others, and its body is `true`. -/
theorem setAsm_eval {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {m : Int}
    {bs : List Binding} {q e rest : Id} {B0 B1 Bq : Ty} {b : Expr} {is0 : List Int}
    (hq : lookup_var bs q = .Ok (.SetV Bq (is0.map .IntV)))
    (hne : is0 ≠ [] → ∃ (i0 : Int) (is : List Int), (∀ k, k ∈ is0 ↔ k = i0 ∨ k ∈ is) ∧
      lookup_var bs e = .Ok (.IntV i0) ∧
      lookup_var bs rest = .Ok (.SetV .IntegerType (is.map .IntV)) ∧
      fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) =
      .Ok (.SetV (O.resolve [] B) (([] : List Int).map .IntV)) := fun B => by
    rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hVE : ∀ B B' (xs ys : List Int), O.value_eq P m (.SetV B (xs.map .IntV))
      (.SetV B' (ys.map .IntV)) =
      .Ok (xs.all (fun i => decide (i ∈ ys)) && ys.all (fun i => decide (i ∈ xs))) := by
    intro B B' xs ys
    rw [hO.value_eq]
    dsimp only
    rw [subset_ints hO xs ys, subset_ints hO ys xs]
    cases xs.all (fun i => decide (i ∈ ys)) <;> simp
  have hc0 := hEq _ _ _ _ (by rw [hV]; exact hq) (hF B0)
  rw [hVE] at hc0
  by_cases h0 : is0 = []
  · subst h0
    simp only [List.all_nil, Bool.and_self] at hc0
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  · obtain ⟨i0, is, hmem, he, hr, hb⟩ := hne h0
    have hf : is0.all (fun i => decide (i ∈ ([] : List Int))) = false := by
      cases is0 with
      | nil => exact absurd rfl h0
      | cons _ _ => simp
    rw [hf, Bool.false_and] at hc0
    obtain ⟨ks, hks, hki⟩ := set_insert_ints hO [] i0
    obtain ⟨ks2, hks2, hki2⟩ := set_insert_all_ints hO ks is
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) (ks.map .IntV)) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [hki P m]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) (ks2.map .IntV)) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [hki2 P m]
      rfl
    have hc1 := hEq _ _ _ _ (by rw [hV]; exact hq) hun
    have hsub1 : is0.all (fun i => decide (i ∈ ks2)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hks2, hks]
      rcases (hmem k).mp hk with h | h
      · exact .inl (.inl h)
      · exact .inr h
    have hsub2 : ks2.all (fun i => decide (i ∈ is0)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hmem]
      rcases (hks2 k).mp hk with h | h
      · rcases (hks k).mp h with h | h
        · exact .inl h
        · cases h
      · exact .inr h
    rw [hVE, hsub1, hsub2, Bool.and_self] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]


/-- A value of an integer type, refined, is an integer. -/
theorem int_of_intRefTy {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {v : Value} : ∀ (n : Nat) (U : Ty), intRefTy n U = true →
      O.has_type P env v U = true → ∃ i, v = .IntV i
  | 0, _, h, _ => by simp [intRefTy] at h
  | n + 1, U, h, ht => by
    cases U with
    | IntegerType =>
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      cases v <;> simp at ht
      exact ⟨_, rfl⟩
    | RefinementType z B p =>
      simp only [intRefTy] at h
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      simp only [Bool.and_eq_true] at ht
      exact int_of_intRefTy hO hTW n B h ht.1
    | _ => simp [intRefTy] at h

/-- The first of a list that `f` answers, where `f` answers none of those before the first that
`p` holds of. -/
theorem findSome?_of_find? {α β : Type} {p : α → Bool} {f : α → Option β} {a : α} {b : β}
    (hf : ∀ y, p y = false → f y = none) (ha : f a = some b) :
    ∀ {l : List α}, l.find? p = some a → l.findSome? f = some b
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy] at h
      cases h
      simp [ha]
    · have hy' : p y = false := by simpa using hy
      rw [List.find?_cons_of_neg (by simpa using hy')] at h
      simp only [List.findSome?_cons, hf y hy']
      exact findSome?_of_find? hf ha h

/-- The element that `sd` names for the variable of a set with members is its first integer. -/
theorem sdElem_some {L : Link} {bs : List Binding} {x e e0 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.1 == e) = some (x, e0, rest)) (hs : sdInts bs x = i0 :: is) :
    sdElem L bs e = some (.IntV i0) := by
  have he : e0 = e := by simpa using List.find?_some hf
  subst he
  unfold sdElem
  refine findSome?_of_find? (p := (·.2.1 == e0)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The rest that `sd` names for the variable of a set with members is the set of its other
integers. -/
theorem sdRest_some {L : Link} {bs : List Binding} {x e1 r1 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) (hs : sdInts bs x = i0 :: is) :
    sdRest L bs rest = some (.SetV .IntegerType (is.map .IntV)) := by
  have hr : r1 = rest := by simpa using List.find?_some hf
  subst hr
  unfold sdRest
  refine findSome?_of_find? (p := (·.2.2 == r1)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The distinct integers of a set of the input whose values are those integers. -/
theorem sdInts_eq {bs : List Binding} {x : Id} {B : Ty} {is0 : List Int}
    (hv : lookup_var bs x = .Ok (.SetV B (is0.map .IntV))) (hn : is0.Nodup) :
    sdInts bs x = is0 := by
  unfold sdInts
  rw [hv]
  dsimp only
  have h2 : ((is0.map Value.IntV).filterMap fun | .IntV i => some i | _ => none) = is0 := by
    clear hv hn
    induction is0 with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.filterMap_cons, ih]
  rw [h2]
  exact hn.dedup

/-- Lists of integers related position by position as integers of the input lowered. -/
theorem pw_prim_int {K : Id → Option Id} {C : Codes} :
    ∀ {xs xs' : List Value}, Pw (VE K C (.prim .int)) xs xs' →
      ∃ is : List Int, xs = is.map .IntV ∧ xs' = is.map .IntV
  | [], [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, x' :: xs', h => by
    obtain ⟨⟨⟨i, rfl⟩, rfl⟩, h⟩ := h
    obtain ⟨is, rfl, rfl⟩ := pw_prim_int (K := K) (C := C) h
    exact ⟨i :: is, rfl, rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem pw_int_refl {K : Id → Option Id} {C : Codes} :
    ∀ (is : List Int), Pw (VE K C (.prim .int)) (is.map .IntV) (is.map .IntV)
  | [] => trivial
  | i :: is => ⟨⟨⟨i, rfl⟩, rfl⟩, pw_int_refl is⟩

/-- Integers are distinct values exactly where they are distinct. -/
theorem distinct_ints {O : Oracle} (hO : O.Sound) {P : Program} (fuel : Int) (is : List Int) :
    distinct_values O P fuel (is.map .IntV) = .Ok (decide is.Nodup) := by
  rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
    (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [has_closure])
    fun a ha b hb => ?_]
  · simp [List.map_map, Function.comp_def]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hO.value_eq]; simp

/-- The value that the query gives to the variable `y`: that of the variable of the input that
`y` stands for, as Logos reads it; otherwise the witness `AW` of the quantifier that is false, or
a default (`sk` for the integers). -/
noncomputable def queryVal (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
    (AW AWg : List (Id × Value)) (WD : Id → Option Bool) (sk : Id → Int) (y : Id) : Value :=
  match L.pre y with
  | some x => match R.vars.lookup x, lookup_var bs x with
    | some T, .Ok v =>
      if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
      else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v
    | _, _ => .UnitV
  | none => match AW.lookup y with
    | some v => lowerV (cd (L.witCodeTy R y)) (L.sig R).ctors v
    | none => match (L.wkeys R).lookup y with
      | some .IntegerType => .IntV 0
      | some (.TupleType Ts) => dfltT (.TupleType Ts)
      | some T => if (witFnKind (L.wg R) T).isSome then .IntV 0
        else .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
      | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | some .IntegerType => match L.lc.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            .IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs cd (L.laFlags as)
                (as.map fun p => laVal cd R L bs (AW ++ AWg) p))))))
          | none => (sdElem L bs y).getD (.IntV (sk y))
        | some (.SetType .IntegerType) => (sdRest L bs y).getD (.SetV .IntegerType [])
        | some (.FunctionType _ _) => match L.lm.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (as.map fun p => awVal cd R L (AW ++ AWg) p.2)))))
          | none => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
        | _ => .BoolV ((WD y).getD (!negated (queryOf r.tuples (appIds r) r.query) y))



/-! ## Applications of function values over datatypes -/

theorem ofTy_field {R : InputRead} {S : List Id} {A : Id → List Ty} {k : LK} {v : Value}
    (h1 : ∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (A s)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) (h4 : k = .bool → ∃ b, v = .BoolV b) :
    ∀ T, plainField S A T = true → k = fieldKindOfTy T → OfTy R.ctors R.sorts T v := by
  intro T hp hk
  cases T with
  | IntegerType =>
    obtain ⟨n, rfl⟩ := h3 hk
    exact .int n
  | BooleanType =>
    obtain ⟨b, rfl⟩ := h4 hk
    exact .bool b
  | ADTType s args =>
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at hp
    cases tysEqB_eq hp.2
    exact h1 s hk hp.1
  | RefinementType x T p => exact .refine (ofTy_field h1 h3 h4 T hp hk)
  | _ => simp [plainField] at hp

/-- A value of the kind of a sort of `S` is of the type of the sort, the values of the kinds of
fields of the types `plainField S` are of those types, and a value of the kind of the integers is
an integer. -/
theorem ofTy_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds Cd k v) :
    (∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (L.instTargs R s)) v) ∧
    (∀ fs : List Param, k = .tuple (fs.map fieldKindOf) →
      (∀ f T, .Param f T ∈ fs → plainField S (L.instTargs R) T = true) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts fs vs) ∧
    (k = .int → ∃ n, v = .IntV n) := by
  induction h with
  | int n => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => ⟨n, rfl⟩⟩
  | prim _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | any _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bool _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | set _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mset _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | map _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mmap => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | char _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | real _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | unit => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | sbv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | fp _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | rm _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | str _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | tupleNil =>
    refine ⟨fun _ h => (by cases h), fun fs h _ => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp at h
  | @tupleCons k ks v vs hv _ ih1 ihr =>
    refine ⟨fun _ h => (by cases h), fun fs h hp => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => simp at h
    | cons p fs =>
      simp only [List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs⟩ := ihr.2.1 fs (by rw [hks]) (fun f T hm => hp f T (by simp [hm]))
      cases hws
      obtain ⟨f, T⟩ := p
      have hpT := hp f T (by simp)
      refine ⟨v :: _, rfl, .cons ?_ hofs⟩
      exact ofTy_field ih1.1 ih1.2.2 (fun hb => by subst hb; cases hv; exact ⟨_, rfl⟩) T hpT hk
  | @data s c tps ks vs hc _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, fun _ h => (by cases h), fun h => (by cases h)⟩
    cases hs0
    obtain ⟨fs, c0, hl, rfl, rfl⟩ : ∃ fs c0, lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs) ∧
        tps = L.instTargs R s ∧ ks = (L.instFields R s fs).map (L.fieldKind R) := by
      revert hc
      simp only [Link.sig]
      split
      · intro hc
        cases hc
        exact ⟨_, _, by assumption, rfl, rfl⟩
      · intro hc
        cases hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs⟩ := plainSort_spec (List.all_eq_true.mp hS s hm)
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hfs := hcs _ _ _ hmem rfl
    simp only [List.all_eq_true] at hfs
    rw [fieldKinds_nfn L R (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))] at ih
    obtain ⟨ws, hws, hofs⟩ := ih.2.1 _ rfl (fun f T hm => hfs (.Param f T) hm)
    cases hws
    exact .adt hl hls hlen hofs herase
  | wrap _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | code _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | fn _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩

theorem ofTys_params {cs : List Constructor} {ss : List ADTSort} (x : Id) :
    ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (.Param x)) vs →
      List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (ofTys_params x hr)

/-- The arguments of the kinds of parameters of the types `plainField S` are of those types. -/
theorem args_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, plainField S (L.instTargs R) T = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map fieldKindOfTy)) (.TupleV xs)) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := by
  have he : Ts.map fieldKindOfTy = (Ts.map (Param.Param "")).map fieldKindOf := by
    simp [List.map_map, Function.comp_def, fieldKindOf]
  rw [he] at h
  obtain ⟨ws, hws, hofs⟩ := (ofTy_of_has hS h).2.1 _ rfl (fun f T hm => by
    obtain ⟨T', hT', he'⟩ := List.mem_map.mp hm
    cases he'
    exact hTs T hT')
  cases hws
  exact ofTys_params "" hofs

/-- A closure of a type is of a type of function values. -/
theorem ofTy_closure_fn {cs : List Constructor} {ss : List ADTSort} {T : Ty} {ps : List Param}
    {b : Expr} {e : Env} (h : OfTy cs ss T (.ClosureV ps b e)) : isFnTy T = true := by
  cases h with
  | refine h => simpa [isFnTy] using ofTy_closure_fn h
  | fn => rfl

/-- A primitive value of a type is not of a type of function values. -/
theorem ofTy_prim_nfn {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → IsPrim v = true → isFnTy T = false
  | _, _, .refine h, hp => by simpa [isFnTy] using ofTy_prim_nfn h hp
  | _, _, .fn, hp => by simp [IsPrim] at hp
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _
  | _, _, .tparam _ _, _ | _, _, .adt _ _ _ _ _, _ | _, _, .char _, _ | _, _, .unit, _
  | _, _, .str _, _ | _, _, .fp _ _, _ | _, _, .rm _, _ => rfl

theorem vr_unique_prim {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v u v' : Value} (hp : IsPrim v = true) (hv : OfTy cs ss T v)
    (hu : OfTy cs ss T u) (h1 : VR K C v v') (h2 : VR K C u v') : v = u := by
  have := vr_prim h1 hp
  subst this
  cases h2 with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | code _ _ => exact absurd (ofTy_prim_nfn hv hp) (by simp [ofTy_closure_fn hu])
  | prop _ _ _ _ => simp [IsPrim] at hp
  | set _ _ => simp [IsPrim] at hp
  | map _ _ _ _ => simp [IsPrim] at hp

/-- A value without function values in it: a primitive value, or a construction of such
values. -/
inductive CloFree : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : CloFree v
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, CloFree x) :
      CloFree (.ADTV c tps vs)
  | tuple {vs : List Value} (h : ∀ x ∈ vs, CloFree x) : CloFree (.TupleV vs)

theorem cloFree_tuple {vs : List Value} (h : CloFree (.TupleV vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | tuple h => exact h

theorem cloFree_adt {c : Id} {tps : List Ty} {vs : List Value}
    (h : CloFree (.ADTV c tps vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | adt h => exact h

theorem not_cloFree_closure {ps : List Param} {b : Expr} {e : Env} :
    ¬ CloFree (.ClosureV ps b e) := fun h => by
  cases h with
  | prim hp => simp [IsPrim] at hp

mutual
/-- A value without function values, of a type by `valTy`, is related to itself there. -/
theorem tr_of_cloFree {O : Oracle} {P : Program} : ∀ {v : Value}, CloFree v → ∀ {T : Ty},
    valTy (pCs P) (pSs P) T v = true → TR O P T v v
  | w, .prim hp, T, hT => by
    cases T
    case RefinementType _ B _ =>
      exact .refine (tr_of_cloFree (.prim hp) (by simpa only [valTy] using hT))
    all_goals exact .base (by
      cases w <;> simp only [IsPrim, Bool.false_eq_true] at hp <;> simp_all [valTy, baseV])
  | .ADTV c tps vs, .adt h, T, hT => by
    cases T
    case RefinementType _ B _ =>
      exact .refine (tr_of_cloFree (.adt h) (by simpa only [valTy] using hT))
    all_goals simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hT
    obtain ⟨htag, hT⟩ := hT
    split at hT
    · next tps' Fs hF =>
      exact .adt hF (trl_of_cloFree h hT) (fun _ => rfl) (by simpa using htag)
    · cases hT
  | .TupleV vs, .tuple h, T, hT => by
    cases T
    case RefinementType _ B _ =>
      exact .refine (tr_of_cloFree (.tuple h) (by simpa only [valTy] using hT))
    all_goals simp only [valTy, baseV, Bool.false_eq_true] at hT
    exact .tuple (trl_of_cloFree h hT)
termination_by v _ T => (sizeOf v, 1, sizeOf T)

theorem trl_of_cloFree {O : Oracle} {P : Program} : ∀ {xs : List Value}, (∀ x ∈ xs, CloFree x) →
    ∀ {Ts : List Ty}, valTys (pCs P) (pSs P) Ts xs = true → TRL O P Ts xs xs
  | [], _, Ts, h => by cases Ts <;> simp [valTys] at h; exact .nil
  | x :: xs, hc, Ts, h => by
    cases Ts with
    | nil => simp [valTys] at h
    | cons T Ts =>
      simp only [valTys, Bool.and_eq_true] at h
      exact .cons (tr_of_cloFree (hc x List.mem_cons_self) h.1)
        (trl_of_cloFree (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h.2)
termination_by xs _ _Ts => (sizeOf xs, 0, 0)

end

/-- A value without function values, of primitive values, tuples and datatypes, is plain. -/
theorem plain_of_cloFree {v : Value} (h : CloFree v) : Plain v := by
  induction h with
  | prim hp => exact plain_of_prim hp
  | adt _ ih => simp only [Plain]; exact plains_iff.mpr ih
  | tuple _ ih => simp only [Plain]; exact plains_iff.mpr ih

mutual
/-- A value without function values is related only to itself. -/
theorem tr_cloFree_eq {O : Oracle} {P : Program} : ∀ {T : Ty} {a b : Value}, TR O P T a b →
    CloFree a → b = a
  | _, _, _, .base _, _ => rfl
  | _, _, _, .tuple h, hc => by rw [trl_cloFree_eq h (cloFree_tuple hc)]
  | _, _, _, .adt _ h _ _, hc => by rw [trl_cloFree_eq h (cloFree_adt hc)]
  | _, _, _, .refine h, hc => tr_cloFree_eq h hc
  | _, _, _, .fo _ _ _ _ _ hf _, hc => by
    obtain ⟨_, _, _, rfl⟩ := hf; exact absurd hc not_cloFree_closure
  | _, _, _, .clo .., hc => absurd hc not_cloFree_closure
  | _, _, _, .prop .., hc | _, _, _, .set _, hc | _, _, _, .bag _, hc | _, _, _, .map _ _, hc => by
    cases hc with | prim hp => simp [IsPrim] at hp
  | _, _, _, h@(.perm ..), hc => (tr_plain h (.inl (plain_of_cloFree hc))).symm
  | _, _, _, .mapS .., hc => by cases hc with | prim hp => simp [IsPrim] at hp
theorem trl_cloFree_eq {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs ys : List Value},
    TRL O P Ts xs ys → (∀ x ∈ xs, CloFree x) → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hc => by
    rw [tr_cloFree_eq h (hc _ List.mem_cons_self),
      trl_cloFree_eq t fun x hx => hc x (List.mem_cons_of_mem _ hx)]
end

/-- Members of a class one of which has no function values are the same value. -/
theorem csame_cloFree_eq {O : Oracle} {P : Program} {T : Ty} {a b : Value} (h : CSame O P T a b) :
    (CloFree a ↔ CloFree b) ∧ (CloFree a → a = b) := by
  induction h with
  | step h =>
    refine ⟨⟨fun ha => ?_, fun hb => ?_⟩, fun ha => (tr_cloFree_eq h.1 ha).symm⟩
    · rwa [tr_cloFree_eq h.1 ha]
    · rwa [tr_cloFree_eq h.2.1 hb]
  | symm _ ih => exact ⟨ih.1.symm, fun hb => (ih.2 (ih.1.mpr hb)).symm⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha => (ih1.2 ha).trans (ih2.2 (ih1.1.mp ha))⟩

/-- The results of the applications of the members of a class of one function value to the same
arguments are the same. -/
theorem det_single {O : Oracle} (hO : O.Sound) {P : Program} {w : Value} {xs : List Value}
    {n : Int} {r : Value} (ha : apply O P true n w xs = .Ok r) :
    ∀ w0 n0 r0, (fun u => u = w) w0 → apply O P true n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  subst h
  exact Inox.Bridge.apply_ok_unique hO h0 ha

mutual
/-- A value of a type of `plainField S A` has no function values in it. -/
theorem cloFree_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true → CloFree v
  | _, _, .int _, _ => .prim rfl
  | _, _, .refine h, hp => cloFree_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at hp
    obtain ⟨hmem, htps⟩ := hp
    have htps' := tysEqB_eq htps
    have hps := List.all_eq_true.mp hS _ hmem
    simp only [plainSort, hs, Bool.and_eq_true] at hps
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    have hc' := List.all_eq_true.mp hps.2 _ hcm
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc'
    rw [← htps'] at hc'
    exact .adt (cloFrees_plain hS hvs hc'.1)
  | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .set _ _ _, hp | _, _, .map _ _ _ _ _ _, hp => by simp [plainField] at hp
  | _, _, .bool _, _ | _, _, .char _, _ | _, _, .unit, _ => .prim rfl
/-- `cloFree_plain` of the fields. -/
theorem cloFrees_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (fs.all fun | .Param _ T => plainField S A T) = true → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _ => fun _ h => by simp at h
  | _, _, .cons h hr, hp =>
    have hp' : _ ∧ _ := by simpa only [List.all_cons, Bool.and_eq_true] using hp
    have h1 := cloFree_plain hS h hp'.1
    have h2 := cloFrees_plain hS hr hp'.2
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, h2 x hx]
end

mutual
/-- A value of a type of `plainField S A` is of its erased type by `valTy`. -/
theorem valTy_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true →
      valTy cs ss (erase T) v = true
  | _, _, .int _, _ => by simp [erase, valTy, baseV]
  | _, _, .bool _, _ => by simp [erase, valTy, baseV]
  | _, _, .refine h, hp => by
    rw [erase_refinement]; exact valTy_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at hp
    obtain ⟨hmem, htps⟩ := hp
    have htps' := tysEqB_eq htps
    subst htps'
    have hps := List.all_eq_true.mp hS _ hmem
    obtain ⟨tparams', inv', eq', hls, -, herase, hcs⟩ := plainSort_spec hps
    rw [hs] at hls
    cases hls
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    have hfp := hcs c s fs hcm rfl
    rw [erase_adt, herase, valTy]
    simp only [ctorTys, hc, hs, beq_self_eq_true, ite_true, Bool.and_eq_true]
    refine ⟨by cases A s <;> simp, ?_⟩
    exact valTys_plain hS hvs hfp fs rfl fun f T hf => plainSort_erase hps hs hcm hf
  | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .set _ _ _, hp | _, _, .map _ _ _ _ _ _, hp
  | _, _, .char _, hp | _, _, .unit, hp | _, _, .fp _ _, hp | _, _, .rm _, hp
  | _, _, .str _, hp => by simp [plainField] at hp
/-- `valTy_plain` of the fields of a constructor. -/
theorem valTys_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {σ : List (Id × Ty)} :
    ∀ {gs : List Param} {vs : List Value}, OfTys cs ss gs vs →
      (gs.all fun | .Param _ T => plainField S A T) = true →
      ∀ fs : List Param, Inox.Simplified.substParams σ fs = gs →
      (∀ f T, Param.Param f T ∈ fs → erase (Inox.Simplified.substTy σ T) =
        erase (esubst (fun x => σ.lookup x) T)) →
      valTys cs ss (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs = true
  | _, _, .nil, _, fs, hfs, _ => by
    cases fs with
    | nil => simp [param_types, valTys]
    | cons f fs => obtain ⟨g, T0⟩ := f; simp [Inox.Simplified.substParams] at hfs
  | _, _, .cons h hr, hp, fs, hfs, he => by
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at hfs
    | cons f fs =>
      obtain ⟨g, T0⟩ := f
      simp only [Inox.Simplified.substParams, List.cons.injEq, Param.Param.injEq] at hfs
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfs
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true]
      refine ⟨?_, valTys_plain hS hr hp.2 fs rfl fun f T hf => he f T (List.mem_cons_of_mem _ hf)⟩
      rw [← he g T0 List.mem_cons_self]
      exact valTy_plain hS h hp.1
end

/-- A value of a type of `plainField S A` is related to itself at its erased type. -/
theorem tr_self_plain {O : Oracle} {P : Program} {S : List Id} {A : Id → List Ty}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {T : Ty} {v : Value}
    (h : OfTy (pCs P) (pSs P) T v) (hp : plainField S A T = true) : TR O P (erase T) v v :=
  tr_of_cloFree (cloFree_plain hS h hp) (valTy_plain hS h hp)

theorem ofTys_of_forall {cs : List Constructor} {ss : List ADTSort} :
    ∀ {vs : List Value} {Ts : List Ty}, List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts →
      OfTys cs ss (Ts.map (Param.Param "")) vs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (ofTys_of_forall hs)

theorem forall_of_ofTys {cs : List Constructor} {ss : List ADTSort} :
    ∀ {vs : List Value} {Ts : List Ty}, OfTys cs ss (Ts.map (Param.Param "")) vs →
      List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h hs => exact .cons h (forall_of_ofTys hs)

/-- Values of integer or Boolean types have no function values in them. -/
theorem cloFree_ib {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hT T List.mem_cons_self
      cases T <;> simp [intOrBool] at this <;> cases h <;> exact .prim rfl
    · exact cloFree_ib (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

/-- Values of the types of `plainField S A`, of type parameters that `τ` wraps, or Booleans
have no function values in them. -/
theorem cloFree_wrap0 {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hT T List.mem_cons_self with hp | hp | hp
      · exact cloFree_plain hS h hp
      · cases T <;> simp [wrapTy] at hp
        cases h; exact .prim rfl
      · cases h <;> first | exact .prim rfl | simp [primArg] at hp
    · exact cloFree_wrap0 hS (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

/-- `cloFree_wrap0`, and tuples of those types. -/
theorem cloFree_wrap {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true ∨
        ∃ Us, T = .TupleType Us ∧ ∀ U ∈ Us,
          plainField S A U = true ∨ (wrapTy τ U).isSome = true ∨ primArg U = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hT T List.mem_cons_self with hp | hp | hp | ⟨Us, rfl, hUs⟩
      · exact cloFree_wrap0 hS (Ts := [T]) (τ := τ) (fun U hU => by simp at hU; subst hU; exact .inl hp)
          (.cons h .nil) _ List.mem_cons_self
      · exact cloFree_wrap0 hS (Ts := [T]) (τ := τ) (fun U hU => by simp at hU; subst hU; exact .inr (.inl hp))
          (.cons h .nil) _ List.mem_cons_self
      · exact cloFree_wrap0 hS (Ts := [T]) (τ := τ) (fun U hU => by simp at hU; subst hU; exact .inr (.inr hp))
          (.cons h .nil) _ List.mem_cons_self
      · cases h with
        | tuple hv => exact .tuple (cloFree_wrap0 hS hUs (forall_of_ofTys hv))
    · exact cloFree_wrap hS (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

mutual
/-- Values of a type, without function values in them, that are lowered to the same value are
the same, where `K` maps distinct constructors to distinct constructors. -/
theorem vr_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {T : Ty} {v u v' : Value}, OfTy cs ss T v → OfTy cs ss T u → CloFree v → VR K C v v' →
      VR K C u v' → v = u
  | _, _, _, _, hv@(.int _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bool _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.real _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bv _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.char _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@.unit, hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.fp _ _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.rm _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.str _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.tparam _ _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, .refine h, hu, hf, h1, h2 => by
    cases hu with
    | refine hu => exact vr_unique hK h hu hf h1 h2
  | _, _, _, _, .fn, _, hf, _, _ => absurd hf not_cloFree_closure
  | _, _, _, _, .adt hc hs _ hvs he, hu, hf, h1, h2 => by
    have hf' := cloFree_adt (he ▸ hf)
    cases hu with
    | adt hc' hs' _ hus he' =>
      subst he he'
      rw [hs] at hs'
      cases hs'
      cases h1 with
      | prim hp => simp [IsPrim] at hp
      | adt hk hs1 =>
        cases h2 with
        | prim hp => simp [IsPrim] at hp
        | adt hk' hs2 =>
          have := hK _ _ _ hk hk'
          subst this
          rw [hc] at hc'
          cases hc'
          rw [vrs_unique hK hvs hus hf' hs1 hs2]
  | _, _, _, _, .tuple hv, hu, hf, h1, h2 => by
    have hf' := cloFree_tuple hf
    cases hu with
    | tuple hu =>
      cases h1 with
      | prim hp => simp [IsPrim] at hp
      | tuple hs1 =>
        cases h2 with
        | prim hp => simp [IsPrim] at hp
        | tuple hs2 => rw [vrs_unique hK hv hu hf' hs1 hs2]
/-- `vr_unique` of the fields. -/
theorem vrs_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {fs : List Param} {vs us vs' : List Value}, OfTys cs ss fs vs → OfTys cs ss fs us →
      (∀ x ∈ vs, CloFree x) → VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]
end

theorem vrs_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]

open Smtm in
theorem pack_seq_inj {T : SmtType} : ∀ {xs ys : List SmtValue},
    native_pack_seq T xs = native_pack_seq T ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [native_pack_seq] at h
  | x :: xs, y :: ys, h => by
    simp only [native_pack_seq, SmtSeq.cons.injEq] at h
    rw [h.1, pack_seq_inj h.2]

open Smtm in
/-- Strings of characters of nonnegative codes that are the same SMT values are the same. -/
theorem pack_string_inj : ∀ {xs ys : List Int}, (∀ c ∈ xs, 0 ≤ c) → (∀ c ∈ ys, 0 ≤ c) →
    native_pack_string (xs.map Int.toNat) = native_pack_string (ys.map Int.toNat) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    simp [native_pack_string, native_pack_seq] at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [native_pack_string, List.map_cons, native_pack_seq, SmtSeq.cons.injEq,
      SmtValue.Char.injEq] at h
    have h1 := hx x (.head _)
    have h2 := hy y (.head _)
    have e : x.toNat = y.toNat := by simpa using h.1
    rw [show x = y by omega, pack_string_inj (fun c hc => hx c (.tail _ hc))
      (fun c hc => hy c (.tail _ hc)) h.2]

mutual
/-- Values of a type of `plainQField S` that are the same SMT values are the same. -/
theorem trV_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v v' : Value) (T : Ty), plainQField S T = true → HasV D v T → HasV D v' T →
      trV D v = trV D v' → v = v'
  | v, v', T, hT, h1, h2, h => by
    cases T with
    | IntegerType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | BooleanType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | RealType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      obtain ⟨q, rfl, rfl⟩ := h1
      obtain ⟨q', rfl, rfl⟩ := h2
      have hq : q = q' := by simpa [trV, ratOf_num_den, SmtEval.native_rat_to_real] using h
      subst hq; rfl
    | StringType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV, Smtm.SmtValue.Seq.injEq] at h
      rw [pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h]
    | BVType sg w =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV] at h
      injection h with _ hx
      obtain ⟨rfl, rfl, -⟩ := h1
      obtain ⟨rfl, rfl, -⟩ := h2
      rw [hx]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i c tps vs c' tps' vs'
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
      have hl := (hasVs_iff.mp hvs).length_eq
      have hl' := (hasVs_iff.mp hvs').length_eq
      simp only [List.length_map] at hl hl'
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl hl').mp h
      rw [hc] at hc'
      cases hc'
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        rw [trVs_inj_plain hD hS vs vs' (fs.map Prod.snd)
          (fun T hT => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
            exact hfs f hf) hvs hvs' hm]
      · cases hp
    | TupleType Ts =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i vs vs'
      obtain ⟨⟨-, hd⟩, hvs⟩ := h1
      obtain ⟨-, hvs'⟩ := h2
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      have hf := hasVs_iff.mp hvs
      have hf' := hasVs_iff.mp hvs'
      rw [trV_tuple hD hd hf, trV_tuple hD hd hf'] at h
      have hm := (applyVs_inj _ _ _ _ (by simp [hf.length_eq, hf'.length_eq]) h).2
      simp only [plainQField] at hT
      rw [trVs_inj_plain hD hS vs vs' Ts (plainQFields_iff.mp hT) hvs hvs' hm]
    | _ => simp [plainQField] at hT
/-- `trV_inj_plain` of lists. -/
theorem trVs_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → vs = vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    rw [trV_inj_plain hD hS v v' T (hT T (by simp)) h1.1 h2.1 h.1,
      trVs_inj_plain hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1
end

/-- Arguments that the graphs of function variables can't tell apart: the same value, sets of
the same elements, which the kind `.mset` of their parameter reads by their members, or maps of
the same default that look up the same values. -/
def SameEl (v v' : Value) : Prop :=
  v = v' ∨ (∃ A xs A' ys, v = .SetV A xs ∧ v' = .SetV A' ys ∧ ∀ y, y ∈ xs ↔ y ∈ ys) ∨
    ∃ A B xs d A' B' ys, v = .MapV A B xs d ∧ v' = .MapV A' B' ys d ∧
      ∀ k, lookupC xs k d = lookupC ys k d

/-- `getE` at keys of `plainQField` is the lookup of the first entry of the key. -/
theorem getE_plain {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (plainData D S) = true)
    {A : Ty} (hq : plainQField S A = true) {d k : Value} (hk : HasV D k A) :
    ∀ xs : List MapEntry, (∀ e ∈ xs, HasV D (entKey e) A) → getE D d k xs = lookupC xs k d
  | [], _ => rfl
  | .MapEntry a b :: xs, h => by
    have ha : HasV D a A := h _ List.mem_cons_self
    simp only [getE, lookupC, entKey, entVal]
    by_cases hab : a = k
    · subst hab; simp
    · have hne : trV D a ≠ trV D k := fun e => hab (trV_inj_plain hD hS a k A hq ha hk e)
      simp only [hne, hab, ite_false]
      exact getE_plain hD hS hq hk xs fun e he => h e (List.mem_cons_of_mem _ he)

theorem lookupC_not_key {κ δ : Value} : ∀ {es : List MapEntry}, (∀ e ∈ es, entKey e ≠ κ) →
    lookupC es κ δ = δ
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    have hk : k ≠ κ := h _ List.mem_cons_self
    simp only [lookupC, hk, ite_false]
    exact lookupC_not_key fun e he => h e (List.mem_cons_of_mem _ he)

/-- Maps of keys and values of `plainQField` that are the same SMT value have the same default and
look up the same values. -/
theorem trV_map_members {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {A B : Ty} (hqA : plainQField S A = true)
    (hqB : plainQField S B = true) {v v' : Value}
    (h1 : HasV D v (.MapType A B)) (h2 : HasV D v' (.MapType A B)) (h : trV D v = trV D v') :
    SameEl v v' := by
  obtain ⟨A1, B1, xs, d, rfl, hA1, -, hA, -, hk, hd, hxs⟩ := hasV_map h1
  obtain ⟨A2, B2, ys, e, rfl, hA2, -, -, -, -, he, hys⟩ := hasV_map h2
  rw [trV_map_retag (B := B) xs d hA1 hA, trV_map_retag (B := B) ys e hA2 hA] at h
  obtain ⟨hde, hl⟩ := (trV_map_eq hD hA hk hd he hxs hys).mp h
  obtain rfl : d = e := trV_inj_plain hD hS d e B hqB hd he hde
  refine .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, fun k => ?_⟩)
  by_cases hm : ∃ e0 ∈ xs ++ ys, entKey e0 = k
  · obtain ⟨e0, he0, rfl⟩ := hm
    have hke : HasV D (entKey e0) A := by
      rcases List.mem_append.mp he0 with h0 | h0
      · exact (hxs e0 h0).1
      · exact (hys e0 h0).1
    rw [← getE_plain hD hS hqA hke xs fun e he => (hxs e he).1,
      ← getE_plain hD hS hqA hke ys fun e he => (hys e he).1]
    exact trV_inj_plain hD hS _ _ B hqB (getE_props hd hxs A1 B1).1 (getE_props hd hys A2 B2).1
      (hl e0 he0)
  · push Not at hm
    rw [lookupC_not_key fun e he => hm e (List.mem_append_left _ he),
      lookupC_not_key fun e he => hm e (List.mem_append_right _ he)]

/-- Sets of elements of `plainQField` that are the same SMT value have the same elements. -/
theorem trV_set_members {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {E : Ty} (hq : plainQField S E = true) {v v' : Value}
    (h1 : HasV D v (.SetType E)) (h2 : HasV D v' (.SetType E)) (h : trV D v = trV D v') :
    SameEl v v' := by
  cases v <;> simp only [HasV] at h1
  cases v' <;> simp only [HasV] at h2
  rename_i B xs B' ys
  obtain ⟨hB, ⟨hA, -⟩, hx⟩ := h1
  obtain ⟨hB', -, hy⟩ := h2
  rw [trV_retag xs hB hA, trV_retag ys hB' hA] at h
  have hx' := hasVall_iff.mp hx
  have hy' := hasVall_iff.mp hy
  have hm := (trV_set_eq hD hA hx' hy').mp h
  refine .inr (.inl ⟨_, _, _, _, rfl, rfl, fun y => ⟨fun hyx => ?_, fun hyy => ?_⟩⟩)
  · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ((hm (trV D y)).mp (List.mem_map_of_mem hyx))
    rw [trV_inj_plain hD hS z y E hq (hy' z hz) (hx' y hyx) hzy] at hz
    exact hz
  · obtain ⟨z, hz, hzy⟩ := List.mem_map.mp ((hm (trV D y)).mpr (List.mem_map_of_mem hyy))
    rw [trV_inj_plain hD hS z y E hq (hx' z hz) (hy' y hyy) hzy] at hz
    exact hz

/-- Values of types of `qArg` that are the same SMT values are the same, or sets of the same
elements. -/
theorem trVs_sameEl {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, qArg S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) →
      List.Forall₂ SameEl vs vs'
  | [], [], _, _, _, _, _ => .nil
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    refine .cons ?_ (trVs_sameEl hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2)
    have hq := hT T (by simp)
    simp only [qArg, Bool.or_eq_true] at hq
    rcases hq with hq | hq
    · exact .inl (trV_inj_plain hD hS v v' T hq h1.1 h2.1 h.1)
    · cases T with
      | SetType E => exact trV_set_members hD hS hq h1.1 h2.1 h.1
      | MapType A B =>
        simp only [Bool.and_eq_true] at hq
        exact trV_map_members hD hS hq.1 hq.2 h1.1 h2.1 h.1
      | _ => simp at hq
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1

/-- A kind of an argument of a function variable: no set or map read position by position. -/
def ArgKind : LK → Prop
  | .set _ | .map _ _ | .mmap _ _ => False
  | _ => True

/-- A value is neither a set nor a map. -/
def NotColl : Value → Prop
  | .SetV _ _ | .MapV _ _ _ _ => False
  | _ => True

theorem notColl_of_cloFree {v : Value} (h : CloFree v) : NotColl v := by
  cases h with
  | prim hp => cases v <;> simp [IsPrim] at hp <;> trivial
  | adt _ | tuple _ => trivial

theorem vr_not_set {K : Id → Option Id} {C : Codes} {x : Value} {A : Ty} {xs : List Value}
    (h : VR K C x (.SetV A xs)) (hnc : NotColl x) : False := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | set _ _ => exact hnc

theorem vr_not_map {K : Id → Option Id} {C : Codes} {x : Value} {A B : Ty} {xs : List MapEntry}
    {d : Value} (h : VR K C x (.MapV A B xs d)) (hnc : NotColl x) : False := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | map _ _ _ _ => exact hnc

/-- A kind of an argument relates a value to sets of the same elements alike. -/
theorem vk_sameEl {K : Id → Option Id} {C : Codes} {CT : DCodes} {k : LK} (hk : ArgKind k)
    {x v v' : Value} (hnc : (∀ e, k ≠ .mset e) → NotColl x)
    (h : VK K C k x v CT) (hs : SameEl v v') : VK K C k x v' CT := by
  rcases hs with rfl | ⟨A, xs, A', ys, rfl, rfl, hm⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, -⟩
  · exact h
  rotate_left
  · cases k with
    | set _ | map _ _ | mmap _ _ => exact absurd hk id
    | mset e => cases x <;> simp [VK] at h
    | int | prim | any | bool | bv _ _ | real | str =>
      exact absurd h (fun h => vr_not_map (by simpa [VK] using h) (hnc (by simp)))
    | data s | code g =>
      simp only [VK] at h
      cases hp : CT.plain <;> simp only [hp, Bool.cond_true, Bool.cond_false] at h <;>
        first | exact (vr_not_map h.1 (hnc (by simp))).elim | exact (vr_not_map h (hnc (by simp))).elim
    | wrap c => obtain ⟨_, _, _, h⟩ := h; cases h
    | tuple _ => cases x <;> simp [VK] at h
    | char | unit | sbv _ | fp _ _ | rm => simp [VK] at h
    | fn g n => obtain ⟨_, _, _, h, -⟩ := h; simp [mkClo] at h
  cases k with
  | set _ | map _ _ | mmap _ _ => exact absurd hk id
  | mset e =>
    cases x with
    | SetV B zs =>
      simp only [VK, MS, Pm] at h ⊢
      exact ⟨fun z hz => let ⟨x', hx', r⟩ := h.1 z hz; ⟨x', (hm x').mp hx', r⟩,
        fun y hy => h.2 y ((hm y).mpr hy)⟩
    | _ => simp [VK] at h
  | int | prim | any | bool | bv _ _ | real | str =>
    exact absurd h (fun h => vr_not_set (by simpa [VK] using h) (hnc (by simp)))
  | data s | code g =>
    simp only [VK] at h
    cases hp : CT.plain <;> simp only [hp, Bool.cond_true, Bool.cond_false] at h <;>
      first | exact (vr_not_set h.1 (hnc (by simp))).elim | exact (vr_not_set h (hnc (by simp))).elim
  | wrap c => obtain ⟨_, _, _, h⟩ := h; cases h
  | tuple _ => cases x <;> simp [VK] at h
  | char | unit | sbv _ | fp _ _ | rm => simp [VK] at h
  | fn g n => obtain ⟨_, _, _, h, -⟩ := h; simp [mkClo] at h

/-- `vk_sameEl` position by position. -/
theorem vks_sameEl {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {xs vs vs' : List Value}, (∀ k ∈ ks, ArgKind k) →
      List.Forall₂ (fun k x => (∀ e, k ≠ .mset e) → NotColl x) ks xs →
      VKs K C ks xs vs CT → List.Forall₂ SameEl vs vs' → VKs K C ks xs vs' CT
  | [], [], [], [], _, .nil, _, .nil => trivial
  | k :: ks, x :: xs, v :: vs, v' :: vs', hk, .cons hnc hncs, h, .cons hs hss => by
    simp only [VKs] at h ⊢
    exact ⟨vk_sameEl (hk k List.mem_cons_self) hnc h.1 hs,
      vks_sameEl (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) hncs h.2 hss⟩
  | [], _ :: _, _, _, _, hnc, _, _ | _ :: _, [], _, _, _, hnc, _, _ => by cases hnc
  | [], [], _ :: _, _, _, _, h, _ | _ :: _, _ :: _, [], _, _, _, h, _ => by simp [VKs] at h

theorem SameEl.symm {v v' : Value} (h : SameEl v v') : SameEl v' v := by
  rcases h with rfl | ⟨A, xs, A', ys, rfl, rfl, hm⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, hm⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, fun y => (hm y).symm⟩)
  · exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, fun k => (hm k).symm⟩)

theorem sameEls_symm : ∀ {vs vs' : List Value}, List.Forall₂ SameEl vs vs' →
    List.Forall₂ SameEl vs' vs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.symm (sameEls_symm hs)

theorem SameEl.trans {u v w : Value} (h1 : SameEl u v) (h2 : SameEl v w) : SameEl u w := by
  rcases h1 with rfl | ⟨A, xs, A', ys, rfl, rfl, hm⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, hm⟩
  · exact h2
  · rcases h2 with rfl | ⟨C, ys', C', zs, he, rfl, hm'⟩ | ⟨_, _, _, _, _, _, _, he, -, -⟩
    · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, hm⟩)
    · cases he
      exact .inr (.inl ⟨_, _, _, _, rfl, rfl, fun y => (hm y).trans (hm' y)⟩)
    · cases he
  · rcases h2 with rfl | ⟨_, _, _, _, he, -, -⟩ | ⟨C, D, ys', d', C', D', zs, he, rfl, hm'⟩
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, hm⟩)
    · cases he
    · cases he
      exact .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, fun k => (hm k).trans (hm' k)⟩)

theorem sameEls_refl : ∀ vs : List Value, List.Forall₂ SameEl vs vs
  | [] => .nil
  | _ :: vs => .cons (.inl rfl) (sameEls_refl vs)

theorem sameEls_trans : ∀ {us vs ws : List Value}, List.Forall₂ SameEl us vs →
    List.Forall₂ SameEl vs ws → List.Forall₂ SameEl us ws
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons (h.trans h') (sameEls_trans hs hs')

/-- Arguments of the same elements and lookups as arguments that are the same up to closures of
the same function and code are the same up to such closures as arguments of the same elements
and lookups as the latter: sets and maps are not closures. -/
theorem sameEls_sameArgs : ∀ {us vs ws : List Value}, List.Forall₂ SameEl us vs →
    List.Forall₂ SameArg vs ws → ∃ us', List.Forall₂ SameArg us us' ∧ List.Forall₂ SameEl us' ws
  | _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | u :: _, _, w :: _, .cons h hs, .cons h' hs' => by
    obtain ⟨us', h1, h2⟩ := sameEls_sameArgs hs hs'
    rcases h with rfl | ⟨A, xs, A', ys, rfl, rfl, hm⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, hm⟩
    · exact ⟨w :: us', .cons h' h1, .cons (.inl rfl) h2⟩
    · rcases h' with rfl | ⟨_, _, _, _, he, -⟩
      · exact ⟨_ :: us', .cons (.inl rfl) h1, .cons (.inr (.inl ⟨_, _, _, _, rfl, rfl, hm⟩)) h2⟩
      · simp [mkClo] at he
    · rcases h' with rfl | ⟨_, _, _, _, he, -⟩
      · exact ⟨_ :: us', .cons (.inl rfl) h1,
          .cons (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, hm⟩)) h2⟩
      · simp [mkClo] at he

/-- The value `w` is a function value of the type of those whose applications call `g`. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) (g : Id) (w : Value) : Prop :=
  ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true

/-- A type of `primEK` is a type of the bridge that it compares. -/
theorem primEK_ty {D : List Data} {E : Ty} {p : PK} (hE : primEK E = some p) :
    FragTy D E ∧ EqTy D E := by
  have hq : EqTy D E := by
    cases E <;> simp [primEK] at hE <;> exact ⟨by simp [Fo], .inl (by simp [Flat])⟩
  refine ⟨?_, hq⟩
  cases E with
  | BVType sg w =>
    cases sg <;> simp only [primEK] at hE
    · split at hE
      · next hw => exact hw
      · cases hE
    · cases hE
  | _ => first | trivial

/-- A value of a type of `primEK`: of its kind, of the primitive kind, primitive, and of that
type for the bridge. -/
theorem primEK_el {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {E : Ty} {p : PK}
    (hE : primEK E = some p) {x : Value} (hx : OfTy cs ss E x) :
    Has T Cd (EK.prim p).lk x ∧ p.ofV x ∧ IsPrim x = true ∧ HasV D x E := by
  cases E with
  | IntegerType =>
    simp only [primEK, Option.some.injEq] at hE; subst hE
    cases hx; exact ⟨.int _, ⟨_, rfl⟩, rfl, trivial⟩
  | BooleanType =>
    simp only [primEK, Option.some.injEq] at hE; subst hE
    cases hx; exact ⟨.bool _, ⟨_, rfl⟩, rfl, trivial⟩
  | RealType =>
    simp only [primEK, Option.some.injEq] at hE; subst hE
    cases hx with
    | real h =>
    obtain ⟨q, rfl, rfl⟩ := h
    exact ⟨.real (rat_canon q), ⟨_, _, rfl⟩, rfl, ⟨q, rfl, rfl⟩⟩
  | BVType sg w =>
    cases sg
    · simp only [primEK] at hE
      split at hE
      · simp only [Option.some.injEq] at hE; subst hE
        cases hx with
        | bv h => exact ⟨.bv h, ⟨_, rfl⟩, rfl, ⟨rfl, rfl, h⟩⟩
      · cases hE
    · simp [primEK] at hE
  | _ => simp [primEK] at hE

theorem keyInf_keyRes {D : List Data} {A : Ty} (h : keyRes A = true) : KeyInf D A := by
  cases A <;> simp [keyRes] at h <;> intro uc <;> simp [trT, Smtm.__smtx_is_finite_type, Smtm.__smtx_type_bounded]

theorem pw_refl {R : Value → Value → Prop} : ∀ {xs : List Value}, (∀ x ∈ xs, R x x) → Pw R xs xs
  | [], _ => trivial
  | x :: _xs, h => ⟨h x (.head _), pw_refl fun y hy => h y (.tail _ hy)⟩

theorem pwE_refl {Rk Rw : Value → Value → Prop} : ∀ {es : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ es → Rk k k ∧ Rw w w) → PwE Rk Rw es es
  | [], _ => trivial
  | .MapEntry k w :: _es, h =>
    ⟨(h k w (.head _)).1, (h k w (.head _)).2, pwE_refl fun a b hm => h a b (.tail _ hm)⟩

theorem noColl_of_prim {v : Value} (h : IsPrim v = true) : NoColl v := by
  cases v <;> simp_all [IsPrim, NoColl]

mutual
/-- A plain value holds no function values. -/
theorem noClo_of_plain : ∀ {v : Value}, Plain v → has_closure v = false
  | .TupleV _, h | .ADTV _ _ _, h => by
    simp only [Plain, has_closure] at h ⊢
    exact noClos_of_plains h
  | .ClosureV _ _ _, h | .SetV _ _, h | .MapV _ _ _ _, h | .BagV _ _, h | .PropV _ _, h => by
    simp [Plain] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _
  | .StringV _, _ | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => by
    simp [has_closure]
/-- `noClo_of_plain` of each value. -/
theorem noClos_of_plains : ∀ {vs : List Value}, Plains vs → any_has_closure vs = false
  | [], _ => by simp [any_has_closure]
  | _ :: _, ⟨h1, h2⟩ => by
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨noClo_of_plain h1, noClos_of_plains h2⟩
end

mutual
/-- A value without collections outside closures and without function values is plain. -/
theorem plain_of_noColl : ∀ {v : Value}, NoColl v → has_closure v = false → Plain v
  | .TupleV _, h, hc | .ADTV _ _ _, h, hc => by
    simp only [NoColl, has_closure, Plain] at h hc ⊢
    exact plains_of_noColls h hc
  | .ClosureV _ _ _, _, hc => by simp [has_closure] at hc
  | .SetV _ _, h, _ | .MapV _ _ _ _, h, _ | .BagV _ _, h, _ | .PropV _ _, h, _ => by
    simp [NoColl] at h
  | .IntV _, _, _ | .BoolV _, _, _ | .UnitV, _, _ | .CharV _, _, _ | .RealV _ _, _, _
  | .StringV _, _, _ | .BVV _ _ _, _, _ | .FPV _ _ _, _, _ | .RoundingModeV _, _, _ => by
    simp [Plain]
/-- `plain_of_noColl` of each value. -/
theorem plains_of_noColls : ∀ {vs : List Value}, NoColls vs → any_has_closure vs = false →
    Plains vs
  | [], _, _ => trivial
  | _ :: _, ⟨h1, h2⟩, hc => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at hc
    exact ⟨plain_of_noColl h1 hc.1, plains_of_noColls h2 hc.2⟩
end

/-- A value of a type of `primEK` is lowered to itself. -/
theorem lowerIn_primEK {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {τ : List (Id × Id)} {E : Ty} {p : PK} (hp : primEK E = some p) {x : Value}
    (hx : OfTy cs ss E x) : lowerIn cs ss cd K τ E x = x := by
  cases E <;> simp [primEK] at hp <;> (try rename_i sg w; cases sg) <;> cases hx <;>
    simp_all [lowerIn, wrapTy, lowerT, lowerV]

/-- A type of `primEK` is lowered to itself. -/
theorem lowTy_primEK {τs : List (Id × Id)} {μ : List (Ty × Id)} {E : Ty} {p : PK}
    (hp : primEK E = some p) : lowTy τs μ E = E := by
  cases E <;> simp_all [lowTy, primEK]

/-- Sets and maps of `collRes` are lowered to themselves, the elements of sets in their canonical
order (`canonL`), values of their types for the bridge, related to themselves by the kind of their
type, and hold no collections other than of primitive values. -/
theorem collRes_res {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {U : Ty}
    (hU : collRes U = true) {r : Value} (hr : OfTy cs ss U r) :
    NoCollR U r ∧ HasV D (lowerR cs ss cd K τ τs μ U r) U ∧
      Has T Cd (resKindOfTy U) r ∧ VK K C (resKindOfTy U) r (lowerR cs ss cd K τ τs μ U r) := by
  cases U with
  | SetType E =>
    simp only [collRes] at hU
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hU
    cases hr with
    | @set _ A' xs hxs he hn =>
    have hel := fun x hx => primEK_el (D := D) (T := T) (Cd := Cd) hp (hxs x hx)
    have hE := erase_readTy (readTy_of_primEK hU)
    have ht := primEK_ty (D := D) hp
    have hq : lowerR cs ss cd K τ τs μ (.SetType E) (.SetV A' xs) = .SetV E (canonL xs) := by
      have hx : ∀ x ∈ xs, lowerIn cs ss cd K τ E x = x := fun x hx => lowerIn_primEK hp (hxs x hx)
      simp only [lowerR, lowTy_primEK hp, List.map_congr_left hx]
      simp
    refine ⟨fun x hx => plain_of_prim (hel x hx).2.2.1, ?_, ?_, ?_⟩
    · rw [hq]
      exact hasV_set_of' hE ht.1 (.inl ht.2) fun x hx => (hel x ((mem_canonL xs x).mp hx)).2.2.2
    · simp only [resKindOfTy, hp]
      refine .mset (fun x hx => (hel x hx).1) ?_ ?_
      · show erase _ = p.ty
        rw [he, hE, ← primEK_eq_ty hp]
      · exact hn fun x hx => eqPrim_of_ofV (hel x hx).2.1
    · simp only [resKindOfTy, hp, hq, VK, MS]
      exact ⟨fun x hx => ⟨x, (mem_canonL xs x).mpr hx, (hel x hx).2.1, rfl⟩,
        fun x hx => ⟨x, (mem_canonL xs x).mp hx, (hel x ((mem_canonL xs x).mp hx)).2.1, rfl⟩⟩
  | MapType A B =>
    simp only [collRes, Bool.and_eq_true] at hU
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (primEK_of_keyRes hU.1)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hU.2
    cases hr with
    | @map _ _ A' B' es d hk hw hd hek hew hn =>
    have hkl := fun a b hm => primEK_el (D := D) (T := T) (Cd := Cd) hp (hk a b hm)
    have hwl := fun a b hm => primEK_el (D := D) (T := T) (Cd := Cd) hq (hw a b hm)
    have hdl := primEK_el (D := D) (T := T) (Cd := Cd) hq hd
    have hA := erase_readTy (readTy_of_primEK (primEK_of_keyRes hU.1))
    have hB := erase_readTy (readTy_of_primEK hU.2)
    have htA := primEK_ty (D := D) hp
    have htB := primEK_ty (D := D) hq
    have hsub := sortKeys_dropX_subset d es
    have hsm : ∀ en ∈ sortKeys (dropX d es), lowEntIn cs ss cd K τ A B en = en := by
      intro en hm
      cases en with
      | MapEntry a b =>
        have hm' := hsub hm
        simp only [lowEntIn, lowerIn_primEK hp (hk a b hm'), lowerIn_primEK hq (hw a b hm')]
    have hlr : lowerR cs ss cd K τ τs μ (.MapType A B) (.MapV A' B' es d) =
        .MapV A B (sortKeys (dropX d es)) d := by
      simp only [lowerR, lowTy_primEK hp, lowTy_primEK hq, List.map_congr_left hsm,
        lowerIn_primEK hq hd]
      simp
    refine ⟨⟨fun a b hm => ⟨plain_of_prim (hkl a b hm).2.2.1, plain_of_prim (hwl a b hm).2.2.1⟩,
      plain_of_prim hdl.2.2.1⟩, ?_, ?_, ?_⟩
    · rw [hlr]
      refine hasV_map_of' hA hB htA.1 htB.1 (keyInf_keyRes hU.1) htA.2
        htB.2 hdl.2.2.2 fun e he => ?_
      cases e with
      | MapEntry a b =>
        have he' := hsub he
        exact ⟨(hkl a b he').2.2.2, (hwl a b he').2.2.2⟩
    · simp only [resKindOfTy, hp, hq]
      refine .mmap (fun a b hm => (hkl a b hm).1) (fun a b hm => (hwl a b hm).1) hdl.1 ?_ ?_
        (hn fun a ha => ?_)
      · show erase _ = p.ty
        rw [hek, hA, ← primEK_eq_ty hp]
      · show erase _ = q.ty
        rw [hew, hB, ← primEK_eq_ty hq]
      · obtain ⟨b, hm⟩ := entryKeys_mem ha
        exact eqPrim_of_ofV (hkl a b hm).2.1
    · simp only [resKindOfTy, hp, hq, hlr, VK]
      exact ⟨⟨hdl.2.1, rfl⟩, sortKeys (dropX d es), hsub, sortKeys_stableD d es,
        pwE_refl (fun a b hm =>
        have hm' := hsub hm
        ⟨⟨(hkl a b hm').2.1, rfl⟩, ⟨(hwl a b hm').2.1, rfl⟩⟩), .inl rfl⟩
  | _ => simp [collRes] at hU

mutual
/-- Values of the types that data maps lower hold no collections outside closures. -/
theorem noColl_fieldTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → fieldTyOk M T T' = true → NoColl v
  | _, _, _, .int _, _ | _, _, _, .bool _, _ | _, _, _, .real _, _ => by simp [NoColl]
  | _, _, T', .bv _, h | _, _, T', .char _, h | _, _, T', .unit, h | _, _, T', .fp _ _, h
  | _, _, T', .rm _, h | _, _, T', .str _, h | _, _, T', .tparam _ _, h | _, _, T', .fn, h
  | _, _, T', .set _ _ _, h | _, _, T', .map _ _ _ _ _ _, h => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', .refine hv, h => noColl_fieldTy hM hv (by rw [fieldTyOk] at h; exact h)
  | _, _, T', @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h => by
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · split at hk
      · simp only [Bool.and_eq_true] at hk
        simp only [NoColl]
        exact noColls_fieldsMatch hM hvs hk.2
      · cases hk
    · cases hk
/-- `noColl_fieldTy` of each field. -/
theorem noColls_fieldsMatch {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {fs' : List (Id × Ty)}, OfTys cs ss fs vs →
      fieldsMatch M fs fs' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [fieldsMatch] at h
  | _, _, (_, _) :: _, @OfTys.cons _ _ _ T _ _ _ hv hr, h => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_fieldsMatch hM hr h.2⟩
    rcases h.1 with h1 | ⟨h1, -⟩
    · exact noColl_fieldTy hM hv h1
    · cases T <;> simp [isArrow] at h1
      · cases hv; simp [NoColl]
      · cases hv
end

mutual
/-- Values of the tuple types that data maps lower hold no collections outside closures. -/
theorem noColl_tupTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → tupTyOk D M T T' = true → NoColl v
  | _, _, _, @OfTy.tuple _ _ Ts vs h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    simp only [NoColl]
    exact noColls_tupTys hM h hts
  | _, _, _, .int .., hT | _, _, _, .bool .., hT | _, _, _, .real .., hT
  | _, _, _, .bv .., hT | _, _, _, .tparam .., hT | _, _, _, .refine .., hT
  | _, _, _, .fn .., hT | _, _, _, .set .., hT | _, _, _, .map .., hT
  | _, _, _, .adt .., hT | _, _, _, .char .., hT | _, _, _, .unit, hT
  | _, _, _, .str .., hT | _, _, _, .fp .., hT | _, _, _, .rm .., hT => by
    simp [tupTyOk] at hT
/-- `noColl_tupTy` of each component. -/
theorem noColls_tupTys {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [tupTysOk] at h
  | _, _, _ :: _, .cons hv hr, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_tupTys hM hr h.2⟩
    rcases h.1 with h1 | h1
    · exact noColl_fieldTy hM hv h1
    · exact noColl_tupTy hM hv h1
end

/-- The sets of `resOk` of wrappers of type parameters and of datatypes: their elements are of the
types of their kinds in the bridge, lowered as `lowerIn` lowers them, related to them by the
kind of the elements, and without collections outside closures. -/
theorem smRes_res {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {C : Codes} {τ τs : List (Id × Id)} {ds : Id → Bool} {E T' : Ty}
    (hM : dataMapOk cs ss K D M = true) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (hE : smElTy E = true)
    (h : smTyOk D τ τs ds M (.SetType E) T' = true) {r : Value} (hr : OfTy cs ss (.SetType E) r) :
    NoCollR (.SetType E) r ∧ (FoData D → HasV D (lowerR cs ss cd K τ τs M (.SetType E) r) T') ∧
      ((∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) →
        Has T Cd (resKind τ ds (.SetType E)) r) ∧
      VK K C (resKind τ ds (.SetType E)) r (lowerR cs ss cd K τ τs M (.SetType E) r) := by
  simp only [smTyOk, Bool.and_eq_true] at h
  obtain ⟨⟨hk, hty⟩, hel⟩ := h
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds E).isSome = true by
    simpa [smKind] using hk)
  cases hr with
  | @set _ A' xs hxs hA' hn' =>
  -- each element: its kind, its lowering, and the type of its lowering
  have hx : ∀ x ∈ xs, ((∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      Has T Cd (.data s) x) → Has T Cd e.lk x) ∧ VE K C e x (lowerIn cs ss cd K τ E x) ∧
      Plain x ∧ HasV D (lowerIn cs ss cd K τ E x) (lowTy τs M E) := by
    intro x hxm
    have hxt := hxs x hxm
    cases E with
    | TypeParameter a =>
      simp only [ekTyOk] at hel
      split at hel
      · next c s hc hs =>
        simp only [Bool.and_eq_true] at hel
        simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
        subst he
        cases hxt with
        | tparam _ i =>
          have hw : wrapTy τ (.TypeParameter a) = some c := by simp [wrapTy, hc]
          simp only [lowerIn, hw, lowTy, hs]
          exact ⟨fun _ => .wrap i, ⟨i, [], rfl, rfl⟩, by simp [Plain], wrapOk_hasV hel.1.1 i⟩
      · cases hel
    | ADTType s Us =>
      cases Us with
      | nil =>
        simp only [ekOf] at he
        split at he
        · next hds =>
          cases he
          have hf := hDs s hds
          have hl := lower_tyL hM hC hxt hf (lowerT_low cs ss cd K (.ADTType s []) x)
          rw [lowerIn_none (by simp [wrapTy])]
          exact ⟨fun hDk => hDk s hds x hxt, hl.1,
            plain_of_noColl (noColl_fieldTy hM hxt hf) (hNC s hds x hxt), hl.2⟩
        · cases he
      | cons _ _ => simp [smElTy] at hE
    | _ => simp [smElTy] at hE
  have hq : lowerR cs ss cd K τ τs M (.SetType E) (.SetV A' xs) =
      .SetV (lowTy τs M E) (canonL (xs.map (lowerIn cs ss cd K τ E))) := rfl
  have hR : resKind τ ds (.SetType E) = .mset e := by
    simp [resKind, wrapTy, he]
  refine ⟨fun x hxm => (hx x hxm).2.2.1, ?_, ?_, ?_⟩
  · intro hF
    rw [hq]
    simp only [smTy]
    refine hasV_set_of' (erase_frag (ek_frag hF hel)) (ek_frag hF hel) (.inl (ek_eqTy hF hel))
      fun y hy => ?_
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp ((mem_canonL _ y).mp hy)
    exact (hx x hxm).2.2.2
  · intro hDk
    rw [hR]
    exact .mset (fun x hxm => (hx x hxm).1 hDk) (EK.storedOk_erase (ekOf_storedOk he) hA')
      (EK.distinct_of_ofTy (fun x hxm => (hx x hxm).1 hDk) hn')
  · rw [hR, hq]
    simp only [VK, MS]
    refine ⟨fun x hxm => ⟨_, (mem_canonL _ _).mpr (List.mem_map_of_mem hxm), (hx x hxm).2.1⟩,
      fun y hy => ?_⟩
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp ((mem_canonL _ y).mp hy)
    exact ⟨x, hxm, (hx x hxm).2.1⟩

theorem pwE_map {Rk Rw : Value → Value → Prop} {cs : List Constructor} {ss : List ADTSort}
    {K : Id → Option Id} {τ : List (Id × Id)} {A B : Ty} : ∀ {es : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ es →
      Rk a (lowerIn cs ss cd K τ A a) ∧ Rw b (lowerIn cs ss cd K τ B b)) →
    PwE Rk Rw es (es.map (lowEntIn cs ss cd K τ A B))
  | [], _ => trivial
  | .MapEntry a b :: _es, h =>
    ⟨(h a b (.head _)).1, (h a b (.head _)).2, pwE_map fun a b hm => h a b (.tail _ hm)⟩

/-- A key or value of a map of `smMapTy`: of its kind, related to its lowering, plain where the
values of the datatypes of `ds` hold no function values, and lowered to a value of the lowered
type. -/
theorem mapEl_res {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {C : Codes} {τ τs : List (Id × Id)} {ds : Id → Bool} {E : Ty}
    {e : EK} (hM : dataMapOk cs ss K D M = true) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (hE : (smElTy E || E matches .IntegerType || E matches .BooleanType) = true)
    (he : ekOf τ ds E = some e) (hel : ekTyOk D τ τs M E = true) {x : Value}
    (hxt : OfTy cs ss E x) :
    ((∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) →
      Has T Cd e.lk x) ∧ VE K C e x (lowerIn cs ss cd K τ E x) ∧
      Plain x ∧ HasV D (lowerIn cs ss cd K τ E x) (lowTy τs M E) := by
  cases E with
  | IntegerType =>
    simp only [ekOf, Option.some.injEq] at he; subst he
    have hl : lowerIn cs ss cd K τ .IntegerType x = x := by
      cases hxt; simp [lowerIn, wrapTy, lowerT, lowerV]
    obtain ⟨h1, h2, h3, h4⟩ := primEK_el (D := D) (T := T) (Cd := Cd) (p := .int) rfl hxt
    rw [hl]
    exact ⟨fun _ => h1, ⟨h2, rfl⟩, plain_of_prim h3, h4⟩
  | BooleanType =>
    simp only [ekOf, Option.some.injEq] at he; subst he
    have hl : lowerIn cs ss cd K τ .BooleanType x = x := by
      cases hxt; simp [lowerIn, wrapTy, lowerT, lowerV]
    obtain ⟨h1, h2, h3, h4⟩ := primEK_el (D := D) (T := T) (Cd := Cd) (p := .bool) rfl hxt
    rw [hl]
    exact ⟨fun _ => h1, ⟨h2, rfl⟩, plain_of_prim h3, h4⟩
  | TypeParameter a =>
    simp only [ekTyOk] at hel
    split at hel
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hel
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hxt with
      | tparam _ i =>
        have hw : wrapTy τ (.TypeParameter a) = some c := by simp [wrapTy, hc]
        simp only [lowerIn, hw, lowTy, hs]
        exact ⟨fun _ => .wrap i, ⟨i, [], rfl, rfl⟩, by simp [Plain], wrapOk_hasV hel.1.1 i⟩
    · cases hel
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        have hf := hDs s hds
        have hl := lower_tyL hM hC hxt hf (lowerT_low cs ss cd K (.ADTType s []) x)
        rw [lowerIn_none (by simp [wrapTy])]
        exact ⟨fun hDk => hDk s hds x hxt, hl.1,
          plain_of_noColl (noColl_fieldTy hM hxt hf) (hNC s hds x hxt), hl.2⟩
      · cases he
    | cons _ _ => simp [smElTy] at hE
  | _ => simp [smElTy] at hE

/-- Maps of `smMapTy` that the query reads as its own map variables (`smTyOk`): their keys,
values and default are lowered at their types, of the kinds of `ekOf`, the entries in the order of
the codes of their keys (`sortKeys`), member by member. -/
theorem smMapRes_res {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {C : Codes} {τ τs : List (Id × Id)} {ds : Id → Bool} {A B T' : Ty}
    (hM : dataMapOk cs ss K D M = true) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (hE : smMapTy A B = true)
    (h : smTyOk D τ τs ds M (.MapType A B) T' = true) {r : Value}
    (hr : OfTy cs ss (.MapType A B) r) :
    NoCollR (.MapType A B) r ∧
      (FoData D → HasV D (lowerR cs ss cd K τ τs M (.MapType A B) r) T') ∧
      ((∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) →
        Has T Cd (resKind τ ds (.MapType A B)) r) ∧
      ∀ CT, VK K C (resKind τ ds (.MapType A B)) r (lowerR cs ss cd K τ τs M (.MapType A B) r)
        CT := by
  have hE0 := hE
  simp only [smMapTy, Bool.and_eq_true] at hE
  obtain ⟨⟨hEa, hEb⟩, -⟩ := hE
  simp only [smTyOk, Bool.and_eq_true] at h
  obtain ⟨⟨hk, hty⟩, ⟨hA, hB⟩, hinf⟩ := h
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  simp only [smKind] at hk
  split at hk
  · next k w hka hwb =>
    obtain ⟨t, u, es, d, rfl⟩ : ∃ t u es d, r = .MapV t u es d := by
      cases hr; exact ⟨_, _, _, _, rfl⟩
    cases hr with
    | map hk' hw' hd hek' hew' hn' =>
    have fa := fun a b hm =>
      mapEl_res (T := T) (Cd := Cd) (C := C) hM hC hDs hNC hEa hka hA (hk' a b hm)
    have fb := fun a b hm =>
      mapEl_res (T := T) (Cd := Cd) (C := C) hM hC hDs hNC hEb hwb hB (hw' a b hm)
    have fd := mapEl_res (T := T) (Cd := Cd) (C := C) hM hC hDs hNC hEb hwb hB hd
    have hsub := sortKeys_dropX_subset d es
    have hq : lowerR cs ss cd K τ τs M (.MapType A B) (.MapV t u es d) =
        .MapV (lowTy τs M A) (lowTy τs M B) ((sortKeys (dropX d es)).map (lowEntIn cs ss cd K τ A B))
          (lowerIn cs ss cd K τ B d) := by
      simp only [lowerR]
    have hR : resKind τ ds (.MapType A B) = .mmap k w := by
      simp [resKind, wrapTy, hE0, hka, hwb]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [NoCollR]
      exact ⟨fun a b hm => ⟨(fa a b hm).2.2.1, (fb a b hm).2.2.1⟩, fd.2.2.1⟩
    · intro hF
      rw [hq]
      simp only [smTy]
      refine hasV_map_of' (erase_frag (ek_frag hF hA)) (erase_frag (ek_frag hF hB))
        (ek_frag hF hA) (ek_frag hF hB) (infSort_finite hinf) (ek_eqTy hF hA) (ek_eqTy hF hB)
        fd.2.2.2 fun en hm => ?_
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
      exact ⟨(fa a b (hsub hab)).2.2.2, (fb a b (hsub hab)).2.2.2⟩
    · intro hDk
      rw [hR]
      exact .mmap (fun a b hm => (fa a b hm).1 hDk) (fun a b hm => (fb a b hm).1 hDk) (fd.1 hDk)
        (EK.storedOk_erase (ekOf_storedOk hka) hek') (EK.storedOk_erase (ekOf_storedOk hwb) hew')
        (EK.distinct_of_ofTy (fun a ha => by
          obtain ⟨b, hm⟩ := entryKeys_mem ha
          exact (fa a b hm).1 hDk) hn')
    · intro CT
      rw [hR, hq]
      simp only [VK]
      exact ⟨fd.2.1, sortKeys (dropX d es), hsub, sortKeys_stableD d es,
        pwE_map (fun a b hm => ⟨(fa a b (hsub hm)).2.1, (fb a b (hsub hm)).2.1⟩),
        .inr ⟨pwE_map (fun a b hm => ⟨trivial, .noClo (noClo_of_plain (fb a b (hsub hm)).2.2.1)⟩),
          .noClo (noClo_of_plain fd.2.2.1)⟩⟩
  · cases hk

/-- Characters, the value of the unit type, floating-point numbers, rounding modes and signed
bit-vectors are lowered to values of the types that `convEq` and `sbvEq` match them with, and hold
no collections. -/
theorem convRes_lower {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {U T' : Ty}
    (h : convEq D M U T' = true ∨ sbvEq U T' = true) {r : Value} (hr : OfTy cs ss U r) :
    HasV D (lowerT cs ss cd K U r) T' ∧ NoColl r := by
  cases hr with
  | char hc =>
    cases T' <;> simp [convEq, sbvEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by simp [NoColl]⟩
    simp [lowerT, lowerV, HasV]; omega
  | unit =>
    simp only [convEq, sbvEq] at h
    refine ⟨?_, by simp [NoColl]⟩
    cases T' <;> simp [tupTyOk] at h
    rename_i Ts'
    cases Ts' <;> simp [tupTysOk] at h
    simp [lowerT, lowerV, HasV, HasVs, FragTy, FragTys, h]
  | bv hb =>
    rename_i sg w x
    cases sg
    · cases T' <;> simp [convEq, sbvEq] at h
    · cases T' <;> simp [convEq, sbvEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by simp [NoColl]⟩
      simp [lowerT, lowerV, HasV]; omega
  | fp hx _ =>
    cases T' <;> simp [convEq, sbvEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hw⟩
    refine ⟨?_, by simp [NoColl]⟩
    simp [lowerT, lowerV, HasV]; omega
  | rm m =>
    cases T' <;> simp [convEq, sbvEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by simp [NoColl]⟩
    simp [lowerT, lowerV, HasV]; cases m <;> decide
  | _ => first | (simp [convEq, sbvEq] at h)

/-- Characters, the value of the unit type, floating-point numbers, rounding modes and signed
bit-vectors are of the kinds of `resKindOfTy`, which relate them to what they are lowered to. -/
theorem convRes_vk {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {C : Codes} {U T' : Ty}
    (h : convEq D M U T' = true ∨ sbvEq U T' = true) {r : Value} (hr : OfTy cs ss U r) :
    Has T Cd (resKindOfTy U) r ∧ VK K C (resKindOfTy U) r (lowerT cs ss cd K U r) := by
  cases hr with
  | char hc => exact ⟨.char hc, by simp [resKindOfTy, VK, lowerT, lowerV]⟩
  | unit => exact ⟨.unit, by simp [resKindOfTy, VK, lowerT, lowerV]⟩
  | bv hb =>
    rename_i sg w x
    cases sg
    · cases T' <;> simp [convEq, sbvEq] at h
    · exact ⟨.sbv hb, by simp [resKindOfTy, VK, lowerT, lowerV]⟩
  | fp hx hc => exact ⟨.fp hx hc, by simp [resKindOfTy, VK, lowerT, lowerV]⟩
  | rm m => exact ⟨.rm m, by simp [resKindOfTy, VK, lowerT, lowerV]⟩
  | _ => first | (simp [convEq, sbvEq] at h)

/-- What `resOk` asks of a type of sets. -/
theorem resOk_set {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {E T' : Ty} (h : resOk D M τ τs ds (.SetType E) T' = true) :
    (Inox.Lowered.tyEq 100 T' (.SetType E) = true ∧ collRes (.SetType E) = true) ∨
      (smElTy E = true ∧
        smTyOk D τ τs ds M (.SetType E) T' = true) := by
  unfold resOk at h
  simp only [wrapTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((((⟨-, hU⟩ | ⟨hU, -⟩) | hf) | hc) | hc) | h) | h)
  · exfalso; revert hU; simp
  · exfalso; revert hU; simp
  · exfalso; simp [tupTyOk] at hf
  · exfalso; revert hc; cases T' <;> simp [convEq]
  · exfalso; revert hc; cases T' <;> simp [sbvEq]
  · exact .inl h
  · exact .inr h

theorem resOk_map {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {A B T' : Ty} (hAB : smMapTy A B = true) (h : resOk D M τ τs ds (.MapType A B) T' = true) :
    smTyOk D τ τs ds M (.MapType A B) T' = true := by
  unfold resOk at h
  simp only [wrapTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((((⟨-, hU⟩ | ⟨hU, -⟩) | hf) | hc) | hc) | ⟨-, hcl⟩) | ⟨-, h⟩)
  · exfalso; revert hU; simp
  · exfalso; revert hU; simp
  · exfalso; simp [tupTyOk] at hf
  · exfalso; revert hc; cases T' <;> simp [convEq]
  · exfalso; revert hc; cases T' <;> simp [sbvEq]
  · exfalso; rw [smMapTy_of_collRes hcl] at hAB; cases hAB
  · exact h

/-- What `resOk` asks of a type of maps not of `smMapTy`. -/
theorem resOk_map_coll {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)}
    {ds : Id → Bool} {A B T' : Ty} (hAB : smMapTy A B = false)
    (h : resOk D M τ τs ds (.MapType A B) T' = true) :
    Inox.Lowered.tyEq 100 T' (.MapType A B) = true ∧ collRes (.MapType A B) = true := by
  unfold resOk at h
  simp only [wrapTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((((⟨-, hU⟩ | ⟨hU, -⟩) | hf) | hc) | hc) | h) | ⟨h, -⟩)
  · exfalso; revert hU; simp
  · exfalso; revert hU; simp
  · exfalso; simp [tupTyOk] at hf
  · exfalso; revert hc; cases T' <;> simp [convEq]
  · exfalso; revert hc; cases T' <;> simp [sbvEq]
  · exact h
  · exfalso; simp [hAB] at h

/-- A type that is neither a set nor a map is not of `lowR`. -/
theorem lowR_false {U : Ty} (hS : ∀ E, U ≠ .SetType E)
    (hM : ∀ A B, U ≠ .MapType A B) : lowR U = false := by
  cases U with
  | SetType E => exact absurd rfl (hS E)
  | MapType A B => exact absurd rfl (hM A B)
  | _ => rfl

theorem resOk_lower {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {τ τs : List (Id × Id)} {ds : Id → Bool} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (h : resOk D M τ τs ds U T' = true) {r : Value}
    (hr : OfTy cs ss U r) : HasV D (lowerR cs ss cd K τ τs M U r) T' := by
  by_cases hS : ∃ E, U = .SetType E
  · obtain ⟨E, rfl⟩ := hS
    rcases resOk_set h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Inox.Lowered.tyEq_eq _ _ _ h1]
      exact (collRes_res (cd := cd) (D := D) (K := K) (T := fun _ => none)
        (Cd := fun _ _ => True) (C := fun _ => none) h2 hr).2.1
    · exact (smRes_res (T := fun _ => none) (Cd := fun _ _ => True)
        (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hDs hNC
        h1 h2 hr).2.1 hF
  push Not at hS
  by_cases hMp : ∃ A B, U = .MapType A B
  · obtain ⟨A, B, rfl⟩ := hMp
    by_cases hAB : smMapTy A B = true
    · exact (smMapRes_res (T := fun _ => none) (Cd := fun _ _ => True)
        (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hDs hNC
        hAB (resOk_map hAB h) hr).2.1 hF
    · obtain ⟨h1, h2⟩ := resOk_map_coll (by simpa using hAB) h
      rw [Inox.Lowered.tyEq_eq _ _ _ h1]
      exact (collRes_res (cd := cd) (D := D) (K := K) (T := fun _ => none)
        (Cd := fun _ _ => True) (C := fun _ => none) h2 hr).2.1
  push Not at hMp
  have hL := lowR_false hS hMp
  rw [lowerR_other hL]
  unfold resOk at h
  split at h
  · next c hw =>
    split at h
    · cases U <;> simp [wrapTy] at hw
      cases hr with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw]
        exact wrapOk_hasV h i
    · cases h
  · next hw =>
    rw [lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((((⟨he, hU⟩ | ⟨-, hf⟩) | hf) | hc) | hc) | ⟨he, hcl⟩) | ⟨hs, -⟩)
    rotate_left 3
    · exact (convRes_lower (.inl hc) hr).1
    · exact (convRes_lower (M := M) (.inr hc) hr).1
    · rw [Inox.Lowered.tyEq_eq _ _ _ he]
      have := (collRes_res (cd := cd) (D := D) (K := K) (T := fun _ => none)
        (Cd := fun _ _ => True) (C := fun _ => none) (τ := τ) (τs := τs) (μ := M) hcl hr).2.1
      rwa [lowerR_other hL, lowerIn_none hw] at this
    · exfalso
      cases U <;> simp_all
    · rw [Inox.Lowered.tyEq_eq _ _ _ he]
      rcases hU with (((hU | hU) | hU) | hU) | hU <;> cases U <;> (rename_i sg _; cases sg) <;> (simp at hU) <;> cases hr <;>
        simp_all [lowerT, lowerV, HasV]
    · exact (lower_tyL (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hr
        hf (lowerT_low _ _ _ _ _ _)).2
    · exact (lower_tupL (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hr
        hf (lowerT_low _ _ _ _ _ _)).2

/-- Results of the types that `resOk` accepts hold no collections outside closures, but for the
elements of sets and the keys, values and defaults of maps of `smMapTy`, which hold none
(`NoCollR`). -/
theorem noColl_resOk {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {τ τs : List (Id × Id)} {ds : Id → Bool} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (h : resOk D M τ τs ds U T' = true) {r : Value}
    (hr : OfTy cs ss U r) : NoCollR U r := by
  by_cases hS : ∃ E, U = .SetType E
  · obtain ⟨E, rfl⟩ := hS
    rcases resOk_set h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact (collRes_res (D := D) (cd := fun _ _ => 0) (K := K) (T := fun _ => none)
        (τ := []) (τs := []) (μ := [])
        (Cd := fun _ _ => True) (C := fun _ => none) h2 hr).1
    · exact (smRes_res (cd := fun _ _ => 0) (T := fun _ => none) (Cd := fun _ _ => True)
        (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hDs hNC
        h1 h2 hr).1
  push Not at hS
  by_cases hMp : ∃ A B, U = .MapType A B
  · obtain ⟨A, B, rfl⟩ := hMp
    by_cases hAB : smMapTy A B = true
    · exact (smMapRes_res (cd := fun _ _ => 0) (T := fun _ => none) (Cd := fun _ _ => True)
        (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hDs hNC
        hAB (resOk_map hAB h) hr).1
    · exact (collRes_res (D := D) (cd := fun _ _ => 0) (K := K) (T := fun _ => none)
        (τ := []) (τs := []) (μ := [])
        (Cd := fun _ _ => True) (C := fun _ => none) (resOk_map_coll (by simpa using hAB) h).2
        hr).1
  push Not at hMp
  have hL := lowR_false hS hMp
  rw [noCollR_other hL]
  unfold resOk at h
  split at h
  · next c hw =>
    cases U <;> simp [wrapTy] at hw
    cases hr; simp [NoColl]
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((((h | ⟨hU, hf⟩) | hf) | hc) | hc) | ⟨-, hcl⟩) | ⟨hs, -⟩)
    rotate_left 3
    · exact (convRes_lower (D := D) (cd := fun _ _ => 0) (K := K) (.inl hc) hr).2
    · exact (convRes_lower (D := D) (M := M) (cd := fun _ _ => 0) (K := K) (.inr hc) hr).2
    · exact (noCollR_other hL r).mp (collRes_res (D := D) (cd := fun _ _ => 0) (K := K)
        (T := fun _ => none) (τ := []) (τs := []) (μ := [])
        (Cd := fun _ _ => True) (C := fun _ => none) hcl hr).1
    · exfalso
      cases U <;> simp_all
    · rcases h.2 with (((hU | hU) | hU) | hU) | hU <;> cases U <;> (rename_i sg _; cases sg) <;> (try simp at hU) <;> cases hr <;> simp [NoColl]
    · exact noColl_fieldTy hM hr hf
    · exact noColl_tupTy hM hr hf

theorem paramKind_nt {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {T : Ty}
    (h : ∀ Us, T ≠ .TupleType Us) (hf : ∀ As B, T ≠ .FunctionType As B) :
    paramKind τ fg cg T = paramKind0 τ T := by
  cases T <;> first | rfl | exact absurd rfl (h _) | exact absurd rfl (hf _ _)

theorem has_tuple_inv {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {ks : List LK} {v : Value} (h : Has T Cd (.tuple ks) v) : ∃ vs, v = .TupleV vs := by
  cases h <;> exact ⟨_, rfl⟩

/-- An argument of a type of `plainField S`, of a type parameter that `τ` matches with a
wrapper, or of the Booleans, of the kind of its parameter, is of its type. -/
theorem arg_of_has_wrap0 {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {τ : List (Id × Id)}
    {T : Ty} {v0 : Value}
    (hT : plainField S (L.instTargs R) T = true ∨ (wrapTy τ T).isSome = true ∨
      primArg T = true)
    (h1 : Has (L.sig R).kinds Cd (paramKind0 τ T) v0) : OfTy R.ctors R.sorts T v0 := by
  cases hw : wrapTy τ T with
  | some c =>
    simp only [paramKind0, hw] at h1
    cases T <;> simp [wrapTy] at hw
    cases h1
    exact .tparam _ _
  | none =>
    simp only [paramKind0, hw] at h1
    rcases hT with hp | hp | hp
    swap
    · simp [hw] at hp
    swap
    · cases T with
      | BooleanType => cases h1; exact .bool _
      | RealType => cases h1 with | real h => exact .real (rat_of_canon h.1 h.2)
      | BVType sg w =>
        cases sg
        · cases h1 with | bv h => exact .bv h
        · cases h1 with | sbv h => exact .bv h
      | CharType => cases h1 with | char h => exact .char h
      | UnitType => cases h1; exact .unit
      | FPType e s => cases h1 with | fp h hc => exact .fp h hc
      | RoundingModeType => cases h1 with | rm m => exact .rm m
      | StringType => cases h1 with | str h => exact .str h
      | _ => simp [primArg] at hp
    have h1' : Has (L.sig R).kinds Cd (fieldKindOfTy T) v0 := by
      cases T <;> first | exact h1 | simp [plainField] at hp
    have := args_of_has (L := L) hS (Ts := [T]) (fun U hU => by
      simp only [List.mem_singleton] at hU; subst hU; exact hp) (.tupleCons h1' .tupleNil)
    cases this with
    | cons h _ => exact h

/-- An argument of a set type of `setArg`, of the kind `.mset` of its parameter, is of its type:
the kind records the stored type and the distinct elements. -/
theorem ofTy_of_has_setArg {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {τ : List (Id × Id)}
    {fg cg : List (Ty × Id)} {E : Ty} (hE : setArg (.SetType E) = true) {v0 : Value}
    (h1 : Has Tk Cd (paramKind τ fg cg (.SetType E)) v0) : OfTy cs ss (.SetType E) v0 := by
  simp only [paramKind, paramKind0, wrapTy] at h1
  simp only [setArg] at hE
  cases E with
  | IntegerType =>
    cases h1 with
    | mset h hA hn =>
      exact .set (fun x hx => by cases h x hx; exact .int _) (by simpa [EK.StoredOk, PK.ty, erase] using hA)
        fun _ => hn
  | BooleanType =>
    cases h1 with
    | mset h hA hn =>
      exact .set (fun x hx => by cases h x hx; exact .bool _) (by simpa [EK.StoredOk, PK.ty, erase] using hA)
        fun _ => hn
  | RealType =>
    cases h1 with
    | mset h hA hn =>
      exact .set (fun x hx => by
          cases h x hx with | real hr => exact .real (rat_of_canon hr.1 hr.2))
        (by simpa [EK.StoredOk, PK.ty, erase] using hA) fun _ => hn
  | BVType sg w =>
    cases sg
    · cases h1 with
      | mset h hA hn =>
        exact .set (fun x hx => by cases h x hx with | bv hb => exact .bv hb)
          (by simpa [EK.StoredOk, PK.ty, erase] using hA) fun _ => hn
    · simp [setElArg] at hE
  | _ => simp [setElArg] at hE

theorem primEK_of_setElArg {E : Ty} (h : setElArg E = true) : ∃ p, primEK E = some p := by
  cases E with
  | BVType sg w => cases sg <;> simp_all [setElArg, primEK]
  | _ => simp_all [setElArg, primEK]

/-- The kind of a parameter of a map type of `mapArg`: maps of primitive keys and values, related
to their lowering by their lookups. -/
theorem mapArg_kind {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {A B : Ty}
    (hE : mapArg (.MapType A B) = true) : ∃ p q, primEK A = some p ∧ primEK B = some q ∧
      paramKind τ fg cg (.MapType A B) = .mmap (.prim p) (.prim q) := by
  have hE' := hE
  simp only [mapArg, Bool.and_eq_true, Bool.or_eq_true] at hE'
  obtain ⟨p, hp⟩ : ∃ p, primEK A = some p := by
    rcases hE'.1 with h | h <;> cases A <;> simp_all [primEK]
  obtain ⟨q, hq⟩ := primEK_of_setElArg hE'.2
  exact ⟨p, q, hp, hq, by simp [paramKind, paramKind0, wrapTy, hE, hp, hq]⟩

/-- A value of the kind of a primitive type of `primEK` is of the type. -/
theorem ofTy_of_has_prim {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {A : Ty} {p : PK}
    (hA : primEK A = some p) {v : Value} (h : Has Tk Cd (EK.prim p).lk v) : OfTy cs ss A v := by
  cases A with
  | IntegerType => cases hA; cases h; exact .int _
  | BooleanType => cases hA; cases h; exact .bool _
  | RealType =>
    cases hA
    cases h with
    | real hr => exact .real (rat_of_canon hr.1 hr.2)
  | BVType sg w =>
    cases sg <;> simp only [primEK] at hA
    · split at hA
      · cases hA
        cases h with
        | bv hb => exact .bv hb
      · cases hA
    · cases hA
  | _ => simp [primEK] at hA

/-- A stored type for the kind of a primitive type of `primEK` is of the erasure of the type. -/
theorem storedOk_prim {A A' : Ty} {p : PK} (hA : primEK A = some p)
    (h : (EK.prim p).StoredOk A') : erase A' = erase A := by
  simp only [EK.StoredOk] at h
  rw [h]
  cases A with
  | BVType sg w =>
    cases sg <;> simp only [primEK] at hA
    · split at hA
      · cases hA; rfl
      · cases hA
    · cases hA
  | IntegerType | BooleanType | RealType => simp only [primEK, Option.some.injEq] at hA; subst hA; rfl
  | _ => simp [primEK] at hA

/-- An argument of a map type of `mapArg`, of the kind `.mmap` of its parameter, is of its type:
the kind records the stored types and the distinct keys. -/
theorem ofTy_of_has_mapArg {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {τ : List (Id × Id)}
    {fg cg : List (Ty × Id)} {A B : Ty} (hE : mapArg (.MapType A B) = true) {v0 : Value}
    (h1 : Has Tk Cd (paramKind τ fg cg (.MapType A B)) v0) : OfTy cs ss (.MapType A B) v0 := by
  obtain ⟨p, q, hpA, hqB, hp⟩ := mapArg_kind (τ := τ) (fg := fg) (cg := cg) hE
  rw [hp] at h1
  cases h1 with
  | mmap hk hw hd hA hB hn =>
    exact .map (fun k w hm => ofTy_of_has_prim hpA (hk k w hm))
      (fun k w hm => ofTy_of_has_prim hqB (hw k w hm)) (ofTy_of_has_prim hqB hd)
      (storedOk_prim hpA hA) (storedOk_prim hqB hB) fun _ => hn

/-- The arguments of types of `arg_of_has_wrap0`, of the kinds of their parameters, are of
their types. -/
theorem args_of_has_wrap0 {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S (L.instTargs R) T = true ∨ (wrapTy τ T).isSome = true ∨
        primArg T = true) →
      Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind0 τ))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | T :: Ts, xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | @tupleCons _ _ v0 _ h1 hr =>
      exact .cons (arg_of_has_wrap0 hS (hT T (by simp)) h1)
        (args_of_has_wrap0 hS (fun U hU => hT U (by simp [hU])) hr)

/-- The arguments of the kinds of parameters of the types `plainField S`, of type parameters
that `τ` matches with wrappers, of the Booleans, or of tuples of those, are of those types. -/
theorem args_of_has_wrap {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, ArgL S (L.instTargs R) τ T) →
      Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind τ fg cg))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | T :: Ts, xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | @tupleCons _ _ v0 _ h1 hr =>
      refine .cons ?_ (args_of_has_wrap hS (fun U hU => hT U (by simp [hU])) hr)
      rcases hT T (by simp) with hp | hp | hp | ⟨Us, rfl, hUs⟩ | hp
      · exact arg_of_has_wrap0 hS (.inl hp)
          (by rwa [paramKind_nt (by rintro _ rfl; simp [plainField] at hp)
            (by rintro _ _ rfl; simp [plainField] at hp)] at h1)
      · exact arg_of_has_wrap0 hS (.inr (.inl hp))
          (by rwa [paramKind_nt (by rintro _ rfl; simp [wrapTy] at hp)
            (by rintro _ _ rfl; simp [wrapTy] at hp)] at h1)
      · exact arg_of_has_wrap0 hS (.inr (.inr hp))
          (by rwa [paramKind_nt (by rintro _ rfl; simp [primArg] at hp)
            (by rintro _ _ rfl; simp [primArg] at hp)] at h1)
      · simp only [paramKind] at h1
        obtain ⟨vs, rfl⟩ := has_tuple_inv h1
        exact .tuple (ofTys_of_forall (args_of_has_wrap0 hS hUs h1))
      · cases T with
        | SetType E => exact ofTy_of_has_setArg hp h1
        | MapType A B => exact ofTy_of_has_mapArg (by simpa [setArg] using hp) h1
        | _ => simp [setArg, mapArg] at hp

/-- Arguments of the kinds of parameters of `ArgL` or of `fnArg` are of the types of the
parameters, as `OfTy` types them and as `ArgOf` asks: a function value of a graph of `gt` is a
closure of the type of the graph, of the erasure of the parameter's type. -/
theorem args_of_has_fn {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
      true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ L.fg (L.cg R)))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧ List.Forall₂ (ArgOf O R) xs Ts
  | [], [], _, _ => ⟨.nil, .nil⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, x :: xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 hr =>
      obtain ⟨ih1, ih2⟩ :=
        args_of_has_fn hO hTW hS hgt (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hr
      rcases hT T List.mem_cons_self with ha | hf | hc
      · have h0 := args_of_has_wrap hS (Ts := [T]) (xs := [x])
          (fun U hU => by simp only [List.mem_singleton] at hU; subst hU; exact ha)
          (by simpa using Has.tupleCons h1 .tupleNil)
        cases h0 with
        | cons h0 _ =>
        exact ⟨.cons h0 ih1, .cons (argOf_of_ofTy h0 (argL_isFnTy ha)) ih2⟩
      · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hf
        simp only [paramKind, hg] at h1
        cases h1 with
        | fn hc =>
        obtain ⟨T'', hT'', hfp, hty⟩ := hc
        obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hg
        rw [hT'] at hT''
        cases hT''
        obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
        simp only at hpT
        subst hpT
        have hfp' := hfp
        obtain ⟨-, ⟨ps, b, e, rfl, -⟩, -⟩ := hfp
        exact ⟨.cons .fn ih1, .cons ⟨.fn, fun _ E =>
          by rw [← he]; exact hty E⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hc
        cases hfg : fnTyGraph L.fg (.FunctionType As B) with
        | some g' =>
          simp only [paramKind, hfg] at h1
          cases h1 with
          | fn hc =>
          obtain ⟨T'', hT'', hfp, hty⟩ := hc
          obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hfg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
          simp only at hpT
          subst hpT
          have hfp' := hfp
          obtain ⟨-, ⟨ps, b, e, rfl, -⟩, -⟩ := hfp
          exact ⟨.cons .fn ih1, .cons ⟨.fn, fun _ E =>
            by rw [← he]; exact hty E⟩ ih2⟩
        | none =>
          simp only [paramKind, hfg, hg] at h1
          cases h1 with
          | code hc =>
          obtain ⟨T'', hT'', hfp, hty⟩ := hc
          obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
          rw [hT'] at hT''
          cases hT''
          have hfp' := hfp
          obtain ⟨-, ⟨ps, b, e, rfl, -⟩, -⟩ := hfp
          exact ⟨.cons .fn ih1, .cons ⟨.fn, fun _ E =>
            by rw [← he]; exact hty E⟩ ih2⟩

/-- A value of a type of `ArgW` is related to itself at its erased type. -/
theorem tr_self_argW {O : Oracle} {P : Program} {S : List Id} {A : Id → List Ty}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {τ : List (Id × Id)} {T : Ty} {x : Value}
    (hT : plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true)
    (hx : OfTy (pCs P) (pSs P) T x) : TR O P (erase T) x x := by
  rcases hT with hp | hw | hb
  · exact tr_self_plain hS hx hp
  · cases T <;> simp [wrapTy] at hw
    cases hx
    exact .base rfl
  · cases hx <;> first | exact .base rfl | (refine .base ?_; simp [baseV, erase]; done) |
      simp [primArg] at hb

theorem trl_self_argW {O : Oracle} {P : Program} {S : List Id} {A : Id → List Ty}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {τ : List (Id × Id)} :
    ∀ {Us : List Ty} {xs : List Value},
      (∀ U ∈ Us, plainField S A U = true ∨ (wrapTy τ U).isSome = true ∨ primArg U = true) →
      List.Forall₂ (fun x T => OfTy (pCs P) (pSs P) T x) xs Us → TRL O P (erase_all Us) xs xs
  | _, _, _, .nil => .nil
  | U :: _, _, hU, .cons h t => .cons (tr_self_argW hS (hU U List.mem_cons_self) h)
      (trl_self_argW hS (fun V hV => hU V (List.mem_cons_of_mem _ hV)) t)

/-- Elements of a set of `setArg` are related to themselves at the erased element type. -/
theorem tre_self_setEl {O : Oracle} {P : Program} {E : Ty} (hE : setArg (.SetType E) = true) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy (pCs P) (pSs P) E x) → TRE O P (erase E) xs xs
  | [], _ => .nil
  | x :: xs, h => by
    refine .cons ?_ (tre_self_setEl hE fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [setArg] at hE
    cases E with
    | IntegerType => cases hx; exact .base rfl
    | BooleanType => cases hx; exact .base rfl
    | RealType => cases hx; exact .base rfl
    | BVType sg w => cases hx; exact .base (by simp [baseV, erase])
    | _ => simp [setElArg] at hE

/-- The kind of a parameter of a set type of `setArg`: sets of primitive elements, related to
their lowering by their members. -/
theorem setArg_kind {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {E : Ty}
    (hE : setArg (.SetType E) = true) : ∃ p, paramKind τ fg cg (.SetType E) = .mset (.prim p) := by
  simp only [setArg] at hE
  simp only [paramKind, paramKind0, wrapTy]
  cases E with
  | BVType sg w => cases sg <;> simp_all [setElArg]
  | _ => simp_all [setElArg]

/-- Sets that the kind `.mset` of primitive elements relates to the same lowered set have the
same elements. -/
theorem mem_iff_of_vk_mset {K : Id → Option Id} {C : Codes} {p : PK} {CT CT' : DCodes}
    {A A0 : Ty} {xs ys : List Value} {v' : Value}
    (h1 : VK K C (.mset (.prim p)) (.SetV A xs) v' CT)
    (h2 : VK K C (.mset (.prim p)) (.SetV A0 ys) v' CT') : ∀ v, v ∈ xs ↔ v ∈ ys := by
  cases v' with
  | SetV B zs =>
    simp only [VK, MS, Pm, VE] at h1 h2
    have hz : ∀ {ws : List Value}, ((∀ x ∈ ws, ∃ x' ∈ zs, p.ofV x ∧ x' = x) ∧
        ∀ x' ∈ zs, ∃ x ∈ ws, p.ofV x ∧ x' = x) → ∀ v, v ∈ ws ↔ v ∈ zs := by
      intro ws hw v
      constructor
      · intro hv; obtain ⟨_, hz, -, rfl⟩ := hw.1 v hv; exact hz
      · intro hv; obtain ⟨_, hx, -, rfl⟩ := hw.2 v hv; exact hx
    exact fun v => (hz h1 v).trans (hz h2 v).symm
  | _ => simp [VK] at h1

/-- Sets of `setArg` that their kind relates to the same lowered set are of one class: they have
the same elements, which are distinct, so they are the same up to order. -/
theorem csame_setArg {O : Oracle} {P : Program} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {CT CT' : DCodes} {E : Ty}
    (hE : setArg (.SetType E) = true) {x x0 v' : Value}
    (h : OfTy (pCs P) (pSs P) (.SetType E) x) (h0 : OfTy (pCs P) (pSs P) (.SetType E) x0)
    (h1 : VK K C (paramKind τ fg cg (.SetType E)) x v' CT)
    (h2 : VK K C (paramKind τ fg cg (.SetType E)) x0 v' CT') :
    CSame O P (erase (.SetType E)) x0 x := by
  obtain ⟨p, hp⟩ := setArg_kind (τ := τ) (fg := fg) (cg := cg) hE
  rw [hp] at h1 h2
  cases h with
  | @set _ A xs hx hA hn =>
  cases h0 with
  | @set _ A0 ys hy hA0 hn0 =>
  have hs : TR O P (erase (.SetType E)) (.SetV A xs) (.SetV A xs) := .set (tre_self_setEl hE hx)
  have hs0 : TR O P (erase (.SetType E)) (.SetV A0 ys) (.SetV A0 ys) := .set (tre_self_setEl hE hy)
  have hpE : ∀ {v}, OfTy (pCs P) (pSs P) E v → Inox.Simplified.eqPrim v = true := fun hv => by
    simp only [setArg] at hE
    cases E with
    | BVType sg w => cases hv; rfl
    | IntegerType | BooleanType | RealType => cases hv; rfl
    | _ => simp [setElArg] at hE
  have hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase (.SetType E)) = true := by
    simp only [setArg] at hE
    cases E <;> simp_all [setElArg, erase, foTy]
  have hm := mem_iff_of_vk_mset h1 h2
  have hnx := hn fun v hv => hpE (hx v hv)
  have hny := hn0 fun v hv => hpE (hy v hv)
  have hfwd : TR O P (erase (.SetType E)) (.SetV A0 ys) (.SetV A xs) :=
    tr_set_members hfo hs0 hs (hA0.trans hA.symm) hny hnx (fun v => (hm v).symm)
      (fun v hv => hpE (hy v hv))
  have hbwd : TR O P (erase (.SetType E)) (.SetV A xs) (.SetV A0 ys) :=
    tr_set_members hfo hs hs0 (hA.trans hA0.symm) hnx hny hm (fun v hv => hpE (hx v hv))
  exact .step ⟨hfwd, hbwd, hs0, hs⟩

/-- A value of a type of `primEK` is of the primitive kind. -/
theorem ofV_of_ofTy {cs : List Constructor} {ss : List ADTSort} {A : Ty} {p : PK} {v : Value}
    (hA : primEK A = some p) (hv : OfTy cs ss A v) : p.ofV v := by
  cases A with
  | IntegerType => cases hA; cases hv; exact ⟨_, rfl⟩
  | BooleanType => cases hA; cases hv; exact ⟨_, rfl⟩
  | RealType => cases hA; cases hv; exact ⟨_, _, rfl⟩
  | BVType sg w =>
    cases sg <;> simp only [primEK] at hA
    · split at hA
      · cases hA; cases hv; exact ⟨_, rfl⟩
      · cases hA
    · cases hA
  | _ => simp [primEK] at hA

theorem map_keys_eq_map : ∀ es : List MapEntry, map_keys es = es.map entryKey
  | [] => by simp [map_keys]
  | .MapEntry k _ :: es => by simp [map_keys, entryKey, map_keys_eq_map es]

theorem lookupF_eq_lookupC (k d : Value) : ∀ l : List MapEntry,
    Inox.Lowered.lookupF l k d = lookupC l k d
  | [] => by simp [Inox.Lowered.lookupF, lookupC]
  | .MapEntry a b :: l => by
    have ih := lookupF_eq_lookupC k d l
    unfold Inox.Lowered.lookupF at ih ⊢
    by_cases h : a = k
    · subst h; simp [lookupC, Inox.Lowered.mapEntryKey, Inox.Lowered.mapEntryVal]
    · rw [List.find?_cons_of_neg (by simp [Inox.Lowered.mapEntryKey, h])]
      simp only [lookupC, h, ite_false]
      exact ih

/-- A map of `mapArg` is related to itself at its erased type. -/
theorem tr_self_mapArg {O : Oracle} {P : Program} {A B : Ty} (hE : mapArg (.MapType A B) = true)
    {x : Value} (h : OfTy (pCs P) (pSs P) (.MapType A B) x) :
    TR O P (erase (.MapType A B)) x x := by
  obtain ⟨p, q, hpA, hqB, -⟩ := mapArg_kind (τ := []) (fg := []) (cg := []) hE
  have hEA : erase A = A := by cases A <;> simp_all [primEK, erase]
  have hEB : erase B = B := by
    cases B with
    | BVType sg w => cases sg <;> simp_all [primEK, erase]
    | _ => simp_all [primEK, erase]
  have hbase : ∀ {T : Ty} {r : PK} {v : Value}, primEK T = some r → OfTy (pCs P) (pSs P) T v →
      TR O P T v v := by
    intro T r v hT hv
    refine .base ?_
    cases T with
    | IntegerType => cases hv; rfl
    | BooleanType => cases hv; rfl
    | RealType => cases hv; rfl
    | BVType sg w => cases hv; simp [baseV]
    | _ => simp [primEK] at hT
  have hself : ∀ es : List MapEntry, (∀ k w, MapEntry.MapEntry k w ∈ es →
      OfTy (pCs P) (pSs P) A k ∧ OfTy (pCs P) (pSs P) B w) → TRM O P A B es es := by
    intro es hes
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      obtain ⟨k, w⟩ := e
      have hkw := hes k w List.mem_cons_self
      exact .cons (hbase hpA hkw.1) (hbase hqB hkw.2)
        (ih fun k w hm => hes k w (List.mem_cons_of_mem _ hm))
  cases h with
  | @map _ _ A1 B1 xs d hk hw hd _ _ _ =>
  simp only [erase, hEA, hEB]
  exact .map (hself xs fun k w hm => ⟨hk k w hm, hw k w hm⟩) (hbase hqB hd)

/-- Maps of `mapArg` that their kind relates to lowered maps of the same default and lookups are
of one class: they have the same default and lookups, and distinct primitive keys, so they have
the same entries of each class of keys up to lone entries of the default. -/
theorem csame_mapArg {O : Oracle} {P : Program} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {CT CT' : DCodes} {A B : Ty}
    (hE : mapArg (.MapType A B) = true) {x x0 v' v'' : Value}
    (h : OfTy (pCs P) (pSs P) (.MapType A B) x) (h0 : OfTy (pCs P) (pSs P) (.MapType A B) x0)
    (h1 : VK K C (paramKind τ fg cg (.MapType A B)) x v' CT)
    (h2 : VK K C (paramKind τ fg cg (.MapType A B)) x0 v'' CT') (hs : SameEl v'' v') :
    CSame O P (erase (.MapType A B)) x0 x := by
  obtain ⟨p, q, hpA, hqB, hp⟩ := mapArg_kind (τ := τ) (fg := fg) (cg := cg) hE
  rw [hp] at h1 h2
  have hEA : erase A = A := by cases A <;> simp_all [primEK, erase]
  have hEB : erase B = B := by
    cases B with
    | BVType sg w => cases sg <;> simp_all [primEK, erase]
    | _ => simp_all [primEK, erase]
  have hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType A B) = true := by
    simp only [mapArg, Bool.and_eq_true, Bool.or_eq_true] at hE
    rcases hE.1 with hA | hA <;> cases A <;> simp at hA <;>
      (cases B <;> simp_all [setElArg, foTy])
  have hbase : ∀ {T : Ty} {r : PK} {v : Value}, primEK T = some r → OfTy (pCs P) (pSs P) T v →
      TR O P T v v := by
    intro T r v hT hv
    refine .base ?_
    cases T with
    | IntegerType => cases hv; rfl
    | BooleanType => cases hv; rfl
    | RealType => cases hv; rfl
    | BVType sg w => cases hv; simp [baseV]
    | _ => simp [primEK] at hT
  have hself : ∀ {es : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ es →
      OfTy (pCs P) (pSs P) A k ∧ OfTy (pCs P) (pSs P) B w) → TRM O P A B es es := by
    intro es hes
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      obtain ⟨k, w⟩ := e
      have hkw := hes k w List.mem_cons_self
      exact .cons (hbase hpA hkw.1) (hbase hqB hkw.2)
        (ih fun k w hm => hes k w (List.mem_cons_of_mem _ hm))
  cases h with
  | @map _ _ A1 B1 xs d hk hw hd hek hew hn =>
  cases h0 with
  | @map _ _ A0 B0 ys d0 hk0 hw0 hd0 hek0 hew0 hn0 =>
  have hkp : ∀ k b, MapEntry.MapEntry k b ∈ xs → p.ofV k := fun k b hm => ofV_of_ofTy hpA (hk k b hm)
  have hkp0 : ∀ k b, MapEntry.MapEntry k b ∈ ys → p.ofV k :=
    fun k b hm => ofV_of_ofTy hpA (hk0 k b hm)
  have hpx : ∀ a b, MapEntry.MapEntry a b ∈ xs → Inox.Simplified.eqPrim a = true ∧ Inox.Simplified.eqPrim b = true :=
    fun a b hm => ⟨eqPrim_of_ofV (hkp a b hm), eqPrim_of_ofV (ofV_of_ofTy hqB (hw a b hm))⟩
  have hpy : ∀ a b, MapEntry.MapEntry a b ∈ ys → Inox.Simplified.eqPrim a = true ∧ Inox.Simplified.eqPrim b = true :=
    fun a b hm => ⟨eqPrim_of_ofV (hkp0 a b hm), eqPrim_of_ofV (ofV_of_ofTy hqB (hw0 a b hm))⟩
  have nd : ∀ {es : List MapEntry}, ((∀ k ∈ map_keys es, Inox.Simplified.eqPrim k = true) → (map_keys es).Nodup) →
      (∀ a b, MapEntry.MapEntry a b ∈ es → Inox.Simplified.eqPrim a = true ∧ Inox.Simplified.eqPrim b = true) →
      (es.map entryKey).Nodup := fun hn hp => by
    rw [← map_keys_eq_map]
    refine hn fun k hk => ?_
    rw [map_keys_eq_map] at hk
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp hk
    exact (hp a b hm).1
  cases v' with
  | MapV A' B' xs' d' =>
    cases v'' with
    | MapV A'' B'' ys'' d'' =>
      obtain ⟨hd1, hl1⟩ := Inox.Lowered.vk_mmap_prim_lookup hkp h1
      obtain ⟨hd2, hl2⟩ := Inox.Lowered.vk_mmap_prim_lookup hkp0 h2
      have hsl : d'' = d' ∧ ∀ k, lookupC ys'' k d' = lookupC xs' k d' := by
        rcases hs with he | ⟨_, _, _, _, he, -⟩ | ⟨_, _, _, _, _, _, _, he1, he2, hm⟩
        · simp only [Value.MapV.injEq] at he
          obtain ⟨-, -, rfl, rfl⟩ := he
          exact ⟨rfl, fun _ => rfl⟩
        · cases he
        · simp only [Value.MapV.injEq] at he1 he2
          obtain ⟨-, -, rfl, rfl⟩ := he1
          obtain ⟨-, -, rfl, rfl⟩ := he2
          exact ⟨rfl, hm⟩
      obtain ⟨hdd, hsl⟩ := hsl
      have e : d0 = d := hd2.symm.trans (hdd.trans hd1)
      rw [hd1] at hl1 hsl
      rw [hd2, e] at hl2
      subst e
      have hl : ∀ k, lookupC ys k d0 = lookupC xs k d0 := fun k => by
        have a := hl1 k
        have b := hl2 k
        rw [lookupF_eq_lookupC, lookupF_eq_lookupC] at a b
        rw [← a, ← b, hsl k]
      have hdp : Inox.Simplified.eqPrim d0 = true := eqPrim_of_ofV (ofV_of_ofTy hqB hd)
      have hs1 : TR O P (.MapType A B) (.MapV A1 B1 xs d0) (.MapV A1 B1 xs d0) :=
        .map (hself fun k w hm => ⟨hk k w hm, hw k w hm⟩) (hbase hqB hd)
      have hs0 : TR O P (.MapType A B) (.MapV A0 B0 ys d0) (.MapV A0 B0 ys d0) :=
        .map (hself fun k w hm => ⟨hk0 k w hm, hw0 k w hm⟩) (hbase hqB hd0)
      have hfwd := tr_map_lookups hfo hs0 hs1 (hek0.trans hek.symm) (hew0.trans hew.symm) hdp
        (nd hn0 hpy) (nd hn hpx) hpy hpx hl
      have hbwd := tr_map_lookups hfo hs1 hs0 (hek.trans hek0.symm) (hew.trans hew0.symm) hdp
        (nd hn hpx) (nd hn0 hpy) hpx hpy fun k => (hl k).symm
      simp only [erase, hEA, hEB]
      exact .step ⟨hfwd, hbwd, hs0, hs1⟩
    | _ => simp [VK] at h2
  | _ => simp [VK] at h1

/-- A value of a type of `ArgL` is related to itself at its erased type. -/
theorem tr_self_argL {O : Oracle} {P : Program} {S : List Id} {A : Id → List Ty}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {τ : List (Id × Id)} {T : Ty} {x : Value}
    (hT : ArgL S A τ T) (hx : OfTy (pCs P) (pSs P) T x) : TR O P (erase T) x x := by
  rcases hT with hp | hw | hb | ⟨Us, rfl, hUs⟩ | hs
  · exact tr_self_argW (τ := τ) hS (.inl hp) hx
  · exact tr_self_argW (τ := τ) hS (.inr (.inl hw)) hx
  · exact tr_self_argW (τ := τ) hS (.inr (.inr hb)) hx
  · cases hx with
    | tuple h => exact .tuple (trl_self_argW hS hUs (forall_of_ofTys h))
  · cases T with
    | SetType E =>
      cases hx with
      | set h _ _ => exact .set (tre_self_setEl hs h)
    | MapType A B => exact tr_self_mapArg (by simpa [setArg] using hs) hx
    | _ => simp [setArg, mapArg] at hs

/-- The types of the parameters of an application that `appCheckL` accepts, as
`csames_of_vks` asks: function types of a dispatcher of the same erasure, or types of values
without function values. -/
theorem argCase {L : Link} {R : InputRead} {r : TermSteps}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
      true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty}
    (hT : ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg L.fg T = true ∨
      fnArg (L.cg R) T = true) :
    (∃ As B h, T = .FunctionType As B ∧
      (paramKind L.τ L.fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ L.fg (L.cg R) T = .fn h n) ∧
      erase (L.dTy R h) = erase T) ∨ setArg T = true ∨
      ∀ x, OfTy R.ctors R.sorts T x → CloFree x := by
  have viaFg : ∀ As B g, fnTyGraph L.fg (.FunctionType As B) = some g →
      ∃ As' B' h, Ty.FunctionType As B = .FunctionType As' B' ∧
        (paramKind L.τ L.fg (L.cg R) (.FunctionType As B) = .code h ∨
          ∃ n, paramKind L.τ L.fg (L.cg R) (.FunctionType As B) = .fn h n) ∧
        erase (L.dTy R h) = erase (.FunctionType As B) := by
    intro As B g hg
    obtain ⟨T', hT', he, -⟩ := fnTyGraph_gt hgt hg
    exact ⟨As, B, g, rfl, .inr ⟨As.length, by simp [paramKind, hg]⟩, by
      simp only [Link.dTy, hT', Option.getD_some]; exact he⟩
  rcases hT with ha | hf | hc
  · by_cases hs : setArg T = true
    · exact .inr (.inl hs)
    have ha' : plainField (L.plainSorts R) (L.instTargs R) T = true ∨ (wrapTy L.τ T).isSome = true ∨
        primArg T = true ∨ ∃ Us, T = .TupleType Us ∧ ∀ U ∈ Us,
          plainField (L.plainSorts R) (L.instTargs R) U = true ∨ (wrapTy L.τ U).isSome = true ∨
            primArg U = true := by
      rcases ha with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact absurd h hs
    exact .inr (.inr fun x hx => cloFree_wrap hS (Ts := [T]) (xs := [x])
      (fun U0 hU0 => by simp only [List.mem_singleton] at hU0; subst hU0; exact ha')
      (.cons hx .nil) x List.mem_cons_self)
  · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hf
    exact .inl (viaFg As B g hg)
  · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hc
    cases hfg : fnTyGraph L.fg (.FunctionType As B) with
    | some g' => exact .inl (viaFg As B g' hfg)
    | none =>
      obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
      exact .inl ⟨As, B, g, rfl, .inl (by simp [paramKind, hfg, hg]), by
        simp only [Link.dTy, hT', Option.getD_some]; exact he⟩

/-- The arguments of an application that `appCheckL` accepts are related to themselves at their
erased types: values of plain types, and function values by `FunPlain`. -/
theorem args_self_of_has {O : Oracle} (hO : O.SoundRest) {L : Link} {R : InputRead}
    {r : TermSteps} (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
      true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ L.fg (L.cg R)))) (.TupleV xs) →
      List.Forall₂ (fun v T => TR O R.program (erase T) v v) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, x :: xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 hr =>
      have ih := args_self_of_has hO hS hgt (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hr
      refine .cons ?_ ih
      rcases argCase hS hgt (hT T List.mem_cons_self) with ⟨As, B, g, rfl, hk, he⟩ | hcf
      · rcases hk with hk | ⟨n, hk⟩ <;> rw [hk] at h1
        · cases h1 with
          | code hc =>
          obtain ⟨T'', hT'', hfp, -⟩ := hc
          have := (fun ⟨_, _, h⟩ => tcv_tr h : (∃ GT, GTOk R.program GT ∧ TCV O R.program (erase T'') x) →
            TR O R.program (erase T'') x x) (tcv_of_admissible hO hfp.1)
          simp only [Link.dTy, hT'', Option.getD_some] at he
          rwa [he] at this
        · cases h1 with
          | fn hc =>
          obtain ⟨T'', hT'', hfp, -⟩ := hc
          have := (fun ⟨_, _, h⟩ => tcv_tr h : (∃ GT, GTOk R.program GT ∧ TCV O R.program (erase T'') x) →
            TR O R.program (erase T'') x x) (tcv_of_admissible hO hfp.1)
          simp only [Link.dTy, hT'', Option.getD_some] at he
          rwa [he] at this
      · rcases hT T List.mem_cons_self with ha | hf | hc
        · have h0 := args_of_has_wrap hS (Ts := [T]) (xs := [x])
            (fun U hU => by simp only [List.mem_singleton] at hU; subst hU; exact ha)
            (by simpa using Has.tupleCons h1 .tupleNil)
          cases h0 with
          | cons h0 _ => exact tr_self_argL (P := R.program) hS ha h0
        · obtain ⟨-, As, B, rfl⟩ := fnArg_spec hf
          rcases hcf with hs | hcf
          · simp [setArg, mapArg] at hs
          exact absurd (hcf (.ClosureV [] (.Variable "") (.Env [] [])) .fn)
            not_cloFree_closure
        · obtain ⟨-, As, B, rfl⟩ := fnArg_spec hc
          rcases hcf with hs | hcf
          · simp [setArg, mapArg] at hs
          exact absurd (hcf (.ClosureV [] (.Variable "") (.Env [] [])) .fn)
            not_cloFree_closure

/-- Values of the types `Ts` that are related to the same values by the kinds `paramKind0` of
these types are the same. -/
theorem vks_unique_tys0 {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VKs K C (Ts.map (paramKind0 τ)) vs vs' → VKs K C (Ts.map (paramKind0 τ)) us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | T :: _, _ :: _, _ :: _, vs', .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases vs' with
    | nil => simp [VKs] at h1
    | cons v' vs' =>
      simp only [List.map_cons, VKs] at h1 h2
      rw [vks_unique_tys0 hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1.2 h2.2]
      congr 1
      have a := h1.1
      have b := h2.1
      cases hw : wrapTy τ T with
      | some c =>
        simp only [paramKind0, hw, VK] at a b
        obtain ⟨i, tps, rfl, rfl⟩ := a
        obtain ⟨j, tps', rfl, he⟩ := b
        cases he
        rfl
      | none =>
        simp only [paramKind0, hw] at a b
        cases T with
        | BVType sg w =>
          cases sg <;> dsimp only at a b <;> first
            | (simp only [VK] at a b
               obtain ⟨x, rfl, rfl⟩ := a
               obtain ⟨y, rfl, hy⟩ := b
               simp only [Value.BVV.injEq, true_and] at hy
               subst hy; rfl)
            | (refine vr_unique hK h h' (hf _ List.mem_cons_self) (vr_of_vk ?_ a) (vr_of_vk ?_ b) <;>
                first | rfl)
        | SetType E =>
          cases h with
          | set _ _ _ =>
            have hc := hf _ List.mem_cons_self
            cases hc with | prim hp => simp [IsPrim] at hp
        | MapType A B =>
          cases h with
          | map _ _ _ _ _ _ =>
            have hc := hf _ List.mem_cons_self
            cases hc with | prim hp => simp [IsPrim] at hp
        | _ =>
          dsimp only at a b
          first
            | (simp only [VK] at a b
               obtain ⟨x, rfl, rfl⟩ := a
               obtain ⟨y, rfl, hy⟩ := b
               simp only [Value.BVV.injEq, true_and] at hy
               subst hy; rfl)
            | (simp only [VK] at a b
               obtain ⟨rfl, rfl⟩ := a
               obtain ⟨rfl, -⟩ := b
               rfl)
            | (simp only [VK] at a b
               obtain ⟨m, rfl, rfl⟩ := a
               obtain ⟨m', rfl, hm⟩ := b
               simp only [Value.BVV.injEq, true_and] at hm
               cases m <;> cases m' <;> simp_all [rmCode])
            | (refine vr_unique hK h h' (hf _ List.mem_cons_self) (vr_of_vk ?_ a) (vr_of_vk ?_ b) <;>
                first | rfl | apply fieldKindOfTy_plain)

/-- Values of the types `Ts` that are related to the same values by the kinds of the parameters
of these types are the same. -/
theorem vks_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VKs K C (Ts.map (paramKind τ fg cg)) vs vs' → VKs K C (Ts.map (paramKind τ fg cg)) us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | T :: _, v :: _, u :: _, vs', .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases vs' with
    | nil => simp [VKs] at h1
    | cons v' vs' =>
      simp only [List.map_cons, VKs] at h1 h2
      rw [vks_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1.2 h2.2]
      congr 1
      by_cases ht : ∃ Us, T = .TupleType Us
      · obtain ⟨Us, rfl⟩ := ht
        have a := h1.1
        have b := h2.1
        simp only [paramKind] at a b
        cases h with
        | tuple hv =>
        cases h' with
        | tuple hu =>
        obtain ⟨ws', rfl, a⟩ := vk_tuple_inv a
        obtain ⟨ws'', he, b⟩ := vk_tuple_inv b
        cases he
        have hfv := hf _ List.mem_cons_self
        rw [vks_unique_tys0 hK (forall_of_ofTys hv) (forall_of_ofTys hu)
          (fun x hx => cloFree_tuple hfv x hx) a b]
      · have hnt : ∀ Us, T ≠ .TupleType Us := fun Us he => ht ⟨Us, he⟩
        have a := h1.1
        have b := h2.1
        have hnf : ∀ As B, T ≠ .FunctionType As B := by
          rintro As B rfl
          cases h
          exact absurd (hf _ List.mem_cons_self) not_cloFree_closure
        rw [paramKind_nt hnt hnf] at a b
        have := vks_unique_tys0 hK (.cons h .nil) (.cons h' .nil)
          (fun x hx => hf x (by simp at hx; simp [hx]))
          (show VKs K C ([T].map (paramKind0 τ)) [v] [v'] by simpa [VKs] using a)
          (show VKs K C ([T].map (paramKind0 τ)) [u] [v'] by simpa [VKs] using b)
        exact (List.cons.inj this).1

open Classical in
/-- The function that applications of function values of the parameter types `Ts` and of the
result type `U` call: of the code `j` of a function value and of arguments, the lowering of the
value of the application of the value of the code `j` to the values of the types `Ts` that are
related to the arguments by the kinds of the parameters, where it has one of the type `U`,
and none where it has none: an application without a value has none in Logos either. -/
noncomputable def appFun (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (K : Id → Option Id)
    (C : Codes) (τ τs : List (Id × Id)) (μ : List (Ty × Id)) (fg cg : List (Ty × Id)) (Ts : List Ty) (U : Ty) (vs : List Value) :
    Result Value :=
  match vs with
  | .IntV j :: xs' => match C j with
    | some B =>
      if h : ∃ r, ∃ xs, (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧
            VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') ∧
          List.Forall₂ (ArgOf O R) xs Ts ∧
          List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧
          (∃ w n, B w ∧ apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r then
        .Ok (lowerR R.ctors R.sorts cd K τ τs μ U h.choose)
      else .Stuck
    | none => .Stuck
  | _ => .Stuck

/-- `appFun` answers a code and arguments as it answers the code and the same arguments up to
closures of the same function and code (`SameArg`): it relates the values of the input to the
arguments through their kinds only. -/
theorem appFun_congr {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)}
    {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {vs vs' : List Value}
    (hs : List.Forall₂ SameArg vs vs') :
    appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: vs) = appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: vs') := by
  simp only [appFun]
  split
  · refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K τ τs μ U r)) ?_ _
    intro r
    have go : ∀ {us us' : List Value}, List.Forall₂ SameArg us us' → ∀ xs,
        (∃ xs'', List.Forall₂ SameEl xs'' us ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') →
        ∃ xs'', List.Forall₂ SameEl xs'' us' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'' :=
      fun hs xs ⟨xs'', h0, h1⟩ =>
        let ⟨ys, hy1, hy2⟩ := sameEls_sameArgs h0 hs
        ⟨ys, hy2, vks_sameArgs h1 hy1⟩
    exact ⟨fun ⟨xs, h1, h2⟩ => ⟨xs, go hs xs h1, h2⟩,
      fun ⟨xs, h1, h2⟩ => ⟨xs, go (sameArgs_symm hs) xs h1, h2⟩⟩
  · rfl

theorem argKind_fieldKindOfTy : ∀ T : Ty, ArgKind (fieldKindOfTy T)
  | .RefinementType _ T _ => by simp only [fieldKindOfTy]; exact argKind_fieldKindOfTy T
  | .IntegerType | .BooleanType | .RealType | .ADTType _ _ | .UnitType | .CharType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _
  | .BagType _ | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [fieldKindOfTy, ArgKind]

/-- The kinds of the parameters of types other than maps of `mapArg`, which are read by their
lookups, are kinds of `ArgKind`. -/
theorem argKind_paramKind0 (τ : List (Id × Id)) (T : Ty) (hm : mapArg T = false) :
    ArgKind (paramKind0 τ T) := by
  unfold paramKind0
  cases hw : wrapTy τ T with
  | some c => trivial
  | none =>
    simp only
    cases T with
    | BVType sg w => cases sg <;> trivial
    | SetType E => cases E <;> (try (rename_i sg _; cases sg)) <;> trivial
    | MapType A B => simp only [hm, Bool.false_eq_true, ↓reduceIte]; trivial
    | _ => first | trivial | exact argKind_fieldKindOfTy _

theorem argKind_paramKind (τ : List (Id × Id)) (fg cg : List (Ty × Id)) (T : Ty)
    (hm : mapArg T = false) : ArgKind (paramKind τ fg cg T) := by
  cases T with
  | TupleType _ => trivial
  | FunctionType As B =>
    simp only [paramKind]
    split
    · trivial
    · split
      · trivial
      · exact argKind_paramKind0 τ _ hm
  | _ => simp only [paramKind]; exact argKind_paramKind0 τ _ hm

/-- `appFun` answers sets of the same elements alike: the kinds of the parameters read them by
their members. -/
theorem appFun_congr_el {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {j : Int} {vs vs' : List Value} (hs : List.Forall₂ SameEl vs vs') :
    appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: vs) = appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: vs') := by
  simp only [appFun]
  split
  · refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K τ τs μ U r)) ?_ _
    intro r
    exact ⟨fun ⟨xs, ⟨xs'', h0, h1⟩, h2⟩ => ⟨xs, ⟨xs'', sameEls_trans h0 hs, h1⟩, h2⟩,
      fun ⟨xs, ⟨xs'', h0, h1⟩, h2⟩ => ⟨xs, ⟨xs'', sameEls_trans h0 (sameEls_symm hs), h1⟩, h2⟩⟩
  · rfl

private theorem vks_len {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {xs vs : List Value}, VKs K C ks xs vs CT → ks.length = xs.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => congrArg Nat.succ (vks_len h.2)
  | [], _ :: _, _, h | _ :: _, [], _, h | [], [], _ :: _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

private theorem vks_notColl_forall₂ : ∀ {ks : List LK} {xs : List Value},
    ks.length = xs.length → (∀ x ∈ xs, NotColl x) →
    List.Forall₂ (fun k x => (∀ e, k ≠ .mset e) → NotColl x) ks xs
  | [], [], _, _ => .nil
  | _ :: _, x :: _, hl, h =>
    .cons (fun _ => h x List.mem_cons_self)
      (vks_notColl_forall₂ (Nat.succ.inj hl) fun y hy => h y (List.mem_cons_of_mem _ hy))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by cases hl

/-- The kinds of the parameters relate values to arguments of the same elements and lookups as
arguments they are related to. -/
theorem vks_of_sat {K : Id → Option Id} {C : Codes} {CT : DCodes} {τ : List (Id × Id)}
    {fg cg : List (Ty × Id)} {Ts : List Ty} {xs xs' : List Value} (hm : ∀ T ∈ Ts, mapArg T = false)
    (hnc : ∀ x ∈ xs, NotColl x)
    (h : ∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'' CT) :
    VKs K C (Ts.map (paramKind τ fg cg)) xs xs' CT :=
  let ⟨_, h0, h1⟩ := h
  vks_sameEl (fun k hk => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hk
    exact argKind_paramKind τ fg cg T (hm T hT)) (vks_notColl_forall₂ (vks_len h1) hnc) h1 h0

theorem mapArg_ib {T : Ty} (h : intOrBool T = true) : mapArg T = false := by
  cases T <;> simp_all [intOrBool, mapArg]

/-- `appFun_congr_el` at any arguments. -/
theorem appFun_congr_el' {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} :
    ∀ {vs vs' : List Value}, List.Forall₂ SameEl vs vs' →
      appFun cd O R K C τ τs μ fg cg Ts U vs = appFun cd O R K C τ τs μ fg cg Ts U vs'
  | [], [], .nil => rfl
  | x :: _, _ :: _, .cons hx hr => by
    rcases hx with rfl | ⟨A, xs, A', ys, rfl, rfl, -⟩ | ⟨A, B, xs, d, A', B', ys, rfl, rfl, -⟩
    · cases x with
      | IntV j => exact appFun_congr_el hr
      | _ => simp [appFun]
    · simp [appFun]
    · simp [appFun]

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps b) => interpClosure (R.unintTy f) ps b
  | _ => .UnitV

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => .UnitV

/-- The type of the interpretation of the uninterpreted function `f` at the type arguments `θ`,
at which its code is taken. -/
def interpTy (R : InputRead) (f : Id) (θ : List Ty) : Ty :=
  tyAt ((R.unintTparams f).zip θ) (R.unintTy f)

theorem interpAt_nil (R : InputRead) (f : Id) : interpAt R f [] = interpOf R f := by
  simp only [interpAt, interpOf, List.zip_nil_right, tyAt_nil]

/-- The graph of the free functions that the functions that merge maps call, the merge and a
code, of those that constant maps are lowered to calls of, the constant map, of the constants of
closed lambdas, their closures, and of those that operations on floating-point numbers are
lowered to calls of, the operation. -/
noncomputable def mergeGraph (cd : Ty → Value → Int) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  if L.mg.any (·.h == g) then some Inox.MergeFn.mergeG
  else if L.mg.any (·.c == g) then some fun _ => .Ok (.IntV 0)
  else match L.cs.find? (·.1 == g) with
    | some (_, K, V) => some (Inox.Lowered.constG K V)
    | none => match L.lm.lookup g with
      | some (ps, b, h) => some fun ws =>
        .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
          (capEnv ps b (((L.la.lookup g).getD []).map Prod.fst) ws)))))
      | none => match L.fps.find? (·.1 == g) with
        | some q => some q.2.graph
        | none => match L.lc.lookup g with
          | some (ps, b, h) => some fun ws =>
            .Ok (.IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (((L.la.lookup g).getD []).map Prod.fst)
                (decArgs cd (L.laFlags ((L.la.lookup g).getD [])) ws))))))
          | none => none

/-- The graph of the typing symbols of the query: the typing of the lowered values of their type
at their kind, up to the SMT values of the datatypes of the query (`typingGS`). -/
noncomputable def typingGraph (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (D : List Data)
    (g : Id) : Option (List Value → Result Value) :=
  (L.tys.find? (·.1 == g)).map fun (_, k, T) =>
    typingGS D O R.program (L.sig R).ctors C (.Env [] []) k T

/-- Evaluations of an uninterpreted function with more fuel have the same values. -/
theorem unintEval_mono {O : Oracle} (hO : O.Sound) {Ps : Program} {n m : Int} {u : Id}
    {vs : List Value} {v : Value} (hnm : n ≤ m) (h : unintEval O Ps n u vs = .Ok v) :
    unintEval O Ps m u vs = .Ok v := by
  unfold unintEval at h ⊢
  by_cases hn : n ≤ 0
  · simp [hn] at h
  have hm : ¬ m ≤ 0 := by omega
  simp only [hn, hm, ite_false] at h ⊢
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h ⊢
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h <;>
    try cases h
  obtain ⟨_, _, ps, b⟩ := i
  simp only at h ⊢
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h <;> try cases h
  exact (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) (by omega) b _).ok h

/-- An uninterpreted function has at most one value of its arguments. -/
theorem unintEval_det {O : Oracle} (hO : O.Sound) {Ps : Program} {n m : Int} {u : Id}
    {vs : List Value} {v w : Value} (h1 : unintEval O Ps n u vs = .Ok v)
    (h2 : unintEval O Ps m u vs = .Ok w) : v = w := by
  have a := unintEval_mono hO (le_max_left n m) h1
  have b := unintEval_mono hO (le_max_right n m) h2
  rw [a] at b
  cases b
  rfl

/-- The value of the uninterpreted function `f`, without type arguments, at the arguments `vs`,
in the semantics: `unintEval` with `eval` for `feval`. -/
noncomputable def unintSem (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => eval O Ps true (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- A value of an uninterpreted function in the evaluator of the proofs is its value in the
semantics. -/
theorem unintSem_of_eval {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} {v : Value} (h : unintEval O Ps n u vs = .Ok v) :
    unintSem O Ps n u vs = .Ok v := by
  unfold unintEval at h
  unfold unintSem
  by_cases hn : n ≤ 0
  · simp [hn] at h
  simp only [hn, ite_false] at h ⊢
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h ⊢
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h <;>
    try cases h
  obtain ⟨_, _, ps, b⟩ := i
  simp only at h ⊢
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h <;> try cases h
  exact Inox.Truth.feval_sound_guarded hO hTW h

/-- An uninterpreted function has at most one value of its arguments in the semantics. -/
theorem unintSem_det {O : Oracle} (hO : O.Sound) {Ps : Program} {n m : Int} {u : Id}
    {vs : List Value} {v w : Value} (h1 : unintSem O Ps n u vs = .Ok v)
    (h2 : unintSem O Ps m u vs = .Ok w) : v = w := by
  unfold unintSem at h1 h2
  by_cases hn : n ≤ 0
  · simp [hn] at h1
  by_cases hm : m ≤ 0
  · simp [hm] at h2
  simp only [hn, hm, ite_false] at h1 h2
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h1 h2
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h1 h2 <;>
    try cases h1
  obtain ⟨_, _, ps, b⟩ := i
  simp only at h1 h2
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h1 h2 <;> try cases h1
  have := Inox.Bridge.eval_det hO (by rw [h1]; simp) (by rw [h2]; simp) (n := n - 1) (m := m - 1)
    (e := b) (env := .Env [] bs) (P := .Program fs cs ss is eq fe) (g := true) (O := O)
  rw [h1, h2] at this
  cases this
  rfl

/-- A call of an uninterpreted function without type arguments, in the semantics, is
`unintSem` of the values of its arguments. -/
theorem eval_unint_sem {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : eval_list O Ps true fuel env es = .Ok vs) :
    eval O Ps true fuel env (.UninterpretedCall f [] es) = unintSem O Ps fuel f vs := by
  rw [eval, h]
  simp only [hO.resolve_all, unintSem]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
      simp only [erase_all]
      rcases lookup_interpretation is f [] with i | _ | _ <;> simp only
      obtain ⟨_, _, ps, b⟩ := i
      simp only
      rcases bind_all ps vs with _ | _ | _ <;> rfl

/-- Variables evaluate, in the semantics, to their values in the environment. -/
theorem eval_vars_sem {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {vs : List Binding} :
    ∀ {as : List Id} {ws : List Value}, List.Forall₂ (fun a u => lookup_var vs a = .Ok u) as ws →
      eval_list O P g n (.Env tys vs) (as.map .Variable) = .Ok ws
  | [], [], .nil => by simp [eval_list]
  | _ :: _, _ :: _, .cons h1 h2 => by
    rw [List.map_cons, eval_list, eval]
    simp only [env_vars, h1, eval_vars_sem h2]

/-- A call of a function, in the semantics, evaluates its body where its parameters are the
arguments. -/
theorem call_inv_sem {O : Oracle} {g : Bool} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : call O Q g fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      eval O Q g (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

/-- An application of the closure of an interpretation, in the semantics, is its call. -/
theorem apply_interp {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} {bs : List Binding} (hpos : ¬ fuel ≤ 0)
    (hbs : bind_all ps vs = .Ok bs) :
    apply O P true fuel (interpClosure T ps b) vs = eval O P true (fuel - 1) (.Env [] bs) b := by
  simp only [interpClosure]
  rw [apply]
  simp only [hpos, dite_false, param_ids_interpParams, hbs, append_env_nil]

open Classical in
/-- The value of the uninterpreted function `u`, of the result type `U`, at the arguments `vs`,
in the semantics, where it has one of the sort of `U`. -/
noncomputable def gfFn (O : Oracle) (R : InputRead) (u : Id) (U : Ty) (vs : List Value) :
    Result Value :=
  if h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      SortV (isBoolTy (baseTy U)) v then .Ok h.choose else .Stuck

/-- The graph of the free functions of the query that the functions of the input of `gf` are
lowered to calls of: the value of the uninterpreted function that the body of the function of
the input calls (`gfFn`). -/
noncomputable def gfGraph (O : Oracle) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  (L.gf.find? (·.2 == g)).bind fun (f, _) => (gfInfo R f).map fun (u, _, U) => gfFn O R u U

/-- The graph of the functions that applications of function values call, and of the functions
of no parameters that give the codes of the interpretations of uninterpreted functions. -/
noncomputable def appGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (D : List Data) : Graph := fun g =>
  match L.appTy R g with
  | some (.FunctionType Ts U) => some (appFun cd O R (L.sig R).ctors C L.τ L.τs L.μ L.fg (L.cg R) Ts U)
  | _ => match L.υ.find? (·.2 == g) with
    | some (f, _) => some fun _ =>
      .Ok (.IntV (cd (interpTy R f ((L.θs.lookup f).getD []))
        (interpAt R f ((L.θs.lookup f).getD []))))
    | none => ((mergeGraph cd R L g).or (typingGraph O R L C D g)).or (gfGraph O R L g)

/-- The sorts of the variables of the refinement of the result `y`, of type `B`, of a function
of the integer parameters `ps` (`qSort`). -/
def uSorts (ps : List Param) (y : Id) (B : Ty) (x : Id) : Option Bool :=
  if x = y then some (isBoolTy B) else if x ∈ param_ids ps then some false else none

/-- The refinement of the results of the calls of the function `g` of Logos that the
applications of the code of the interpretation of the uninterpreted function `f`, the result of
`c`, call: that of the result of the type of `f`, a dependent type of integers to integers or
Booleans, where the parameters of `g` are integers, the first one the code. -/
def unintRef (R : InputRead) (r : TermSteps) (f c g : Id) : Option ResultRef :=
  match R.unintTy f with
  | .PiType ps (.RefinementType y B p) =>
    if (param_types ps).all (· matches .IntegerType) && intOrBool B &&
        qSort (uSorts ps y B) p == some true && decide (y ∉ param_ids ps) &&
        decide ("$code" ∉ param_ids ps) && decide ("$code" ≠ y) &&
        (sigsR r).all (fun s => s.name != g || s.params.all (·.2 matches .IntegerType)) then
      some ⟨g, "$code" :: param_ids ps, y, some ("$code", c), p⟩
    else none
  | _ => none

/-- The refinements of the results of the calls of the functions of Logos that the applications
of the codes of the interpretations of the uninterpreted functions call. -/
def Link.resultRefs (L : Link) (R : InputRead) (r : TermSteps) : List ResultRef :=
  L.υ.filterMap fun (f, c) =>
    if (L.θs.lookup f).isNone then (L.ψ.lookup f).bind (unintRef R r f c) else none

/-- An integer of a predicate of the variables `xs`: a literal or one of them. -/
def pIntIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable z => decide (z ∈ xs)
  | _ => false

mutual
/-- A predicate of the integer variables `xs` that `pevalE` evaluates: comparisons of them and
of literals, their negations and literals. -/
def pBoolIn (xs : List Id) : Expr → Bool
  | .BooleanLiteral _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    pIntIn xs a && pIntIn xs b
  | .Not a => pBoolIn xs a
  | .And es => pBoolIns xs es
  | _ => false

/-- `pBoolIn` of each conjunct. -/
def pBoolIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pBoolIn xs e && pBoolIns xs es
end

theorem pIntIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ a, pIntIn xs a = true →
      ∃ k, pevalE ρ a = some (.IntV k) ∧ ∀ fuel, eval O P true fuel env a = .Ok (.IntV k) := by
  intro a ha
  cases a with
  | IntegerLiteral k => exact ⟨k, rfl, fun _ => by simp [eval]⟩
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at ha
    obtain ⟨i, h1, h2⟩ := hρ z ha
    exact ⟨i, by simp [pevalE, h1], fun _ => by simp [eval, h2]⟩
  | _ => simp [pIntIn] at ha

mutual
/-- A predicate of `pBoolIn` has a Boolean value, the one `pevalE` gives it, where its variables
are integers. -/
theorem pBoolIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolIn xs q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P true fuel env q = .Ok (.BoolV b)
  | .BooleanLiteral b, _ => ⟨b, rfl, fun _ => by simp [eval]⟩
  | .LessThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .GreaterThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .LessEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .GreaterEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .Not a, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := P) hρ a h
    exact ⟨!b, by simp [pevalE, hb], fun fuel => by simp [eval, eval_bool, eb fuel]⟩
  | .And es, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIns_eval (O := O) (P := P) hρ es h
    exact ⟨b, by simp [pevalE, hb], fun fuel => by simp [eval, eb fuel]⟩

/-- `pBoolIn_eval` of a conjunction. -/
theorem pBoolIns_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ es, pBoolIns xs es = true →
      ∃ b, pevalAnd ρ es = some (.BoolV b) ∧ ∀ fuel, eval_and O P true fuel env es = .Ok (.BoolV b)
  | [], _ => ⟨true, rfl, fun _ => by simp [eval_and]⟩
  | e :: es, h => by
    simp only [pBoolIns, Bool.and_eq_true] at h
    obtain ⟨b1, hb1, eb1⟩ := pBoolIn_eval (O := O) (P := P) hρ e h.1
    obtain ⟨b2, hb2, eb2⟩ := pBoolIns_eval (O := O) (P := P) hρ es h.2
    refine ⟨b1 && b2, by simp [pevalAnd, hb1, hb2], fun fuel => ?_⟩
    rw [eval_and, eval_bool, eb1 fuel]
    cases b1 <;> simp [eb2 fuel]
end

/-- A predicate of the integer variable `x` that `pevalE` evaluates (`pBoolIn`). -/
def pBoolOf (x : Id) (q : Expr) : Bool := pBoolIn [x] q

theorem pBoolOf_eval {O : Oracle} {P : Program} {x : Id} {i : Int} {ρ : List (Id × Value)}
    (hρ : ρ.lookup x = some (.IntV i)) {env : Env}
    (henv : lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolOf x q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P true fuel env q = .Ok (.BoolV b) :=
  pBoolIn_eval fun y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨i, hρ, henv⟩

mutual
/-- The predicate `e` of `pBoolIn` where its variables are the expressions that `σ` gives them. -/
def substI (σ : List (Id × Expr)) : Expr → Expr
  | .Variable z => (σ.lookup z).getD (.Variable z)
  | .LessThan a b => .LessThan (substI σ a) (substI σ b)
  | .GreaterThan a b => .GreaterThan (substI σ a) (substI σ b)
  | .LessEquals a b => .LessEquals (substI σ a) (substI σ b)
  | .GreaterEquals a b => .GreaterEquals (substI σ a) (substI σ b)
  | .Not a => .Not (substI σ a)
  | .And es => .And (substIs σ es)
  | e => e

/-- `substI` of each conjunct. -/
def substIs (σ : List (Id × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => substI σ e :: substIs σ es
end

/-- A call of a function of `fs` whose body is a predicate of its parameters of `pBoolIn`, to
integers of the variables `xs` (`pIntIn`). -/
def pCallIn (fs : List FunDef) (xs : List Id) : Expr → Bool
  | .FunctionInvocation f _ args => match lookup_fun fs f with
    | .Ok (.FunDef _ _ params _ _ body) =>
      args.length == params.length && args.all (pIntIn xs) && pBoolIn params body
    | _ => false
  | _ => false

/-- The body of the function of `fs` that `e` calls, at its arguments, where `e` is a call. -/
def inlineP (fs : List FunDef) : Expr → Expr
  | .FunctionInvocation f tps args => match lookup_fun fs f with
    | .Ok (.FunDef _ _ params _ _ body) => substI (params.zip args) body
    | _ => .FunctionInvocation f tps args
  | e => e

/-- A predicate of the integer variables `xs` that `pevalE` evaluates once the calls of the
functions of `fs` are their bodies (`inlineP`): one of `pBoolIn` or a call of `pCallIn`. -/
def pDomIn (fs : List FunDef) (xs : List Id) (q : Expr) : Bool :=
  pBoolIn xs q || pCallIn fs xs q

theorem substI_int {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ e, pIntIn ps e = true → pevalE ρ (substI σ e) = pevalE ρ' e := by
  intro e h
  cases e with
  | IntegerLiteral _ => rfl
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at h
    obtain ⟨a, ha, he⟩ := hσ z h
    simp [substI, ha, he, pevalE]
  | _ => simp [pIntIn] at h

mutual
theorem substI_bool {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ e, pBoolIn ps e = true → pevalE ρ (substI σ e) = pevalE ρ' e := by
  intro e h
  cases e with
  | BooleanLiteral _ => rfl
  | LessThan a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | GreaterThan a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | LessEquals a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | GreaterEquals a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | Not a =>
    simp only [pBoolIn] at h
    simp only [substI, pevalE, substI_bool hσ a h]
  | And es =>
    simp only [pBoolIn] at h
    simp only [substI, pevalE, substIs_bool hσ es h]
  | _ => simp [pBoolIn] at h

theorem substIs_bool {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ es, pBoolIns ps es = true → pevalAnd ρ (substIs σ es) = pevalAnd ρ' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [pBoolIns, Bool.and_eq_true] at h
    simp only [substIs, pevalAnd, substI_bool hσ e h.1, substIs_bool hσ es h.2]
end

/-- Integers of `pIntIn` have their values in all fuels, those that `pevalE` gives them. -/
theorem pIntIn_list {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ args : List Expr, args.all (pIntIn xs) = true → ∃ vs,
      List.Forall₂ (fun a v => pevalE ρ a = some v ∧ ∃ k, v = .IntV k) args vs ∧
      ∀ fuel, eval_list O P true fuel env args = .Ok vs
  | [], _ => ⟨[], .nil, fun _ => by simp [eval_list]⟩
  | a :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨vs, hvs, evs⟩ := pIntIn_list (O := O) (P := P) hρ args h.2
    exact ⟨.IntV k :: vs, .cons ⟨hk, k, rfl⟩ hvs, fun fuel => by
      simp [eval_list, ek fuel, evs fuel]⟩

theorem lookup_zip_forall₂ {R : Expr → Value → Prop} {x : Id} :
    ∀ {ps : List Id} {args : List Expr} {vs : List Value}, List.Forall₂ R args vs →
      args.length = ps.length → x ∈ ps → ∃ a v, (ps.zip args).lookup x = some a ∧
        (ps.zip vs).lookup x = some v ∧ R a v
  | [], _, _, _, _, hx => by cases hx
  | _ :: _, [], _, .nil, hl, _ => by simp at hl
  | p :: ps, a :: args, v :: vs, .cons hav h, hl, hx => by
    by_cases hp : x = p
    · subst hp
      exact ⟨a, v, by simp, by simp, hav⟩
    · have hx' : x ∈ ps := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h' hp
        · exact h'
      obtain ⟨a', v', h1, h2, h3⟩ := lookup_zip_forall₂ h (by simpa using hl) hx'
      have hne : (x == p) = false := by simpa using hp
      exact ⟨a', v', by simp [List.lookup_cons, hne, h1], by simp [List.lookup_cons, hne, h2], h3⟩

/-- A predicate of `pDomIn` has a Boolean value, the one `pevalE` gives it once its calls are
their bodies, with any positive fuel, where its variables are integers. -/
theorem pDomIn_eval {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pDomIn fs xs q = true → ∃ b, pevalE ρ (inlineP fs q) = some (.BoolV b) ∧
      ∀ fuel, 0 < fuel → eval O (.Program fs cs ss is eqs ft) true fuel env q = .Ok (.BoolV b) := by
  intro q hq
  simp only [pDomIn, Bool.or_eq_true] at hq
  rcases hq with hq | hq
  · obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := .Program fs cs ss is eqs ft) hρ q hq
    refine ⟨b, ?_, fun fuel _ => eb fuel⟩
    cases q <;> first | exact hb | simp [pBoolIn] at hq
  cases q with
  | FunctionInvocation f tps args =>
    cases hfd : lookup_fun fs f with
    | Ok fd =>
      cases fd with
      | FunDef g tparams params _ _ body =>
      simp only [pCallIn, hfd, Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨⟨hl, ha⟩, hb⟩ := hq
      obtain ⟨vs, hvs, evs⟩ := pIntIn_list (O := O) (P := .Program fs cs ss is eqs ft) hρ args ha
      have hlv : params.length = vs.length := by rw [← hl, hvs.length_eq]
      obtain ⟨bs, hbs⟩ := bind_all_len params vs hlv
      have hρ' : ∀ x ∈ params, ∃ i, (params.zip vs).lookup x = some (.IntV i) ∧
          lookup_var (env_vars (Env.Env (bind_types tparams tps (env_types env)) bs)) x =
            .Ok (.IntV i) := by
        intro x hx
        obtain ⟨w, hw⟩ := bind_all_mem hbs hx
        obtain ⟨hz, -, -⟩ := bind_all_lookup hbs hw
        obtain ⟨a, v, -, h2, -, k, rfl⟩ := lookup_zip_forall₂ hvs hl hx
        rw [hz] at h2
        cases h2
        exact ⟨k, hz, hw⟩
      have hσ : ∀ x ∈ params, ∃ a, (params.zip args).lookup x = some a ∧
          pevalE ρ a = (params.zip vs).lookup x := by
        intro x hx
        obtain ⟨a, v, h1, h2, hpe, -⟩ := lookup_zip_forall₂ hvs hl hx
        exact ⟨a, h1, by rw [h2, hpe]⟩
      obtain ⟨b, hb', eb⟩ := pBoolIn_eval (O := O) (P := .Program fs cs ss is eqs ft) hρ' body hb
      refine ⟨b, ?_, fun fuel hf => ?_⟩
      · simp only [inlineP, hfd]
        rw [substI_bool hσ body hb, hb']
      · have hnf : ¬ fuel ≤ 0 := by omega
        simp only [eval, evs fuel, call, hnf, ↓reduceDIte, hfd, hbs]
        exact eb _
    | Stuck => simp [pCallIn, hfd] at hq
    | OutOfFuel => simp [pCallIn, hfd] at hq
  | _ => simp [pCallIn] at hq

/-- A variable of the bindings `bs` before those of `E` has its value in them, or in `E` where
it has none in them. -/
theorem lookup_append_env : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var (append_env bs E) x = .Ok w →
      lookup_var bs x = .Ok w ∨ ((∀ w', lookup_var bs x ≠ .Ok w') ∧ lookup_var E x = .Ok w)
  | [], E, x, w, h => .inr ⟨fun w' h' => by simp [lookup_var] at h', by simpa [append_env] using h⟩
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env] at h
    rw [lookup_var] at h
    split at h
    · next hx =>
      left
      subst hx
      rw [lookup_var]
      simpa using h
    · next hx =>
      rcases lookup_append_env h with h' | ⟨h1, h2⟩
      · left
        rw [lookup_var]
        simp only [hx, ↓reduceDIte]
        exact h'
      · right
        refine ⟨fun w' hw' => ?_, h2⟩
        rw [lookup_var] at hw'
        simp only [hx, ↓reduceDIte] at hw'
        exact h1 w' hw'

theorem lookup_append_env_ok : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var bs x = .Ok w → lookup_var (append_env bs E) x = .Ok w
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env]
    rw [lookup_var] at h ⊢
    split at h
    · next hx => simp only [hx, ↓reduceDIte]; exact h
    · next hx => simp only [hx, ↓reduceDIte]; exact lookup_append_env_ok h

/-- The values of the variables of the query that `os` names, where they are the integers that
the variables of the input have in `E`. -/
theorem outerV_of {env : Env} {E : List Binding} : ∀ (os : List (Id × Id)),
    (∀ q ∈ os, ∃ i, lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var E q.1 = .Ok (.IntV i)) →
    ∃ ρo, OuterV env os ρo ∧ ∀ o ∈ os.map Prod.fst, ∃ j,
      ρo.lookup o = some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j)
  | [], _ => ⟨[], List.Forall₂.nil, fun _ h => by simp at h⟩
  | q :: os, h => by
    obtain ⟨i, h1, h2⟩ := h q List.mem_cons_self
    obtain ⟨ρo, hρ, hl⟩ := outerV_of os fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨(q.1, .IntV i) :: ρo, List.Forall₂.cons ⟨rfl, h1⟩ hρ, fun o ho => ?_⟩
    by_cases hoq : o = q.1
    · subst hoq
      exact ⟨i, by simp, h2⟩
    · simp only [List.map_cons, List.mem_cons] at ho
      obtain ⟨j, hj, hE⟩ := hl o (ho.resolve_left hoq)
      refine ⟨j, ?_, hE⟩
      simp only [List.lookup_cons, show (o == q.1) = false from by simpa using hoq]
      exact hj

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values, of integers to function values of integers to
refined integers: where the applications call the function of `ψ` of the variable, the
applications of their results call the function of `ψr`, whose parameters after the code are
integers, of the variable of the query of the variable. -/
def Link.appRefs2 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψr.filterMap fun (x, g0) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ψ.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))), some T,
        some g1, some z =>
      if intOrBool B && closedIn 100 [] T' && tyEq 100 T (plainTy T') && Ts.all (· matches .IntegerType) &&
          Ts'.all (· matches .IntegerType) && pShape p && decide (y ≠ "$code") &&
          decide (y ≠ "$arg") && L.ψ.find? (·.2 == g1) == some (x, g1) &&
          L.ψr.find? (·.2 == g0) == some (x, g0) && L.ψ.all (·.2 != g0) &&
          (sigsR r).all (fun s => (s.name != g1 ||
            s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) &&
            (s.name != g0 ||
              s.params.length == Ts'.length + 1 && s.params.all (·.2 matches .IntegerType))) then
        some ⟨g0, "$code" :: Ts'.map (fun _ => "$arg"), y, "$code", [g1], z, p, none, [], []⟩
      else none
    | _, _, _, _ => none

/-- The predicate of the domain of `Link.piRefM`: of the parameters `ys`, where `rwT` makes the
selections of components of the tuples among them variables, and of the integer variables of the
input `os`. -/
def piOkM (R : InputRead) (ps : List Param) (sn os ys : List Id) (q : Expr) : Bool :=
  match rwT (zsIn (tupsOf ps) ys) sn q with
  | some q' => pDomIn R.funs (intsOf ps ys ++ (selsOf (zsIn (tupsOf ps) ys)).map (·.1) ++ os) q'
  | none => false

/-- The conjunction of predicates, where there is one. -/
def andD : List Expr → Option Expr
  | [] => none
  | qs => some (.And qs)

theorem andD_some {qs : List Expr} {q : Expr} (h : andD qs = some q) : q = .And qs := by
  cases qs with
  | nil => cases h
  | cons _ _ => simp only [andD, Option.some.injEq] at h; exact h.symm

theorem andD_ne {qs : List Expr} (h : qs ≠ []) : andD qs = some (.And qs) := by
  cases qs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem pevalE_and {ρ : List (Id × Value)} {es : List Expr} :
    pevalE ρ (.And es) = pevalAnd ρ es := by
  simp [pevalE]

theorem pevalAnd_bool {ρ : List (Id × Value)} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, pevalE ρ e = some (.BoolV b)) → ∃ b, pevalAnd ρ es = some (.BoolV b)
  | [], _ => ⟨true, by simp [pevalAnd]⟩
  | e :: es, h => by
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    obtain ⟨c, hc⟩ := pevalAnd_bool (es := es) fun e' he => h e' (List.mem_cons_of_mem _ he)
    exact ⟨b && c, by simp [pevalAnd, hb, hc]⟩

theorem pevalAnd_true {ρ : List (Id × Value)} : ∀ {es : List Expr},
    pevalAnd ρ es = some (.BoolV true) → ∀ e ∈ es, pevalE ρ e = some (.BoolV true)
  | [], _, _, h => by cases h
  | e :: es, h, e', he' => by
    simp only [pevalAnd] at h
    split at h
    · next c d hc hd =>
      simp only [Option.some.injEq, Value.BoolV.injEq, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hc
      · exact pevalAnd_true hd e' he'
    · cases h

/-- A signature whose first parameter is an integer, the code of a function value. -/
def codeFirst (s : Sig) : Bool :=
  match s.params with
  | (_, .IntegerType) :: _ => true
  | _ => false

/-- The types of function values without refinements, of parameters: Inox types the closures
that `ArgOf` gives them as they are. -/
def fnArgOk (T : Ty) : Bool :=
  (T matches .FunctionType _ _) && Inox.Lowered.tyEq 100 (erase T) T

/-- The types of the parameters of function values whose applications have refinements that the
query reads: those of `argOk`, and types of function values without refinements. -/
def argOkF (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  argOk cs ss T || fnArgOk T

theorem argOkF_base {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argOkF cs ss T = true) : baseTy T = T := by
  simp only [argOkF, Bool.or_eq_true] at h
  rcases h with h | h
  · exact argOk_base h
  · cases T <;> simp_all [fnArgOk, baseTy]

theorem isFnTy_argOkF {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argOkF cs ss T = true) (hf : isFnTy T = false) : argOk cs ss T = true := by
  simp only [argOkF, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h
  · cases T <;> simp_all [fnArgOk, isFnTy]

/-- Inox types the arguments of `ArgOf` of the types of `argOkF` as they are. -/
theorem has_type_argOkF {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {a : Value} {T : Ty} (h : argOkF R.ctors R.sorts T = true)
    (ha : ArgOf O R a T) : O.has_type R.program (.Env [] vars) a T = true := by
  cases hf : isFnTy T
  · exact has_type_arg hO hTW ha.1 (argTyOk_of (isFnTy_argOkF h hf))
  · have h1 := ha.2 hf vars
    simp only [argOkF, Bool.or_eq_true] at h
    rcases h with h | h
    · cases T <;> simp_all [argOk, isIntTup, argOk0, fieldPlain, isFnTy]
    · simp only [fnArgOk, Bool.and_eq_true] at h
      rwa [Inox.Lowered.tyEq_eq _ _ _ h.2] at h1

/-- The parameters of a type of function values of the types `Ts`, from the position `i`: of the
variables of their refinements, and of `$arg` and their positions otherwise. -/
def fnPsAux : Nat → List Ty → List Param
  | _, [] => []
  | i, T :: Ts => .Param (match T with
      | .RefinementType x _ _ => x
      | _ => "$arg" ++ toString i) T :: fnPsAux (i + 1) Ts

theorem fnPsAux_types : ∀ (i : Nat) (Ts : List Ty), param_types (fnPsAux i Ts) = Ts
  | _, [] => rfl
  | i, T :: Ts => by simp [fnPsAux, param_types, fnPsAux_types (i + 1) Ts]

/-- The refinement of the results of the applications of `x`, a function value of a type `T'` of
parameters of `argOk` types to refined integers or Booleans that mentions no variable of the
input: the applications call the function `g1` of `ψ` of `x` at the variable `z` of the query.
Where parameters are refined (`piNamesT` of `fnPsAux`), by predicates of them only, which may
select components of tuples of integers (`rwT`), they hold of the applications to arguments of
which the predicates hold. -/
def Link.fnRefM (L : Link) (R : InputRead) (r : TermSteps) (x g1 : Id) (T' : Ty) (z : Id) :
    Option AppRef :=
  match T' with
  | .FunctionType Ts (.RefinementType y B p) =>
    match piNamesT (argOkF R.ctors R.sorts) (fun ys q => piOkM R (fnPsAux 0 Ts)
        ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) [] (ys.take 1) q) [] (fnPsAux 0 Ts) with
    | some d =>
      if intOrBool B && closedIn 100 [] T' && pShape p &&
          decide (y ≠ "$code") && decide (y ∉ param_ids (fnPsAux 0 Ts)) &&
          decide ("$code" ∉ param_ids (fnPsAux 0 Ts)) &&
          decide (param_ids (fnPsAux 0 Ts)).Nodup &&
          decide (y ∉ (selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) &&
          decide ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)).Nodup &&
          ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)).all (fun n => decide (n ≠ "$code") &&
            decide (n ∉ param_ids (fnPsAux 0 Ts))) &&
          L.sameApp R g1 x && (L.ψ.lookup x == some g1 || L.wa.any (·.1 == g1)) &&
          (sigsR r).all (fun s => s.name != g1 || codeFirst s) then
        some ⟨g1, "$code" :: param_ids (fnPsAux 0 Ts), y, "$code", [], z, p,
          andD ((d.filterMap fun (_, q, ys) => rwT (zsIn (tupsOf (fnPsAux 0 Ts)) (ys.take 1))
            ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) q).map (inlineP R.funs)),
          [], selsOf (tupsOf (fnPsAux 0 Ts))⟩
      else none
    | none => none
  | _ => none

/-- The refinements of the results of the applications of the variables of function values, of
first-order parameters to refined integers (`Link.fnRefM`). -/
def Link.appRefs1 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some g1 then L.fnRefM R r x g1 T' z else none
    | _, _, _ => none

/-- The integer variables of the input that the predicates of the type `T` of function values
may mention, with their variables of the query: none where its refinements mention no variable
of the input (`closedIn`), and those whose names aren't in `avoid` otherwise. -/
def Link.outerInts (L : Link) (R : InputRead) (T : Ty) (avoid : List Id) : List (Id × Id) :=
  if closedIn 100 [] T then [] else
    L.ρ.filter fun (o, z) => (R.vars.lookup o matches some .IntegerType) &&
      L.ρ.lookup o == some z && !decide (o ∈ avoid)

/-- The variables of `Link.outerInts` have the integers in the query that they have in the
environment of the typing. -/
theorem outerInts_spec {L : Link} {R : InputRead} {T : Ty} {avoid : List Id} {env : Env}
    {bs0 : List Binding}
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    ∀ q ∈ L.outerInts R T avoid, q.1 ∉ avoid ∧ ∃ i,
      lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var (tyEnv T bs0) q.1 = .Ok (.IntV i) := by
  intro q hq
  unfold Link.outerInts at hq
  split at hq
  · cases hq
  · next hcl =>
    obtain ⟨o, z⟩ := q
    obtain ⟨-, hc⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨⟨hT, hz⟩, hav⟩ := hc
    have hT' : R.vars.lookup o = some .IntegerType := by
      revert hT
      cases R.vars.lookup o with
      | none => simp
      | some T => cases T <;> simp
    simp only [tyEnv, hcl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hav, ho o z hz hT'⟩

/-- The refinement of the results of the applications of the variables of function values of a
dependent type of parameters of `argOk` types to refined integers or Booleans: the applications
call the function `g1` of `ψ` of `x` at the variable `z` of the query. Where parameters are
refined (`piNamesT`), by predicates that may mention them and the parameters before them, they
hold of the applications to arguments of which the predicates hold. The predicates are of the integer
parameters and the components of the tuples of integers (`rwT`), and may mention integer
variables of the input (`Link.outerInts`), which are those of the query that the link gives
them. -/
def Link.piRefM (L : Link) (R : InputRead) (r : TermSteps) (x g1 : Id) (T' : Ty) (z : Id) :
    Option AppRef :=
  match T' with
  | .PiType ps (.RefinementType y B p) =>
    match piNamesT (argOkF R.ctors R.sorts) (piOkM R ps ((selsOf (tupsOf ps)).map (·.1))
        ((L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) [] ps,
      rwT (tupsOf ps) ((selsOf (tupsOf ps)).map (·.1)) p with
    | some d, some p' =>
      if intOrBool B && pShapeA p' &&
          (pVarsA p').all (fun x => decide (x = y ∨ x ∈ intsP ps ∨
            x ∈ (selsOf (tupsOf ps)).map (·.1) ∨
            x ∈ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
          decide (y ≠ "$code") && decide (y ∉ param_ids ps) &&
          decide ("$code" ∉ param_ids ps) && decide (param_ids ps).Nodup &&
          decide (y ∉ (selsOf (tupsOf ps)).map (·.1)) &&
          decide ((selsOf (tupsOf ps)).map (·.1)).Nodup &&
          ((selsOf (tupsOf ps)).map (·.1)).all (fun n => decide (n ≠ "$code") &&
            decide (n ∉ param_ids ps) &&
            decide (n ∉ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
          L.sameApp R g1 x && (L.ψ.lookup x == some g1 || L.wa.any (·.1 == g1)) &&
          (sigsR r).all (fun s => s.name != g1 || codeFirst s) then
        some ⟨g1, "$code" :: param_ids ps, y, "$code", [], z, p',
          andD ((d.filterMap fun (_, q, ys) => rwT (zsIn (tupsOf ps) ys)
            ((selsOf (tupsOf ps)).map (·.1)) q).map (inlineP R.funs)),
          L.outerInts R T' ("$code" :: param_ids ps), selsOf (tupsOf ps)⟩
      else none
    | _, _ => none
  | _ => none

/-- The refinements of the results of the applications of the variables of function values of a
dependent type to refined integers, whose refinements may be of the parameters
(`Link.piRefM`). -/
def Link.appRefsPi (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some g1 then L.piRefM R r x g1 T' z else none
    | _, _, _ => none

/-- The refinements of the results of the applications of the witnesses of quantifiers over
function values of a dependent type or not, to refined integers (`Link.piRefM`,
`Link.fnRefM`): those of the
negated quantifiers that are conjuncts of the constraints, which have witnesses where the
constraints hold (`adtWitOk`), whose types mention no variable of the input, and whose variables
of the query `ω` gives, which are variables of the query of no variable of the input. -/
def Link.appRefsW (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  -- the function that applies the function values of a witness: that of `ψ`, or the one of `wa`
  -- of their type (`wg`)
  let ws := L.ω.filterMap fun (x, z) => if L.ψ.any (·.1 == x) then none else
    (((L.wkeys R).lookup z).bind (fnTyGraph (L.wg R))).map (x, ·)
  (L.ψ ++ ws).filterMap fun (x, g1) =>
    match L.ω.lookup x with
    | some z => match (L.wkeys R).lookup z, L.xTy R x with
      | some T', some T =>
        if (L.pre z).isNone && adtWitOk R L z && closedIn 100 [] T' &&
            fnTyOk R.ctors R.sorts T' && tyEq 100 T (plainTy T') &&
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) then
          (L.piRefM R r x g1 T' z).or (L.fnRefM R r x g1 T' z)
        else none
      | _, _ => none
    | none => none

/-- The refinements of the results of the applications of the variables of function values
that the query has as codes (`Link.appRefs1`, `Link.appRefsPi`), of the applications of their
results (`Link.appRefs2`), and of those of witnesses (`Link.appRefsW`). -/
def Link.appRefsC (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefs1 R r ++ L.appRefsPi R r ++ L.appRefs2 R r ++ L.appRefsW R r

/-- A function `s` of the query applies the function values of the type of the closures that
the link lowers a variable to, through the function `h` of `fnT` of `n` arguments (a dispatcher
of the reading with the hints for function values): its first parameter is a function value of
as many arguments to integers, whose closures that call `h` the typing of the link types
(`linkHs`), its result is an integer, and every function of the query of its name is a
dispatcher that no equation defines. -/
def dispOk (R : InputRead) (r : TermSteps) (L : Link) (h : Id) (n : Nat) (s : Sig) : Bool :=
  s.app && (s.ret matches .IntegerType) && (sigsOf r.equations).all (·.name != s.name) &&
    match s.params.map Prod.snd, L.appTy R h with
    | .FunctionType As B :: As', some (.FunctionType _ U) =>
      As.length == n && As'.length == n && (B matches .IntegerType) &&
        resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B
    | _, _ => false

/-- The refinements of the results of the applications of the variables of function values
that the link lowers to closures that apply their values through a function `h` of `fnT` (the
reading with the hints for function values), of first-order parameters to refined integers
(`Link.fnRefM`): the query applies them through its dispatchers (`dispOk`), whose first argument
is then the closure of the variable `z` of the query. -/
def Link.appRefsT (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.flatMap fun (x, h) =>
    match L.fnT.lookup h, R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some n, some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some h then
        match L.fnRefM R r x h T' z with
        | some e =>
          let ss := (sigsR r).filter (·.app)
          (ss.filter fun s => (sigsR r).all fun s' => s'.name != s.name || dispOk R r L h n s').map
            fun s => { e with g := s.name }
        | none => []
      else []
    | _, _, _, _ => []

/-- The refinements of the results of the applications of function values (`Link.appRefsC`,
`Link.appRefsT`). -/
def Link.appRefs (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefsC R r ++ L.appRefsT R r

/-- `instances-ok`, with the type check of `tcE` and the comparisons of types of `ebeq`. -/
def gtOkB : Program → List Instance → List Instance → Bool
  | .Program fs cs ss _ _ _, gt, insts => insts.all fun
    | .Instance g tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Instance} :
    ∀ {insts : List Instance}, gtOkB P gt insts = true → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, ih, Bool.and_true]
    split at h1
    · rename_i nm tparams ids pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨hf, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, is_type]
      · cases ht
    · cases h1

/-- The instances of `ibGt`, if `instances-ok` accepts them. -/
def ibGt (P : Program) : List Instance :=
  let gt := (ibFuns P).map fun (f, Ts, U) => Instance.Instance f [] Ts U
  if gtOkB P gt gt then gt else []

theorem ibGt_ok (P : Program) : instances_ok P (ibGt P) (ibGt P) = true := by
  unfold ibGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- The body of a lambda checks, as `semantics.md` checks the bodies of closures (`type-of`,
without instances of functions), at the result type without refinements, where its parameters
have their types and the variables that it captures the types of `Γ`, erased: then its closures are
admissible (`admissible_int_lam`). -/
def lamTyped (R : InputRead) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) (U : Ty)
    (gt : List Instance := []) : Bool :=
  !R.total && match tcE R.ctors R.sorts (instL gt) [] (ctxL (append_params (zip_params (param_ids ps) (param_types ps))
      (Γ.map fun p => .Param p.1 (erase p.2)))) b with
  | some T => ebeq T (erase U)
  | none => false

theorem lamTyped_eq {R : InputRead} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {gt : List Instance} (h : lamTyped R Γ ps b U gt = true) :
    type_of R.program gt [] (append_params (zip_params (param_ids ps) (param_types ps))
      (Γ.map fun p => .Param p.1 (erase p.2))) b = some (erase U) := by
  unfold lamTyped at h
  rw [Bool.and_eq_true] at h
  replace h := h.2
  rw [InputRead.program, type_of_eq _ _ _ _ _ _ gt _ b (Nat.lt_succ_self _)]
  split at h
  · next T hT =>
    simp only [ctxL, List.map_nil] at hT ⊢
    rw [hT, (ebeq_iff_r (erase_erase U)).mp h]
  · cases h

/-- The lambdas of `lamTyped` are of inputs of partial functions: under total functions, the
typing of their closures at the erasure of their types would need their termination. -/
theorem lamTyped_partial {R : InputRead} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    {U : Ty} {gt : List Instance} (h : lamTyped R Γ ps b U gt = true) : R.total = false := by
  unfold lamTyped at h
  rw [Bool.and_eq_true] at h
  simpa using h.1

/-- The closures of a lambda of `lamTyped` that reads only its parameters are admissible. -/
theorem lamTyped_closed {O : Oracle} (hO : O.Sound) {R : InputRead} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} {vs : List Binding} (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts) {gt : List Instance}
    (htyp : lamTyped R [] ps b U gt = true)
    (hgt : instances_ok R.program gt gt = true := by first | exact ibGt_ok _ | rfl) :
    admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true :=
  admissible_int_lam_gt (xs := []) hO hgt hpi (by simpa using hsc) hpe (fun x hx => by cases hx)
    (by simpa using lamTyped_eq htyp)

/-- The closures of a lambda of `lamTyped` that captures integers, bound to integers, are
admissible. -/
theorem lamTyped_ints {O : Oracle} (hO : O.Sound) {R : InputRead} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} {vs : List Binding} {as : List (Id × Id)}
    (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ as.map Prod.fst) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hb : ∀ x, x ∈ as.map Prod.fst → x ∉ param_ids ps → occurs_free x b = true →
      ∃ i, lookup_var vs x = .Ok (.IntV i))
    {gt : List Instance} (htyp : lamTyped R (as.map fun p => (p.1, .IntegerType)) ps b U gt = true)
    (hgt : instances_ok R.program gt gt = true := by first | exact ibGt_ok _ | rfl) :
    admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true :=
  admissible_int_lam_gt hO hgt hpi hsc hpe hb (by simpa [List.map_map, Function.comp_def, erase] using lamTyped_eq htyp)

/-- The type that the body of a lambda of `Link.lc` gives a variable `x` that it captures: the
integers, or, for a function variable of the input that `ψ` reads as codes, the type of function values of integers and Booleans of its dispatcher. -/
def Link.laTy (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  match L.ψ.lookup x with
  | none => some .IntegerType
  | some g => match L.appTy R g with
    | some (.FunctionType Ts U) =>
      if Ts.all intOrBool && intOrBool U && (L.fnT.lookup g).isNone then
        some (.FunctionType Ts U)
      else none
    | _ => none

/-- A variable `p.1` that a lambda of `Link.lc` captures, which the variable `p.2` of the query
passes: an integer witness (`laOk_spec`), or a function variable of the input of `laTy`, which the
query has as its code. -/
def laCheck (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Id) : Bool :=
  match L.ψ.lookup p.1 with
  | none =>
    (L.pre p.2).isNone && ((L.pre p.2).isNone && ((L.wkeys R).lookup p.2 matches some .IntegerType) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome ||
    L.ωg.any (·.2 == p.2) && ((L.gkeys R).lookup p.2 matches some .IntegerType)) ||
    L.pre p.2 == some p.1 && (R.vars.lookup p.1 matches some .IntegerType) &&
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome
  | some _ => (L.laTy R p.1).isSome && L.pre p.2 == some p.1 && (R.vars.lookup p.1).any isFunTy &&
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2).isSome

/-- `laCheck`. -/
def LaOk (R : InputRead) (r : TermSteps) (L : Link) (p : Id × Id) : Prop :=
  L.ψ.lookup p.1 = none ∧ (L.pre p.2 = none ∧ ((L.pre p.2 = none ∧ (L.wkeys R).lookup p.2 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
      (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some .IntegerType) ∨
    L.pre p.2 = some p.1 ∧ R.vars.lookup p.1 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
  ∃ g Ts U, L.ψ.lookup p.1 = some g ∧ L.appTy R g = some (.FunctionType Ts U) ∧
    (∀ T ∈ Ts, intOrBool T = true) ∧ intOrBool U = true ∧
    L.fnT.lookup g = none ∧ L.laTy R p.1 = some (.FunctionType Ts U) ∧ L.pre p.2 = some p.1 ∧
    (∃ T, R.vars.lookup p.1 = some T ∧ isFunTy T = true) ∧
    ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T

theorem laCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Id}
    (h : laCheck R r L p = true) : LaOk R r L p := by
  unfold laCheck at h
  split at h
  · next hn =>
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hp, h⟩ | h
    · exact .inl ⟨hn, .inl ⟨Option.isNone_iff_eq_none.mp hp, laOk_spec h⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hp, hT⟩, hT'⟩ := h
      refine .inl ⟨hn, .inr ⟨hp, ?_, Option.isSome_iff_exists.mp hT'⟩⟩
      revert hT
      cases R.vars.lookup p.1 with
      | none => simp
      | some T => cases T <;> simp
  · next g hg =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq, Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨T0, hT0⟩, hpre⟩, T, hT, hfT⟩, T', hT'⟩ := h
    have hT0' := hT0
    simp only [Link.laTy, hg] at hT0'
    rcases hA : L.appTy R g with _ | A
    · simp [hA] at hT0'
    · cases A <;> simp only [hA] at hT0' <;> try cases hT0'
      rename_i Ts U
      split at hT0'
      · next hc =>
        cases hT0'
        simp only [Bool.and_eq_true, List.all_eq_true,
          Option.isNone_iff_eq_none] at hc
        exact .inr ⟨g, Ts, U, hg, hA, hc.1.1, hc.1.2, hc.2, hT0, hpre, ⟨T, hT, hfT⟩,
          T', hT'⟩
      · cases hT0'

/-- The types that the body of a lambda of `Link.lc` gives the variables `as` that it captures. -/
def Link.laCtx (L : Link) (R : InputRead) (as : List (Id × Id)) : List (Id × Ty) :=
  as.map fun p => (p.1, (L.laTy R p.1).getD .IntegerType)

/-- The variables of `laCheck` that `ψ` doesn't read as codes are integer witnesses. -/
theorem laOk_ext {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Id} (h : LaOk R r L p)
    (hψ : L.ψ.lookup p.1 = none) : L.ψ.lookup p.1 = none ∧ (L.pre p.2 = none ∧ ((L.pre p.2 = none ∧
      (L.wkeys R).lookup p.2 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
      (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some .IntegerType) ∨
    L.pre p.2 = some p.1 ∧ R.vars.lookup p.1 = some .IntegerType ∧
      ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) := by
  rcases h with h | ⟨_, _, _, hg, -⟩
  · exact h
  · rw [hψ] at hg; cases hg

theorem laCtx_ints {L : Link} {R : InputRead} :
    ∀ {as : List (Id × Id)}, (∀ p ∈ as, L.ψ.lookup p.1 = none) →
      L.laCtx R as = as.map fun p => (p.1, .IntegerType)
  | [], _ => rfl
  | p :: as, h => by
    simp only [Link.laCtx, List.map_cons, List.cons.injEq] at ⊢
    refine ⟨by simp [Link.laTy, h p List.mem_cons_self], ?_⟩
    exact laCtx_ints (as := as) fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem decArgs_false (cd : Ty → Value → Int) : ∀ {fs : List Bool} {ws : List Value},
    (∀ b ∈ fs, b = false) → decArgs cd fs ws = ws
  | [], ws, _ => by cases ws <;> rfl
  | f :: fs, [], _ => by cases f <;> rfl
  | f :: fs, w :: ws, h => by
    have hf := h f List.mem_cons_self
    subst hf
    simp only [decArgs]
    rw [decArgs_false cd fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem laFlags_none {L : Link} {as : List (Id × Id)}
    (h : ∀ p ∈ as, L.ψ.lookup p.1 = none) : ∀ b ∈ L.laFlags as, b = false := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  simp [h p hp]

theorem laVal_none {cd : Ty → Value → Int} {R : InputRead} {L : Link} {bs : List Binding}
    {AW : List (Id × Value)} {p : Id × Id} (h : L.ψ.lookup p.1 = none)
    (hp : L.pre p.2 = none) :
    laVal cd R L bs AW p = awVal cd R L AW p.2 := by
  simp [laVal, h, hp]

theorem laVals_none {cd : Ty → Value → Int} {R : InputRead} {L : Link} {bs : List Binding}
    {AW : List (Id × Value)} {as : List (Id × Id)} (h : ∀ p ∈ as, L.ψ.lookup p.1 = none) :
    decArgs cd (L.laFlags as) (as.map fun p => laVal cd R L bs AW p) =
      as.map fun p => laVal cd R L bs AW p :=
  decArgs_false cd (laFlags_none h)

mutual
/-- The calls of functions, at their type arguments with those of `σ` substituted, in the forms
of `e` that `tcE` reads, invariants of the sorts of constructed data values included. -/
def tcCallsE (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (e : Expr) : List (Id × List Ty) :=
  match e with
  | .Let _ v b | .Assume v b => tcCallsE cs ss σ v ++ tcCallsE cs ss σ b
  | .PropAssume _ b => tcCallsE cs ss σ b
  | .And es | .Or es => tcCallsL cs ss σ es
  | .IfExpr c t f => tcCallsE cs ss σ c ++ tcCallsE cs ss σ t ++ tcCallsE cs ss σ f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c
  | .FPFMA a b c d => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c ++ tcCallsE cs ss σ d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => tcCallsE cs ss σ a
  | .Tuple es | .FiniteSet es _ => tcCallsL cs ss σ es
  | .FiniteBag ps _ => tcCallsP cs ss σ ps
  | .FiniteMap ps d _ _ => tcCallsP cs ss σ ps ++ tcCallsE cs ss σ d
  | .ADT c tps args =>
    let inv := match ctorSortP cs c with
      | some s => match lookup_sort ss s with
        | .Ok (.Sort _ _ (some g) _) => [(g, erase_all (tps.map (esubst fun x => σ.lookup x)))]
        | _ => []
      | none => []
    inv ++ tcCallsL cs ss σ args
  | .Lambda _ b => tcCallsE cs ss σ b
  | .Application f args => tcCallsE cs ss σ f ++ tcCallsL cs ss σ args
  | .FunctionInvocation g tps args =>
    (g, erase_all (tps.map (esubst fun x => σ.lookup x))) :: tcCallsL cs ss σ args
  | _ => []
/-- `tcCallsE` of each expression. -/
def tcCallsL (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List Expr) : List (Id × List Ty) :=
  match es with
  | [] => []
  | e :: rest => tcCallsE cs ss σ e ++ tcCallsL cs ss σ rest
/-- `tcCallsE` of each expression of each pair. -/
def tcCallsP (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List ExprPair) : List (Id × List Ty) :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsP cs ss σ rest
end

/-- The instance of the function `g` at the type arguments `tps`, from its declared types, as
`instances-ok` takes them (`esubst`). -/
def tcInstOf (fs : List FunDef) (g : Id) (tps : List Ty) : Option ((Id × List Ty × List Ty × Ty) × Expr × List (Id × Ty)) :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ tparams _ pts r body) =>
    let σ := tparams.zip tps
    let s := esubst fun x => σ.lookup x
    some ((g, tps, pts.map s, s r), body, σ)
  | _ => none

/-- `k` rounds of adding the instances of the calls of the bodies of the instances. -/
def tcInstIter (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) : Nat → List (Id × List Ty × List Ty × Ty) → List (Id × List Ty) →
    List (Id × List Ty × List Ty × Ty)
  | 0, GT, _ => GT
  | k + 1, GT, todo =>
    let new := todo.filter fun (g, tps) => !GT.any fun q => q.1 == g && Inox.Lowered.tysEqB q.2.1 tps
    let insts := new.filterMap fun (g, tps) => tcInstOf fs g tps
    if insts.isEmpty then GT
    else tcInstIter fs cs ss k (GT ++ insts.map (·.1))
      (insts.flatMap fun (_, body, σ) => tcCallsE cs ss σ body)

/-- The instances of `GT` have bodies that type check at their result types. -/
def tcGtCheck (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) : Bool :=
  GT.all fun q => match lookup_fun fs q.1 with
    | .Ok (.FunDef _ tparams ids _ _ body) =>
      ids.length == q.2.2.1.length && match tcE cs ss GT (tparams.zip q.2.1)
          (ids.zip q.2.2.1) body with
        | some U => ebeq U (erase q.2.2.2)
        | none => false
    | _ => true

theorem tcGtCheck_ok {R : InputRead} {GT : List (Id × List Ty × List Ty × Ty)}
    (h : tcGtCheck R.funs R.ctors R.sorts GT = true) : GTOk R.program GT := by
  intro q hq nm tparams ids pts r body hl
  have hl' : lookup_fun R.funs q.1 = .Ok (.FunDef nm tparams ids pts r body) := hl
  have := List.all_eq_true.mp h q hq
  simp only [hl', Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨hlen, hty⟩ := this
  refine ⟨hlen, ?_⟩
  split at hty
  · rename_i U hU
    rw [ebeq_sound hty] at hU
    exact hU
  · cases hty

/-- The instances that the body `b` of a lambda calls, if their bodies type check. -/
def gtOf (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (b : Expr) : List (Id × List Ty × List Ty × Ty) :=
  let GT := tcInstIter fs cs ss (fs.length * 4 + 8) [] (tcCallsE cs ss [] b)
  if tcGtCheck fs cs ss GT then GT else []

theorem gtOf_ok (R : InputRead) (b : Expr) :
    GTOk R.program (gtOf R.funs R.ctors R.sorts b) := by
  unfold gtOf
  dsimp only
  split
  · rename_i h; exact tcGtCheck_ok h
  · exact gtOk_nil

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Instance :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map fun (g, tps, ts, u) => Instance.Instance g tps ts u
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- The body `b` of a lambda of parameters `ps`, capturing variables of the types of `Γ`, gives
values of the integer or Boolean type `U` at arguments of the types `Ts`: either it is of integer
and Boolean operations and calls of such functions (`ibTy`), or it captures only integers and type
checks at `U` (`lamTyped`), with the instances of the functions it calls, through values of any
types, where it captures integers and function values of integers and Booleans (`capTyB`). Either way it type checks at `U`. -/
def lamBodyB (R : InputRead) (Γ : List (Id × Ty)) (ps : List Param) (Ts : List Ty) (b : Expr)
    (U : Ty) : Bool :=
  (match ibTy (ibCtx (param_ids ps) Ts ++ Γ) b (ibFuns R.program) with
    | some T => tyEq 100 T (baseTy U) && lamTyped R Γ ps b U (ibGt R.program)
    | none => false) ||
  intOrBool (baseTy U) && (param_types ps).all intOrBool &&
    Γ.all (fun p => capTyB p.2) &&
    lamTyped R Γ ps b U (lamGt R b)

theorem lamBodyB_spec {R : InputRead} {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty}
    {b : Expr} {U : Ty} (h : lamBodyB R Γ ps Ts b U = true) :
    ∃ gt, instances_ok R.program gt gt = true ∧
      LamBody R.program (ibFuns R.program) gt Γ ps Ts b U ∧ lamTyped R Γ ps b U gt = true := by
  unfold lamBodyB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · next T hT =>
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases tyEq_eq _ _ _ h1
      exact ⟨_, ibGt_ok _, .inl ⟨hT, ibFuns_ok _⟩, h2⟩
    · cases h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hIB, hpi⟩, hΓ⟩, htyp⟩ := h
    exact ⟨_, lamGt_ok R b, .inr ⟨lamGt_ok R b, hIB, hpi, fun p hp => capTy_of (hΓ p hp),
      lamTyped_eq htyp⟩, htyp⟩

/-- A lambda that the link names by a constant (`Link.lm`): outside programs that compare
functions, with its free variables among its parameters and the integer variables that it
captures (`Link.la`), applied through a function `h` of `fnT` of as many arguments, of a type
whose parameters are those of the lambda and whose result is the type of its body (`lamBodyB`). -/
def lamCheck (R : InputRead) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    (param_types ps).all intOrBool &&
    R.funs.all (fun fd => match fd with | .FunDef _ tps _ _ _ _ => tps.isEmpty) &&
    (match L.la.lookup c with
      | none => (capsOf ps b).isEmpty && Inox.Scoped.inScope (param_ids ps) b
      | some as => Inox.Scoped.inScope (param_ids ps ++ as.map Prod.fst) b) &&
    L.fnT.lookup h == some ps.length &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      (!R.extEq || Ts.all intOrBool && intOrBool U) &&
      lamBodyB R (((L.la.lookup c).getD []).map fun p => (p.1, .IntegerType)) ps Ts b U
    | _ => false

/-- The body of a lambda type checks at an integer or Boolean type (`tcE`), in the context of
its parameters and of the variables it captures, with the instances of the functions it calls. -/
def tcOkB (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (Γ0 : List (Id × Ty)) (ps : List Param) (b : Expr) : Bool :=
  match tcE cs ss (gtOf fs cs ss b) [] ((param_ids ps).zip (param_types ps) ++ Γ0) b with
  | some T => intOrBool T
  | none => false

theorem tcOkB_spec {R : InputRead} {L : Link} {ps : List Param} {b : Expr} {as : List (Id × Id)}
    (h : tcOkB R.funs R.ctors R.sorts (L.laCtx R as) ps b = true) : ∃ T,
    tcE R.ctors R.sorts (gtOf R.funs R.ctors R.sorts b) [] ((param_ids ps).zip (param_types ps) ++ L.laCtx R as) b =
      some T ∧ intOrBool T = true := by
  unfold tcOkB at h
  split at h
  · rename_i T hT; exact ⟨T, hT, h⟩
  · cases h

/-- A lambda whose closures' codes the link names by a constant (`Link.lc`): the constant is an
integer of the query that names nothing else, the variables that it captures are those of
`lamFree`, and the lambda is of `lamCheck`, compared through a dispatcher `h` of codes, of `ψ`
and not of `fnT`. In a program that compares functions by their values, the captured function
variables are only called, on integers and Booleans, outside lambdas and propositions (`fcOk`), or
the body type checks at an integer or Boolean type, with the instances of the functions it calls
(`tcOkB`). -/
def lcCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c matches some .IntegerType) &&
    (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c) && (L.lm.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (laCheck R r L) &&
    decide (as.map Prod.fst).Nodup &&
    (param_types ps).all intOrBool &&
    R.funs.all (fun fd => match fd with | .FunDef _ tps _ _ _ _ => tps.isEmpty) &&
    Inox.Scoped.inScope (param_ids ps ++ as.map Prod.fst) b &&
    ((L.la.lookup c).isSome || (capsOf ps b).isEmpty) &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      (!R.extEq || Ts.all intOrBool && intOrBool U) &&
      (as.all (fun p => (L.ψ.lookup p.1).isNone) ||
        fcOk (ibCtx (param_ids ps) Ts ++ L.laCtx R as) b ||
        tcOkB R.funs R.ctors R.sorts (L.laCtx R as) ps b) &&
      lamBodyB R (L.laCtx R as) ps Ts b U
    | _ => false

theorem lcCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) :
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some .IntegerType ∧ L.pre c = none ∧
    (L.wkeys R).lookup c = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    L.lm.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], LaOk R r L p) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    (∀ x ∈ param_types ps, intOrBool x = true) ∧
    Inox.Scoped.inScope (param_ids ps ++ ((L.la.lookup c).getD []).map Prod.fst) b = true ∧
    (L.la.lookup c = none → capsOf ps b = []) ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      (!R.extEq || Ts.all intOrBool && intOrBool U) = true ∧
      (((∀ p ∈ (L.la.lookup c).getD [], L.ψ.lookup p.1 = none) ∨
        fcOk (ibCtx (param_ids ps) Ts ++ L.laCtx R ((L.la.lookup c).getD [])) b = true) ∨
        tcOkB R.funs R.ctors R.sorts (L.laCtx R ((L.la.lookup c).getD [])) ps b = true) ∧
      ∃ gt, instances_ok R.program gt gt = true ∧
        LamBody R.program (ibFuns R.program) gt (L.laCtx R ((L.la.lookup c).getD [])) ps Ts b U ∧
        lamTyped R (L.laCtx R ((L.la.lookup c).getD [])) ps b U gt = true := by
  simp only [lcCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hlm⟩, hfp⟩, h8⟩, h9⟩,
    hpi⟩, -⟩, hsc⟩, hcap⟩, hfT⟩, hty⟩ := hc
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7, hlm, hfp, fun p hp => ?_, h9, hpi, hsc,
    fun hn => by simpa [hn] using hcap, hfT, ?_⟩
  · revert hv
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | none => simp
    | some T => cases T <;> simp
  · exact laCheck_spec (h8 p hp)
  · split at hty
    · next Ts U hT =>
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨⟨hpe, hexc⟩, hS⟩, hib⟩ := hty
      refine ⟨Ts, U, hT, hpe, hexc, ?_, lamBodyB_spec hib⟩
      simp only [Bool.or_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hS
      exact hS
    · cases hty

/-- The closures of a lambda of parameters of integers and Booleans whose body is of `ibTy`, in
environments of `IBEnv` and `IBFEnv`, are of `IbFun`. -/
theorem ibFun_lam {O : Oracle} (hO : O.Sound) {P : Program} {Γ : List (Id × Ty)} {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {vs : List Binding} {F : List (Id × List Ty × Ty)}
    {gt : List Instance} {P' : Program} (hTW : O.TypingWF P')
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : LamBody P F gt Γ ps Ts b U)
    (hE : IBEnv Γ vs) (hF : ∀ qa, O.ConsistentC qa → IBFEnv O qa P Γ vs) (hC : IBCEnv Γ vs)
    (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) :
    IbFun O P (erase_all (param_types ps)) (baseTy U) (.ClosureV ps b (.Env [] vs)) :=
  ⟨⟨_, _, _, rfl⟩, by simp [ptypes, env_types, resolve_all_empty hO],
    fun xs hxs a ⟨_, ha⟩ => lamBody_result hO hTW hU hpi hpe hE hF hC hTs
      (have_types_of_ibv hO noEnv hxs) ha⟩

/-- With the link codes, closures of `IbFun` with the same values at arguments of their types
have one code at a type of their erasure. -/
theorem linkCd_ib {O : Oracle} (hO : O.Sound) {P : Program} {T : Ty} {As : List Ty} {U : Ty}
    (hT : erase T = .FunctionType As U) (hAs : ∀ A ∈ As, intOrBool A = true)
    (hU : intOrBool U = true) {v w : Value} (hv : IbFun O P As U v) (hw : IbFun O P As U w)
    (h : ∀ xs, List.Forall₂ IBV As xs → ∀ a,
      Inox.Bridge.Has O P v xs a ↔ Inox.Bridge.Has O P w xs a) :
    linkCd O P T v = linkCd O P T w := by
  unfold linkCd
  rw [hT]
  exact chainCodeT_eq ((csame_ib_iff hO hAs hU hv hw).2 h)

/-- The type of the result of a lambda of `ibTy` is erased to its integer or Boolean type. -/
theorem erase_of_ibTy {F : List (Id × List Ty × Ty)} {Γ : List (Id × Ty)} {b : Expr} {U : Ty}
    (h : ibTy Γ b F = some (baseTy U)) :
    erase U = baseTy U := by
  have hU := ibTy_ib h
  rw [erase_baseTy]
  revert hU
  cases baseTy U <;> simp [intOrBool, erase]

/-- The closures of a lambda of `lamCheck` have the code of its closure in the empty environment. -/
theorem lamClosed_code {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {h : Id}
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {F : List (Id × List Ty × Ty)}
    {gt : List Instance} (hTW : O.TypingWF R.program)
    (hpi : (param_types ps).all intOrBool = true) (_hcaps : capsOf ps b = [])
    (hsc : Inox.Scoped.inScope (param_ids ps) b = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hT0 : LamBody R.program F gt [] ps Ts b U)
    (hT : L.appTy R h = some (.FunctionType Ts U)) (vs : List Binding) :
    linkCd O R.program (L.dTy R h) (.ClosureV ps b (.Env [] [])) =
      linkCd O R.program (L.dTy R h) (.ClosureV ps b (.Env [] vs)) := by
  have hpi' : ∀ T ∈ param_types ps, intOrBool T = true := List.all_eq_true.mp hpi
  have hf : ∀ vs, IbFun O R.program (erase_all (param_types ps)) (baseTy U)
      (.ClosureV ps b (.Env [] vs)) := fun vs =>
    ibFun_lam hO hTW hpi' hpe hT0 (fun x T hx => by simp [ibVarTy] at hx)
      (fun _ _ => ibfEnv_of _ fun x T hx => by simp [ibVarTy] at hx) ibcEnv_nil
      (noFn_of_params hpi' hpe)
  have hs' : Inox.Scoped.inScope (param_ids ps ++ []) b = true := by
    rw [List.append_nil]; exact hsc
  refine linkCd_ib hO (by simp only [Link.dTy, hT, Option.getD_some, erase, ← hpe,
      hT0.erase]) (ib_erase_all _ hpi') hT0.ib (hf []) (hf vs) fun xs _ a => ?_
  exact ⟨fun ⟨n, h⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hs' (fun x hx => by cases hx) xs a).1 h⟩,
    fun ⟨n, h⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hs' (fun x hx => by cases hx) xs a).2 h⟩⟩

/-- `Link.appRefs` of the link of the input to the query, of the functions of the query: a
refinement of the applications of another function is of no term of the query. -/
def appRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List AppRef :=
  (L.appRefs R r).filter fun e => (sigsR r).any (·.name == e.g)

/-- A link that lowers function variables to closures (`Link.fnT`) assumes no refinements of the
results of calls, which the reading with the hints for function values doesn't allow (`NoApp`),
and none of the results of the applications of function values that the query has as codes
(`Link.appRefsC`) that are applications of a function of the query. The refinements of the
applications of the closures by the dispatchers (`Link.appRefsT`) hold in either reading. -/
def fnTCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.lm.all (lamCheck R L) && L.lc.all (lcCheck R r L)) && r.fns.ords.isEmpty &&
    (L.fnT.isEmpty && r.fns.apps.isEmpty ||
      ((L.appRefsC R r).filter fun e => (sigsR r).any (·.name == e.g)).isEmpty &&
        (L.resultRefs R r).isEmpty)

/-- The types of the graphs that the link applies typed function variables through (`fnT`): the
graph `h` gives values of type `B` when it is the graph of the applications of a function
variable whose lowered result type `resOk` takes to `B`. The typing of function values that the
link theorem picks (`mkTyping`) types the closures that call these graphs. -/
def linkHs (R : InputRead) (r : TermSteps) (L : Link) (_As : List Ty) (B : Ty) (h : Id) : Prop :=
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B = true



theorem withRefs_appRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).appRefs R r = L.appRefs R r := rfl

theorem withRefs_resultRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).resultRefs R r = L.resultRefs R r := rfl

/-- `Link.resultRefs` of the link of the input to the query. -/
def resultRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List ResultRef :=
  L.resultRefs R r


theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {b : Expr}, Interpretation.Interpretation f tps ps b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, h => by cases h
  | .Interpretation g us ps' b' :: is, f, tps, ps, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

theorem lookup_append_some {l l' : List (Id × Value)} {x : Id} {w : Value}
    (h : l.lookup x = some w) : (l ++ l').lookup x = some w := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simpa [List.lookup] using h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

theorem lookup_append_none {l l' : List (Id × Value)} {x : Id}
    (h : l.lookup x = none) : (l ++ l').lookup x = l'.lookup x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

/-- Integers of integer types are values of them, and related to themselves as values of their
kinds. -/
theorem ints_typed {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length →
      List.Forall₂ (fun x T => OfTy cs ss T x) as Ts ∧ VKs K C (Ts.map (paramKind τ fg cg)) as as
  | [], [], _, _, _ => ⟨.nil, trivial⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    obtain ⟨h1, h2⟩ := ints_typed (cs := cs) (ss := ss) (K := K) (C := C) (τ := τ)
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa using h)
    exact ⟨.cons (.int i) h1, .prim rfl, h2⟩

theorem hasVs_ints {D : List Data} : ∀ {as : List Value} {Ts : List Ty},
    List.Forall₂ (HasV D) as Ts → (∀ T ∈ Ts, T = .IntegerType) → ∀ a ∈ as, ∃ i, a = .IntV i
  | [], _, _, _, a, h => by cases h
  | a :: as, T :: Ts, .cons h hs, hT, a', ha' => by
    rcases List.mem_cons.mp ha' with rfl | ha'
    · rw [hT T List.mem_cons_self] at h
      exact hasV_int h
    · exact hasVs_ints hs (fun T h => hT T (List.mem_cons_of_mem _ h)) a' ha'

theorem any_has_closure_false : ∀ {vs : List Value}, (∀ x ∈ vs, has_closure x = false) →
    any_has_closure vs = false
  | [], _ => by simp [any_has_closure]
  | x :: xs, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨h x (by simp), any_has_closure_false fun y hy => h y (by simp [hy])⟩

/-- A value without function values in it, as `has_closure` tells. -/
theorem cloFree_has {v : Value} (h : CloFree v) : has_closure v = false := by
  induction h with
  | @prim w hp => cases w <;> simp_all [IsPrim, has_closure]
  | adt _ ih => simp only [has_closure]; exact any_has_closure_false ih
  | tuple _ ih => simp only [has_closure]; exact any_has_closure_false ih

/-- A value of a sort of `elemData` has no function values in it. -/
theorem elemData_noClo {L : Link} {R : InputRead} {s : Id} {v : Value}
    (hd : L.elemData R s = true) (hv : OfTy R.ctors R.sorts (.ADTType s []) v) :
    has_closure v = false := by
  obtain ⟨⟨hdk, hta⟩, -⟩ := elemData_spec hd
  simp only [Link.dataKind, Bool.and_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  refine cloFree_has (cloFree_plain hS hv ?_)
  simp [plainField, hsS, hta, Inox.Lowered.tysEqB, Inox.tysBeq]

theorem appFun_ty {O : Oracle} {R : InputRead} {D : List Data} {K : Id → Option Id}
    {C : Codes} {M : List (Ty × Id)} {τ τs : List (Id × Id)} {ds : Id → Bool} {Ts : List Ty}
    {U T' : Ty}
    (hM : dataMapOk R.ctors R.sorts K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy R.ctors R.sorts (.ADTType s []) x → has_closure x = false)
    (hU : resOk D M τ τs ds U T' = true) (vs : List Value) (v : Value)
    (h : appFun cd O R K C τ τs M fg cg Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, _, hr⟩ := hh.choose_spec
        exact resOk_lower hM hF hDs hNC hU hr
      · cases h
    · cases h
  · cases h

/-- The applications of function values of results of function values have integers, the
codes of the results. -/
theorem appFun_fn {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts Ts1 : List Ty} {U1 : Ty} (vs : List Value) (v : Value)
    (h : appFun cd O R K C τ τs μ fg cg Ts (.FunctionType Ts1 U1) vs = .Ok v) : ∃ i, v = .IntV i := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, _, hr⟩ := hh.choose_spec
        generalize hh.choose = w at hr ⊢
        cases hr
        simp [lowerR, lowerIn, wrapTy, lowerT]
      · cases h
    · cases h
  · cases h

/-- Where an application of function values of results of function values has a value, it is
that of the application of the value of the code to values related to the arguments. -/
theorem appFun_ok_fn {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts Ts1 : List Ty} {U1 : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun cd O R K C τ τs μ fg cg Ts (.FunctionType Ts1 U1) (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, -⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, args_ofTy h2, ⟨n, h3⟩, hS⟩
    · cases h
  · cases h

/-- Where an application of function values has a value, it is the lowering of that of the
application of a value of the code to values related to the arguments. -/
theorem appFun_ok {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, h4⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, args_ofTy h2, ⟨n, h3⟩, h4, hS⟩
    · cases h
  · cases h

/-- `appFun_ok`, with the arguments of the types of the parameters as `ArgOf` asks: function
values among them are of their types as Inox types them. -/
theorem appFun_okA {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') ∧
      List.Forall₂ (ArgOf O R) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      v = lowerR R.ctors R.sorts cd K τ τs μ U r ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, h4⟩ := hh.choose_spec
      simp only [Result.Ok.injEq] at h
      exact ⟨B, w, _, xs, hw, hbw, h1, h2, ⟨n, h3⟩, h4, h.symm, hS⟩
    · cases h
  · cases h

/-- `appFun` answers with the lowering of the value of an application whose function value has
the code `j` and whose arguments are related to `xs'`, where all such applications that have
values have values lowered alike: for codes by classes, values of one class at `U`. -/
theorem appFun_appL {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : C j = some B) (hbw : B w)
    (hdet : ∀ w0 xs0 n0 r0, B w0 →
      (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs0 xs'') →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 →
        lowerR R.ctors R.sorts cd K τ τs μ U r0 = lowerR R.ctors R.sorts cd K τ τs μ U r)
    (hvr : VKs K C (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) := by
  have h : ∃ r, ∃ xs, (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs xs'') ∧
      List.Forall₂ (ArgOf O R) xs Ts ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧
      (∃ w n, B w ∧ apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r :=
    ⟨r, xs, ⟨xs', sameEls_refl xs', hvr⟩, hxs, hxsS, ⟨w, n, hbw, ha⟩, hr⟩
  simp only [appFun, hw]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, -, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  rw [hdet w0 xs0 m _ hb0 hvr0 (args_ofTy hxs0) hm]

/-- `appFun` answers with the lowering of the value of an application whose function value has
the code `j` and whose arguments are related to `xs'`, where all such applications that have
values have the same one. -/
theorem appFun_app' {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : C j = some B) (hbw : B w)
    (hdet : ∀ w0 xs0 n0 r0, B w0 →
      (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K C (Ts.map (paramKind τ fg cg)) xs0 xs'') →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_appL hw hbw (fun w0 xs0 n0 r0 hb hv hx hm => by rw [hdet w0 xs0 n0 r0 hb hv hx hm])
    hvr hxs hxsS ha hr

theorem appFun_app {O : Oracle} (_hO : O.Sound) {R : InputRead}
    {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : C j = some B) (hbw : B w)
    (hTs : ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ x ∈ xs, CloFree x)
    (hmA : ∀ T ∈ Ts, mapArg T = false)
    (hdet : ∀ w0 n0 r0, B w0 → apply O R.program true n0 w0 xs = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_app' hw hbw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    have := vks_unique_tys hK hxs0 (args_ofTy hxs) (hTs _ hxs0)
      (vks_of_sat hmA (fun x hx => notColl_of_cloFree (hTs _ hxs0 x hx)) hvr0) hvr
    subst this
    exact hdet w0 n0 r0 hb0 hm) hvr hxs hxsS ha hr

theorem codes_some {cd : Ty → Value → Int} {j : Int} {B : Value → Prop} (h : codesT cd j = some B)
    {u : Value} (hu : B u) : ∃ T, cd T u = j := by
  unfold codesT at h
  split at h
  · cases h; exact hu
  · cases h

/-- A closure that `VR` relates to an integer is of the code of the integer. -/
theorem vr_closure_code {K : Id → Option Id} {cd : Ty → Value → Int} {ps : List Param} {b : Expr}
    {e : Env} {j : Int} (h : VR K (codesT cd) (.ClosureV ps b e) (.IntV j)) :
    ∃ T, cd T (.ClosureV ps b e) = j := by
  cases h with
  | code hj hb => exact codes_some hj hb

theorem mkClo_inj {h : Id} {ps ps' : List Param} {j j' : Int} (he : mkClo h ps j = mkClo h ps' j') :
    j = j' := by
  simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq, List.cons.injEq,
    Expr.IntegerLiteral.injEq] at he
  exact he.2.1.2.2.1

/-- Values of the types `Ts`, related by their kinds to the same values, are of one class where
closures of the same code are: closure-free values of types other than those of function values
are the same, and function values are closures of the same code. -/
theorem sames_of_vks {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {cd : Ty → Value → Int} (hSm : ∀ T T' u w, cd T u = cd T' w → Inox.Classes.Same u w)
    {cs : List Constructor} {ss : List ADTSort} {τ : List (Id × Id)} {fg cg : List (Ty × Id)} :
    ∀ {Ts : List Ty} {vs us vs' : List Value},
      List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts →
      (∀ T ∈ Ts, (∃ As B, T = .FunctionType As B) ∨ ∀ x, OfTy cs ss T x → CloFree x) →
      VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) vs vs' →
      VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) us vs' → Inox.Classes.Sames vs us
  | _, _, _, _, .nil, .nil, _, _, _ => Inox.Classes.Sames.nil
  | T :: Ts, v :: vs, u :: us, vs', .cons h hr, .cons h' hr', hT, h1, h2 => by
    cases vs' with
    | nil => simp [VKs] at h1
    | cons v' vs' =>
      simp only [List.map_cons, VKs] at h1 h2
      refine Inox.Classes.Sames.cons ?_
        (sames_of_vks hK hSm hr hr' (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h1.2 h2.2)
      rcases hT T List.mem_cons_self with ⟨As, B, rfl⟩ | hcf
      · cases h with
        | @fn _ _ ps b e =>
        cases h' with
        | @fn _ _ ps' b' e' =>
        have a := h1.1
        have c := h2.1
        simp only [paramKind] at a c
        split at a
        · next g hg =>
          rw [hg] at c
          obtain ⟨j, qs, hv, rfl, -⟩ := a
          obtain ⟨j', qs', hu, he, -⟩ := c
          cases mkClo_inj he
          obtain ⟨T1, h1⟩ := vr_closure_code hv
          obtain ⟨T2, h2⟩ := vr_closure_code hu
          exact hSm _ _ _ _ (h1.trans h2.symm)
        · next hg =>
          rw [hg] at c
          have hvr : ∀ {k : LK}, (k = .any ∨ ∃ h, k = .code h) → ∀ {x x' : Value},
              VK K (codesT cd) k x x' → VR K (codesT cd) x x' := by
            rintro k (rfl | ⟨h, rfl⟩) x x' hk <;> exact hk
          have hk : (match fnTyGraph cg (Ty.FunctionType As B) with
              | some h => LK.code h
              | none => LK.any) = .any ∨ ∃ h, (match fnTyGraph cg (Ty.FunctionType As B) with
              | some h => LK.code h
              | none => LK.any) = .code h := by
            split
            · exact .inr ⟨_, rfl⟩
            · exact .inl rfl
          simp only [paramKind0, wrapTy, fieldKindOfTy] at a c
          have a' := hvr hk a
          have c' := hvr hk c
          cases a' with
          | prim hp => simp [IsPrim] at hp
          | code hj hb =>
          cases c' with
          | code hj' hb' =>
            obtain ⟨T1, h1⟩ := codes_some hj hb
            obtain ⟨T2, h2⟩ := codes_some hj' hb'
            exact hSm _ _ _ _ (h1.trans h2.symm)
      · have := vks_unique_tys hK (Ts := [T]) (vs := [v]) (us := [u]) (vs' := [v'])
          (.cons h .nil) (.cons h' .nil) (fun x hx => by simp at hx; subst hx; exact hcf _ h)
          (by simpa [VKs] using h1.1) (by simpa [VKs] using h2.1)
        cases this
        exact Inox.Classes.Same.refl _

theorem codesAt_some {CT : DCodes} {h : Id} {C : Codes} {j : Int} {B : Value → Prop}
    (hj : codesAt CT h C j = some B) : (CT.plain = true ∨ CT.ct h j = true) ∧ C j = some B := by
  unfold codesAt at hj
  split at hj
  · next hc => simp only [Bool.or_eq_true] at hc; exact ⟨hc, hj⟩
  · cases hj

open Classical in
theorem linkCT_ct_inv {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id} {j : Int}
    (hj : (linkCT cd R L).ct h j = true) : ∃ T v, erase T = erase (L.dTy R h) ∧ cd T v = j := by
  simpa [linkCT] using hj

/-- A function value at a kind of a dispatcher `h`, related at the link codes to a lowered value
that another function value is related to by the default codes: the two are of one class at the
erased type of `h`, with codes by classes, where the first is related to itself there. -/
theorem csame_of_vk {K : Id → Option Id} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    {O : Oracle} (hC : ClassCodes O R.program cd) {k : LK} {h : Id}
    (hk : k = .code h ∨ ∃ n, k = .fn h n) {u w u' : Value}
    (hu : VK K (codesT cd) k u u' (linkCT cd R L)) (hw : VK K (codesT cd) k w u')
    (hcu : ∃ ps b e, u = .ClosureV ps b e) (hcw : ∃ ps b e, w = .ClosureV ps b e)
    (hself : TR O R.program (erase (L.dTy R h)) u u) :
    CSame O R.program (erase (L.dTy R h)) u w := by
  obtain ⟨ps, b, e, rfl⟩ := hcu
  obtain ⟨qs, c, f, rfl⟩ := hcw
  -- the code of each, and the class the link codes give the code of the first
  obtain ⟨j, Tu, Tw, hju, hjw, hct⟩ : ∃ j Tu Tw, cd Tu (.ClosureV ps b e) = j ∧
      cd Tw (.ClosureV qs c f) = j ∧ (linkCT cd R L).ct h j = true := by
    rcases hk with rfl | ⟨n, rfl⟩
    · obtain ⟨j, B, rfl, hj, hb⟩ := vk_code_clo hu
      obtain ⟨hp, hj⟩ := codesAt_some hj
      obtain ⟨Tu, hu⟩ := codes_some hj hb
      obtain ⟨Tw, hw⟩ := vr_closure_code (vk_code.mp hw).1
      exact ⟨j, Tu, Tw, hu, hw, hp.resolve_left (by simp [linkCT])⟩
    · obtain ⟨j, ps', hv, rfl, -⟩ := hu
      obtain ⟨j', qs', hv', he, -⟩ := hw
      cases mkClo_inj he
      cases hv with
      | code hj hb =>
      obtain ⟨hp, hj⟩ := codesAt_some hj
      obtain ⟨Tu, hu⟩ := codes_some hj hb
      cases hv' with
      | code hj' hb' =>
      obtain ⟨-, hj'⟩ := codesAt_some hj'
      obtain ⟨Tw, hw⟩ := codes_some hj' hb'
      exact ⟨_, Tu, Tw, hu, hw, hp.resolve_left (by simp [linkCT])⟩
  obtain ⟨T, v, hT, hv⟩ := linkCT_ct_inv hct
  have h := classCodes_join hC (T := T) (hju.trans hv.symm) (hjw.trans hv.symm) (hT ▸ hself)
  exact hT ▸ h

/-- `appFun_app` where the function values of the code `j` are of one class with the closures of
its code, and arguments of function types are closures of their codes: the results of
applications of closures of one class to arguments of one class are of one class, so a result
that holds no other value is that of any of them. -/
theorem appFun_app_same {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {cd : Ty → Value → Int} (hSm : ∀ T T' u w, cd T u = cd T' w → Inox.Classes.Same u w)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : codesT cd j = some B)
    (hbw : B w)
    (hTs : ∀ T ∈ Ts, (∃ As B, T = .FunctionType As B) ∨
      ∀ x, OfTy R.ctors R.sorts T x → CloFree x) (hmA : ∀ T ∈ Ts, mapArg T = false)
    (hvr : VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hsc : Inox.Equivalent.scalar r = true) :
    appFun cd O R K (codesT cd) τ τs μ fg cg Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_app' hw hbw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    have hnc0 : ∀ x ∈ xs0, NotColl x := by
      have go : ∀ {us : List Value} {Us : List Ty},
          List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) us Us →
          (∀ T ∈ Us, (∃ As B, T = .FunctionType As B) ∨
            ∀ x, OfTy R.ctors R.sorts T x → CloFree x) →
          ∀ x ∈ us, NotColl x := by
        intro us Us hu hU x hx
        induction hu with
        | nil => cases hx
        | cons h _ ih =>
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases hU _ List.mem_cons_self with ⟨As, B, rfl⟩ | hcf
            · cases h; trivial
            · exact notColl_of_cloFree (hcf _ h)
          · exact ih (fun T hT => hU T (List.mem_cons_of_mem _ hT)) hx
      exact go hxs0 hTs
    have hS := sames_of_vks hK hSm hxs0 (args_ofTy hxs) hTs (vks_of_sat hmA hnc0 hvr0) hvr
    have hw0 : Inox.Classes.Same w0 w := by
      obtain ⟨T1, h1⟩ := codes_some hw hb0
      obtain ⟨T2, h2⟩ := codes_some hw hbw
      exact hSm _ _ _ _ (h1.trans h2.symm)
    obtain ⟨r1, h1, hs1⟩ := (Inox.Classes.apply_same (P := R.program) hR n0 hw0 hS).rr.ok hm
    have := Inox.Bridge.apply_ok_unique hO h1 ha
    subst this
    exact Inox.Classes.Same.scalar (.symm hs1) hsc) hvr hxs hxsS ha hr

/-- `appFun` answers by classes: with codes of classes (`ClassCodes`), a function value related to
itself at its erased type whose code is taken at a type of that erasure, and arguments in the
classes of those of every application that the code and the lowered arguments stand for, an
application with a result without function values is answered with the lowering of its result. -/
theorem appFun_app_class {O : Oracle} (hO : O.Sound) {R : InputRead} {K : Id → Option Id}
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : codesT cd j = some B)
    (hbw : B w) (hjT : ∃ T0, erase T0 = erase (.FunctionType Ts U) ∧ cd T0 w = j)
    (hwS : TR O R.program (erase (.FunctionType Ts U)) w w)
    (hargs : ∀ xs0, (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧
        VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs0 xs'') →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs0 Ts →
      RelTs (CSame O R.program) (erase_all Ts) xs0 xs)
    (hvr : VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hcf : CloFree r) :
    appFun cd O R K (codesT cd) τ τs μ fg cg Ts U (.IntV j :: xs') =
      .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_app' hw hbw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    obtain ⟨T1, h1⟩ := codes_some hw hb0
    obtain ⟨T0, hT0, h0⟩ := hjT
    obtain ⟨he, hc⟩ := hC (h1.trans h0.symm)
    have hfs : CSame O R.program (erase (.FunctionType Ts U)) w0 w := by
      rcases hc with rfl | h
      · exact .step ⟨hwS, hwS, hwS, hwS⟩
      · rwa [he, hT0] at h
    simp only [erase] at hfs
    obtain ⟨m, b, hb, hab⟩ := csame_apply hO hfs (hargs xs0 hvr0 hxs0) hm
    have := Inox.Bridge.apply_ok_unique hO hb ha
    subst this
    exact ((csame_cloFree_eq hab).2 ((csame_cloFree_eq hab).1.mpr hcf))) hvr hxs hxsS ha hr

/-- An admissible value is related to itself at its erased type. -/
theorem tr_self_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program} {t : Ty} {v : Value}
    (h : admissible O P t v = true) : TR O P (erase t) v v := by
  obtain ⟨_, _, hv⟩ := tcv_of_admissible hO h
  exact tcv_tr hv

/-- A function value of the input is related to itself at its erased type. -/
theorem tr_self_of_funPlain {O : Oracle} (hO : O.SoundRest) {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : TR O R.program (erase T) v v :=
  tr_self_of_admissible hO h.1

/-- Arguments of the types `Ts`, at the link codes, and other values of those types related by
their kinds to the same lowered values with the default codes, are of one class at the erased
types, where each argument is related to itself: function values of a type with a dispatcher whose
type has the same erasure are of one class by their codes (`csame_of_vk`), and closure-free values
are the same. -/
theorem csames_of_vks {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {cd : Ty → Value → Int} {R : InputRead} {L : Link} {O : Oracle}
    (hC : ClassCodes O R.program cd) {τ : List (Id × Id)} {fg cg : List (Ty × Id)} :
    ∀ {Ts : List Ty} {xs xs0 xs' : List Value},
      List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) xs Ts →
      List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) xs0 Ts →
      (∀ T ∈ Ts, (∃ As B h, T = .FunctionType As B ∧
          (paramKind τ fg cg T = .code h ∨ ∃ n, paramKind τ fg cg T = .fn h n) ∧
          erase (L.dTy R h) = erase T) ∨ setArg T = true ∨
        ∀ x, OfTy R.ctors R.sorts T x → CloFree x) →
      List.Forall₂ (fun v T => TR O R.program (erase T) v v) xs Ts →
      VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs xs' (linkCT cd R L) →
      (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧ VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs0 xs'') →
      RelTs (CSame O R.program) (erase_all Ts) xs0 xs
  | _, _, _, _, .nil, .nil, _, _, _, _ => trivial
  | T :: Ts, x :: xs, x0 :: xs0, xs', .cons h hr, .cons h0 hr0, hT, .cons hs hsr, h1,
      ⟨xs'', hse, h2⟩ => by
    cases hse with
    | nil => simp [VKs] at h1
    | @cons v'' v' xs'' xs' hse1 hse =>
      simp only [List.map_cons, VKs] at h1 h2
      simp only [erase_all, RelTs]
      refine ⟨?_, csames_of_vks hK hC hr hr0 (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hsr
        h1.2 ⟨xs'', hse, h2.2⟩⟩
      by_cases hm : mapArg T = true
      · cases T with
        | MapType A B => exact csame_mapArg (P := R.program) hm h h0 h1.1 h2.1 hse1
        | _ => simp [mapArg] at hm
      have hm : mapArg T = false := by simpa using hm
      rcases hT T List.mem_cons_self with ⟨As, B, g, rfl, hk, hdT⟩ | hE | hcf
      · cases h with
        | @fn _ _ ps b e =>
        cases h0 with
        | @fn _ _ ps' b' e' =>
        have h2' := vk_sameEl (x := .ClosureV ps' b' e') (argKind_paramKind τ fg cg _ hm)
          (fun _ => trivial) h2.1 hse1
        have := csame_of_vk hC hk h1.1 h2' ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ (by rw [hdT]; exact hs)
        rw [hdT] at this
        exact .symm this
      · cases T with
        | SetType E =>
          have h2' := vk_sameEl (argKind_paramKind τ fg cg _ hm) (fun hnm => by
            obtain ⟨p, hp⟩ := setArg_kind (τ := τ) (fg := fg) (cg := cg) hE
            exact absurd hp (hnm (.prim p))) h2.1 hse1
          exact csame_setArg (P := R.program) hE h h0 h1.1 h2'
        | _ => simp_all [setArg]
      · have h2' := vk_sameEl (argKind_paramKind τ fg cg T hm)
          (fun _ => notColl_of_cloFree (hcf _ h0)) h2.1 hse1
        have := vks_unique_tys hK (Ts := [T]) (vs := [x]) (us := [x0]) (vs' := [v'])
          (.cons h .nil) (.cons h0 .nil) (fun y hy => by simp at hy; subst hy; exact hcf _ h)
          (by simpa [VKs] using vk_all h1.1) (by simpa [VKs] using h2')
        cases this
        exact .step ⟨hs, hs, hs, hs⟩

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    (hF : FoData D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (plainData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : ∀ T ∈ Ts', qArg SD T = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hr : resOk D L.μ L.τ L.τs (L.elemData R) U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType) :
    GraphTy (appGraph cd O R L C D) D s := by
  refine ⟨appFun cd O R (L.sig R).ctors C L.τ L.τs L.μ L.fg (L.cg R) Ts U, by simp only [appGraph, hT],
    fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr⟩
    · exact appFun_ty hM hF (fun s hs => (elemData_spec hs).2.2) (fun s hs x hx => elemData_noClo hs hx)
        hr vs v hv
    · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
      rw [hsr]; simp [HasV]
  · intro vs' v' hvs' he hv'
    rw [hp] at hvs hvs'
    have := trVs_sameEl hD hSD vs vs' (.IntegerType :: Ts') (fun T hT' => by
      rcases List.mem_cons.mp hT' with rfl | h
      · rfl
      · exact hTs' T h) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
    rw [← appFun_congr_el' this, hv] at hv'
    cases hv'
    rfl

/-- `appFun_app_class` for results without collections outside closures: with codes at erased
types that give the function values of one class one code, results of one class are lowered
alike (`lowerR_csame`), function values in their fields included. -/
theorem appFun_app_classN {O : Oracle} (hO : O.Sound) {R : InputRead} {K : Id → Option Id}
    {c : Ty → Value → Int} (hcd : cd = fun T => c (erase T)) (hC : ClassCodes O R.program cd)
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O R.program (.FunctionType Ts U) a b →
        c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : codesT cd j = some B)
    (hbw : B w) (hjT : ∃ T0, erase T0 = erase (.FunctionType Ts U) ∧ cd T0 w = j)
    (hwS : TR O R.program (erase (.FunctionType Ts U)) w w)
    (hargs : ∀ xs0, (∃ xs'', List.Forall₂ SameEl xs'' xs' ∧
        VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs0 xs'') →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs0 Ts →
      RelTs (CSame O R.program) (erase_all Ts) xs0 xs)
    (hvr : VKs K (codesT cd) (Ts.map (paramKind τ fg cg)) xs xs')
    (hxs : List.Forall₂ (ArgOf O R) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hN : NoCollR U r) :
    appFun cd O R K (codesT cd) τ τs μ fg cg Ts U (.IntV j :: xs') =
      .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_appL hw hbw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    obtain ⟨T1, h1⟩ := codes_some hw hb0
    obtain ⟨T0, hT0, h0⟩ := hjT
    obtain ⟨he, hc⟩ := hC (h1.trans h0.symm)
    have hfs : CSame O R.program (erase (.FunctionType Ts U)) w0 w := by
      rcases hc with rfl | h
      · exact .step ⟨hwS, hwS, hwS, hwS⟩
      · rwa [he, hT0] at h
    simp only [erase] at hfs
    obtain ⟨m, b, hb, hab⟩ := csame_apply hO hfs (hargs xs0 hvr0 hxs0) hm
    have := Inox.Bridge.apply_ok_unique hO hb ha
    subst this hcd
    exact lowerR_csame (P := R.program) hF hab hN) hvr hxs hxsS ha hr

/-- With codes of classes, a value of the code of a function value `w` made at a type of the
erasure of `T`, where `w` is related to itself, is of the class of `w` there. -/
theorem csame_of_codesT {O : Oracle} {P : Program} (hC : ClassCodes O P cd) {j : Int}
    {B : Value → Prop} {w w0 : Value} (hw : codesT cd j = some B) {T : Ty}
    (hjT : ∃ T0, erase T0 = erase T ∧ cd T0 w = j) (hwS : TR O P (erase T) w w) (hb0 : B w0) :
    CSame O P (erase T) w0 w := by
  obtain ⟨T1, h1⟩ := codes_some hw hb0
  obtain ⟨T0, hT0, h0⟩ := hjT
  obtain ⟨he, hc⟩ := hC (h1.trans h0.symm)
  rcases hc with rfl | h
  · exact .step ⟨hwS, hwS, hwS, hwS⟩
  · rwa [he, hT0] at h

/-- With codes of classes, the applications of the values of the code of `w` to arguments
related to themselves have results of the class of the result of `w`; where it holds no function
values, they are that result. -/
theorem class_app {O : Oracle} (hO : O.Sound) {P : Program} (hC : ClassCodes O P cd) {j : Int}
    {B : Value → Prop} {w : Value} (hw : codesT cd j = some B) {Ts : List Ty} {U : Ty}
    (hjT : ∃ T0, erase T0 = erase (.FunctionType Ts U) ∧ cd T0 w = j)
    (hwS : TR O P (erase (.FunctionType Ts U)) w w) {xs : List Value}
    (hxs : TRL O P (erase_all Ts) xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) {w0 : Value} (hb0 : B w0) :
    (∃ m r0, apply O P true m w0 xs = .Ok r0 ∧ CSame O P (erase U) r0 r) ∧
      (∀ m r0, apply O P true m w0 xs = .Ok r0 → CSame O P (erase U) r0 r) := by
  have hfs := csame_of_codesT hC hw hjT hwS hb0
  simp only [erase] at hfs
  have h := csame_apply_fun hO hxs hfs
  refine ⟨?_, fun m r0 hm => ?_⟩
  · obtain ⟨m, r0, hm, hab⟩ := h.2 n r ha
    exact ⟨m, r0, hm, hab⟩
  · obtain ⟨m', b, hb, hab⟩ := h.1 m r0 hm
    rw [Inox.Bridge.apply_ok_unique hO hb ha] at hab
    exact hab

/-- Closures of the arguments `Ts` that are integers and Booleans after erasure are such
integers and Booleans at the erased types. -/
theorem ibv_erase_of_ofTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ erase_all Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → List.Forall₂ IBV (erase_all Ts) xs
  | _, _, _, .nil => by simp only [erase_all]; exact .nil
  | x :: xs, T :: Ts, hA, .cons h1 h2 => by
    simp only [erase_all] at hA ⊢
    have hT := hA _ List.mem_cons_self
    refine .cons ?_ (ibv_erase_of_ofTy (fun U hU => hA U (List.mem_cons_of_mem _ hU)) h2)
    have := ibv_of_ofTy h1 (by rw [baseTy_of_erase hT]; exact hT)
    rwa [baseTy_of_erase hT] at this

/-- Members of a class at the integer or the Boolean type are the same. -/
theorem csame_ib_eq {O : Oracle} {P : Program} {U : Ty} (hU : intOrBool U = true) {a b : Value}
    (h : CSame O P U a b) : a = b := by
  have hU' : U = .IntegerType ∨ U = .BooleanType ∨ U = .UnitType := by
    cases U <;> simp_all [intOrBool]
  induction h with
  | step h => exact (tr_scalar h.1 hU').1.symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- With codes of classes, a value of the code of `v` at a type erased to results of integers or
Booleans has the applications of `v` on arguments related to themselves. -/
theorem app_of_codeC {O : Oracle} (hO : O.Sound) {P : Program} (hC : ClassCodes O P cd)
    {T : Ty} {v w : Value} (hw : ∃ T', cd T' w = cd T v) {As : List Ty} {U : Ty}
    (hT : erase T = .FunctionType As U) (hU : intOrBool U = true) {xs : List Value}
    (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n', apply O P true n' v xs = .Ok r := by
  obtain ⟨T', h⟩ := hw
  obtain ⟨he, hc⟩ := hC h
  rcases hc with rfl | hc
  · exact ⟨n, ha⟩
  · rw [he, hT] at hc
    obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hxs hc).1 n r ha
    rw [← csame_ib_eq hU hab] at hb
    exact ⟨m, hb⟩

/-- With codes of classes, a value of the code of `v` at a type erased to a function type has
applications of `v` on arguments related to themselves. -/
theorem app_of_codeCS {O : Oracle} (hO : O.Sound) {P : Program} (hC : ClassCodes O P cd)
    {T : Ty} {v w : Value} (hw : ∃ T', cd T' w = cd T v) {As : List Ty} {U : Ty}
    (hT : erase T = .FunctionType As U) {xs : List Value}
    (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n' r', apply O P true n' v xs = .Ok r' := by
  obtain ⟨T', h⟩ := hw
  obtain ⟨he, hc⟩ := hC h
  rcases hc with rfl | hc
  · exact ⟨n, r, ha⟩
  · rw [he, hT] at hc
    obtain ⟨m, b, hb, -⟩ := (csame_apply_fun hO hxs hc).1 n r ha
    exact ⟨m, b, hb⟩

/-- With codes of classes, the values of a code made at a type erased to results of integers or
Booleans have the same results on arguments related to themselves. -/
theorem det_codesC {O : Oracle} (hO : O.Sound) {P : Program} (hC : ClassCodes O P cd) {j : Int}
    {B : Value → Prop} {w : Value} (hj : codesT cd j = some B) {As : List Ty} {U : Ty}
    (hjT : ∃ T, erase T = .FunctionType As U ∧ cd T w = j) (hU : intOrBool U = true)
    {xs : List Value} (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) :
    ∀ w0 n0 r0, B w0 → apply O P true n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 hb0 h0
  obtain ⟨T1, h1⟩ := codes_some hj hb0
  obtain ⟨T, hT, hw⟩ := hjT
  obtain ⟨he, hc⟩ := hC (h1.trans hw.symm)
  rcases hc with rfl | hc
  · exact Inox.Bridge.apply_ok_unique hO h0 ha
  · rw [he, hT] at hc
    obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hxs hc).1 n0 r0 h0
    rw [Inox.Bridge.apply_ok_unique hO hb ha] at hab
    exact csame_ib_eq hU hab

/-- Lists related to themselves are of one class position by position. -/
theorem relTs_of_trl {O : Oracle} {P : Program} :
    ∀ {Ts : List Ty} {xs : List Value}, TRL O P Ts xs xs → RelTs (CSame O P) Ts xs xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨.step ⟨h, h, h, h⟩, relTs_of_trl t⟩

/-- Values related to themselves at the erasures of their types, as a list. -/
theorem trl_of_forall2 {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun x T => TR O P (erase T) x x) xs Ts → TRL O P (erase_all Ts) xs xs
  | _, _, .nil => by simp only [erase_all]; exact .nil
  | _, _, .cons h t => by simp only [erase_all]; exact .cons h (trl_of_forall2 t)

/-- Integers and Booleans are related to themselves at their types. -/
theorem trs_self_ib {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, intOrBool T = true) → List.Forall₂ IBV Ts xs →
      List.Forall₂ (fun x T => TR O P (erase T) x x) xs Ts
  | _, _, _, .nil => .nil
  | T :: _, _, hT, .cons h t => by
    have hT0 := hT T List.mem_cons_self
    have hTe : erase T = T := by revert hT0; cases T <;> simp [intOrBool, erase]
    exact .cons (by rw [hTe]; exact .base (ibv_baseV h))
      (trs_self_ib (fun U hU => hT U (List.mem_cons_of_mem _ hU)) t)

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, hnd, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hnd.1 b hb')
    · exact absurd he (hnd.1 a ha')
    · exact eq_of_nodup_map hnd.2 ha' hb' he

/-- The parameters of a function variable: of `ArgL`, or, where the results are not codes, of `ArgL` or `fnArg` (of typed function values
or of codes). -/
def ArgsL (L : Link) (R : InputRead) (g : Id) (Ts : List Ty) : Prop :=
  (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T) ∨
    ((∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg L.fg T = true ∨
      fnArg (L.cg R) T = true) ∧
      L.resCode g = none)

theorem argsL_of {L : Link} {R : InputRead} {g : Id} {Ts : List Ty}
    (h : (Ts.all (argL (L.plainSorts R) (L.instTargs R) L.τ) ||
      Ts.all (fun T => argL (L.plainSorts R) (L.instTargs R) L.τ T || fnArg L.fg T) &&
        (L.resCode g).isNone) = true) : ArgsL L R g Ts := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨h, hu⟩
  · exact .inl fun T hT => argL_spec (h T hT)
  · exact .inr ⟨fun T hT => (h T hT).imp argL_spec .inl, Option.isNone_iff_eq_none.mp hu⟩

theorem argsL_of_code {L : Link} {R : InputRead} {g : Id} {Ts : List Ty}
    (h : (Ts.all (argL (L.plainSorts R) (L.instTargs R) L.τ) ||
      Ts.all (fun T => argL (L.plainSorts R) (L.instTargs R) L.τ T || fnArg (L.cg R) T) &&
        (L.resCode g).isNone) = true) : ArgsL L R g Ts := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨h, hu⟩
  · exact .inl fun T hT => argL_spec (h T hT)
  · exact .inr ⟨fun T hT => (h T hT).imp argL_spec .inr, Option.isNone_iff_eq_none.mp hu⟩

/-- What `appCheck` checks. -/
theorem appCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheck R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      ArgsL L R g Ts ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ((∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType) ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (plainDatas (dataOf r)) T = true) ∨
        (∀ s ∈ freeSigs r, s.name ≠ g) ∧ L.resCode g = none ∧
          resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U U = true) := by
  unfold appCheck at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [isFunTy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hf
      obtain ⟨hS, hTs, hSD, hm⟩ : _ ∧ _ ∧ _ ∧ _ := by
        simp only [Bool.and_eq_true] at hm
        exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      refine ⟨Ts, U, hx, hg, hS, argsL_of_code hTs,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hSD, ?_⟩
      rcases hm with ⟨s, hs', ⟨hn, hr⟩, hp⟩ | ⟨⟨hno, hrc⟩, hUU⟩
      · split at hp
        · next Ts' hps =>
          exact .inl ⟨s, hs', hn, fun h0 => by simpa [h0] using hr,
            fun g0 h0 => by revert hr; rw [h0]; cases s.ret <;> simp,
            Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
        · cases hp
      · simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hno
        exact .inr ⟨hno, Option.isNone_iff_eq_none.mp hrc, hUU⟩
    | _ => simp [isFunTy] at hf
  · cases h


/-- What `appCheckT` checks. -/
theorem appCheckT_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckT R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      ArgsL L R g Ts ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      (∀ s ∈ sigsR r, s.name ≠ g) ∧ L.resCode g = none ∧ L.fnT.lookup g = some Ts.length ∧
      ∃ s ∈ freeSigs r, s.app = true ∧ resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true ∧ ∃ As,
        s.params.map Prod.snd = .FunctionType As s.ret :: As ∧ As.length = Ts.length ∧
          ∀ T ∈ As, plainQField (plainDatas (dataOf r)) T = true ∨
            ∃ As' B', T = .FunctionType As' B' := by
  unfold appCheckT at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
        ne_eq, Option.isNone_iff_eq_none] at hm
      obtain ⟨⟨⟨⟨⟨⟨hS, hTs⟩, hSD⟩, hsR⟩, hrc⟩, hfn⟩, s, hs', ⟨hsa, hr⟩, hp⟩ := hm
      split at hp
      · next As B As' hps =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
        obtain ⟨⟨⟨hAs, hB⟩, hlen⟩, hpl⟩ := hp
        cases tysEqB_eq hAs
        cases Inox.Lowered.tyEq_eq _ _ _ hB
        refine ⟨Ts, U, hx, hg, by simpa using hS, argsL_of hTs,
          fun e he' => hs _ (List.mem_map_of_mem he'), hφ, by simpa using hSD, hsR, hrc, hfn,
          s, hs', hsa, hr, As, hps, by simpa using hlen, fun T hT => ?_⟩
        have := hpl T hT
        simp only [Bool.or_eq_true] at this
        rcases this with h | h
        · exact .inl h
        · right; revert h; cases T <;> simp
      · cases hp
    | _ => simp [isFunTy] at hf
  · cases h

/-- What `appCheckL` checks of every link: what `appCheck` and `appCheckT` both check. -/
theorem appCheckL_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      ArgsL L R g Ts ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      (L.resCode g = none → ∃ T', resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U T' = true) := by
  unfold appCheckL at h
  split at h
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, -, -, -, s, -, -, hr, -⟩ := appCheckT_spec h
    exact ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, fun _ => ⟨_, hr⟩⟩
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, hs⟩ := appCheck_spec h
    refine ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, fun h0 => ?_⟩
    rcases hs with ⟨s, -, -, hr, -⟩ | ⟨-, -, hUU⟩
    · exact ⟨_, hr h0⟩
    · exact ⟨_, hUU⟩

/-- `appCheckL` where the results are codes is `appCheck`. -/
theorem appCheckL_res {R : InputRead} {r : TermSteps} {L : Link} {x g g0 : Id}
    (h : appCheckL R r L x g = true) (hrc : L.resCode g = some g0) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hrc', -⟩ := appCheckT_spec h
    rw [hrc] at hrc'; cases hrc'
  · exact h

/-- `appCheckL` of a function of the query is `appCheck`. -/
theorem appCheckL_plain {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) {s : Sig} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, hsR, -⟩ := appCheckT_spec h
    exact absurd hn (hsR s (List.mem_append_right _ hs))
  · exact h

/-- What `appCheckL` checks where `fnT` doesn't have `g`. -/
theorem appCheckL_code {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) (hn : L.fnT.lookup g = none) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  simpa [hn] using h

/-- What `rappCheck` checks. -/
theorem rappCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : ∃ Ts0 Ts U,
      L.xTy R x = some (.FunctionType Ts0 (.FunctionType Ts U)) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ T ∈ Ts0, argFnOk R.ctors R.sorts T = true) ∧
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg (L.cg R) T = true) ∧
      recOk R.ctors R.sorts (.FunctionType Ts U) = true ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ p ∈ L.ψ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (plainDatas (dataOf r)) T = true := by
  unfold rappCheck at h
  split at h
  · next Ts0 Ts U T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, he⟩, hs⟩, hφ⟩, hψ⟩, ⟨hS, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := h
    replace hc1 := fun T hT => (hc1 T hT).imp argL_spec id
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    split at hp
    · next Ts' hps =>
      exact ⟨Ts0, Ts, U, hx, hg, hc0, hc1, hc2, List.all_eq_true.mpr hS,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hψ, List.all_eq_true.mpr hSD, s, hs',
        hn, hr, Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
    · cases hp
  · cases h

theorem unintsCheck_spec {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) : (L.υ.map Prod.snd).Nodup ∧ ∀ f c, (f, c) ∈ L.υ →
      (∃ f' tps T, R.unintTys.find? (·.1 == f) = some (f', tps, T) ∧
        (L.θs.lookup f = none → tps = []) ∧
        (∀ θ, L.θs.lookup f = some θ → θ.length = tps.length ∧ L.fieldFnTy R f = none) ∧
        (R.total = true → totalFnTy (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true)) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ ((∀ p ∈ L.ψr, p.2 ≠ c) ∧ ∀ p ∈ L.gt, p.1 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps, htot⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, hgt⟩, s, hs,
    ⟨hn, hp⟩, hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0] using htps, fun ht => by simpa [ht] using htot⟩,
    Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', ⟨hψr, hgt⟩, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

theorem mergeKeyCheck_spec {D : List Data} {cs : List Constructor} {K : Ty}
    (h : mergeKeyCheck D cs K = true) :
    Inox.MergeFn.MergeKeyD D K ∧
      ∀ k, K = .ADTType k [] → ∀ c' c0 ps, lookup_ctor cs c' = .Ok (.Constructor c0 k ps) →
        ∃ y, ps = [.Param y .IntegerType] := by
  cases K with
  | IntegerType | BooleanType | RealType | BVType _ _ =>
    exact ⟨trivial, fun _ hK => by cases hK⟩
  | ADTType k args =>
    cases args with
    | nil =>
      simp only [mergeKeyCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
        Bool.or_eq_true] at h
      refine ⟨?_, ?_⟩
      · intro c0 d i fs hf hdn
        obtain ⟨hd, hi⟩ := findCtor_spec hf
        rcases h.1 d hd with hn | hall
        · exact absurd hdn hn
        · have := hall (c0, fs) (List.mem_of_getElem? hi)
          revert this
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
      · intro k' hkk c' c0 ps hl'
        cases hkk
        obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hl'
        rcases h.2 _ hmem with hn | hps
        · simp at hn
        · revert hps
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
    | cons _ _ => simp [mergeKeyCheck] at h
  | _ => simp [mergeKeyCheck] at h

/-- What `mergeCheck` checks of a function that merges maps. -/
theorem mergeCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {m : MergeEntry}
    (hm : mergeCheck R r L m = true) :
    (∃ e ∈ r.equations, (sigOf e).name = m.g) ∧
    (∃ p1 p2 p3 x, FunIn m.g [] [p1, p2, p3]
        (Inox.MergeFn.mergeBody m.h m.c p1 p2 p3 x m.keyTy) (linkProgram R r L) ∧
      x ≠ p1 ∧ x ≠ p2 ∧ x ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      Inox.MergeFn.MergeKeyD (dataOf r) m.keyTy ∧
      (∀ k, m.keyTy = .ADTType k [] → ∀ c' c0 ps,
        lookup_ctor ((dataOf r).flatMap (ctorsOfDataR (L.refinements R))) c' =
          .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]) ∧
      ∃ s ∈ freeSigs r, s.name = m.h ∧
        s.params.map Prod.snd = [.IntegerType, .SetType m.keyTy,
          .MapType m.keyTy m.valTy, .MapType m.keyTy m.valTy] ∧
        s.ret = .MapType m.keyTy m.valTy) ∧
    (∃ s ∈ freeSigs r, s.name = m.c ∧ s.params = [] ∧ s.ret = .IntegerType) ∧
    m.h ≠ m.c ∧ L.appTy R m.h = none ∧ L.appTy R m.c = none ∧
    (∀ p ∈ L.υ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ m' ∈ L.mg, m'.h ≠ m.c) ∧ (∀ p ∈ L.φ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ m.h ∧ (sigOf e).name ≠ m.c) := by
  unfold mergeCheck at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, hc⟩, hhc⟩, hah⟩, hac⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hm
  refine ⟨?_, ?_, ?_, by simpa using hhc, by simpa using hah, by simpa using hac, ?_, ?_, ?_, ?_⟩
  · simp only [sigsOf, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hg
    exact hg
  · split at hb
    · next g0 tps ps pts rt b hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at hb
      · next h' c' p1 p2 p3 x K hms =>
        obtain ⟨rfl, rfl, rfl⟩ := Inox.MergeFn.mergeShape_spec hms
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hK⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hmk⟩, s, hs, hsn, hsh⟩ := hb
        cases Inox.Lowered.tyEq_eq _ _ _ hK
        obtain ⟨hD, hcs⟩ := mergeKeyCheck_spec hmk
        refine ⟨p1, p2, p3, x, ⟨_, _, hl⟩, h1, h2, h3, h4, h5, h6, hD, hcs, s, hs, hsn, ?_⟩
        revert hsh
        split
        · next K1 K2 B1 K3 B2 K4 B3 hp hr =>
          simp only [Bool.and_eq_true]
          rintro ⟨⟨⟨⟨⟨⟨hK1, hK2⟩, hK3⟩, hK4⟩, hB1⟩, hB2⟩, hB3⟩
          cases Inox.Lowered.tyEq_eq _ _ _ hK1
          cases Inox.Lowered.tyEq_eq _ _ _ hK2
          cases Inox.Lowered.tyEq_eq _ _ _ hK3
          cases Inox.Lowered.tyEq_eq _ _ _ hK4
          cases Inox.Lowered.tyEq_eq _ _ _ hB1
          cases Inox.Lowered.tyEq_eq _ _ _ hB2
          cases Inox.Lowered.tyEq_eq _ _ _ hB3
          exact ⟨hp, hr⟩
        · simp
      · simp at hb
    · cases hb
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨s, hs, ⟨hn, hp⟩, hr⟩ := hc
    refine ⟨s, hs, hn, hp, ?_⟩
    revert hr; cases s.ret <;> simp
  · simpa [List.all_eq_true] using hυ
  · simpa [List.all_eq_true] using hmg
  · simpa [List.all_eq_true] using hφ
  · simp only [sigsOf, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    exact he

/-- The graph of the functions that applications of function values call answers the calls of
the free function that a function that merges maps constrains with the merge. -/
theorem merge_graphH {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.h = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.h) :
    appGraph cd O R L C D m.h = some Inox.MergeFn.mergeG := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem merge_graphC {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.c = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.c) (hc : ∀ m' ∈ L.mg, m'.h ≠ m.c) :
    appGraph cd O R L C D m.c = some fun _ => .Ok (.IntV 0) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have hn : L.mg.any (·.h == m.c) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨m', hm', he⟩ := List.any_eq_true.mp h'
    exact hc m' hm' (by simpa using he)
  rw [ite_eq_right (by simp only [hn]; decide), ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem constCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {K V : Ty}
    (hc : constCheck R r L (g, K, V) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.params.map Prod.snd = [V] ∧ s.ret = .MapType K V) ∧
    (kind (dataOf r) (.MapType K V)).isSome = true ∧ L.appTy R g = none ∧
    (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold constCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hT⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hk, hT, hυ, fun m hm => ?_, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hp⟩, hr⟩ := h
    refine ⟨s, hs, hn, ?_, ?_⟩
    · split at hp
      · next V' hV => rw [hV, Inox.Lowered.tyEq_eq _ _ _ hp]
      · cases hp
    · split at hr
      · next K' V' hR =>
        simp only [Bool.and_eq_true] at hr
        rw [hR, Inox.Lowered.tyEq_eq _ _ _ hr.1, Inox.Lowered.tyEq_eq _ _ _ hr.2]
      · cases hr
  · exact hmg m hm
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that constant maps are lowered to calls of is the constant map
of its argument. -/
theorem const_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {c : Id × Ty × Ty} (hf : L.cs.find? (·.1 == g) = some c) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) :
    appGraph cd O R L C D g = some (Inox.Lowered.constG c.2.1 c.2.2) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide), hf]
  rfl

/-- What `tysCheck` checks of a typing symbol `g`: the free functions of the query named `g`
are of one parameter to the Booleans, no other table of the graph answers `g`, and `g` is no
function of the input and no equation of the query. -/
theorem tysCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : tysCheck R r L (g, k, T) = true) :
    (∀ s ∈ freeSigs r, s.name = g → ∃ A, s.params.map Prod.snd = [A] ∧ s.ret = .BooleanType ∧
      s.app = false ∧ s.fail = false) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hs⟩, -⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hφ⟩, he⟩ := hc
  refine ⟨fun s hs' hn => ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hφ, he⟩
  · have h := hs s hs'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨⟨⟨hl, hr⟩, happ⟩, hfail⟩, -⟩
    · exact absurd hn h
    · obtain ⟨⟨x, A⟩, ha⟩ : ∃ a, s.params = [a] := by
        match s.params, hl with
        | [a], _ => exact ⟨a, rfl⟩
      refine ⟨A, by simp [ha], ?_, happ, hfail⟩
      revert hr
      cases s.ret <;> simp

/-- The parameter sort of a typing symbol that the check accepts lowers its type, at a plain
kind, or is the integers of the codes of the values of a type of functions, or is a sort of sets
of primitive values. -/
theorem tysCheck_field {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : tysCheck R r L (g, k, T) = true) {s} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    ∃ A, s.params.map Prod.snd = [A] ∧
      (k.plain = true ∧ (fieldTyOk L.μ T A = true ∨ A = .IntegerType) ∨ primSetSort A = true ∨
        wrapSymOk R r L k A = true) := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.1.1.1.1.1.1.1.1.1.1.2 s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, hm⟩
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      refine ⟨A, rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with (⟨hk, hm | ⟨-, hm⟩⟩ | ⟨-, hm⟩) | hm
      · exact .inl ⟨hk, .inl hm⟩
      · exact .inl ⟨hk, .inr (by cases A <;> simp_all)⟩
      · exact .inr (.inl hm)
      · exact .inr (.inr hm)
    | [] => simp
    | _ :: _ :: _ => simp

/-- The graph answers a typing symbol that no other table answers with the typing of its type. -/
theorem typing_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g g0 : Id} {k : LK}
    {T : Ty} (hf : L.tys.find? (·.1 == g) = some (g0, k, T)) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none) :
    appGraph cd O R L C D g =
      some (typingGS D O R.program (L.sig R).ctors C (.Env [] []) k T) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc]
  simp only [typingGraph, hf]; rfl

/-- The graph of a link whose typing symbols `tysCheck` accepts interprets them by `typingGS`. -/
theorem tysGraph_appGraph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    Inox.Rules.TysGraph (appGraph cd O R L C D) D O R.program (L.sig R).ctors C L.tys := by
  intro g g0 k T hf
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, -, -⟩ := tysCheck_spec (htys _ hm)
  have he : g0 = g := by simpa using List.find?_some hf
  subst he
  exact typing_graph hf hT hυ hmg hcs hfp hl hlc

/-- The graph answers the typing symbol that the lowering assumes of the code of the
interpretation of an uninterpreted function (`Link.utypOf`) with `true` at that code: the
interpretation is a closure of the type of the function, which `typingGS` reads without its
refinements. -/
theorem utyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f t : Id} (ht : L.utypOf R f = some t) :
    ∃ gt, appGraph cd O R L (codesT cd) D t = some gt ∧
      gt [.IntV (cd (interpTy R f []) (interpAt R f []))] = .Ok (.BoolV true) := by
  unfold Link.utypOf at ht
  split at ht
  · next f' T hfd =>
    split at ht
    · next hfn =>
      obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      split at he
      · next t0 U hf =>
        split at he
        · next hU =>
          cases he
          have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT cd) htys
            _ _ _ _ hf
          refine ⟨_, hG, ?_⟩
          have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
          subst hUe
          have hfm := List.mem_of_find?_eq_some hfd
          have hff : f' = f := by simpa using List.find?_some hfd
          subst hff
          obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
          obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
          obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have hw : interpAt R f' [] = interpClosure T ps' b' := by
            rw [interpAt_nil]; simp only [interpOf, hl, hty]
          have hit2 := (hit.2 f' [] T hfm [] ps' b' hmi rfl).2
          simp only [List.zip_nil_left, tyAt_nil] at hit2
          have hT : interpTy R f' [] = T := by
            simp only [interpTy, List.zip_nil_right, tyAt_nil, hty]
          rw [hT, hw]
          simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
          rw [Bool.and_eq_true] at hfn
          refine ⟨_, rfl, interpClosure T ps' b', has_type_erase_isFn hO hTW hfn.1
            (fun ht => by simpa [ht] using hfn.2) hit2 [], ?_⟩
          exact .code (codesT_eq cd T _) ⟨T, rfl⟩
        · cases he
      · cases he
    · cases ht
  · cases ht

/-- The typing symbol of the integers or the Booleans that the result of an uninterpreted
function refines (`Link.rtypOf`) holds of its results: primitive values of that type. -/
theorem rtyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f f' t : Id} {ps : List Param} {U : Ty}
    (hfd : R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U))
    (ht : L.rtypOf R f = some t) {v : Value} (hv : OfTy R.ctors R.sorts (baseTy U) v) :
    Inox.Encoded.IsPrim v = true ∧
      ∃ gt, appGraph cd O R L (codesT cd) D t = some gt ∧ gt [v] = .Ok (.BoolV true) := by
  unfold Link.rtypOf at ht
  rw [hfd] at ht
  simp only at ht
  split at ht
  · next hib =>
    have hpv : Inox.Encoded.IsPrim v = true := by
      have key : ∀ B, intOrBool B = true → OfTy R.ctors R.sorts B v →
          Inox.Encoded.IsPrim v = true := by
        intro B hb hv'
        cases B <;> first | (cases hv'; rfl) | simp [intOrBool] at hb
      exact key _ hib hv
    refine ⟨hpv, ?_⟩
    obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
    simp only at he
    split at he
    · next t0 k U' hf =>
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hkp, hU⟩ := hc
        have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT cd) htys
          _ _ _ _ hf
        refine ⟨_, hG, ?_⟩
        have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
        subst hUe
        simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        refine ⟨v, rfl, v, ?_, ?_⟩
        · have key : ∀ B, intOrBool B = true → OfTy R.ctors R.sorts B v →
              O.has_type R.program (.Env [] []) v B = true := by
            intro B hb hv'
            cases B <;> first |
              (cases hv'; first | exact hO.int_typed | exact hO.bool_typed) |
              simp [intOrBool] at hb
          exact key _ hib hv
        · cases k <;> simp [Inox.Lowered.LK.primLike] at hkp <;> exact .prim hpv
      · cases he
    · cases he
  · cases ht

/-- Kinds that `vkSame` accepts relate values alike. -/
theorem vk_of_vkSame {K : Id → Option Id} {C : Codes} {a b : LK} (h : vkSame a b = true)
    {v v' : Value} (hv : VK K C b v v') : VK K C a v v' := by
  unfold vkSame at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [Inox.Lowered.lkEqB_eq h]; exact hv
  · simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have hr : VK K C b v v' = VR K C v v' := by
      cases b <;> first | rfl | simp at hb
    have hr' : VK K C a v v' = VR K C v v' := by
      cases a <;> first | rfl | simp at ha
    rw [hr']; rw [hr] at hv; exact hv

/-- What `Link.typedVars` says of the variables of the query that it types: a variable of no
function type, or one of a closed type of function values (`fnTypedAsm`). -/
theorem typedVars_spec {R : InputRead} {L : Link} {q g : Id} (h : (q, g) ∈ L.typedVars R) :
    (∃ x T k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = false ∧
      L.ctx R x = some (.Variable q, k) ∧ vkSame k' k = true ∧
      L.tys.find? (·.1 == g) = some (g0, k', R.tyOf x T)) ∨ fnTypedAsm R L g q = true := by
  unfold Link.typedVars at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.mem_filterMap.mp h
  simp only at hx
  split at hx
  · next T q' k hT hctx =>
    split at hx
    · right
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx
      obtain ⟨t, ht, rfl, rfl⟩ := hx
      have h1 := List.find?_some ht
      exact h1
    · next hnf =>
      left
      split at hx
      · next g' k1 T1 _ =>
        split at hx
        · next g0 k' T' hf =>
          split at hx
          · next hok =>
            cases hx
            simp only [Bool.and_eq_true] at hok
            obtain ⟨h1, h2⟩ := hok
            have e2 := Inox.Lowered.tyEq_eq _ _ _ h2
            subst e2
            exact ⟨x, T, k, k', g0, hT, by simpa using hnf, hctx, h1, hf⟩
          · cases hx
        · cases hx
      · cases hx
  · cases hx

/-- What `fnTypedAsm` says: `q` is the lowering of a function variable of the input, of a closed
function type, whose typing symbol is `g`. -/
theorem fnTypedAsm_spec {R : InputRead} {L : Link} {g q : Id} (h : fnTypedAsm R L g q = true) :
    ∃ x T h0 g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = true ∧
      closedIn 100 [] (R.tyOf x T) = true ∧ L.ctx R x = some (.Variable q, .code h0) ∧
      L.tys.find? (·.1 == g) = some (g0, .prim, R.tyOf x T) := by
  unfold fnTypedAsm at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
  simp only at hx
  split at hx
  · next T hT =>
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨⟨hf, hc⟩, hctx⟩, hty⟩ := hx
    split at hctx
    · next q' h0 hq =>
      split at hty
      · next g0 T' hfd =>
        cases Inox.Lowered.tyEq_eq _ _ _ hty
        refine ⟨x, T, h0, g0, hT, hf, hc, ?_, hfd⟩
        rw [hq, beq_iff_eq.mp hctx]
      · cases hty
    · cases hctx
  · cases hx

/-- What `fieldTypingOk` says: the conjunct is, at a field `sel` of type `T`, the call of the
typing symbol of `T` at the lowering of the selection, or the predicate of `T`, a refinement, at
the selection, lowered. -/
theorem fieldTypingOk_spec {R : InputRead} {L : Link} {x : Id} {σ : List (Id × Ty)}
    {fs : List Param} {c : Expr} (h : fieldTypingOk R L x σ fs c = true) :
    ∃ sel T, (fieldTy fs sel).bind (fieldTyAt (plainOk R) σ) = some T ∧
      ((∃ g e' k g0, c = .FunctionInvocation g [] [e'] ∧ closedIn 100 [] T = true ∧
          Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) (.ADTSelector (.Variable x) sel) =
            some (e', k) ∧ vkSame .any k = true ∧ L.tys.find? (·.1 == g) = some (g0, .any, T)) ∨
       (∃ z B p, T = .RefinementType z B p ∧ intOrBool B = true ∧
          Inox.Input.pureExprCheck z p = true ∧
          Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
            (substVar z (.ADTSelector (.Variable x) sel) p)) .any = some c) ∨
       refTypingOk R L (.ADTSelector (.Variable x) sel) T c = true ∨
       (∃ s' tps' s0 tp f eq, T = .ADTType s' tps' ∧
          lookup_sort R.sorts s' = .Ok (.Sort s0 tp (some f) eq) ∧
          Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
            (.FunctionInvocation f tps' [.ADTSelector (.Variable x) sel])) .any = some c)) := by
  unfold fieldTypingOk at h
  obtain ⟨pr, -, hp⟩ := List.any_eq_true.mp h
  obtain ⟨sel, T0⟩ := pr
  simp only at hp
  split at hp
  · next T hT =>
    refine ⟨sel, T, hT, ?_⟩
    simp only [Bool.or_eq_true] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · left
      split at hp
      · next g e' =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨hcl, hlow⟩, hty⟩ := hp
        split at hlow
        · next e'' k hl =>
          simp only [Bool.and_eq_true] at hlow
          obtain ⟨he, hk⟩ := hlow
          have he' := Inox.Lowered.exprEq_eq _ _ _ he
          subst he'
          split at hty
          · next g0 T' hfd =>
            cases Inox.Lowered.tyEq_eq _ _ _ hty
            exact ⟨g, _, k, g0, rfl, hcl, hl, hk, hfd⟩
          · cases hty
        · cases hlow
      · cases hp
    · right
      split at hp
      · next z B p =>
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨hB, hpure⟩, hl⟩ := hp
        revert hl
        cases hc'' : Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
            (substVar z (.ADTSelector (.Variable x) sel) p)) .any with
        | none => simp
        | some c'' =>
          intro hl
          simp only [Option.any_some] at hl
          have he' := Inox.Lowered.exprEq_eq _ _ _ hl
          subst he'
          exact .inl ⟨z, B, p, rfl, hB, hpure, hc''⟩
      · cases hp
    · exact .inr (.inr (.inl hp))
    · right; right; right
      split at hp
      · next s' tps' =>
        split at hp
        · next s0 tp f eq hs =>
          revert hp
          cases hc'' : Inox.Lowered.atK (Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R)
              (.FunctionInvocation f tps' [.ADTSelector (.Variable x) sel])) .any with
          | none => simp
          | some c'' =>
            intro hl
            simp only [Option.any_some] at hl
            have he' := Inox.Lowered.exprEq_eq _ _ _ hl
            subst he'
            exact ⟨s', tps', s0, tp, f, eq, rfl, hs, hc''⟩
        · cases hp
      · cases hp
  · cases hp

theorem bind_types_zip_nil : ∀ {tparams : List Id} {tps : List Ty} (tenv : List TypeBinding),
    tparams.zip tps = [] → bind_types tparams tps tenv = []
  | [], _, _, _ => by simp [bind_types]
  | _ :: _, [], _, _ => by simp [bind_types]
  | _ :: _, _ :: _, _, h => by simp at h

/-- The sorts of `plainOk` are plain (`Inox.Local.PlainSorts`). -/
theorem plainOk_plain (R : InputRead) : Inox.Local.PlainSorts R.program (plainOk R) := by
  unfold plainOk
  simp only
  split
  · next h => exact Inox.Local.plainSorts_of_check (P := R.sorted) h
  · generalize R.program = P
    cases P
    exact ⟨fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

/-- A field of the declared type `U`, typed where the type parameters of its datatype are bound
to the type arguments `tps`, is of its type at these type arguments (`fieldTyAt`). -/
theorem fieldTyAt_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {ok : Id → Bool} (hP : Inox.Local.PlainSorts P ok)
    {tparams : List Id} {tps : List Ty} {E : Env} {u : Value} {U T : Ty}
    (hE : env_types E = bind_types tparams tps [])
    (hT : fieldTyAt ok (tparams.zip tps) U = some T) (hu : O.has_type P E u U = true) :
    ∃ E', env_types E' = [] ∧ O.has_type P E' u T = true := by
  cases U with
  | TypeParameter a =>
    simp only [fieldTyAt] at hT
    (rw [(hTW.so hO).has_type] at hu <;> try twf)
    simp only [hE, lookup_type_bind [] tparams tps hT] at hu
    exact ⟨_, rfl, hu⟩
  | _ =>
    simp only [fieldTyAt] at hT
    split at hT
    · next hz =>
      cases hT
      exact ⟨E, by rw [hE, bind_types_zip_nil _ (List.isEmpty_iff.mp hz)], hu⟩
    · split at hT
      · next hF =>
        cases hT
        obtain ⟨te, w⟩ := E
        simp only [env_types] at hE
        subst hE
        exact ⟨_, rfl, Inox.Local.has_type_argsC hO hTW hP hF hu⟩
      · cases hT

/-- The invariant of a datatype holds of a value of the datatype: its call at an expression of
that value is `true`. -/
theorem inv_call_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsHeld O R.program) {bs : List Binding} {e : Expr}
    {s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (he : ∀ m, feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {w : List Binding} (hv : O.has_type R.program (.Env [] w) v (.ADTType s tps) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 tparams (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (.FunctionInvocation f tps [e]) =
        .Ok (.BoolV true) := by
  simp only [InputRead.program] at hv he ⊢
  have hv0 := hv
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps0 vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      have hwi := hTW.wf_adt_inv hO hv0 hc' hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hv
      obtain ⟨_, _, N, r, hN, hr⟩ := hv
      obtain rfl := holds_bool (hBI _ _ _ _ _ hs _ _ _ _ _ hN) hr
      simp only [env_types] at hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
          (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok (hIH _ _ _ _ _ hs _ _ _ _ _ hN)
      simp [fevalA, feval_listA, he m, hcall, env_types]
    · simp at hv
  | _ => simp at hv

/-- The conjuncts of an expression that isn't a conjunction are itself. -/
theorem conjsOf_not_and {b : Expr} (h : ¬ ∃ cs, b = .And cs) : conjsOf b = [b] := by
  cases b <;> simp_all [conjsOf]

/-- An expression whose Boolean evaluation is `true` evaluates to `true`. -/
theorem fevalA_of_boolA {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {e : Expr} (h : feval_boolA A G O P m env e = .Ok true) : fevalA A G O P m env e = .Ok (.BoolV true) := by
  unfold feval_boolA at h
  split at h
  · next v hv =>
    rw [hv]
    cases v <;> simp_all
  all_goals simp_all

/-- What `typedAsm` says. -/
theorem typedAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : typedAsm R L Γs a = true) :
    (∃ g q, a = .FunctionInvocation g [] [.Variable q] ∧
      ((q, g) ∈ L.typedVars R ∨ fnTypedAsm R L g q = true)) ∨
    (∃ y' c' b x T s tps k, a = .IfExpr (.IsConstructor y' c') b (.BooleanLiteral true) ∧
      R.vars.lookup x = some T ∧ R.tyOf x T = .ADTType s tps ∧ L.ctx R x = some (y', k) ∧
      vkSame .any k = true ∧
      ∀ cI s' fs, Constructor.Constructor cI s' fs ∈ R.ctors → (L.sig R).ctors cI = some c' →
        ∀ c ∈ conjsOf b, fieldTypingOk R L x (sortSub R.sorts s tps) fs c = true) ∨
    setTypingAsm R L Γs a = true := by
  unfold typedAsm at h
  split at h
  · next g q =>
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h
    exact .inl ⟨g, q, rfl, h⟩
  · next y' c' cs =>
    obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
    simp only at hx
    split at hx
    · next T hTl =>
      split at hx
      · next s tps hs =>
        simp only [Bool.and_eq_true] at hx
        obtain ⟨hctx, hall⟩ := hx
        split at hctx
        · next e k hek =>
          simp only [Bool.and_eq_true] at hctx
          obtain ⟨he, hk⟩ := hctx
          have he' := Inox.Lowered.exprEq_eq _ _ _ he
          subst he'
          refine .inr (.inl ⟨_, c', cs, x, T, s, tps, k, rfl, hTl, hs, hek, hk, ?_⟩)
          intro cI s' fs hm hc c hcm
          have := List.all_eq_true.mp hall _ hm
          simp only [hc, bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
          exact this c hcm
        · simp at hctx
      · simp at hx
    · simp at hx
  · exact .inr (.inr h)

/-- What `setTypingAsm` says. -/
theorem setTypingAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : setTypingAsm R L Γs a = true) :
    ∃ q B0 B1 e rest b x T U, a = .IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
        (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
          (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b) ∧
      e ≠ rest ∧ Γs.lookup e = some .IntegerType ∧ Γs.lookup rest = some (.SetType .IntegerType) ∧
      L.pre e = none ∧ L.pre rest = none ∧ (L.wkeys R).lookup e = none ∧
      (L.wkeys R).lookup rest = none ∧ L.lc.lookup e = none ∧ L.lm.lookup rest = none ∧
      (∃ e0, L.sd.find? (·.2.1 == e) = some (x, e0, rest)) ∧
      (∃ e1 r1, L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) ∧
      R.vars.lookup x = some T ∧ R.tyOf x T = .SetType U ∧ intRefTy 100 U = true ∧
      L.ctx R x = some (.Variable q, .set (.prim .int)) ∧
      ∀ c ∈ conjsOf b, refTypingAt R L (.Variable e) .int U c = true ∨
        (∃ y p, (x, y, p) ∈ setPredsOf R ∧ c = pRen y e p) ∨
        ∃ g g0 T', c = .FunctionInvocation g [] [.Variable rest] ∧
          L.tys.find? (·.1 == g) = some (g0, .set (.prim .int), T') ∧
          (T' = .SetType U ∨ U = .IntegerType ∧ ∃ z y p, (x, y, p) ∈ setPredsOf R ∧
            T' = .SetType (.RefinementType z .IntegerType (pRen y z p))) := by
  unfold setTypingAsm at h
  split at h
  · next q B0 q' B1 e rest b =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hne⟩, hΓe⟩, hΓr⟩, hpe⟩, hpr⟩, hwe⟩, hwr⟩, hlc⟩, hlm⟩, h⟩ := h
    subst hq
    have hΓe' : Γs.lookup e = some .IntegerType := by
      split at hΓe
      · assumption
      · cases hΓe
    have hΓr' : Γs.lookup rest = some (.SetType .IntegerType) := by
      split at hΓr
      · assumption
      · cases hΓr
    split at h
    · next x e0 rest0 x' e1 r1 hf1 hf2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hr0, hx'⟩, h⟩ := h
      subst hr0 hx'
      split at h
      · next T hT =>
        split at h
        · next U hU =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hU', hctx⟩, hcs⟩ := h
          have hctx' : L.ctx R x' = some (.Variable q', .set (.prim .int)) := by
            revert hctx
            split
            · next q0 hq0 => simp only [beq_iff_eq]; rintro rfl; exact hq0
            · simp
          refine ⟨q', B0, B1, e, rest0, b, x', T, U, rfl, hne, hΓe', hΓr', hpe, hpr, hwe, hwr, hlc, hlm,
            ⟨e0, hf1⟩, ⟨e1, r1, hf2⟩, hT, hU, hU', hctx', fun c hc => ?_⟩
          have := hcs c hc
          simp only [Bool.or_eq_true] at this
          rcases this with (h1 | h3) | h2
          · exact .inl h1
          · obtain ⟨⟨x0, y, p⟩, hm, hxe⟩ := List.any_eq_true.mp h3
            simp only [Bool.and_eq_true, beq_iff_eq] at hxe
            obtain ⟨rfl, he⟩ := hxe
            exact .inr (.inl ⟨y, p, hm, (Inox.Lowered.exprEq_eq _ _ _ he).symm⟩)
          · refine .inr (.inr ?_)
            split at h2
            · next g rest' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · next g0 T' hf =>
                refine ⟨g, g0, T', rfl, hf, ?_⟩
                simp only [Bool.or_eq_true, Bool.and_eq_true] at h2
                rcases h2 with h2 | ⟨hUi, h2⟩
                · exact .inl (Inox.Lowered.tyEq_eq _ _ _ h2)
                · refine .inr ⟨by revert hUi; cases U <;> simp, ?_⟩
                  split at h2
                  · next z p' =>
                    obtain ⟨⟨x0, y, p⟩, hm, hxe⟩ := List.any_eq_true.mp h2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hxe
                    obtain ⟨rfl, he⟩ := hxe
                    exact ⟨z, y, p, hm, by rw [Inox.Lowered.exprEq_eq _ _ _ he]⟩
                  · cases h2
              · cases h2
            · cases h2
        · cases h
      · cases h
    · cases h
  · cases h

/-- The call of a typing symbol of the graph at an expression whose value is the lowering of a
value of its type is `true`. -/
theorem typingSym_call {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : Id → Option Id} {C : Codes} {tys : List (Id × LK × Ty)}
    (hG : Inox.Rules.TysGraph G D O Ps K C tys) {g g0 : Id} {k : LK} {T : Ty}
    (hf : tys.find? (·.1 == g) = some (g0, k, T)) {e : Expr} {env : Env} {v w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w)
    (hw : LTyped O Ps K C (.Env [] []) k T v w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true := by
  have hg := hG g g0 k T hf
  have hn' : ¬ n ≤ 0 := by omega
  rw [feval_boolA, fevalA, feval_listA, he, feval_listA]
  simp only
  rw [fcallA]
  simp only [hn', dite_false, hg, Inox.Joined.typingGS_of (D := D) hw]

/-- A conjunction of conjuncts that are `true` is `true`. -/
theorem feval_andA_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} :
    ∀ {cs : List Expr}, (∀ c ∈ cs, feval_boolA A G O P n env c = .Ok true) →
      feval_andA A G O P n env cs = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | c :: cs, h => by
    rw [feval_andA]
    simp only [h c List.mem_cons_self, dite_true]
    exact feval_andA_true fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem capEnv_nil (ps : List Param) (b : Expr) (ws : List Value) : capEnv ps b [] ws = [] := by
  simp [capEnv, zipB, trim_vars, sort_bindings]

/-- The bindings of distinct variables to values related to them give each its value. -/
theorem lookup_zipB {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → (as.map Prod.fst).Nodup → ∀ p ∈ as,
      ∃ w, P p w ∧ lookup_var (zipB (as.map Prod.fst) ws) p.1 = .Ok w
  | [], [], .nil, _, _, hp => by cases hp
  | q :: as, w :: ws, .cons h1 h2, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [zipB, List.map_cons, List.zip_cons_cons, List.map_cons] at *
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1, by simp [lookup_var]⟩
    · obtain ⟨u, hu, hl⟩ := lookup_zipB h2 hnd.2 p hp
      have hne : p.1 ≠ q.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
      refine ⟨u, hu, ?_⟩
      simp only [lookup_var]
      rw [dite_eq_right hne]
      exact hl

theorem forall₂_mem {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → ∀ p ∈ as, ∃ w, P p w
  | [], [], .nil, _, hp => by cases hp
  | _ :: _, w :: _, .cons h1 h2, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1⟩
    · exact forall₂_mem h2 p hp

theorem ibVarTy_ints : ∀ {as : List (Id × Id)} {x : Id} {T : Ty},
    ibVarTy (as.map fun p => (p.1, .IntegerType)) x = some T → T = .IntegerType ∧ ∃ p ∈ as, p.1 = x
  | [], _, _, h => by simp [ibVarTy] at h
  | q :: as, x, T, h => by
    simp only [List.map_cons, ibVarTy] at h
    split at h
    · next he => cases h; exact ⟨rfl, q, .head _, he.symm⟩
    · obtain ⟨hT, p, hp, hpx⟩ := ibVarTy_ints h
      exact ⟨hT, p, .tail _ hp, hpx⟩

theorem occurs_params_ib {z : Id} : ∀ {ps : List Param}, (param_types ps).all intOrBool = true →
    occurs_free_params z ps = false
  | [], _ => by simp [occurs_free_params]
  | .Param y T :: ps, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    have ih := occurs_params_ib (z := z) (ps := ps) (by simpa [param_types] using h.2)
    have hT : occurs_free_type z T = false := by
      cases T <;> simp_all [intOrBool, occurs_free_type]
    simp [occurs_free_params, hT, ih]

/-- The free variables of a lambda of parameters of integers and Booleans whose body is in scope
of its parameters and `X` are among `X`. -/
theorem free_lam_scoped {ps : List Param} {b : Expr} {X : List Id} {z : Id}
    (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ X) b = true)
    (hz : occurs_free z (.Lambda ps b) = true) : z ∈ X := by
  simp only [occurs_free, occurs_params_ib hpi, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at hz
  have hm := Inox.Scoped.free_of_inScope hsc hz.2
  rcases List.mem_append.mp hm with hm | hm
  · have := Inox.Canon.mem_id_iff.mpr hm
    rw [hz.1] at this
    cases this
  · exact hm

/-- The graph answers the constant of a lambda of the link with the closure that applies the code
of the lambda's closure through its function `h`, in the environment of the values of the
variables that it captures, which the call takes as arguments. -/
theorem lam_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : L.lm.lookup c = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst) ws))))) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl]
  rfl

theorem tys_eq_of_zip : ∀ {l1 l2 : List Ty}, l1.length = l2.length →
    (l1.zip l2).all (fun p => Inox.Lowered.tyEq 100 p.1 p.2) = true → l1 = l2
  | [], [], _, _ => rfl
  | A :: l1, B :: l2, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [Inox.Lowered.tyEq_eq _ _ _ h.1, tys_eq_of_zip (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem fpCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id}
    {o : Inox.Lowered.FpFn} (hc : fpCheck R r L (g, o) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.app = false ∧ s.fail = false ∧
      s.params.map Prod.snd = o.params ∧ s.ret = o.ret) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ L.lm.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold fpCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hT⟩, hυ⟩, hmg⟩, hcs⟩, hlm⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, fun m hm => hmg m hm, hcs, hlm, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hn, ha⟩, hf⟩, hl⟩, hz⟩, hr⟩ := h
    exact ⟨s, hs, hn, ha, hf, tys_eq_of_zip hl hz, Inox.Lowered.tyEq_eq _ _ _ hr⟩
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that an operation on floating-point numbers is lowered to calls
of is the operation. -/
theorem fp_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {q : Id × Inox.Lowered.FpFn} (hf : L.fps.find? (·.1 == g) = some q)
    (hT : L.appTy R g = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ g)
    (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hl : L.lm.lookup g = none) :
    appGraph cd O R L C D g = some q.2.graph := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl, hf]
  rfl

/-- `funPlain_lam`, at parameters of integers and Booleans, with the typing of the closure at the
erasure of its type in every environment without types. -/
theorem funPlainE_lam {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hP : R.total = false)
    {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr}
    {tys : List TypeBinding} {vs : List Binding} {F : List (Id × List Ty × Ty)}
    {gt : List Instance}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe0 : erase_all (param_types ps) = erase_all Ts)
    (hpe : erase_all (O.resolve_all tys (param_types ps)) = erase_all Ts)
    (hU : LamBody R.program F gt Γ ps Ts b U) (hE : IBEnv Γ vs)
    (hF : ∀ qa, O.ConsistentC qa → IBFEnv O qa R.program Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    (hA : admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true)
    (hC : IBCEnv Γ vs := by first | exact ibcEnv_nil | exact ibcEnv_ints)
    (hag : TyAgree [] tys := by exact tyAgree_nil) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) ∧
      ∀ E, O.has_type R.program (.Env [] E) (.ClosureV ps b (.Env tys vs))
        (erase (.FunctionType Ts U)) = true := by
  have h := funPlain_lamB hO hpe0 hpe hU hE hF hTs hA hC hag
  refine ⟨h, has_type_of_funPlain hO hTW (fun T hT => ?_) hU.ib hP h⟩
  obtain ⟨P, hP, hPe⟩ := mem_erase_all_inv (hpe0 ▸ mem_erase_all hT)
  apply intOrBool_baseTy_of_erase
  rw [← hPe, erase_ib (hpi P hP)]
  exact hpi P hP

/-- The function values of `CodeTy` are closures. -/
theorem codeTy_clo {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : ∃ ps b e, w = .ClosureV ps b e := by
  obtain ⟨T, -, hf, -⟩ := h
  unfold FunPlain at hf
  replace hf := hf.2
  split at hf
  · obtain ⟨ps, b, e, rfl, -⟩ := hf.1; exact ⟨ps, b, e, rfl⟩
  · obtain ⟨ps, b, e, rfl⟩ := hf.1; exact ⟨ps, b, e, rfl⟩
  · exact hf.elim

theorem codes_of {cd : Ty → Value → Int} {j : Int} {B : Value → Prop} (h : codesT cd j = some B)
    {w : Value} (hb : B w) : ∃ T, cd T w = j := by
  unfold codesT at h
  split at h
  · cases h; exact hb
  · cases h

/-- The values of the variables that a lambda of `lamsC` captures, from the arguments of the call
of its constant: the integers themselves, and function values of the codes of the others, which
`decArgs` decodes to values of the same codes. -/
theorem lamArgs_src {S : Inox.Lowered.LSig} {Cd : Id → Value → Prop} {c : Id} {vars : List Binding}
    {cd : Ty → Value → Int} (hCd : ∀ g w, Cd g w → ∃ ps b e, w = .ClosureV ps b e) :
    ∀ {as : List (Id × Id)} {ws : List Value},
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧
        Inox.Lowered.LamArgV S (codesT cd) Cd c p.1 w v) as ws →
      ∃ us, List.Forall₂ (fun p w => lookup_var vars p.1 = .Ok w) as us ∧
        List.Forall₂ (fun u d => u = d ∨ ∃ T T', cd T u = cd T' d) us
          (decArgs cd (as.map fun p => (S.lamFn c p.1).isSome) ws) ∧
        ((∀ p ∈ as, S.lamFn c p.1 = none) → us = ws)
  | [], [], .nil => ⟨[], .nil, by simp [decArgs], fun _ => rfl⟩
  | p :: as, v :: ws, .cons ⟨w, hw, hl⟩ hr => by
    obtain ⟨us, h1, h2, h3⟩ := lamArgs_src hCd hr
    rcases hl with ⟨hn, ⟨i, rfl⟩, rfl⟩ | ⟨g, hs, hcd, hvr⟩
    · refine ⟨.IntV i :: us, .cons hw h1, ?_, fun hall => ?_⟩
      · simp only [List.map_cons, hn, Option.isSome_none, decArgs]
        exact .cons (.inl rfl) h2
      · rw [h3 fun q hq => hall q (List.mem_cons_of_mem _ hq)]
    · obtain ⟨ps, b, e, rfl⟩ := hCd g w hcd
      cases hvr with
      | code hj hb =>
        refine ⟨_ :: us, .cons hw h1, ?_, fun hall => ?_⟩
        · simp only [List.map_cons, hs, Option.isSome_some, decArgs]
          refine .cons (.inr ?_) h2
          obtain ⟨T, hT⟩ := codes_of hj hb
          subst hT
          obtain ⟨T', hT'⟩ := cd_decodeT cd T (.ClosureV ps b e)
          exact ⟨T, T', hT'.symm⟩
        · have := hall p List.mem_cons_self
          rw [hs] at this; cases this
      | prim hp => simp [IsPrim] at hp

/-- The decoded values of the variables that a lambda of `lamsC` captures, with the values of
the variables: the integers themselves, and values of the codes of the function values. -/
theorem lamArgs_dec {S : Inox.Lowered.LSig} {Cd : Id → Value → Prop} {c : Id} {vars : List Binding}
    {cd : Ty → Value → Int} {CT : DCodes} (hCd : ∀ g w, Cd g w → ∃ ps b e, w = .ClosureV ps b e) :
    ∀ {as : List (Id × Id)} {ws : List Value},
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧
        Inox.Lowered.LamArgV S (codesT cd) Cd c p.1 w v) as ws →
      List.Forall₂ (fun p v => ∀ w, lookup_var vars p.1 = .Ok w →
        Inox.Lowered.LamCT CT S c p.1 w v) as ws →
      List.Forall₂ (fun p d => ∃ u, lookup_var vars p.1 = .Ok u ∧
          (S.lamFn c p.1 = none ∧ u = d ∨
            ∃ g, S.lamFn c p.1 = some g ∧ Cd g u ∧ ∃ T T', cd T d = cd T' u ∧
              (CT.plain = true ∨ CT.ct g (cd T' u) = true)))
        as (decArgs cd (as.map fun p => (S.lamFn c p.1).isSome) ws)
  | [], [], .nil, _ => by simp [decArgs]
  | p :: as, v :: ws, .cons ⟨w, hw, hl⟩ hr, .cons hct hcr => by
    have h2 := lamArgs_dec hCd hr hcr
    rcases hl with ⟨hn, ⟨i, rfl⟩, rfl⟩ | ⟨g, hs, hcd, hvr⟩
    · simp only [List.map_cons, hn, Option.isSome_none, decArgs]
      exact .cons ⟨_, hw, .inl ⟨hn, rfl⟩⟩ h2
    · obtain ⟨ps, b, e, rfl⟩ := hCd g w hcd
      have hct' := hct _ hw g hs
      cases hvr with
      | code hj hb =>
        simp only [List.map_cons, hs, Option.isSome_some, decArgs]
        refine .cons ⟨_, hw, .inr ⟨g, hs, hcd, ?_⟩⟩ h2
        obtain ⟨T, hT⟩ := codes_of hj hb
        subst hT
        obtain ⟨T', hT'⟩ := cd_decodeT cd T (.ClosureV ps b e)
        refine ⟨T', T, hT', ?_⟩
        rcases hct' with hp | hd
        · exact .inl hp
        · cases hd with
          | code hc => exact .inr (hc ps b e _ rfl rfl)
          | other hc => exact absurd rfl (hc _)
          | noClo hn => simp [has_closure] at hn
      | prim hp => simp [IsPrim] at hp

/-- The variable of a context of the captured variables `as`, with its type. -/
theorem argOf_of_ibv {O : Oracle} {R : InputRead} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, intOrBool T = true) → List.Forall₂ IBV Ts xs → List.Forall₂ (ArgOf O R) xs Ts
  | [], [], _, .nil => .nil
  | T :: Ts, x :: xs, hTs, .cons h1 h2 => by
    refine .cons ⟨ofTy_of_ibv h1, fun hf => ?_⟩ (argOf_of_ibv (fun U hU => hTs U (.tail _ hU)) h2)
    have := hTs T (.head _)
    cases T <;> simp [intOrBool, isFnTy] at this hf

/-- A function value of a type of functions of integers and Booleans to integers or Booleans
gives integers or Booleans of its result type at integers and Booleans of its parameter types. -/
theorem ibf_of_funPlain {O : Oracle} {R : InputRead} {Ts : List Ty} {U : Ty} {w : Value}
    (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool U = true)
    (h : FunPlain O R (.FunctionType Ts U) w) :
    ∀ qa, O.ConsistentC qa → ∀ n xs r, List.Forall₂ IBV Ts xs →
      apply_with O qa R.program true n w xs = .Ok r → IBV U r := by
  intro qa hqa n xs r hxs hr
  have hargs : List.Forall₂ (ArgOf O R) xs Ts := argOf_of_ibv hTs hxs
  have h2 := (h.2.2 xs hargs qa hqa n r hr).1
  have hb : baseTy U = U := by cases U <;> simp_all [intOrBool, baseTy]
  rw [hb] at h2
  have hib := ibv_of_ofTy h2 (by rw [hb]; cases U <;> simp_all [intOrBool, isIB])
  rwa [hb] at hib

theorem lc_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : L.lc.lookup c = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c)
    (hlm : L.lm.lookup c = none) (hfp : ∀ q ∈ L.fps, q.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (.IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs cd (L.laFlags ((L.la.lookup c).getD [])) ws)))))) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hlm,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hl]
  rfl

/-- The parameters of the function of Logos that stands for an operation on floating-point
numbers are bit-vectors. -/
theorem fpFn_params_bv (o : Inox.Lowered.FpFn) :
    ∀ T ∈ o.params, (∃ w, T = .BVType false w) ∨ T = .RealType := by
  intro T hT
  cases o <;> simp only [Inox.Lowered.FpFn.params, List.mem_cons,     List.not_mem_nil, or_false] at hT <;>
    first
      | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩
      | (rcases hT with rfl | hT
         · exact .inl ⟨_, rfl⟩
         · first | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩ | exact .inr hT)

/-- The results of an operation on floating-point numbers are of the type of the result of the
function of Logos that stands for it. -/
theorem fpFn_ret_ty {D : List Data} {o : Inox.Lowered.FpFn} {vs : List Value} {v : Value}
    (hv : o.graph vs = .Ok v) : HasV D v o.ret := by
  have hb : ∀ {e s x : Int}, Inox.Lowered.fpBits e s x = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro e s x h
    unfold Inox.Lowered.fpBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  have hc : ∀ {m : RoundingMode} {e s : Int} {w : Value}, Inox.Lowered.fpCastBits m e s w = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro m e s w h
    unfold Inox.Lowered.fpCastBits at h
    split at h
    · exact hb h
    · cases h
    · cases h
  have hr : ∀ {e s x : Int}, Inox.Lowered.fpToReal e s x = .Ok v → HasV D v .RealType := by
    intro e s x h
    unfold Inox.Lowered.fpToReal at h
    split at h
    · cases h
    · split at h
      rename_i n d heq
      have hd := Inox.Lowered.FpRange.fp_rat_den_pos (e := e) (s := s) (x := x)
      rw [heq] at hd
      simp only [Inox.Lowered.FpRange.ratDen] at hd
      rw [real_eq (by omega)] at h
      cases h
      exact hasV_real_of _
  have hw : ∀ {w x : Int}, Inox.Lowered.bvBits w x = .Ok v → HasV D v (.BVType false w) := by
    intro w x h
    unfold Inox.Lowered.bvBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  unfold Inox.Lowered.FpFn.graph at hv
  split at hv
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fpCmp_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fp_class_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  all_goals first
    | exact hb hv
    | exact hr hv
    | cases hv
    | (split at hv
       · first | exact hb hv | exact hc hv | exact hw hv
       · cases hv)

/-- Values of bit-vector types with the same SMT values are the same. -/
theorem bv_args_eq {D : List Data} {vs vs' : List Value} {Ts : List Ty}
    (hT : ∀ T ∈ Ts, (∃ w, T = .BVType false w) ∨ T = .RealType) (h1 : List.Forall₂ (HasV D) vs Ts)
    (h2 : List.Forall₂ (HasV D) vs' Ts) (h : vs.map (trV D) = vs'.map (trV D)) : vs = vs' := by
  induction h1 generalizing vs' with
  | nil => cases h2; rfl
  | @cons v T vs Ts hv _ ih =>
    cases h2 with
    | @cons v' _ vs' _ hv' r2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hvv : v = v' := by
        rcases hT T (by simp) with ⟨w, rfl⟩ | rfl
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv');
            simp_all [trV]
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv')
          obtain ⟨q, rfl, rfl⟩ := hv
          obtain ⟨q', rfl, rfl⟩ := hv'
          have h1 := h.1
          simp only [trV, ratOf_num_den] at h1
          injection h1 with h1
          have : q = q' := by simpa [SmtEval.native_rat_to_real] using h1
          subst this; rfl
      rw [hvv, ih (fun T' hT' => hT T' (by simp [hT'])) r2 h.2]

theorem instFields_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.instFields { R with interps := is } = L.instFields R := rfl

theorem fieldKind_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.fieldKind { R with interps := is } = L.fieldKind R := rfl

/-- The function of no parameters of the code of the interpretation of an uninterpreted
function gives the code. -/
theorem unint_graphAt {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id}
    (hm : (f, c) ∈ L.υ) :
    appGraph cd O R L (codesT cd) (dataOf r) c = some fun _ =>
      .Ok (.IntV (cd (interpTy R f ((L.θs.lookup f).getD []))
        (interpAt R f ((L.θs.lookup f).getD [])))) := by
  have hU := unintsCheck_spec hυ
  obtain ⟨-, -, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
  have hT : L.appTy R c = none := appTy_none hψc hψrc (wa_not_unint hwa hm)
  obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c) = some q := by
    rcases h' : L.υ.find? (·.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, c) := by
    have hqm := List.mem_of_find?_eq_some hq
    have hqe : q.2 = c := by simpa using List.find?_some hq
    exact eq_of_nodup_map hU.1 hqm hm hqe
  subst hq1
  simp only [appGraph, hT, hq]

theorem unint_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id}
    (hm : (f, c) ∈ L.υ) (hθ : L.θs.lookup f = none) :
    appGraph cd O R L (codesT cd) (dataOf r) c =
      some fun _ => .Ok (.IntV (cd (interpTy R f []) (interpOf R f))) := by
  rw [unint_graphAt hυ hwa hm, hθ, Option.getD_none, interpAt_nil]

/-- The refinements of the results of the calls of the functions of Logos that the
applications of the codes of the interpretations call hold where the interpretations are of
the types of the uninterpreted functions. -/
theorem rrOk_link {O : Oracle} {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link} {P : Program}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    RrOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) (L.resultRefs R r) := by
  have hU := unintsCheck_spec hυ
  intro e he s hs hse n vs v hvs hv hlen
  obtain ⟨⟨f, c⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  rename_i hθ
  have hθ' : L.θs.lookup f = none := Option.isNone_iff_eq_none.mp hθ
  obtain ⟨g, hg, he''⟩ := Option.bind_eq_some_iff.mp he'
  obtain ⟨⟨f', tps, T, hfd, htp, -⟩, hvn, -, -, -, -, -⟩ := hU.2 _ _ hm
  obtain rfl := htp hθ'
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = f := by simpa using List.find?_some hfd
  subst hff
  have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
  unfold unintRef at he''
  split at he''
  · next ps y B p hT =>
    split at he''
    · next hc =>
      simp only [Option.some.injEq] at he''
      subst he''
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨hpi, hB⟩, hp⟩, hy⟩, hk⟩, hky⟩, hsg⟩ := hc
      simp only [beq_iff_eq] at hp
      have hBc : B = .IntegerType ∨ B = .BooleanType := by
        cases B <;> first | exact .inl rfl | exact .inr rfl | simp [intOrBool] at hB
      have hBb : baseTy B = B := by rcases hBc with rfl | rfl <;> rfl
      have hBe : erase B = B := by rcases hBc with rfl | rfl <;> rfl
      dsimp only at hse hlen ⊢
      rw [hty] at hT
      subst hT
      -- the parameters of `g` are integers
      have hsi : ∀ q ∈ s.params, q.2 = .IntegerType := by
        intro q hq
        rcases hsg s hs with h | h
        · exact absurd hse h
        · have := h q hq
          revert this; cases q.2 <;> simp
      obtain ⟨w0, args, rfl⟩ : ∃ w0 args, vs = w0 :: args := by
        cases vs with
        | nil => simp at hlen
        | cons w0 args => exact ⟨w0, args, rfl⟩
      have hvi : ∀ a ∈ w0 :: args, ∃ i, a = .IntV i :=
        hasVs_ints hvs (fun T hT => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
          exact hsi q hq)
      have hlen' : args.length = (param_types ps).length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [hlen, Inox.Encoded.param_ids_length, param_types_len]
      -- the interpretation of `f`
      obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
      obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
      obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
      have hw : interpOf R f' = interpClosure (.PiType ps (.RefinementType y B p))
          ps' b' := by
        simp only [interpOf, hl, hty]
      have hit2 := (hit.2 f' [] _ hfm [] ps' b' hmi rfl).1
      simp only [List.zip_nil_left, tyAt_nil] at hit2
      have hft := hit2
      -- the function of `g`
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [baseTy])] at hxT
      simp only [baseTy, hBb, Option.some.injEq, Ty.FunctionType.injEq] at hxT
      obtain ⟨rfl, rfl⟩ := hxT
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hv; cases hv
      rw [fcall_graph (by simp only [appGraph, hgT]; rfl) hn] at hv
      refine ⟨⟨1, _, fcall_graph (unint_graph hυ hwa hm hθ') (by omega) _ _ _⟩, ?_⟩
      intro m w hwm w' hw' htr
      have hm0 : ¬ m ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hwm; cases hwm
      rw [fcall_graph (unint_graph hυ hwa hm hθ') hm0] at hwm
      cases hwm
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hw'
      subst hw'
      obtain ⟨i, rfl⟩ := hvi w0 List.mem_cons_self
      simp only [trV] at htr
      cases htr
      -- the application of the interpretation to the arguments
      have hai : ∀ a ∈ args, ∃ i, a = .IntV i := fun a h => hvi a (List.mem_cons_of_mem _ h)
      obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
        (C := (codesT cd)) (τ := L.τ) hai
        (fun T h => by have := hpi T h; revert this; cases T <;> simp)
        hlen'
      obtain ⟨B2, w2, r0, xs2, hw2, hbw2, hvk2, hxs2, ⟨n', ha⟩, -, -⟩ := appFun_ok hv
      rw [codesT_eq] at hw2
      cases hw2
      have hpiI : ∀ T ∈ param_types ps, intOrBool T = true := fun T h => by
        have := hpi T h; revert this; cases T <;> simp [intOrBool]
      have hTe : erase (interpTy R f' []) = .FunctionType (param_types ps) B := by
        simp only [interpTy, List.zip_nil_right, tyAt_nil, hty, erase, Inox.QEquiv.erase_params_eq_all,
          erase_all_ibs hpiI, hBe]
      have hibA : List.Forall₂ IBV (param_types ps) args := by
        have := ibv_erase_of_ofTy (by rw [erase_all_ibs hpiI]; exact hpiI) hxs
        rwa [erase_all_ibs hpiI] at this
      have hmA : ∀ T ∈ param_types ps, mapArg T = false := fun T h => mapArg_ib (by
        have := hpi T h; revert this; cases T <;> simp [intOrBool])
      rw [vks_unique_tys hK hxs2 hxs (cloFree_ib (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [intOrBool]) hxs2)
        (vks_of_sat hmA (fun x hx => notColl_of_cloFree (cloFree_ib (fun T h => by
          have := hpi T h; revert this; cases T <;> simp [intOrBool]) hxs2 x hx)) hvk2) hvk] at ha
      obtain ⟨n', ha⟩ := app_of_codeC hO hC hbw2 hTe hB (trl_of_ibv hibA) ha
      rw [hw] at ha
      obtain ⟨hr0, hth⟩ := (hft.2.2 args (args_of_ofTy hxs fun T h => by
        have := hpi T h; revert this; cases T <;> simp [isFnTy])).answer hTW n' r0 ha
      obtain ⟨bs, hbs, hht⟩ := hth (params_have_types_ints hO hTW ps args _
        (fun T h => by have := hpi T h; revert this; cases T <;> simp) hai
        (hlen'.trans (param_types_len ps)))
      have hrh := refHolds_of_has_type hO hTW _ hht
      simp only [baseTy, hBb] at hr0
      rw [← hw] at ha
      rw [appFun_app hO hK (codesT_eq _ _ _) ⟨_, rfl⟩
        (fun _ hx => cloFree_ib (fun T h => by
          have := hpi T h; revert this; cases T <;> simp [intOrBool]) hx) hmA
        (det_codesC hO hC (codesT_eq _ _ _) ⟨_, hTe, rfl⟩ hB (trl_of_ibv hibA) ha) hvk
        (args_of_ofTy hxs fun T h => by have := hpi T h; revert this; cases T <;> simp [isFnTy])
        (trs_self_ib hpiI hibA) ha hr0] at hv
      have hrv : r0 = v ∧ SortV (isBoolTy B) v := by
        rcases hBc with rfl | rfl <;> cases hr0 <;>
          simp only [Result.Ok.injEq] at hv <;> subst hv <;>
          simp [lowerR, lowerIn, wrapTy, lowerT, lowerV, SortV, isBoolTy]
      obtain ⟨rfl, hsv⟩ := hrv
      obtain ⟨hw_hrh, hrh⟩ := hrh.1
      rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
      obtain ⟨fuel, w0, hev, hw0⟩ := hrh
      refine qSort_holds hO ?_ hp hev hw0
      intro x s hs
      simp only [uSorts] at hs
      split at hs
      · next hxy =>
        subst hxy
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨r0, ?_, hsv, ?_⟩
        · simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
          rw [show (x == "$code") = false from by simpa using fun h => hky h.symm]
          have hnone : (List.zip (param_ids ps) args).lookup x = none := by
            rcases h : (List.zip (param_ids ps) args).lookup x with _ | w
            · rfl
            · exact absurd (lookup_zip_mem h) hy
          rw [lookup_append_none hnone]
          simp
        · simp [env_bind, env_vars, append_env_nil, lookup_var]
      · next hxy =>
        split at hs
        · next hxp =>
          simp only [Option.some.injEq] at hs
          subst hs
          obtain ⟨w, hlw⟩ := bind_all_mem hbs hxp
          obtain ⟨h1, h2, h3⟩ := bind_all_lookup hbs hlw
          refine ⟨w, ?_, hai w h3, ?_⟩
          · simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
            have hxk : x ≠ "$code" := fun h => hk (h ▸ h2)
            rw [show (x == "$code") = false from by simpa using hxk]
            exact lookup_append_some h1
          · simp only [env_bind, env_vars, append_env_nil]
            rw [lookup_var]
            simp only [hxy]
            exact hlw
        · cases hs
    · cases he''
  · cases he''

/-- The applications of the function values of the codes have the values that the graph gives
them. -/
theorem kindOfTy_simple : ∀ U : Ty,
    kindOfTy U = .int ∨ kindOfTy U = .real ∨ kindOfTy U = .any ∨ kindOfTy U = .prim
  | .RefinementType _ T _ => by simpa only [kindOfTy] using kindOfTy_simple T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [kindOfTy]

/-- The kinds of `resKindOfTy`: those of `kindOfTy`, those of the values lowered to others, and
those of sets and maps of primitive values. -/
theorem resKindOfTy_cases (U : Ty) :
    resKindOfTy U = kindOfTy U ∨ resKindOfTy U = .char ∨ resKindOfTy U = .unit ∨
      (∃ w, resKindOfTy U = .sbv w) ∨ (∃ e s, resKindOfTy U = .fp e s) ∨ resKindOfTy U = .rm ∨
      (∃ p, resKindOfTy U = .mset (.prim p)) ∨
      (∃ p q, resKindOfTy U = .mmap (.prim p) (.prim q)) := by
  cases U with
  | BVType sg w => cases sg <;> simp [resKindOfTy, kindOfTy]
  | SetType E =>
    simp only [resKindOfTy]
    split <;> simp [kindOfTy]
  | MapType A B =>
    simp only [resKindOfTy]
    split <;> simp [kindOfTy]
  | _ => simp [resKindOfTy]

theorem pwE_true {Rk Rw Rw' : Value → Value → Prop} (hw : ∀ a b, Rw a b → Rw' a b) :
    ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' → PwE (fun _ _ => True) Rw' xs xs'
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h => ⟨trivial, hw _ _ h.2.1, pwE_true hw h.2.2⟩
  | [], _ :: _, h | .MapEntry _ _ :: _, [], h => by simp [PwE] at h

theorem df_primEK {CT : DCodes} (q : PK) {v v' : Value} : DF CT (EK.prim q).lk v v' :=
  .other (by cases q <;> simp [EK.lk]) (by cases q <;> simp [EK.lk]) (by cases q <;> simp [EK.lk])

/-- `VK` at the kind of a result of function values holds at any codes of the dispatchers. -/
theorem vk_resKind {K : Id → Option Id} {C : Codes} {CT : DCodes} {τ : List (Id × Id)}
    {ds : Id → Bool} {U : Ty}
    (hm : ∀ A B, U = .MapType A B → smMapTy A B = false)
    {v v' : Value} (h : VK K C (resKind τ ds U) v v') : VK K C (resKind τ ds U) v v' CT := by
  cases hw : wrapTy τ U with
  | some c => simp only [resKind, hw] at h ⊢; exact h
  | none =>
    rcases resKind_none (ds := ds) hw with hR | ⟨e, hR⟩ | ⟨A, B, k, w, rfl, hAB, hR⟩
    rotate_left
    · rw [hR] at h ⊢
      cases v <;> cases v' <;> simp only [VK] at h ⊢; exact h
    · simp [hm A B rfl] at hAB
    rw [hR] at h ⊢
    rcases resKindOfTy_cases U with hk | hk | hk | ⟨_, hk⟩ | ⟨_, _, hk⟩ | hk | ⟨_, hk⟩ |
      ⟨p, q, hk⟩
    · rcases kindOfTy_simple U with hk' | hk' | hk' | hk' <;> rw [hk, hk'] at h ⊢ <;> exact h
    all_goals rw [hk] at h ⊢
    all_goals first
      | exact h
      | (cases v <;> cases v' <;> simp only [VK] at h ⊢; first
          | exact h
          | (obtain ⟨hd, ys, hsub, hs, he, -⟩ := h
             exact ⟨hd, ys, hsub, hs, he,
               .inr ⟨pwE_true (fun _ _ _ => df_primEK _) he, df_primEK _⟩⟩))

/-- The result of an application of a function value is of the kind of the result of its type,
and is related by it to its lowering. -/
theorem resOk_vk {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {τ τs : List (Id × Id)} {ds : Id → Bool} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    (h : resOk D M τ τs ds U T' = true) {CT : DCodes}
    {r : Value} (hr : OfTy cs ss U r) :
    Has T Cd (resKind τ ds U) r ∧
      VK K C (resKind τ ds U) r (lowerR cs ss cd K τ τs M U r) CT := by
  by_cases hS : ∃ E, U = .SetType E
  · obtain ⟨E, rfl⟩ := hS
    rcases resOk_set h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · have hR : resKind τ ds (.SetType E) = resKindOfTy (.SetType E) := by
        simp only [collRes] at h2
        cases E <;> simp_all [resKind, resKindOfTy, wrapTy, ekOf, primEK]
      have := (collRes_res (cd := cd) (D := D) (K := K) (T := T) (Cd := Cd) (C := C) (τ := τ)
        (τs := τs) (μ := M) h2 hr).2.2
      rw [← hR] at this
      exact ⟨this.1, vk_resKind (by simp) this.2⟩
    · have := smRes_res (T := T) (Cd := Cd) (C := C) hM hC hDs hNC h1
        h2 hr
      exact ⟨this.2.2.1 hDk, vk_resKind (by simp) this.2.2.2⟩
  push Not at hS
  by_cases hMp : ∃ A B, U = .MapType A B
  · obtain ⟨A, B, rfl⟩ := hMp
    by_cases hAB : smMapTy A B = true
    · have := smMapRes_res (T := T) (Cd := Cd) (C := C) hM hC hDs hNC hAB (resOk_map hAB h) hr
      exact ⟨this.2.2.1 hDk, this.2.2.2 CT⟩
    · have hAB' : smMapTy A B = false := by simpa using hAB
      obtain ⟨-, h2⟩ := resOk_map_coll hAB' h
      have hR : resKind τ ds (.MapType A B) = resKindOfTy (.MapType A B) := by
        simp [resKind, wrapTy, hAB']
      have := (collRes_res (cd := cd) (D := D) (K := K) (T := T) (Cd := Cd) (C := C) (τ := τ)
        (τs := τs) (μ := M) h2 hr).2.2
      rw [← hR] at this
      exact ⟨this.1, vk_resKind (fun _ _ h => by cases h; exact hAB') this.2⟩
  push Not at hMp
  have hL := lowR_false hS hMp
  suffices H : Has T Cd (resKind τ ds U) r ∧
      VK K C (resKind τ ds U) r (lowerR cs ss cd K τ τs M U r) from
    ⟨H.1, vk_resKind (fun A B h => absurd h (hMp A B)) H.2⟩
  rw [lowerR_other hL]
  unfold resOk at h
  split at h
  · next c hw =>
    simp only [resKind, hw]
    cases U <;> simp [wrapTy] at hw
    cases hr with
    | tparam _ i =>
      simp only [lowerIn, wrapTy, hw]
      exact ⟨.wrap i, i, [], rfl, rfl⟩
  · next hw =>
    rw [resKind_other hw hL, lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((((((h | ⟨hU, hf⟩) | hf) | hc) | hc) | ⟨-, hcl⟩) | ⟨hs, -⟩)
    rotate_left 3
    · exact convRes_vk (.inl hc) hr
    · exact convRes_vk (D := D) (M := M) (.inr hc) hr
    · have := (collRes_res (cd := cd) (D := D) (K := K) (T := T) (Cd := Cd) (C := C) (τ := τ)
        (τs := τs) (μ := M) hcl hr).2.2
      rwa [lowerR_other hL, lowerIn_none hw] at this
    · exfalso
      cases U <;> simp_all
    · have hp : IsPrim r = true := by
        rcases h.2 with (((hU | hU) | hU) | hU) | hU <;> cases U <;> (rename_i sg _; cases sg) <;> (simp at hU) <;> cases hr <;> simp_all [IsPrim]
      have hl : lowerT cs ss cd K U r = r := by
        rcases h.2 with (((hU | hU) | hU) | hU) | hU <;> cases U <;> (rename_i sg _; cases sg) <;> (simp at hU) <;> cases hr <;> simp_all [lowerT, lowerV]
      have hk : resKindOfTy U = kindOfTy U := by
        rcases h.2 with (((hU | hU) | hU) | hU) | hU <;> cases U <;> (rename_i sg _; cases sg) <;> (simp at hU) <;> rfl
      rw [hl, hk]
      exact ⟨has_of_typed hr (by cases hr <;> simp_all [IsPrim, isFnTy]),
        vk_of_vr (kindOfTy_plain U) (.prim hp)⟩
    · cases U <;> try (simp at hU; done)
      exact ⟨.any r, (lower_tyL hM hC hr hf (lowerT_low _ _ _ _ _ _)).1⟩
    · cases U <;> try (simp [tupTyOk] at hf; done)
      exact ⟨.any r, (lower_tupL hM hC hr hf (lowerT_low _ _ _ _ _ _)).1⟩

/-- The values of the datatypes of the elements of sets of the link are of their kinds. -/
theorem elemData_has {O : Oracle} {R : InputRead} {L : Link} {s : Id} (hs : L.elemData R s = true)
    {x : Value} (hx : OfTy R.ctors R.sorts (.ADTType s []) x) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) x := by
  obtain ⟨⟨hdk, hinst⟩, -, -⟩ := elemData_spec hs
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  exact has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hx
    ⟨by simpa using hsS, by rw [hinst]; rfl⟩

set_option maxHeartbeats 400000 in
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {CT : DCodes} (hCT : CT = linkCT cd R L)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, codesAt CT g' (codesT cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).ctors (codesT cd) ks xs xs' CT → ∀ fuel v,
          fapply noGraph O R.program fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).ctors (codesT cd) k v v' (linkCT cd R L) ∧ ∃ gg,
              appGraph cd O R L (codesT cd) (dataOf r) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' := by
  intro g' ks k hk w ⟨T, hT, hw, hwE⟩ j B hjC hbj xs xs' hxs hvr fuel v hv
  subst hCT
  obtain ⟨hC, c, hcdE, hF⟩ := hCC
  have hj := codesAt_le _ _ _ _ _ hjC
  -- with the link codes, the code is one of a function value made at a type of the erasure of
  -- the function's type
  have hjw : ∃ T0, erase T0 = erase T ∧ cd T0 w = j := by
    obtain ⟨T1, v1, hT1, hj1⟩ := linkCT_ct_inv (codesAt_ct_of rfl hjC)
    obtain ⟨T2, hT2⟩ := codes_some hj hbj
    exact ⟨T2, (hC (hT2.trans hj1.symm)).1.trans (by simpa [Link.dTy, hT] using hT1), hT2⟩
  have hvrL := hvr
  replace hvr := vks_all hvr
  have hk' : (L.appTy R g').bind (fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
      (ks, ((L.resCode g').map LK.code).getD k)) = some (ks, k) := hk
  rw [hT] at hk'
  have hvF := hv
  replace hv := Inox.Truth.fapply_sound_guarded hO hTW hv
  -- the applications of the codes of function values, answered by classes
  have cls : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
        true →
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).ctors (codesT cd) k v v' (linkCT cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs ⟨s, hU⟩
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hxa := args_of_has_fn hO hTW hS hgt hTs hxs
    have h0 := ((hw.2.2 xs hxa.2).answer hTW fuel v hv).1
    have hr : OfTy R.ctors R.sorts U v := by rw [← baseTy_of_resOk hU]; exact h0
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).ctors) (C := (codesT cd))
      (T := (L.sig R).kinds)
      (Cd := CodeTy O R L) hdm (codesT_code _) (fun s hs => (elemData_spec hs).2.2)
      (fun s hs x hx => elemData_has hs hx) (fun s hs x hx => elemData_noClo hs hx) hU hr
    exact ⟨hk1, _, hk2, appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts U,
      by simp only [appGraph, hT], appFun_app_classN hO hcdE hC hF hj hbj hjw
        (tr_self_of_funPlain hO.toSoundRest hw)
        (fun xs0 hvr0 hxs0 => csames_of_vks hK hC hxa.1 hxs0
          (fun T0 hT0 => argCase hS hgt (hTs T0 hT0)) (args_self_of_has hO.toSoundRest hS hgt hTs hxs) hvrL hvr0)
        hvr hxa.2 (args_self_of_has hO.toSoundRest hS hgt hTs hxs) hv hr
        (noColl_resOk hdm (fun s hs => (elemData_spec hs).2.2)
          (fun s hs x hx => elemData_noClo hs hx) hU hr)⟩
  have plain : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
        true →
      (∀ T ∈ Ts, ArgL (L.plainSorts R) (L.instTargs R) L.τ T) →
      (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).ctors (codesT cd) k v v' (linkCT cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' :=
    fun Ts U hTU hrc hS hTs hU => cls Ts U hTU hrc hS (fun T h => .inl (hTs T h)) hU
  have hib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ∀ T ∈ Ts,
      ArgL (L.plainSorts R) (L.instTargs R) L.τ T := by
    intro Ts h T hT
    have := h T hT
    cases T <;> simp [intOrBool, plainField, ArgL] at this ⊢
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩ | ⟨hf0, hfr0, hgl⟩ |
    ⟨hf0, hfr0, -, hwl⟩
  rotate_right
  · obtain ⟨Ts, U, hpT, hS, hTs, hU, -⟩ := waCheck_spec (hwa _ (Inox.Lowered.mem_of_lookup hwl))
    simp only at hpT
    subst hpT
    exact plain Ts U rfl (by simp [Link.resCode, hf0]) hS hTs hU
  rotate_right
  · obtain ⟨Ts, U, hpT, hS, hTs, hU, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hgl))
    simp only at hpT
    subst hpT
    exact plain Ts U rfl (by simp [Link.resCode, hf0]) hS hTs hU
  · obtain ⟨Ts, U, hxT, hgT, hS, hTs, -, -, -, hU⟩ :=
      appCheckL_spec (hψ _ (List.mem_of_find?_eq_some hf))
    rw [hx] at hxT
    cases hxT
    cases hrc : L.resCode g' with
    | none =>
      rcases hTs with hTs | ⟨hTs, -⟩
      · exact plain Ts U rfl hrc hS hTs (hU hrc)
      · exact cls Ts U rfl hrc hS hTs (hU hrc)
    | some g0 =>
      obtain ⟨Tsc, Uc, -, -, -, -, -, -, -, hsig⟩ :=
        appCheck_spec (appCheckL_res (hψ _ (List.mem_of_find?_eq_some hf)) hrc)
      have hsig' := hsig.resolve_right fun h => by
        rw [hrc] at h; exact absurd h.2.1 (by simp)
      obtain ⟨-, -, -, -, hUc, -⟩ := hsig'
      have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
      obtain ⟨Ts0, Ts1, U1, hxT', hgT0, hc0, hc1, hc2, -⟩ :=
        rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
      rw [hx] at hxT'
      simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
      obtain ⟨rfl, rfl⟩ := hxT'
      replace hTs := hTs.resolve_right fun ⟨_, h⟩ => by simp [hrc] at h
      simp only [Option.bind_some, funKinds, hrc, Option.map_some, Option.getD_some,
        Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      have hxs1 := args_of_has_wrap hS hTs hxs
      have hxa := args_of_ofTy (O := O) hxs1 fun T h => argL_isFnTy (hTs T h)
      have hr1 := ((hw.2.2 xs hxa).answer hTW fuel v hv).1
      have hrE : ∀ E, O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts1 U1)) = true :=
        fun E => (res_erase hO hTW hc0 (hwE E) hxa).answer hTW fuel v hv
      have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
      cases hr1' with
      | @fn _ _ ps b e =>
      have hcd : CodeTy O R L g0 (.ClosureV ps b e) :=
        ⟨_, hgT0, funPlain_of_erase hO hTW hc2 (hrE []), hrE⟩
      have hvr0 : VR (L.sig R).ctors (codesT cd) (.ClosureV ps b e)
          (.IntV (cd (.FunctionType Ts1 U1) (.ClosureV ps b e))) :=
        .code (codesT_eq _ (.FunctionType Ts1 U1) _) ⟨_, rfl⟩
      refine ⟨.code hcd, .IntV (cd (.FunctionType Ts1 U1) (.ClosureV ps b e)), ?_,
        appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts (.FunctionType Ts1 U1),
        by simp only [appGraph, hT], ?_⟩
      · exact vk_code.mpr ⟨hvr0, .inr (.code fun _ _ _ j' _ hj' => by
            rw [← Value.IntV.inj hj']; exact linkCT_ct (by simp [Link.dTy, hgT0]) _)⟩
      rw [appFun_app_classN hO hcdE hC hF hj hbj hjw (tr_self_of_funPlain hO.toSoundRest hw)
        (fun xs0 hvr0 hxs0 => csames_of_vks hK hC hxs1 hxs0
          (fun T0 hT0 => argCase hS hgt (.inl (hTs T0 hT0)))
          (args_self_of_has hO.toSoundRest hS hgt (fun T0 hT0 => .inl (hTs T0 hT0)) hxs) hvrL hvr0) hvr
        (args_of_ofTy hxs1 fun T h => argL_isFnTy (hTs T h))
        (args_self_of_has hO.toSoundRest hS hgt (fun T0 hT0 => .inl (hTs T0 hT0)) hxs) hv .fn (by simp [NoCollR, NoColl])]
      simp [lowerR, lowerIn, wrapTy, lowerT]
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc0, hc1, hc2, hS, -, -, -, -, s0, -, -, hU, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    exact cls Ts1 U1 rfl (by simp [Link.resCode, hf0]) hS (fun T h => (hc1 T h).imp id .inr) ⟨_, hU⟩

theorem isFunTy_of_curried {T : Ty} (h : isCurried T = true) : isFunTy T = true := by
  cases T with
  | FunctionType Ts U => simp [isFunTy, h]
  | _ => simp [isCurried] at h

theorem isFnTy_of_curried {T : Ty} (h : isCurried (plainTy T) = true) : isFnTy T = true := by
  cases T <;> simp [plainTy, isCurried] at h <;> rfl

theorem lookup_map_snd {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd l x

theorem plainTy_refIB (Ts : List Ty) (y : Id) {B : Ty} (p : Expr) (hB : intOrBool B = true) :
    plainTy (.FunctionType Ts (.RefinementType y B p)) = .FunctionType (Ts.map baseTy) B := by
  cases B <;> simp_all [intOrBool, plainTy, plainRes, baseTy, isFunArrow]

theorem plainTy_piIB (ps : List Param) (y : Id) {B : Ty} (p : Expr) (hB : intOrBool B = true) :
    plainTy (.PiType ps (.RefinementType y B p)) =
      .FunctionType ((param_types ps).map baseTy) B := by
  cases B <;> simp_all [intOrBool, plainTy, baseTy, isFunArrow]

/-- The lowering of an integer or a Boolean is itself. -/
theorem lower_intOrBool {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {B : Ty} {r v : Value}
    (hB : intOrBool B = true) (hr : OfTy cs ss B r)
    (hv : v = lowerR cs ss cd K τ τs μ B r) : ((∃ i, r = .IntV i) ∨ ∃ b, r = .BoolV b) ∧ r = v := by
  subst hv
  cases B <;> simp only [intOrBool, Bool.false_eq_true] at hB <;> cases hr <;>
    simp [lowerR, lowerIn, wrapTy, lowerT, lowerV]

/-- The type of the curried variables of `Link.appRefs` without their refinements. -/
theorem plainTy_curried (Ts Ts' : List Ty) (y : Id) {B : Ty} (p : Expr)
    (hB : intOrBool B = true) :
    plainTy (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))) =
      .FunctionType Ts (.FunctionType Ts' B) := by
  cases B <;> simp_all [intOrBool, plainTy, plainRes, baseTy, isFunArrow]

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values hold where the variables of the query of those of
the input are the codes of their values, of their types. -/
theorem raOk_link2 {O : Oracle} (hO : O.Sound) {R : InputRead} (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefs2 R r) := by
  intro e he
  obtain ⟨⟨x, g0⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts Ts' y B p T g1 z hfT hvT hg1 hzx =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hcl⟩, hTT⟩, hTs⟩, hTs'⟩, hp⟩, hy1⟩, hy2⟩, hf1⟩, hf0⟩, hψ0⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hint : ∀ (l : List Ty), (∀ T ∈ l, (T matches .IntegerType) = true) →
      ∀ T ∈ l, T = .IntegerType := by
    intro l h T hT; have := h T hT; revert this; cases T <;> simp
  have hcur : isCurried (plainTy
      (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p)))) = true := by
    rw [plainTy_curried _ _ _ _ hB]
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun T hT => by rw [hint Ts hTs T hT]; rfl,
      fun T hT => by rw [hint Ts' hTs' T hT]; rfl⟩, hB⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT (isFunTy_of_curried hcur) (isFnTy_of_curried hcur)
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  generalize hUz : L.xCodeTy R x = Uz at hz0
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨sh, hsh, hshn, m, w0', ws, w, hws, hw, htr', w00, hw00, htr⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).2.resolve_left (not_not.mpr hsn))
  obtain ⟨hlg1, hig1⟩ := ((hsg sh hsh).1.resolve_left (not_not.mpr hshn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hwsI := hasVs_ints hws (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig1 q hq; revert this; cases q.2 <;> simp)
  have hTsI := hint Ts hTs
  have hTsI' := hint Ts' hTs'
  -- the types of the function values whose applications call `g1` and `g0`
  have hxT : L.xTy R x = some (.FunctionType Ts (.FunctionType Ts' B)) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_curried _ _ _ _ hB]
  have hg1T : L.appTy R g1 = some (.FunctionType Ts (.FunctionType Ts' B)) := by
    simp only [Link.appTy, hf1]; exact hxT
  have hg0T : L.appTy R g0 = some (.FunctionType Ts' B) := by
    unfold Link.appTy
    rw [List.find?_eq_none.mpr fun q hq he => hψ0 q hq (by simpa using he), hf0]
    simp [hxT, resTyOf]
  obtain ⟨hC, c, hcdE, hF⟩ := hCC
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hTsE : erase_all Ts = Ts := erase_all_ibs fun T h => by rw [hint Ts hTs T h]; rfl
  have hTsE' : erase_all Ts' = Ts' := erase_all_ibs fun T h => by rw [hint Ts' hTs' T h]; rfl
  have hUe : erase Uz = .FunctionType Ts (.FunctionType Ts' B) := by
    rw [← hUz]
    simp only [Link.xCodeTy, hg1, Link.dTy, hg1T, Option.getD_some, erase, hTsE, hTsE', hBe]
  have hEe : erase (.FunctionType Ts (.FunctionType Ts' B)) =
      .FunctionType Ts (.FunctionType Ts' B) := by
    simp only [erase, hTsE, hTsE', hBe]
  have hEr : erase (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))) =
      .FunctionType Ts (.FunctionType Ts' B) := by
    simp only [erase, hTsE, hTsE', hBe]
  have hE2 : erase (.FunctionType Ts' B) = .FunctionType Ts' B := by
    simp only [erase, hTsE', hBe]
  -- the application of the value of the variable
  obtain ⟨i, rfl⟩ := hwsI w0' List.mem_cons_self
  replace hw := hw.call_of_head (by intro _ _ _ h; cases h)
  rw [hshn] at hw
  have hm0 : ¬ m ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hw; cases hw
  rw [fcall_graph (by simp only [appGraph, hg1T]; rfl) hm0] at hw
  simp only [trV] at htr
  cases htr
  have hwsl : ws.length = Ts.length := by
    have := hws.length_eq
    simp only [List.length_cons, List.length_map] at this
    omega
  obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codesT cd)) (τ := L.τ) (fun a h => hwsI a (List.mem_cons_of_mem _ h)) hTsI hwsl
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  obtain ⟨B1, w1, r0, xs1, hw1, hbw1, hvk1, hxs1, ⟨n1, ha⟩, -⟩ := appFun_ok_fn hw
  rw [codesT_eq] at hw1
  cases hw1
  rw [vks_unique_tys hK hxs1 hxs (cloFree_ib (hib Ts hTsI) hxs1)
    (vks_of_sat (fun T h => mapArg_ib (hib Ts hTsI T h))
      (fun x hx => notColl_of_cloFree (cloFree_ib (hib Ts hTsI) hxs1 x hx)) hvk1) hvk] at ha
  have hibW : List.Forall₂ IBV Ts ws := by
    have := ibv_erase_of_ofTy (by rw [hTsE]; exact hib Ts hTsI) hxs
    rwa [hTsE] at this
  obtain ⟨n1, r0, ha⟩ := app_of_codeCS hO hC hbw1 hUe (trl_of_ibv hibW) ha
  obtain ⟨hr0, hth⟩ := (hvt.2.2 ws (args_of_intOrBool hxs (hib Ts hTsI))).answer hTW n1 r0 ha
  have hr0f : OfTy R.ctors R.sorts (.FunctionType Ts' (.RefinementType y B p)) r0 :=
    hr0
  obtain ⟨ps0, b0, e0, rfl⟩ : ∃ ps b e, r0 = .ClosureV ps b e := by
    cases hr0f; exact ⟨_, _, _, rfl⟩
  rw [appFun_app_classN hO hcdE hC hF (codesT_eq _ _ _) ⟨_, rfl⟩ ⟨Uz, hUe.trans hEe.symm, rfl⟩
    (by have h := tr_self_of_admissible hO.toSoundRest hvt.1; rw [hEr] at h; rw [hEe]; exact h)
    (fun xs0 hvr0 hxs0 => by
      rw [vks_unique_tys hK hxs0 hxs (cloFree_ib (hib Ts hTsI) hxs0)
        (vks_of_sat (fun T h => mapArg_ib (hib Ts hTsI T h))
          (fun x hx => notColl_of_cloFree (cloFree_ib (hib Ts hTsI) hxs0 x hx)) hvr0) hvk]
      exact relTs_of_trl (by rw [hTsE]; exact trl_of_ibv hibW))
    hvk (args_of_intOrBool hxs (hib Ts hTsI)) (trs_self_ib (hib Ts hTsI) hibW) ha .fn
    (by simp [NoCollR, NoColl])] at hw
  simp only [lowerR, lowerIn, wrapTy, lowerT, Result.Ok.injEq] at hw
  subst hw
  -- the application of its result
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasl : as.length = Ts'.length := by simpa using hlen
  obtain ⟨hys, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codesT cd)) (τ := L.τ) (fun a h => hvsI a (List.mem_cons_of_mem _ h))
    hTsI' hasl
  have ht0 := hth (have_types_intOrBool hO hTW hxs (hib Ts hTsI))
  (rw [(hTW.so hO).has_type] at ht0 <;> try twf)
  simp only [Bool.and_eq_true] at ht0
  have hf := ht0.1.2
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1, -⟩ := appFun_ok hv'
  rw [codesT_eq] at hw2
  cases hw2
  rw [vks_unique_tys hK hxs2 hys (cloFree_ib (hib Ts' hTsI') hxs2)
    (vks_of_sat (fun T h => mapArg_ib (hib Ts' hTsI' T h))
      (fun x hx => notColl_of_cloFree (cloFree_ib (hib Ts' hTsI') hxs2 x hx)) hvk2) hvk'] at ha1
  have hibA : List.Forall₂ IBV Ts' as := by
    have := ibv_erase_of_ofTy (by rw [hTsE']; exact hib Ts' hTsI') hys
    rwa [hTsE'] at this
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hC hbw2 hE2 hB (trl_of_ibv hibA) ha1
  have ht1 := fht_typed hO hTW hf (have_types_intOrBool hO hTW hys (hib Ts' hTsI')) ha1
  rw [appFun_app hO hK (codesT_eq _ _ _) ⟨_, rfl⟩ (fun _ hx => cloFree_ib (hib Ts' hTsI') hx)
    (fun T h => mapArg_ib (hib Ts' hTsI' T h))
    (det_codesC hO hC (codesT_eq _ _ _) ⟨_, hE2, rfl⟩ hB (trl_of_ibv hibA) ha1) hvk' (args_of_intOrBool hys (hib Ts' hTsI')) (trs_self_ib (hib Ts' hTsI') hibA) ha1 hr1] at hv'
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 (Result.Ok.inj hv').symm
  subst hvr
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ ht1).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine ⟨fun q h => (by cases h), fun _ => eval_pevalEB_holds ?_ p hp hev hw0⟩
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, hIB⟩
    simp only [selValsA_nil, List.nil_append, List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' = none := by
      rcases h : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' with _ | w
      · rfl
      · have := lookup_zip_mem h
        simp only [List.mem_map] at this
        obtain ⟨_, _, he⟩ := this
        exact absurd he.symm hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem plainTy_refInt (Ts : List Ty) (y : Id) (p : Expr) :
    plainTy (.FunctionType Ts (.RefinementType y .IntegerType p)) =
      .FunctionType (Ts.map baseTy) .IntegerType := by
  simp [plainTy, plainRes, baseTy, isFunArrow]

theorem plainTy_piInt (ps : List Param) (y : Id) (p : Expr) :
    plainTy (.PiType ps (.RefinementType y .IntegerType p)) =
      .FunctionType ((param_types ps).map baseTy) .IntegerType := by
  simp [plainTy, baseTy, isFunArrow]

mutual
/-- Values of types of `fieldPlain` have no function values in them, where the constructors are
of `ctorsPlain`. -/
theorem cloFree_fp {cs : List Constructor} {ss : List ADTSort} (hc : ctorsPlain cs ss = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → fieldPlain ss T = true → CloFree v
  | _, _, .int _, _ => .prim rfl
  | _, _, .bool _, _ => .prim rfl
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hcl hs hl hvs _ he, hp => by
    subst he
    cases tps with
    | cons _ _ => simp [fieldPlain] at hp
    | nil =>
    simp only [fieldPlain] at hp
    have htp : tparams = [] := List.eq_nil_of_length_eq_zero hl
    subst htp
    simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
    have hcm := (Inox.Simplified.lookup_ctor_mem hcl).1
    have hc' := List.all_eq_true.mp hc _ hcm
    simp only [hp, Bool.not_true, Bool.false_or] at hc'
    exact .adt (cloFrees_fp hc hvs hc')
  | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp | _, _, .refine _, hp
  | _, _, .fn, hp | _, _, .set _ _ _, hp | _, _, .map _ _ _ _ _ _, hp | _, _, .char _, hp
  | _, _, .unit, hp | _, _, .fp _ _, hp | _, _, .rm _, hp | _, _, .str _, hp
  | _, _, .tuple _, hp => by simp [fieldPlain] at hp
theorem cloFrees_fp {cs : List Constructor} {ss : List ADTSort} (hc : ctorsPlain cs ss = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (fs.all fun | .Param _ T => fieldPlain ss T) = true → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _ => fun _ h => by simp at h
  | _, _, .cons h hr, hp =>
    have hp' : _ ∧ _ := by simpa only [List.all_cons, Bool.and_eq_true] using hp
    have h1 := cloFree_fp hc h hp'.1
    have h2 := cloFrees_fp hc hr hp'.2
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, h2 x hx]
end

theorem cloFree_argOk0 {cs : List Constructor} {ss : List ADTSort} (hc : ctorsPlain cs ss = true)
    {T : Ty} {v : Value} (h : OfTy cs ss T v) (hT : argOk0 ss T = true) : CloFree v := by
  simp only [argOk0, Bool.or_eq_true] at hT
  rcases hT with hT | hT
  · exact cloFree_fp hc h hT
  · cases T <;> simp at hT
    cases h; exact .prim rfl

theorem cloFree_argOks0 {cs : List Constructor} {ss : List ADTSort} (hc : ctorsPlain cs ss = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (∀ f T, Param.Param f T ∈ fs → argOk0 ss T = true) → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _, _, h => by cases h
  | .Param f T :: _, _, .cons h hr, hT, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact cloFree_argOk0 hc h (hT f T List.mem_cons_self)
    · exact cloFree_argOks0 hc hr (fun f' T' h' => hT f' T' (List.mem_cons_of_mem _ h')) v hv

theorem cloFree_ofTysI {cs : List Constructor} {ss : List ADTSort} :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (∀ f T, Param.Param f T ∈ fs → T = .IntegerType) → ∀ v ∈ vs, CloFree v
  | _, _, .nil, _, _, h => by cases h
  | .Param f T :: _, _, .cons h hr, hT, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [hT f T List.mem_cons_self] at h
      cases h; exact .prim rfl
    · exact cloFree_ofTysI hr (fun f' T' h' => hT f' T' (List.mem_cons_of_mem _ h')) v hv

/-- Values of types of `argOk` have no function values in them. -/
theorem cloFree_argOk {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) (hT : argOk cs ss T = true) : CloFree v := by
  simp only [argOk, Bool.or_eq_true, Bool.and_eq_true] at hT
  rcases hT with hT | ⟨hc, hT | hT⟩
  · cases T <;> simp [isIntTup] at hT
    · cases h; exact .prim rfl
    · next Ts =>
      cases h with
      | tuple hv =>
        refine .tuple (cloFree_ofTysI hv fun f U hm => ?_)
        obtain ⟨U1, hU1, he⟩ := List.mem_map.mp hm
        simp only [Param.Param.injEq] at he
        obtain ⟨-, rfl⟩ := he
        have := hT U1 hU1
        revert this; cases U1 <;> simp
  · exact cloFree_argOk0 hc h hT
  · cases T <;> simp at hT
    next Ts =>
    cases h with
    | tuple hv =>
      refine .tuple (cloFree_argOks0 hc hv fun f U hm => ?_)
      obtain ⟨U1, hU1, he⟩ := List.mem_map.mp hm
      simp only [Param.Param.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hT _ hU1

/-- Values of types of `argOk` have no function values in them. -/
theorem cloFree_argOks {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, argOk cs ss T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cloFree_argOk h (hT T List.mem_cons_self)
    · exact cloFree_argOks (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

theorem vk_int {K : Id → Option Id} {C : Codes} {τ : List (Id × Id)} {i : Int} {a : Value}
    (h : VK K C (paramKind τ fg cg .IntegerType) (.IntV i) a) : a = .IntV i := by
  simp only [paramKind, paramKind0, wrapTy, fieldKindOfTy, VK] at h
  exact vr_prim h rfl

theorem vks_ints0 {K : Id → Option Id} {C : Codes} {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {ws ws' : List Value}, (∀ T ∈ Ts, T = .IntegerType) →
      (∀ u ∈ ws, ∃ i, u = .IntV i) → VKs K C (Ts.map (paramKind0 τ)) ws ws' → ws' = ws
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _, _, h => by simp [VKs] at h
  | [], _ :: _, _, _, _, h => by cases ‹List Value› <;> simp [VKs] at h
  | _ :: _, [], _, _, _, h => by cases ‹List Value› <;> simp [VKs] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [VKs] at h
  | T :: Ts, w :: ws, w' :: ws', hT, hw, h => by
    simp only [List.map_cons, VKs] at h
    rw [vks_ints0 (fun T h => hT T (List.mem_cons_of_mem _ h))
      (fun u h => hw u (List.mem_cons_of_mem _ h)) h.2]
    obtain ⟨i, rfl⟩ := hw w List.mem_cons_self
    have h1 := h.1
    rw [hT T List.mem_cons_self] at h1
    simp only [paramKind0, wrapTy, fieldKindOfTy, VK] at h1
    rw [vr_prim h1 rfl]

/-- The lowered arguments of the integer parameters and of the tuples of integers are the
values of the arguments. -/
theorem SameEl.eq_of_left {a b : Value} (h : SameEl a b) (hs : ∀ A xs, a ≠ .SetV A xs)
    (hm : ∀ A B xs d, a ≠ .MapV A B xs d) : b = a := by
  rcases h with rfl | ⟨A, xs, -, -, rfl, -, -⟩ | ⟨A, B, xs, d, -, -, -, rfl, -, -⟩
  · rfl
  · exact absurd rfl (hs A xs)
  · exact absurd rfl (hm A B xs d)

theorem vks_agree {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} : ∀ {ps : List Param} {xs as : List Value},
    List.Forall₂ (fun x T => OfTy cs ss T x) xs ((param_types ps).map baseTy) →
    (∃ as'', List.Forall₂ SameEl as'' as ∧
      VKs K C (((param_types ps).map baseTy).map (paramKind τ fg cg)) xs as'') →
    (param_ids ps).Nodup → ∀ x0, (x0 ∈ intsP ps ∨ ∃ k, (tupsOf ps).lookup x0 = some k) →
      ((param_ids ps).zip as).lookup x0 = ((param_ids ps).zip xs).lookup x0
  | [], _, _, _, _, _, _, _ => by simp [param_ids]
  | .Param z T :: ps, x :: xs, as, .cons hx hxs, ⟨as'', hse, hvk⟩, hnd, x0, hx0 => by
    cases hse with
    | nil => simp [param_types, VKs] at hvk
    | @cons a'' a as'' as hse1 hse =>
    simp only [param_types, List.map_cons, VKs] at hvk
    obtain ⟨hv1, hv2⟩ := hvk
    replace hv2 : ∃ as'', List.Forall₂ SameEl as'' as ∧
        VKs K C (((param_types ps).map baseTy).map (paramKind τ fg cg)) xs as'' := ⟨_, hse, hv2⟩
    simp only [param_ids, List.nodup_cons] at hnd
    simp only [param_ids, List.zip_cons_cons, List.lookup_cons]
    by_cases hxz : x0 = z
    · subst hxz
      simp only [beq_self_eq_true, Option.some.injEq]
      generalize hB : baseTy T = B at hx hv1
      rcases hx0 with hm | ⟨k, hk⟩
      · obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he
          rw [hB] at hb'
          subst hb'
          cases hx with
          | int i =>
            obtain rfl := vk_int hv1
            rw [hse1.eq_of_left (by intros; simp) (by intros; simp)]
        · exact absurd (Inox.Simplified.param_ids_mem hm') hnd.1
      · have ht : tupLen B = some k := by
          simp only [tupsOf, List.filterMap_cons, hB] at hk
          cases htl : tupLen B with
          | none =>
            rw [htl] at hk
            simp only [Option.map_none] at hk
            exact absurd (tupsOf_mem_ids (lookup_mem' hk)) hnd.1
          | some k' =>
            rw [htl] at hk
            simp only [Option.map_some, List.lookup_cons, beq_self_eq_true] at hk
            exact hk
        cases B <;> simp only [tupLen, reduceCtorEq] at ht
        next Ts =>
        split at ht
        · next hTs =>
          have hTs' : ∀ U ∈ Ts, U = .IntegerType := fun U hU => by
            have := List.all_eq_true.mp hTs U hU
            revert this; cases U <;> simp
          cases hx with
          | tuple hv =>
          obtain ⟨-, hwsI⟩ := ofTys_ints hv fun f U hm => by
            obtain ⟨U1, hU1, he⟩ := List.mem_map.mp hm
            simp only [Param.Param.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hTs' U1 hU1
          simp only [paramKind] at hv1
          obtain ⟨ws', rfl, hws⟩ := vk_tuple_inv hv1
          rw [hse1.eq_of_left (by intros; simp) (by intros; simp), vks_ints0 hTs' hwsI hws]
        · cases ht
    · simp only [show (x0 == z) = false from by simpa using hxz]
      refine vks_agree hxs hv2 hnd.2 x0 ?_
      rcases hx0 with hm | ⟨k, hk⟩
      · obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he; exact absurd rfl hxz
        · exact .inl (mem_intsP.mpr ⟨T', hm', hb'⟩)
      · refine .inr ⟨k, ?_⟩
        simp only [tupsOf, List.filterMap_cons] at hk
        revert hk
        cases tupLen (baseTy T) <;>
          simp [List.lookup_cons, show (x0 == z) = false from by simpa using hxz] <;> exact id
  | .Param _ _ :: _, [], _, h, _, _, _, _ => by cases h

/-- The refinement of the results of the applications of a function value of a dependent type of
parameters of `argOk` types (`Link.piRefM`) holds where its variable of the query is the code
of a value of the type: an application that has a value has that of the application of the value,
which is of the type of its result, where the refinements of the refined parameters hold. -/
theorem raOk_piRefM {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (_hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    {x g1 z : Id} {T : Ty} {e : AppRef} (he : L.piRefM R r x g1 T z = some e)
    (hxT0 : L.xTy R x = some (plainTy T))
    (hz : ∃ v U, lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧
        (erase U = erase T ∨ erase U = erase (L.dTy R g1)) ∧
        FunTypedE O R (tyEnv T bs0) T v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env [e] := by
  intro e' he'
  rw [List.mem_singleton] at he'
  subst he'
  unfold Link.piRefM at he
  split at he
  swap
  · cases he
  next ps0 y B p =>
  split at he
  swap
  · cases he
  next d p' hns hp' =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hp⟩, hpv⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hysn⟩, hsnd⟩, hsna⟩, hf1⟩, hg1⟩,
    hsg⟩ := hc
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  obtain ⟨hv, Uz, hz0, hUz, hvt⟩ := hz
  have hos := outerInts_spec (L := L) (R := R)
    (T := .PiType ps0 (.RefinementType y B p)) (avoid := "$code" :: param_ids ps0) ho
  generalize hOS : L.outerInts R (.PiType ps0 (.RefinementType y B p))
    ("$code" :: param_ids ps0) = os at hos hns hpv hsna ⊢
  have hon : ∀ o ∈ os.map (·.1), o ≠ "$code" ∧ o ∉ param_ids ps0 := by
    intro o ho'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
    have := (hos q hq).1
    simp only [List.mem_cons, not_or] at this
    exact this
  generalize tyEnv (.PiType ps0 (.RefinementType y B p)) bs0 = E at hvt hos
  obtain ⟨ρo, hρo, hEo⟩ := outerV_of _ (fun q hq => (hos q hq).2)
  refine ⟨⟨_, hz0⟩, ρo, hρo, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz0] at hw00
  cases hw00
  have hsg' := (hsg s hs).resolve_left (not_not.mpr hsn)
  obtain ⟨c, as, rfl, hc0⟩ : ∃ c as, vs = c :: as ∧ HasV (dataOf r) c .IntegerType := by
    unfold codeFirst at hsg'
    split at hsg'
    · next n0 rest hp =>
      rw [hp] at hvs
      cases hvs with
      | cons h1 _ => exact ⟨_, _, rfl, h1⟩
    · cases hsg'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hasV_int hc0
  simp only [trV] at htr'
  cases htr'
  have hxT : L.xTy R x = some (.FunctionType ((param_types ps0).map baseTy) B) := by
    rw [hxT0, plainTy_piIB _ _ _ hB]
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) B) :=
    sameApp_appTy hf1 hxT
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hUe : erase Uz = .FunctionType (erase_all (param_types ps0)) B := by
    rcases hUz with h | h <;> rw [h]
    · simp only [erase, Inox.QEquiv.erase_params_eq_all, hBe]
    · simp only [Link.dTy, hg0T, Option.getD_some, erase, erase_all_baseTy, hBe]
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2A, ⟨fuel1, ha1⟩, hr1, hlow, hxs2S⟩ := appFun_okA hv'
  have hxs2 := args_ofTy hxs2A
  rw [codesT_eq] at hw2
  cases hw2
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hC hbw2 hUe hB
    (by have := trl_of_forall2 hxs2S; rwa [erase_all_baseTy] at this) ha1
  have hys := ofTys_of_base hxs2
  have ht1 := ((hvt.2.2 xs2 (argOfs_of_base hxs2A)).answer hTW fuel1 r1 ha1).2
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 hlow
  subst hvr
  -- the values of the arguments
  have hlen' : as.length = (param_ids ps0).length := by simpa using hlen
  have hTup := tup_args hxs2 hnd
  have hInt : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      x0 ∈ intsP ps0 → ∃ i, w = .IntV i := fun x0 w h =>
    (args_shapeO hxs2 hnd x0 w h).1
  have hagr := vks_agree hxs2 hvk2 hnd
  simp only [List.zip_cons_cons]
  generalize hsl : selsOf (tupsOf ps0) = sl at hns hp' hpv hysn hsnd hsna ⊢
  generalize hρx : (("$code", Value.IntV (cd Uz hv)) :: (param_ids ps0).zip as) = ρx
  have hρxp : ∀ x0, x0 ≠ "$code" → ρx.lookup x0 = ((param_ids ps0).zip as).lookup x0 := by
    intro x0 h0
    rw [← hρx]
    simp [List.lookup_cons, show (x0 == "$code") = false from by simpa using h0]
  have hnc : ∀ x0, x0 ∈ param_ids ps0 → x0 ≠ "$code" := fun x0 h he => hcn (he ▸ h)
  generalize hl : selValsA sl ρx = l
  have hVk : ∀ e p, selV1 ρx e = some p → p.1 = e.1 := by
    intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
  have hsel : ∀ n0, n0 ∈ sl.map (·.1) → ∃ z0 k0 j, (tupsOf ps0).lookup z0 = some k0 ∧ j < k0 ∧
      n0 = selNm z0 (j + 1) ∧ (n0, z0, j) ∈ sl := by
    intro n0 hn0
    obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hn0
    have hm' := hm
    rw [← hsl] at hm'
    obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm'
    exact ⟨z1, k1, j1, tupsOf_lookup hnd hk1, hj1, rfl, hm⟩
  have hl1 : ∀ z0 k0, (tupsOf ps0).lookup z0 = some k0 → ∀ ws,
      ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) → ∀ j, j < k0 →
      l.lookup (selNm z0 (j + 1)) = ws[j]? := by
    intro z0 k0 hk ws hws j hj
    rw [← hl, lookup_selVals hsnd (by rw [← hsl]; exact mem_selsOf'.mpr ⟨k0, lookup_mem' hk, hj, rfl⟩)]
    simp only [selV1]
    rw [hρxp z0 (hnc z0 (lookup_zip_mem hws)), hagr z0 (.inr ⟨k0, hk⟩), hws]
    simp [Option.map_map, Function.comp_def]
  have hl2 : ∀ x0, x0 ∉ sl.map (·.1) → l.lookup x0 = none := by
    intro x0 hx; rw [← hl]; exact lookup_filterMap_none hVk hx
  -- a component of a tuple argument is an integer, which `l` gives it
  have hlv : ∀ n0, n0 ∈ sl.map (·.1) → ∃ i, l.lookup n0 = some (.IntV i) := by
    intro n0 hn0
    obtain ⟨z0, k0, j, hk, hj, rfl, -⟩ := hsel n0 hn0
    obtain ⟨ws, hws, hwl, hwI⟩ := hTup z0 k0 hk
    obtain ⟨w, hw⟩ : ∃ w, ws[j]? = some w :=
      ⟨ws[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨i, rfl⟩ := hwI w (List.mem_of_getElem? hw)
    exact ⟨i, by rw [hl1 z0 k0 hk ws hws j hj, hw]⟩
  -- the variables of the components in an environment of the tuples
  have hzE : ∀ (env1 : Env) (zq : List (Id × Nat)), (∀ zk ∈ zq, zk ∈ tupsOf ps0) →
      (∀ z0 ws, (∃ k0, (z0, k0) ∈ zq) → ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) →
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws)) →
      ∀ z0 k0, zq.lookup z0 = some k0 → ∃ ws,
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws) ∧
        ∀ i : Int, 1 ≤ i → i ≤ k0 →
          lookup_var (env_vars (.Env (env_types env1)
            (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env1))))
            (selNm z0 i.toNat) = nth ws i := by
    intro env1 zq hzq h1 z0 k0 hk
    have hm := lookup_mem' hk
    have hk' := tupsOf_lookup hnd (hzq _ hm)
    obtain ⟨ws, hws, hwl, -⟩ := hTup z0 k0 hk'
    refine ⟨ws, h1 z0 ws ⟨k0, hm⟩ hws, fun i i1 i2 => ?_⟩
    obtain ⟨w, hw, hn⟩ := nth_some ws i i1 (by rw [hwl]; exact i2)
    rw [hn]
    have hi : i.toNat = (i - 1).toNat + 1 := by omega
    rw [hi]
    simp only [env_vars]
    exact lookup_binds_some (by rw [hl1 z0 k0 hk' ws hws _ (by omega)]; exact hw)
  -- the predicate of the refined parameter, of the parameters `ys`, where there is one
  have hdx : ∀ q ys, piOkM R ps0 (sl.map (·.1)) (os.map (·.1)) ys q = true →
      (∀ y0 ∈ ys, ∃ w, ((param_ids ps0).zip xs2).lookup y0 = some w) →
      ∃ q', rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
    intro q ys hq hys
    unfold piOkM at hq
    split at hq
    swap
    · cases hq
    next q' hq' =>
    refine ⟨q', hq', ?_⟩
    have hin : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x0 ∈ intsOf ps0 ys ++ (selsOf (zsIn (tupsOf ps0) ys)).map (·.1) ++
          os.map (·.1), ∃ j, ((l ++ ρx) ++ ρo).lookup x0 = some (.IntV j) ∧
            lookup_var (env_vars (.Env (env_types env')
              (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env')))) x0 =
              .Ok (.IntV j) := by
      intro env' h1 h2 x0 hx0
      simp only [List.mem_append] at hx0
      rcases hx0 with (hx0 | hx0) | hx0
      · -- an integer parameter
        simp only [intsOf, List.mem_filter, decide_eq_true_eq] at hx0
        obtain ⟨hx0, hnt⟩ := hx0
        obtain ⟨w, hw⟩ := hys x0 hx0
        obtain ⟨i, rfl⟩ := hInt x0 w hw hnt
        have hmem := lookup_zip_mem hw
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).1.2 hmem
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 (hnc x0 hmem),
            hagr x0 (.inl hnt), hw]
          rfl
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact h1 x0 _ hx0 hw
      · -- a component of a tuple
        obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hx0
        obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm
        simp only [zsIn, List.mem_filter] at hk1
        have hn : selNm z1 (j1 + 1) ∈ sl.map (·.1) := by
          rw [← hsl]
          exact List.mem_map.mpr ⟨_, mem_selsOf'.mpr ⟨k1, hk1.1, hj1, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := hlv _ hn
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hi]; rfl
        · simp only [env_vars]; exact lookup_binds_some hi
      · -- an integer variable of the input
        obtain ⟨j, hj, hEj⟩ := hEo x0 hx0
        obtain ⟨h1', h2'⟩ := hon x0 hx0
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).2 hx0
        refine ⟨j, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 h1',
            lookup_zip_none h2']
          exact hj
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact (h2 x0 h2').trans hEj
    have hall : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∃ b, pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
          ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
      intro env' h1 h2
      obtain ⟨b, hb, eb⟩ := pDomIn_eval (O := O) (cs := R.ctors) (ss := R.sorts)
        (is := R.interps) (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (ft := if R.total then .TotalFunctions else .PartialFunctions) (hin env' h1 h2) q' hq
      refine ⟨b, hb, fun fuel hf => ?_⟩
      rw [← eval_rwT (O := O) (P := R.program) (fuel := fuel) (env1 := env')
        (env2 := .Env (env_types env')
          (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env'))) rfl
        (fun x0 hx0 => by simp only [env_vars]; exact lookup_binds_none (hl2 x0 hx0))
        (hzE env' _ (fun zk hzk => (List.mem_filter.mp hzk).1)
          (fun z0 ws ⟨k0, hk0⟩ hws => h1 z0 _ (of_decide_eq_true (List.mem_filter.mp hk0).2)
            hws)) q q' hq']
      exact eb fuel hf
    obtain ⟨b, hb, -⟩ := hall (.Env [] (append_env
        (((param_ids ps0).zip xs2).map fun xv => .Binding xv.1 xv.2) E))
      (fun x0 w _ hw => by simpa [env_vars] using lookup_binds_some hw)
      (fun o ho' => by simpa [env_vars] using lookup_binds_none (lookup_zip_none ho'))
    refine ⟨b, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := hall env' h1 h2
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  have hsB : List.Forall₂ (fun a T => ArgOf O R a (baseTy T)) xs2 (param_types ps0) :=
    List.forall₂_map_right_iff.mp hxs2A
  obtain ⟨hds, hhv⟩ := piNamesT_spec hO hTW (A := ArgOf O R)
    (fun T h => ⟨fun _ _ ha => has_type_argOkF hO hTW h ha, argOkF_base h⟩) hns hsB
    hnd (fun _ h => by cases h)
  have hdb : ∀ x0 q0 ys, (x0, q0, ys) ∈ d → ∃ q',
      rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q0 = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q0 = .Ok (.BoolV b) := by
    intro x0 q0 ys hm
    obtain ⟨hok, hys⟩ := hds x0 q0 ys hm
    exact hdx q0 ys hok (fun y0 h => (hys y0 h).resolve_left (by simp))
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain rfl := andD_some hq
    rw [pevalE_and]
    apply pevalAnd_bool
    intro e he
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨x0, q0, ys⟩, hm, hr⟩ := List.mem_filterMap.mp hq'
    obtain ⟨q'', hq'', b, hb, -⟩ := hdb x0 q0 ys hm
    simp only at hr
    rw [hq''] at hr
    cases hr
    exact ⟨b, hb⟩
  have key : ∀ X : List Expr, (∀ q, andD X = some q →
      pevalE ((l ++ ρx) ++ ρo) q = some (.BoolV true)) →
      ∀ e ∈ X, pevalE ((l ++ ρx) ++ ρo) e = some (.BoolV true) := fun X h e he =>
    pevalAnd_true (by rw [← pevalE_and]; exact h _ (andD_ne (List.ne_nil_of_mem he))) e he
  have hht : O.params_have_types R.program (.Env [] E) xs2 ps0 = true := by
    refine hhv E fun x0 q0 ys hm env' h1 h2 => ?_
    obtain ⟨q', hq', b, hb, eb⟩ := hdb x0 q0 ys hm
    have hbt := key _ hprem (inlineP R.funs q')
      (List.mem_map.mpr ⟨q', List.mem_filterMap.mpr ⟨(x0, q0, ys), hm, hq'⟩, rfl⟩)
    rw [hb] at hbt
    simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
    subst hbt
    exact ⟨1, eb env' h1 h2 1 (by omega)⟩
  -- the refinement of the result
  obtain ⟨bs, hbs, htr⟩ := ht1 hht
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ htr).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  generalize hE3 : env_bind (Env.Env [] (append_env bs E)) y r1 = env3 at hev
  have h3y : lookup_var (env_vars env3) y = .Ok r1 := by
    rw [← hE3]; simp [env_bind, env_vars, lookup_var]
  have h3o : ∀ o, o ≠ y → lookup_var (env_vars env3) o = lookup_var (append_env bs E) o := by
    intro o h1
    rw [← hE3]
    simp only [env_bind, env_vars]
    rw [lookup_var]
    split
    · next h => exact absurd (by simpa using h) h1
    · rfl
  have hbsz : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      lookup_var bs x0 = .Ok w := by
    intro x0 w hw
    obtain ⟨w', hw'⟩ := bind_all_mem hbs (lookup_zip_mem hw)
    obtain ⟨hz', -, -⟩ := bind_all_lookup hbs hw'
    rw [hw] at hz'
    cases hz'
    exact hw'
  have h3p : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      lookup_var (env_vars env3) x0 = .Ok w := by
    intro x0 w hw
    have hxy : x0 ≠ y := fun he => hy2 (he ▸ lookup_zip_mem hw)
    rw [h3o x0 hxy]
    exact lookup_append_env_ok (hbsz x0 w hw)
  let env4 : Env := .Env (env_types env3)
    (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env3))
  have hev4 : eval O R.program true fuel env4 p' = .Ok w0 := by
    rw [eval_rwT (env1 := env3) (env2 := env4) rfl
      (fun x0 hx0 => by simp only [env4, env_vars]; exact lookup_binds_none (hl2 x0 hx0))
      (hzE env3 (tupsOf ps0) (fun _ h => h) (fun z0 ws _ hws => h3p z0 _ hws)) p p' hp']
    exact hev
  refine eval_pevalA_holds p' hp ?_ hev4 hw0
  intro x' hx'v w hx
  by_cases hxs : x' ∈ sl.map (·.1)
  · obtain ⟨i, hi⟩ := hlv x' hxs
    have hx4 : lookup_var (env_vars env4) x' = .Ok (.IntV i) := by
      simp only [env4, env_vars]; exact lookup_binds_some hi
    rw [hx4] at hx
    cases hx
    exact ⟨by rw [List.lookup_append, List.lookup_append, hi]; rfl, .inl ⟨i, rfl⟩⟩
  have hx3 : lookup_var (env_vars env3) x' = .Ok w := by
    rw [← hx]; simp only [env4, env_vars]; exact (lookup_binds_none (hl2 x' hxs)).symm
  by_cases hxy : x' = y
  · subst hxy
    rw [h3y] at hx3
    cases hx3
    refine ⟨?_, hIB⟩
    rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ hy1, lookup_zip_none hy2]
    simp
  rw [h3o x' hxy] at hx3
  rcases lookup_append_env hx3 with hb | ⟨hnb, hE'⟩
  · obtain ⟨hzl, hmem, -⟩ := bind_all_lookup hbs hb
    rcases hpv x' hx'v with h | h | h | h
    · exact absurd h hxy
    · refine ⟨?_, .inl (hInt x' w hzl h)⟩
      rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ (hnc _ hmem),
        hagr x' (.inl h), hzl]
      rfl
    · exact absurd h hxs
    · exact absurd hmem (hon x' h).2
  · have hnp : x' ∉ param_ids ps0 := fun hmem => by
      obtain ⟨w', hw'⟩ := bind_all_mem hbs hmem
      exact hnb w' hw'
    rcases hpv x' hx'v with h | h | h | h
    · exact absurd h hxy
    · exact absurd (intsP_mem_ids h) hnp
    · exact absurd h hxs
    · obtain ⟨j, hj, hEj⟩ := hEo x' h
      rw [hEj] at hE'
      cases hE'
      refine ⟨?_, .inl ⟨j, rfl⟩⟩
      rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ (hon x' h).1,
        lookup_zip_none hnp]
      simp only [Option.none_or, List.lookup_cons, show (x' == y) = false from by simpa using hxy]
      exact hj

/-- What `raOk_fnRefM` asks of a result `v` of the function `g1` of the refinement `e` of
`Link.fnRefM`, at the code of the value `hv` of the variable and the arguments `as`: the
predicates of the parameters have values, and where they hold, the refinement holds of `v`. They
don't mention the first parameter, so that it may have any value `c`. -/
theorem fnRefM_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) {bs0 : List Binding}
    {x g1 z : Id} {T : Ty} {e : AppRef} (he : L.fnRefM R r x g1 T z = some e)
    (hxT0 : L.xTy R x = some (plainTy T)) {hv : Value}
    (hvt : FunTypedE O R (tyEnv T bs0) T hv) {gh : List Value → Result Value}
    (hgh : appGraph cd O R L (codesT cd) (dataOf r) g1 = some gh) {c : Value} {as : List Value} {v : Value}
    {U : Ty} (hv' : gh (.IntV (cd U hv) :: as) = .Ok v)
    (hUz : erase U = erase T ∨ erase U = erase (L.dTy R g1)) (hlen : (c :: as).length = e.xs.length) :
    (∀ q, e.d = some q → ∃ b,
      pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ []) q =
        some (.BoolV b)) ∧
    ((∀ q, e.d = some q →
        pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ []) q =
          some (.BoolV true)) →
      pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ (e.y, v) :: [])
        e.p = some (.BoolV true)) := by
  unfold Link.fnRefM at he
  split at he
  swap
  · cases he
  next Ts y B p =>
  split at he
  swap
  · cases he
  next d hns =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hcl⟩, hp⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hysn⟩, hsnd⟩, hsna⟩, hf1⟩, hg1⟩,
    hsg⟩ := hc
  have hTs := fnPsAux_types 0 Ts
  generalize fnPsAux 0 Ts = ps0 at hns hy2 hcn hnd hysn hsnd hsna hTs hlen ⊢
  subst hTs
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  generalize hE0 : ([] : List Binding) = E at hvt
  generalize hρo0 : ([] : List (Id × Value)) = ρo
  have hxT : L.xTy R x = some (.FunctionType ((param_types ps0).map baseTy) B) := by
    rw [hxT0, plainTy_refIB _ _ _ hB]
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) B) :=
    sameApp_appTy hf1 hxT
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hUe : erase U = .FunctionType (erase_all (param_types ps0)) B := by
    rcases hUz with h | h <;> rw [h]
    · simp only [erase, hBe]
    · simp only [Link.dTy, hg0T, Option.getD_some, erase, erase_all_baseTy, hBe]
  simp only [appGraph, hg0T, Option.some.injEq] at hgh
  subst hgh
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2A, ⟨fuel1, ha1⟩, hr1, hlow, hxs2S⟩ := appFun_okA hv'
  have hxs2 := args_ofTy hxs2A
  rw [codesT_eq] at hw2
  cases hw2
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hC hbw2 hUe hB
    (by have := trl_of_forall2 hxs2S; rwa [erase_all_baseTy] at this) ha1
  have hys := ofTys_of_base hxs2
  have ht1 := ((hvt.2.2 xs2 (argOfs_of_base hxs2A)).answer hTW fuel1 r1 ha1).2
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 hlow
  subst hvr
  -- the values of the arguments
  have hlen' : as.length = (param_ids ps0).length := by simpa using hlen
  have hTup := tup_args hxs2 hnd
  have hInt : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      x0 ∈ intsP ps0 → ∃ i, w = .IntV i := fun x0 w h =>
    (args_shapeO hxs2 hnd x0 w h).1
  have hagr := vks_agree hxs2 hvk2 hnd
  simp only [List.zip_cons_cons]
  generalize hsl : selsOf (tupsOf ps0) = sl at hns hysn hsnd hsna ⊢
  generalize hρx : (("$code", c) :: (param_ids ps0).zip as) = ρx
  have hρxp : ∀ x0, x0 ≠ "$code" → ρx.lookup x0 = ((param_ids ps0).zip as).lookup x0 := by
    intro x0 h0
    rw [← hρx]
    simp [List.lookup_cons, show (x0 == "$code") = false from by simpa using h0]
  have hnc : ∀ x0, x0 ∈ param_ids ps0 → x0 ≠ "$code" := fun x0 h he => hcn (he ▸ h)
  generalize hl : selValsA sl ρx = l
  have hVk : ∀ e p, selV1 ρx e = some p → p.1 = e.1 := by
    intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
  have hsel : ∀ n0, n0 ∈ sl.map (·.1) → ∃ z0 k0 j, (tupsOf ps0).lookup z0 = some k0 ∧ j < k0 ∧
      n0 = selNm z0 (j + 1) ∧ (n0, z0, j) ∈ sl := by
    intro n0 hn0
    obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hn0
    have hm' := hm
    rw [← hsl] at hm'
    obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm'
    exact ⟨z1, k1, j1, tupsOf_lookup hnd hk1, hj1, rfl, hm⟩
  have hl1 : ∀ z0 k0, (tupsOf ps0).lookup z0 = some k0 → ∀ ws,
      ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) → ∀ j, j < k0 →
      l.lookup (selNm z0 (j + 1)) = ws[j]? := by
    intro z0 k0 hk ws hws j hj
    rw [← hl, lookup_selVals hsnd (by rw [← hsl]; exact mem_selsOf'.mpr ⟨k0, lookup_mem' hk, hj, rfl⟩)]
    simp only [selV1]
    rw [hρxp z0 (hnc z0 (lookup_zip_mem hws)), hagr z0 (.inr ⟨k0, hk⟩), hws]
    simp [Option.map_map, Function.comp_def]
  have hl2 : ∀ x0, x0 ∉ sl.map (·.1) → l.lookup x0 = none := by
    intro x0 hx; rw [← hl]; exact lookup_filterMap_none hVk hx
  -- a component of a tuple argument is an integer, which `l` gives it
  have hlv : ∀ n0, n0 ∈ sl.map (·.1) → ∃ i, l.lookup n0 = some (.IntV i) := by
    intro n0 hn0
    obtain ⟨z0, k0, j, hk, hj, rfl, -⟩ := hsel n0 hn0
    obtain ⟨ws, hws, hwl, hwI⟩ := hTup z0 k0 hk
    obtain ⟨w, hw⟩ : ∃ w, ws[j]? = some w :=
      ⟨ws[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨i, rfl⟩ := hwI w (List.mem_of_getElem? hw)
    exact ⟨i, by rw [hl1 z0 k0 hk ws hws j hj, hw]⟩
  -- the variables of the components in an environment of the tuples
  have hzE : ∀ (env1 : Env) (zq : List (Id × Nat)), (∀ zk ∈ zq, zk ∈ tupsOf ps0) →
      (∀ z0 ws, (∃ k0, (z0, k0) ∈ zq) → ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) →
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws)) →
      ∀ z0 k0, zq.lookup z0 = some k0 → ∃ ws,
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws) ∧
        ∀ i : Int, 1 ≤ i → i ≤ k0 →
          lookup_var (env_vars (.Env (env_types env1)
            (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env1))))
            (selNm z0 i.toNat) = nth ws i := by
    intro env1 zq hzq h1 z0 k0 hk
    have hm := lookup_mem' hk
    have hk' := tupsOf_lookup hnd (hzq _ hm)
    obtain ⟨ws, hws, hwl, -⟩ := hTup z0 k0 hk'
    refine ⟨ws, h1 z0 ws ⟨k0, hm⟩ hws, fun i i1 i2 => ?_⟩
    obtain ⟨w, hw, hn⟩ := nth_some ws i i1 (by rw [hwl]; exact i2)
    rw [hn]
    have hi : i.toNat = (i - 1).toNat + 1 := by omega
    rw [hi]
    simp only [env_vars]
    exact lookup_binds_some (by rw [hl1 z0 k0 hk' ws hws _ (by omega)]; exact hw)
  -- the predicate of the refined parameter, of the parameters `ys`, where there is one
  have hdx : ∀ q ys, piOkM R ps0 (sl.map (·.1)) [] ys q = true →
      (∀ y0 ∈ ys, ∃ w, ((param_ids ps0).zip xs2).lookup y0 = some w) →
      ∃ q', rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
    intro q ys hq hys
    unfold piOkM at hq
    split at hq
    swap
    · cases hq
    next q' hq' =>
    refine ⟨q', hq', ?_⟩
    have hin : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x0 ∈ intsOf ps0 ys ++ (selsOf (zsIn (tupsOf ps0) ys)).map (·.1) ++
          [], ∃ j, ((l ++ ρx) ++ ρo).lookup x0 = some (.IntV j) ∧
            lookup_var (env_vars (.Env (env_types env')
              (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env')))) x0 =
              .Ok (.IntV j) := by
      intro env' h1 h2 x0 hx0
      simp only [List.mem_append] at hx0
      rcases hx0 with (hx0 | hx0) | hx0
      · -- an integer parameter
        simp only [intsOf, List.mem_filter, decide_eq_true_eq] at hx0
        obtain ⟨hx0, hnt⟩ := hx0
        obtain ⟨w, hw⟩ := hys x0 hx0
        obtain ⟨i, rfl⟩ := hInt x0 w hw hnt
        have hmem := lookup_zip_mem hw
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).2 hmem
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 (hnc x0 hmem),
            hagr x0 (.inl hnt), hw]
          rfl
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact h1 x0 _ hx0 hw
      · -- a component of a tuple
        obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hx0
        obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm
        simp only [zsIn, List.mem_filter] at hk1
        have hn : selNm z1 (j1 + 1) ∈ sl.map (·.1) := by
          rw [← hsl]
          exact List.mem_map.mpr ⟨_, mem_selsOf'.mpr ⟨k1, hk1.1, hj1, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := hlv _ hn
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hi]; rfl
        · simp only [env_vars]; exact lookup_binds_some hi
      · simp at hx0
    have hall : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∃ b, pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
          ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
      intro env' h1 h2
      obtain ⟨b, hb, eb⟩ := pDomIn_eval (O := O) (cs := R.ctors) (ss := R.sorts)
        (is := R.interps) (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (ft := if R.total then .TotalFunctions else .PartialFunctions) (hin env' h1 h2) q' hq
      refine ⟨b, hb, fun fuel hf => ?_⟩
      rw [← eval_rwT (O := O) (P := R.program) (fuel := fuel) (env1 := env')
        (env2 := .Env (env_types env')
          (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env'))) rfl
        (fun x0 hx0 => by simp only [env_vars]; exact lookup_binds_none (hl2 x0 hx0))
        (hzE env' _ (fun zk hzk => (List.mem_filter.mp hzk).1)
          (fun z0 ws ⟨k0, hk0⟩ hws => h1 z0 _ (of_decide_eq_true (List.mem_filter.mp hk0).2)
            hws)) q q' hq']
      exact eb fuel hf
    obtain ⟨b, hb, -⟩ := hall (.Env [] (append_env
        (((param_ids ps0).zip xs2).map fun xv => .Binding xv.1 xv.2) E))
      (fun x0 w _ hw => by simpa [env_vars] using lookup_binds_some hw)
      (fun o ho' => by simpa [env_vars] using lookup_binds_none (lookup_zip_none ho'))
    refine ⟨b, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := hall env' h1 h2
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  have hsB : List.Forall₂ (fun a T => ArgOf O R a (baseTy T)) xs2 (param_types ps0) :=
    List.forall₂_map_right_iff.mp hxs2A
  obtain ⟨hds, hhv⟩ := piNamesT_spec1 hO hTW (A := ArgOf O R)
    (fun T h => ⟨fun _ _ ha => has_type_argOkF hO hTW h ha, argOkF_base h⟩) hns hsB
    hnd
  have hdb : ∀ x0 q0 ys, (x0, q0, ys) ∈ d → ∃ q',
      rwT (zsIn (tupsOf ps0) (ys.take 1)) (sl.map (·.1)) q0 = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ w, ((param_ids ps0).zip xs2).lookup x0 = some w → ∀ fuel, 0 < fuel →
        eval O R.program true fuel (env_bind (.Env [] E) x0 w) q0 = .Ok (.BoolV b) := by
    intro x0 q0 ys hm
    obtain ⟨hok, hys1, w0, hw0⟩ := hds x0 q0 ys hm
    obtain ⟨q', hq', b, hb, eb⟩ := hdx q0 (ys.take 1) hok (fun y0 h => by
      rw [hys1, List.mem_singleton] at h
      subst h
      exact ⟨w0, hw0⟩)
    refine ⟨q', hq', b, hb, fun w hw fuel hf => eb _ (fun x1 w1 hx1 hw1 => ?_) (fun o ho => ?_) fuel hf⟩
    · rw [hys1, List.mem_singleton] at hx1
      subst hx1
      rw [hw] at hw1
      cases hw1
      simp [env_bind, env_vars, lookup_var]
    · have hox : o ≠ x0 := fun he => ho (he ▸ lookup_zip_mem hw)
      simp [env_bind, env_vars, lookup_var, hox]
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain rfl := andD_some hq
    rw [pevalE_and]
    apply pevalAnd_bool
    intro e he
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨x0, q0, ys⟩, hm, hr⟩ := List.mem_filterMap.mp hq'
    obtain ⟨q'', hq'', b, hb, -⟩ := hdb x0 q0 ys hm
    simp only at hr
    rw [hq''] at hr
    cases hr
    exact ⟨b, hb⟩
  have key : ∀ X : List Expr, (∀ q, andD X = some q →
      pevalE ((l ++ ρx) ++ ρo) q = some (.BoolV true)) →
      ∀ e ∈ X, pevalE ((l ++ ρx) ++ ρo) e = some (.BoolV true) := fun X h e he =>
    pevalAnd_true (by rw [← pevalE_and]; exact h _ (andD_ne (List.ne_nil_of_mem he))) e he
  have hht : O.have_types R.program (.Env [] E) xs2 (param_types ps0) = true := by
    refine hhv E fun x0 q0 ys hm w hw => ?_
    obtain ⟨q', hq', b, hb, eb⟩ := hdb x0 q0 ys hm
    have hbt := key _ hprem (inlineP R.funs q')
      (List.mem_map.mpr ⟨q', List.mem_filterMap.mpr ⟨(x0, q0, ys), hm, hq'⟩, rfl⟩)
    rw [hb] at hbt
    simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
    subst hbt
    exact ⟨1, eb w hw 1 (by omega)⟩
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ (ht1 hht)).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine eval_pevalEB_holds ?_ p hp hev hw0
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, hIB⟩
    rw [List.lookup_append, List.lookup_append, hl2 _ hysn, hρxp _ hy1, lookup_zip_none hy2]
    simp
  · next hxy =>
    rw [← hE0] at hx
    simp [lookup_var] at hx


/-- The shape of the refinements of `Link.fnRefM`: of the calls of `g1`, whose first parameter,
the code, is `x`, from the variable `z` of the query, with no other variables of the query, at a
function of the type of `x` that the functions of the query of its name take codes first. -/
theorem fnRefM_shape {L : Link} {R : InputRead} {r : TermSteps} {x g1 z : Id} {T : Ty}
    {e : AppRef} (he : L.fnRefM R r x g1 T z = some e) (hxT0 : L.xTy R x = some (plainTy T)) :
    e.g = g1 ∧ e.xs = "$code" :: e.xs.tail ∧ e.x = "$code" ∧ e.hs = [] ∧ e.z = z ∧ e.os = [] ∧
      (∀ s ∈ sigsR r, s.name ≠ g1 ∨ codeFirst s = true) ∧
      (∃ Ts B, intOrBool B = true ∧ L.appTy R g1 = some (.FunctionType Ts B)) ∧
      isFunTy (plainTy T) = true ∧ isFnTy T = true := by
  unfold Link.fnRefM at he
  split at he
  swap
  · cases he
  next Ts y B p =>
  split at he
  swap
  · cases he
  next d hns =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hf1⟩, -⟩, hsg⟩ := hc
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  rw [fnPsAux_types] at hbase
  have hfun : isFunTy (plainTy (.FunctionType Ts (.RefinementType y B p))) = true := by
    rw [plainTy_refIB _ _ _ hB]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    refine .inl (.inl ⟨fun T hT => ?_, by revert hB; cases B <;> simp [intOrBool]⟩)
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    have := hbase T0 hT0
    revert this
    cases baseTy T0 <;> simp [argOkF, fnArgOk, argOk, isIntTup, argOk0, fieldPlain, primArg]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun s hs => ?_,
    ⟨_, B, hB, sameApp_appTy hf1 (by rw [hxT0, plainTy_refIB _ _ _ hB])⟩, hfun, rfl⟩
  rcases hsg s hs with h | h
  · exact .inl h
  · exact .inr h

/-- The refinement of the results of the applications of a function value of a type of
parameters of `argOk` types (`Link.fnRefM`) holds where its variable of the query is the code
of a value of the type: an application that has a value has that of the application of the value,
which is of the type of its result, where the refinements of the refined parameters hold. -/
theorem raOk_fnRefM {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (_hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    {x g1 z : Id} {T : Ty} {e : AppRef} (he : L.fnRefM R r x g1 T z = some e)
    (hxT0 : L.xTy R x = some (plainTy T))
    (hz : ∃ v U, lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧
        (erase U = erase T ∨ erase U = erase (L.dTy R g1)) ∧
        FunTypedE O R (tyEnv T bs0) T v) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env [e] := by
  intro e' he'
  rw [List.mem_singleton] at he'
  subst he'
  obtain ⟨hv, Uz, hz0, hUz, hvt⟩ := hz
  obtain ⟨hg, hxs, hx, hhs, hz', hos, hsg, ⟨Ts, B, -, hgT⟩, -⟩ := fnRefM_shape he hxT0
  refine ⟨⟨_, hz' ▸ hz0⟩, [], by rw [hos]; exact List.Forall₂.nil, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  rw [hhs] at hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz', hz0] at hw00
  cases hw00
  have hsg' := (hsg s hs).resolve_left (not_not.mpr (hsn.trans hg))
  obtain ⟨c, as, rfl, hc0⟩ : ∃ c as, vs = c :: as ∧ HasV (dataOf r) c .IntegerType := by
    unfold codeFirst at hsg'
    split at hsg'
    · next n0 rest hp =>
      rw [hp] at hvs
      cases hvs with
      | cons h1 _ => exact ⟨_, _, rfl, h1⟩
    · cases hsg'
  rw [hxs, hx] at hw'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hasV_int hc0
  simp only [trV] at htr'
  cases htr'
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn, hg] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  have hgh : appGraph cd O R L (codesT cd) (dataOf r) g1 =
      some (appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts B) := by
    simp only [appGraph, hgT]
  rw [fcall_graph hgh hn0] at hv'
  exact fnRefM_res hO hC hTW he hxT0 hvt hgh hv' hUz hlen

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types. -/
theorem raOk_link1 {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefs1 R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hg1⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hpr := he'
  unfold Link.fnRefM at hpr
  split at hpr
  swap
  · cases hpr
  next Ts' y B p =>
  split at hpr
  swap
  · cases hpr
  next d hns =>
  split at hpr
  swap
  · cases hpr
  next hc =>
  simp only [Bool.and_eq_true] at hc
  have hB := hc.1.1.1.1.1.1.1.1.1.1.1.1
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  rw [fnPsAux_types] at hbase
  have hfun : isFunTy (plainTy (.FunctionType Ts' (.RefinementType y B p))) = true := by
    rw [plainTy_refIB _ _ _ hB]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    refine .inl (.inl ⟨fun T hT => ?_, by revert hB; cases B <;> simp [intOrBool]⟩)
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    have := hbase T0 hT0
    revert this
    cases baseTy T0 <;> simp [argOkF, fnArgOk, argOk, isIntTup, argOk0, fieldPlain, primArg]
  obtain ⟨v, hz1, hz2⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  exact raOk_fnRefM hO hC hTW hK he' (xTy_fv (fvTy_var hvT))
    ⟨v, _, hz1, .inr (by simp only [Link.xCodeTy, hg1]), hz2⟩ e List.mem_cons_self


/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_linkPi {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsPi R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hg1⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hpr := he'
  unfold Link.piRefM at hpr
  split at hpr
  swap
  · cases hpr
  next ps0 y B p =>
  split at hpr
  swap
  · cases hpr
  next d p' hns _ =>
  split at hpr
  swap
  · cases hpr
  next hc =>
  simp only [Bool.and_eq_true] at hc
  have hB := hc.1.1.1.1.1.1.1.1.1.1.1.1
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  have hfun : isFunTy (plainTy (.PiType ps0 (.RefinementType y B p))) = true := by
    rw [plainTy_piIB _ _ _ hB]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    refine .inl (.inl ⟨fun T hT => ?_, by revert hB; cases B <;> simp [intOrBool]⟩)
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    have := hbase T0 hT0
    revert this
    cases baseTy T0 <;> simp [argOkF, fnArgOk, argOk, isIntTup, argOk0, fieldPlain, primArg]
  obtain ⟨v, hz1, hz2⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  exact raOk_piRefM hO hC hTW hK he' (xTy_fv (fvTy_var hvT))
    ⟨v, _, hz1, .inr (by simp only [Link.xCodeTy, hg1]), hz2⟩ ho _ List.mem_cons_self

/-- The refinements of the results of the applications of the witnesses of quantifiers over
function values hold where their variables of the query are the codes of values of their types. -/
theorem raOk_linkW {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hw : ∀ x z T', L.ω.lookup x = some z → (L.wkeys R).lookup z = some T' →
      (L.pre z).isNone = true → adtWitOk R L z = true → closedIn 100 [] T' = true →
      fnTyOk R.ctors R.sorts T' = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) = true → ∃ v U,
        lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧ erase U = erase T' ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsW R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next z hzx =>
  split at he'
  swap
  · cases he'
  next T' T hT' hxT =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hpre, hadt⟩, hcl⟩, hft⟩, hTT⟩, hq⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  obtain ⟨wv, wU, hw1, hw2, hw3⟩ := hw x z T' hzx hT' hpre hadt hcl hft hq
  have hwz : ∃ v U, lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧
      (erase U = erase T' ∨ erase U = erase (L.dTy R g1)) ∧
      FunTypedE O R (tyEnv T' bs0) T' v := ⟨wv, wU, hw1, .inl hw2, hw3⟩
  cases hpi : L.piRefM R r x g1 T' z with
  | some e' =>
    rw [hpi, Option.some_or] at he'
    cases he'
    exact raOk_piRefM hO hC hTW hK hpi hxT hwz ho e List.mem_cons_self
  | none =>
    rw [hpi, Option.none_or] at he'
    exact raOk_fnRefM hO hC hTW hK he' hxT hwz e List.mem_cons_self

/-- The refinements of the results of the applications of the variables of function values and
of the applications of their results hold where the variables of the query of those of the
input are the codes of their values, of their types. -/
theorem raOk_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i))
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (hw : ∀ x z T', L.ω.lookup x = some z → (L.wkeys R).lookup z = some T' →
      (L.pre z).isNone = true → adtWitOk R L z = true → closedIn 100 [] T' = true →
      fnTyOk R.ctors R.sorts T' = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) = true → ∃ v U,
        lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧ erase U = erase T' ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsC R r) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact raOk_link1 hO hCC.1 hTW hK hz e h
      · exact raOk_linkPi hO hCC.1 hTW hK hz ho e h
    · exact raOk_link2 hO hCC hTW hK hz e h
  · exact raOk_linkW hO hCC.1 hTW hK hw ho e h

/-- The refinements of the results of the applications of the variables of function values
that the link lowers to closures (`Link.appRefsT`) hold where the variables of the query of those
of the input are the closures that apply the codes of their values, of their types, through the
functions of `fnT`, and the functions of the query that apply function values are dispatchers
(`AppSig`) in a typing of the function values that types these closures: a dispatcher's
application of a function value of the SMT value of such a closure has the SMT value of the
application of the closure, which is the result of the function of `fnT` at the code. -/
theorem raOk_linkT {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} {P : Program} (hTW : O.TypingWF R.program) {env : Env}
    {bs0 : List Binding}
    (hD : ∀ s ∈ freeSigs r, s.app = true →
      Inox.Bridge.AppSig (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) s)
    (hTy : ∀ h ps j As B, (param_ids ps).Nodup → (param_ids ps).length = As.length →
      linkHs R r L As B h → Inox.Bridge.FunTyping.ok (Inox.Lowered.mkClo h ps j) As B)
    (hzT : ∀ x z h n T', L.ρ.lookup x = some z → L.ψ.lookup x = some h →
      L.fnT.lookup h = some n → R.funTys.lookup x = some T' →
      R.vars.lookup x = some (plainTy T') → isFunTy (plainTy T') = true → isFnTy T' = true →
      ∃ v U, lookup_var (env_vars env) z =
          .Ok (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd U v)) ∧
        erase U = erase (L.dTy R h) ∧ FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsT R r) := by
  intro e' he'
  obtain ⟨⟨x, h⟩, -, he'⟩ := List.mem_flatMap.mp he'
  simp only at he'
  split at he'
  swap
  · cases he'
  next n T' T z hn hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hh⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  split at he'
  swap
  · cases he'
  next e hfe =>
  obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp he'
  obtain ⟨-, hsall⟩ := List.mem_filter.mp hsm
  have hxT0 := xTy_fv (L := L) (fvTy_var hvT)
  obtain ⟨-, hxs, hx, hhs, hz', hos, -, ⟨Ts, B0, hB0, hgT⟩, hfun, hfn⟩ := fnRefM_shape hfe hxT0
  obtain ⟨v0, Uz, hz0, hUz, hvt⟩ := hzT x z h n T' hzx hh hn hfT hvT hfun hfn
  refine ⟨⟨_, hz' ▸ hz0⟩, [], by show List.Forall₂ _ e.os []; rw [hos]; exact .nil, ?_⟩
  intro s' hs' hsn' m vs v hvs hres hlen w' hw' hch
  have hd0 := List.all_eq_true.mp hsall s' hs'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hd0
  have hd : dispOk R r L h n s' = true := hd0.resolve_left (not_not.mpr hsn')
  have hd' := hd
  unfold dispOk at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨happ, hret⟩, hnoeq⟩, hd⟩ := hd
  have hsF : s' ∈ freeSigs r := by
    rcases List.mem_append.mp hs' with h0 | h0
    · exact absurd (List.all_eq_true.mp hnoeq s' h0) (by simp)
    · exact h0
  have hAS := hD s' hsF happ
  split at hd
  swap
  · cases hd
  next As B rest Ts0 U hps hapT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨hAn, hrn⟩, hBm⟩, hrs⟩ := hd
  -- the dispatchers give integers, so the result of the type of `x` is one
  have hB0I : B0 = .IntegerType := by
    have hBI : B = .IntegerType := by revert hBm; cases B <;> simp
    rw [hBI] at hrs
    rw [hgT] at hapT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hapT
    obtain ⟨-, rfl⟩ := hapT
    cases B0 <;> simp only [intOrBool, Bool.false_eq_true] at hB0
    · rfl
    · simp only [resOk, wrapTy, Bool.or_eq_true, Bool.and_eq_true] at hrs
      rcases hrs with (((((⟨h1, -⟩ | ⟨h1, -⟩) | h1) | h1) | h1) | ⟨-, h1⟩) | ⟨h1, -⟩
      · exact absurd (Inox.Lowered.tyEq_eq _ _ _ h1).symm (by simp)
      · simp at h1
      · simp [tupTyOk] at h1
      · simp [convEq] at h1
      · simp [sbvEq] at h1
      · simp [collRes] at h1
      · simp at h1
  subst hB0I
  rcases hres with ⟨-, hc⟩ | ⟨-, f, xs, rfl, hf⟩
  · exact absurd hc (hAS.no_call _ _ _ _)
  change (e.xs.zip (f :: xs)).lookup e.x = some w' at hw'
  rw [hxs, hx] at hw'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  change ChainV _ _ _ _ _ _ e.z e.hs f at hch
  rw [hhs, hz'] at hch
  obtain ⟨w0, hw0, htr⟩ := hch
  rw [hz0] at hw0
  cases hw0
  have hvs0 := hvs
  rw [hps] at hvs0
  obtain ⟨hf1, hxs1⟩ := List.forall₂_cons.mp hvs0
  have hw0V : HasV (dataOf r) (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd Uz v0))
      (.FunctionType As B) := by
    have hfr : FragTys (dataOf r) As ∧ FragTy (dataOf r) B := by
      cases f with
      | ClosureV ps b E => exact hf1.1
      | _ => simp [HasV] at hf1
    exact ⟨hfr, hTy _ _ _ _ _ (Inox.Lowered.fnParams_nodup n)
      (by rw [Inox.Lowered.fnParams_length]; exact hAn.symm) ⟨Ts0, U, hapT, hrs⟩⟩
  have hvs' : List.Forall₂ (HasV (dataOf r))
      (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd Uz v0) :: xs) (s'.params.map Prod.snd) := by
    rw [hps]; exact .cons hw0V hxs1
  obtain ⟨m2, v2, ha2, htr2⟩ := hAS.2.2.2.2.1 m f xs v _ xs hvs hvs'
    (by simp only [List.map_cons, htr]) hf
  have hvI := hAS.2.2.2.1 m f xs v hvs hf
  have hv2I := hAS.2.2.2.1 m2 _ xs v2 hvs' ha2
  have hgh : appGraph cd O R L (codesT cd) (dataOf r) h =
      some (appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts .IntegerType) := by
    simp only [appGraph, hgT]
  have hm2 := Inox.Lowered.fapply_mkClo_fuel ha2
  rw [Inox.Lowered.fapply_mkClo hgh (Inox.Lowered.fnParams_nodup n) _
    (by rw [Inox.Lowered.fnParams_length, ← hrn]; exact hxs1.length_eq.symm) hm2] at ha2
  have hret' : s'.ret = .IntegerType := by
    revert hret; cases s'.ret <;> simp
  rw [hret'] at hvI hv2I
  obtain ⟨i, rfl⟩ := hasV_int hvI
  obtain ⟨i2, rfl⟩ := hasV_int hv2I
  simp only [trV] at htr2
  cases htr2
  exact fnRefM_res hO hC hTW hfe hxT0 hvt hgh ha2 (.inr hUz) hlen

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`), and the wrappers of type parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) L.μ &&
    L.τ.all fun (_, c) => (L.refinements R).all (·.1 != c)

theorem forall₂_mapP {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, P (g p.1) p.2) → List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_mapP g fun q hq => h q (by simp [hq]))

theorem forall₂_mapP_mem {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd) → ∀ p ∈ Γ, P (g p.1) p.2
  | [], _, p, hp => by simp at hp
  | q :: Γ, h, p, hp => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact forall₂_mapP_mem g h2 p hp

mutual
theorem resolve_nil {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil hO u, resolve_nil hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_nil hO ts, resolve_nil hO u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil hO t, resolve_all_nil hO ts]
theorem resolve_params_nil {O : Oracle} (hO : O.Sound) :
    ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_nil hO t, resolve_params_nil hO ps]
end

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id}
  {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation}
  {extra : List FunDef} {I : Id → Option Id}

mutual
/-- A value of the input of a type of tuples, where the type is lowered to a type of tuples of
Logos, is lowered to a value of that type in the program of Logos. -/
theorem lower_tup_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {T : Ty} {v : Value} {T' : Ty} {w : Value}, OfTy cs ss T v →
      O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v T = true →
      tupTyOk D M T T' = true → LowOf cd K v w →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) w T' = true
  | _, _, _, w, @OfTy.tuple _ _ Ts vs hvs, h, hT, hw => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = Value.TupleV ws ∧ LowOfs cd K vs ws := by
      cases hw with
      | tuple hws => exact ⟨_, rfl, hws⟩
      | other _ ht => exact absurd rfl (ht _)
    (rw [(hTW.so hO).has_type] at h <;> try twf); up_typing
    simp only at h
    rw [← map_paramTy Ts] at hts h
    exact lower_tups_typed hO hTW hTQ hM hRC hI hvs h hts hws
  | _, _, _, _, .int .., _, hT, _ | _, _, _, _, .bool .., _, hT, _ | _, _, _, _, .real .., _, hT, _
  | _, _, _, _, .bv .., _, hT, _ | _, _, _, _, .tparam .., _, hT, _ | _, _, _, _, .refine .., _, hT, _
  | _, _, _, _, .fn .., _, hT, _ | _, _, _, _, .set .., _, hT, _ | _, _, _, _, .map .., _, hT, _
  | _, _, _, _, .adt .., _, hT, _ | _, _, _, _, .char .., _, hT, _ | _, _, _, _, .unit, _, hT, _ => by
    simp [tupTyOk] at hT
/-- `lower_tup_typed` of each component. -/
theorem lower_tups_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty} {ws : List Value}, OfTys cs ss fs vs →
      O.have_types (.Program fns cs ss is eqm ft) (.Env [] []) vs (fs.map paramTy) = true →
      tupTysOk D M (fs.map paramTy) Ts' = true → LowOfs cd K vs ws →
      O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) ws Ts' = true
  | _, _, [], _, .nil, _, _, .nil => by
    rw [(hTW.so hO).have_types]; twf
  | _, _, _ :: _, _, .nil, _, h, _ => by simp [tupTysOk] at h
  | _, _, [], _, .cons _ _, _, h, _ => by simp [tupTysOk] at h
  | _, _, T' :: Ts', _, @OfTys.cons _ _ f T _ v _ hv hr, ht, h, .cons hw hws => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    (rw [(hTW.so hO).have_types] at ht <;> try twf); up_typing
    simp only [List.map_cons, paramTy, Bool.and_eq_true] at ht
    simp only [Bool.and_eq_true]
    refine ⟨?_, lower_tups_typed hO hTW hTQ hM hRC hI hr ht.2 h.2 hws⟩
    rcases h.1 with h1 | h1
    · exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
        (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) (.Env [] [])
        (by omega) ht.1
        (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact h1) _ hw
    · exact lower_tup_typed hO hTW hTQ hM hRC hI hv ht.1 h1 hw

end

/-- `conv_hasV` in the refined program of Logos. -/
theorem conv_typed {cd : Value → Int} (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (_hM : dataMapOk cs ss K D M = true)
    (_hRC : RefCtors fns cs ss K D Rf I M) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) :
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV cd K v) T' = true := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hc
  · obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup h
    cases he
    cases Ts' <;> simp [tupTysOk] at hts
    up_typing
    simp only [lowerV]
    up_typing
  · next e s x hx _ =>
    cases T' <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hx
  · next m =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    cases m <;> decide
end

/-- Characters of codes below `196608` are valid for Inox. -/
theorem valid_chars_of : ∀ {xs : List Int}, (∀ c ∈ xs, 0 ≤ c ∧ c < 196608) → valid_chars xs = true
  | [], _ => by unfold valid_chars; rfl
  | c :: xs, h => by
    unfold valid_chars
    have := h c (.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun d hd => h d (.tail _ hd)⟩

/-- A primitive value of the input is lowered to a value of its type in any program. -/
theorem prim_has_type {O : Oracle} (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {P : Program} {E : Env} {T' T : Ty} {v : Value} (h : primEq T' T = true)
    (hv : OfTy cs ss T' v) : O.has_type P E (unsignedOf v) T = true := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals (rw [hO.has_type] <;> try (first | twf | rfl))
  all_goals simp_all [unsignedOf]
  · next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, gcd_nat]
    exact_mod_cast q.reduced
  · next xs hw => exact valid_chars_of hw
  · next w x hw =>
    rw [pow2_eq (by omega)]
    exact hw.2.2

/-- A wrapper of an integer is of its datatype in a program of Logos where it has no
refinements. -/
theorem wrap_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {c s : Id}
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hw : wrapOk D c s = true)
    (hR : Rf.all (·.1 != c) = true) (i : Int) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
  unfold wrapOk at hw
  split at hw
  · next d k f hf =>
    simp only [beq_iff_eq] at hw
    subst hw
    have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    up_typing
    simp only [programWithR]
    rw [lookup_ctor_ofR Rf hf, lookup_sort_of (findCtor_spec hf).1]
    simp only [refineParams, refineTy, hn, List.map_cons, List.map_nil]
    rw [hTQ.params_cons_up hO hO.int_typed (Oracle.TypingWF.params_up hTQ hO rfl)]
    simp [hO.resolve_all]
  · cases hw

theorem all_have_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P E x t = true) → O.all_have_type P E xs t = true
  | [], _ => by rw [(hTW.so hO).all_have_type]; twf
  | x :: xs, h => by
    up_typing
    simp only [h x (.head _), all_have_type_of hO hTW (fun y hy => h y (.tail _ hy)), Bool.and_self]

theorem map_has_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es →
      O.has_type P E a t = true ∧ O.has_type P E b u = true) → O.map_has_type P E es t u = true
  | [], _ => by rw [(hTW.so hO).map_has_type]; twf
  | .MapEntry a b :: es, h => by
    up_typing
    simp only [(h a b (.head _)).1, (h a b (.head _)).2,
      map_has_type_of hO hTW (fun a' b' hm => h a' b' (.tail _ hm)), Bool.and_self]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P E xs t = true → ∀ x ∈ xs, O.has_type P E x t = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    (rw [(hTW.so hO).all_have_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_mem hO hTW h.2 x hx

theorem map_has_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, O.map_has_type P E es t u = true → ∀ a b,
      MapEntry.MapEntry a b ∈ es → O.has_type P E a t = true ∧ O.has_type P E b u = true
  | [], _, _, _, hm => by cases hm
  | .MapEntry a' b' :: es, h, a, b, hm => by
    (rw [(hTW.so hO).map_has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h.1.1, h.1.2⟩
    · exact map_has_type_mem hO hTW h.2 a b hm

theorem ekOf_ok {τ : List (Id × Id)} {ds E : Id → Bool}
    (hdE : ∀ s, ds s = true → E s = true) :
    ∀ {A : Ty} {e : EK}, ekOf τ ds A = some e → e.ok E = true
  | .IntegerType, _, he => by cases he; rfl
  | .BooleanType, _, he => by cases he; rfl
  | .TypeParameter _, _, he => by obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he; rfl
  | .ADTType s Us, _, he => by
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds => cases he; exact hdE s hds
      · cases he
    | cons _ _ => simp [ekOf] at he
  | .SetType A, _, he => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    exact ekOf_ok hdE (A := A) (e := e') he'
  | .UnitType, _, he | .CharType, _, he | .RealType, _, he | .StringType, _, he
  | .BVType _ _, _, he | .FPType _ _, _, he | .RoundingModeType, _, he | .TupleType _, _, he
  | .BagType _, _, he | .MapType _ _, _, he | .FunctionType _ _, _, he
  | .RefinementType _ _ _, _, he | .PropType, _, he | .PiType _ _, _, he
  | .SigmaType _ _, _, he => by simp [ekOf] at he

theorem ekOf_vhs {cd : Value → Int} {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas cd Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) → Pw (VH Tk Cd K C e) xs (xs.map (lowE cd K e))
  | [], _ => trivial
  | x :: _xs, h => ⟨ekOf_ve hD he (h x (.head _)), ekOf_vhs hD he fun y hy => h y (.tail _ hy)⟩

theorem ekOf_vhsT {cd : Value → Int} {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)} {A : Ty}
    (hD : DataHas cd Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) →
      Pw (VH Tk Cd K C e) xs (xs.map (lowET cd K τs M e A))
  | [], _ => trivial
  | x :: _xs, h => ⟨ekOf_veT hD he (h x (.head _)), ekOf_vhsT hD he fun y hy => h y (.tail _ hy)⟩

/-- Values related one by one by a relation that the equality of the semantics follows are
distinct where they are related to distinct values. -/
theorem distinct_pw {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : EqOn O Ps P Rr) (hn : Inox.Lowered.NoClo Rr) : ∀ {xs xs' : List Value}, Pw Rr xs xs' →
      distinct_values O Ps fuel xs = distinct_values O P fuel xs'
  | [], [], _ => by simp only [distinct_values]
  | x :: xs, x' :: xs', ⟨hx, hr⟩ => by
    simp only [distinct_values, (hn hx).1, (hn hx).2, Bool.false_eq_true, dite_false]
    rw [Inox.Lowered.set_contains_pw hO hq hx hr, distinct_pw hO hq hn hr]
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem map_keys_low {cd : Value → Int} (K : Id → Option Id) (k w : EK) : ∀ es : List MapEntry,
    map_keys (es.map (lowEntry cd K k w)) = (map_keys es).map (lowE cd K k)
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, lowEntry, map_keys, map_keys_low K k w es]

theorem map_keys_lowT {cd : Value → Int} (K : Id → Option Id) (τs : List (Id × Id)) (M : List (Ty × Id))
    (k w : EK) (A B : Ty) : ∀ es : List MapEntry,
    map_keys (es.map (lowEntryT cd K τs M k w A B)) = (map_keys es).map (lowET cd K τs M k A)
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, lowEntryT, map_keys, map_keys_lowT K τs M k w A B es]

theorem mem_map_keys {x : Value} : ∀ {es : List MapEntry}, x ∈ map_keys es →
    ∃ b, MapEntry.MapEntry x b ∈ es
  | [], h => by simp [map_keys] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b', hb⟩ := mem_map_keys h
      exact ⟨b', .tail _ hb⟩

/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos. -/
theorem ek_has_type {cd : Value → Int} {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds E : Id → Bool}
    {M : List (Ty × Id)} {K : Id → Option Id} {P : Program}
    (hTW : O.TypingWF P) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe))
    {cs : List Constructor} {ss : List ADTSort}
    {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {C : Codes}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
    (hD : DataHas cd Tk Cd K C cs ss ds)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV cd K x)
        (.ADTType (lowData M s) []) = true)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O P (programWithR D Rf eqs extra fe) (VH Tk Cd K C e))
    (hNC : ∀ {e : EK}, e.ok E = true → Inox.Lowered.NoClo (VH Tk Cd K C e))
    (hdE : ∀ s, ds s = true → E s = true) :
    ∀ {A : Ty} {e : EK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e →
    ∀ {x : Value}, OfTy cs ss A x → O.has_type P (.Env [] []) x A = true →
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowET cd K τs M e A x)
      (lowTy τs M A) = true
  | .IntegerType, _, _, he, _, hx, _ => by
    cases he; cases hx; rw [(hTQ.so hO).has_type]
    · rfl
    · twf
  | .BooleanType, _, _, he, _, hx, _ => by
    cases he; cases hx; rw [(hTQ.so hO).has_type]
    · rfl
    · twf
  | .TypeParameter a, _, hok, he, _, hx, _ => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hx with
      | tparam _ i =>
        simp only [lowET, lowE, wrapE, lowTy, hs]
        exact wrap_has_type hO hTQ hok.1.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | .ADTType s Us, _, _, he, _, hx, ht => by
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hDt s hds _ hx ht
      · cases he
    | cons _ _ => simp [ekOf] at he
  | .SetType A, _, hok, he, _, hx, ht => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | @set _ A' xs h =>
      simp only [lowET, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [Bool.and_eq_true] at ht ⊢
      refine ⟨by simp [env_types, resolve_empty hO], all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type hO hTW hTQ hR hD hDt hQ hNC hdE (A := A) hok he' (h z hz)
          (all_have_type_mem hO hTW ht.2.1 z hz)
      · have h2 := ht.2.2
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨f, hf⟩ := h2
        exact ⟨f, by
          rw [← distinct_pw hO (hQ (ekOf_ok hdE he')) (hNC (ekOf_ok hdE he'))
            (ekOf_vhsT hD he' h)]
          exact hf⟩
  | .UnitType, _, _, he, _, _, _ | .CharType, _, _, he, _, _, _ | .RealType, _, _, he, _, _, _
  | .StringType, _, _, he, _, _, _ | .BVType _ _, _, _, he, _, _, _ | .FPType _ _, _, _, he, _, _, _
  | .RoundingModeType, _, _, he, _, _, _ | .TupleType _, _, _, he, _, _, _
  | .BagType _, _, _, he, _, _, _ | .MapType _ _, _, _, he, _, _, _
  | .FunctionType _ _, _, _, he, _, _, _ | .RefinementType _ _ _, _, _, he, _, _, _
  | .PropType, _, _, he, _, _, _ | .PiType _ _, _, _, he, _, _, _
  | .SigmaType _ _, _, _, he, _, _, _ => by simp [ekOf] at he

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query in the program of Logos: its elements are, and they are distinct, since
the equality of the semantics compares the elements of the input as it compares what they are
lowered to (`hQ`). -/
theorem sm_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds E : Id → Bool}
    {M : List (Ty × Id)} {T' T : Ty} {K : Id → Option Id} {P : Program} (hTW : O.TypingWF P) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {cs : List Constructor}
    {ss : List ADTSort} {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {C : Codes}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true) (hD : DataHas (cd T') Tk Cd K C cs ss ds)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV (cd T') K x)
        (.ADTType (lowData M s) []) = true)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O P (programWithR D Rf eqs extra fe) (VH Tk Cd K C e))
    (hNC : ∀ {e : EK}, e.ok E = true → Inox.Lowered.NoClo (VH Tk Cd K C e))
    (hdE : ∀ s, ds s = true → E s = true)
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v)
    (ht : O.has_type P (.Env [] []) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ cs ss cd K τ τs ds M T' v) T = true := by
  simp only [smTyOk, Bool.and_eq_true] at hT
  obtain ⟨⟨hk, hty⟩, hel⟩ := hT
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  cases T' with
  | SetType A =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds A).isSome = true by
      simpa [smKind] using hk)
    cases hv with
    | @set _ A' xs h =>
      have hq : lowerQ cs ss cd K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowET (cd (.SetType A)) K τs M e A)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [smTy, Bool.and_eq_true] at ht ⊢
      refine ⟨by simp [env_types, resolve_empty hO], all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type hO hTW hTQ hR hD hDt hQ hNC hdE hel he (h x hx)
          (all_have_type_mem hO hTW ht.2.1 x hx)
      · have h2 := ht.2.2
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨f, hf⟩ := h2
        exact ⟨f, by
          rw [← distinct_pw hO (hQ (ekOf_ok hdE he)) (hNC (ekOf_ok hdE he))
            (ekOf_vhsT hD he h)]
          exact hf⟩
  | MapType A B =>
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨hA, hB⟩, -⟩ := hel
    simp only [smKind] at hk
    split at hk
    · next kk ww hka hwb =>
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        have hq : lowerQ cs ss cd K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B)
              (es.map (lowEntryT (cd (.MapType A B)) K τs M kk ww A B))
              (lowET (cd (.MapType A B)) K τs M ww B d) := by
          unfold lowerQ; simp [smKind, hka, hwb]
        rw [hq]
        (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
        simp only [smTy, Bool.and_eq_true] at ht ⊢
        obtain ⟨_, htd, htm, htk⟩ := ht
        refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
          ek_has_type hO hTW hTQ hR hD hDt hQ hNC hdE hB hwb hd htd,
          map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
        · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
          cases en with
          | MapEntry a' b' =>
          simp only [lowEntryT, MapEntry.MapEntry.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have := map_has_type_mem hO hTW htm a' b' hab
          exact ⟨ek_has_type hO hTW hTQ hR hD hDt hQ hNC hdE hA hka (h1 a' b' hab) this.1,
            ek_has_type hO hTW hTQ hR hD hDt hQ hNC hdE hB hwb (h2 a' b' hab) this.2⟩
        · rw [map_keys_lowT]
          simp only [decide_eq_true_eq] at htk ⊢
          obtain ⟨f, hf⟩ := htk
          exact ⟨f, by
            rw [← distinct_pw hO (hQ (ekOf_ok hdE hka)) (hNC (ekOf_ok hdE hka))
              (ekOf_vhsT hD hka fun x hx => by
                obtain ⟨b, hb⟩ := mem_map_keys hx
                exact h1 x b hb)]
            exact hf⟩
    · cases hk
  | _ => simp [smKind] at hk

theorem witV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := witV_has hO hTW h

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : AWitV O Q v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO hTW h⟩
  · exact ⟨E, ht⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is a closure. -/
theorem awit_clo {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (hs : FnShape T) (h : AWitV O Q v T) : ∃ ps b e, v = .ClosureV ps b e := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [WitV] at h
  · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · cases v with
    | ClosureV ps b e => exact ⟨ps, b, e, rfl⟩
    | _ =>
      exfalso
      rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rw [(hTW.so hO).has_type] at ht <;> try twf) <;> simp at ht

theorem resolve_awit {O : Oracle} (hO : O.Sound) {Q : Program} {v : Value} {T : Ty}
    (tys : List TypeBinding) (h : AWitV O Q v T) (hn : ∀ Ts, T ≠ .TupleType Ts) (hf : ¬ FnShape T) :
    O.resolve tys T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩ | ⟨hs, -⟩
  · unfold WitV at h
    split at h <;> first | (cases h; done) | (exact absurd rfl (hn _)) | simp [hO.resolve]
  · exact resolve_closed hO tys (by simpa [closedTy] using hcl)
  · exact absurd hs hf

theorem witV0s_low {cd : Value → Int} {K : Id → Option Id} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : lowerVs cd K vs = vs := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    have : lowerV cd K v = v := by cases v <;> cases T <;> simp_all [WitV.WitV0, lowerV]
    simp [lowerVs, this, ih]

theorem witV0s_vrs {K : Id → Option Id} {C : Codes} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : VRs K C vs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (.prim (witV0_prim hv)) ih

/-- A witness, where the variable of the query of its type `T'` is of the type `T` (`linkCheck`),
is related to its lowering, which is of the type `T`: of a type of `fieldTyOk`, or a tuple of
integers and Booleans that it lowers to itself. -/
theorem awit_vh {cd : Value → Int} {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : Id → Option Id} {D : List Data} {Rf : List Refinement} {C : Codes}
    {I : Id → Option Id}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.funs R.ctors R.sorts K D Rf I L.μ)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hw : AWitV O R.program v T')
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
      witFnTyOk (L.wg R) T' T) = true) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T ∧
      (fieldTyOk L.μ T' T = true ∨ T' = T ∧ WitV v T ∧ lowerV cd K v = v ∨
        T = .IntegerType ∧ ∃ ps b e, v = .ClosureV ps b e) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | hfn
  rotate_left
  · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hfn
    obtain ⟨hT, k, hk⟩ := hfn
    have hT : T = .IntegerType := by revert hT; cases T <;> simp
    subst hT
    obtain ⟨ps, b, e, rfl⟩ := awit_clo hO hTW (witFnKind_shape hk).1 hw
    obtain ⟨B, hB, hb⟩ := hC (.ClosureV ps b e)
    exact ⟨.code hB hb, by simp [lowerV, HasV], .inr (.inr ⟨rfl, ps, b, e, rfl⟩)⟩
  rcases hc with hc | hc
  · have hft : fieldTyOk L.μ T' T = true := by
      rcases hc with hc | ⟨hc, -⟩
      · obtain ⟨rfl, hT⟩ := witTyEq_eq hc; rcases hT with rfl | rfl <;> rfl
      · exact hc
    obtain ⟨E, ht⟩ := awit_has hO hTW hw
    obtain ⟨h1, h2⟩ := lower_vh (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC hC
      (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
      (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)
        (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)]; exact hft)
    exact ⟨h1, h2, .inl hft⟩
  · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
    have hw' : WitV v (.TupleType Ts) := by
      rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩
      · exact hw
      all_goals cases h
    cases v <;> simp only [WitV] at hw'
    next vs =>
    have hl : lowerV cd K (.TupleV vs) = .TupleV vs := by simp [lowerV, witV0s_low hw']
    rw [hl]
    exact ⟨.tuple (witV0s_vrs hw'), tup_hasV hT hf hw', .inr (.inl ⟨rfl, hw', rfl⟩)⟩

theorem instTargs_nfn' (L : Link) (R : InputRead) (s : Id) :
    ∀ U ∈ L.instTargs R s, isArrow U = false := by
  intro U hU
  unfold Link.instTargs at hU
  split at hU
  · split at hU
    · simp at hU
    · exact instTargs_nfn L s U hU
  · simp at hU

theorem instArrow_eq {L : Link} {R : InputRead} {s s' : Id} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts s = .Ok (.Sort s' tparams inv eq)) (T : Ty) :
    L.instArrow R s T = arrowAt (tparams.zip (L.instTargs R s)) T := by
  unfold Link.instArrow Link.instTargs
  simp only [hs]
  cases tparams <;> simp

/-- A type of function values once its type parameters are types other than of function values is
one already. -/
theorem arrow_of_subst {σ : List (Id × Ty)} (hσ : ∀ p ∈ σ, isArrow p.2 = false) :
    ∀ {T : Ty}, isArrow (Inox.Simplified.substTy σ T) = true →
      Inox.Simplified.substTy σ T = T ∧ isArrow T = true
  | .TypeParameter a, h => by
    simp only [Inox.Simplified.substTy] at h ⊢
    cases hl : σ.lookup a with
    | none => simp [hl, isArrow] at h
    | some U =>
      rw [hl] at h
      simp only [Option.getD_some] at h
      rw [hσ _ (Inox.Input.mem_of_lookup hl)] at h
      cases h
  | .FunctionType _ _, _ | .PiType _ _, _ => ⟨rfl, rfl⟩
  | .ADTType _ _, h => by simp [Inox.Simplified.substTy, isArrow] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .PropType, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp [Inox.Simplified.substTy, isArrow] at h

theorem zip_snd_mem {tparams : List Id} {Us : List Ty} {p : Id × Ty} (h : p ∈ tparams.zip Us) :
    p.2 ∈ Us := (List.of_mem_zip h).2

/-- The fields of a value of a sort of `fnSort` are of the kinds of its fields: those of
`dataSorts` as `has_data_of_ofTy` gives them, and the function values as their codes, where
`FieldFns` gives their types. -/
theorem has_fn_fields {O : Oracle} {R : InputRead} {L : Link} {Cd : Id → Value → Prop}
    {S : List Id} {A : Id → List Ty} {K : Id → Option (Id × List Ty × List LK)}
    (hS : S.all (plainSort R.ctors R.sorts S A) = true)
    (hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA R.sorts A s fs).map fieldKindOf))
    (hA : ∀ s ∈ S, erase_all (A s) = A s) {tparams : List Id} {Us : List Ty}
    (hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false) :
    ∀ {fs : List Param} {vs : List Value},
      OfTys R.ctors R.sorts (Inox.Simplified.substParams (tparams.zip Us) fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w ∧
            ∀ E, O.has_type R.program (.Env [] E) w
              (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) fs vs →
      (∀ f T0, Param.Param f T0 ∈ fs →
        plainField S A (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∨
        isArrow (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∧
          ∃ g, L.fieldKind R (.Param f T0) = .code g ∧
            ∀ w, FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w →
              (∀ E, O.has_type R.program (.Env [] E) w
                (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) →
              Cd g w) →
      Has K Cd (.tuple ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
        (L.fieldKind R))) (.TupleV vs)
  | [], [], _, _, _ => by simpa [Inox.Simplified.substParams] using Has.tupleNil
  | .Param f T0 :: fs, w :: vs, hvs, .cons hw hws, hf => by
    simp only [Inox.Simplified.substParams] at hvs ⊢
    cases hvs with
    | cons hv hr =>
    simp only [List.map_cons]
    refine .tupleCons ?_ (has_fn_fields hS hK hA hσ hr hws fun g U hm => hf g U (by simp [hm]))
    rcases hf f T0 (by simp) with hp | ⟨harr, g, hg, hcd⟩
    · rw [fieldKind_nfn L R (nfn_of_plainField hp), fieldKindOf, fieldKindOfTy_subst_erase]
      refine has_data_of_ofTy hS hK hv ?_
      rw [plainFieldE_subst]
      exact plainFieldE_of hA hp
    · obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
      have hsub' : Inox.Simplified.substTy (tparams.zip Us) T0 = T0 := by
        cases T0 <;> simp [isArrow] at harr0 <;> rfl
      rw [hsub] 
      rw [hsub'] at hv
      rw [show L.fieldKind R (.Param f T0) = .code g from hg]
      exact .code (hcd w (hw harr0).1 (hw harr0).2)
  | [], _ :: _, hvs, _, _ => by cases hvs
  | .Param _ _ :: _, [], hvs, _, _ => by simp only [Inox.Simplified.substParams] at hvs; cases hvs

/-- A value of a sort of `fnSort`, where the function values of its fields are of their types, is
of the kind of its sort. -/
theorem has_fnSort {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R s = true) (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) (hF : FieldFns O R (.ADTType s Us) v) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) v := by
  have htp := tysEqB_eq htp
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all (L.instTargs R s) = L.instTargs R s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκS _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hif : L.instFields R s fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of hs, htp]
  have hkc : (L.sig R).kinds c = some (s, erase_all Us,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R)) := by
    rw [← hif, htp]
    simp [Link.sig, hc', hc]
  refine .data hkc (has_fn_fields (List.all_eq_true.mpr hS) hK hA
    (fun p hp => by rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)) hvs
    (hF fs tparams inv eq hc hs) fun f T0 hm => ?_)
  have hm' := substParams_mem (σ := tparams.zip (erase_all Us)) hm
  rw [← hif] at hm'
  have := hfs _ hm'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with hp | ⟨⟨harr, hk⟩, hty⟩
  · exact .inl hp
  refine .inr ⟨harr, ?_⟩
  have hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false := fun p hp => by
    rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)
  obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
  rw [hsub] at hk hty
  -- the field is matched with the function `g` that its applications call
  generalize hfk : L.fieldKind R (.Param f T0) = k at hk
  cases k with
  | code g =>
    refine ⟨g, rfl, fun w hw hwt => ?_⟩
    have hgf : (R.fvTy f).isNone = true ∧ L.ψ.lookup f = some g := by
      unfold Link.fieldKind at hfk
      simp only [harr0, Bool.true_and] at hfk
      split at hfk
      · next hnv =>
        split at hfk
        · next g' hg => cases hfk; exact ⟨hnv, hg⟩
        · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
      · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
    obtain ⟨hnv, hg⟩ := hgf
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
    simp only at hxT hgT
    split at hty
    · next U0 hU0 =>
      have hU := Inox.Lowered.tyEq_eq _ _ _ hty
      have hx : L.xTy R f = some U0 := by
        simp only [Option.isNone_iff_eq_none] at hnv
        simp [Link.xTy, hnv, hU0]
      rw [hx] at hxT
      cases hxT
      rw [hU, instArrow_eq hs, ← htp] at hgT
      exact ⟨_, hgT, hw, hwt⟩
    · cases hty
  | _ => simp at hk

/-- A function value is lowered to its code at its type of function values. -/
theorem lowerT_arrow {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} {T : Ty} (hT : isArrow T = true) (ps : List Param) (b : Expr) (e : Env) :
    lowerT cs ss cd K T (.ClosureV ps b e) = .IntV (cd T (.ClosureV ps b e)) := by
  cases T <;> simp_all [isArrow, lowerT, lowerV]

/-- The type at which a field of function values is lowered, and the type of the function values
of the field at the instance, have one erasure. -/
theorem erase_fnField {tparams : List Id} {Us : List Ty} {T0 : Ty} (h : isArrow T0 = true) :
    erase (esubst (fun x => (tparams.zip Us).lookup x) T0) =
      erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) := by
  rw [erase_fnFieldTy, arrowAt, ite_eq_left h]
  exact erase_esubst_zip tparams Us T0

/-- The kind of a field of function values: of their codes, or any value. -/
theorem fieldKind_arrow {L : Link} {R : InputRead} {f : Id} {T : Ty} (h : isArrow T = true) :
    L.fieldKind R (.Param f T) = .any ∨ ∃ g, L.fieldKind R (.Param f T) = .code g := by
  unfold Link.fieldKind
  cases T <;> simp [isArrow] at h <;>
    (cases hψ : L.ψ.lookup f <;> cases hv : (R.fvTy f).isNone <;>
      simp [hψ, hv, isArrow, fieldKindOfTy])

/-- The fields of a value of a sort of `fnSort` respect the codes of the link: those without
function values, and the function values of a field of the codes of a dispatcher, lowered at
the type of the field, which has the erasure of the type of the dispatcher. -/
theorem df_fn_fields {cd : Ty → Value → Int} {R : InputRead} {L : Link} {tparams : List Id}
    {Us : List Ty} :
    ∀ {fs : List Param} {vs : List Value},
      OfTys R.ctors R.sorts (Inox.Simplified.substParams (tparams.zip Us) fs) vs →
      (∀ f T0, Param.Param f T0 ∈ fs →
        (∀ v, OfTy R.ctors R.sorts (Inox.Simplified.substTy (tparams.zip Us) T0) v →
          has_closure v = false) ∨
        (isArrow T0 = true ∧
          Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0 = T0 ∧
          ∀ g, L.fieldKind R (.Param f T0) = .code g →
            erase (esubst (fun x => (tparams.zip Us).lookup x) T0) =
              erase (L.dTy R g))) →
      DFs (linkCT cd R L)
        ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R)) vs
        (lowerTs R.ctors R.sorts cd (L.sig R).ctors
          ((param_types fs).map (esubst fun x => (tparams.zip Us).lookup x)) vs)
  | [], [], _, _ => by simp [Inox.Simplified.substParams, param_types, lowerTs]; exact .nil
  | .Param f T0 :: fs, v :: vs, hvs, hf => by
    simp only [Inox.Simplified.substParams] at hvs
    cases hvs with
    | cons hv hr =>
    simp only [Inox.Simplified.substParams, List.map_cons, param_types, lowerTs]
    refine .cons ?_ (df_fn_fields hr fun g U hm => hf g U (by simp [hm]))
    rcases hf f T0 (by simp) with hp | ⟨harr, hsub, hcode⟩
    · exact .noClo (hp v hv)
    · rw [hsub]
      rcases fieldKind_arrow (L := L) (R := R) (f := f) harr with hk | ⟨g, hk⟩
      · rw [hk]; exact .other (by simp) (by simp) (by simp)
      · rw [hk]
        refine .code fun ps b env j hv' hj => ?_
        subst hv'
        have harr' : isArrow (esubst (fun x => (tparams.zip Us).lookup x) T0) = true := by
          cases T0 <;> simp_all [isArrow, esubst, erase, Inox.Local.tsubst]
        rw [lowerT_arrow harr'] at hj
        cases hj
        exact linkCT_ct (hcode g hk) _
  | [], _ :: _, hvs, _ => by cases hvs
  | .Param _ _ :: _, [], hvs, _ => by simp only [Inox.Simplified.substParams] at hvs; cases hvs

/-- Values of the kinds of integers and Booleans are integers and Booleans. -/
theorem has_prims {K : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {τ : List (Id × Id)} : ∀ {Ts : List Ty} {vs : List Value},
    Ts.all (fun T => T matches .IntegerType | .BooleanType) = true →
    Has K Cd (.tuple (Ts.map (paramKind τ fg cg))) (.TupleV vs) →
    List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 =>
      refine .cons ?_ (has_prims hT.2 h2)
      cases T <;> simp at hT
      · simp only [paramKind] at h1
        cases h1
        exact .inl ⟨rfl, _, rfl⟩
      · simp only [paramKind] at h1
        cases h1
        exact .inr ⟨rfl, _, rfl⟩

theorem ofTys_prims {cs : List Constructor} {ss : List ADTSort} : ∀ {vs : List Value}
    {Ts : List Ty}, List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts →
    List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    refine .cons ?_ (ofTys_prims hr)
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩
    · exact .int _
    · exact .bool _

theorem argOfs_prims {O : Oracle} {R : InputRead} : ∀ {vs : List Value}
    {Ts : List Ty}, List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts →
    List.Forall₂ (ArgOf O R) vs Ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    refine .cons ?_ (argOfs_prims hr)
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩
    · exact argOf_of_ofTy (.int _) rfl
    · exact argOf_of_ofTy (.bool _) rfl

/-- What `gfInfo` reads of a function of the input. -/
theorem gfInfo_spec {R : InputRead} {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) :
    (∃ ps pts rt, lookup_fun R.funs f = .Ok (.FunDef f [] ps pts rt
      (.UninterpretedCall u [] (ps.map .Variable))) ∧ ps.Nodup) ∧
    (∃ u' T, R.unintTys.find? (·.1 == u) = some (u', [], T) ∧ unintSigTys T = some (Ts, U)) ∧
    Ts.all (fun T => T matches .IntegerType | .BooleanType) = true ∧
    intOrBool (baseTy U) = true := by
  unfold gfInfo at hi
  split at hi
  · rename_i f0 ps pts rt u0 es hl
    split at hi
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hes⟩, hnd⟩ := hc
      rw [argsAreVars_eq hes] at hl
      split at hi
      · rename_i u' T hfd
        split at hi
        · rename_i Ts' U' hst
          split at hi
          · rename_i hc2
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true] at hc2
            exact ⟨⟨ps, pts, rt, hl, hnd⟩, ⟨u', T, hfd, hst⟩, hc2.1.2, hc2.2⟩
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · cases hi

/-- What `gfCheck` checks of a function `f` of the input and the free function `g` of the query
that its calls are lowered to calls of. -/
theorem gfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {f g : Id}
    (hc : gfCheck R r L (f, g) = true) :
    (∃ u Ts U, gfInfo R f = some (u, Ts, U) ∧ ∀ s ∈ freeSigs r, s.name = g →
      s.app = false ∧ s.fail = false ∧ s.params.map Prod.snd = Ts ∧ s.ret = baseTy U) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ (∀ t ∈ L.tys, t.1 ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold gfCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, htys⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, htys, hφ, he⟩
  revert hi
  rcases h : gfInfo R f with _ | ⟨u, Ts, U⟩
  · simp
  · intro hi
    refine ⟨u, Ts, U, rfl, fun s hs hn => ?_⟩
    simp only [List.all_eq_true] at hi
    have := hi s hs
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | ⟨⟨⟨ha, hf⟩, hts⟩, hr⟩
    · exact absurd hn h1
    · exact ⟨ha, hf, Inox.Lowered.tysEqB_eq hts, Inox.Lowered.tyEq_eq _ _ _ hr⟩

theorem has_primKs {K : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} :
    ∀ {Ts : List Ty} {vs : List Value},
    Ts.all (fun T => T matches .IntegerType | .BooleanType) = true →
    Has K Cd (.tuple (Ts.map primK)) (.TupleV vs) →
    List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 =>
      refine .cons ?_ (has_primKs hT.2 h2)
      cases T <;> simp at hT
      · simp only [primK] at h1
        cases h1
        exact .inl ⟨rfl, _, rfl⟩
      · simp only [primK] at h1
        cases h1
        exact .inr ⟨rfl, _, rfl⟩

theorem sortV_of_ofTy {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hT : intOrBool T = true) (h : OfTy cs ss T v) : SortV (isBoolTy T) v := by
  cases T <;> simp [intOrBool] at hT <;> cases h <;> exact ⟨_, rfl⟩

theorem has_of_sortV {K : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {T : Ty} {v : Value} (h : SortV (isBoolTy T) v) : Has K Cd (primK T) v := by
  cases T <;> simp only [isBoolTy, primK, SortV] at h ⊢ <;> obtain ⟨_, rfl⟩ := h <;> constructor

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, in the semantics, is of the sort of its result. -/
theorem gf_unint_sort_sem {O : Oracle} (_ : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts) {fuel : Int} {v : Value}
    (hv : unintSem O R.program fuel u vs = .Ok v) : SortV (isBoolTy (baseTy U)) v := by
  obtain ⟨-, ⟨u', T, hfd, hst⟩, -, hU⟩ := gfInfo_spec hi
  have hff : u' = u := by simpa using List.find?_some hfd
  subst hff
  have hfm := List.mem_of_find?_eq_some hfd
  unfold unintSem at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next f0 tps0 ps' b hl =>
    obtain ⟨hmi, ps'', b', hi'⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi'
    obtain ⟨h1, h2, rfl, rfl⟩ := hi'
    subst f0 tps0
    split at hv
    · next bs' hbs' =>
      have hft := (hit.2 u' [] _ hfm [] ps' b hmi rfl).1
      simp only [List.zip_nil_left, tyAt_nil] at hft
      have happ : apply O R.program true fuel (interpClosure T ps' b) vs = .Ok v := by
        rw [apply_interp hpos hbs']; exact hv
      apply sortV_of_ofTy hU
      unfold FunTyped at hft
      cases T <;> simp only [unintSigTys, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hst <;>
        obtain ⟨rfl, rfl⟩ := hst <;>
        exact ((hft.2.2 vs (argOfs_prims hpr)).answer hTW fuel v happ).1
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, is of the sort of its result. -/
theorem gf_unint_sort {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts) {fuel : Int} {v : Value}
    (hv : unintEval O R.program fuel u vs = .Ok v) : SortV (isBoolTy (baseTy U)) v :=
  gf_unint_sort_sem hO hTW hit hi hpr (unintSem_of_eval hO hTW hv)

/-- `gfFn` answers arguments where the uninterpreted function has, in the semantics, a value of
the sort of its result by that value. -/
theorem gfFn_eq_sem {O : Oracle} (hO : O.Sound) {R : InputRead} {u : Id} {U : Ty}
    {vs : List Value} {fuel : Int} {v : Value} (hv : unintSem O R.program fuel u vs = .Ok v)
    (hs : SortV (isBoolTy (baseTy U)) v) : gfFn O R u U vs = .Ok v := by
  have h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      SortV (isBoolTy (baseTy U)) v := ⟨v, ⟨fuel, hv⟩, hs⟩
  unfold gfFn
  rw [dite_eq_left h]
  obtain ⟨⟨fuel', hv'⟩, -⟩ := h.choose_spec
  rw [unintSem_det hO hv' hv]

/-- `gfFn` answers arguments where the uninterpreted function has a value of the sort of its
result by that value. -/
theorem gfFn_eq {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {u : Id} {U : Ty} {vs : List Value} {fuel : Int} {v : Value}
    (hv : unintEval O R.program fuel u vs = .Ok v)
    (hs : SortV (isBoolTy (baseTy U)) v) : gfFn O R u U vs = .Ok v :=
  gfFn_eq_sem hO (unintSem_of_eval hO hTW hv) hs

/-- The graph answers a free function of `gf` that no other table answers by `gfFn`. -/
theorem gf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {f g u : Id}
    {Ts : List Ty} {U : Ty}
    (hnd : (L.gf.map Prod.snd).Nodup) (hm : (f, g) ∈ L.gf) (hi : gfInfo R f = some (u, Ts, U))
    (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hmg : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hty : ∀ t ∈ L.tys, t.1 ≠ g) :
    appGraph cd O R L C D g = some (gfFn O R u U) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q hq (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.gf.find? (·.2 == g) = some q := by
    rcases h' : L.gf.find? (·.2 == g) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc]
  simp [typingGraph, ht, gfGraph, hq, hi]

/-- `gfFn` is of the type of the free function of the query, and is the same SMT value at
arguments with the same SMT values. -/
theorem gfFn_ty {O : Oracle} {R : InputRead} {u : Id} {Ts : List Ty} {U : Ty} {D : List Data}
    (hTs : Ts.all (fun T => T matches .IntegerType | .BooleanType) = true)
    (hU : intOrBool (baseTy U) = true) :
    ∀ vs v, List.Forall₂ (HasV D) vs Ts → gfFn O R u U vs = .Ok v → HasV D v (baseTy U) ∧
      ∀ vs' v', List.Forall₂ (HasV D) vs' Ts → vs.map (trV D) = vs'.map (trV D) →
        gfFn O R u U vs' = .Ok v' → trV D v = trV D v' := by
  have hs : ∀ vs v, gfFn O R u U vs = .Ok v → SortV (isBoolTy (baseTy U)) v := by
    intro vs v h
    unfold gfFn at h
    split at h
    · next h' => cases h; exact h'.choose_spec.2
    · cases h
  have heq : ∀ {vs vs' : List Value} {Ts : List Ty},
      Ts.all (fun T => T matches .IntegerType | .BooleanType) = true →
      List.Forall₂ (HasV D) vs Ts → List.Forall₂ (HasV D) vs' Ts →
      vs.map (trV D) = vs'.map (trV D) → vs = vs' := by
    intro vs vs' Ts hTs h1 h2 h
    induction h1 generalizing vs' with
    | nil => cases h2; rfl
    | @cons v T vs Ts hv _ ih =>
      cases h2 with
      | @cons v' _ vs' _ hv' r2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.all_cons, Bool.and_eq_true] at hTs
        have hvv : v = v' := by
          cases T <;> simp at hTs <;>
            (cases v <;> simp [HasV] at hv; cases v' <;> simp [HasV] at hv';
              simp_all [trV])
        rw [hvv, ih hTs.2 r2 h.2]
  intro vs v hvs hv
  refine ⟨?_, fun vs' v' hvs' he hv' => ?_⟩
  · have h1 := hs _ _ hv
    rcases hB : baseTy U <;> rw [hB] at h1 hU <;> simp [intOrBool] at hU
    · obtain ⟨i, rfl⟩ := h1; trivial
    · obtain ⟨b, rfl⟩ := h1; trivial
  · rw [← heq hTs hvs hvs' he, hv] at hv'
    cases hv'
    rfl

theorem pht_prims {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (ps : List Param) (xs : List Value) (env : Env),
      List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
        (T = .BooleanType ∧ ∃ b, v = .BoolV b)) xs (param_types ps) →
      O.params_have_types P env xs ps = true
  | [], [], _, _ => by rw [(hTW.so hO).params_have_types]; twf
  | [], _ :: _, _, h => by simp [param_types] at h
  | .Param _ _ :: _, [], _, h => by simp [param_types] at h
  | .Param x T :: ps, a :: xs, env, h => by
    simp only [param_types] at h
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    up_typing
    simp only [Bool.and_eq_true]
    refine ⟨?_, pht_prims hO hTW ps xs _ hr⟩
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩ <;> (up_typing; rfl)

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    {Cd : Id → Value → Prop} (hRH : RefsHeld O R.program (heldSet R.funs)) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) :
    ∀ f xs y pred, (L.refsOf R).lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
          .Ok (.BoolV true) ∧
        ∀ f' ps U, R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U) →
          OfTy R.ctors R.sorts (baseTy U) v := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  obtain ⟨f', ps, B, hfd, rfl, hpt, hbe, hhe⟩ := refsOf_spec hr
  simp only [Link.sig] at hu
  split at hu
  · next c0 g0 hc hgψ _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨-, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    have hff : f' = f := by simpa using List.find?_some hfd
    subst hff
    have hfm := List.mem_of_find?_eq_some hfd
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hgψ))
    rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
      have := List.all_eq_true.mp hpt T h; revert this; cases T <;> simp [baseTy])] at hxT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT
    obtain ⟨rfl, rfl⟩ := hxT
    simp only [Link.sig, hgT, Option.bind_some, funKinds] at hg
    obtain ⟨rfl, -⟩ := hg
    have hpr := has_prims hpt hHas
    unfold unintEval at hv
    by_cases hpos : fuel ≤ 0
    · simp [hpos] at hv
    simp only [hpos, ite_false, InputRead.program] at hv
    split at hv
    · next f0 tps0 ps' b hl =>
      obtain ⟨hmi, ps'', b', hi⟩ := lookup_interpretation_mem hl
      simp only [Interpretation.Interpretation.injEq] at hi
      obtain ⟨h1, h2, rfl, rfl⟩ := hi
      subst f0 tps0
      split at hv
      · next bs' hbs' =>
        have hft := (hit.2 f' [] _ hfm [] ps' b hmi rfl).1
        simp only [List.zip_nil_left, tyAt_nil] at hft
        have happ : apply O R.program true fuel
            (interpClosure (.PiType ps (.RefinementType y B pred)) ps' b) vs = .Ok v := by
          exact Inox.Truth.fapply_sound_guarded hO hTW (by rw [fapply_interp hpos hbs']; exact hv)
        unfold FunTyped at hft
        obtain ⟨hof, hty⟩ := (hft.2.2 vs (argOfs_prims hpr)).answer hTW fuel v happ
        obtain ⟨bs, hbs, ht⟩ := hty (pht_prims hO hTW ps vs _ hpr)
        obtain ⟨hw_hh, hh⟩ := (refHolds_of_has_type hO hTW _ ht).1
        rw [(hTW.so hO).holds _ _ _ hw_hh] at hh
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
        obtain ⟨fuel0, w0, he, hw0⟩ := hh
        obtain rfl := holds_bool (by
          simp only [InputRead.program] at he
          exact boolExpr_eval hO hbe he) hw0
        refine ⟨fuel0, bs, hbs, by simpa [env_bind, append_env_nil] using hRH _ _ hhe _ _ he,
          fun f'' ps'' U'' hfd'' => by
            rw [hfd] at hfd''
            cases hfd''
            exact hof⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · cases hu

theorem rfuns_funs {L : Link} {R : InputRead} {f : Id} {x : Id × List LK × LK}
    (h : (L.sig R).rfuns f = some x) : (L.sig R).funs f = some x ∧ ∃ g, (f, g) ∈ L.φ := by
  simp only [Link.sig] at h ⊢
  split at h
  · next g ks k _ h1 h2 =>
    exact ⟨by simp only [h1, h2]; exact h, g, Inox.Lowered.mem_of_lookup h1⟩
  · cases h

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R s = true)
    (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data s) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  exact has_data_of_ofTy (List.all_eq_true.mpr hS) hK hv ⟨by simpa using hsS, tysEqB_eq htp⟩

section HasData
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
  {S : List Id} {A : Id → List Ty} {K : Id → Option (Id × List Ty × List LK)}
  {Cd : Id → Value → Prop}

/-- The induction hypothesis of `has_data_of_has_type`. -/
def HdIH (O : Oracle) (Pin : Program) (S : List Id) (A : Id → List Ty)
    (K : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → PlainFieldE S A (O.resolve (env_types E) T) →
    Has K Cd (fieldKindOfTy (O.resolve (env_types E) T)) v

theorem hd_fields (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {n : Nat} (ih : HdIH O Pin S A K Cd n)
    {tps : List Id} {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      (∀ f T, Param.Param f T ∈ fs → instTy T = true ∧
        PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all (O.resolve_all tenv args))) T)) →
      O.params_have_types Pin E vs fs = true →
      Has K Cd (.tuple ((substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
        fieldKindOf)) (.TupleV vs)
  | [], [], _, _, _, _, _ => by simpa [substParams] using Has.tupleNil
  | [], _ :: _, _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, [], _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, v :: vs, E, henv, hsz, hfs, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    have hrest := hd_fields hO hTW ih fs vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) (fun g U hm => hfs g U (by simp [hm])) hvs
    obtain ⟨hi, hp⟩ := hfs f T (by simp)
    have hres : O.resolve (env_types E) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T := by
      rw [henv]; exact resolve_inst hO tps args tenv hi
    have hP : PlainFieldE S A (O.resolve (env_types E) T) := by
      rw [hres, plainFieldE_subst]; exact hp
    have h1 := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv hP
    rw [hres, ← fieldKindOfTy_subst_erase] at h1
    simp only [substParams, List.map_cons, fieldKindOf]
    exact .tupleCons h1 hrest

/-- A value of a field type of the sorts `S`, at their type arguments `A`, is of the kind of the
field, from its typing, where the constructors of those sorts are of their fields' kinds in `K`
and their fields are of `instTy`. -/
theorem has_data_of_has_type (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf))
    (hI : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      ∀ f T, Param.Param f T ∈ fs → instTy T = true) :
    ∀ n, HdIH O (.Program fns cs ss is eqm ft) S A K Cd n
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, E, hm, h, hP => by
    rw [hO.resolve] at hP ⊢
    cases T with
    | IntegerType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .int _
    | BooleanType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .bool _
    | TypeParameter a =>
      simp only at hP ⊢
      split at hP
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_data_of_has_type hO hTW hS hK hI (n + 1) v hsz m u (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hP
      · exact hP.elim
    | RefinementType y U p =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact has_data_of_has_type hO hTW hS hK hI (n + 1) v hsz m U E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hP
    | ADTType s args =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      obtain ⟨hsS, hA⟩ := hP
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hc := hK c s fields hlc hsS
            obtain ⟨tparams', inv', eq', hls', -, -, hcs⟩ :=
              plainSort_spec (List.all_eq_true.mp hS s hsS)
            rw [hls] at hls'
            cases hls'
            rw [instFieldsA_of hls, ← hA] at hc
            have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.ADTV.sizeOf_spec] at hsz
              omega
            refine .data hc (hd_fields hO hTW (has_data_of_has_type hO hTW hS hK hI n)
              fields vs (.Env (bind_types tparams args (env_types E)) []) rfl hvs ?_ hpv)
            intro f T hm
            refine ⟨hI c s fields hlc hsS f T hm, ?_⟩
            have hf := hcs _ _ _ (lookup_ctor_mem hlc).1 rfl
            have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A s)) hm)
            rw [hA]
            exact plainFieldE_of (fun s hs =>
              (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1)
              this
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [PlainFieldE] at hP
end HasData

/-- A witness of a sort of `dsorts` is of the datatype of the sort, from its typing. -/
theorem dsorts_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Id → Value → Prop} {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s = true) (hta : erase_all tps = (L.sig R).dtargs s)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data s) v := by
  simp only [Link.sig, Link.instCtorsOk, Bool.and_eq_true, List.all_eq_true] at hd
  simp only [Link.sig] at hta
  obtain ⟨hdk, hI⟩ := hd
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hI' : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → ∀ f T, Param.Param f T ∈ fs → instTy T = true := by
    intro c s fs hc hs f T hm
    have := hI _ (lookup_ctor_mem hc).1
    have hs' : (L.dataSorts R).contains s = true := by simpa using hs
    simp only [hs', Bool.not_true, Bool.false_or, List.all_eq_true] at this
    exact this _ hm
  simp only [InputRead.program] at ht
  have h := has_data_of_has_type (Cd := Cd) hO hTW (List.all_eq_true.mpr hS) hK hI'
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf (Ty.ADTType s tps) + 1)
    (.ADTType s tps) E (by omega) ht (by
      rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)]
      exact ⟨by simpa using hsS, hta⟩)
  rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)] at h
  simpa [fieldKindOfTy] using h

/-- The kind of a field of a type of `plainField S A` is of a value without function values. -/
theorem noCloK_plainField {S : List Id} {A : Id → List Ty} :
    ∀ {T : Ty}, plainField S A T = true → NoCloK (· ∈ S) (fieldKindOfTy T)
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .ADTType s _, h => by
    simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at h
    exact .data h.1
  | .RefinementType _ T _, h => by
    simp only [plainField] at h; simpa only [fieldKindOfTy] using noCloK_plainField h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [plainField] at h

/-- The fields of the constructors of the sorts of `dataSorts` are of kinds without function
values. -/
theorem dataSorts_kinds_noClo {L : Link} {R : InputRead}
    (hS : ∀ x ∈ L.dataSorts R, plainSort R.ctors R.sorts (L.dataSorts R) (L.instTargs R) x = true) :
    ∀ c s0 tps ks, (L.sig R).kinds c = some (s0, tps, ks) → s0 ∈ L.dataSorts R →
      ∀ k ∈ ks, NoCloK (· ∈ L.dataSorts R) k := by
  intro c s0 tps ks hk hs0 k hk'
  have hk0 := hk
  simp only [Link.sig] at hk0
  split at hk0
  · next c' s1 fs hκ hc =>
    obtain ⟨hmem, s2, fs2, he⟩ := lookup_ctor_mem hc
    cases he
    have hc' : lookup_ctor R.ctors c = .Ok (.Constructor c s1 fs) := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hk0
    obtain ⟨rfl, -, -⟩ := hk0
    rw [sig_kinds hc' (by simp [hκ]) (plain_noFn (hS _ hs0) hc')] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, -, rfl⟩ := hk
    obtain ⟨tparams, inv, eq, hls, -, -, hcs⟩ := plainSort_spec (hS _ hs0)
    rw [instFieldsA_of hls] at hk'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨f, T⟩ := p
    have := List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hp
    exact noCloK_plainField this
  · simp at hk0

/-- The kind of a field of a type of `PlainFieldE S A` is of a value without function values. -/
theorem noCloK_plainFieldE {S : List Id} {A : Id → List Ty} :
    ∀ {T : Ty}, PlainFieldE S A T → NoCloK (· ∈ S) (fieldKindOfTy T)
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .ADTType _ _, h => .data h.1
  | .RefinementType _ T _, h => by
    simpa only [fieldKindOfTy] using noCloK_plainFieldE (T := T) h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => h.elim

/-- A value of a sort of `dsorts`, of no type arguments, has no function values in it. -/
theorem dsorts_noClo {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead}
    (hTW : O.TypingWF R.program) {s : Id} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s = true) (hta : (L.sig R).dtargs s = [])
    (ht : O.has_type R.program E v (.ADTType s []) = true) : has_closure v = false := by
  have hH := dsorts_has (Cd := fun _ _ => True) hO hTW hd (by simpa using hta.symm) rfl ht
  have hd' := hd
  simp only [Link.sig, Link.instCtorsOk, Bool.and_eq_true, List.all_eq_true] at hd'
  obtain ⟨hdk, -⟩ := hd'
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (S := (· ∈ L.dataSorts R)) (dataSorts_kinds_noClo hS) hH (.data hsS)

/-- The variables of the query that witness function values are of their types of `wkeys` in
the link codes. -/
theorem keysIn_link {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT cd R L) (witKeysP R.program (L.wg R) L.ω e) := by
  intro e he
  refine .inr fun k hk _ => ?_
  have hm : k ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hk⟩
  exact lookup_nodup hnd hm

/-- `keysIn_link` where the query also witnesses the parameters `ωg` gives, of the integers. -/
theorem keysIn_linkG {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) (hgk : ∀ k ∈ L.gkeys R, ¬ FnShape k.2) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT cd R L) (witKeysP R.program (L.wg R) (L.ω ++ L.ωg) e) := by
  intro e he
  refine .inr fun k hk hF => ?_
  rcases witKeysC_app R.funs (L.wg R) L.ω L.ωg e k hk hF with h | h
  · exact lookup_nodup hnd (List.mem_flatMap.mpr ⟨e, he, h⟩)
  · exact absurd hF (hgk k (List.mem_flatMap.mpr ⟨e, he, h⟩))

/-- A witness of a function value, of a type of `wkeys`, lowered to its code at that type, is a
code that the dispatcher of the type takes. -/
theorem df_witFn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {K : Id → Option Id}
    {y : Id} {v : Value} {T : Ty} {g : Id} (hT : (linkCT cd R L).wk.lookup y = some T)
    (hg : witFnKind (L.wg R) T = some (.code g)) :
    DF (linkCT cd R L) (.code g) v (lowerV (cd (L.witCodeTy R y)) K v) := by
  have hT' : (L.wkeys R).lookup y = some T := hT
  obtain ⟨-, -, g', hgg, hf⟩ := witFnKind_shape hg
  cases hgg
  obtain ⟨Ts, U, hap, her, -⟩ := fnTyGraph_wg hf
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [lowerV, Link.witCodeTy, hT', Option.getD_some, Value.IntV.injEq] at hj
  subst hj
  exact linkCT_ct (by simp only [Link.dTy, hap, Option.getD_some]; exact her.symm) _

/-- A value of a sort of `dsorts`, at closed type arguments matching `dtargs`, has no function
values in it. -/
theorem dsorts_noCloT {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead}
    (hTW : O.TypingWF R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s = true) (hta : erase_all tps = (L.sig R).dtargs s)
    (hcl : closedTys tps = true)
    (ht : O.has_type R.program E v (.ADTType s tps) = true) : has_closure v = false := by
  have hH := dsorts_has (Cd := fun _ _ => True) hO hTW hd hta hcl ht
  have hd' := hd
  simp only [Link.sig, Link.instCtorsOk, Bool.and_eq_true, List.all_eq_true] at hd'
  obtain ⟨hdk, -⟩ := hd'
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (S := (· ∈ L.dataSorts R)) (dataSorts_kinds_noClo hS) hH (.data hsS)

/-- A value of a sort of `dataKind` has no function values in it. -/
theorem dataKind_noClo {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {s : Id} {v : Value}
    (hdk : L.dataKind R s = true) (h : Has (L.sig R).kinds Cd (.data s) v) :
    has_closure v = false := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (dataSorts_kinds_noClo hS) h (.data hsS)

theorem kindOfTy_nc : ∀ T : Ty, (∀ h, kindOfTy T ≠ .code h) ∧ ∀ s, kindOfTy T ≠ .data s
  | .RefinementType _ T _ => by simpa only [kindOfTy] using kindOfTy_nc T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [kindOfTy]

theorem varKindOfTy_nc (T : Ty) :
    (∀ h, varKindOfTy T ≠ .code h) ∧ ∀ s, varKindOfTy T ≠ .data s := by
  cases T <;> first | (simp [varKindOfTy]; done) | exact kindOfTy_nc _

/-- A value of a sort of `fnSort`, of type arguments that erase to those of its instance, is
lowered at its type to a value that respects the codes of the link. -/
theorem df_fnSort {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R s = true) (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) :
    DF (linkCT cd R L) (.data s) v
      (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v) := by
  have htp := tysEqB_eq htp
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all (L.instTargs R s) = L.instTargs R s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκS _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hif : L.instFields R s fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of hs, htp]
  have hkc : (L.sig R).kinds c = some (s, erase_all Us,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R)) := by
    rw [← hif, htp]
    simp [Link.sig, hc', hc]
  have hct : ctorTys R.ctors R.sorts s Us c =
      some ((param_types fs).map (esubst fun x => (tparams.zip Us).lookup x)) := by
    simp [ctorTys, hc, hs]
  have hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false := fun p hp => by
    rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)
  simp only [lowerT, hct]
  refine .data (ks := (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
    (L.fieldKind R)) (by simp [linkCT, hkc]) (df_fn_fields hvs fun f T0 hm => ?_)
  have hm' := substParams_mem (σ := tparams.zip (erase_all Us)) hm
  rw [← hif] at hm'
  have := hfs _ hm'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with hp | ⟨⟨harr, hk⟩, hty⟩
  · left
    intro w hw
    have hpe : PlainFieldE (L.dataSorts R) (L.instTargs R)
        (Inox.Simplified.substTy (tparams.zip Us) T0) := by
      rw [plainFieldE_subst]; exact plainFieldE_of hA hp
    exact has_noClo (dataSorts_kinds_noClo hS)
      (has_data_of_ofTy (Cd := fun _ _ => True) (List.all_eq_true.mpr hS) hK hw hpe)
      (noCloK_plainFieldE hpe)
  right
  obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
  rw [hsub] at hk hty
  refine ⟨harr0, hsub, fun g hfk => ?_⟩
  have hgf : (R.fvTy f).isNone = true ∧ L.ψ.lookup f = some g := by
    unfold Link.fieldKind at hfk
    simp only [harr0, Bool.true_and] at hfk
    split at hfk
    · next hnv =>
      split at hfk
      · next g' hg => cases hfk; exact ⟨hnv, hg⟩
      · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
    · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
  obtain ⟨hnv, hg⟩ := hgf
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  simp only at hxT hgT
  split at hty
  · next U0 hU0 =>
    have hU := Inox.Lowered.tyEq_eq _ _ _ hty
    have hx : L.xTy R f = some U0 := by
      simp only [Option.isNone_iff_eq_none] at hnv
      simp [Link.xTy, hnv, hU0]
    rw [hx] at hxT
    cases hxT
    rw [hU, instArrow_eq hs, ← htp] at hgT
    rw [erase_fnField harr0]
    simp [Link.dTy, hgT]
  · cases hty

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to at that kind. -/
theorem comp_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {CT : DCodes} : ∀ {T : Ty} {v v' : Value} {k : LK}, OfTy R.ctors R.sorts T v →
      compKind (L.dataArg R) T = some k → VR K C v v' →
        Has (L.sig R).kinds Cd k v ∧ VK K C k v v' CT
  | _, _, _, _, .int _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.int _, h⟩
  | _, _, _, _, .bool _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, .real _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, hk, h => by
    simp only [compKind] at hk
    split at hk
    · next hd =>
      cases hk
      simp only [Link.dataArg, Bool.and_eq_true] at hd
      have hh := has_dataKind (Cd := Cd) hd.1 hd.2 (OfTy.adt hc hs hl hvs he)
      exact ⟨hh, vk_of_vr_df rfl h (.inr (.noClo (dataKind_noClo hd.1 hh)))⟩
    · cases hk
  | _, _, _, _, @OfTy.tuple _ _ Ts vs hvs, hk, h => by
    simp only [compKind] at hk
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨vs', rfl, hr⟩ := vr_tuple_inv h
    rw [← map_paramTy Ts] at hks
    exact comps_has_vk hvs hks hr
  | _, _, _, _, .bv .., hk, _ | _, _, _, _, .tparam .., hk, _ | _, _, _, _, .refine .., hk, _
  | _, _, _, _, .fn .., hk, _ | _, _, _, _, .set .., hk, _ | _, _, _, _, .map .., hk, _
  | _, _, _, _, .char .., hk, _ | _, _, _, _, .unit, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {CT : DCodes} : ∀ {fs : List Param} {vs vs' : List Value} {ks : List LK},
      OfTys R.ctors R.sorts fs vs → compKinds (L.dataArg R) (fs.map paramTy) = some ks →
      VRs K C vs vs' →
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) ∧
        VK K C (.tuple ks) (.TupleV vs) (.TupleV vs') CT
  | _, _, _, _, .nil, hk, .nil => by
    simp only [List.map_nil, compKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [VK, VKs]⟩
  | _, _, _, _, .cons hv hr, hk, .cons h1 hs => by
    simp only [List.map_cons, paramTy, compKinds] at hk
    split at hk
    · next k ks' h1' h2' =>
      cases hk
      obtain ⟨ha, va⟩ := comp_has_vk hv h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hr h2' hs
      refine ⟨.tupleCons ha hb, ?_⟩
      simp only [VK, VKs] at vb ⊢
      exact ⟨va, vb⟩
    · cases hk
end

/-- The integer variables of the query that the link gives any value: the skolems of the
quantifiers of the input that hold, which no variable of the input is lowered to and which are no
witnesses. -/
def cxVars (R : InputRead) (L : Link) (Γt : List (Id × Ty)) : List Id :=
  (Γt.map Prod.fst).filter fun y => L.pre y == none && ((L.wkeys R).lookup y).isNone &&
    (Γt.lookup y matches some .IntegerType) && (L.lc.lookup y).isNone && L.sd.all (·.2.1 != y)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The base clauses are true in the models that agree with the values `bs` of the variables of
the query but for any integer value of one of `cxVars`. -/
def SkolemsFree (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (r : TermSteps)
    (L : Link) (bs : List Binding) : Prop :=
  ∀ y ∈ cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query), ∀ M, model_wf M →
    Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → ∀ i,
    ∀ t ∈ r.base, __smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
      (__eo_to_smt t) = .Boolean true

/-- The variables `q` of the query `Γt` of sets of integers that the link matches with the sets of
refined integers of the input (`setPredsOf`), with the variable and the predicate of their
members. -/
def setQs (R : InputRead) (Γt : List (Id × Ty)) (L : Link) : List (Id × Id × Expr) :=
  (setPredsOf R).flatMap fun (x, y, e) => L.ρ.filterMap fun (x', q) =>
    if decide (x' = x) && decide (L.pre q = some x) &&
        (Γt.lookup q matches some (.SetType .IntegerType)) then some (q, y, e)
    else none

/-- The values `bs` of the variables of the query of `qs` are sets of integers whose members
satisfy their predicates. -/
def SetBsOk (bs : List Binding) (qs : List (Id × Id × Expr)) : Prop :=
  ∀ q y e, (q, y, e) ∈ qs → ∃ ws, lookup_var bs q = .Ok (.SetV .IntegerType ws) ∧
    ∀ w ∈ ws, (∃ i, w = .IntV i) ∧ pevalE [(y, w)] e = some (.BoolV true)

theorem setPredsOf_spec {R : InputRead} {x y : Id} {e : Expr} (h : (x, y, e) ∈ setPredsOf R) :
    Expr.Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)
      ∈ R.query ∧ x ≠ y ∧ pShape e = true ∧ (∀ z ∈ pVars e, z = y) ∧
      R.vars.lookup x = some (.SetType .IntegerType) := by
  simp only [setPredsOf, List.mem_filterMap] at h
  obtain ⟨qq, hq, hs⟩ := h
  split at hs
  · split at hs
    · next hl =>
      simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨rfl, hxy⟩, hsh⟩, hv⟩, rfl, rfl, rfl⟩ := hs
      exact ⟨hq, hxy, hsh, hv, hl⟩
    · simp at hs
  · cases hs

theorem setQs_spec {R : InputRead} {Γt : List (Id × Ty)} {L : Link} {q y : Id} {e : Expr}
    (h : (q, y, e) ∈ setQs R Γt L) : ∃ x, (x, y, e) ∈ setPredsOf R ∧ L.pre q = some x ∧
      Γt.lookup q = some (.SetType .IntegerType) := by
  simp only [setQs, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨x, y0, e0⟩, hp, ⟨x', q'⟩, -, hif⟩ := h
  split at hif
  · next hl =>
    simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      Bool.and_eq_true, decide_eq_true_eq] at hif
    obtain ⟨⟨-, hpre⟩, rfl, rfl, rfl⟩ := hif
    exact ⟨x, hp, hpre, hl⟩
  · simp at hif

/-- The proposition whose negation holds fails. -/
theorem ftruth_propNot_true {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a : Expr} (h : ftruth G O P n env (.PropNot a) = .Ok true) :
    ftruth G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA (asmC G O P) G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

theorem conjNegs_false {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {n : Nat} {q e : Expr}, ftruth G O P m env q = .Ok true → e ∈ conjNegs n q →
      ∃ ps b, e = .Forall ps b ∧ ftruth G O P m env (.Forall ps b) = .Ok false
  | 0, _, _, _, h => by simp [conjNegs] at h
  | n + 1, q, e, hq, h => by
    simp only [conjNegs] at h
    split at h
    · next qs =>
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
      rw [ftruthA] at hq
      exact conjNegs_false (ftruth_all_mem hq a ha) he
    · next ps b =>
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨ps, b, rfl, ftruth_propNot_true hq⟩
    · simp at h

open Classical in
/-- Where the members of the set `x` are constrained, `(forall ((y Int)) (=> (member y x) e))`,
each integer member satisfies the predicate `e` of `y`. -/
theorem setForall_members {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {n : Int}
    {bs : List Binding} {x y : Id} {e : Expr} (hxy : x ≠ y) (hshape : pShape e = true)
    (hvars : ∀ z ∈ pVars e, z = y) {A : Ty} {xs : List Value}
    (hx : lookup_var bs x = .Ok (.SetV A xs)) (hints : ∀ w ∈ xs, ∃ a, w = .IntV a)
    (h : ftruth noGraph O P n (.Env [] bs) (.Forall [.Param y .IntegerType]
      (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)) = .Ok true) :
    ∀ i, .IntV i ∈ xs → pevalE [(y, .IntV i)] e = some (.BoolV true) := by
  intro i hw
  have hty : O.params_have_types P
      (capture (.Env [] bs) (.Forall [.Param y .IntegerType] (.BooleanLiteral true))) [.IntV i]
      [.Param y .IntegerType] = true := by
    rw [(Inox.Bridge.pht_one hO P _ y .IntegerType [.IntV i] (fun _ => by wf_leaf))]
    refine ⟨.IntV i, rfl, ?_⟩
    (rw [hO.has_type] <;> (first | twf | rfl))
  obtain ⟨fuel, hi⟩ := forall_true hO h [.IntV i] hty
  simp only [ftinstanceA, param_ids, bind_all, append_env] at hi
  replace hi := Inox.Truth.feval_sound_guarded hO hTW
    (Inox.FMono.ftruth_bool hi (fun _ hv => feval_implies_bool hv))
  have hxl : lookup_var (Binding.Binding y (Value.IntV i) :: bs) x = .Ok (.SetV A xs) := by
    simp only [lookup_var, hxy, dite_false]; exact hx
  have hy : eval O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable y) =
      .Ok (.IntV i) := by
    rw [eval]; simp [env_vars, lookup_var]
  have hxs : eval_set O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable x) =
      .Ok (.SetV A xs) := by
    rw [eval_set, eval]; simp only [env_vars, hxl]
  have hm : eval_bool O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs))
      (.ElementOfSet (.Variable y) (.Variable x)) = O.set_contains P fuel xs (.IntV i) := by
    rw [eval_bool, eval]; simp only [hy, hxs, set_elems]
    cases O.set_contains P fuel xs (.IntV i) <;> rfl
  rw [eval] at hi
  rw [hm] at hi
  cases hc : O.set_contains P fuel xs (.IntV i) with
  | Stuck => rw [hc] at hi; cases hi
  | OutOfFuel => rw [hc] at hi; cases hi
  | Ok b =>
    rw [hc] at hi
    have hb' := set_contains_ok (D := []) hO P (.IntV i) xs b (fun w hw c hc => by
      obtain ⟨a, rfl⟩ := hints w hw
      have h1 : O.value_eq P fuel (.IntV a) (.IntV i) = .Ok (decide (a = i)) := by
        rw [hO.value_eq]; simp
      rw [h1] at hc
      cases hc
      simp [trV]) hc
    have hin : trV [] (.IntV i) ∈ xs.map (trV []) := List.mem_map.mpr ⟨_, hw, rfl⟩
    simp only [hin, decide_true] at hb'
    subst hb'
    simp only [dite_true] at hi
    split at hi
    · next c hc =>
      cases hi
      have he : eval O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) e =
          .Ok (.BoolV true) := by
        simp only [eval_bool] at hc
        split at hc
        · next v hv =>
          split at hc
          · cases hc; exact hv
          · cases hc
        · cases hc
        · cases hc
      refine (eval_pevalV e hshape (fun z hz w hw' => ?_) _ he).1
      have := hvars z hz
      subst this
      simp only [env_vars, lookup_var, dite_true, Result.Ok.injEq] at hw'
      subst hw'
      exact ⟨by simp, i, rfl⟩
    · cases hi
    · cases hi

open Eo SmtEval Smtm in
/-- The typings of the variables of the query that the link gives a typing symbol
(`Link.typedVars`), as clauses (`Inox.Rules.typedVarClauses`): each is true in the models whose
graph interprets the typing symbols by the typings of the program. -/
def typedVarsX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  Inox.Rules.typedVarClauses (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (L.typedVars R) ++
  Inox.Rules.typedPathClauses (dataOf r) (sigsR r) R.ctors (L.sig R).ctors
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L.tys (L.typedVars R)
    (r.typingCalls.map __eo_to_smt) ++
  Inox.Rules.nullaryClauses (dataOf r) (sigsR r) R.ctors R.sorts (L.sig R).ctors L.tys
    (r.typingCalls.map __eo_to_smt)

open Eo SmtEval Smtm in
/-- The clauses of `typedVarsX` hold in the models where the calls and the variables agree, where
the graph interprets the typing symbols by `typingGS` and the variables are lowerings of values of
their types: the typings of the variables (`typedVarClauses_hold`), of their selections
(`typedPathClauses_hold`), and of the terms of constructors of no fields (`nullaryClauses_hold`). -/
theorem typedVarsX_hold {G : Graph} {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} {env : Env}
    {P : Program} {M : SmtModel} (hD : DataOk (dataOf r))
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors C L.tys)
    (hV : Inox.Rules.TypedVars (dataOf r) O R.program (L.sig R).ctors C
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env L.tys (L.typedVars R))
    (hcalls : CallsOk G O P (dataOf r) (sigsR r) 1 M)
    (hvars : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) :
    ∀ c ∈ typedVarsX R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact Inox.Rules.typedVarClauses_hold hG hV hcalls hvars c hc
    · exact Inox.Rules.typedPathClauses_hold hO hTW hD hG hV hcalls hvars c hc
  · exact Inox.Rules.nullaryClauses_hold hO hTW hG hcalls c hc

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The facts that the check doesn't cover hold in the models that agree with the evaluation of
the values that a solution of the input is lowered to, in the graph of the function values of the
input, for a matching of names that the check holds of: a trusted assumption, which holds where
the check covers every fact. The values are those at which the base clauses hold whatever the
values of `cxVars` (`SkolemsFree`). -/
def InputTrustedWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) : Prop :=
  let cd : Ty → Value → Int := linkCd O R.program
  ∀ L, linkCheckAt R r L = true → ∀ bs,
    SkolemsFree (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) R r L0 bs →
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) →
    FactsHoldExcept (Inox.Rules.RulesGood (appGraph cd O R L (codesT cd) (dataOf r)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
    (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty (appRefsOf R r L0)
      [] [] (witFlag R r L0) X))
    (extend r.base r.fresh) r.facts

/-- `InputTrustedWith`, with the typings of the variables of the query (`typedVarsX`). -/
abbrev InputTrusted (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) : Prop :=
  InputTrustedWith O R r L0 (typedVarsX R r L0)

theorem inputTrusted_of_trusted {O : Oracle} {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : ∀ L, linkCheckAt R r L = true → TrustedFacts (appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty (appRefsOf R r L0)
        [] [] (witFlag R r L0) (typedVarsX R r L0)))) :
    InputTrusted O R r L0 :=
  fun L hL bs _ _ => h L hL bs

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- `InputTrusted` without the `L0.fnT.isEmpty` gate: `reachedCoveredT` runs unconditionally with
`typed := true`, backed by `NonFunTyped` on all non-function query variables. -/
def InputTrustedTypedWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) : Prop :=
  let cd : Ty → Value → Int := linkCd O R.program
  ∀ L, linkCheckAt R r L = true → ∀ bs,
    SkolemsFree (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) R r L0 bs →
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) →
    FactsHoldExcept (Inox.Rules.RulesGood (appGraph cd O R L (codesT cd) (dataOf r)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
    (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0)
      [] [] (witFlag R r L0) X))
    (extend r.base r.fresh) r.facts

/-- `InputTrustedTypedWith`, with the typings of the variables of the query (`typedVarsX`). -/
abbrev InputTrustedTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) : Prop :=
  InputTrustedTypedWith O R r L0 (typedVarsX R r L0)

theorem inputTrustedTyped_of_trusted {O : Oracle} {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : ∀ L, linkCheckAt R r L = true → TrustedFacts (appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0)
        [] [] (witFlag R r L0) (typedVarsX R r L0)))) :
    InputTrustedTyped O R r L0 :=
  fun L hL bs _ _ => h L hL bs
/-- The environment of the variables of the query, whose values are `g`, is related to that of the
variables of the input by the context of the link. -/
private theorem noInput_env {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {vs : List Value} {bs bs' : List Binding} {g : Id → Value} 
    (hlink : linkCheckAt R r L = true) (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
          else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (g y))
    (hDH : ∀ T, DataHas (cd T) (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codesT cd)
      R.ctors R.sorts (L.elemData R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    EnvOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0)
      (L.sig R).ctors (codesT cd) (L.sig R).kinds (CodeTy O R L) 0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT cd R L) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, hρ⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hψ⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  intro x y k hx
  have hx' := hx
  unfold Link.ctx at hx'
  split at hx'
  · next y0 T h1 h2 =>
    have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
    split at hx'
    · next hft =>
      obtain ⟨gn, hgn, hyk⟩ := Option.map_eq_some_iff.mp hx'
      simp only [Prod.mk.injEq] at hyk
      obtain ⟨rfl, rfl⟩ := hyk
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, ↓reduceIte] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      have hft' := (funTyped_ofE hv2 hft).1
      obtain ⟨Ts, U, hxT, hgT, -⟩ :=
        appCheckL_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
      rw [xTy_fv (fvTy_var h2)] at hxT
      cases hxT
      obtain ⟨-, ⟨ps, b, e, rfl, -⟩, _⟩ := hft'
      cases hT : L.fnT.lookup gn with
      | none =>
        simp only [Link.fnVal, hgn, hT] at hgv
        refine ⟨_, hv1, .code ⟨_, hgT, funTyped_ofE hv2 hft⟩, .IntV (cd (L.xCodeTy R x) _),
          vk_code.mpr ⟨.code (codesT_eq _ _ _) ⟨_, rfl⟩, .inr (.code fun _ _ _ j _ hj => by
            rw [← Value.IntV.inj hj]; exact linkCT_ct (by simp [Link.xCodeTy, hgn]) _)⟩,
          fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
      | some m =>
        simp only [Link.fnVal, hgn, hT] at hgv
        refine ⟨_, hv1, .fn ⟨_, hgT, funTyped_ofE hv2 hft⟩, _,
          ⟨cd (L.xCodeTy R x) _, _, .code ((codesAt_ct (linkCT_ct (T := L.xCodeTy R x)
            (by simp [Link.xCodeTy, hgn]) _) _).trans (codesT_eq _ _ _)) ⟨_, rfl⟩, rfl,
            Inox.Lowered.fnParams_nodup m,
            Inox.Lowered.fnParams_length m⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
    · next hft =>
     cases hsk : smKind L.τ (L.elemData R) T with
     | some k0 =>
      simp only [hsk] at hx'
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) (CT := linkCT cd R L) (hDH _) (fun _ hd _ hx => .inr (.noClo (elemData_noClo hd hx))) hsk hv2
      exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
     | none =>
     simp only [hsk] at hx'
     split at hx'
     · next c hw =>
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none hsk] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases T <;> simp [wrapTy] at hw
      cases hv2 with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw] at hgv
        refine ⟨_, hv1, .wrap i, _, ⟨i, [], rfl, rfl⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
     · next hw =>
      have hyk : L.ctxD R y0 T = (y, k) := Option.some.inj hx'
      have hyv : ctxVar y = some y0 := by
        rw [show y = (L.ctxD R y0 T).1 by rw [hyk]]; exact ctxVar_ctxD L R y0 T
      simp only [hx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none hsk] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true, Bool.or_eq_true] at hc'
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      refine ⟨v, hv1, ?_⟩
      have hlv : lookup_var (env_vars (Env.Env [] bs')) y0 =
          .Ok (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        rw [← lowerIn_none hw, ← hgv]; exact hl
      have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors T v
      have hlv' : has_closure v = false →
          lowerT R.ctors R.sorts cd (L.sig R).ctors T v = lowerV (cd T) (L.sig R).ctors v :=
        fun h => lowerT_noClo _ h
      have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2
        (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
      have hvr : isSignedTy T = false → isConvTy T = false →
          VR (L.sig R).ctors (codesT cd) v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        intro hs hcf
        rcases hc'.1 with (((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv
        · have hTp := primEq_prim hp
          have hu : lowerT R.ctors R.sorts cd (L.sig R).ctors T v = v := by
            rw [lowerT_base (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢),
              lowerV_prim hTp hv2]
            cases hv2 <;>
              first | rfl | (simp [isSignedTy] at hs; subst hs; rfl) | simp [isPrimTy] at hTp
          rw [hu]
          exact .prim (prim_of_kind hTp hk)
        · exact (lower_tyL hdm (codesT_code cd) hv2 hd hlw).1
        · revert hfn; simp [hft]
        · simp [hw] at hwr
        · simp [smTyOk, hsk] at hsm
        · exact (lower_tupL hdm (codesT_code cd) hv2 htu hlw).1
        · simp [convEq_conv hcv] at hcf
      rcases ctxD_cases L R y0 T with he | ⟨s, Us, rfl, hdk, htp, he⟩ |
        ⟨Ts, ks, rfl, hks, he⟩
      · rw [he] at hyk
        unfold ctxOf at hyk
        split at hyk
        · next hs =>
          cases hyk
          cases hv2 <;> simp [isSignedTy] at hs
          subst hs
          rename_i hbits
          refine ⟨.bv hbits, _, .prim rfl, fun _ _ => ?_⟩
          simp only [fevalA, hlv, hlv' rfl, lowerV]
        · next hs =>
          cases hyk
          refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk)),
            lowerT R.ctors R.sorts cd (L.sig R).ctors T v, ?_, fun _ _ => by simp only [fevalA, hlv]⟩
          cases hcf : isConvTy T
          · exact vk_of_vr_nc (varKindOfTy_plain hcf) (varKindOfTy_nc T).1 (varKindOfTy_nc T).2
              (hvr (by simpa using hs) hcf)
          · cases hv2 <;> simp [isConvTy] at hcf
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
      · rw [he] at hyk
        cases hyk
        rcases Bool.or_eq_true_iff.mp hdk with hdk | hfn
        swap
        · -- a variable of a sort with fields of function values
          obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
          rw [hv1] at hv1'
          cases hv1'
          exact ⟨has_fnSort hψ hfn htp hv2 hF, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
            vk_of_vr_df rfl (hvr rfl rfl) (.inr (df_fnSort hψ hfn htp hv2)),
            fun _ _ => by simp only [fevalA, hlv]⟩
        simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
        obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
        have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
            s ∈ L.dataSorts R → (L.sig R).kinds c =
              some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
                fieldKindOf) := by
          intro c s fs hc hs
          have := hκc _ (lookup_ctor_mem hc).1
          simp [hs, Option.isSome_iff_exists] at this
          obtain ⟨c', hc'⟩ := this
          exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
        have hd := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hv2
          ⟨by simpa using hsS, tysEqB_eq htp⟩
        exact ⟨hd, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df rfl (hvr rfl rfl) (.inr (.noClo (has_noClo (dataSorts_kinds_noClo hS) hd
            (.data (by simpa using hsS))))),
          fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a type of tuples, of the kinds of its components
        rw [he] at hyk
        cases hyk
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (T := .TupleType Ts) hv2 (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
        exact ⟨hh, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v, hvk, fun _ _ => by simp only [fevalA, hlv]⟩
  · cases hx'
/-- The values of the variables of the query are of the types of the query in the data of the
input. -/
private theorem noInput_hasV {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L0)) (hLap : L0.appTy R = L.appTy R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLτs : L0.τs = L.τs) (hLed : L0.elemData R = L.elemData R)
    (hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) → L.fnT.lookup h = some ps.length)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal cd R r L bs AW AWg WD sk y = if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
          else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    {I : Id → Option Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (HasV (dataOf r))
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal cd R r L bs AW AWg WD sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlmc⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  refine forall₂_map (queryVal cd R r L bs AW AWg WD sk) fun p hp => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg x T' p.1 hx hpre
      replace hv := hv.imp_right And.left
      rw [hgv]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun hv hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (primEq_prim hT) hv]
        exact hasV_query hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
          (by cases T' <;> first | rfl | simp [fieldTyOk] at hT))
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
        exact (lower_tyL (C := (codesT cd)) hdm (codesT_code cd) hv hT (lowerT_low _ _ _ _ _ _)).2
      · simp only [hft, ↓reduceIte]
        rcases hT with ⟨hT, hfc⟩ | hTy
        · rw [fnVal_code hfc]
          obtain ⟨y, T⟩ := p
          cases T <;> simp at hT
          simp [HasV]
        · -- a typed function variable: the closure that calls the graph of its applications
          obtain ⟨hk, As, B, h, Ts, U, hpT, hh, hn, hT, hres⟩ := typedVar_spec hTy
          rw [fnVal_typed hh hn]
          obtain ⟨y, T⟩ := p
          simp only at hpT hk ⊢
          subst hpT
          rw [hinst]
          exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, _, rfl,
            ⟨Ts, U, by rw [hLap]; exact hT, by rw [hLμ, hLτ, hLτs, hLed]; exact hres⟩,
            Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun hv hpT with
          | tparam _ i =>
            rw [lowerQ_none rfl]
            simp only [lowerIn, wrapTy, hw]
            rw [hT2]
            exact wrapOk_hasV hT i
        · cases hT
      · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        exact sm_hasV (foData_of_source hsrc)
          (fun s hs x hx => (lower_ty (C := (codesT cd)) hdm (codesT_code cd _) hx
            (elemData_spec hs).2.2).2) hT (typed_of_sm hv hsk)
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        exact (lower_tupL (C := codesT cd) hdm (codesT_code cd)
          (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT (lowerT_low _ _ _ _ _ _)).2
      · have hcT := convEq_conv hT
        have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        have hv' := typed_of_not_fun' hv (by simp [hcT])
        rw [lowerT_noClo (cd T') (by revert hcT; cases hv' <;> simp [isConvTy, has_closure])]
        exact conv_hasV (C := codesT cd) hdm (codesT_code cd T') hv' hT
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      exact (awit_vh (cd := cd (L.witCodeTy R _)) (C := codesT cd) hO hTW hdm hRCw (codesT_code cd _) hw hc).2.1
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        dsimp only at hc
        split at hc
        · -- a variable that names the closures of a lambda
          next hls =>
          obtain ⟨hk, As, B, ps, b, h, Ts, U, rfl, hl, hn, hT, hres⟩ := lamVar_spec hc
          obtain ⟨⟨As', B', hΓ⟩, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hl))
          have hlen' := hlen _ _ _ _ hl
          rw [hn] at hlen'
          simp only [hΓ, hl]
          rw [hinst, ← Option.some.inj hlen']
          exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, _, rfl,
            ⟨Ts, U, by rw [hLap]; exact hT, by rw [hLμ, hLτ, hLτs, hLed]; exact hres⟩,
            Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
        · next hls =>
          have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
          split at hc
          · next hΓ =>
            have hT : T = .IntegerType := by revert hc; cases T <;> simp
            subst hT
            simp only [hΓ]
            split
            · simp [HasV]
            · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
              rw [hi]; simp [HasV]
          · next hΓ =>
            have hT : T = .SetType .IntegerType := by
              simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
              next A => cases A <;> simp
            subst hT
            simp only [hΓ]
            obtain ⟨is, -, hi⟩ := sdRest_getD L bs y
            rw [hi]
            refine ⟨rfl, ⟨trivial, .inl ⟨trivial, .inl trivial⟩⟩, hasVall_iff.mpr fun v hv => ?_⟩
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            simp [HasV]
          · next hΓ hΓs =>
            have hT : T = .BooleanType := by revert hc; cases T <;> simp
            subst hT
            simp only [hln]
            split
            · exact absurd ‹_› hΓ
            · exact absurd ‹_› hΓs
            · simp [HasV]
            · simp [HasV]
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
        rotate_right
        · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
          obtain ⟨hT, k, hk⟩ := hc
          have hT : T = .IntegerType := by revert hT; cases T <;> simp
          subst hT
          obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp [hk, HasV]
        · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> simp [HasV, witFnKind]
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact tup_hasV hT hf (tup_dflt hT)
/-- The values of the variables of the query are of their types in the program of Logos. -/
private theorem noInput_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheck R r L0 = true) (hlink : linkCheckAt R r L = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors) (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (_hLτs : L0.τs = L.τs) (_hLed : L0.elemData R = L.elemData R)
    (hLfnT : L0.fnT = L.fnT)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal cd R r L bs AW AWg WD sk y = if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
          else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hDH : ∀ T, DataHas (cd T) (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codesT cd)
      R.ctors R.sorts (L.elemData R))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L0) L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂
      (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
        O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal cd R r L bs AW AWg WD sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨hrc, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLτ, hLrefs] at hwr
  have hRC := refCtors_of hrc
  clear hrc
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  refine forall₂_mapP (queryVal cd R r L bs AW AWg WD sk) fun p hp hcond => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg2 x T' p.1 hx hpre
      replace hv := hv.imp_right And.left
      rw [hgv]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (primEq_prim hT) hv]
        exact prim_has_type hO hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
        rcases hv with ⟨-, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
            (sizeOf v + 1) v (by omega) (sizeOf (env_types (Env.Env [] [])) + sizeOf T' + 1)
            T' p.2 (.Env [] []) (.Env [] []) (by omega) ht
            (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hT)
            _ (lowerT_low _ _ _ _ _ _)
        · cases T' <;> simp [FunPlain] at hf <;> simp [fieldTyOk] at hT
      · simp only [hft, ↓reduceIte]
        rcases hT with ⟨hT, hfc⟩ | hTy
        · rw [fnVal_code hfc]
          obtain ⟨y, T⟩ := p
          cases T <;> simp at hT
          (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        · -- typed function variables are only in links that the theorem doesn't type
          exfalso
          obtain ⟨-, As, B, h, -, -, hpT, hh, hn, -⟩ := typedVar_spec hTy
          rcases hcond with h0 | h0
          · rw [hLfnT] at h0
            rw [h0] at hn
            cases hn
          · exact h0 As B hpT
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT with
          | tparam _ i =>
            rw [lowerQ_none rfl]
            simp only [lowerIn, wrapTy, hw]
            rw [hT2]
            show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact wrap_has_type hO hTQm hT (List.all_eq_true.mpr (hwr (a, c)
              (Inox.Lowered.mem_of_lookup hw))) i _
        · cases hT
      · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
            unfold linkProgram; rw [hLrefs]
          rw [hLrefs]
          refine sm_has_type hO hTW hTQm (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) (hDH _)
            (E := (L.sig R).eqSorts) ?_
            (fun h => hP ▸ Inox.Lowered.vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h)
            (fun h => Inox.Lowered.vh_no_closure hC.eqKinds h)
            (fun s hs => (elemData_spec hs).2.1) hT ho ht
          intro s hs x hx htx
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
            (sizeOf x + 1) x (by omega)
            (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
            (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htx
            (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
                exact (elemData_spec hs).2.2) _ (lowerV_low _ _ _ _)
        · revert hsk hf; cases T' <;> simp [smKind, FunPlain]
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact lower_tup_typed hO hTW hTQm hdm hRC hIL ho ht hT (lowerT_low _ _ _ _ _ _)
        · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT
          simp [FunPlain] at hf
      · have hcT := convEq_conv hT
        have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        rcases hv with ⟨ho, -, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs, lowerT_noClo (cd T') (by revert hcT; cases ho <;> simp [isConvTy, has_closure])]
          exact conv_typed hO hTQm hdm hRC ho hT
        · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain]
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      obtain ⟨-, -, hft⟩ := awit_vh (cd := cd (L.witCodeTy R _)) (C := codesT cd) hO hTW hdm hRCw (codesT_code cd _) hw hc
      rcases hft with hft | ⟨rfl, hw', hlv⟩ | ⟨rfl, ps, b, e, rfl⟩
      · obtain ⟨E, ht⟩ := awit_has hO hTW hw
        show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
        rw [hLrefs]
        exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
          (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
          T' T E (.Env [] []) (by omega) ht
          (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)
                (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)]
              exact hft) _ (lowerV_low _ _ _ _)
      · show O.has_type _ _ (lowerV (cd (L.witCodeTy R _)) (L.sig R).ctors v) _ = true
        rw [hlv]
        exact witV_has_type hO hTQ hw'
      · simp only [lowerV]
        (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        dsimp only at hc
        split at hc
        · -- a lambda's closures are function-typed, which the condition excludes
          exfalso
          obtain ⟨-, As, B, ps, b, h, Ts, U, hTe, -, hn, -, -⟩ := lamVar_spec hc
          rcases hcond with h0 | hne
          · rw [hLfnT] at h0
            rw [h0] at hn
            cases hn
          · exact hne As B hTe
        · next hls =>
          have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
          simp only [hln]
          split at hc
          · next hΓ =>
            have hT : T = .IntegerType := by revert hc; cases T <;> simp
            subst hT
            simp only [hΓ]
            split
            · rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
            · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
              rw [hi]
              rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
          · next hΓ =>
            have hT : T = .SetType .IntegerType := by
              simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
              next A => cases A <;> simp
            subst hT
            simp only [hΓ]
            obtain ⟨is, hn, hi⟩ := sdRest_getD L bs y
            rw [hi]
            exact has_type_intSet hO hTQ _ hn
          · next hΓ hΓs =>
            have hT : T = .BooleanType := by revert hc; cases T <;> simp
            subst hT
            split
            all_goals first | (exfalso; exact hΓ ‹_›) | (exfalso; exact hΓs ‹_›) | (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
        rotate_right
        · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
          obtain ⟨hT, k, hk⟩ := hc
          have hT : T = .IntegerType := by revert hT; cases T <;> simp
          subst hT
          obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp only [hk,
            Option.isSome_some, ite_true] <;> (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, -⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact witV_has hO hTQ (show WitV (.TupleV (Ts.map dflt)) (.TupleType Ts) from tup_dflt hT)
/-- The free functions of the program have bodies that the graph of the applications gives. -/
private theorem noInput_bodies {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hGsome : ∀ g', appGraph cd O R L (codesT cd) (dataOf r) g' ≠ none →
      (∀ p ∈ L.gf, p.2 ≠ g') →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc, p.1 = g') ∨ ∃ t ∈ L.tys, t.1 = g')
    (hlcN : ∀ p ∈ L.lc, ∀ s ∈ freeSigs r, s.name ≠ p.1) :
    (freeBodies R r L0).length = (freeSigs r).length ∧
      ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.app = false → p.1.fail = false →
        (appGraph cd O R L (codesT cd) (dataOf r) p.1.name = none ∧
          HasTy (dataOf r) (sigsR r) p.1.params p.2 p.1.ret) ∨
        GraphTy (appGraph cd O R L (codesT cd) (dataOf r)) (dataOf r) p.1 := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfree⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hψ⟩, hψr⟩,
    hυ⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, -⟩, hlmc⟩, hgtc⟩, hwac⟩, ⟨-, htypc⟩⟩, -⟩ := hlink
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have hgfnd : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  have hU := unintsCheck_spec hυ
  refine ⟨by simp [freeBodies], fun p hp hpA hpF => ?_⟩
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hF := foData_of_check hsrc'.1.1.1.1
  have hD := dataOk_of_check hsrc'.1.1.1.1
  by_cases ha : ((L.sig R).apps p.1.name).isSome = true
  · -- a function that applications of function values call
    right
    obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp ha
    have hk' : (L.appTy R p.1.name).bind (fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k)) = some (ks, k) := hk
    obtain ⟨T, hT, _⟩ := Option.bind_eq_some_iff.mp hk'
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
    rotate_right
    · -- a function of the query that the certificate states applies function values
      obtain ⟨Ts, U, hTU, -, -, -, hfw, -⟩ := waCheck_spec (hwac _ (Inox.Lowered.mem_of_lookup hwl))
      simp only at hTU
      subst hTU
      obtain ⟨-, -, hres, hSD, ⟨Ts', hps, hTs'⟩, -⟩ :=
        waFree_spec (hfw _ (List.of_mem_zip hp).1) rfl
      exact appGraph_ty hD (foData_of_source hsrc) hT hSD hps
        (fun T hT0 => by simp [qArg, hTs' T hT0]) hdm (.inl hres)
    rotate_right
    · exact absurd rfl ((gtCheck_names (hgtc _ (Inox.Lowered.mem_of_lookup hgl))).2.2 _
        (List.of_mem_zip hp).1)
    · obtain ⟨Ts, U, hxT, hgT, -, -, -, -, hSD, hsig⟩ :=
        appCheck_spec (appCheckL_plain (hψ _ (List.mem_of_find?_eq_some hf))
          (List.of_mem_zip hp).1 (by simp))
      obtain ⟨s, hs, hsn, hsr, hsc, Ts', hsp, hTs'⟩ := hsig.resolve_right fun h =>
        h.1 _ (List.of_mem_zip hp).1 (by simp)
      simp only at hgT hsn hsr hsc
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      have hr : resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret = true ∨
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType := by
        cases hrc : L.resCode p.1.name with
        | none => exact .inl (hsr hrc)
        | some g0 =>
          refine .inr ⟨?_, hsc g0 hrc⟩
          have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
          obtain ⟨Ts0, Ts1, U1, hxT', -⟩ :=
            rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
          rw [hxT] at hxT'
          simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
          exact ⟨Ts1, U1, hxT'.2⟩
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hr
    · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
        hTs'⟩ :=
        rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm (.inl hsr)
  by_cases hu : L.υ.any (·.2 == p.1.name) = true
  · -- a function of no parameters that gives the code of an interpretation
    right
    obtain ⟨⟨f, c⟩, hm, hc⟩ := List.any_eq_true.mp hu
    simp only [beq_iff_eq] at hc
    subst hc
    obtain ⟨-, -, -, -, -, hψc, hψrc, s, hs, hsn, hsp, hsr⟩ := hU.2 _ _ hm
    have hps : p.1 = s := by
      have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
      rw [sigsR, List.map_append] at hnd
      exact eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
    have hT : L.appTy R p.1.name = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
    obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == p.1.name) = some q := by
      rcases h' : L.υ.find? (·.2 == p.1.name) with _ | q
      · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
      · exact ⟨q, h'⟩
    refine ⟨_, by simp only [appGraph, hT, hq]; rfl, fun vs v _ hv => ?_⟩
    cases hv
    rw [hps, hsr]
    exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hmg : L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name) = true
  · -- a free function that a function that merges maps calls
    right
    obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hmg
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, hmk, -, sh, hsh, hshn, hshp, hshr⟩,
      ⟨sc, hsc, hscn, hscp, hscr⟩, -, hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · have hps : p.1 = sh :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsh
          (hshn.trans hc).symm
      rw [hps]
      exact Inox.MergeFn.mergeG_ty hD hmk
        (by rw [hshn]; exact merge_graphH hm hTh fun q hq => (hυm q hq).1)
        hshp hshr
    · have hps : p.1 = sc :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsc
          (hscn.trans hc).symm
      rw [hps]
      have hGc := merge_graphC (cd := cd) (O := O) (C := (codesT cd)) (D := dataOf r) hm hTc
        (fun q hq => (hυm q hq).2) hmc
      refine ⟨_, (by rw [hscn]; exact hGc), fun vs v _ hv => ?_⟩
      cases hv
      rw [hscr]
      exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hcs : L.cs.any (·.1 == p.1.name) = true
  · -- a free function that constant maps are lowered to calls of
    right
    obtain ⟨⟨g0, K, V⟩, hc0⟩ : ∃ c0, L.cs.find? (·.1 == p.1.name) = some c0 := by
      rcases h' : L.cs.find? (·.1 == p.1.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcs
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have hm0 := List.mem_of_find?_eq_some hc0
    have he0 : g0 = p.1.name := by simpa using List.find?_some hc0
    obtain ⟨⟨s, hs, hsn, hsp, hsr⟩, hk, hT, hυc, hmc, -, -⟩ := constCheck_spec (hcsc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hc0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact const_graph hc0 hT hυc hmc, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    match vs, hvs with
    | [v0], .cons h0 .nil =>
      simp only [Inox.Lowered.constG] at hv
      cases hv
      have hfr := fragTy_of_kind hF hk
      refine ⟨⟨erase_frag hfr.1, erase_frag hfr.2.1, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
        fun vs' v' hvs' heq hv' => ?_⟩
      match vs', hvs' with
      | [v1], .cons _ .nil =>
        simp only [Inox.Lowered.constG] at hv'
        cases hv'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        simp only [trV, trEs, heq]
  by_cases hfps : L.fps.any (·.1 == p.1.name) = true
  · -- a free function that an operation on floating-point numbers is lowered to calls of
    right
    obtain ⟨q, hq0⟩ : ∃ q, L.fps.find? (·.1 == p.1.name) = some q := by
      rcases h' : L.fps.find? (·.1 == p.1.name) with _ | q
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hfps
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨q, h'⟩
    have hm0 := List.mem_of_find?_eq_some hq0
    have he0 : q.1 = p.1.name := by simpa using List.find?_some hq0
    obtain ⟨⟨s, hs, hsn, -, -, hsp, hsr⟩, hT, hυc, hmc, hcs0, hlm, -, -⟩ :=
      fpCheck_spec (g := q.1) (o := q.2) (hfpc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hq0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact fp_graph hq0 hT hυc hmc hcs0 hlm, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    refine ⟨fpFn_ret_ty hv, fun vs' v' hvs' heq hv' => ?_⟩
    rw [bv_args_eq (fpFn_params_bv q.2) hvs hvs' heq, hv'] at hv
    cases hv
    rfl
  by_cases hty : L.tys.any (·.1 == p.1.name) = true
  · -- a typing symbol
    right
    obtain ⟨⟨g0, k, T⟩, ht0⟩ : ∃ t, L.tys.find? (·.1 == p.1.name) = some t := by
      rcases h' : L.tys.find? (·.1 == p.1.name) with _ | t
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hty
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨t, h'⟩
    have hm0 := List.mem_of_find?_eq_some ht0
    have he0 : g0 = p.1.name := by simpa using List.find?_some ht0
    obtain ⟨hsh, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, -, -⟩ := tysCheck_spec (htys _ hm0)
    subst he0
    obtain ⟨A, hA, hr, -, -⟩ := hsh p.1 (List.of_mem_zip hp).1 rfl
    exact graphTy_typingGS (typing_graph (cd := cd) (O := O) (C := codesT cd) (D := dataOf r) ht0
      hT hυc hmc hcs0 hfp0 hlm0 hlc0) hA hr
  by_cases hgfc : L.gf.any (·.2 == p.1.name) = true
  · -- a free function answered by the uninterpreted function that a function of the input calls
    right
    obtain ⟨⟨f, g⟩, hm, he⟩ := List.any_eq_true.mp hgfc
    simp only [beq_iff_eq] at he
    subst he
    obtain ⟨⟨u, Ts, U, hi, hsig⟩, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hty0, -, -⟩ :=
      gfCheck_spec (hgfnd.2 _ hm)
    obtain ⟨-, -, hps, hret⟩ := hsig p.1 (List.of_mem_zip hp).1 rfl
    obtain ⟨-, -, hTs, hU⟩ := gfInfo_spec hi
    refine ⟨_, gf_graph (cd := cd) (O := O) (C := codesT cd) (D := dataOf r) hgfnd.1 hm hi hT
      hυc hmc hcs0 hfp0 hlm0 hlc0 hty0, ?_⟩
    rw [hps, hret]
    exact gfFn_ty hTs hU
  left
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases hGsome _ hne (fun q hq hqe => hgfc (List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩)) with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩ |
      ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨t, ht, hte⟩
    rotate_right
    rotate_right
    rotate_right
    · rcases List.mem_append.mp ht with ht | ht
      · exact (gtCheck_names (hgtc _ ht)).2.2 _ (List.of_mem_zip hp).1 hte.symm
      · exact ha (by rw [← hte]; exact wa_apps hwac ht (List.of_mem_zip hp).1 hte.symm)
    · rcases List.mem_append.mp hq with hq | hq
      · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ (List.of_mem_zip hp).1 hqe.symm
      · exact hlcN q hq _ (List.of_mem_zip hp).1 hqe.symm
    · exact hty (List.any_eq_true.mpr ⟨t, ht, by simp [hte]⟩)
    · obtain ⟨Ts, U, -, hgT, -⟩ := appCheckL_spec (hψ _ hx)
      apply ha
      show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
      rw [hgT]
      rfl
    · obtain ⟨-, Ts, U, -, hgT, -⟩ := rappCheck_spec (hψr _ hx)
      apply ha
      show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
      rw [hgT]
      rfl
    · exact hu (List.any_eq_true.mpr ⟨_, hf', by simp⟩)
    · obtain ⟨m, hm, he⟩ := hf'
      exact hmg (List.any_eq_true.mpr ⟨m, hm, by rcases he with he | he <;> simp [he]⟩)
    · exact hcs (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
    · exact hfps (List.any_eq_true.mpr ⟨q', hq', by simp [hqe']⟩)
  · have h := hfree p hp
    simp only [hpA, hpF, Bool.false_eq_true, ↓reduceIte, ha, hu, hmg, hcs, hfps, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hD hF _ _ _ k (h.2.trans hk)
/-- The refinements of the fields of the constructors of the datatypes of `ns` in the program are
predicates of `PureExpr` on their variables. -/
def ProgPure (ns : List Id) (D : List Data) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs ps, findCtor D c = some (d, i, fs) → ns.contains d.name = true →
      lookup_ctor cs c = .Ok (.Constructor c d.name ps) →
      ∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q

theorem progPure_programWithR {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} {ns : List Id} (hsd : simpleDataN ns D = true)
    (hR : R.all (fun r => Inox.Input.pureExprCheck r.2.2.1 r.2.2.2) = true) :
    ProgPure ns D (programWithR D R eqs extra fe) := by
  simp only [programWithR, ProgPure]
  intro c d i fs ps hc hn hl x y T q hm
  rw [lookup_ctor_ofR R hc] at hl
  cases hl
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
  simp only [refineParams, List.mem_map] at hm
  obtain ⟨f, hf, he⟩ := hm
  simp only [Param.Param.injEq] at he
  obtain ⟨_, he⟩ := he
  unfold refineTy at he
  split at he
  · next r0 c0 f0 y0 q0 hfind =>
    cases he
    have hrm := List.mem_of_find?_eq_some hfind
    exact Inox.Input.pureExprCheck_sound (List.all_eq_true.mp hR _ hrm)
  · have := simpleTyN_field hsd hd hn hmem hf
    rw [he] at this
    simp [simpleTyN] at this

theorem has_type_propV_false {O : Oracle} {P : Program} {env : Env} {t : Expr} {e : Env}
    {ns : List Id} {T : Ty} (hs : simpleTyN ns T = true) :
    O.Det (.has_type P env (.PropV t e) T) false := by
  cases T <;> simp only [simpleTyN] at hs <;> (try cases hs) <;>
    exact Oracle.Det.leaf fun _ _ => rfl

theorem pht_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → simpleTyN ns T = true → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      List.Forall₂ FieldParam ps fs →
      (∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q) →
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2) →
      O.WF (.params_have_types P env vs ps)
  | [], [], _, _, _, _, _, _ => by wf_leaf
  | [], _ :: _, _, _, _, _, _, _ => by wf_leaf
  | _ :: _, [], _, _, _, _, _, _ => by wf_leaf
  | v :: vs, .Param x T :: ps, f :: fs, env, .cons hp hF, hpure, hv, hf => by
    obtain ⟨hf1, hf2⟩ := hf f (.head _)
    obtain ⟨β, h1⟩ := ih v f.2 env (hv v (.head _)) hf1 hf2
    have hT : O.WF (.has_type P env v T) := by
      obtain ⟨_, hT | ⟨y, q, rfl⟩⟩ := hp
      · subst hT; exact ⟨β, h1⟩
      · refine wf_refinement h1 fun hβ => ?_
        cases env with
        | Env t bs =>
          refine Inox.Typing.holds_pure_wf hO (hpure x y f.2 q (.head _)) (fun t' e he => ?_) t bs
          subst he hβ
          exact absurd (Oracle.Det.functional _ _ _ h1 (has_type_propV_false hf1)) (by simp)
    obtain ⟨β', h1'⟩ := hT
    exact wf_params_cons h1' fun _ => pht_wf_r hO ih vs ps fs _ hF
      (fun x y T q h => hpure x y T q (.tail _ h)) (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg))

/-- The typing of values of a type of `simpleTy`, in datatypes whose fields are of such types and
refined by predicates of `PureExpr`, is well-founded. -/
theorem has_type_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpu : ProgPure ns D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · rename_i Ts
      cases u
      case TupleV vs =>
        exact wf_tuple_of (ht_wf (has_type_wf_r hO hD hsd hPD hpu k) vs Ts env (tup_sizes hk)
          (tup_fieldsN hs hT))
      all_goals wf_leaf
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        apply wf_adt
        intro c1 s2 fields s3 tparams inv eqf hl hsort hss _
        obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hl
        obtain ⟨⟨ps, hlc, hF⟩, hls⟩ := hPD.1 c d i fs hc
        obtain ⟨hd, hi⟩ := findCtor_spec hc
        have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
        rw [hlc] at hl
        cases hl
        have hn : ns.contains d.name = true := hss ▸ hs
        have hf : ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨simpleTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
        have hpc := hpu c d i fs _ hc hn hlc
        obtain ⟨w, hw⟩ := pht_wf_r hO (has_type_wf_r hO hD hsd hPD hpu k) vs _ fs
          (.Env (bind_types tparams _ (env_types _)) []) hF hpc hv hf
        refine ⟨w, hw, fun _ f hf' => ?_⟩
        by_cases hsn : s = d.name
        · subst hsn; rw [hls] at hsort; cases hsort; cases hf'
        · exact absurd ‹s = d.name› hsn
      all_goals wf_leaf

/-- The typing of the sorts of `qdOf` in the program of Logos is well-founded. -/
theorem qdOf_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hD : DataOk (dataOf r)) (hL : L0.refinements R = L.refinements R) :
    ∀ s, qdOf R r L s = true → ∀ env v,
      O.WF (.has_type (linkProgram R r L0) env v (.ADTType s [])) := by
  intro s hs env v
  simp only [qdOf, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hR, hsd⟩, hn⟩, hf⟩ := hs
  have hpu : ProgPure (simpleNames (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    progPure_programWithR hsd (hL ▸ hR)
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  exact has_type_wf_r hO hD hsd hPD hpu (sizeOf v + 1) v _ env (Nat.lt_succ_self _)
    (by simp only [simpleTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
    (by simp only [FragTy]; exact hf)

/-- The typing of the values of the datatypes that wrap the integers of the type parameters is
well-founded. -/
theorem wraps_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {D : List Data}
    {Q : Program} (hPD : ProgData D Q) (hwl : wrapLinkCheck L Q = true) :
    ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type Q E v (.ADTType s' [])) := by
  intro a c s' hw E v
  simp only [Link.sig] at hw
  cases hτ : L.τ.lookup a with
  | none => simp [hτ] at hw
  | some c0 =>
    cases hτs : L.τs.lookup a with
    | none => simp [hτ, hτs] at hw
    | some s0 =>
      simp only [hτ, hτs, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hwc := List.all_eq_true.mp hwl (a, _) (Inox.Lowered.mem_of_lookup hτ)
      simp only [hτs] at hwc
      exact wrap_wf hO hPD hwc E v

/-! ## The typing symbols as guards of quantifiers

A quantifier over a refined type is guarded in the query by the call of the typing symbol of its
type. Where the graph answers that symbol by `typingGS`, the call is the guard that `GuardOk` asks
for (`guardOk_typing`), and every typing symbol of a link that the check accepts is one
(`guardsOk_link`). -/
section GuardTyping

/-- A call of a function that the graph answers, at the value of a variable, is the answer at the
value. -/
theorem feval_graph_call {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      g [u] := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_right hn, hG]

/-- Without fuel, a call is out of fuel. -/
theorem feval_call_nofuel {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {n : Int} (hn : n ≤ 0) (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      .OutOfFuel := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_left hn]

theorem codesT_some {cd : Ty → Value → Int} {j : Int} {B : Value → Prop} {u : Value}
    (h : codesT cd j = some B) (hb : B u) : ∃ T, cd T u = j := by
  simp only [codesT] at h
  split at h
  · cases h; exact hb
  · cases h

mutual
/-- A value related by `VR`, with the codes of `codesT`, to `v1` has a lowering (`LowOf`) of the
SMT value of `v1`: the codes of its function values are codes at some type, which the lowering
may take, and the rest of the lowering is fixed up to the type arguments of the data values, which
the SMT value doesn't read. -/
theorem vr_low {K : Id → Option Id} {cd : Ty → Value → Int} (D : List Data) :
    ∀ {v v1 v2 : Value}, VR K (codesT cd) v v1 → VR K (codesT cd) v v2 → LowOf cd K v v2 →
      ∃ u, LowOf cd K v u ∧ trV D u = trV D v1
  | _, _, _, .prim hp, .prim _, hl => ⟨_, hl, rfl⟩
  | _, _, _, .prim hp, .adt _ _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .tuple _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .code _ _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .prop _ _ _ _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .set _ _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .map _ _ _ _, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .map _ _ _ _, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .map hA1 _ _ _, .map hA2 _ _ _, hl => ⟨_, hl, by simp only [trV]; rw [← hA1, ← hA2]⟩
  | _, _, _, .adt hK hs, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .adt hK hs, .adt _ hs', hl => by
    cases hl with
    | adt hl =>
      obtain ⟨us, hus, he⟩ := vrs_low D hs hs' hl
      refine ⟨_, .adt hus, ?_⟩
      simp only [hK, Option.getD_some, trV, trVs_eq]
      rw [he]
    | other _ _ ha => exact absurd rfl (ha _ _ _)
  | _, _, _, .tuple hs, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .tuple hs, .tuple hs', hl => by
    cases hl with
    | tuple hl =>
      obtain ⟨us, hus, he⟩ := vrs_low D hs hs' hl
      refine ⟨_, .tuple hus, ?_⟩
      simp only [trV, trVl_eq, trVs_eq]
      rw [he]
    | other _ ht _ => exact absurd rfl (ht _)
  | _, _, _, .code h hb, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .code h hb, .code _ _, _ => by
    obtain ⟨T, hT⟩ := codesT_some h hb
    exact ⟨_, .clo T, by rw [hT]⟩
  | _, _, _, .prop _ _ _ _, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prop _ _ _ _, .prop _ _ _ _, hl => ⟨_, hl, by simp [trV]⟩
  | _, _, _, .set _ _, .prim hp, _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .set he1 _, .set he2 _, hl => ⟨_, hl, by simp only [trV]; rw [← he1, ← he2]⟩

/-- `vr_low`, member by member. -/
theorem vrs_low {K : Id → Option Id} {cd : Ty → Value → Int} (D : List Data) :
    ∀ {vs vs1 vs2 : List Value}, VRs K (codesT cd) vs vs1 → VRs K (codesT cd) vs vs2 →
      LowOfs cd K vs vs2 → ∃ us, LowOfs cd K vs us ∧ us.map (trV D) = vs1.map (trV D)
  | _, _, _, .nil, .nil, _ => ⟨[], .nil, rfl⟩
  | _, _, _, .cons h hs, .cons h' hs', .cons hl hls => by
    obtain ⟨u, hu, he⟩ := vr_low D h h' hl
    obtain ⟨us, hus, hes⟩ := vrs_low D hs hs' hls
    exact ⟨u :: us, .cons hu hus, by simp only [List.map_cons, he, hes]⟩
end

open Classical in
/-- The call of a typing symbol that the graph answers by `typingGS` is a guard of `GuardOk`,
where the lowerings of the values of the type of the input are typed in the program `P` of the
query at the type `T`, up to their SMT values (`hlow`). -/
theorem guardOk_typing {G : Graph} {O : Oracle} {P : Program} {D : List Data} {Ps : Program}
    {K : Id → Option Id} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id}
    (hG : G f = some (typingGS D O Ps K C env0 k Tin))
    {T : Ty} (hlow : ∀ v v', LTyped O Ps K C env0 k Tin v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) := by
  refine ⟨fun u _ => ?_, fun u n huT h => ?_⟩
  · refine ⟨1, decide (∃ v', trV D v' = trV D u ∧ TypingOf O Ps K C env0 k Tin v'), ?_⟩
    rw [feval_graph_call hG (by decide)]
    rfl
  · have hn : ¬n ≤ 0 := by
      intro hn
      rw [feval_call_nofuel hn] at h
      cases h
    rw [feval_graph_call hG hn] at h
    obtain ⟨v', hv', v, hT⟩ := typingGS_true h
    exact hlow v v' hT u hv' huT

/-- The lowering hypothesis of `guardOk_typing`, for the typing symbol of a type `Tin` of the
input whose lowering is the sort `T` of the parameter (`fieldTyOk`), of a plain kind: a value of
`Tin` and its lowering by the typing symbol have the SMT value of a lowering of the value
(`vr_low`), which is of `T` and typed in the program of Logos. -/
theorem hlow_lower {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : Id → Option Id} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Ty → Value → Int} {k : LK} {Tin T : Ty}
    (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hk : k.plain = true) (hf : fieldTyOk M Tin T = true) :
    ∀ v v', LTyped O (.Program fns cs ss is eqm ft) K (codesT cd) (.Env [] []) k Tin v v' → ∀ w,
      trV D v' = trV D w → HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  intro v v' ⟨ht, hvk⟩ w hw _
  have hf' : fieldTyOk M (O.resolve (env_types (Env.Env [] [])) Tin) T = true := by
    rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hf
  have hvh := lower_vhL hO hTW hM hRC (codesT_code cd) (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) (by omega) ht hf'
  have hl := lowerT_low cs ss cd K Tin v
  obtain ⟨u, hu, htr⟩ := vr_low D (vr_of_vk hk hvk) (hvh _ hl).1 hl
  refine ⟨u, htr.trans hw, (hvh u hu).2, fun env' => ?_⟩
  exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) env' (by omega) ht hf' u hu

/-- The typing symbols of a link that the check accepts are guards of `GuardOk` in its graph, at
the program of the query: the graph answers each by the typing of its type (`typing_graph`), and
the lowerings of the values of that type are typed in the program (`hlow_lower`). -/
theorem guardsOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDo : DataOk (dataOf r)) (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (env : Env) :
    GuardsOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
      env (L.tys.map (·.1)) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, htypc⟩⟩, -⟩ := hlink
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  intro s hs hc y A hp x
  obtain ⟨⟨g0, k, T⟩, ht0⟩ : ∃ t, L.tys.find? (·.1 == s.name) = some t := by
    rcases h' : L.tys.find? (·.1 == s.name) with _ | t
    · simp only [List.contains_iff_mem, List.mem_map] at hc
      obtain ⟨t, ht, he⟩ := hc
      exact absurd (by simpa using he) (by simpa using List.find?_eq_none.mp h' t ht)
    · exact ⟨t, h'⟩
  have hm0 := List.mem_of_find?_eq_some ht0
  have he0 : g0 = s.name := by simpa using List.find?_some ht0
  subst he0
  have hck := htys _ hm0
  obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, -, heq⟩ := tysCheck_spec hck
  have hsf : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with hs' | hs'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs'
      exact absurd rfl (heq e he)
    · exact hs'
  obtain ⟨A', hA', hf⟩ := tysCheck_field hck hsf rfl
  rw [hp] at hA'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA'
  subst hA'
  have hG := typing_graph (cd := cd) (O := O) (C := codesT cd) (D := dataOf r) ht0
    hT hυc hmc hcs0 hfp0 hlm0 hlc0
  refine guardOk_typing hG ?_ env x
  intro v v' hv w hw hwT
  rcases hf with ⟨hkp, hf⟩ | hf | hf
  rotate_left
  · -- a sort of sets of primitive values: the set of the distinct values of `w`
    obtain ⟨E, rfl, hE⟩ := primSetSort_spec hf
    obtain ⟨u, hu1, hu2, hu3⟩ := set_guard hO hTQ hDo (progData_programWithR _ _ _ _ _) hE hwT
    exact ⟨u, hu1, hu2, hu3⟩
  · -- the wrapper of a type parameter: the wrapper of the integer that `v` is
    unfold wrapSymOk at hf
    split at hf
    · next c s' =>
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hwo, hR⟩ := hf
      obtain ⟨-, i, tps, rfl, rfl⟩ := hv
      refine ⟨.ADTV c [] [.IntV i], (show trV (dataOf r) (.ADTV c [] [.IntV i]) =
        trV (dataOf r) (.ADTV c tps [.IntV i]) by simp [trV]).trans hw, wrapOk_hasV hwo i, fun env' => ?_⟩
      show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
      rw [hLrefs]
      exact wrap_has_type hO hTQm hwo hR i env'
    · cases hf
  rcases hf with hf | rfl
  · obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _) hO hTW
      hTQm hdm hRC hIL hkp hf v v' hv w hw hwT
    refine ⟨u, hu1, hu2, fun env' => ?_⟩
    show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
    rw [hLrefs]
    exact hu3 env'
  · -- the codes of function values: every integer is of the type of integers
    obtain ⟨i, rfl⟩ := hasV_int hwT
    refine ⟨.IntV i, rfl, hwT, fun env' => ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    rfl

end GuardTyping

open Eo SmtEval Smtm in
/-- A model of the query that a solution of the input gives, through the link `L0`: the
graph `G` of the functions that no equation defines and the values `vs` of the variables of the
query, which make it true (`SolutionQ`), with what the script half asks of them
(`no_solutionQ_of_reachedTrAt`): the functions are of their types and refinements, the
applications and witnesses that the query names are of their values, and the facts that the check
doesn't cover hold. -/
def LinkModelWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ M, Agrees G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
    ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    FactsHoldExcept (Inox.Rules.RulesGood G O (linkProgram R r L0)
      (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
        L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0) X))
      (Inox.Extend.extend r.base r.fresh) r.facts) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-- `LinkModelWith`, with the typings of the variables of the query (`typedVarsX`). -/
abbrev LinkModel (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  LinkModelWith O R r L0 (typedVarsX R r L0) G vs

/-- The base of `LinkModel`, without trusting the facts that the check doesn't cover: the
graph `G` is that of a link `L` that `linkCheckAt` accepts, and at the values `bs` of the
variables of the query, the base clauses hold whatever the values of `cxVars` (`SkolemsFree`)
and the sets of refined integers satisfy their predicates (`SetBsOk`). -/
def LinkModelBase (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∃ L, linkCheckAt R r L = true ∧
    G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph G (dataOf r) O R.program (L0.sig R).ctors
      (codesT (linkCd O R.program)) L0.tys ∧
    ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      Inox.Rules.TypedVars (dataOf r) O R.program (L0.sig R).ctors
        (codesT (linkCd O R.program)) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) L0.tys (L0.typedVars R)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    SkolemsFree G O (linkProgram R r L0) R r L0 bs ∧
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0)) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-- Every value `v` paired with a non-function variable type `T` in `Γ` is determined by the
oracle to have type `T` in program `P` under the empty environment. -/
def NonFunTyped (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true) vs (Γ.map Prod.snd)

open Eo SmtEval Smtm in
/-- `LinkModel`, without the `L0.fnT.isEmpty` gate: every non-function query variable is
unconditionally typed (`NonFunTyped`), and `reachedCoveredT` runs with `typed := true`. -/
def LinkModelTypedWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  NonFunTyped O (linkProgram R r L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) vs ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ M, Agrees G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
    ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    FactsHoldExcept (Inox.Rules.RulesGood G O (linkProgram R r L0)
      (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
        true (appRefsOf R r L0) [] [] (witFlag R r L0) X))
      (Inox.Extend.extend r.base r.fresh) r.facts) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-- `LinkModelTypedWith`, with the typings of the variables of the query (`typedVarsX`). -/
abbrev LinkModelTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  LinkModelTypedWith O R r L0 (typedVarsX R r L0) G vs

/-- The base of `LinkModelTyped`, without trusting uncovered facts and without the
`L0.fnT.isEmpty` gate: every non-function query variable satisfies `NonFunTyped`. -/
def LinkModelBaseTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  NonFunTyped O (linkProgram R r L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) vs ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∃ L, linkCheckAt R r L = true ∧
    G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph G (dataOf r) O R.program (L0.sig R).ctors
      (codesT (linkCd O R.program)) L0.tys ∧
    ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      Inox.Rules.TypedVars (dataOf r) O R.program (L0.sig R).ctors
        (codesT (linkCd O R.program)) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) L0.tys (L0.typedVars R)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    SkolemsFree G O (linkProgram R r L0) R r L0 bs ∧
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0)) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

mutual
/-- Two values represent identical nested integer sets up to the type annotations on `SetV`. -/
inductive SameSetV : Value → Value → Prop
  | int (i : Int) : SameSetV (.IntV i) (.IntV i)
  | set (A B : Ty) (xs ys : List Value) : SameSetVs xs ys → SameSetV (.SetV A xs) (.SetV B ys)

/-- Pointwise `SameSetV` across lists of nested-set element values. -/
inductive SameSetVs : List Value → List Value → Prop
  | nil : SameSetVs [] []
  | cons (x y : Value) (xs ys : List Value) :
      SameSetV x y → SameSetVs xs ys → SameSetVs (x :: xs) (y :: ys)
end

/-- Whether `T` is `.IntegerType` or a nested `.SetType` over `.IntegerType`. -/
def isIntOrIntSet : Ty → Bool
  | .IntegerType => true
  | .SetType A => isIntOrIntSet A
  | _ => false

/-- Whether `T` is an arbitrary-depth nested set over `.IntegerType` (`setTyN k`). -/
def isIntSetTy : Ty → Bool
  | .SetType A => isIntOrIntSet A
  | _ => false

theorem ekOf_intOrIntSet (τ : List (Id × Id)) (ds : Id → Bool) :
    ∀ {A : Ty}, isIntOrIntSet A = true → ∃ e, ekOf τ ds A = some e
  | .IntegerType, _ => ⟨.prim .int, rfl⟩
  | .SetType A, h =>
    let ⟨e, he⟩ := ekOf_intOrIntSet τ ds (A := A) h
    ⟨.set e, by simp only [ekOf, he, Option.map_some]⟩
  | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .ADTType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [isIntOrIntSet] at h

private theorem sameSetVs_map_self {f : Value → Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, SameSetV x (f x)) → SameSetVs xs (xs.map f)
  | [], _ => .nil
  | x :: xs, h => .cons x (f x) xs (xs.map f) (h x (.head _))
      (sameSetVs_map_self fun y hy => h y (.tail _ hy))

theorem sameSetV_lowET (cd : Value → Int) (K : Id → Option Id) (τ : List (Id × Id))
    (ds : Id → Bool) (τs : List (Id × Id)) (M : List (Ty × Id)) (cs : List Constructor)
    (ss : List ADTSort) :
    ∀ {A : Ty}, isIntOrIntSet A = true → ∀ {e : EK}, ekOf τ ds A = some e →
      ∀ {v : Value}, OfTy cs ss A v → SameSetV v (lowET cd K τs M e A v)
  | .IntegerType, _, _, he, _, hv => by
    cases he; cases hv; exact .int _
  | .SetType A, hA, _, he, _, hv => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    cases hv with
    | @set _ A' xs hall =>
      simp only [lowET]
      exact .set _ _ _ _ (sameSetVs_map_self fun y hy =>
        sameSetV_lowET cd K τ ds τs M cs ss (A := A) hA he' (hall y hy))
  | .BooleanType, h, _, _, _, _ | .UnitType, h, _, _, _, _ | .CharType, h, _, _, _, _
  | .RealType, h, _, _, _, _ | .StringType, h, _, _, _, _ | .BVType _ _, h, _, _, _, _
  | .FPType _ _, h, _, _, _, _ | .RoundingModeType, h, _, _, _, _ | .TypeParameter _, h, _, _, _, _
  | .TupleType _, h, _, _, _, _ | .BagType _, h, _, _, _, _ | .MapType _ _, h, _, _, _, _
  | .FunctionType _ _, h, _, _, _, _ | .ADTType _ _, h, _, _, _, _
  | .RefinementType _ _ _, h, _, _, _, _ | .PropType, h, _, _, _, _
  | .PiType _ _, h, _, _, _, _ | .SigmaType _ _, h, _, _, _, _ => by
    simp [isIntOrIntSet] at h

set_option maxHeartbeats 800000 in
/-- Shared core of `input_link_model_base_nest` and `input_link_model_base_nest_typed`, retaining
the full `(L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B)` typing conclusion from `noInput_typed`. -/
private theorem input_link_model_base_nest_core {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (_hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs',
      (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
      RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
      (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
      ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.DetC QEquiv.SQ (.has_type (linkProgram R r L0) (Env.Env [] []) v T) true) vs'
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs → witFlag R r L0 = true →
        WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
      (∃ L, linkCheckAt R r L = true ∧
        G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph G (dataOf r) O R.program (L0.sig R).ctors
      (codesT (linkCd O R.program)) L0.tys ∧
    ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      Inox.Rules.TypedVars (dataOf r) O R.program (L0.sig R).ctors
        (codesT (linkCd O R.program)) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) L0.tys (L0.typedVars R)) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        SkolemsFree G O (linkProgram R r L0) R r L0 bs ∧
        SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0)) ∧
      SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      (∀ bsIn bsOut,
        bind_all (R.vars.map Prod.fst) vs = .Ok bsIn →
        bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bsOut →
        ∀ x q T, (x, q) ∈ L0.ρ → L0.pre q = some x →
          R.vars.lookup x = some T →
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some T →
          isIntSetTy T = true →
          ∃ v v', lookup_var bsIn x = .Ok v ∧ lookup_var bsOut q = .Ok v' ∧ SameSetV v v') := by
  intro vs ⟨hvsT, hff, bs, hbs, hsol⟩
  let cd : Ty → Value → Int := linkCd O R.program
  have hCC : ClassCd O R.program cd := classCd_link
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := closed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsC := hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI0 := typed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars_erased hvsI0 hvsE
  have hvs := hvsI0.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  have hvsN := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLrr, hLur, hLar, hLp0, hFb0, hLcx, hLρ, hLfnT, hLap, hLlm,
      hLla, hLlc, hLtys, hLL, hLτs, hLed⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧ L0.resultRefs R r = L.resultRefs R r ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧ L0.appRefs R r = L.appRefs R r ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ ∧ L0.fnT = L.fnT ∧ L0.appTy R = L.appTy R ∧ L0.lm = L.lm ∧ L0.la = L.la ∧
      L0.lc = L.lc ∧ L0.tys = L.tys ∧ (L = { L0 with ur := [] } ∨ L = L0.withRefs R r) ∧
      L0.τs = L.τs ∧ L0.elemData R = L.elemData R := by
    unfold linkCheck at hlink
    rcases Bool.or_eq_true_iff.mp hlink with h | h
    · exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, .inl rfl, rfl, rfl⟩
    · exact ⟨_, (Bool.and_eq_true_iff.mp h).2, (withRefs_refinements _).symm,
        (withRefs_ctors _).symm, rfl, rfl, (withRefs_resultRefs _).symm, .inr (withRefs_ur _),
        (withRefs_appRefs _).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr rfl, rfl, rfl⟩
  have hlinkL := hlink
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, hinvb⟩,
    hlmc⟩,
    hgtc⟩, hwac⟩, ⟨hheld, htyp⟩⟩, hgnd, hgk⟩ := hlink
  have hBI : InvsBool O R.program := invsBool_sound hO hinvb
  have hIH : InvsHeld O R.program := invsHeld_of_heldOk hheld
  have hRH : RefsHeld O R.program (heldSet R.funs) := refsHeld_of_heldOk hheld
  have hF : Funs R.program (linkProgram R r L0) (L.sig R) := by
    intro f g ks k hf
    have hf' := hf
    simp only [Link.sig] at hf'
    split at hf'
    · next g0 ks0 k0 h1 h2 =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf')).1
      subst g0
      have hc := hfuns (f, g) (Inox.Lowered.mem_of_lookup h1)
      simp only [hf] at hc
      unfold funCheck at hc
      split at hc
      · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
        exact ⟨tp, ps, ps', b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, funBodyCheck_sound hl⟩
      · cases hc
    · cases hf'
  have hFb : Funs R.program (linkProgram R r L0) (L.sig R).base := by
    intro f g ks k hf
    obtain ⟨-, g', hg'⟩ := rfuns_funs (L := L) (R := R) hf
    have hc := hrfuns (f, g') hg'
    simp only [show (L.sig R).rfuns f = some (g, ks, k) from hf] at hc
    unfold funCheck at hc
    split at hc
    · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
      exact ⟨tp, ps, ps', b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, funBodyCheck_sound hl⟩
    · cases hc
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) := by
    refine ⟨fun c c' hc => ?_, fun c d c' hc hd => ?_, fun f g f' hf hg => ?_,
      fun c s tps ks hk => ?_, fun c p fs B hv => ?_, sortEq_programWithR _ _ _ _,
      fun c s tps ks hk hs => ?_, fun s hs c => ?_⟩
    rotate_left 5
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        have hE : (L.sig R).eqSorts = ((L.eqList R).contains ·) := rfl
        rw [hE]
        have hl' := hl
        unfold Link.eqList at hl' ⊢
        dsimp only at hl' ⊢
        rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact hok)] at hl' ⊢
        simp only [Link.sig] at hk
        split at hk
        · next c' c0 s0 fs h1 h2 =>
          cases hk
          have := List.all_eq_true.mp hok.2 (c, c') (Inox.Lowered.mem_of_lookup h1)
          simp only [h2, hl', Bool.not_true, Bool.false_or] at this
          exact this
        · cases hk
      · exact absurd rfl hne
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        simp only [sort_equality, InputRead.program]
        split
        · split
          · next h2 =>
            have := List.all_eq_true.mp hok.1 _ (Inox.Simplified.lookup_sort_mem h2)
            simpa using this
          · rfl
        · rfl
      · exact absurd rfl hne
    · have hk := hctors (c, c') (Inox.Lowered.mem_of_lookup hc)
      simp only [show (L.sig R).ctors c = some c' from hc] at hk
      unfold ctorCheck at hk
      split at hk
      · next c0 s fs c1 s' fs' h1 h2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨rfl, rfl⟩, hs'⟩, hfs⟩ := hk
        rw [← hLrefs] at h2
        exact ⟨fs, fs', ⟨s, h1⟩, ctorOf_of h2 hs', fieldsOk_of hfs⟩
      · cases hk
    · have hk := hκ (c, c') (Inox.Lowered.mem_of_lookup hc) (d, c')
        (Inox.Lowered.mem_of_lookup hd)
      simp only [show (L.sig R).ctors c = some c' from hc,
        show (L.sig R).ctors d = some c' from hd] at hk
      simpa using hk
    · have hk := hσ (f, f') (Inox.Lowered.mem_of_lookup hf) (g, f')
        (Inox.Lowered.mem_of_lookup hg)
      simp only [show (L.sig R).fields f = some f' from hf,
        show (L.sig R).fields g = some f' from hg] at hk
      simpa using hk
    · have hk' := hk
      simp only [Link.sig] at hk'
      split at hk'
      · next c' c0 s0 fs h1 h2 =>
        cases hk'
        have hf := hfk (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hf
        have hc := hctors (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [show (L.sig R).ctors c = some c' from h1] at hc
        unfold ctorCheck at hc
        rw [h2] at hc
        split at hc
        · next c2 s2 fs2 c1 s' fs' he _ =>
          cases he
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hc
          exact ⟨fs, ⟨_, h2⟩, fieldKinds_instFields (fieldKinds_of hf)⟩
        · cases hc
      · cases hk'
    · simp only [Link.sig] at hv
      split at hv
      · next c0 s fs0 h1 =>
        split at hv
        · next s0 tps inv eq h2 =>
          split at hv
          · next g tps' p0 _ _ B0 h3 =>
            split at hv
            · next hg =>
              subst hg
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl, rfl⟩ := hv
              exact ⟨_, _, _, _, _, _, c0, s, s0, tps, eq, g, tps', rfl, h1, h2, ⟨_, _, h3⟩⟩
            · cases hv
          · cases hv
        · cases hv
      · cases hv
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  -- the lambdas whose closures' codes the link names by constants
  have hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1.2 p (hLlc ▸ hp)
    rcases hLL with rfl | rfl <;> exact h'
  have hGsome : ∀ g', appGraph cd O R L (codesT cd) (dataOf r) g' ≠ none →
      (∀ p ∈ L.gf, p.2 ≠ g') →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨ (∃ p ∈ L.lm ++ L.lc, p.1 = g') ∨
        ∃ t ∈ L.tys, t.1 = g' := by
    intro g' h hgfn
    unfold appGraph at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_left _
          (Inox.Lowered.mem_of_lookup hgl), rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_right _
          (Inox.Lowered.mem_of_lookup hwl), rfl⟩))))))
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr (.inl ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩))))
            · cases hl : L.lm.lookup g' with
              | none =>
                cases hq : L.fps.find? (·.1 == g') with
                | none =>
                  cases hc : L.lc.lookup g' with
                  | none =>
                    cases ht : L.tys.find? (·.1 == g') with
                    | none =>
                      have hgn : L.gf.find? (·.2 == g') = none :=
                        List.find?_eq_none.mpr fun q' hq' he => hgfn q' hq' (by simpa using he)
                      simp [hl, hq, hc, ht, typingGraph, gfGraph, hgn] at h
                    | some t =>
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t,
                        List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht⟩)))))))
                  | some p =>
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                      List.mem_append_right _ (Inox.Lowered.mem_of_lookup hc), rfl⟩)))))))
                | some q =>
                  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, List.mem_of_find?_eq_some hq,
                    by simpa using List.find?_some hq⟩)))))
              | some p =>
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                  List.mem_append_left _ (Inox.Lowered.mem_of_lookup hl), rfl⟩)))))))
  -- the typing symbols of the link
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  -- the free functions answered by uninterpreted functions of the link
  have hgfnd : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  have hgfφ : ∀ f g', (f, g') ∈ L.φ → ∀ p ∈ L.gf, p.2 ≠ g' := fun f g' hm p hp he =>
    (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.1 _ hm he.symm
  have hgfe : ∀ e ∈ r.equations, ∀ p ∈ L.gf, p.2 ≠ (sigOf e).name := fun e he p hp hpe =>
    (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2 e he hpe.symm
  have hgfs : ∀ s ∈ freeSigs r, (s.app = true ∨ s.fail = true) → ∀ p ∈ L.gf, p.2 ≠ s.name :=
    fun s hs hsa p hp hpe => by
      obtain ⟨⟨_, _, _, _, hsig⟩, -⟩ := gfCheck_spec (hgfnd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2
  have hGf : ∀ f g' ks k, (L.sig R).funs f = some (g', ks, k) →
      appGraph cd O R L (codesT cd) (dataOf r) g' = none := by
    intro f g' ks k hf
    by_contra hne
    simp only [Link.sig] at hf
    split at hf
    · next g0 ks0 k0 h1 _ =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf)).1
      subst g0
      rcases hGsome _ hne (hgfφ _ _ (Inox.Lowered.mem_of_lookup h1)) with
        ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs' | hfp' |
        ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
      rotate_right
      rotate_right
      rotate_right
      · exact (gtwa_names hgtc hwac ht).1 _ (Inox.Lowered.mem_of_lookup h1) hte.symm
      · subst hpe
        rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
      · exact (tysCheck_spec (htys _ hty)).2.2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1)
          htye.symm
      · obtain ⟨-, -, -, -, -, -, -, hφ, -⟩ := appCheckL_spec (hψ _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · exact (hU.2 _ _ hf').2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨m, hm, hmg⟩ := hf'
        have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1)
        rcases hmg with hmg | hmg
        exacts [this.1 hmg.symm, this.2 hmg.symm]
      · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
        simp only at hc
        subst hc
        exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨⟨q1, o⟩, hq, hqe⟩ := hfp'
        simp only at hqe
        subst hqe
        exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
    · cases hf
  have hGe : ∀ e ∈ r.equations,
      appGraph cd O R L (codesT cd) (dataOf r) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne (hgfe e he) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩ |
      ⟨⟨q1, o⟩, hq, hqe⟩ | ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).2.1 e he hte.symm
    · rcases List.mem_append.mp hp with hp | hp
      · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
    · exact (tysCheck_spec (htys _ hty)).2.2.2.2.2.2.2.2.2 e he htye.symm
    · obtain ⟨-, -, -, -, -, -, heq, -⟩ := appCheckL_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
    · simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link (cd := cd) (CT := linkCT cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac
    hC.ctorInj
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  -- the counterexamples of quantifiers over function values that the graphs of `wa` apply are
  -- function values of the types of those graphs
  have hCgW : ∀ U g, witFnKind (L.wg R) U = some (.code g) → ∀ vars v,
      O.has_type R.program (.Env [] vars) v U = true → CodeTy O R L g v := by
    intro U g hk vars v ht
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, hTs, hW, hWF, hP, -⟩ := fnTyGraph_wg hf
    refine ⟨_, happ, funPlain_of_has_type hO hTW hs he hTs hW (fun r => ?_) ht,
      fun E => by rw [he]; exact has_type_erase_fn hO hTW hs (fun h => by rw [hP] at h; cases h) ht E⟩
    cases W with
    | FunctionType As W' => exact absurd rfl (hWF As W')
    | _ => trivial
  -- the typing functions of the link
  have htyp' := htyp
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at htyp'
  rw [← hLp0] at htyp'
  obtain ⟨htf, htfe, -⟩ := htyp'
  have hGtyp : ∀ T g s', (T, g, s') ∈ L.typFns → appGraph cd O R L (codesT cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := htfe _ hm
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  have hUp : UpOk (appGraph cd O R L (codesT cd) (dataOf r)) O R.program (linkProgram R r L0) (L.sig R)
      (codesT cd) (CodeTy O R L) (upV L (L.targs R))
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else [])
      (linkCT cd R L) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_, fun vs => by simp [upV],
      fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true] at hc
      obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := (codesT cd)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO [] hc.1.1) h
      exact ⟨a1, a2, a3, .inr (.noClo a4)⟩
    · simp only [Link.sig] at hw
      split at hw
      · next c0 s0 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hc := List.all_eq_true.mp hwl _ (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hc
        exact wrap_typed hO hTQ hc h
      · cases hw
    · simp only [Link.sig] at hm
      exact typing_total hO hTQ htf hGtyp (sizeOf v' + 1) v' (by omega) T g s' E tenv hm h
    · simp only [Link.sig] at hm
      have hc := List.all_eq_true.mp htf _ hm
      simp only [typFnEntryOk] at hc
      cases T with
      | ADTType s Ts =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := codesT cd) (Cd := CodeTy O R L) hO hTW hTQ hdl htf hGtyp
          (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO [] hc.1.1.1.1) h hf
        exact ⟨a1, a2, a3, .inr (.noClo a4)⟩
      | _ => simp at hc
  have hInl0 : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, _, _, hl⟩
      · cases h
    · cases h
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    obtain ⟨tparams, hf⟩ := hInl0 f ps b h
    refine ⟨tparams, hf, fun ts ht => ?_⟩
    obtain ⟨_, _, hf'⟩ : ∃ pts r, lookup_fun R.funs f = .Ok (.FunDef f tparams ps pts r b) := hf
    simp only [Link.sig, hf'] at ht
    simpa using ht.symm
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false
  let AW := (Link.exs R).flatMap (witsC O R.program (L.wg R) L.ω (Env.Env [] bs))
  let AWg := (Link.exs R).flatMap (witsC O R.program (L.wg R) L.ωg (Env.Env [] bs))
  -- and the values of the variables of the definitions of whether two function values differ
  let WD := witVal R L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) O bs
  let gS : (Id → Int) → Id → Value := queryVal cd R r L bs AW AWg WD
  have key : ∀ sk : Id → Int, ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk)) = .Ok bs' ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS sk y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval (appGraph cd O R L (codesT cd) (dataOf r)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true) ∨
        Inox.Bridge.hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        Inox.Bridge.QH (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q) ∧
      FreeOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      RrOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) ∧
      (∀ env, GuardsOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) env (L0.tys.map (·.1))) ∧
      Inox.Rules.TypedVars (dataOf r) O R.program (L.sig R).ctors (codesT cd)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') L.tys
        (L.typedVars R) := by
    intro sk
    let g : Id → Value := queryVal cd R r L bs AW AWg WD sk
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
          g y = if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
            else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsN x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : ∀ T, DataHas (cd T) (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codesT cd)
        R.ctors R.sorts (L.elemData R) := by
      intro T s hs x hx
      obtain ⟨⟨hdk, hinst⟩, -, hft⟩ := elemData_spec hs
      simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
      obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
      have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
          s ∈ L.dataSorts R → (L.sig R).kinds c =
            some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
              fieldKindOf) := by
        intro c s fs hc hs
        have := hκc _ (lookup_ctor_mem hc).1
        simp [hs, Option.isSome_iff_exists] at this
        obtain ⟨c', hc'⟩ := this
        exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
      exact ⟨has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hx
          ⟨by simpa using hsS, by rw [hinst]; rfl⟩,
        (lower_ty hdm (codesT_code cd T) hx hft).1⟩
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
        smKind L.τ (L.elemData R) T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs
      have := hprim _ (Inox.Lowered.mem_of_lookup hx)
      simp only [hf, hs, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hEnv := noInput_env hlinkL hLp0 hFb0 hbs hff hg hl' hDH hpd
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs res,
        unintEvalAt O R.program fuel f θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT cd R L) g (codesT cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
            j = cd (interpTy R f θ) (interpAt R f θ) := by
      intro f c0 g θ hc hg hθ fuel vs r hr
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = f := by simpa using List.find?_some hfd
      subst hff
      -- the type of `f'` at `θ`, which applications of its function values have
      have hlen : tps.length = θ.length ∧ L.xTy R f' = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f' with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain rfl := htp0 hθs
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnf⟩ := htpθ θ' hθs
          refine ⟨hl.symm, ?_⟩
          cases tps with
          | nil =>
            rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]
          | cons a as =>
            have hfv : R.fvTy f' = none := by simp [InputRead.fvTy, hvn, hfd]
            simp [Link.xTy, hfv, hnf, Link.unintAtTy, hθs, hfd]
      unfold unintEvalAt at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, ite_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps b hl =>
        obtain ⟨hmi, ps', b', hi⟩ := lookup_interpretation_mem hl
        simp only [Interpretation.Interpretation.injEq] at hi
        obtain ⟨h1, h2, rfl, rfl⟩ := hi
        subst f0 tps0
        split at hr
        · next bs hbs =>
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have htps : R.unintTparams f' = tps := by simp [InputRead.unintTparams, hfd]
          have hw : interpAt R f' θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
            simp only [interpAt, hl, hty, htps]
          have hft := (hit.2 f' tps T hfm θ ps b hmi hlen.1).1
          have hht := (hit.2 f' tps T hfm θ ps b hmi hlen.1).2
          have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := by
            obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            exact hgT.trans hxT.symm
          have hdT : erase (interpTy R f' θ) = erase (L.dTy R g) := by
            rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
          refine ⟨interpAt R f' θ, cd (interpTy R f' θ) (interpAt R f' θ), _, ?_,
            (codesAt_ct (linkCT_ct hdT _) _).trans (codesT_eq cd (interpTy R f' θ) (interpAt R f' θ)),
            ⟨interpTy R f' θ, rfl⟩, ?_, ?_⟩
          · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            rw [hw]
            refine ⟨_, hgT.trans hxT.symm, funTyped_plain hO hTW hft, fun E => ?_⟩
            have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
              rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
            rw [erase_plainTy]
            exact has_type_erase_isFn hO hTW hfn (fun ht => by
              have := htot ht; rwa [hθ] at this) hht E
          · rw [hw, fapply_interp hpos hbs]; exact hr
          · have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
            obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
              rcases h' : L.υ.find? (·.2 == c0) with _ | q
              · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
              · exact ⟨q, h'⟩
            have hq1 : q = (f', c0) := by
              have hqm := List.mem_of_find?_eq_some hq
              have hqe : q.2 = c0 := by simpa using List.find?_some hq
              exact eq_of_nodup_map hU.1 hqm hm hqe
            subst hq1
            exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl, rfl⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    have hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs res,
        unintEval O R.program fuel f vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT cd R L) g (codesT cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
          ∀ t, (L.sig R).utyp f = some t →
            ∃ gt, appGraph cd O R L (codesT cd) (dataOf r) t = some gt ∧
              gt [.IntV j] = .Ok (.BoolV true) := by
      intro f c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, hj⟩ :=
          hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs r (by rw [unintEval_at]; exact hr)
        refine ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, fun t ht => ?_⟩
        rw [hj]
        exact utyp_graph hO hTW hit htys ht
      · cases h
    have hUnT : ∀ f θ c g, (L.sig R).unintsT f = some (θ, c, g) → ∀ fuel vs res,
        unintEvalAt O R.program fuel f θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT cd R L) g (codesT cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f θ c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 θ0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, -⟩ :=
          hUnG f c0 g0 θ0 hc hg (by rw [hθ]; rfl) fuel vs r hr
        exact ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6⟩
      · cases h
    -- the functions of the input whose calls the graph answers by the values of the
    -- uninterpreted functions that their bodies call
    have hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        fcall noGraph O R.program fuel f tps tenv vs = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd⟩, -, hTs, -⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := fcall_inv (G := noGraph) rfl
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [feval_unint hO (Inox.Subst.feval_vars (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_sort hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_of_sortV hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hty0,
          gfFn_eq hO hTW hb hsv⟩
      · cases h
    -- the same of the calls of these functions in the semantics
    have hGFs : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        call O R.program true fuel f tps tenv vs = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd⟩, -, hTs, -⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := call_inv_sem
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_sort_sem hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_of_sortV hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hty0,
          gfFn_eq_sem hO hb hsv⟩
      · cases h
    -- the typing symbols of integers are answered by the typing of their types
    have hTI : ∀ t T, (L.sig R).tysI t = some T → (refChain T).isSome →
        ∃ gt, appGraph cd O R L (codesT cd) (dataOf r) t = some gt ∧ ∀ i, ∃ b,
          gt [.IntV i] = .Ok (.BoolV b) ∧
            (b = true → O.has_type R.program (.Env [] []) (.IntV i) T = true) := by
      intro t T h hch
      simp only [Link.sig] at h
      split at h
      · next t0 T0 hf =>
        have hT := Option.some.inj h
        subst hT
        refine ⟨_, tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT cd) htys
          t t0 .int T0 hf, fun i => ⟨_, rfl, fun hb => ?_⟩⟩
        have hb := @of_decide_eq_true _ (Classical.propDecidable _) hb
        simp only [TypingOf, LTyped] at hb
        obtain ⟨v', htr, v, hvt, hvk⟩ := hb
        obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hch
        have hI := (refChain_types hO hTW T0 rs hrs hvt).1
        obtain ⟨j, rfl⟩ : ∃ j, v = .IntV j := by
          rw [(hTW.so hO).has_type _ _ _ _ (by wfc_leaf)] at hI
          cases v <;> simp at hI ⊢
        have hv' : v' = .IntV j := vk_primLike_eq (k := .int) rfl rfl hvk
        subst hv'
        simp only [trV] at htr
        injection htr with htr
        subst htr
        exact hvt
      · cases h
    -- the closed lambdas that the link names by constants
    have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
      intro p hp
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      have h' := h.1.1.1 p (hLlm ▸ hp)
      obtain ⟨c0, ps0, b0, h0⟩ := p
      simp only [lamCheck] at h' ⊢
      rw [hLfnT, hLap, hLla] at h'
      exact h'
    have hLam : ∀ {Pq : Program} c ps b h n caps, (L.sig R).lams c = some (ps, b, h, n, caps) →
        ∀ env, env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall (appGraph cd O R L (codesT cd) (dataOf r)) O Pq fuel
          p.2 [] [] [] = .Ok w ∧ lookup_var (env_vars env) p.1 = .Ok w) →
        ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i)
          ((L.sig R).lamArgs c) vs →
        Has (L.sig R).kinds (CodeTy O R L) (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps',
          codesAt (linkCT cd R L) h (codesT cd) j = some B ∧ B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧
          (param_ids ps').length = n ∧
          ∃ gc, appGraph cd O R L (codesT cd) (dataOf r) c = some gc ∧ gc vs = .Ok (mkClo h ps' j) := by
      intro _ c ps b h n caps hl env hty0 hcapt _ ws hws
      simp only [Link.sig, Option.map_eq_some_iff] at hl
      obtain ⟨⟨ps0, b0, h0⟩, hlk, he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2, e3, e4, e5⟩ := he
      subst e1 e2 e3 e4 e5
      have hmem := Inox.Lowered.mem_of_lookup hlk
      have hc := hlc _ hmem
      obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ := lamFree_spec (hlmc _ hmem)
      have hgr := lam_graph (cd := cd) (O := O) (C := codesT cd) (D := dataOf r) hlk hTn hυc hmc hcsc'
      obtain ⟨tys, vs⟩ := env
      simp only [env_types] at hty0
      subst hty0
      cases hla : L.la.lookup c with
      | none =>
        have hws0 : ws = [] := by
          cases ws with
          | nil => rfl
          | cons _ _ => exact absurd hws (by simp [Link.sig, hla])
        subst hws0
        simp only [lamCheck, hla, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
        obtain ⟨⟨⟨⟨hpi, -⟩, hcaps, hsc⟩, -⟩, hty⟩ := hc
        split at hty
        · next Ts U hT =>
          simp only [Bool.and_eq_true] at hty
          obtain ⟨⟨hpe, hexc⟩, hib⟩ := hty
          simp only [Option.getD_none, List.map_nil] at hib
          obtain ⟨gt, hgt, hT0, htyp⟩ := lamBodyB_spec hib
          · refine ⟨.fn ⟨_, hT, funPlainE_lam hO hTW (lamTyped_partial htyp) (List.all_eq_true.mp hpi)
                (Inox.Lowered.tysEqB_eq hpe) (by
                  rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe) (Γ := [])
                hT0 (fun x T hx => by simp [ibVarTy] at hx)
                (fun _ _ => ibfEnv_of _ fun x T hx => by simp [ibVarTy] at hx) (noFn_of_params (List.all_eq_true.mp hpi) (Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_closed hO hpi (by simpa [hla] using hsc) (Inox.Lowered.tysEqB_eq hpe) htyp hgt)⟩,
              cd (L.dTy R h0) (.ClosureV ps0 b0 (.Env [] [])), _, Inox.Lowered.fnParams ps0.length,
              ((codesAt_ct (linkCT_ct rfl _) _).trans (codesT_eq cd (L.dTy R h0) _)), ⟨L.dTy R h0, ?_⟩, Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _,
              _, hgr, by simp [hla, capEnv_nil]⟩
            exact (lamClosed_code hO hTW hpi hcaps hsc (Inox.Lowered.tysEqB_eq hpe) hT0 hT _).symm
        · cases hty
      | some as =>
        simp only [Link.sig, hla, Option.getD_some] at hws
        simp only [hla, Option.getD_some] at hwit hnd hgr
        simp only [lamCheck, hla, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hpi, -⟩, hsc⟩, -⟩, hty⟩ := hc
        split at hty
        · next Ts U hT =>
          simp only [Bool.and_eq_true] at hty
          obtain ⟨⟨hpe, hexc⟩, hib⟩ := hty
          obtain ⟨gt, hgt, hT0, htyp⟩ := lamBodyB_spec hib
          · -- the captured variables are integers
            have hIB : IBEnv (as.map fun p => (p.1, .IntegerType)) vs := by
              intro x T hx _ w hw
              obtain ⟨rfl, p, hp, rfl⟩ := ibVarTy_ints hx
              obtain ⟨u, hu, i, rfl⟩ := forall₂_mem hws p hp
              simp only [env_vars] at hu
              rw [hu] at hw
              cases hw
              trivial
            -- the closure is the one in the environment of the values of the captured variables
            have hvs : vs = capEnv ps0 b0 (as.map Prod.fst) ws := by
              have h1 : vs = sort_bindings (trim_vars (.Lambda ps0 b0) [] vs) := by
                simp only [capture, Env.Env.injEq] at hcapt
                exact hcapt.2.symm
              rw [h1, capEnv]
              refine Inox.Canon.sort_trim_eq fun z hz => ?_
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hpi hsc hz)
              obtain ⟨w, ⟨hw1, -⟩, hw2⟩ := lookup_zipB hws hnd p hp
              simp only [env_vars] at hw1
              rw [hw1, hw2]
            refine ⟨.fn ⟨_, hT, funPlainE_lam hO hTW (lamTyped_partial htyp) (List.all_eq_true.mp hpi)
                (Inox.Lowered.tysEqB_eq hpe) (by
                  rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe)
                (Γ := as.map fun p => (p.1, .IntegerType)) hT0 hIB
                (fun _ _ => ibfEnv_ints _ _) (noFn_of_params (List.all_eq_true.mp hpi) (by first | exact Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_ints hO hpi (by simpa [hla] using hsc) (by first | exact Inox.Lowered.tysEqB_eq hpe) (fun x hx _ _ => by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                    obtain ⟨u, hu, i, rfl⟩ := forall₂_mem hws p hp
                    simp only [env_vars] at hu
                    exact ⟨i, hu⟩) htyp hgt)⟩,
              cd (L.dTy R h0) (.ClosureV ps0 b0 (.Env [] (capEnv ps0 b0 (as.map Prod.fst) ws))), _,
              Inox.Lowered.fnParams ps0.length,
              ((codesAt_ct (linkCT_ct rfl _) _).trans (codesT_eq cd (L.dTy R h0) _)), ⟨L.dTy R h0, by rw [hvs]⟩, Inox.Lowered.fnParams_nodup _,
              Inox.Lowered.fnParams_length _, _, hgr, rfl⟩
        · cases hty
    have hLamC : ∀ c ps b h, (L.sig R).lamsC c = some (ps, b, h) → ∀ env,
        env_types env = [] → capture env (.Lambda ps b) = env →
        ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV (L.sig R) (codesT cd) (CodeTy O R L) c p.1 w v) ((L.sig R).lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w →
          LamCT (linkCT cd R L) (L.sig R) c p.1 w v) ((L.sig R).lamArgs c) vs →
        Has (L.sig R).kinds (CodeTy O R L) (.code h) (.ClosureV ps b env) ∧ ∃ j B,
          codesAt (linkCT cd R L) h (codesT cd) j = some B ∧ B (.ClosureV ps b env) ∧
          ∃ gc, appGraph cd O R L (codesT cd) (dataOf r) c = some gc ∧ gc vs = .Ok (.IntV j) := by
      intro c ps0 b0 h0 hl env hty0 hcapt ws hws hwct
      have hlk : L.lc.lookup c = some (ps0, b0, h0) := hl
      have hmem := Inox.Lowered.mem_of_lookup hlk
      obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, hnd, hpi0, hsc, hcapsN, -,
        Ts, U, hT, hpe, hexc, hSx, gt, hgt, hT0, htyp⟩ := lcCheck_spec (hlcc _ hmem)
      have hgr := lc_graph (cd := cd) (O := O) (C := codesT cd) (D := dataOf r) hlk hTn hυc hmc hcsc' hlmn hfpc
      have hpi : (param_types ps0).all intOrBool = true := List.all_eq_true.mpr hpi0
      obtain ⟨tys, vs⟩ := env
      simp only [env_types] at hty0
      subst hty0
      cases hla : L.la.lookup c with
      | none =>
        have hws0 : ws = [] := by
          cases ws with
          | nil => rfl
          | cons _ _ => exact absurd hws (by simp [Link.sig, hla])
        subst hws0
        have hcaps := hcapsN hla
        simp only [hla, Option.getD_none, List.map_nil, List.append_nil, Link.laCtx] at hsc hT0 htyp
        refine ⟨.code ⟨_, hT, funPlainE_lam hO hTW (lamTyped_partial htyp) (List.all_eq_true.mp hpi)
                (Inox.Lowered.tysEqB_eq hpe) (by
              rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe) (Γ := [])
            hT0 (fun x T hx => by simp [ibVarTy] at hx)
                (fun _ _ => ibfEnv_of _ fun x T hx => by simp [ibVarTy] at hx) (noFn_of_params (List.all_eq_true.mp hpi) (Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_closed hO hpi (by simpa [hla] using hsc) (Inox.Lowered.tysEqB_eq hpe) htyp hgt)⟩,
          cd (L.dTy R h0) (.ClosureV ps0 b0 (.Env [] [])), _, ((codesAt_ct (linkCT_ct rfl _) _).trans (codesT_eq cd (L.dTy R h0) _)), ⟨L.dTy R h0, ?_⟩, _, hgr,
          by simp [hla, capEnv_nil]⟩
        exact (lamClosed_code hO hTW hpi hcaps hsc (Inox.Lowered.tysEqB_eq hpe) hT0 hT _).symm
      | some as =>
        simp only [Link.sig, hla, Option.getD_some] at hws hwct
        simp only [hla, Option.getD_some] at hwit hnd hgr hsc hT0 hSx htyp
        obtain ⟨us, hus, hud, hue⟩ := lamArgs_src (S := L.sig R) (cd := cd) (Cd := CodeTy O R L)
          (fun _ _ h => codeTy_clo h) hws
        have hfl : (as.map fun p => ((L.sig R).lamFn c p.1).isSome) = L.laFlags as := rfl
        rw [hfl] at hud
        -- the closure is the one in the environment of the values of the captured variables
        have hvs : vs = capEnv ps0 b0 (as.map Prod.fst) us := by
          have h1 : vs = sort_bindings (trim_vars (.Lambda ps0 b0) [] vs) := by
            simp only [capture, Env.Env.injEq] at hcapt
            exact hcapt.2.symm
          rw [h1, capEnv]
          refine Inox.Canon.sort_trim_eq fun z hz => ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hpi hsc hz)
          obtain ⟨w, hw1, hw2⟩ := lookup_zipB hus hnd p hp
          simp only [env_vars] at hw1
          rw [hw1, hw2]
        -- the captured variables are integers, or function values of integers and Booleans
        have hIB : IBEnv (L.laCtx R as) vs := by
          intro x T hx hib w hw
          obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
          obtain ⟨v, u, hu, hl⟩ := forall₂_mem hws p hp
          simp only [env_vars] at hu
          rw [hu] at hw
          cases hw
          rcases hl with ⟨hn, ⟨i, rfl⟩, -⟩ | ⟨g, hs, -, -⟩
          · have hn' : L.ψ.lookup p.1 = none := hn
            rw [← hTp]; simp [Link.laTy, hn', IBV]
          · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', -, -, -, -, -, hlt, -⟩
            · exact absurd (show L.ψ.lookup p.1 = some g from hs) (by rw [hn']; simp)
            · rw [← hTp, hlt] at hib; simp [isIB] at hib
        have hIBF : ∀ qa, O.ConsistentC qa → IBFEnv O qa R.program (L.laCtx R as) vs := by
          intro qa hqa x Ts' U' hx _ w hw n xs r hxs hr
          obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
          obtain ⟨v, u, hu, hl⟩ := forall₂_mem hws p hp
          simp only [env_vars] at hu
          rw [hu] at hw
          cases hw
          rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts, U, hg', hA, hTsI, hUI, -, hlt, -⟩
          · simp [Link.laTy, hn'] at hTp
          · rw [hlt] at hTp
            simp only [Option.getD_some, Ty.FunctionType.injEq] at hTp
            obtain ⟨rfl, rfl⟩ := hTp
            rcases hl with ⟨hn, -, -⟩ | ⟨g, hs, hcd, -⟩
            · exact absurd (show L.ψ.lookup p.1 = none from hn) (by rw [hg']; simp)
            · have hgg : g = g' := Option.some.inj ((show L.ψ.lookup p.1 = some g from hs).symm.trans hg')
              subst hgg
              obtain ⟨T, hAT, hfp, -⟩ := hcd
              rw [hA] at hAT
              cases hAT
              exact ibf_of_funPlain hTsI hUI hfp qa hqa n xs r hxs hr
        have hCl : IBCEnv (L.laCtx R as) vs := by
          intro x Ts' U' hx w hw
          obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
          obtain ⟨v, u, hu, hl⟩ := forall₂_mem hws p hp
          simp only [env_vars] at hu
          rw [hu] at hw
          cases hw
          rcases hl with ⟨hn, -, -⟩ | ⟨g, hs, hcd, -⟩
          · have hn' : L.ψ.lookup p.1 = none := hn
            simp [Link.laTy, hn'] at hTp
          · exact codeTy_clo hcd
        have hTs := noFn_of_params (List.all_eq_true.mp hpi) (Inox.Lowered.tysEqB_eq hpe)
        refine ⟨.code ⟨_, hT, funPlainE_lam hO hTW (lamTyped_partial htyp) (List.all_eq_true.mp hpi)
                (Inox.Lowered.tysEqB_eq hpe) (by
              rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe)
            (Γ := L.laCtx R as) hT0 hIB hIBF hTs
            (by
              have hnd' : ((L.laCtx R as).map Prod.fst).Nodup := by
                simpa [Link.laCtx, List.map_map, Function.comp_def] using hnd
              refine admissible_lam_caps hO hpi (Inox.Lowered.tysEqB_eq hpe) hnd'
                (fun x hxp hxb => ?_) (fun p hp => ?_) (lamTyped_eq htyp) hgt
              · have := Inox.Scoped.free_of_inScope hsc hxb
                simp only [List.mem_append] at this
                simpa [Link.laCtx, List.map_map, Function.comp_def] using this.resolve_left hxp
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
                obtain ⟨v, u, hu, hl⟩ := forall₂_mem hws q hq
                simp only [env_vars] at hu
                refine ⟨u, hu, ?_⟩
                rcases hl with ⟨hn, ⟨i, rfl⟩, -⟩ | ⟨g, hs, hcd, -⟩
                · have hn' : L.ψ.lookup q.1 = none := hn
                  exact .inl ⟨by simp [Link.laTy, hn'], i, rfl⟩
                · rcases hwit q hq with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, -, -, -, hlt, -⟩
                  · exact absurd (show L.ψ.lookup q.1 = some g from hs) (by rw [hn']; simp)
                  · have hgg : g = g' :=
                      Option.some.inj ((show L.ψ.lookup q.1 = some g from hs).symm.trans hg')
                    subst hgg
                    obtain ⟨T, hAT, hfp, -⟩ := hcd
                    rw [hA] at hAT
                    cases hAT
                    refine .inr ⟨⟨Ts', U', by simp [hlt]⟩, ?_, by
                      simpa [hlt] using checks_of_admissible hfp.1⟩
                    obtain ⟨-, ⟨qs, bq, e, rfl, -⟩, -⟩ := hfp
                    exact ⟨qs, bq, e, rfl⟩) hCl⟩,
          cd (L.dTy R h0) (.ClosureV ps0 b0 (.Env [] (capEnv ps0 b0 (as.map Prod.fst)
            (decArgs cd (L.laFlags as) ws)))), _, ((codesAt_ct (linkCT_ct rfl _) _).trans (codesT_eq cd (L.dTy R h0) _)), ⟨L.dTy R h0, ?_⟩, _, hgr, rfl⟩
        show cd (L.dTy R h0) _ = cd (L.dTy R h0) _
        by_cases hall : ∀ p ∈ as, L.ψ.lookup p.1 = none
        · rw [hvs, hue hall, decArgs_false cd (laFlags_none hall)]
        · -- a captured function value: the values decoded from the codes of the captured
          -- function values are of their classes at their types, so they have their values
          -- (`IbAgree`), and the closures have the same values
          have hS3 := hSx
          have hdec := lamArgs_dec (S := L.sig R) (cd := cd) (Cd := CodeTy O R L)
            (CT := linkCT cd R L) (fun _ _ h => codeTy_clo h) hws hwct
          rw [hfl] at hdec
          have hv1 : vs = sort_bindings (trim_vars (.Lambda ps0 b0) [] vs) := by
            simp only [capture, Env.Env.injEq] at hcapt
            exact hcapt.2.symm
          have hl : ∀ p ∈ as, ∃ u d, lookup_var vs p.1 = .Ok u ∧
              lookup_var (zipB (as.map Prod.fst) (decArgs cd (L.laFlags as) ws)) p.1 = .Ok d ∧
              ExtCap O R.program (fun x => (L.laTy R x).getD .IntegerType) u d p.1 := by
            intro p hp
            obtain ⟨d, ⟨u, hu, hc⟩, hd⟩ := lookup_zipB hdec hnd p hp
            refine ⟨u, d, hu, hd, ?_⟩
            rcases hc with ⟨hn, rfl⟩ | ⟨g, hs, hcd, T, T', hTT, hct⟩
            · have hn' : L.ψ.lookup p.1 = none := hn
              exact .inl ⟨by simp [Link.laTy, hn'], rfl⟩
            · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, hTsI, hUI, -, hlt, -⟩
              · exact absurd (show L.ψ.lookup p.1 = some g from hs) (by rw [hn']; simp)
              · have hgg : g = g' :=
                  Option.some.inj ((show L.ψ.lookup p.1 = some g from hs).symm.trans hg')
                subst hgg
                obtain ⟨T0, hAT, hfp, -⟩ := hcd
                rw [hA] at hAT
                cases hAT
                -- the code of `u` is of a type of the erasure of that of the dispatcher
                have hct' : (linkCT cd R L).ct g (cd T' u) = true :=
                  hct.resolve_left (by simp [linkCT])
                simp only [linkCT, decide_eq_true_eq] at hct'
                obtain ⟨T1, v1, hT1, hc1⟩ := hct'
                have he1 := (hCC.1 hc1).1
                obtain ⟨he2, hcl⟩ := hCC.1 hTT
                have hUe : erase U' = U' := by revert hUI; cases U' <;> simp [intOrBool, erase]
                have hEg : erase T = .FunctionType Ts' U' := by
                  rw [he2, ← he1, hT1]
                  simp only [Link.dTy, hA, Option.getD_some, erase, erase_all_ibs hTsI, hUe]
                rw [hEg] at hcl
                have hcu : ∃ ps b e, u = .ClosureV ps b e := by
                  obtain ⟨-, ⟨qs, bq, e, rfl, -⟩, -⟩ := hfp
                  exact ⟨qs, bq, e, rfl⟩
                exact .inr ⟨Ts', U', by simp [hlt], hUI, abase_of_funPlain hO hTW hTsI hUI hfp,
                  fun n xs r hxs hr => ibf_of_funPlain hTsI hUI hfp O.answer hTW.consistentC n xs r
                    hxs (by rw [apply_with_answer']; exact hr),
                  ibAgree_of_csame hO hUI hcu hcl⟩
          rw [hv1] at hIB hIBF hCl
          have hIBF0 : IBFEnv O O.answer R.program (L.laCtx R as)
              (sort_bindings (trim_vars (.Lambda ps0 b0) [] vs)) := hIBF O.answer hTW.consistentC
          obtain ⟨hE2, hF2⟩ := ext_env_rel (τ := fun x => (L.laTy R x).getD .IntegerType)
            (e := .Lambda ps0 b0) hO hl hIB
          have hpe' := Inox.Lowered.tysEqB_eq hpe
          have hf1 := ibFun_lam hO hTW hpi0 hpe' hT0 hIB hIBF hCl hTs
          have hAs := ib_erase_all _ hpi0
          -- the closures have the same values at integers and Booleans
          have hhas : ∀ xs, List.Forall₂ IBV (erase_all (param_types ps0)) xs → ∀ a,
              Inox.Bridge.Has O R.program (.ClosureV ps0 b0 (.Env []
                (sort_bindings (trim_vars (.Lambda ps0 b0) [] vs)))) xs a ↔
              Inox.Bridge.Has O R.program (.ClosureV ps0 b0 (.Env []
                (sort_bindings (trim_vars (.Lambda ps0 b0) []
                  (zipB (as.map Prod.fst) (decArgs cd (L.laFlags as) ws)))))) xs a := by
            intro xs hxs a
            have hht := have_types_of_ibv (P := R.program) hO noEnv hxs
            rcases hS3 with (hall' | hok) | htc
            · exact absurd hall' hall
            · obtain ⟨hR12, hR21⟩ := ext_env_frel (τ := fun x => (L.laTy R x).getD .IntegerType)
                (e := .Lambda ps0 b0) hO hl fun z hz => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hpi hsc hz)
                  exact ⟨p, hp, rfl⟩
              have hxs' := args_ib hO hpi0 hpe' hht
              refine ⟨fun ⟨n, ha⟩ => ?_, fun ⟨n, ha⟩ => ?_⟩
              · obtain ⟨N, hN⟩ := apply_fc_congr hO hok hIB hIBF0 hR12 hTs hxs' ha
                exact ⟨N, hN N le_rfl⟩
              · obtain ⟨N, hN⟩ := apply_fc_congr hO hok hE2 hF2 hR21 hTs hxs' ha
                exact ⟨N, hN N le_rfl⟩
            · obtain ⟨h12, h21⟩ := ext_env_tr (τ := fun x => (L.laTy R x).getD .IntegerType)
                (e := .Lambda ps0 b0) hO hl hIB
              obtain ⟨T, hb, hTib⟩ := tcOkB_spec htc
              have hib : List.Forall₂ IBV (param_types ps0) xs := by
                rwa [erase_all_ibs hpi0] at hxs
              exact ⟨lam_tc_has hO (gtOf_ok R b0) hpi0 hTib hb h12 hib,
                lam_tc_has hO (gtOf_ok R b0) hpi0 hTib hb h21 hib⟩
          -- the closure in the decoded environment has the values of the first
          have hf2 : IbFun O R.program (erase_all (param_types ps0)) (baseTy U)
              (.ClosureV ps0 b0 (.Env [] (sort_bindings (trim_vars (.Lambda ps0 b0) []
                (zipB (as.map Prod.fst) (decArgs cd (L.laFlags as) ws)))))) :=
            ⟨⟨_, _, _, rfl⟩, by simp [ptypes, env_types, resolve_all_empty hO],
              fun xs hxs a ha => hf1.2.2 xs hxs a ((hhas xs hxs a).2 ha)⟩
          have key := linkCd_ib (T := L.dTy R h0) hO
            (by simp only [Link.dTy, hT, Option.getD_some, erase, ← hpe', hT0.erase])
            hAs hT0.ib hf1 hf2 hhas
          rw [← hv1] at key
          exact key
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · cases hpf
        · next hft =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          refine ⟨v, hv1, ?_⟩
          cases hsk : smKind L.τ (L.elemData R) T with
          | some _ => exact typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
          | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk)
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · next hpT =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
        · cases hpf
    -- the constraints of the input after their steps hold too, which the query may assume
    have hFin : ∀ e ∈ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
      obtain ⟨n1, hn1⟩ := hsol e0 he0
      have := finalOf_refines hO hTW R e0 _ _ _ (hfacts' n1) hn1
      rwa [hfe] at this
    have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
        (invLowFn R r L0) L.μ := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨hrc, -⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      exact refCtors_of hrc
    -- the variables of the query that witness parameters of sorts have witnesses
    have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
      intro y hy
      simp only [adtWitOk, List.any_eq_true] at hy
      obtain ⟨q, hq, e, he, hqy⟩ := hy
      obtain ⟨N, hN⟩ := hFin _ hq
      obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
      · exact List.mem_flatMap.mpr ⟨_, hq, conjNegs_topEx he⟩
      · simp only [witsC, wits, List.mem_append]
        exact .inl hv
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hwkN : ((L.wkeys R).map Prod.fst).Nodup := hnd'
    have hgkF : ∀ k ∈ L.gkeys R, ¬ FnShape k.2 := by
      rintro ⟨y, T⟩ hk (⟨_, _, hT⟩ | ⟨_, _, hT⟩) <;> (simp only at hT; subst hT; simpa using hgk _ hk)
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wg R) L.ω _ e rfl p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw⟩
    have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    -- the witnesses that the query leaves out
    have hgnd' := of_decide_eq_true hgnd
    rw [List.map_append] at hgnd'
    have hAWgsub : List.Sublist (AWg.map Prod.fst) ((L.gkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ωg _ e
    have hAWgnd : (AWg.map Prod.fst).Nodup := hAWgsub.nodup (List.nodup_append.mp hgnd').2.1
    have hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wg R) L.ωg _ e rfl p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw⟩
    have hAWgnone : ∀ y, (L.gkeys R).lookup y = none → AWg.lookup y = none := by
      intro y hy
      cases hA : AWg.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.gkeys R).map Prod.fst :=
          hAWgsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    have hwg : ∀ y T, (L.wkeys R).lookup y = some T → (L.gkeys R).lookup y = none := by
      intro y T hy
      cases hG : (L.gkeys R).lookup y with
      | none => rfl
      | some U =>
        exact absurd rfl ((List.nodup_append.mp hgnd').2.2 _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hy, rfl⟩) _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hG, rfl⟩))
    have hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
        awVal cd R L (AW ++ AWg) y = awVal cd R L AW y := by
      intro y T hy
      simp only [awVal, List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none]
    have hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) →
        L.fnT.lookup h = some ps.length := by
      intro y ps b h hl
      have h' := hlc _ (Inox.Lowered.mem_of_lookup hl)
      simp only [lamCheck, Bool.and_eq_true, beq_iff_eq] at h'
      exact h'.1.2
    have hvs' := noInput_hasV (AW := AW) (sk := sk) hO hTW hsrc hlinkL hinst hLap hLμ hLτ hLτs hLed hlen hg hpd hRCw hnd' hAWty
      hAWadt
    -- the values of the variables of the query are of their types in the program of Logos
    have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
          g y = if isFunTy T then L.fnVal x (cd (L.xCodeTy R x) v)
            else lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : ∀ f xs y pred, (L.sig R).urefs.lookup f = some (xs, y, pred) → ∀ c g ks k,
        (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
          feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
            .Ok (.BoolV true) ∧
          ∀ t, (L.sig R).rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
            ∃ gt, appGraph cd O R L (codesT cd) (dataOf r) t = some gt ∧
              gt [v] = .Ok (.BoolV true) := by
      intro f xs y pred hr
      rw [show (L.sig R).urefs = L.ur from rfl] at hr
      rcases hLur with h0 | h0
      · rw [h0] at hr; cases hr
      · rw [h0] at hr
        intro c g ks k hu hg fuel vs v hHas hv
        have hr' := hr
        obtain ⟨fuel0, bs, hbs, hp, hof⟩ := ref_holds hO hTW hRH hit hυ hψ f xs y pred hr c g ks k
          hu hg fuel vs v hHas hv
        refine ⟨fuel0, bs, hbs, hp, fun t ht => ?_⟩
        obtain ⟨f', ps, B, hfd, -⟩ := refsOf_spec hr'
        exact rtyp_graph hO htys hfd ht (hof _ _ _ hfd)
    -- where the link names lambdas, the functions of the input have no type parameters
    have hNT : Inox.Lowered.NoTP (L.sig R) R.program := by
      by_cases hnil : L.lm = [] ∧ L.lc = []
      · exact .inl fun c => by simp [Link.sig, hnil.1, hnil.2]
      · refine .inr fun f tparams ps' b' hf => ?_
        have hm := Inox.Bridge.lookup_fun_mem hf.choose_spec.choose_spec
        cases hlm : L.lm with
        | cons p ps =>
          have h' := hlc p (by rw [hlm]; exact List.mem_cons_self)
          obtain ⟨c0, ps0, b0, h0⟩ := p
          simp only [lamCheck, Bool.and_eq_true, List.all_eq_true] at h'
          have := h'.1.1.1.2 _ hm
          simpa using this
        | nil =>
          cases hlcl : L.lc with
          | nil => exact absurd ⟨hlm, hlcl⟩ hnil
          | cons p ps =>
            have h' := hlcc p (by rw [hlcl]; exact List.mem_cons_self)
            obtain ⟨c0, ps0, b0, h0⟩ := p
            simp only [lcCheck, Bool.and_eq_true, List.all_eq_true] at h'
            have := h'.1.1.1.1.2 _ hm
            simpa using this
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound (appGraph cd O R L (codesT cd) (dataOf r)) O R.program (linkProgram R r L0)
          (codesT cd) (CodeTy O R L)
          (L.sig R) (linkCT cd R L) := fun _ =>
      base_sound hO hTW hFb hC (fun f g ks k h => hGf f g ks k (rfuns_funs h).1) hApp hUn hUnT hGF hLam hLamC hInl
        hNT (fun _ _ => rfl)
    have hMerge : Inox.Lowered.MapsOk (appGraph cd O R L (codesT cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R) := by
      refine ⟨fun g kk h => ?_, fun g h => ?_, fun g o h => ?_⟩
      rotate_right
      · -- a free function that an operation on floating-point numbers is lowered to calls of
        simp only [Link.sig] at h
        cases hq : L.fps.find? (·.1 == g) with
        | none => simp [hq] at h
        | some q =>
          simp [hq] at h
          subst h
          have he0 : q.1 = g := by simpa using List.find?_some hq
          obtain ⟨-, hT, hυc, hmc, hcs0, hlm, -, -⟩ := fpCheck_spec (g := q.1) (o := q.2)
            (hfpc _ (List.mem_of_find?_eq_some hq))
          rw [he0] at hT hυc hmc hcs0 hlm
          exact Inox.Lowered.fpOk_graph (fp_graph hq hT hυc hmc hcs0 hlm)
      swap
      · -- a free function that constant maps are lowered to calls of
        obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
          rcases h' : L.cs.find? (·.1 == g) with _ | c0
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
            exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
          · exact ⟨c0, h'⟩
        have he0 : c0.1 = g := by simpa using List.find?_some hc0
        obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
          (V := c0.2.2) (hcsc _ (List.mem_of_find?_eq_some hc0))
        rw [he0] at hT hυc hmc
        exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc)
      simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨m, hm, hg, hkm⟩ := h
      subst hg
      obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, x, hfun, hx1, hx2, hx3, h12, h13, h23, -, hcs, -⟩, -, -,
        hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
      have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
      have hne := hC.noEq
      rw [hLp0] at hne ⊢
      exact Inox.MergeFn.merge_ok hO hTW hne hfun (hen ▸ hGe e he)
        (merge_graphH hm hTh fun q hq => (hυm q hq).1)
        (merge_graphC hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
        hx1 hx2 hx3 h12 h13 h23
        (fun env w hw => by
          unfold linkProgram programWithR at hw
          exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
            (fun t x h => lookup_sort_noEq h) env w hw)
        (fun env w => by
          unfold linkProgram programWithR
          exact Inox.MergeFn.wf_mergeKey hO hmk (fun t x h => lookup_sort_noEq h) env w)
    -- the functions that the invariants of the sorts of the input are lowered to hold of the
    -- lowerings of their values
    have hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
        (invLowFn R r L0) := by
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT cd) (dataOf r))
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hGe e he)
      have hI0 : invLowFn R r L0 = invLowFn R r L := by
        rcases hLL with rfl | rfl <;> rfl
      have := invLow_sound (C := codesT cd) (Cd := CodeTy O R L) (cd := cd) hO hTW hBI hIH hF hC
        hGf hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl (sigOk_of_check hDo hFo hS') hEq hdm
        (hLrefs ▸ hRCw) (codesT_code cd)
        (fun _ _ _ _ hd hta ht _ => .inr (.noClo (dsorts_noClo hO hTW hd hta ht)))
        (fun _ _ _ hd hta ht => dsorts_has hO hTW hd (by simpa using hta.symm) rfl ht)
      rw [hI0, ← hLrefs]
      exact this
    have hvsT' := noInput_typed (AW := AW) (sk := sk) hO hTW hTQ htyped hlinkL hLc hLrefs hLμ hLτ hLτs hLed hLfnT hLp0
      hFb0 hg2 hDH hC hRCw hIL hnd' hAWty hAWadt
    have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome (fun p hp => by
      obtain ⟨c0, ps0, b0, h0⟩ := p
      exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.2.1)
    have hRr : RrOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
      unfold resultRefsOf
      rw [hLrr]
      exact rrOk_link hCC.1 hO hTW hit hυ hwac hψ hC.ctorInj
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    have hfo := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.isEmpty_iff] at hfo
    -- the functions that apply function values are dispatchers in the typing of the link
    have hDisp : ∀ s ∈ freeSigs r, s.app = true →
        AppSig (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsA
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : appSigOk r L s = true := by
        have h0 := hfree _ hp
        cases hsF : s.fail
        · simpa [hsF, hsA] using h0
        · simp [hsF, failSigOk, hsA] at h0
      simp only [appSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hnψ, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨⟨hAA, hB⟩, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        cases tyEq_eq _ _ _ hB
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine appSig_mk hO (by unfold linkProgram programWithR; rfl) hsA hps0 ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsA])
            .NoFunctionEquality) ?_ ?_
        · rcases hg : appGraph cd O R L (codesT cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGsome _ (by rw [hg]; simp) (hgfs s hs (.inl hsA)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).1 (by simp [hsA])
          · rcases List.mem_append.mp hq with hq | hq
            · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
          · obtain ⟨-, -, -, happ, -⟩ := (tysCheck_spec (htys _ hty)).1 s hs htye.symm
            exact absurd happ (by simp [hsA])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, hres⟩
          rw [hLap] at hT
          refine ⟨appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts U,
            by simp only [appGraph, hT], fun j vs v _ hv => ?_⟩
          rw [hLμ, hLτ, hLτs, hLed] at hres
          exact appFun_ty hdm (foData_of_source hsrc) (fun s hs => (elemData_spec hs).2.2)
            (fun s hs x hx => elemData_noClo hs hx) hres _ v hv
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          exact appFun_congr (sameArgs_of_trV (fun v v' A hA => trV_inj_plain hD hSD v v' A hA)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he)
      · cases hps
    -- the refinements of the results of the applications of the results of the applications of
    -- the curried variables
    have hRa : RaOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) := by
      unfold appRefsOf
      rw [hLar]
      show RaOk _ _ _ _ _ _ ((L.appRefsC R r ++ L.appRefsT R r).filter _)
      rw [List.filter_append]
      refine raOk_append ?_ (raOk_filter ?_)
      swap
      · refine raOk_linkT (bs0 := R.bindsOf vs) hO hCC.1 hTW (fun s hs ha => ?_)
          (fun h ps j As B hnd hlen hH => ?_) ?_
        · -- the functions of the query that apply function values are dispatchers
          exact hDisp s hs ha
        · -- the typing of the link types the closures that call the functions of `fnT`
          obtain ⟨Ts, U, h1, h2⟩ := hH
          rw [hinst]
          exact ⟨h, ps, j, rfl, ⟨Ts, U, by rw [hLap]; exact h1, by rw [hLμ, hLτ, hLτs, hLed]; exact h2⟩,
            hnd, hlen⟩
        · -- a variable of the input that the link lowers to a closure is that of the code of
          -- its value
          intro x z h n T' hzx hh hn hfT hvT hfun hfn
          have hctx : L.ctx R x = some (.Variable z, .fn h n) := by
            simp [Link.ctx, hzx, hvT, hfun, hh, hn]
          have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
          simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
          simp only [hfun, ↓reduceIte, fnVal_typed hh hn] at hgv
          have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
            (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
              O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
                FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
            (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
            (by simpa using hvsT) x (R.tyOf x (plainTy T'))
            (by rw [lookup_map_snd, hvT]; rfl)
          rw [hv1] at hv1'
          cases hv1'
          have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
          rw [htT] at hv2'
          refine ⟨v, L.xCodeTy R x, ?_, by simp only [Link.xCodeTy, hh], hv2'.resolve_left fun h => by simp [hfn] at h⟩
          show lookup_var bs' z = _
          rw [hl, hgv]
      by_cases hfE : L.fnT = []
      swap
      · have hnil : (L.appRefsC R r).filter (fun e => (sigsR r).any (·.name == e.g)) = [] := by
          have h := hfnT
          simp only [fnTCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at h
          rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd (hLfnT ▸ h) hfE
          · rw [show L.appRefsC R r = L0.appRefsC R r by rcases hLL with rfl | rfl <;> rfl]
            exact h
        rw [hnil]
        intro e he
        cases he
      refine raOk_filter ?_
      refine raOk_link (bs0 := R.bindsOf vs) hO hCC hTW hC.ctorInj ?_ ?_ ?_
      · -- an integer variable of the input has its value in the query
        intro o z hzo hoT
        have hc := hρ (o, z) (Inox.Lowered.mem_of_lookup hzo)
        have hsk : smKind L.τ (L.elemData R) .IntegerType = none := rfl
        have hw : wrapTy L.τ .IntegerType = none := rfl
        obtain ⟨y, k, hyk⟩ : ∃ y k, L.ctxD R z .IntegerType = (y, k) := ⟨_, _, rfl⟩
        have hctx : L.ctx R o = some (y, k) := by
          simp [Link.ctx, hzo, hoT, isFunTy, hsk, hw, hyk]
        have hyv : ctxVar y = some z := by
          rw [show y = (L.ctxD R z .IntegerType).1 by rw [hyk]]; exact ctxVar_ctxD L R z _
        simp only [hctx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg o _ z hoT hpre
        replace hv2 := hv2.imp_right And.left
        have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        simp only [isFunTy, Bool.false_eq_true, ↓reduceIte] at hgv
        rw [lowerQ_none hsk, lowerIn_none hw] at hgv
        rw [bindsOf_eq hbs]
        rcases hv2 with ⟨hv2, -⟩ | hv2
        · cases hv2 with
          | int i =>
            refine ⟨i, ?_, hv1⟩
            show lookup_var bs' z = _
            rw [hl, hgv]
            simp [lowerT, lowerV]
        · simp [FunPlain] at hv2
      intro x z g1 T' hzx hg1 hfT hvT hfun hfn
      have hctx : L.ctx R x = some (.Variable z, .code g1) := by
        simp [Link.ctx, hzx, hvT, hfun, hg1, hfE]
      have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
      simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
      simp only [hfun, ↓reduceIte, fnVal_code (L := L) (x := x) (by simp [hfE])] at hgv
      have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsT) x (R.tyOf x (plainTy T'))
        (by rw [lookup_map_snd, hvT]; rfl)
      rw [hv1] at hv1'
      cases hv1'
      have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
      rw [htT] at hv2'
      refine ⟨v, ?_, hv2'.resolve_left fun h => by simp [hfn] at h⟩
      show lookup_var bs' z = _
      rw [hl, hgv]
      -- a witness of a negated quantifier of a constraint over function values is the code of
      -- its witness, which is of its type
      intro x z T' hzx hT' hpre hadt hcl hft hq
      simp only [adtWitOk, List.any_eq_true] at hadt
      obtain ⟨q, hq', e, he, hqy⟩ := hadt
      obtain ⟨N, hN⟩ := hFin _ hq'
      obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
      simp only at hy'
      subst hy'
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨T0, E', hk, ht⟩ := named_typed hO hTW (L.wg R) L.ω hp hv
      have hex : Expr.Forall ps body ∈ Link.exs R :=
        List.mem_flatMap.mpr ⟨_, hq', conjNegs_topEx he⟩
      have hAWm : (y', v) ∈ AW := by
        refine List.mem_flatMap.mpr ⟨.Forall ps body, hex, ?_⟩
        simp only [witsC, wits, List.mem_append]
        exact .inl hv
      have hAWl : AW.lookup y' = some v := lookup_nodup hAWnd hAWm
      have hwk : (y', witTy (baseTy T0)) ∈ L.wkeys R := by
        refine List.mem_flatMap.mpr ⟨.Forall ps body, hex, ?_⟩
        simp only [witKeysC, witKeys, List.mem_append]
        exact .inl hk
      have hTe : T' = witTy (baseTy T0) := by
        have := lookup_nodup hnd' hwk
        rw [hT'] at this
        exact Option.some.inj this
      subst hTe
      have hb := has_type_base hO hTW T0 ht
      have hwb : witTy (baseTy T0) = baseTy T0 := by
        revert hft
        generalize baseTy T0 = B
        unfold witTy
        split <;> simp [fnTyOk]
      rw [hwb] at hcl hft ⊢
      have hft' := funTyped_of_has_type hO hTW hft (has_type_closed hO hTW hcl hb)
      have hte : tyEnv (baseTy T0) (R.bindsOf vs) = [] := by simp [tyEnv, hcl]
      rw [hte]
      refine ⟨v, L.witCodeTy R y', ?_, by simp only [Link.witCodeTy, hT', Option.getD_some, hwb], hft'⟩
      have hclo : ∃ qs b e, v = .ClosureV qs b e := by
        revert hft'
        cases baseTy T0 <;> simp only [FunTypedE]
        all_goals first
          | (intro h; obtain ⟨-, ⟨qs, b, e, h1, -⟩, -⟩ := h; exact ⟨qs, b, e, h1⟩)
          | (intro h; exact h.2.elim)
      obtain ⟨qs, b, e, rfl⟩ := hclo
      have hl := hl' y' (by simpa using hq)
      show lookup_var bs' y' = _
      rw [hl]
      have hpn : L.pre y' = none := by simpa using hpre
      simp only [g, queryVal, hpn, hAWl, lowerV]
    -- the functions that say where applications of function values fail do so in that typing
    have hFailS : ∀ s ∈ freeSigs r, s.fail = true →
        FailSig (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsF
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : failSigOk r L s = true := by simpa [hsF] using hfree _ hp
      simp only [failSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hsA⟩, hnψ⟩, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨hAA, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine failSig_mk (B := B) (by revert hret; cases s.ret <;> simp) ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsF])
            .NoFunctionEquality) hsA hps0 ?_ ?_
        · rcases hg : appGraph cd O R L (codesT cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGsome _ (by rw [hg]; simp) (hgfs s hs (.inr hsF)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).2 (by simp [hsF])
          · rcases List.mem_append.mp hq with hq | hq
            · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
          · obtain ⟨-, -, -, -, hfl⟩ := (tysCheck_spec (htys _ hty)).1 s hs htye.symm
            exact absurd hfl (by simp [hsF])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, -⟩
          rw [hLap] at hT
          exact ⟨appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ L.fg (L.cg R) Ts U, by simp only [appGraph, hT]⟩
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          exact appFun_congr (sameArgs_of_trV (fun v v' A hA => trV_inj_plain hD hSD v v' A hA)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he)
      · cases hps
    -- the variables of the query that typing symbols type are lowerings of values of their types
    have hTV : Inox.Rules.TypedVars (dataOf r) O R.program (L.sig R).ctors (codesT cd)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') L.tys
        (L.typedVars R) := by
      intro ⟨q, g'⟩ hm A hA
      rcases typedVars_spec hm with ⟨x, T, k, k', g0, hxT, hnf, hctx, hkk, hf⟩ | hfa
      swap
      · -- a variable of a closed type of function values, lowered to its code
        obtain ⟨x, T, h0, g0, hxT, -, hcl, hctx, hf⟩ := fnTypedAsm_spec hfa
        obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        have hy := hfe 0 (le_refl _)
        simp only [fevalA, env_vars] at hy
        have hmq := Inox.Lowered.mem_of_lookup hA
        have hgq := hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩)
        rw [hy] at hgq
        cases hgq
        refine ⟨_, hy, forall₂_mapP_mem g hvs' _ hmq, g0, .prim, R.tyOf x T, hf, v0, ?_,
          (vk_code.mp (vk_all hvk)).1⟩
        obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
          (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
            O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
              (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
                isFnTy T = true))
          (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
          (by simpa using hvsC) x (R.tyOf x T)
          (by rw [lookup_map_snd, hxT]; rfl)
        simp only [env_vars] at hv0
        rw [hv0] at hw1
        cases hw1
        rcases hw2 with ⟨-, hht, -⟩ | ⟨h, -⟩
        · exact hht
        · unfold tyEnv at h
          rw [ite_eq_left hcl] at h
          exact h
      obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
      have hy := hfe 0 (le_refl _)
      simp only [fevalA, env_vars] at hy
      have hmq := Inox.Lowered.mem_of_lookup hA
      have hgq := hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩)
      rw [hy] at hgq
      cases hgq
      refine ⟨_, hy, forall₂_mapP_mem g hvs' _ hmq, g0, k', R.tyOf x T, hf, v0, ?_,
        vk_of_vkSame hkk (vk_all hvk)⟩
      obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsT) x (R.tyOf x T)
        (by rw [lookup_map_snd, hxT]; rfl)
      simp only [env_vars] at hv0
      rw [hv0] at hw1
      cases hw1
      rcases hw2 with ⟨-, hht, -⟩ | hfn
      · exact hht
      · exfalso
        revert hfn hnf
        generalize R.tyOf x T = U
        cases U <;> simp [FunTypedE, isFnTy]
    refine ⟨bs', hbs', hl', hvs', hvsT', hRa, ?_,
      freeOk_of_bodiesApp _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.1.2), hRr, (fun env => by
        have hty0 : L0.tys = L.tys := by rcases hLL with rfl | rfl <;> rfl
        rw [hty0]
        exact guardsOk_link hO hTW hTQ (dataOk_of_check hsrc'.1.1.1.1) hlinkL hLrefs hLp0 hFb0 hRCw hIL env),
        hTV⟩
    intro q' hq'
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
    have hNt : ∀ e ∈ typings R ++ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
      · exact hFin e he
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program (L.wg R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).ctors (codesT cd) (Env.Env [] bs') p (L.wg R) L.ω (linkCT cd R L) := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv⟩ := hAWty p hpA
      have hk := hwk _ hT
      simp only [beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hpre, y1, hy1, hy⟩ := hk
      have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
      obtain ⟨y, Tq⟩ := y1
      simp only at hy
      subst hy
      have hc := hvars _ hy1
      simp only [hpre, lookup_nodup hnd' hT] at hc
      exact ⟨_, by simpa only [env_vars] using hl,
        (awit_vh (cd := cd (L.witCodeTy R p.1)) (C := codesT cd) hO hTW hdm hRCw (codesT_code cd (L.witCodeTy R p.1)) hwv hc).1,
        .inr fun _ _ hT hg => df_witFn hT hg⟩
    -- an expression of the query whose substitution of the lambdas holds, holds
    have hσX : ∀ bsX : List Binding, (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst, lookup_var bsX y = .Ok (g y)) → ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bsX) (lamSub L e') = .Ok v →
        feval (appGraph cd O R L (codesT cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok v := by
      intro bs' hl' e' m v hm1 h1
      unfold lamSub at h1
      split at h1
      · next hsc =>
        refine (Inox.Subst.feval_substC (by omega) hsc ?_ _).2 h1
        intro c hc
        obtain ⟨⟨c', ps', b', h'⟩, hp, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hp, hng⟩ := List.mem_filter.mp hp
        simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hng
        have hF : ∀ (fv : Id × Id → Value) (l : List (Id × Id)),
            (∀ q ∈ l, lookup_var bs' q.2 = .Ok (fv q)) →
            List.Forall₂ (fun a u => lookup_var bs' a = .Ok u) (l.map Prod.snd) (l.map fv) := by
          intro fv l hl
          induction l with
          | nil => exact .nil
          | cons q l ih => exact .cons (hl q (.head _)) (ih fun q' h => hl q' (.tail _ h))
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
          simp only at hlk
          obtain ⟨⟨As, B, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, -⟩ :=
            lamFree_spec (hlmc _ hp)
          -- the witnesses that the closures capture have their values in the query
          have hgv : ∀ q ∈ (L.la.lookup c').getD [],
              lookup_var bs' q.2 = .Ok (awVal cd R L (AW ++ AWg) q.2) := by
            intro q hq
            rcases hwit q hq with ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩
            swap
            · exact absurd hqe (hng q hq q' hq')
            have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
            rw [hl, hAWw q.2 _ hwq]
            cases hA : AW.lookup q.2 with
            | some v => simp [g, queryVal, hpq, awVal, hA]
            | none => simp [g, queryVal, hpq, awVal, hA, hwq]
          refine ⟨_, _, _, lam_graph hlk hTn hυc hmc hcsc', hF (fun q => awVal cd R L (AW ++ AWg) q.2) _ hgv, rfl, ?_⟩
          have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
          simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
          exact hl
        · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
          simp only at hlk
          obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, -⟩ :=
            lcCheck_spec (hlcc _ hp)
          -- the witnesses and the function variables that the closures capture have their values
          -- in the query
          have hgv : ∀ q ∈ (L.la.lookup c').getD [],
              lookup_var bs' q.2 = .Ok (laVal cd R L bs (AW ++ AWg) q) := by
            intro q hq
            rcases hwit q hq with ⟨hψq, ⟨-, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ |
                ⟨hpq, hTk, T, hTq⟩⟩ |
              ⟨g0, -, -, hψq, -, -, -, hfT0, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
            · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
              rw [hl, laVal_none hψq hpq, hAWw q.2 _ hwq]
              cases hA : AW.lookup q.2 with
              | some v => simp [g, queryVal, hpq, awVal, hA]
              | none => simp [g, queryVal, hpq, awVal, hA, hwq]
            · exact absurd hqe (hng q hq q' hq')
            · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
              rw [hl]
              simp only [g, queryVal, laVal, hψq, hpq, Option.isSome_none, Bool.false_eq_true,
                ite_false]
            · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
              obtain ⟨v, hv1, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs q.1 T hT
              rw [hl]
              simp only [g, queryVal, hpq, hT, hv1, hfT, ite_true, Link.fnVal, hψq, hfT0, laVal,
                Option.isSome_some]
          refine ⟨_, _, _, lc_graph hlk hTn hυc hmc hcsc' hlmn hfpc,
            hF (laVal cd R L bs (AW ++ AWg)) _ hgv, rfl, ?_⟩
          have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
          simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
          exact hl
      · exact h1
    have hσ := hσX bs' hl'
    have hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro e' ⟨B', hB'⟩
      exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
        (hB' m (le_trans (le_max_left _ _) hm))⟩
    -- the conjunct that the constraints of the input are lowered to, under the typings
    have hLow : Inox.Lowered.LowSound (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro e e' h fuel b hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl
        hRef hMerge hBase hNT (fun _ _ => rfl) rfl fuel.toNat h _ _ _ hEnv (.inl rfl) fuel
        (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b from vr_bool hvk] at hev
      exact ⟨max fuel B', hev⟩
    have hCS := Inox.Lowered.truthSound_of_truth hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl hRef
      hMerge hBase hNT (fun _ _ => rfl) hEnv ⟨tyOk_nil _ _, .inl rfl⟩
    have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
        ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true →
        feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok (.BoolV true) :=
      fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
        boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hFS := falseSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT
      (fun _ _ => rfl) rfl hCgW (X := Link.exs R) rfl hEnv hW (keysIn_link hwkN)
    have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e := by
      intro c hc e he
      rw [lowerInputs_head] at hc
      have hcR := List.mem_of_mem_head? hc
      refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
      · subst h
        refine List.mem_flatMap.mpr ⟨c, hcR, ?_⟩
        rcases he with rfl | ⟨es, rfl, he⟩
        · simp [topEx]
        · simp only [topEx, List.mem_flatMap]
          exact ⟨_, he, by simp [topEx]⟩
    have hDS := dataTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT
      (fun _ _ => rfl) rfl (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
      rfl hEnv
    have hIn : ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
        (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
        ftruth noGraph O R.program fuel (Env.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
        ∃ E m, ftruth noGraph O R.program m E (.Forall qs b) = .Ok true ∧
          Inox.Lowered.TruthSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (((L.sig R).at (tparams.zip tps)).tenv = [] →
            Inox.Lowered.DataTruthSound ((L.sig R).at (tparams.zip tps)) (lowM R r L)
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
            Inox.Lowered.RefTruthSound (lowerForallR ((L.sig R).at (tparams.zip tps)) L.lamCode 1000)
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')) ∧
          Inox.Lowered.LowSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (∀ e, boolExpr R.funs e = true → ∀ fuel,
            ftruth noGraph O R.program fuel E e = .Ok true →
            feval noGraph O R.program fuel E e = .Ok (.BoolV true)) := by
      intro f tps es ps qs b tparams fuel hf ht hθ he
      obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env hInl hO hNT hf ht hθ
        (by simp [Inox.FMono.propForm]) hEnv (tyOk_nil _ _) he
      refine ⟨_, m, hb, ?_, ?_, ?_, ?_⟩
      · exact Inox.Lowered.truthSound_at hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC
          hInl hRef hMerge hBase hNT (fun _ _ => rfl) hE2 hTy2
      · intro hz
        have hz' : tparams.zip tps = [] := hz
        have hbt : bind_types tparams tps (env_types (Env.Env [] bs)) = [] := by
          cases tparams with
          | nil => simp [bind_types]
          | cons _ _ => cases tps with
            | nil => simp [bind_types]
            | cons _ _ => simp at hz'
        rw [hbt] at hE2 ⊢
        rw [hz', Inox.Lowered.LSig.at_self _ rfl]
        refine ⟨?_, ?_⟩
        · have hUp' := (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
          have hQd : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
              O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])) := (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
          exact dataTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC
            hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl hUp' hQd
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl hE2
        · exact refTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC
            hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl hE2
      · intro e e' h fuel b0 hv
        obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGf hApp hUn
          hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) fuel.toNat h _ _ _ hE2 hTy2
          fuel (Int.self_le_toNat fuel) _ hv
        rw [show v' = .BoolV b0 from Inox.Lowered.vr_bool hvk] at hev
        exact ⟨max fuel B', hev⟩
      · exact fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
          boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hLowC : ∀ rf rc q' c', RefTruthSound rf (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.CallRefSound rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) rf rc
          (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
          (fun qs Γ => wctx Γ (L.wg R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) = some c' →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') c' = .Ok (.BoolV true) := by
        intro rf rc q' c' hRT hRC hc'
        obtain ⟨m, hm⟩ := Inox.Lowered.lowerC_eval hO hLow hCS hDS hRT hRC
          hbl hFS hX hc'
          (fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp))) fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
          · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
            obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
            exact ⟨f0, hbl p hpb f0 hf0⟩
        exact ⟨m, hm⟩
    have hLowF : ∀ q', lowerOk R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowC
      simp only [lowerOk] at hlowC
      split at hlowC
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowC
        exact hLS q' (hLowC _ _ _ _ (Inox.Lowered.splitRf_sound hO hCS (fun _ => hDS)
          (refTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl
            hRef hMerge hBase hNT (fun _ _ => rfl) rfl hEnv) hLow hTW hbl)
          (Inox.Lowered.callRc_sound hO hTW hIn) hc')
      · cases hlowC
    have hLowW : ∀ q', lowerOkW R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowW
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT cd) htys
      have hRS := refTruthSound_of (lc := L.lamCode) (n := 1000) hO hTW hF hC hGf hApp hUn hUnT hGF hLam
        hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl hEnv
      have hTS := refTruthSoundT_of (lc := L.lamCode) (n := 1000) hO hTW hF hC hGf hApp hUn hUnT hGF hLam
        hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) hTG rfl hEnv
      have hBy : ∀ rf, RefTruthSound rf (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
          lowerOkWBy rf R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
            .Ok (.BoolV true) := by
        intro rf hRT hlowC
        simp only [lowerOkWBy] at hlowC
        split at hlowC
        · next c' hc' =>
          refine hLS q' (weakOk_true hO (fun g hs => ?_) 4 c' _ hlowC
            (hLowC _ _ _ _ (Inox.Lowered.splitRf_sound hO hCS (fun _ => hDS) hRT hLow hTW hbl)
              (Inox.Lowered.callRc_sound hO hTW hIn) hc'))
          obtain ⟨⟨g0, k, T⟩, hf⟩ := Option.isSome_iff_exists.mp hs
          exact ⟨_, hTG g g0 k T hf, fun v => ⟨_, rfl⟩⟩
        · cases hlowC
      simp only [lowerOkW, Bool.or_eq_true] at hlowW
      rcases hlowW with h | h
      · exact hBy _ hRS h
      · exact hBy _ (refTruthSound_or hTS hRS) h
    -- the assumptions of the typings of the variables hold
    have hAsm : ∀ a, typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a = true → ∃ N : Int, ∀ m, N ≤ m →
        feval_boolA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') a =
          .Ok true := by
      intro a ha
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT cd) htys
      -- the values of the variables of the input, of their types
      have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
          ((O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true ∧
              isFnTy (R.tyOf x T) = false) ∨
            (O.has_type R.program (Env.Env [] (tyEnv (R.tyOf x T) (R.bindsOf vs))) v (R.tyOf x T) =
              true ∧ isFnTy (R.tyOf x T) = true)) := by
        intro x T hxT
        obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
          (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
            O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
              (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
                isFnTy T = true))
          (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
          (by simpa using hvsC) x (R.tyOf x T)
          (by rw [lookup_map_snd, hxT]; rfl)
        exact ⟨w, hw1, hw2.imp (fun h => ⟨h.2.1, h.2.2⟩) id⟩
      rcases typedAsm_spec ha with ⟨g, q, rfl, hqg⟩ |
        ⟨y', c', b, x, T, s, tps, k, rfl, hxT, hs, hctx, hk, hcs⟩ | hset
      · -- the typing symbol of a variable, called at its lowering
        obtain ⟨x, T, k, k', g0, hxT, hctx, hf, hfn, hvk'⟩ : ∃ x T k k' g0,
            R.vars.lookup x = some T ∧ L.ctx R x = some (.Variable q, k) ∧
            L.tys.find? (·.1 == g) = some (g0, k', R.tyOf x T) ∧
            (isFnTy (R.tyOf x T) = true → closedIn 100 [] (R.tyOf x T) = true) ∧
            ∀ v v', VK (L.sig R).ctors (codesT cd) k v v' → VK (L.sig R).ctors (codesT cd) k' v v' := by
          rcases hqg with hm | hfa
          · rcases typedVars_spec hm with ⟨x, T, k, k', g0, hxT, hnf, hctx, hkk, hf⟩ | hfa
            · exact ⟨x, T, k, k', g0, hxT, hctx, hf, by simp [hnf], fun _ _ h => vk_of_vkSame hkk h⟩
            · obtain ⟨x, T, h0, g0, hxT, -, hcl, hctx, hf⟩ := fnTypedAsm_spec hfa
              exact ⟨x, T, .code h0, .prim, g0, hxT, hctx, hf, fun _ => hcl,
                fun _ _ h => (vk_code.mp h).1⟩
          · obtain ⟨x, T, h0, g0, hxT, -, hcl, hctx, hf⟩ := fnTypedAsm_spec hfa
            exact ⟨x, T, .code h0, .prim, g0, hxT, hctx, hf, fun _ => hcl,
              fun _ _ h => (vk_code.mp h).1⟩
        obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        obtain ⟨w, hw, hty⟩ := hTy x T hxT
        simp only [env_vars] at hv0
        rw [hv0] at hw
        cases hw
        have hty0 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := by
          rcases hty with ⟨h, -⟩ | ⟨h, hf1⟩
          · exact h
          · unfold tyEnv at h
            rw [ite_eq_left (hfn hf1)] at h
            exact h
        refine ⟨1, fun m hm => typingSym_call hTG hf (by omega) (hfe m (by omega))
          ⟨hty0, hvk' _ _ (Inox.Lowered.vk_all hvk)⟩⟩
      · -- the unfolded typing of a variable of a datatype
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        rw [hs] at hty
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (.ADTType s tps) = true := by
          rcases hty with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · simp [isFnTy] at h
        obtain ⟨cI0, vtps, vs0, fs0, tparams, rfl, hc0, hσ, hp0⟩ :=
          Inox.Joined.has_type_adt hO hTW hty1
        obtain ⟨v1, hv1, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        simp only [env_vars] at hv1
        rw [hv0] at hv1
        cases hv1
        have hvr : VR (L.sig R).ctors (codesT cd) (.ADTV cI0 vtps vs0) v' :=
          vk_of_vkSame hk (Inox.Lowered.vk_all hvk)
        cases hvr with
        | prim hp => simp [IsPrim] at hp
        | @adt _ c'' _ tps' _ vs' hK _ =>
        -- the selections of the fields of the value of `x`, in the input
        have hsel : ∀ (sel : Id) (T' : Ty),
            (fieldTy fs0 sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps)) = some T' → ∃ u E',
            (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs)
              (.ADTSelector (.Variable x) sel) = .Ok u) ∧
            env_types E' = [] ∧ O.has_type R.program E' u T' = true := by
          intro sel T' hT'
          cases hU : fieldTy fs0 sel with
          | none => simp [hU] at hT'
          | some U =>
          simp only [hU, Option.bind_some] at hT'
          obtain ⟨u, E'', hu, hE'', ht⟩ := select_field_ty hO hTW hp0 hU
          rw [show sortSub R.sorts s tps = tparams.zip tps from hσ] at hT'
          obtain ⟨E', hE', ht'⟩ := fieldTyAt_typed hO hTW (plainOk_plain R) (by rw [hE'']; rfl) hT' ht
          refine ⟨u, E', fun A n => ?_, hE', ht'⟩
          simp only [InputRead.program, fevalA, env_vars, hv0, hc0, hu]
        by_cases hcc : c' = c''
        · subst hcc
          have hm0 := (lookup_ctor_mem hc0).1
          have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
              feval_boolA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') c = .Ok true := by
            intro c hc
            obtain ⟨sel, T', hT', hcase⟩ := fieldTypingOk_spec (hcs cI0 s fs0 hm0 hK c hc)
            obtain ⟨u, E', hu, hE', htu⟩ := hsel sel T' hT'
            rcases hcase with ⟨g, e', k2, g0, rfl, hcl, hl, hk2, hf⟩ |
              ⟨z, B, p, rfl, hB, hpure, hc'⟩ | hrt | ⟨s', tps', s0', tp', f, eqf, rfl, hsl, hc'⟩
            · -- the typing symbol of the field, called at its selection
              obtain ⟨ts, bsE⟩ := E'
              simp only [env_types] at hE'
              subst hE'
              have htu0 := has_type_closed hO hTW hcl htu
              obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam
                hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl 0
                (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv (.inl rfl) 0 (le_refl _) _ (hu _ 0)
              refine ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
                (hev m (by omega)) ⟨htu0, vk_of_vkSame hk2 (Inox.Lowered.vk_all hvku)⟩⟩
            · -- the predicate of the refinement of the field, at its selection
              obtain ⟨ts, bsE⟩ := E'
              (rw [(hTW.so hO).has_type] at htu <;> try twf)
              simp only [Bool.and_eq_true] at htu
              obtain ⟨hi, hh⟩ := htu
              have hnp : ∀ t e, u ≠ .PropV t e := by
                rintro t e rfl
                revert hi
                cases B <;> simp [intOrBool] at hB <;>
                  (rw [(hTW.so hO).has_type] <;> try twf) <;> simp
              rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
              simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
              obtain ⟨f0, w0, hf0, hw0⟩ := hh
              simp only [env_bind] at hf0
              have hpe := Inox.Input.pureExprCheck_sound hpure
              have hw1 : w0 = .BoolV true :=
                holds_true (eval_pure_noprop hpe hnp hf0) hw0
              subst hw1
              have hin : feval noGraph O R.program f0 (Env.Env [] bs)
                  (substVar z (.ADTSelector (.Variable x) sel) p) = .Ok (.BoolV true) := by
                rw [feval_substVar hO (Q' := R.program) (hu _ f0) hpe ts bsE]
                exact hf0
              obtain ⟨-, b', hvkb, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam
                hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl f0.toNat
                (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
                _ _ _ hEnv (.inl rfl) f0 (Int.self_le_toNat f0) _ hin
              rw [show b' = .BoolV true from vr_bool hvkb] at hev
              exact ⟨max f0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
            · -- the predicate of one of the refinements of the field, with its variable bound to
              -- the lowering of the selection
              obtain ⟨ts, bsE⟩ := E'
              simp only [env_types] at hE'
              subst hE'
              unfold refTypingOk at hrt
              simp only [Bool.and_eq_true] at hrt
              obtain ⟨hheld, hrt⟩ := hrt
              split at hrt
              · next e'' k2 hl =>
                obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
                obtain ⟨hhas, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
                  hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl 0
                  (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv (.inl rfl) 0 (le_refl _) _ (hu _ 0)
                obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 T' htu
                  (fun r hr => List.all_eq_true.mp hheld r hr) r0 hr0
                have hE0 := envOk_letIn (B := max 0 B') (Γ := fun _ => none) (env := Env.Env [] bsE)
                  (x := r0.1) (fun _ _ _ h => by cases h) hhas hvku (fun f hf => hev f hf)
                simp only [env_bind] at hE0
                obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
                  hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl f0.toNat
                  ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE0 (.inl rfl) f0
                  (Int.self_le_toNat f0) _ hf0
                have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
                  subst h
                  rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
                rw [holds_true hnp hw] at rw'
                rw [vr_bool rw'] at hm
                exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
              · cases hrt
            · -- the invariant of the datatype of the field, called at its selection
              obtain ⟨ts, bsE⟩ := E'
              simp only [env_types] at hE'
              subst hE'
              obtain ⟨N0, hN0⟩ := inv_call_holds hO hTW hBI hIH (bs := bs) (fun m => hu _ m) htu hsl
              obtain ⟨-, b', hvkb, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam
                hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl N0.toNat
                (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
                _ _ _ hEnv (.inl rfl) N0 (Int.self_le_toNat N0) _ (hN0 N0 (le_refl _))
              rw [show b' = .BoolV true from vr_bool hvkb] at hev
              exact ⟨max N0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
          obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => feval_boolA
            (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') c = .Ok true) (conjsOf b) hconj
          refine ⟨max N 0, fun m hm => ?_⟩
          have hym := hfe m (by omega)
          have hbody : fevalA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
              (Env.Env [] bs') b = .Ok (.BoolV true) := by
            by_cases hA : ∃ cs, b = .And cs
            · obtain ⟨cs, rfl⟩ := hA
              rw [fevalA]
              exact feval_andA_true fun c hc => hN c hc m (by omega)
            · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
                m (by omega))
          simp [feval_boolA, fevalA, hym, hbody]
        · refine ⟨0, fun m hm => ?_⟩
          have hym := hfe m hm
          simp [feval_boolA, fevalA, hym, hcc]
      · -- the unfolded typing of a variable of a set of integers
        obtain ⟨q, B0, B1, e, rest, b, x, T, U, rfl, hne, hΓe, hΓr, hpe, hpr, hwe, hwr, hlce, -,
          ⟨e0, hfe0⟩, ⟨e1, r1, hfr⟩, hxT, hU, hUi, hctx, hcs⟩ := setTypingAsm_spec hset
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        rw [hU] at hty
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (.SetType U) = true := by
          rcases hty with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · simp [isFnTy] at h
        obtain ⟨Bv, xs, rfl, hBv, hxs, fd, hfd⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty1
        obtain ⟨v1, hv1, -, v', hvk, hfq⟩ := hEnv x _ _ hctx
        simp only [env_vars] at hv1
        rw [hv0] at hv1
        cases hv1
        have hvk' := Inox.Lowered.vk_all hvk
        cases v'
        case SetV Bq xs' =>
          obtain ⟨is0, rfl, rfl⟩ := pw_prim_int (K := (L.sig R).ctors) (C := codesT cd) hvk'
          have hnd : is0.Nodup := by
            rw [distinct_ints hO fd is0] at hfd
            simpa using hfd
          have hsd : sdInts bs x = is0 := sdInts_eq hv0 hnd
          have hVar : ∀ m y, fevalA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs')
              (.Variable y) = lookup_var bs' y := fun _ _ => by rw [fevalA]; rfl
          have hq : lookup_var bs' q = .Ok (.SetV Bq (is0.map .IntV)) := by
            rw [← hVar 0 q]; exact hfq 0 (le_refl _)
          by_cases h0 : is0 = []
          · refine ⟨0, fun m _ => setAsm_eval hO hq (fun h => absurd h0 h)⟩
          obtain ⟨i0, is, rfl⟩ : ∃ i0 is, is0 = i0 :: is := by
            cases is0 with
            | nil => exact absurd rfl h0
            | cons i0 is => exact ⟨i0, is, rfl⟩
          have hle : lookup_var bs' e = .Ok (.IntV i0) := by
            rw [hl' e (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓe, rfl⟩)]
            simp [g, queryVal, hpe, hAWnone e hwe, hwe, hΓe, hlce, sdElem_some hfe0 hsd]
          have hlr : lookup_var bs' rest = .Ok (.SetV .IntegerType (is.map .IntV)) := by
            rw [hl' rest (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓr, rfl⟩)]
            simp [g, queryVal, hpr, hAWnone rest hwr, hwr, hΓr, sdRest_some hfr hsd]
          have hints : ∀ w ∈ (i0 :: is).map Value.IntV, ∃ a, w = .IntV a := fun w hw => by
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
            exact ⟨a, rfl⟩
          -- the conjuncts of the body hold
          have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
              feval_boolA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') c = .Ok true := by
            intro c hc
            rcases hcs c hc with hrt | ⟨y, p, hp, rfl⟩ | ⟨g', g0, T', rfl, hfg, hT'⟩
            · -- the predicate of a refinement of the type of the elements, at the element
              have htu : O.has_type R.program (Env.Env [] []) (.IntV i0) U = true :=
                hxs _ List.mem_cons_self
              unfold refTypingAt at hrt
              simp only [Bool.and_eq_true] at hrt
              obtain ⟨hheld, hrt⟩ := hrt
              obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
              obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 U htu
                (fun r hr => List.all_eq_true.mp hheld r hr) r0 hr0
              obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
                hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl f0.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _
                (envOk_letIn (B := 0) (Γ := fun _ => none) (env := Env.Env [] []) (x := r0.1)
                  (fun _ _ _ h => by cases h) (.int i0) (VR.prim rfl)
                  (fun f _ => by rw [hVar]; exact hle)) (.inl rfl) f0
                (Int.self_le_toNat f0) _ hf0
              have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
                subst h
                rcases Inox.Lowered.has_prop_any hh with h | ⟨g, h⟩ | ⟨g, n, h⟩ <;> cases h
              rw [holds_true hnp hw] at rw'
              rw [vr_bool rw'] at hm
              exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
            · -- a constraint of the input on the members of the set, at the element
              obtain ⟨hqm, hxy, hsh, hpv, -⟩ := setPredsOf_spec hp
              obtain ⟨n, hn⟩ := hsol _ hqm
              have hpe := setForall_members hO hTW hxy hsh hpv hv0 hints hn i0 (by simp)
              rw [← peval_eq_pevalE, ← peval_pRen (z := e) p hsh hpv] at hpe
              refine ⟨0, fun m _ => ?_⟩
              have hv := fpeval_sound (A := asmC (appGraph cd O R L (codesT cd) (dataOf r)) O
                (linkProgram R r L0)) (G := appGraph cd O R L (codesT cd) (dataOf r))
                (P := linkProgram R r L0) (fuel := m) (env := Env.Env [] bs') hO hle _ hpe
              simp [feval_boolA, hv]
            · -- the typing symbol of the type of the set, or of the set of its refined members,
              -- at the rest
              have hmemis : ∀ i ∈ is, Value.IntV i ∈ (i0 :: is).map Value.IntV := fun i hi => by
                simp [hi]
              have hdis : distinct_values O R.program 0 (is.map .IntV) = .Ok true := by
                rw [distinct_ints hO 0 is]
                simpa using (List.nodup_cons.mp hnd).2
              have hrt : O.has_type R.program (Env.Env [] []) (.SetV Bv (is.map .IntV)) T' = true := by
                rcases hT' with rfl | ⟨rfl, z, y, p, hp, rfl⟩
                · refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl, hBv, fun w hw => ?_, 0, hdis⟩
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                  exact hxs _ (hmemis i hi)
                · obtain ⟨hqm, hxy, hsh, hpv, -⟩ := setPredsOf_spec hp
                  obtain ⟨n, hn⟩ := hsol _ hqm
                  refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl,
                    hBv.trans (erase_resolve_ref hO z _).symm, fun w hw => ?_, 0, hdis⟩
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                  have hpe := setForall_members hO hTW hxy hsh hpv hv0 hints hn i (hmemis i hi)
                  rw [← peval_eq_pevalE, ← peval_pRen (z := z) p hsh hpv] at hpe
                  refine (Inox.Lowered.has_type_ref hO hTW).mpr ⟨hO.int_typed,
                    hTW.holds_of_eval_true hO (fuel := 0) ?_⟩
                  exact peval_sound hO (by simp [env_bind, env_vars, lookup_var]) _ hpe
              refine ⟨1, fun m hm => typingSym_call hTG hfg (by omega) (by rw [hVar]; exact hlr)
                ⟨hrt, show VK (L.sig R).ctors (codesT cd) (.set (.prim .int)) (.SetV Bv (is.map .IntV))
                  (.SetV .IntegerType (is.map .IntV)) from pw_int_refl is⟩⟩
          obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => feval_boolA
            (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') c = .Ok true) (conjsOf b) hconj
          refine ⟨max N 0, fun m hm => setAsm_eval hO hq fun _ => ⟨i0, is, by simp, hle, hlr, ?_⟩⟩
          by_cases hA : ∃ cs, b = .And cs
          · obtain ⟨cs, rfl⟩ := hA
            rw [fevalA]
            exact feval_andA_true fun c hc => hN c hc m (by omega)
          · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
              m (by omega))
        all_goals exact (hvk' : False).elim
    -- an expression of the query that a constraint entails
    have hHoldF : ∀ q', (R.final.any fun q => holdsCheck (L.sig R) R.sorted (qdOf R r L)
        (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) (L.ctx R)
        (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q (lamSub L q')) = true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
      intro q' hq'
      obtain ⟨q, hqf, hqq⟩ := List.any_eq_true.mp hq'
      obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
      obtain ⟨n, hn0⟩ := hsol q0 hq0
      obtain ⟨n', hn⟩ := finalOf_refines hO hTW R q0 _ _ _ (hfacts' n) hn0
      rw [hfq] at hn
      have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
      obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl
        hRef hMerge hBase hNT (fun _ _ => rfl) rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hta hcl ht => ⟨dsorts_has hO hTW hd hta hcl ht, dsorts_noCloT hO hTW hd hta hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs)
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact hLS q' ⟨_, hB'⟩
    have hAsms : ∀ n q', typedAsmsOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (fun b => lowerOkW R L (lowM R r L) b || R.final.any fun q => holdsCheck (L.sig R) R.sorted (qdOf R r L)
          (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) (L.ctx R)
          (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q (lamSub L b)) n q' = true →
        ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro n
      induction n with
      | zero => intro q' h; simp [typedAsmsOk] at h
      | succ n ih =>
        intro q' h
        cases q' with
        | Assume a b =>
          simp only [typedAsmsOk, Bool.and_eq_true, Bool.or_eq_true] at h
          rcases h with ⟨ha, hb⟩ | h
          · obtain ⟨Na, hNa⟩ := hAsm a ha
            obtain ⟨Nb, hNb⟩ : ∃ N : Int, ∀ m, N ≤ m →
                feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
                  (Env.Env [] bs') b = .Ok (.BoolV true) := hb.elim (fun h => h.elim (hLowW b) (hHoldF b)) (ih b)
            refine ⟨max Na Nb, fun m hm => ?_⟩
            have hA' := hNa m (le_trans (le_max_left _ _) hm)
            have hB' := hNb m (le_trans (le_max_right _ _) hm)
            simp [fevalA, hA', hB']
          · -- the conjunction of an assumption that holds with another one `c`
            split at h
            · rename_i a1 c
              simp only [Bool.and_eq_true, Bool.or_eq_true] at h
              obtain ⟨ha, hb⟩ := h
              obtain ⟨Na, hNa⟩ := hAsm a1 ha
              obtain ⟨Nb, hNb⟩ : ∃ N : Int, ∀ m, N ≤ m →
                  feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') (.Assume c b) = .Ok (.BoolV true) :=
                hb.elim (fun h => h.elim (hLowW _) (hHoldF _)) (ih _)
              refine ⟨max Na Nb, fun m hm => ?_⟩
              have hA' := hNa m (le_trans (le_max_left _ _) hm)
              have hB' := hNb m (le_trans (le_max_right _ _) hm)
              rw [fevalA] at hB'
              split at hB'
              · rename_i bc hc
                split at hB'
                · subst_vars
                  have hand : feval_boolA (asmC (appGraph cd O R L (codesT cd) (dataOf r)) O
                      (linkProgram R r L0)) (appGraph cd O R L (codesT cd) (dataOf r)) O
                      (linkProgram R r L0) m (Env.Env [] bs') (.And [a1, c]) = .Ok true := by
                    rw [feval_boolA, fevalA, feval_andA, hA']
                    simp only [dite_true, feval_andA, hc]
                  rw [fevalA, hand]
                  simp [hB']
                · cases hB'
              · cases hB'
              · cases hB'
            · simp at h
        | _ => simp [typedAsmsOk] at h
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with ((((hlowC | hlit) | ⟨q, hqf, hqq⟩) | hplow) | hwit) | hasm
    pick_goal 6
    · -- the conjunct that the constraints are lowered to, under assumptions of typings
      obtain ⟨N, hN⟩ := hAsms 4 q' hasm
      exact ⟨N, .inl (hN N (le_refl _))⟩
    · obtain ⟨N, hN⟩ := hLowF q' hlowC
      exact ⟨N, .inl (hN N (le_refl _))⟩
    pick_goal 3
    · -- an expression of the query that a proposition of the input is lowered to
      simp only [Bool.and_eq_true, List.any_eq_true] at hplow
      obtain ⟨hshape, q, hqR, hpq, hlow⟩ := hplow
      obtain ⟨f0, hf0⟩ := hsol q hqR
      have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
      -- the variables of function values whose equalities are lowered have the values of their
      -- codes in the query
      have hL : ∀ e e' k, (fkX R L (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e e' k = true ∨
          fkX R L (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e e' k = true) → ∀ v,
          fevalA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok v →
          ∃ v', RelK O R.program (kindTy R L) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok v' := by
        intro e e' k hk v hv
        have hk' := hk.elim id id
        simp only [fkX, Bool.and_eq_true] at hk'
        obtain ⟨hext, hk'⟩ := hk'
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hext]
        simp only [fkA, Bool.or_eq_true, Bool.and_eq_true] at hk'
        rcases hk' with (⟨hk', hlc⟩ | hlam) | hlamC
        rotate_left
        · -- a lambda that the link names by a variable of the query
          obtain ⟨ps, b, c, h, rfl, rfl, rfl, hl, hTs, hib, -, hla⟩ := fkLam_spec hlam
          simp only [fevalA] at hv
          cases hv
          have hmem := Inox.Lowered.mem_of_lookup hl
          obtain ⟨⟨As, B, hcT⟩, hpre, hwk, -⟩ := lamFree_spec (hlmc _ hmem)
          have hc := hlc _ hmem
          simp only [lamCheck, hla, Option.getD_none, List.map_nil, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at hc
          obtain ⟨⟨⟨⟨hpi, -⟩, hcaps, hsc⟩, -⟩, hty⟩ := hc
          split at hty
          · next Ts U hT =>
            simp only [Bool.and_eq_true] at hty
            obtain ⟨⟨hpe, hexc⟩, hib'⟩ := hty
            obtain ⟨gt, hgt, hT0, htyp⟩ := lamBodyB_spec hib'
            · have hext' : R.extEq = true := by simpa [IsExt, InputRead.program] using hE
              have hexc' := hexc
              simp only [hext', Bool.not_true, Bool.false_or, Bool.and_eq_true,
                List.all_eq_true] at hexc'
              obtain ⟨hTsI, hUI⟩ := hexc'
              have hkT : kindTys R L (.fn h ps.length) = Ts := by simp [kindTys, hT]
              have hfp : FunPlain O R (.FunctionType Ts U)
                  (.ClosureV ps b (capture (.Env [] bs) (.Lambda ps b))) :=
                funPlain_lamB hO (Inox.Lowered.tysEqB_eq hpe) (by
                rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe) (Γ := []) hT0
                  (fun x T hx => by simp [ibVarTy] at hx)
                (fun _ _ => ibfEnv_of _ fun x T hx => by simp [ibVarTy] at hx) (noFn_of_params (List.all_eq_true.mp hpi) (Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_closed hO hpi (by simpa [hla] using hsc) (Inox.Lowered.tysEqB_eq hpe) htyp hgt)
              have hcm : c ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
                  Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hcT, rfl⟩
              have hgc : g c = mkClo h (Inox.Lowered.fnParams ps.length)
                  (cd (L.dTy R h) (.ClosureV ps b (.Env [] []))) := by
                simp only [g, queryVal, hpre, hAWnone c hwk, hwk, hcT, hl, hla, Option.getD_none, List.map_nil, capEnv_nil]
              refine ⟨g c, ⟨?_, (relK_of_funPlain (L := L) (k := .fn h ps.length) hO hTW (by simp [kindTy, hT]) hTsI hUI hfp).2⟩, 0, fun m _ => ?_⟩
              · rw [hgc]
                simp only [kindVal]
                exact congrArg _ (lamClosed_code hO hTW hpi hcaps hsc (Inox.Lowered.tysEqB_eq hpe) hT0 hT
                  (sort_bindings (trim_vars (.Lambda ps b) [] bs)))
              · simp only [fevalA, env_vars]
                exact hl' c hcm
          · cases hty
        · -- a lambda that the link names by an integer code of the query
          obtain ⟨ps, b, c, h, rfl, rfl, rfl, hl, hTs, hla⟩ := fkLamC_spec hlamC
          simp only [fevalA] at hv
          cases hv
          have hmem := Inox.Lowered.mem_of_lookup hl
          obtain ⟨hcT, hpre, hwk, -, -, -, -, -, -, -, -, -, -, -, hpi, hsc, hcap, -, Ts, U, hT, hpe,
            hexc, -, gt, hgt, hT0, htyp⟩ := lcCheck_spec (hlcc _ hmem)
          simp only [hla, Option.getD_none, List.map_nil, List.append_nil, Link.laCtx] at hsc hT0 htyp
          have hcaps := hcap hla
          have hpi' : (param_types ps).all intOrBool = true := List.all_eq_true.mpr hpi
          have hext' : R.extEq = true := by simpa [IsExt, InputRead.program] using hE
          have hexc' := hexc
          simp only [hext', Bool.not_true, Bool.false_or, Bool.and_eq_true,
            List.all_eq_true] at hexc'
          obtain ⟨hTsI, hUI⟩ := hexc'
          have hkT : kindTys R L (.code h) = Ts := by simp [kindTys, hT]
          have hfp : FunPlain O R (.FunctionType Ts U)
              (.ClosureV ps b (capture (.Env [] bs) (.Lambda ps b))) :=
            funPlain_lamB hO (Inox.Lowered.tysEqB_eq hpe) (by
            rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe) (Γ := []) hT0
              (fun x T hx => by simp [ibVarTy] at hx)
                (fun _ _ => ibfEnv_of _ fun x T hx => by simp [ibVarTy] at hx) (noFn_of_params hpi (Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_closed hO hpi' (by simpa [hla] using hsc) (Inox.Lowered.tysEqB_eq hpe) htyp hgt)
          have hcm : c ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
              Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hcT, rfl⟩
          have hgc : g c = .IntV (cd (L.dTy R h) (.ClosureV ps b (.Env [] []))) := by
            simp only [g, queryVal, hpre, hAWnone c hwk, hwk, hcT, hl, hla, Option.getD_none, List.map_nil, capEnv_nil]
          refine ⟨g c, ⟨?_, (relK_of_funPlain (L := L) (k := .code h) hO hTW (by simp [kindTy, hT]) hTsI hUI hfp).2⟩, 0, fun m _ => ?_⟩
          · rw [hgc]
            simp only [kindVal]
            exact congrArg _ (lamClosed_code hO hTW hpi' hcaps hsc (Inox.Lowered.tysEqB_eq hpe) hT0 hT
              (sort_bindings (trim_vars (.Lambda ps b) [] bs)))
          · simp only [fevalA, env_vars]
            exact hl' c hcm
        obtain ⟨x, y, Ts, U, rfl, rfl, hpre, hxT, hTs, hib, hU, -⟩ := fkL_spec hk'
        obtain ⟨hctx, hfv, gx, hgx, hkTy⟩ := fkL_ctx hk' hlc
        obtain ⟨Tsx, Ux, hxTx, hgTx, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hgx))
        rw [xTy_fv (fvTy_var hxT)] at hxTx
        simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxTx
        obtain ⟨rfl, rfl⟩ := hxTx
        have hkTy' : kindTy R L k = .FunctionType Ts U := by rw [hkTy, hgTx]; rfl
        simp only [fevalA, env_vars] at hv
        obtain ⟨v0, hv0, -, v', -, hfe⟩ := hEnv x _ _ hctx
        simp only [env_vars] at hv0
        rw [hv] at hv0
        cases hv0
        have hy := hfe 0 (le_refl _)
        simp only [fevalA, env_vars] at hy
        have hym := (bind_all_lookup hbs' hy).2.1
        have hgy := hl' y hym
        rw [hy] at hgy
        cases hgy
        obtain ⟨w, hw, hwT⟩ := bind_lookup_typed R.vars vs bs hbs hvsI0 x _ hxT
        rw [hv] at hw
        cases hw
        have hfp : FunPlain O R (.FunctionType Ts U) v := by
          rcases hwT with ⟨-, -, hnf⟩ | hfp
          · exfalso
            simp only [isFnTy] at hnf
            cases hnf
          · exact hfp
        refine ⟨g y, ⟨?_, (relK_of_funPlain (L := L) (k := k) hO hTW hkTy' hib hU hfp).2⟩, 0,
          fun m hm => ?_⟩
        · simp only [g, queryVal, hpre, hxT, hv]
          rw [ite_eq_left (isFunTy_intOrBool hib hU)]
          rw [hfv, hkTy]
          simp only [Link.xCodeTy, hgx, Link.dTy]
          rfl
        · exact hfe m hm
      -- the Boolean expressions under the propositions are lowered as the other constraints
      have hB : ∀ e e', holdsCheck (L.sig R) R.sorted (qdOf R r L)
            (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else [])
            (L.ctx R) (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 e (lamSub L e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok true →
          ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok (.BoolV true) := by
        intro e e' hH he
        exact hLS e' (holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl
          hRef hMerge hBase hNT (fun _ _ => rfl) rfl (Pc := R.sorted) ⟨rfl, rfl⟩
          (fun _ _ _ _ hd hta hcl ht => ⟨dsorts_has hO hTW hd hta hcl ht, dsorts_noCloT hO hTW hd hta hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs)
          1000 e (lamSub L e') (max f0 0) (le_max_right _ _) hNt hH he)
      -- the Boolean expressions are lowered soundly
      have hLow : ∀ (Γ : Id → Option (Expr × LK)) env e e' fuel r', 0 ≤ fuel →
          env_types env = [] →
          EnvOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).ctors (codesT cd) (L.sig R).kinds
            (CodeTy O R L) 0 Γ env (Env.Env [] bs') (linkCT cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
          ftruth noGraph O R.program fuel env e = .Ok r' →
          ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV r') := by
        intro Γ env e e' fuel r' h0 hty hEo hlc he
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC
          hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
        obtain rfl := vt_prim_bool hh hvt
        rw [Inox.Lowered.vr_bool rv] at hm
        exact ⟨max fuel B', fun f hf => hm f hf⟩
      -- the negated quantifiers are lowered to expressions that don't hold
      have hHF : ∀ e e', (R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) &&
            falseQ (L.sig R) R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (L.wg R) (L.ω ++ L.ωg) 1000 (L.ctx R) [] e e' &&
            (L.gkeys R).all fun (y, _) => !occurs_free y e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O (appGraph cd O R L (codesT cd) (dataOf r)) (linkProgram R r L0) (dataOf r)
            (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m e' := by
        intro e e' hq hh
        simp only [Bool.and_eq_true, List.any_eq_true] at hq
        obtain ⟨⟨⟨hx, e0, he0, hee⟩, hq⟩, hfr⟩ := hq
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hx]
        -- the operands of extensional equalities outside quantifiers
        have hL0 : ∀ e e' k, fkA R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e e' k = true → ∀ v,
            fevalA (asmC noGraph O R.program) noGraph O R.program 0 (Env.Env [] bs) e = .Ok v →
            ∃ v', RelK O R.program (kindTy R L) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
              feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok v' := by
          intro e e' k hk v hv
          refine hL e e' k (.inl (by simp [fkX, hx, hk])) v ?_
          rw [fevalA_outside (A' := asmC noGraph O R.program) (G' := noGraph) (O' := O)
            (P' := R.program) (f' := 0) (X := []) (vars0 := bs) (fun _ _ => rfl)
            (fun x hx => by cases hx) (fkA_shape hk)]
          exact hv
        -- the witnesses that the query leaves out, bound after the variables of the query, which
        -- the expressions of the query don't read
        obtain ⟨gb, hgb, hlg⟩ := bind_map (awVal cd R L (AW ++ AWg)) ((L.gkeys R).map Prod.fst)
        have hgkΓ : ∀ y ∈ (L.gkeys R).map Prod.fst, y ∉ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst := by
          intro y hy hyq
          obtain ⟨⟨y', T⟩, hyT, rfl⟩ := List.mem_map.mp hy
          have h1 := hgk _ hyT
          simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
          obtain ⟨⟨y'', T'⟩, hm, he⟩ := List.mem_map.mp hyq
          exact h1.2 _ hm he
        have hlgo : ∀ y ∈ (L.gkeys R).map Prod.fst,
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := by
          intro y hy
          rw [lookup_app_stuck (lookup_stuck_of_bind hbs' (hgkΓ y hy))]
          exact hlg y hy
        have hag : ∀ e, (∀ z, occurs_free z e = true → z ∉ (L.gkeys R).map Prod.fst) →
            Inox.Local.Agree e (bs' ++ gb) bs' := by
          intro e he z hz
          cases h : lookup_var bs' z with
          | Ok v => exact lookup_app_ok h
          | Stuck => rw [lookup_app_stuck h, lookup_stuck_of_bind hgb (he z hz)]
          | OutOfFuel => exact absurd h (Inox.Equivalent.lookup_not_oof _ _)
        have hagB : ∀ e, (∀ z, occurs_free z e = true → ∃ w, lookup_var bs' z = .Ok w) →
            Inox.Local.Agree e bs' (bs' ++ gb) := by
          intro e he z hz
          obtain ⟨w, hw⟩ := he z hz
          rw [hw, lookup_app_ok hw]
        have hEnvG : EnvOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).ctors
            (codesT cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] (bs' ++ gb)) (linkCT cd R L) := by
          intro x y k hx
          obtain ⟨v, h1, h2, v', h3, h4⟩ := hEnv x y k hx
          obtain ⟨z, hz⟩ := ctx_target hx
          refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
          rw [← Inox.FLocal.feval_local (hagB y fun z' hz' => ?_)]
          · exact h4 f hf
          · rw [ctxVar_free hz hz']
            exact ctxVar_bound hz (h4 f hf)
        have hσG := hσX (bs' ++ gb) fun y hy => lookup_app_ok (hl' y hy)
        have hWG : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program (L.wg R) (L.ω ++ L.ωg) (Env.Env [] bs) e,
            WitL (L.sig R).ctors (codesT cd) (Env.Env [] (bs' ++ gb)) p (L.wg R) (L.ω ++ L.ωg)
              (linkCT cd R L) := by
          intro e he p hp
          rcases witsC_app O R.program (L.wg R) L.ω L.ωg _ e p hp with hp | hp
          · obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
            exact ⟨v', lookup_app_ok h1, h2, h3⟩
          · have hpA : p ∈ AWg := List.mem_flatMap.mpr ⟨e, he, hp⟩
            obtain ⟨T, hT, hwv⟩ := hAWgty p hpA
            have hTI := hgk _ hT
            have hTI' : T = .IntegerType := by
              have := hTI.1; revert this; cases T <;> simp
            subst hTI'
            have hk : p.1 ∈ (L.gkeys R).map Prod.fst := List.mem_map.mpr ⟨_, hT, rfl⟩
            have hgn : (L.gkeys R).lookup p.1 ≠ none := by
              obtain ⟨b, hb, -⟩ := lookup_of_mem hT
              simp [hb]
            have hwn : (L.wkeys R).lookup p.1 = none := by
              cases hw : (L.wkeys R).lookup p.1 with
              | none => rfl
              | some U => exact absurd (hwg _ _ hw) hgn
            have hv : awVal cd R L (AW ++ AWg) p.1 = p.2 := by
              rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv
              · obtain ⟨y, w⟩ := p
                cases w <;> simp only [WitV] at hwv
                simp only [awVal, List.lookup_append, hAWnone _ hwn, Option.none_or,
                  lookup_nodup hAWgnd hpA]
                rfl
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
            refine witL_of_eq ?_ ?_
            · simp only [env_vars]; rw [hlgo _ hk, hv]
            · rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv
              · obtain ⟨y, w⟩ := p
                cases w <;> simp only [WitV] at hwv
                rfl
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
        have hL0G : ∀ e e' k, fkA R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e e' k = true → ∀ v,
            fevalA (asmC noGraph O R.program) noGraph O R.program 0 (Env.Env [] bs) e = .Ok v →
            ∃ v', RelK O R.program (kindTy R L) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
              feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] (bs' ++ gb)) e' = .Ok v' := by
          intro e e' k hk v hv
          obtain ⟨v', hR, N, hN⟩ := hL0 e e' k hk v hv
          obtain ⟨y, rfl⟩ := fkA_target hk
          refine ⟨v', hR, N, fun m hm => ?_⟩
          have h1 := hN m hm
          simp only [fevalA, env_vars] at h1 ⊢
          exact lookup_app_ok h1
        have hLowG : ∀ (Γ : Id → Option (Expr × LK)) env e e' fuel r', 0 ≤ fuel →
            env_types env = [] →
            EnvOk (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).ctors (codesT cd) (L.sig R).kinds
              (CodeTy O R L) 0 Γ env (Env.Env [] (bs' ++ gb)) (linkCT cd R L) →
            Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
            ftruth noGraph O R.program fuel env e = .Ok r' →
            ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] (bs' ++ gb)) e' = .Ok (.BoolV r') := by
          intro Γ env e e' fuel r' h0 hty hEo hlc he
          obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
          obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC
            hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
            _ env _ hEo (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
          obtain rfl := vt_prim_bool hh hvt
          rw [Inox.Lowered.vr_bool rv] at hm
          exact ⟨max fuel B', fun f hf => hm f hf⟩
        have hgvG : ∀ as : List (Id × Id), (∀ p ∈ as, (L.pre p.2 = none ∧
              (L.wkeys R).lookup p.2 = some .IntegerType ∧ ∃ T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.2 = some T) ∨
              (∃ q ∈ L.ωg, q.2 = p.2) ∧ (L.gkeys R).lookup p.2 = some .IntegerType) →
            ∀ q ∈ as, lookup_var (bs' ++ gb) q.2 = .Ok (awVal cd R L (AW ++ AWg) q.2) := by
          intro as hwit q hq
          rcases hwit q hq with ⟨hpq, hwq, T, hTq⟩ | ⟨-, hgq⟩
          · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
            rw [lookup_app_ok hl, hAWw q.2 _ hwq]
            cases hA : AW.lookup q.2 with
            | some v => simp [g, queryVal, hpq, awVal, hA]
            | none => simp [g, queryVal, hpq, awVal, hA, hwq]
          · exact hlgo _ (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hgq, rfl⟩)
        -- the lambdas that capture the witnesses of quantifiers, at the values of the witnesses
        have hLc : ∀ c ps b h as, L.lm.lookup c = some (ps, b, h) → L.la.lookup c = some as →
            param_types ps = kindTys R L (.fn h ps.length) → ∀ vars,
            (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
            (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
              lookup_var (env_vars (Env.Env [] (bs' ++ gb))) p.2 = .Ok (.IntV i)) →
            ∃ v', RelK O R.program (kindTy R L) (.fn h ps.length)
                (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
              ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] (bs' ++ gb)) (.Variable c) = .Ok v' := by
          intro c ps b h as hlm hla _ vars hfree hvals
          have hmem := Inox.Lowered.mem_of_lookup hlm
          obtain ⟨⟨As, B, hcT⟩, hpre, hwk, -, -, -, -, -, -, -, hwit, hnd⟩ := lamFree_spec (hlmc _ hmem)
          simp only [hla, Option.getD_some] at hwit hnd
          have hc := hlc _ hmem
          simp only [lamCheck, hla, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨hpi, -⟩, hsc⟩, -⟩, hty⟩ := hc
          split at hty
          · next Ts U hT =>
            simp only [Bool.and_eq_true] at hty
            obtain ⟨⟨hpe, hexc⟩, hib⟩ := hty
            obtain ⟨gt, hgt, hT0, htyp⟩ := lamBodyB_spec hib
            · -- the witnesses that the closures capture have their values in the query
              have hgv : ∀ q ∈ as, lookup_var (bs' ++ gb) q.2 = .Ok (awVal cd R L (AW ++ AWg) q.2) :=
                hgvG as hwit
              have hws : ∀ p ∈ as, lookup_var vars p.1 = .Ok (awVal cd R L (AW ++ AWg) p.2) ∧
                  ∃ i, awVal cd R L (AW ++ AWg) p.2 = .IntV i := by
                intro p hp
                obtain ⟨i, h1, h2⟩ := hvals p hp
                simp only [env_vars] at h2
                rw [hgv p hp] at h2
                have h3 : awVal cd R L (AW ++ AWg) p.2 = .IntV i := by injection h2
                rw [h3]
                exact ⟨h1, i, rfl⟩
              have hF2 := forall₂_of_map (P := fun p w => lookup_var vars p.1 = .Ok w ∧ ∃ i, w = .IntV i)
                (fun p => awVal cd R L (AW ++ AWg) p.2) as hws
              have hcap : capture (.Env [] vars) (.Lambda ps b) = .Env []
                  (capEnv ps b (as.map Prod.fst) (as.map fun p => awVal cd R L (AW ++ AWg) p.2)) := by
                simp only [capture, capEnv]
                congr 1
                refine Inox.Canon.sort_trim_eq fun z hz => ?_
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hpi hsc hz)
                obtain ⟨w, ⟨hw1, -⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
                rw [hw1, hw2]
              have hIB : IBEnv (as.map fun p => (p.1, .IntegerType))
                  (capEnv ps b (as.map Prod.fst) (as.map fun p => awVal cd R L (AW ++ AWg) p.2)) := by
                intro x T hx _ w hw
                obtain ⟨rfl, p, hp, rfl⟩ := ibVarTy_ints hx
                rw [capEnv, Inox.Canon.lookup_sort_trim (hfree p hp)] at hw
                obtain ⟨w', ⟨-, i, rfl⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
                rw [hw2] at hw
                cases hw
                trivial
              have hext' : R.extEq = true := hx
              have hexc' := hexc
              simp only [hext', Bool.not_true, Bool.false_or, Bool.and_eq_true,
                List.all_eq_true] at hexc'
              obtain ⟨hTsI, hUI⟩ := hexc'
              have hkT : kindTys R L (.fn h ps.length) = Ts := by simp [kindTys, hT]
              have hfp : FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env []
                  (capEnv ps b (as.map Prod.fst) (as.map fun p => awVal cd R L (AW ++ AWg) p.2)))) :=
                funPlain_lamB hO (Inox.Lowered.tysEqB_eq hpe) (by
                  rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe)
                  (Γ := as.map fun p => (p.1, .IntegerType)) hT0 hIB
                (fun _ _ => ibfEnv_ints _ _) (noFn_of_params (by first | exact List.all_eq_true.mp hpi) (by first | exact Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_ints hO (by first | exact hpi) (by simpa [hla] using hsc) (by first | exact Inox.Lowered.tysEqB_eq hpe) (fun x hx _ _ => by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                    obtain ⟨w', ⟨-, i, rfl⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
                    exact ⟨i, by rw [capEnv, Inox.Canon.lookup_sort_trim (hfree p hp)]; exact hw2⟩)
                    htyp hgt)
              have hcm : c ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
                List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hcT, rfl⟩
              rw [hcap]
              refine ⟨g c, ⟨?_, (relK_of_funPlain (L := L) (k := .fn h ps.length) hO hTW (by simp [kindTy, hT]) hTsI hUI hfp).2⟩, 0, fun m _ => ?_⟩
              · simp only [g, queryVal, hpre, hAWnone c hwk, hwk, hcT, hlm, hla, Option.getD_some,
                  kindVal]
                rfl
              · simp only [fevalA, env_vars]
                exact lookup_app_ok (hl' c hcm)
          · cases hty
        have hLcC : ∀ c ps b h as, L.lc.lookup c = some (ps, b, h) → L.la.lookup c = some as →
            (∀ p ∈ as, L.ψ.lookup p.1 = none) → param_types ps = kindTys R L (.code h) → ∀ vars,
            (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
            (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
              lookup_var (env_vars (Env.Env [] (bs' ++ gb))) p.2 = .Ok (.IntV i)) →
            ∃ v', RelK O R.program (kindTy R L) (.code h)
                (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
              ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] (bs' ++ gb)) (.Variable c) = .Ok v' := by
          intro c ps b h as hlm hla hψ _ vars hfree hvals
          have hmem := Inox.Lowered.mem_of_lookup hlm
          obtain ⟨hcT, hpre, hwk, -, -, -, -, -, -, -, -, -, hwit, hnd, hpi0, hsc, -, -, Ts, U, hT, hpe,
            hexc, -, gt, hgt, hT0, htyp⟩ := lcCheck_spec (hlcc _ hmem)
          simp only [hla, Option.getD_some] at hwit hnd hsc hT0
          have hpi : (param_types ps).all intOrBool = true := List.all_eq_true.mpr hpi0
          -- the witnesses that the closures capture have their values in the query
          rw [laCtx_ints hψ] at hT0
          simp only [hla, Option.getD_some] at htyp
          rw [laCtx_ints hψ] at htyp
          have hgv : ∀ q ∈ as, lookup_var (bs' ++ gb) q.2 = .Ok (laVal cd R L bs (AW ++ AWg) q) := by
            intro q hq
            rcases (laOk_ext (hwit q hq) (hψ q hq)).2 with ⟨hpq, hAB⟩ | ⟨hpq, hTk, T, hTq⟩
            · rw [laVal_none (hψ q hq) hpq]
              exact hgvG [q] (fun p hp => by
                obtain rfl := List.mem_singleton.mp hp; exact hAB) q (List.mem_singleton_self _)
            · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
              rw [lookup_app_ok hl]
              simp only [g, queryVal, laVal, hψ q hq, hpq, Option.isSome_none, Bool.false_eq_true,
                ite_false]
          have hws : ∀ p ∈ as, lookup_var vars p.1 = .Ok (laVal cd R L bs (AW ++ AWg) p) ∧
              ∃ i, laVal cd R L bs (AW ++ AWg) p = .IntV i := by
            intro p hp
            obtain ⟨i, h1, h2⟩ := hvals p hp
            simp only [env_vars] at h2
            rw [hgv p hp] at h2
            have h3 : laVal cd R L bs (AW ++ AWg) p = .IntV i := by injection h2
            rw [h3]
            exact ⟨h1, i, rfl⟩
          have hF2 := forall₂_of_map (P := fun p w => lookup_var vars p.1 = .Ok w ∧ ∃ i, w = .IntV i)
            (fun p => laVal cd R L bs (AW ++ AWg) p) as hws
          have hcap : capture (.Env [] vars) (.Lambda ps b) = .Env []
              (capEnv ps b (as.map Prod.fst) (as.map fun p => laVal cd R L bs (AW ++ AWg) p)) := by
            simp only [capture, capEnv]
            congr 1
            refine Inox.Canon.sort_trim_eq fun z hz => ?_
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_scoped hpi hsc hz)
            obtain ⟨w, ⟨hw1, -⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
            rw [hw1, hw2]
          have hIB : IBEnv (as.map fun p => (p.1, .IntegerType))
              (capEnv ps b (as.map Prod.fst) (as.map fun p => laVal cd R L bs (AW ++ AWg) p)) := by
            intro x T hx _ w hw
            obtain ⟨rfl, p, hp, rfl⟩ := ibVarTy_ints hx
            rw [capEnv, Inox.Canon.lookup_sort_trim (hfree p hp)] at hw
            obtain ⟨w', ⟨-, i, rfl⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
            rw [hw2] at hw
            cases hw
            trivial
          have hext' : R.extEq = true := hx
          have hexc' := hexc
          simp only [hext', Bool.not_true, Bool.false_or, Bool.and_eq_true,
            List.all_eq_true] at hexc'
          obtain ⟨hTsI, hUI⟩ := hexc'
          have hkT : kindTys R L (.code h) = Ts := by simp [kindTys, hT]
          have hfp : FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (as.map fun p => laVal cd R L bs (AW ++ AWg) p)))) :=
            funPlain_lamB hO (Inox.Lowered.tysEqB_eq hpe) (by
              rw [Inox.Bridge.resolve_all_empty hO]; exact Inox.Lowered.tysEqB_eq hpe)
              (Γ := as.map fun p => (p.1, .IntegerType)) hT0 hIB
                (fun _ _ => ibfEnv_ints _ _) (noFn_of_params (by first | exact List.all_eq_true.mp hpi) (by first | exact Inox.Lowered.tysEqB_eq hpe))
                  (lamTyped_ints hO (by first | exact hpi) (by simpa [hla] using hsc) (by first | exact Inox.Lowered.tysEqB_eq hpe) (fun x hx _ _ => by
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                    obtain ⟨w', ⟨-, i, rfl⟩, hw2⟩ := lookup_zipB hF2 hnd p hp
                    exact ⟨i, by rw [capEnv, Inox.Canon.lookup_sort_trim (hfree p hp)]; exact hw2⟩)
                    htyp hgt)
          have hcm : c ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
            List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hcT, rfl⟩
          rw [hcap]
          refine ⟨g c, ⟨?_, (relK_of_funPlain (L := L) (k := .code h) hO hTW (by simp [kindTy, hT]) hTsI hUI hfp).2⟩, 0, fun m _ => ?_⟩
          · simp only [g, queryVal, hpre, hAWnone c hwk, hwk, hcT, hlm, hla, Option.getD_some,
              kindVal, laVals_none hψ]
            rfl
          · simp only [fevalA, env_vars]
            exact lookup_app_ok (hl' c hcm)
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        obtain ⟨N, hN⟩ := falseQ_sound hO hEC hTW hE hCgW hLowG hσG hL0G hLc hLcC 1000 _ [] bs _ e' (max f0 0)
          (le_max_right _ _) hEnvG (fun _ _ => rfl) hq hh (fun p hp => hWG _ he0 p (by
            cases e <;> first | simpa [witsC] using hp | simp [wits] at hp)) (by
            have := keysIn_linkG (cd := cd) hwkN hgkF _ he0
            cases e <;> first
              | simpa [witKeysP, InputRead.program, witKeysC] using this
              | exact .inr fun k hk _ => by simp [witKeys] at hk)
        refine ⟨N, fun m hm => nf_local (hN m hm) (hag e' fun z hz hzg => ?_)⟩
        obtain ⟨⟨y, T⟩, hyT, rfl⟩ := List.mem_map.mp hzg
        have := List.all_eq_true.mp hfr _ hyT
        simp [hz] at this
      obtain ⟨N, hN⟩ := (plow_sound (Rel := RelK O R.program (kindTy R L)) hL hB
        (fun k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
          simp only [fkX, Bool.and_eq_true] at hf
          exact extP_fkA (_b := b) hO hEC (by simp [IsExt, InputRead.program, hf.1]) hf.2 hv hw h ha hb)
        (fun k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
          simp only [fkX, Bool.and_eq_true] at hf hf'
          exact extN_fkA hO hEC (by simp [IsExt, InputRead.program, hf.1]) hf.2 hf'.2 hc hv hw h ha hb)
        (fun e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
        hHF hO (fun _ _ _ hv => relK_code_closure hv)
        (fun _ _ _ _ _ _ _ hfk hv hw => by
          have hfx := hfk.elim id id
          simp only [fkX, Bool.and_eq_true] at hfx
          exact relK_code_eq hO hEC (by simp [IsExt, InputRead.program, hfx.1]) hv hw)
        1000).1 q q' hlow hf
      have hPH := hN (max N 0) (le_max_left _ _)
      cases hfe : Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q'
      · simp only [hfe, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true] at hshape
        exact ⟨_, .inl (hPH.2 hfe (hshape.elim (·.1) id))⟩
      · exact ⟨_, .inr ⟨rfl, hPH.1⟩⟩
    all_goals refine Exists.imp (fun _ h => Or.inl h) ?_
    pick_goal 3
    · -- a definition of whether two function values differ, at arguments where they do
      simp only [Bool.and_eq_true] at hwit
      obtain ⟨hext, hok⟩ := hwit
      have hE : IsExt R.program := by simp [IsExt, InputRead.program, hext]
      obtain ⟨d, a, b, ws, f, f', hp, hf, hf', hbf, hbf', hne, hvars, hnd, -, htf, htf', hlow,
        hsame⟩ := witDefOk_spec hok
      rw [witDefParts_spec hp]
      obtain ⟨U, hxf, hU⟩ := boolFnVar_spec hbf
      obtain ⟨U', hxf', hU'⟩ := boolFnVar_spec hbf'
      have hUU : U' = U := fnResB_eq hxf hxf' hU hU' hsame
      subst U'
      have hTs : ∀ T ∈ List.replicate ws.length Ty.BooleanType, T = .BooleanType :=
        fun T hT => List.eq_of_mem_replicate hT
      have hib : ∀ T ∈ List.replicate ws.length Ty.BooleanType, intOrBool T = true :=
        fun T hT => by rw [hTs T hT]; rfl
      obtain ⟨vf, hlf, hvfT⟩ := bind_lookup_typed R.vars vs bs hbs hvsI0 f _ hxf
      obtain ⟨vg, hlg, hvgT⟩ := bind_lookup_typed R.vars vs bs hbs hvsI0 f' _ hxf'
      have hfp : FunPlain O R (.FunctionType (List.replicate ws.length Ty.BooleanType) U) vf := by
        rcases hvfT with ⟨-, -, hnf⟩ | hfp
        · simp only [isFnTy] at hnf; cases hnf
        · exact hfp
      have hgp : FunPlain O R (.FunctionType (List.replicate ws.length Ty.BooleanType) U) vg := by
        rcases hvgT with ⟨-, -, hnf⟩ | hfp
        · simp only [isFnTy] at hnf; cases hnf
        · exact hfp
      have hvf := abase_of_funPlain hO hTW hib hU hfp
      have hvg := abase_of_funPlain hO hTW hib hU hgp
      have hfw : f ∉ ws := fun h => (hvars f (List.mem_cons_of_mem _ h)).2.2.2.1 rfl
      have hgw : f' ∉ ws := fun h => (hvars f' (List.mem_cons_of_mem _ h)).2.2.2.2 rfl
      have hnd' : ws.Nodup := (List.nodup_cons.mp hnd).2
      -- the arguments where the input says the functions differ
      obtain ⟨m0, hm0⟩ := witArgs_true hO hEC hE hTW hsol hnd' hfw hgw hlf hlg hTs (by simp) hvf hvg
        (rt_of_funPlain hO hTW hib hU hfp) (rt_of_funPlain hO hTW hib hU hgp) hne htf htf'
      -- which are the values of the query of the arguments, and `true` that of `d`
      have hWV := witVal_def (O := O) (bs := bs) hq' hok hp hf hf'
      have hqv : ∀ y c, y ∈ d :: ws →
          witVal R L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
            (queryOf r.tuples (appIds r) r.query) O bs y = some c →
          lookup_var (env_vars (Env.Env [] bs')) y = .Ok (.BoolV c) := by
        intro y c hy hc
        obtain ⟨hpre, hnw, hΓ, -, -⟩ := hvars y hy
        have hym : y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
          List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
        have hl := hl' y hym
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, WD, hc, Option.getD_some] at hl
        simpa only [env_vars] using hl
      have hqd := hqv d true List.mem_cons_self hWV.1
      have hqw : ∀ w c, (w, c) ∈ ws.zip (witArgs O R.program bs f f' ws) →
          lookup_var (env_vars (Env.Env [] bs')) w = .Ok (.BoolV c) := fun w c hwc =>
        hqv w c (List.mem_cons_of_mem _ (List.of_mem_zip hwc).1) (hWV.2 w c hwc)
      -- the definition is the lowering of the inequality of the input
      have hEnv' := envOk_witCtx hEnv hnd' (witArgs_length _ _ _ _ _ _) hqw
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl hRef
        hMerge hBase hNT (fun _ _ => rfl) rfl m0.toNat ((lowers_sound _ 1000).1 _ _ _ _ hlow) 0 _ _ hEnv'
        (.inl rfl) m0 (Int.self_le_toNat m0) _ hm0
      rw [show v' = .BoolV true from vr_bool hvk] at hev
      refine ⟨max m0 B', ?_⟩
      rw [feval_equals_ok (by simp only [fevalA]; exact hqd) (hev _ (le_refl _))]
      have : O.value_eq (linkProgram R r L0) (max m0 B') (.BoolV true) (.BoolV true) = .Ok true := by
        rw [hO.value_eq]; simp
      rw [this]
    · -- an expression that the solver assumed of its own
      have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
          (.Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
            .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) →
          lookup_var (env_vars (Env.Env [] bs')) y =
            .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb hyq
        have hWy : WD y = none := witVal_lit hyq
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb, hWy, Option.getD_none] at hl
        simp only [env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, by simp only [fevalA]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, by simp only [fevalA, hlv y hy hpre hnw hyb (.inl hq'), hn, Bool.not_false]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, by
          simp only [fevalA, feval_boolA, hlv y hy hpre hnw hyb (.inr hq'), hn, Bool.not_true,
            Bool.not_false]⟩
      · next y y' =>
        -- an integer variable of the query equal to itself
        simp only [Bool.and_eq_true, beq_iff_eq] at hlit
        obtain ⟨⟨rfl, -⟩, hyT⟩ := hlit
        have hyI : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
            some .IntegerType := by
          revert hyT
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        have hm := Inox.Lowered.mem_of_lookup hyI
        have ht := forall₂_mapP_mem g hvsT' _ hm (.inr fun _ _ h => by cases h)
        simp only at ht
        have hl := hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩)
        (rw [(hTW.so hO).has_type] at ht <;> try twf)
        obtain ⟨i, hi⟩ : ∃ i, g y = .IntV i := by
          revert ht; cases g y <;> simp
        rw [hi] at hl
        have hly : feval (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) 0 (Env.Env [] bs')
            (.Variable y) = .Ok (.IntV i) := by
          simp only [fevalA, env_vars] at hl ⊢; simp [hl]
        refine ⟨0, ?_⟩
        rw [feval_equals_ok hly hly]
        have : O.value_eq (linkProgram R r L0) 0 (.IntV i) (.IntV i) = .Ok true := by
          rw [hO.value_eq]; simp
        rw [this]
      · cases hlit
    obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
    obtain ⟨n, hn0⟩ := hsol q0 hq0
    obtain ⟨n', hn⟩ := finalOf_refines hO hTW R q0 _ _ _ (hfacts' n) hn0
    rw [hfq] at hn
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    suffices hsub : ∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L q') = .Ok (.BoolV true) by
      obtain ⟨N, hN⟩ := hLS q' hsub
      exact ⟨N, hN N (le_refl _)⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hqq
    rcases hqq with hqq | ⟨hNR, hqq⟩
    · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl
        hRef hMerge hBase hNT (fun _ _ => rfl) rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hta hcl ht => ⟨dsorts_has hO hTW hd hta hcl ht, dsorts_noCloT hO hTW hd hta hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs)
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact ⟨_, hB'⟩
    · -- the skolems of the quantifiers of the input that hold are integers
      have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
          (uwitKind T).isSome = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
            UWitV O (linkProgram R r L0) v T := by
        intro y T hy _
        obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
        simp only [Bool.and_eq_true] at hpT
        have hT : T = .IntegerType := by revert hpT; cases T <;> simp
        subst hT
        have ht := forall₂_mapP_mem g hvsT' _ hm (.inr fun _ _ h => by cases h)
        simp only at ht
        refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
        (rw [(hTW.so hO).has_type] at ht <;> try twf)
        revert ht
        cases g y <;> simp [WitV]
      obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGf hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT (fun _ _ => rfl) rfl hNR hTI hUp
        hSk 1000 _ [] [] _ q (lamSub L q') (max n' 0) (le_max_right _ _) rfl hEnv (by simp)
        (by simp) hqq hqN
      exact ⟨_, hB'⟩
  obtain ⟨bs0, hbs0, hl0, hvs0, hvsT0, hRa0, hsol0, hFree, hRr, hGd, hTV0⟩ := key fun _ => 0
  -- the sets of refined integers of the input are sets whose members satisfy their predicates
  have hSetOk : SetBsOk bs0 (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) := by
    intro q y e hm
    obtain ⟨x, hp, hpre, hΓ⟩ := setQs_spec hm
    obtain ⟨hqm, hxy, hsh, hpv, hxT⟩ := setPredsOf_spec hp
    have hpre' : L.pre q = some x := by
      simp only [Link.pre] at hpre ⊢; rw [← hLρ]; exact hpre
    have hqv : q ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(q, _), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
    rw [hl0 q hqv]
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x _ hxT
    rcases hv2 with ⟨hof, -⟩ | hfp
    · cases hof with
      | @set _ A' xs hall =>
        have hints : ∀ w ∈ xs, ∃ a, w = .IntV a := fun w hw => by
          cases hall w hw with
          | int a => exact ⟨a, rfl⟩
        refine ⟨xs, ?_, fun w hw => ?_⟩
        · have hid : ∀ w ∈ xs,
              lowET (cd (.SetType .IntegerType)) (L.sig R).ctors L.τs L.μ (EK.prim .int) .IntegerType w = w := fun w hw => by
            obtain ⟨a, rfl⟩ := hints w hw; rfl
          simp only [gS, queryVal, hpre', hxT, hv1, isFunTy, Bool.false_eq_true, ite_false, lowerQ,
            smKind, ekOf, Option.map_some, lowTy, List.map_congr_left hid, List.map_id']
        · obtain ⟨a, rfl⟩ := hints w hw
          obtain ⟨n, hn⟩ := hsol _ hqm
          exact ⟨⟨a, rfl⟩, setForall_members hO hTW hxy hsh hpv hv1 hints hn a hw⟩
    · exact (hfp.2 : False).elim
  have hNestOk : ∀ bsIn bsOut,
      bind_all (R.vars.map Prod.fst) vs = .Ok bsIn →
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS fun _ => 0)) = .Ok bsOut →
      ∀ x q T, (x, q) ∈ L0.ρ → L0.pre q = some x →
        R.vars.lookup x = some T →
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some T →
        isIntSetTy T = true →
        ∃ v v', lookup_var bsIn x = .Ok v ∧ lookup_var bsOut q = .Ok v' ∧ SameSetV v v' := by
    intro bsIn bsOut hbsIn hbsOut x q T _ hpre hxT hΓ hT
    rw [hbs] at hbsIn; cases hbsIn
    rw [hbs0] at hbsOut; cases hbsOut
    have hpre' : L.pre q = some x := by
      simp only [Link.pre] at hpre ⊢; rw [← hLρ]; exact hpre
    have hqv : q ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(q, _), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hxT
    cases T with
    | SetType A =>
      simp only [isIntSetTy] at hT
      rcases hv2 with ⟨hof, -⟩ | hfp
      · obtain ⟨e, he⟩ := ekOf_intOrIntSet L.τ (L.elemData R) hT
        have hlu := hl0 q hqv
        simp only [gS, queryVal, hpre', hxT, hv1, isFunTy, Bool.false_eq_true, ite_false] at hlu
        have hsame := sameSetV_lowET (cd (.SetType A)) (L.sig R).ctors L.τ (L.elemData R) L.τs L.μ R.ctors R.sorts
          (A := .SetType A) hT (e := .set e) (by simp only [ekOf, he, Option.map_some]) hof
        cases hof with
        | @set _ A' xs hall =>
          have hq : lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ (.SetType A) (.SetV A' xs) =
              .SetV (lowTy L.τs L.μ A) (xs.map (lowET (cd (.SetType A)) (L.sig R).ctors L.τs L.μ e A)) := by
            unfold lowerQ; simp [smKind, he]
          rw [hq] at hlu
          exact ⟨.SetV A' xs, _, hv1, hlu, hsame⟩
      · simp [FunPlain] at hfp
    | _ => simp [isIntSetTy] at hT
  refine ⟨_, _, hGe, hFree, hRr, hGd, fun hne => ?_, List.Forall₂.imp (fun _ _ k hc =>
      hTQ.det hO (q := .has_type _ _ _ _) (k hc)) hvsT0,
    fun bs hb => by rw [hbs0] at hb; cases hb; exact hRa0,
    fun bs hb hwf => ?_, ⟨L, hlinkL, rfl, by
      rw [hLc, hLtys]; exact tysGraph_appGraph htys, fun bs hb => by
      rw [hbs0] at hb; cases hb
      have hTVeq : L0.typedVars R = L.typedVars R := by rcases hLL with rfl | rfl <;> rfl
      rw [hLc, hLtys, hTVeq]; exact hTV0⟩, fun bs hb => ?_, ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).imp fun _ h =>
      h.imp Inox.FMono.ftruth_of_bool fun h => ⟨h.1, by
        simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
        exact hplain.1.2 q hq, h.2⟩⟩, hNestOk⟩
  · -- the refinements of results ask that no function applies function values
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h.2 with ⟨-, ha⟩ | ⟨ha, hr0⟩
    · exact sigsR_app ha
    · exfalso
      rcases hne with hne | hne
      · exact hne hr0
      · exact hne rfl
  · -- the variables of the witnesses that two function values differ are those of definitions that
    -- the check takes, whose arguments are where the functions differ, and whose variable is true
    rw [hbs0] at hb
    cases hb
    have hwL : witsAt R r L = true := by
      simp only [witFlag, Bool.and_eq_true] at hwf
      rcases hLL with rfl | rfl
      · exact hwf.1
      · exact hwf.2
    simp only [witsAt, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hwL
    have hAWnone0 : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          (flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e).subset
            (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    -- the variable of a definition that the check takes is true
    have hdv : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
        witDefOk R L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (queryOf r.tuples (appIds r) r.query) q = true → ∀ d a b ws, witDefParts q = some (d, a, b, ws) →
        lookup_var (env_vars (Env.Env [] bs0)) d = .Ok (.BoolV true) := by
      intro q hq hok d a b ws hp
      obtain ⟨d', a', b', ws', f, f', hp', hf, hf', -, -, -, hvars, -⟩ := witDefOk_spec hok
      rw [hp] at hp'
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
      have hWV := witVal_def (O := O) (bs := bs) hq hok hp hf hf'
      obtain ⟨hpre, hnw, hΓ, -, -⟩ := hvars d List.mem_cons_self
      have hym : d ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
        List.mem_map.mpr ⟨(d, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
      have hl := hl0 d hym
      simp only [gS, queryVal, hpre, hAWnone0 d hnw, hnw, hΓ, WD, hWV.1, Option.getD_some] at hl
      simpa only [env_vars] using hl
    -- the definitions evaluate, so their applications have values
    have hev : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
        witDefOk R L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (queryOf r.tuples (appIds r) r.query) q = true → ∀ d a b ws, witDefParts q = some (d, a, b, ws) →
        ∃ m fa fb vs ra rb, lookup_var (env_vars (Env.Env [] bs0)) a = .Ok fa ∧
          lookup_var (env_vars (Env.Env [] bs0)) b = .Ok fb ∧
          List.Forall₂ (fun w v => lookup_var (env_vars (Env.Env [] bs0)) w = .Ok v) ws vs ∧
          fapply (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m fa vs = .Ok ra ∧
          fapply (appGraph cd O R L (codesT cd) (dataOf r)) O (linkProgram R r L0) m fb vs = .Ok rb := by
      intro q hq hok d a b ws hp
      obtain ⟨d', a', b', ws', f, f', hp', -, -, -, -, -, hvars, -⟩ := witDefOk_spec hok
      rw [hp] at hp'
      simp only [Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
      obtain ⟨n, hn⟩ := hsol0 q hq
      rcases hn with hn | ⟨hfe, -⟩
      · rw [witDefParts_spec hp] at hn
        obtain ⟨-, y, -, hy, -⟩ := feval_equals_inv hn
        obtain ⟨fa, fb, vs, ra, rb, h1, h2, h3, h4, h5⟩ := feval_witNe_inv hy
        exact ⟨n, fa, fb, vs, ra, rb, h1, h2, feval_list_vars_inv h3, h4, h5⟩
      · exfalso
        rw [witDefParts_spec hp] at hfe
        obtain ⟨-, -, hΓ, -, -⟩ := hvars d List.mem_cons_self
        simp [Inox.Bridge.hasFnEq, tyE, hΓ, arrowTyB] at hfe
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun a ha => ?_⟩
    rotate_left 2
    · -- the applications that the constraints of the query need have values, as these hold
      simp only [appOksOf, List.mem_flatMap] at ha
      obtain ⟨q, hq, ha⟩ := ha
      obtain ⟨⟨f, cs⟩, hfc, hp⟩ := List.mem_filterMap.mp ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨T, -, s, -, rfl⟩ := hp
      obtain ⟨n, hn⟩ := hsol0 q hq
      obtain ⟨cf, x, h1, h2⟩ := query_apps (hn.imp id (fun h => h.2)) (f, cs) hfc
      exact ⟨cf, h1, n, x, h2⟩
    · obtain ⟨q, hq, hdq⟩ := hwL.1 w hw
      simp only [witDefinesAt, Bool.and_eq_true] at hdq
      obtain ⟨⟨-, hok⟩, hm⟩ := hdq
      split at hm
      · next d' a' b' ws' hp =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨rfl, rfl⟩, hab⟩ := hm
        obtain ⟨m, fa, fb, vs, ra, rb, h1, h2, h3, h4, h5⟩ := hev q hq hok _ _ _ _ hp
        have h3' := List.forall₂_map_left_iff.mp h3
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fa, fb, vs, _, h1, h2, h3', hdv q hq hok _ _ _ _ hp, fun _ =>
            .inr (.inr ⟨⟨m, ra, h4⟩, ⟨m, rb, h5⟩, rfl⟩)⟩
        · exact ⟨fb, fa, vs, _, h2, h1, h3', hdv q hq hok _ _ _ _ hp, fun _ =>
            .inr (.inr ⟨⟨m, rb, h5⟩, ⟨m, ra, h4⟩, rfl⟩)⟩
      · cases hm
    · obtain ⟨q, hq, hdq⟩ := hwL.2 w hw
      simp only [witDefines, Bool.and_eq_true] at hdq
      obtain ⟨⟨-, hok⟩, hm⟩ := hdq
      split at hm
      · next d' a' b' ws' hp =>
        simp only [beq_iff_eq] at hm
        subst hm
        obtain ⟨φ, -, hφ⟩ := List.mem_filterMap.mp hw
        obtain ⟨ha, hb', -, -⟩ := wit0Of_spec hφ
        have hla := hl0 _ (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup ha, rfl⟩)
        have hlb := hl0 _ (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hb', rfl⟩)
        exact ⟨_, _, _, hla, hlb, hdv q hq hok _ _ _ _ hp, fun _ => rfl⟩
      · cases hm
  rw [hbs0] at hb
  cases hb
  refine ⟨fun y hy M hwf hA i t ht => ?_, hSetOk⟩
  -- the base clauses hold at any value of a skolem, as the link holds at it
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        (flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e).subset
          (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  rw [hLcx] at hy
  simp only [cxVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at hy
  obtain ⟨hyΓ, ⟨⟨⟨hpre, hnw⟩, hyI⟩, hylc⟩, hysd⟩ := hy
  have hsdy : sdElem L bs y = none := by
    unfold sdElem
    rw [List.findSome?_eq_none_iff]
    intro p hp
    have := List.all_eq_true.mp hysd p hp
    simp only [bne_iff_ne, ne_eq] at this
    simp [this]
  have hyI' : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
    revert hyI
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  let sk1 : Id → Int := Function.update (fun _ => 0) y i
  obtain ⟨bs1, hbs1, hl1, hvs1, -, -, hsol1, -, -, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  refine base_true_of_solutionQR hO hty hsrc hplain hGe hFree hvs1 hbs1 hsol1
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same fun s' hs' ws => ?_, fun x T hx w hw => ?_⟩ t ht
  · rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  · have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
    simp only [env_vars] at hw
    rw [hl1 x hxm] at hw
    cases hw
    by_cases hxy : x = y
    · subst hxy
      rw [hyI'] at hx
      cases hx
      have hg1 : gS sk1 x = .IntV i := by
        simp only [gS, queryVal, sk1, hpre, hAWnone x hnw, hnw, hyI', hylc, hsdy,
          Option.getD_none, Function.update_self]
      rw [hg1]
      exact Inox.Fresh.eval_setConst_self M _
    · rw [eval_uconst_setConst M _ (fun ⟨h1, _⟩ => hxy (nm_inj h1))]
      have hg1 : gS sk1 x = gS (fun _ => 0) x := by
        simp only [gS, queryVal, sk1, Function.update_of_ne hxy]
      rw [hg1]
      exact hA.2.1 x T hx _ (by simpa only [env_vars] using hl0 x hxm)

/-- Companion to `input_link_model_base` that additionally relates every linked nested integer-set
variable (`isIntSetTy T = true`) in `R.vars` and `varsOf ... r.query` via `SameSetV`. -/
theorem input_link_model_base_nest {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' ∧
      (∀ bsIn bsOut,
        bind_all (R.vars.map Prod.fst) vs = .Ok bsIn →
        bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bsOut →
        ∀ x q T, (x, q) ∈ L0.ρ → L0.pre q = some x →
          R.vars.lookup x = some T →
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some T →
          isIntSetTy T = true →
          ∃ v v', lookup_var bsIn x = .Ok v ∧ lookup_var bsOut q = .Ok v' ∧ SameSetV v v') := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hL, hSS, hS, hNest⟩ :=
    input_link_model_base_nest_core hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact ⟨G, vs', ⟨hG, hU, hRr, hGd, hNA,
    fun ht => hT.imp fun _ _ k => k (.inl (List.isEmpty_iff.mp ht)),
    hRa, hWv, hL, hSS, hS⟩, hNest⟩

/-- Companion to `input_link_model_base_nest` yielding `LinkModelBaseTyped` (`NonFunTyped`
unconditionally, with no `L0.fnT.isEmpty` gate). -/
theorem input_link_model_base_nest_typed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelBaseTyped O R r L0 G vs' ∧
      (∀ bsIn bsOut,
        bind_all (R.vars.map Prod.fst) vs = .Ok bsIn →
        bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bsOut →
        ∀ x q T, (x, q) ∈ L0.ρ → L0.pre q = some x →
          R.vars.lookup x = some T →
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some T →
          isIntSetTy T = true →
          ∃ v v', lookup_var bsIn x = .Ok v ∧ lookup_var bsOut q = .Ok v' ∧ SameSetV v v') := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hL, hSS, hS, hNest⟩ :=
    input_link_model_base_nest_core hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact ⟨G, vs', ⟨hG, hU, hRr, hGd, hNA,
    hT.imp fun _ _ k hnf => k (.inr hnf),
    hRa, hWv, hL, hSS, hS⟩, hNest⟩

/-- The input half without trusting the facts: a solution of the input gives a base model of
the query (`LinkModelBase`) where the link check holds. -/
theorem input_link_model_base {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' :=
  fun vs hsol =>
    let ⟨G, vs', hbase, _⟩ := input_link_model_base_nest hO hEC hRsp hty hsrc hplain hlink htyped
      hft hfnT hinst hit hTW hTQ vs hsol
    ⟨G, vs', hbase⟩

/-- `input_link_model_base`, yielding `LinkModelBaseTyped` (`NonFunTyped`, no `L0.fnT.isEmpty` gate). -/
theorem input_link_model_base_typed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelBaseTyped O R r L0 G vs' :=
  fun vs hsol =>
    let ⟨G, vs', hbase, _⟩ := input_link_model_base_nest_typed hO hEC hRsp hty hsrc hplain hlink htyped
      hft hfnT hinst hit hTW hTQ vs hsol
    ⟨G, vs', hbase⟩

/-- The input half: a solution of the input gives a model of the query (`LinkModel`), where the
link check holds, and the facts that the check doesn't cover are trusted (`InputTrusted`). -/
theorem input_link_model {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelWith O R r L0 X G vs' := by
  intro vs hsol
  obtain ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, ⟨L, hlinkL, rfl, hTysG, hTVs⟩, hSS, hS⟩ :=
    input_link_model_base hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv,
    fun bs hbs M hM c hc => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1 c (hX hc),
    fun bs hbs => htrustF L hlinkL bs (hSS bs hbs).1 (hSS bs hbs).2, hS⟩

/-- `input_link_model`, yielding `LinkModelTyped` under `InputTrustedTyped` (no `L0.fnT.isEmpty` gate). -/
theorem input_link_model_typed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedTypedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelTypedWith O R r L0 X G vs' := by
  intro vs hsol
  obtain ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, ⟨L, hlinkL, rfl, hTysG, hTVs⟩, hSS, hS⟩ :=
    input_link_model_base_typed hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv,
    fun bs hbs M hM c hc => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1 c (hX hc),
    fun bs hbs => htrustF L hlinkL bs (hSS bs hbs).1 (hSS bs hbs).2, hS⟩

/-- Where the query is the lowering of the input (`lowerCheck`), the link check holds: the
conjunct that `lowerOk` accepts is one of the ways of `qArms`. -/
theorem lowerCheck_linkCheck {R : InputRead} {r : TermSteps} {L : Link} :
    lowerCheck R r L = true → linkCheck R r L = true := by
  unfold lowerCheck linkCheck linkCheckAt
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  have hq : ∀ L' : Link, ∀ q, lowerLit R r L' q = true → qArms R r L' q = true := by
    intro L' q h
    unfold lowerLit at h
    unfold qArms
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl (.inl (.inl (.inl (.inl h))))
    · exact .inl (.inl (.inl (.inl (.inr h))))
  rintro (h | ⟨hn, h⟩)
  · exact .inl (linkCheckWith_mono (hq _) h)
  · exact .inr ⟨hn, linkCheckWith_mono (hq _) h⟩

/-- The input half, where the query is the lowering of the input: a solution of the input gives
a model of the query (`LinkModel`). The query is the conjunct `lowerC` of the constraints, under
the typings, with nothing searched (`lowerCheck`); the rest of the check names the functions and
the variables of the query. -/
theorem lower_solution {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (htrustF : InputTrusted O R r L0)
    (hlow : lowerCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModel O R r L0 G vs' :=
  input_link_model hO hEC hRsp hty hsrc hplain htrustF (List.Subset.refl _) (lowerCheck_linkCheck hlow) htyped hft hfnT
    hinst hit hTW hTQ

/-- `lower_solution`, yielding `LinkModelTyped` under `InputTrustedTyped` (no `L0.fnT.isEmpty` gate). -/
theorem lower_solution_typed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (htrustF : InputTrustedTyped O R r L0)
    (hlow : lowerCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, InputSolution O R vs → ∃ G vs', LinkModelTyped O R r L0 G vs' :=
  input_link_model_typed hO hEC hRsp hty hsrc hplain htrustF (List.Subset.refl _) (lowerCheck_linkCheck hlow) htyped hft hfnT
    hinst hit hTW hTQ

/-- `no_input_solution_at`, where the facts that the check doesn't cover are trusted
(`InputTrusted`): the input half (`input_link_model`) composed with the script half
(`no_solutionQ_of_reachedTrAt`). -/
theorem no_input_solution_atTr {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hgL : ∀ g ∈ r.guards, g ∈ L0.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hXs, hF, hS⟩ :=
    input_link_model hO hEC hRsp hty hsrc hplain htrustF hX hlink
      htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact no_solutionQ_of_reachedTrAtL_nfX (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := L0.fnT.isEmpty) (Ra := appRefsOf R r L0) (Ls := []) (Lc := []) (wit := witFlag R r L0)
    (X := X) sound hO
    hTQ hty hAccept hr hcheck htrust hsrc hapart (by simp [propsOk, hplain]) hG hU hRr hNA
    (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWv hXs hF hS

/-- `no_input_solution_atTr`, without the `L0.fnT.isEmpty` gate: composes `input_link_model_typed`
with `no_solutionQ_of_reachedTrAt_nf` at `typed := true`. -/
theorem no_input_solution_atTr_typed {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedTypedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hgL : ∀ g ∈ r.guards, g ∈ L0.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hXs, hF, hS⟩ :=
    input_link_model_typed hO hEC hRsp hty hsrc hplain htrustF hX hlink
      htyped hft hfnT hinst hit hTW hTQ vs hsol
  exact no_solutionQ_of_reachedTrAtL_nfX (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := true) (Ra := appRefsOf R r L0) (Ls := []) (Lc := []) (wit := witFlag R r L0)
    (X := X) sound hO
    hTQ hty hAccept hr hcheck htrust hsrc hapart (by simp [propsOk, hplain]) hG hU hRr hNA
    (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun _ => hT) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWv hXs hF hS

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.targs]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem falseQ_interps (S : LSig) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    falseQ S { R with interps := is } L D Sq Γt cg ω = falseQ S R L D Sq Γt cg ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Γ X e b'
    have hk : fkQ { R with interps := is } L D Sq Γt Γ X = fkQ R L D Sq Γt Γ X := rfl
    simp only [falseQ, ih, hk]
theorem app_interps (r : TermSteps) (L : Link) (x g : Id) :
    appCheckL { R with interps := is } r L x g = appCheckL R r L x g := rfl
theorem unints_interps (r : TermSteps) (L : Link) :
    unintsCheck { R with interps := is } r L = unintsCheck R r L := rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem invLowFn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFn { R with interps := is } r L = invLowFn R r L := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem typedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) (Γs : List (Id × Ty)) :
    typedAsm { R with interps := is } L Γs = typedAsm R L Γs := by
  funext a
  unfold typedAsm fnTypedAsm fieldTypingOk refTypingOk plainOk InputRead.sorted setTypingAsm refTypingAt
  rfl

theorem typedAsmsOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γs : List (Id × Ty)) (ok : Expr → Bool) (n : Nat) :
    typedAsmsOk { R with interps := is } L Γs ok n = typedAsmsOk R L Γs ok n := by
  induction n with
  | zero => funext q; rfl
  | succ n ih =>
    funext q
    cases q <;> simp only [typedAsmsOk, typedAsm_interps, ih]

theorem lowerOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOk { R with interps := is } L M = lowerOk R L M := rfl

theorem lowerOkW_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOkW { R with interps := is } L M = lowerOkW R L M := rfl

theorem lowM_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lowM { R with interps := is } r L = lowM R r L := rfl

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith qArms
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps,
    fb_interps, final_interps, typings_interps, exs_interps, falseQ_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps, typedAsmsOk_interps, lowerOk_interps, lowerOkW_interps,
    lowM_interps]
  rfl

theorem witFlag_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFlag { R with interps := is } r L = witFlag R r L := by
  simp only [witFlag, withRefs_interps]
  rfl

theorem fnTCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    fnTCheck { R with interps := is } r L = fnTCheck R r L := rfl

/-- `no_input_solution`, of an input with any interpretations of its uninterpreted functions. -/
theorem no_input_solution_at {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty
      (appRefsOf R r L0) [] [] (witFlag R r L0) = true) (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, ¬ InputSolution O R vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_input_solution_atTr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc hreached.1.1 hplain
    (X := []) (fun _ _ _ _ _ => factsHoldExcept_of_all (Inox.Rules.all_coveredMix hreached.2)) (List.nil_subset _)
    hlink htyped hft hfnT hinst hit hTW hTQ
    (guards_sub_steps hr _)

/-- `no_input_solution_at`, without the `L0.fnT.isEmpty` gate (`reachedCheckU ... true ...`). -/
theorem no_input_solution_at_typed {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) true
      (appRefsOf R r L0) [] [] (witFlag R r L0) = true) (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, ¬ InputSolution O R vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_input_solution_atTr_typed sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc hreached.1.1 hplain
    (X := []) (fun _ _ _ _ _ => factsHoldExcept_of_all (Inox.Rules.all_coveredMix hreached.2)) (List.nil_subset _)
    hlink htyped hft hfnT hinst hit hTW hTQ
    (guards_sub_steps hr _)

/-- The input has no solution: where the theorem of `no_solution_of_reachedR` holds of a
certificate, with the refinements of the fields of the input, and its input is lowered to the
program and the query that Logos reads from it (`linkCheck`), no values of the variables of the
input, of their types, make all its constraints evaluate to `true` in its program, whatever
the interpretations of its uninterpreted functions. -/
theorem no_input_solution {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
      [] [] (witFlag { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) [] []
        (witFlag R r L) := by
    rw [refs_interps, witFlag_interps]
    rfl
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc (R := { R with interps := is })
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e4]; exact htyped)
    (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) hinst hit hTW (by rw [lp_interps]; exact hTQ)

/-- `no_input_solution`, without the `L.fnT.isEmpty` gate (`reachedCheckU ... true ...`). -/
theorem no_input_solution_typed {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) true
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) true (appRefsOf { R with interps := is } r L)
      [] [] (witFlag { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) true (appRefsOf R r L) [] []
        (witFlag R r L) := by
    rw [refs_interps, witFlag_interps]
    rfl
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_at_typed sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc (R := { R with interps := is })
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e4]; exact htyped)
    (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) hinst hit hTW (by rw [lp_interps]; exact hTQ)

/-- `no_input_solution`, where the facts that the check doesn't cover are trusted, whatever the
interpretations of the uninterpreted functions (`InputTrusted`). -/
theorem no_input_solution_tr {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      InputTrusted O { R with interps := is } r L →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW htrustF
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_atTr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc
    (R := { R with interps := is }) hapart hplain htrustF (List.Subset.refl _) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) hinst hit hTW (by rw [lp_interps]; exact hTQ) hgL

/-- `no_input_solution_tr`, without the `L.fnT.isEmpty` gate (`InputTrustedTyped`). -/
theorem no_input_solution_tr_typed {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      InputTrustedTyped O { R with interps := is } r L →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW htrustF
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_atTr_typed sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc
    (R := { R with interps := is }) hapart hplain htrustF (List.Subset.refl _) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) hinst hit hTW (by rw [lp_interps]; exact hTQ)
    (guards_sub_steps hr _)

end Inox.Joined
