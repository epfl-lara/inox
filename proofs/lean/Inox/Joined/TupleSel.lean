/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PiDepSound

namespace Inox.Joined

/-!
# Selections of the components of tuples in refinements

A refinement of a dependent type of function values may select the components of a parameter
that is a tuple, `(_ tuple.select i) p`. `rwT` puts variables in place of these selections, one
for each component (`selNm`), so that the predicate is of integer variables: the evaluation of
the predicate in an environment where the tuple has its value is that of the rewritten predicate
in an environment where the variables of the components have theirs (`eval_rwT`).
-/

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge
open Inox.Simplified (OfTy OfTys)

/-- The name of the variable of the component `i` (from 1) of the tuple parameter `z`. -/
def selNm (z : Id) (i : Nat) : Id := "$" ++ z ++ "." ++ toString i

mutual
/-- The predicate `e` where the selections of the components of the tuple variables `zs`, of
their numbers of components, are the variables of their components (`selNm`); none where `e`
mentions a variable of `zs` other than in such a selection, or a variable of `sn`. -/
def rwT (zs : List (Id × Nat)) (sn : List Id) : Expr → Option Expr
  | .TupleSelect (.Variable z) i => match zs.lookup z with
    | some k => if decide (1 ≤ i) && decide (i ≤ k) then some (.Variable (selNm z i.toNat))
      else none
    | none => none
  | .Variable x =>
    if (zs.lookup x).isSome || decide (x ∈ sn) then none else some (.Variable x)
  | .IntegerLiteral i => some (.IntegerLiteral i)
  | .BooleanLiteral b => some (.BooleanLiteral b)
  | .LessThan a b => return .LessThan (← rwT zs sn a) (← rwT zs sn b)
  | .GreaterThan a b => return .GreaterThan (← rwT zs sn a) (← rwT zs sn b)
  | .LessEquals a b => return .LessEquals (← rwT zs sn a) (← rwT zs sn b)
  | .GreaterEquals a b => return .GreaterEquals (← rwT zs sn a) (← rwT zs sn b)
  | .Not a => return .Not (← rwT zs sn a)
  | .And es => return .And (← rwTs zs sn es)
  | .FunctionInvocation f tps args => return .FunctionInvocation f tps (← rwTs zs sn args)
  | _ => none

/-- `rwT` of each predicate. -/
def rwTs (zs : List (Id × Nat)) (sn : List Id) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => return (← rwT zs sn e) :: (← rwTs zs sn es)
end

/-- The components of the tuple parameters `zs`, of their numbers of components, as
`AppRef.sels` names them. -/
def selsOf (zs : List (Id × Nat)) : List (Id × Id × Nat) :=
  zs.flatMap fun (z, k) => (List.range k).map fun j => (selNm z (j + 1), z, j)

mutual
/-- `pShape`, and conjunctions of such predicates. -/
def pShapeA : Expr → Bool
  | .And es => pShapeAs es
  | e => pShape e

/-- `pShapeA` of each predicate. -/
def pShapeAs : List Expr → Bool
  | [] => true
  | e :: es => pShapeA e && pShapeAs es
end

mutual
/-- The variables of a predicate of `pShapeA`. -/
def pVarsA : Expr → List Id
  | .And es => pVarsAs es
  | e => pVars e

/-- The variables of predicates of `pShapeA`. -/
def pVarsAs : List Expr → List Id
  | [] => []
  | e :: es => pVarsA e ++ pVarsAs es
end

/-- The value that `selValsA` gives a component of `sels`, whose names are distinct. -/
theorem lookup_selVals {ρx : List (Id × Value)} : ∀ {sels : List (Id × Id × Nat)},
    (sels.map (·.1)).Nodup → ∀ {n x : Id} {j : Nat}, (n, x, j) ∈ sels →
      (selValsA sels ρx).lookup n = (selV1 ρx (n, x, j)).map (·.2)
  | [], _, _, _, _, h => by cases h
  | e :: sels, hnd, n, x, j, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hVk : ∀ a p, selV1 ρx a = some p → p.1 = a.1 := by
      intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
    unfold selValsA
    rcases List.mem_cons.mp h with rfl | h'
    · rw [List.filterMap_cons]
      cases hf : selV1 ρx (n, x, j) with
      | none => exact lookup_filterMap_none hVk hnd.1
      | some p =>
        obtain ⟨pn, pw⟩ := p
        have := (selV1_spec hf).1
        simp only at this
        subst this
        simp
    · have hne : n ≠ e.1 := by
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨_, h', rfl⟩)
      rw [lookup_filterMap_cons_ne (fun p hp => hVk _ p hp) hne]
      exact lookup_selVals hnd.2 h'

/-- A variable that `selValsA` gives a value is a component of `sels`, and the value is that of
the component. -/
theorem selVals_some {ρx : List (Id × Value)} {sels : List (Id × Id × Nat)} {n : Id}
    {w : Value} (h : (selValsA sels ρx).lookup n = some w) :
    ∃ x j, (n, x, j) ∈ sels ∧ ∃ ws, ρx.lookup x = some (.TupleV ws) ∧ ws[j]? = some w := by
  have hm := lookup_mem' h
  simp only [selValsA, List.mem_filterMap] at hm
  obtain ⟨⟨n1, x1, j1⟩, hm1, he⟩ := hm
  obtain ⟨h1, ws, hx, hw⟩ := selV1_spec he
  simp only at h1 hw
  subst h1
  exact ⟨x1, j1, hm1, ws, hx, hw⟩

theorem mem_selsOf {a : Id} {k : Nat} {n x : Id} {j : Nat} :
    (n, x, j) ∈ selsOf [(a, k)] ↔ x = a ∧ j < k ∧ n = selNm a (j + 1) := by
  simp only [selsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj, rfl, rfl, rfl⟩; exact ⟨rfl, hj, rfl⟩
  · rintro ⟨rfl, hj, rfl⟩; exact ⟨j, hj, rfl, rfl, rfl⟩

/-- The component `i` (from 1) of a list. -/
theorem nth_some : ∀ (ws : List Value) (i : Int), 1 ≤ i → i ≤ ws.length →
    ∃ w, ws[(i - 1).toNat]? = some w ∧ nth ws i = .Ok w
  | [], i, h1, h2 => by simp at h2; omega
  | w :: ws, i, h1, h2 => by
    by_cases hi : i = 1
    · subst hi; exact ⟨w, by simp, by simp [nth]⟩
    · obtain ⟨w', hw', hn⟩ := nth_some ws (i - 1) (by omega) (by simp at h2; omega)
      refine ⟨w', ?_, ?_⟩
      · have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
        rw [this]; simpa using hw'
      · rw [nth]; simp only [hi, ↓reduceDIte]; exact hn

section
variable {O : Oracle} {P : Program} {fuel : Int} {zs : List (Id × Nat)} {sn : List Id}
  {env1 env2 : Env}

mutual
/-- The evaluation of a predicate of `rwT` where the variables of the components have the values
of the components of the tuples, and the other variables those that they have. -/
theorem eval_rwT (ht : env_types env2 = env_types env1)
    (hag : ∀ x, x ∉ sn → lookup_var (env_vars env2) x = lookup_var (env_vars env1) x)
    (hz : ∀ z k, zs.lookup z = some k → ∃ ws, lookup_var (env_vars env1) z = .Ok (.TupleV ws) ∧
      ∀ i : Int, 1 ≤ i → i ≤ k → lookup_var (env_vars env2) (selNm z i.toNat) = nth ws i) :
    ∀ (e e' : Expr), rwT zs sn e = some e' → eval O P true fuel env2 e' = eval O P true fuel env1 e
  | e, e', h => by
    cases e with
    | TupleSelect t i =>
      cases t with
      | Variable z =>
        simp only [rwT] at h
        split at h
        · next k hk =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            cases h
            obtain ⟨ws, hw, hs⟩ := hz z k hk
            simp only [eval, hw]
            exact hs i hc.1 hc.2
          · cases h
        · cases h
      | _ => simp [rwT] at h
    | Variable x =>
      simp only [rwT] at h
      split at h
      · cases h
      · next hc =>
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        simp only [eval]
        exact hag x hc.2
    | IntegerLiteral _ => simp only [rwT, Option.some.injEq] at h; subst h; simp [eval]
    | BooleanLiteral _ => simp only [rwT, Option.some.injEq] at h; subst h; simp [eval]
    | LessThan a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | GreaterThan a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | LessEquals a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | GreaterEquals a b =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      simp only [eval, eval_rwT ht hag hz a a' ha, eval_rwT ht hag hz b b' hb]
    | Not a =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [eval, eval_bool, eval_rwT ht hag hz a a' ha]
    | And es =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨es', hes, rfl⟩ := h
      simp only [eval]
      exact (evals_rwT ht hag hz es es' hes).2
    | FunctionInvocation f tps args =>
      simp only [rwT, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨args', ha, rfl⟩ := h
      simp only [eval, (evals_rwT ht hag hz args args' ha).1, ht]
    | _ => simp [rwT] at h

/-- `eval_rwT` of each predicate, of their list and of their conjunction. -/
theorem evals_rwT (ht : env_types env2 = env_types env1)
    (hag : ∀ x, x ∉ sn → lookup_var (env_vars env2) x = lookup_var (env_vars env1) x)
    (hz : ∀ z k, zs.lookup z = some k → ∃ ws, lookup_var (env_vars env1) z = .Ok (.TupleV ws) ∧
      ∀ i : Int, 1 ≤ i → i ≤ k → lookup_var (env_vars env2) (selNm z i.toNat) = nth ws i) :
    ∀ (es es' : List Expr), rwTs zs sn es = some es' →
      eval_list O P true fuel env2 es' = eval_list O P true fuel env1 es ∧
      eval_and O P true fuel env2 es' = eval_and O P true fuel env1 es
  | [], es', h => by
    simp only [rwTs, Option.some.injEq] at h
    subst h
    simp [eval_list, eval_and]
  | e :: es, es', h => by
    simp only [rwTs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have h1 := eval_rwT ht hag hz e e' he
    have h2 := evals_rwT ht hag hz es es'' hes
    refine ⟨?_, ?_⟩
    · rw [eval_list, eval_list, h1, h2.1]
    · rw [eval_and, eval_and, eval_bool, eval_bool, h1, h2.2]
end

end

/-- The integers and the tuples of integers. -/
def isIntTup : Ty → Bool
  | .IntegerType => true
  | .TupleType Ts => Ts.all (· matches .IntegerType)
  | _ => false

/-- The number of components of a tuple type of integers. -/
def tupLen : Ty → Option Nat
  | .TupleType Ts => if Ts.all (· matches .IntegerType) then some Ts.length else none
  | _ => none

/-- The parameters of `ps` that are tuples of integers, of their numbers of components. -/
def tupsOf (ps : List Param) : List (Id × Nat) :=
  ps.filterMap fun
    | .Param x T => (tupLen (baseTy T)).map (x, ·)

/-- The parameters of `ps` that are integers. -/
def intsP (ps : List Param) : List Id :=
  ps.filterMap intP1
where intP1 : Param → Option Id
  | .Param x T => if baseTy T matches .IntegerType then some x else none

theorem mem_intsP {ps : List Param} {x : Id} :
    x ∈ intsP ps ↔ ∃ T, Param.Param x T ∈ ps ∧ baseTy T = .IntegerType := by
  simp only [intsP, List.mem_filterMap]
  constructor
  · rintro ⟨⟨z, T⟩, hm, h⟩
    simp only [intsP.intP1] at h
    split at h
    · next hb =>
      cases h
      exact ⟨T, hm, by revert hb; cases baseTy T <;> simp⟩
    · cases h
  · rintro ⟨T, hm, hb⟩
    exact ⟨_, hm, by simp [intsP.intP1, hb]⟩

/-- The types of the parameters of `piNamesT` whose values have no function values in them, and
that Inox types as `OfTy` does: the integers and tuples of integers, and the integers, the
Booleans, the type parameters, the datatypes of `fieldPlain`, and tuples of these, where the
constructors are of `ctorsPlain`. -/
def argOk0 (ss : List ADTSort) (T : Ty) : Bool :=
  fieldPlain ss T || T matches .TypeParameter _

def argOk (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  isIntTup T || ctorsPlain cs ss && (argOk0 ss T || match T with
    | .TupleType Ts => Ts.all (argOk0 ss)
    | _ => false)

/-- `piNamesD` of the parameters of `ok0`: the parameters are of `ok0`, or refinements of such
types, whose predicates, of them and the parameters before them, `ok` accepts. -/
def piNamesT (ok0 : Ty → Bool) (ok : List Id → Expr → Bool) (pre : List Id) :
    List Param → Option (List (Id × Expr × List Id))
  | [] => some []
  | .Param z T :: ps =>
    if ok0 T then piNamesT ok0 ok (z :: pre) ps else
    match T with
    | .RefinementType x' B q =>
      if z == x' && ok0 B && ok (z :: pre) q then
        (piNamesT ok0 ok (z :: pre) ps).map ((z, q, z :: pre) :: ·)
      else none
    | _ => none

theorem argTyOk0_of {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hc : ctorsPlain cs ss = true) (h : argOk0 ss T = true) : argTyOk0 cs ss T = true := by
  simp only [argOk0, Bool.or_eq_true] at h
  rcases h with h | h
  · cases T <;> simp_all [fieldPlain, argTyOk0]
    next s args => cases args <;> simp_all [argTyOk0]
  · cases T <;> simp_all [argTyOk0]

theorem argTyOk_of {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : argOk cs ss T = true) :
    argTyOk cs ss T = true := by
  simp only [argOk, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hc, h | h⟩
  · cases T <;> simp [isIntTup] at h
    · rfl
    · next Ts =>
      simp only [argTyOk, List.all_eq_true]
      intro U hU
      have := h U hU
      revert this; cases U <;> simp [argTyOk0]
  · have := argTyOk0_of hc h
    cases T <;> first | exact this | (simp [argOk0, fieldPlain] at h)
  · cases T <;> simp at h
    next Ts =>
    simp only [argTyOk, List.all_eq_true]
    exact fun U hU => argTyOk0_of hc (h U hU)

theorem argOk_base {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : argOk cs ss T = true) :
    baseTy T = T := by
  cases T <;> simp_all [argOk, isIntTup, argOk0, fieldPlain, baseTy]

/-- The base types of the parameters of `piNamesT` are of `ok0`, where `ok0` accepts only types
that are their own base types. -/
theorem piNamesT_base {ok0 : Ty → Bool} (hb : ∀ T, ok0 T = true → baseTy T = T)
    {ok : List Id → Expr → Bool} : ∀ {pre : List Id} {ps : List Param}
    {d : List (Id × Expr × List Id)}, piNamesT ok0 ok pre ps = some d →
      ∀ T ∈ param_types ps, ok0 (baseTy T) = true
  | _, [], _, _ => fun _ h => by simp [param_types] at h
  | pre, .Param z T :: ps, d, h => by
    unfold piNamesT at h
    intro U hU
    simp only [param_types, List.mem_cons] at hU
    split at h
    · next hT =>
      rcases hU with rfl | hU
      · rw [hb U hT]; exact hT
      · exact piNamesT_base hb h U hU
    · split at h
      · next x' B q =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨-, hB⟩, -⟩ := hc
          rcases hU with rfl | hU
          · simp only [baseTy]; rw [hb _ hB]; exact hB
          · obtain ⟨d', hd', -⟩ := Option.map_eq_some_iff.mp h
            exact piNamesT_base hb hd' U hU
        · cases h
      · cases h

/-- The variables of `ys` that are integer parameters of `ps`. -/
def intsOf (ps : List Param) (ys : List Id) : List Id :=
  ys.filter fun y => decide (y ∈ intsP ps)

/-- The tuples of `zs` that `ys` names. -/
def zsIn (zs : List (Id × Nat)) (ys : List Id) : List (Id × Nat) :=
  zs.filter fun zk => decide (zk.1 ∈ ys)

theorem tupsOf_mem_ids : ∀ {ps : List Param} {x : Id} {k : Nat}, (x, k) ∈ tupsOf ps →
    x ∈ param_ids ps
  | [], _, _, h => by simp [tupsOf] at h
  | .Param z T :: ps, x, k, h => by
    simp only [tupsOf, List.filterMap_cons] at h
    simp only [param_ids, List.mem_cons]
    cases ht : tupLen (baseTy T) with
    | none =>
      simp only [ht, Option.map_none] at h
      exact .inr (tupsOf_mem_ids h)
    | some k' =>
      simp only [ht, Option.map_some, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩ | h
      · exact .inl rfl
      · exact .inr (tupsOf_mem_ids h)

theorem tupsOf_lookup : ∀ {ps : List Param} {x : Id} {k : Nat}, (param_ids ps).Nodup →
    (x, k) ∈ tupsOf ps → (tupsOf ps).lookup x = some k
  | [], _, _, _, h => by simp [tupsOf] at h
  | .Param z T :: ps, x, k, hnd, h => by
    simp only [param_ids, List.nodup_cons] at hnd
    simp only [tupsOf, List.filterMap_cons] at h ⊢
    cases ht : tupLen (baseTy T) with
    | none =>
      simp only [ht, Option.map_none] at h ⊢
      exact tupsOf_lookup hnd.2 h
    | some k' =>
      simp only [ht, Option.map_some, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · simp
      · have hxz : x ≠ z := fun he => hnd.1 (he ▸ tupsOf_mem_ids h)
        simp only [List.lookup_cons, show (x == z) = false from by simpa using hxz]
        exact tupsOf_lookup hnd.2 h

theorem lookup_zip_some : ∀ {xs : List Id} {as : List Value} {x : Id}, as.length = xs.length →
    x ∈ xs → ∃ w, (xs.zip as).lookup x = some w
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: xs, a :: as, x, hl, hx => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; exact ⟨a, by simp⟩
    · simp only [show (x == y) = false from by simpa using hxy]
      exact lookup_zip_some (by simpa using hl) ((List.mem_cons.mp hx).resolve_left hxy)


theorem mem_selsOf' {zs : List (Id × Nat)} {n x : Id} {j : Nat} :
    (n, x, j) ∈ selsOf zs ↔ ∃ k, (x, k) ∈ zs ∧ j < k ∧ n = selNm x (j + 1) := by
  simp only [selsOf, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', k⟩, hm, j', hj, rfl, rfl, rfl⟩; exact ⟨k, hm, hj, rfl⟩
  · rintro ⟨k, hm, hj, rfl⟩; exact ⟨(x, k), hm, j, hj, rfl, rfl, rfl⟩

theorem intsP_mem_ids {ps : List Param} {x : Id} (h : x ∈ intsP ps) : x ∈ param_ids ps := by
  obtain ⟨T, hm, -⟩ := mem_intsP.mp h
  exact Inox.Simplified.param_ids_mem hm

theorem ofTys_ints {cs : List Constructor} {ss : List ADTSort} :
    ∀ {fs : List Param} {ws : List Value}, OfTys cs ss fs ws →
      (∀ f T, Param.Param f T ∈ fs → T = .IntegerType) →
      ws.length = fs.length ∧ ∀ u ∈ ws, ∃ i, u = .IntV i
  | _, _, .nil, _ => ⟨rfl, fun _ h => by cases h⟩
  | .Param f T :: _, _, .cons h hr, hT => by
    obtain ⟨h1, h2⟩ := ofTys_ints hr (fun f' T' h' => hT f' T' (List.mem_cons_of_mem _ h'))
    rw [hT f T List.mem_cons_self] at h
    cases h with
    | int i =>
    refine ⟨by simp [h1], fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨i, rfl⟩
    · exact h2 u hu

/-- The arguments of the parameters: integers where `intsP` names the parameter, and tuples of
as many integers as `tupsOf` says where it names it. -/
theorem args_shapeO {cs : List Constructor} {ss : List ADTSort} : ∀ {ps : List Param}
    {as : List Value}, List.Forall₂ (fun x T => OfTy cs ss T x) as ((param_types ps).map baseTy) →
    (param_ids ps).Nodup →
    ∀ x w, ((param_ids ps).zip as).lookup x = some w →
      (x ∈ intsP ps → ∃ i, w = .IntV i) ∧
      (∀ k, (tupsOf ps).lookup x = some k →
        ∃ ws, w = .TupleV ws ∧ ws.length = k ∧ ∀ u ∈ ws, ∃ i, u = .IntV i)
  | [], _, _, _, x, w, h => by simp [param_ids] at h
  | .Param z T :: ps, a :: as, .cons ha hs, hnd, x, w, h => by
    simp only [param_ids, List.nodup_cons] at hnd
    by_cases hxz : x = z
    · subst hxz
      simp only [param_ids, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at h
      subst h
      have hnone : (tupsOf ps).lookup x = none := by
        cases hl : (tupsOf ps).lookup x with
        | none => rfl
        | some k => exact absurd (tupsOf_mem_ids (lookup_mem' hl)) hnd.1
      have hni : x ∉ intsP ps := fun hm => hnd.1 (intsP_mem_ids hm)
      generalize hB : baseTy T = B at ha
      have hself : (tupsOf (.Param x T :: ps)).lookup x = tupLen B := by
        simp only [tupsOf, List.filterMap_cons, hB]
        cases tupLen B <;> simp only [Option.map_some, Option.map_none, List.lookup_cons,
          beq_self_eq_true] <;> exact hnone
      have hint : x ∈ intsP (.Param x T :: ps) → B = .IntegerType := by
        intro hm
        obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he; rw [← hB]; exact hb'
        · exact absurd (Inox.Simplified.param_ids_mem hm') hnd.1
      rw [hself]
      refine ⟨fun hm => ?_, fun k hk => ?_⟩
      · rw [hint hm] at ha
        cases ha with
        | int i => exact ⟨i, rfl⟩
      · cases B <;> simp only [tupLen, reduceCtorEq] at hk
        next Ts =>
        split at hk
        · next hTs =>
          simp only [Option.some.injEq] at hk
          subst hk
          cases ha with
          | tuple hv =>
          obtain ⟨h1, h2⟩ := ofTys_ints hv fun f U hm => by
            obtain ⟨U1, hU1, he⟩ := List.mem_map.mp hm
            simp only [Param.Param.injEq] at he
            obtain ⟨-, rfl⟩ := he
            have := List.all_eq_true.mp hTs U1 hU1
            revert this; cases U1 <;> simp
          exact ⟨_, rfl, by simpa using h1, h2⟩
        · cases hk
    · simp only [param_ids, List.zip_cons_cons, List.lookup_cons,
        show (x == z) = false from by simpa using hxz] at h
      have hskip : (tupsOf (.Param z T :: ps)).lookup x = (tupsOf ps).lookup x := by
        simp only [tupsOf, List.filterMap_cons]
        cases tupLen (baseTy T) <;> simp only [Option.map_some, Option.map_none, List.lookup_cons,
          show (x == z) = false from by simpa using hxz] <;> rfl
      have hiskip : x ∈ intsP (.Param z T :: ps) → x ∈ intsP ps := by
        intro hm
        obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he; exact absurd rfl hxz
        · exact mem_intsP.mpr ⟨T', hm', hb'⟩
      rw [hskip]
      obtain ⟨h1, h2⟩ := args_shapeO hs hnd.2 x w h
      exact ⟨fun hm => h1 (hiskip hm), h2⟩

/-- The arguments of the tuple parameters are tuples of as many integers as `tupsOf` says. -/
theorem tup_args {cs : List Constructor} {ss : List ADTSort} {ps : List Param} {as : List Value}
    (has : List.Forall₂ (fun x T => OfTy cs ss T x) as ((param_types ps).map baseTy))
    (hnd : (param_ids ps).Nodup) :
    ∀ z k, (tupsOf ps).lookup z = some k → ∃ ws,
      ((param_ids ps).zip as).lookup z = some (.TupleV ws) ∧ ws.length = k ∧
        ∀ u ∈ ws, ∃ i, u = .IntV i := by
  intro z k hk
  have hl : as.length = (param_ids ps).length := by
    rw [has.length_eq, List.length_map, param_types_len, Inox.Simplified.param_ids_length]
  obtain ⟨w, hw⟩ := lookup_zip_some hl (tupsOf_mem_ids (lookup_mem' hk))
  obtain ⟨ws, rfl, h1, h2⟩ := (args_shapeO has hnd z w hw).2 k hk
  exact ⟨ws, hw, h1, h2⟩

section
variable {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
include hO hTW


/-- `piNamesD_spec` of `piNamesT`: the predicates that `ok` accepts, of the parameters before
them, and the parameters have their types where the predicates hold. -/
theorem piNamesT_spec {ok0 : Ty → Bool}
    {A : Value → Ty → Prop}
    (hok0 : ∀ T, ok0 T = true → (∀ a vars, A a T →
      O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) a T = true) ∧ baseTy T = T)
    {ok : List Id → Expr → Bool} :
    ∀ {pre : List Id} {ps : List Param} {d : List (Id × Expr × List Id)} {as : List Value},
    piNamesT ok0 ok pre ps = some d →
    List.Forall₂ (fun a T => A a (baseTy T)) as (param_types ps) →
    (param_ids ps).Nodup → (∀ y ∈ pre, y ∉ param_ids ps) →
      (∀ x q ys, (x, q, ys) ∈ d → ok ys q = true ∧
        ∀ y ∈ ys, y ∈ pre ∨ ∃ w, ((param_ids ps).zip as).lookup y = some w) ∧
      ∀ vars, (∀ x q ys, (x, q, ys) ∈ d → ∀ env',
            (∀ y w, y ∈ ys → ((param_ids ps).zip as).lookup y = some w →
              lookup_var (env_vars env') y = .Ok w) →
            (∀ o, o ∉ param_ids ps → lookup_var (env_vars env') o = lookup_var vars o) →
            ∃ fuel, eval O (.Program fns cs ss is eqs ft) true fuel env' q = .Ok (.BoolV true)) →
          O.params_have_types (.Program fns cs ss is eqs ft) (.Env [] vars) as ps = true
  | _, [], d, as, h, hs, _, _ => by
    simp only [piNamesT, Option.some.injEq] at h
    subst h
    cases hs
    exact ⟨fun _ _ _ h => (by cases h),
      fun _ _ => (by (rw [hO.params_have_types] <;> try (first | twf | rfl)))⟩
  | pre, .Param z T :: ps, d, a :: as, h, .cons ha hs, hnd, hpre => by
    simp only [param_ids, List.nodup_cons] at hnd
    have hpre' : ∀ y ∈ z :: pre, y ∉ param_ids ps := fun y hy hm => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hnd.1 hm
      · exact hpre y hy (by simp only [param_ids, List.mem_cons]; exact .inr hm)
    have hskip : ∀ y w, ((param_ids ps).zip as).lookup y = some w →
        ((param_ids (.Param z T :: ps)).zip (a :: as)).lookup y = some w := by
      intro y w hw
      have hyz : (y == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hnd.1 (lookup_zip_mem hw)
      simp only [param_ids, List.zip_cons_cons, List.lookup_cons, hyz]
      exact hw
    -- the predicates of the parameters after the first
    have htail : ∀ (d' : List (Id × Expr × List Id)),
        (∀ x q ys, (x, q, ys) ∈ d' → ok ys q = true ∧
          ∀ y ∈ ys, y ∈ z :: pre ∨ ∃ w, ((param_ids ps).zip as).lookup y = some w) →
        ∀ x q ys, (x, q, ys) ∈ d' → ok ys q = true ∧
          ∀ y ∈ ys, y ∈ pre ∨
            ∃ w, ((param_ids (.Param z T :: ps)).zip (a :: as)).lookup y = some w := by
      intro d' h1 x q ys hd
      obtain ⟨hq, hys⟩ := h1 x q ys hd
      refine ⟨hq, fun y hy => ?_⟩
      rcases hys y hy with hy' | ⟨j, hj⟩
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · exact .inr ⟨a, by simp [param_ids]⟩
        · exact .inl hy'
      · exact .inr ⟨j, hskip y _ hj⟩
    -- the environments of the predicates of the parameters after the first
    have henv : ∀ (vars : List Binding) (ys : List Id) (q : Expr),
        (∀ env', (∀ y w, y ∈ ys → ((param_ids (.Param z T :: ps)).zip (a :: as)).lookup y =
              some w → lookup_var (env_vars env') y = .Ok w) →
            (∀ o, o ∉ param_ids (.Param z T :: ps) →
              lookup_var (env_vars env') o = lookup_var vars o) →
            ∃ fuel, eval O (.Program fns cs ss is eqs ft) true fuel env' q = .Ok (.BoolV true)) →
        ∀ env', (∀ y w, y ∈ ys → ((param_ids ps).zip as).lookup y = some w →
              lookup_var (env_vars env') y = .Ok w) →
            (∀ o, o ∉ param_ids ps →
              lookup_var (env_vars env') o = lookup_var (.Binding z a :: vars) o) →
            ∃ fuel, eval O (.Program fns cs ss is eqs ft) true fuel env' q = .Ok (.BoolV true) := by
      intro vars ys q hex env' hy' hag
      refine hex env' (fun y w hy hw => ?_) fun o ho => ?_
      · simp only [param_ids, List.zip_cons_cons, List.lookup_cons] at hw
        split at hw
        · next hyz =>
          simp only [beq_iff_eq] at hyz
          subst hyz
          simp only [Option.some.injEq] at hw
          subst hw
          rw [hag y hnd.1]
          simp [lookup_var]
        · exact hy' y w hy hw
      · simp only [param_ids, List.mem_cons, not_or] at ho
        rw [hag o ho.2]
        simp [lookup_var, ho.1]
    unfold piNamesT at h
    split at h
    · next hT =>
      obtain ⟨h1, h2⟩ := piNamesT_spec hok0 h hs hnd.2 hpre'
      have hbT := (hok0 T hT).2
      rw [hbT] at ha
      refine ⟨htail d h1, fun vars hex => ?_⟩
      (up_typing <;> try rfl)
      simp only [Bool.and_eq_true]
      simp only [env_bind]
      exact ⟨(hok0 T hT).1 _ _ ha,
        h2 _ fun x q ys hd => henv vars ys q (hex x q ys hd)⟩
    · next hT =>
      split at h
      · next x' B q =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, hB⟩, hq⟩ := hc
          obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := piNamesT_spec hok0 hd' hs hnd.2 hpre'
          refine ⟨fun x q' ys hd => ?_, fun vars hex => ?_⟩
          · rcases List.mem_cons.mp hd with hd | hd
            · simp only [Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl, rfl⟩ := hd
              refine ⟨hq, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hy
              · exact .inr ⟨a, by simp [param_ids]⟩
              · exact .inl hy
            · exact htail d' h1 x q' ys hd
          have hbB := (hok0 B hB).2
          simp only [baseTy, hbB] at ha
          (up_typing <;> try rfl)
          simp only [Bool.and_eq_true]
          refine ⟨?_, by
            simp only [env_bind]
            exact h2 _ fun x q' ys hd => henv vars ys q'
              (hex x q' ys (List.mem_cons_of_mem _ hd))⟩
          (up_typing <;> try rfl)
          simp only [Bool.and_eq_true]
          refine ⟨(hok0 B hB).1 _ _ ha, ?_⟩
          (up_typing <;> try rfl)
          simp only [decide_eq_true_eq]
          obtain ⟨fuel, hf⟩ := hex z q (z :: pre) List.mem_cons_self
            (env_bind (.Env [] vars) z a)
            (fun y w hy hw => by
              rcases List.mem_cons.mp hy with rfl | hy
              · simp only [param_ids, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
                  Option.some.injEq] at hw
                subst hw
                simp [env_bind, env_vars, lookup_var]
              · exact absurd (lookup_zip_mem hw) (hpre y hy))
            (fun o ho => by
              simp only [param_ids, List.mem_cons, not_or] at ho
              simp [env_bind, env_vars, lookup_var, ho.1])
          refine ⟨fuel, .BoolV true, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by rw [eval_with_answer]; exact hf, rfl⟩
        · cases h
      · cases h


/-- `piNamesT_spec` of the types of the parameters, as the types of the parameters of a type of
function values that isn't dependent: the predicate of each refined parameter is of that
parameter only, in the environment `vars`. -/
theorem piNamesT_spec1 {ok0 : Ty → Bool}
    {A : Value → Ty → Prop}
    (hok0 : ∀ T, ok0 T = true → (∀ a vars, A a T →
      O.has_type (.Program fns cs ss is eqs ft) (.Env [] vars) a T = true) ∧ baseTy T = T)
    {ok : List Id → Expr → Bool} :
    ∀ {pre : List Id} {ps : List Param} {d : List (Id × Expr × List Id)} {as : List Value},
    piNamesT ok0 ok pre ps = some d →
    List.Forall₂ (fun a T => A a (baseTy T)) as (param_types ps) →
    (param_ids ps).Nodup →
      (∀ x q ys, (x, q, ys) ∈ d → ok ys q = true ∧ ys.take 1 = [x] ∧
        ∃ w, ((param_ids ps).zip as).lookup x = some w) ∧
      ∀ vars, (∀ x q ys, (x, q, ys) ∈ d → ∀ w, ((param_ids ps).zip as).lookup x = some w →
            ∃ fuel, eval O (.Program fns cs ss is eqs ft) true fuel (env_bind (.Env [] vars) x w) q =
              .Ok (.BoolV true)) →
          O.have_types (.Program fns cs ss is eqs ft) (.Env [] vars) as (param_types ps) = true
  | _, [], d, as, h, hs, _ => by
    simp only [piNamesT, Option.some.injEq] at h
    subst h
    cases hs
    exact ⟨fun _ _ _ h => (by cases h),
      fun _ _ => (by (rw [hO.have_types] <;> try (first | twf | rfl)))⟩
  | pre, .Param z T :: ps, d, a :: as, h, .cons ha hs, hnd => by
    simp only [param_ids, List.nodup_cons] at hnd
    have hskip : ∀ y w, ((param_ids ps).zip as).lookup y = some w →
        ((param_ids (.Param z T :: ps)).zip (a :: as)).lookup y = some w := by
      intro y w hw
      have hyz : (y == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hnd.1 (lookup_zip_mem hw)
      simp only [param_ids, List.zip_cons_cons, List.lookup_cons, hyz]
      exact hw
    have htail : ∀ (d' : List (Id × Expr × List Id)),
        (∀ x q ys, (x, q, ys) ∈ d' → ok ys q = true ∧ ys.take 1 = [x] ∧
          ∃ w, ((param_ids ps).zip as).lookup x = some w) →
        ∀ x q ys, (x, q, ys) ∈ d' → ok ys q = true ∧ ys.take 1 = [x] ∧
          ∃ w, ((param_ids (.Param z T :: ps)).zip (a :: as)).lookup x = some w := by
      intro d' h1 x q ys hd
      obtain ⟨hq, ht, w, hw⟩ := h1 x q ys hd
      exact ⟨hq, ht, w, hskip x w hw⟩
    unfold piNamesT at h
    split at h
    · next hT =>
      obtain ⟨h1, h2⟩ := piNamesT_spec1 hok0 h hs hnd.2
      have hbT := (hok0 T hT).2
      rw [hbT] at ha
      refine ⟨htail d h1, fun vars hex => ?_⟩
      simp only [param_types]
      (up_typing <;> try rfl)
      simp only [Bool.and_eq_true]
      exact ⟨(hok0 T hT).1 _ _ ha,
        h2 _ fun x q ys hd w hw => hex x q ys hd w (hskip x w hw)⟩
    · next hT =>
      split at h
      · next x' B q =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, hB⟩, hq⟩ := hc
          obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := piNamesT_spec1 hok0 hd' hs hnd.2
          have hza : ((param_ids (.Param z (.RefinementType z B q) :: ps)).zip (a :: as)).lookup z =
              some a := by simp [param_ids]
          refine ⟨fun x q' ys hd => ?_, fun vars hex => ?_⟩
          · rcases List.mem_cons.mp hd with hd | hd
            · simp only [Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl, rfl⟩ := hd
              exact ⟨hq, rfl, a, hza⟩
            · exact htail d' h1 x q' ys hd
          have hbB := (hok0 B hB).2
          simp only [baseTy, hbB] at ha
          simp only [param_types]
          (up_typing <;> try rfl)
          simp only [Bool.and_eq_true]
          refine ⟨?_, h2 _ fun x q' ys hd w hw =>
            hex x q' ys (List.mem_cons_of_mem _ hd) w (hskip x w hw)⟩
          (up_typing <;> try rfl)
          simp only [Bool.and_eq_true]
          refine ⟨(hok0 B hB).1 _ _ ha, ?_⟩
          (up_typing <;> try rfl)
          simp only [decide_eq_true_eq]
          obtain ⟨fuel, hf⟩ := hex z q (z :: pre) List.mem_cons_self a hza
          refine ⟨fuel, .BoolV true, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by rw [eval_with_answer]; exact hf, rfl⟩
        · cases h
      · cases h

end

section
variable {O : Oracle} {P : Program} {fuel : Int} {env : Env} {ρ : List (Id × Value)}

mutual
/-- `eval_pevalV_holds` of the conjunctions of `pShapeA`: where the evaluation of a predicate of
`pShapeA` holds, `pevalE` makes it true. -/
theorem eval_pevalA_holds : ∀ (p : Expr), pShapeA p = true →
    (∀ x ∈ pVarsA p, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)) →
    ∀ {w : Value}, eval O P true fuel env p = .Ok w → value_holds O P w = true →
      pevalE ρ p = some (.BoolV true)
  | p, hp, hρ, w, hev, hw => by
    cases p with
    | And es =>
      simp only [pShapeA] at hp
      simp only [pVarsA] at hρ
      simp only [eval] at hev
      simp only [pevalE]
      exact evals_pevalA_holds es hp hρ hev hw
    | _ =>
      have hp' := hp
      have hρ' := hρ
      simp only [pShapeA] at hp'
      simp only [pVarsA] at hρ'
      exact eval_pevalVB_holds _ hp' hρ' hev hw

theorem evals_pevalA_holds : ∀ (es : List Expr), pShapeAs es = true →
    (∀ x ∈ pVarsAs es, ∀ w, lookup_var (env_vars env) x = .Ok w →
      ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b)) →
    ∀ {w : Value}, eval_and O P true fuel env es = .Ok w → value_holds O P w = true →
      pevalAnd ρ es = some (.BoolV true)
  | [], _, _, _, _, _ => by simp [pevalAnd]
  | e :: es, hp, hρ, w, hev, hw => by
    simp only [pShapeAs, Bool.and_eq_true] at hp
    have hρ1 : ∀ x ∈ pVarsA e, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b) := fun x hx =>
      hρ x (by simp only [pVarsAs, List.mem_append]; exact .inl hx)
    have hρ2 : ∀ x ∈ pVarsAs es, ∀ w, lookup_var (env_vars env) x = .Ok w →
        ρ.lookup x = some w ∧ ((∃ i, w = .IntV i) ∨ ∃ b, w = .BoolV b) := fun x hx =>
      hρ x (by simp only [pVarsAs, List.mem_append]; exact .inr hx)
    rw [eval_and] at hev
    cases he : eval_bool O P true fuel env e with
    | Ok b =>
      rw [he] at hev
      simp only at hev
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at hev
        subst hev
        simp [value_holds] at hw
      | true =>
        simp only [↓reduceDIte] at hev
        have he' : eval O P true fuel env e = .Ok (.BoolV true) := by
          unfold eval_bool at he
          split at he
          · next v hv =>
            split at he
            · cases he; exact hv
            · cases he
          · cases he
          · cases he
        have h1 := eval_pevalA_holds e hp.1 hρ1 he' (by simp [value_holds])
        have h2 := evals_pevalA_holds es hp.2 hρ2 hev hw
        simp [pevalAnd, h1, h2]
    | Stuck => rw [he] at hev; cases hev
    | OutOfFuel => rw [he] at hev; cases hev
end

end

end Inox.Joined
