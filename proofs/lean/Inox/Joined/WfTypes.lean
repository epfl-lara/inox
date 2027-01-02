/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Lowered.Eval
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Types whose typing is well-founded

Whether a value is of a type is a well-founded question (`Oracle.WF`) at types made of primitive types, type
parameters, tuples, sets, bags, maps and the sorts of datatypes whose fields are of such types and that have no invariant
(`wfTyB_ok`). The fields are smaller than the value that holds them, so that the datatypes may be recursive, also
through collections and at other type arguments. At types of functions nothing decides the question for
all values, and at those of refinements and invariants it is as well-founded as the propositions.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- The types of primitive values. -/
def primTyB : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _
  | .RoundingModeType => true
  | _ => false

/-- The type is made of primitive types, type parameters, tuples, collections and the sorts of `ns`, within `n` levels. -/
def wfTyB (ns : List Id) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => primTyB T || match T with
    | .TypeParameter _ => true
    | .TupleType Ts => Ts.all (wfTyB ns n)
    | .SetType U | .BagType U => wfTyB ns n U
    | .MapType U W => wfTyB ns n U && wfTyB ns n W
    | .ADTType s Ts => ns.contains s && Ts.all (wfTyB ns n)
    | _ => false

/-- The sort `s` has no invariant, and the fields of its constructors are of types of `wfTyB`. -/
def wfSortB (cs : List Constructor) (ss : List ADTSort) (ns : List Id) (s : Id) : Bool :=
  (match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false) &&
  cs.all fun | .Constructor _ s' fs => s' != s || (param_types fs).all (wfTyB ns 100)

/-- The sorts of `wfSortB`, whose fields reach no others. -/
def wfSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let ns := ss.map fun | .Sort s _ _ _ => s
  filterFix (wfSortB cs ss) (ns.length + 1) ns

variable {O : Oracle}

/-- The values smaller than `n` are typed at the type parameters of the environment by well-founded questions. -/
def EnvWf (O : Oracle) (P : Program) (n : Nat) (tys : List TypeBinding) : Prop :=
  ∀ x vars v, sizeOf v < n → O.WF (.has_type P (.Env tys vars) v (.TypeParameter x))

theorem envWf_nil {P : Program} {n : Nat} : EnvWf O P n [] := fun x vars v _ =>
  Oracle.WF.intro fun qa _ => by
    rw [Oracle.rhsWith_tparam_none (hl := by simp [env_types, lookup_type]),
      Oracle.rhsWith_tparam_none (hl := by simp [env_types, lookup_type])]

theorem envWf_bind {P : Program} {n : Nat} {tys : List TypeBinding} : ∀ {ids : List Id} {Ts : List Ty},
    (∀ T ∈ Ts, ∀ v, sizeOf v < n → O.WF (.has_type P (.Env tys []) v T)) → EnvWf O P n (bind_types ids Ts tys)
  | [], _, _ | _ :: _, [], _ => by rw [bind_types]; exact envWf_nil
  | y :: ids, T :: Ts, h => fun x vars v hv => by
    have ih := envWf_bind (ids := ids) (Ts := Ts) (fun T hT => h T (List.mem_cons_of_mem _ hT)) x vars v hv
    rw [bind_types]
    by_cases hxy : x = y
    · obtain ⟨β, hβ⟩ := h T List.mem_cons_self v hv
      exact ⟨β, hβ.of_rhs fun qa => Oracle.rhsWith_tparam qa (by simp [env_types, lookup_type, hxy]; rfl)⟩
    · obtain ⟨β, hβ⟩ := ih
      refine ⟨β, hβ.of_rhs fun qa => ?_⟩
      have hl : lookup_type (env_types (.Env (.TypeBinding y T tys :: bind_types ids Ts tys) vars)) x =
          lookup_type (env_types (.Env (bind_types ids Ts tys) vars)) x := by simp [env_types, lookup_type, hxy]
      cases hc : lookup_type (env_types (.Env (bind_types ids Ts tys) vars)) x with
      | none => rw [Oracle.rhsWith_tparam_none qa hc, Oracle.rhsWith_tparam_none qa (hl.trans hc)]
      | some b =>
        obtain ⟨z, u, uenv⟩ := b
        rw [Oracle.rhsWith_tparam qa hc, Oracle.rhsWith_tparam qa (hl.trans hc)]

theorem wf_have_types_of {P : Program} {env : Env} : ∀ {vs : List Value} {Ts : List Ty},
    (∀ v ∈ vs, ∀ T ∈ Ts, O.WF (.has_type P env v T)) → O.WF (.have_types P env vs Ts)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by wf_leaf
  | _ :: _, _ :: _, h => .have_types_cons (h _ List.mem_cons_self _ List.mem_cons_self)
      (wf_have_types_of fun v hv T hT => h v (List.mem_cons_of_mem _ hv) T (List.mem_cons_of_mem _ hT))

theorem wf_params_of {P : Program} {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param} {vars : List Binding},
    (∀ v ∈ vs, ∀ T ∈ param_types ps, ∀ vars, O.WF (.has_type P (.Env tys vars) v T)) →
      O.WF (.params_have_types P (.Env tys vars) vs ps)
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by wf_leaf
  | _ :: _, .Param _ _ :: _, _, h => by
    refine .params_cons (h _ List.mem_cons_self _ (by simp [param_types]) _) ?_
    rw [env_bind]
    exact wf_params_of fun v hv T hT => h v (List.mem_cons_of_mem _ hv) T (by simp [param_types, hT])

theorem wf_all_of {P : Program} {env : Env} {T : Ty} : ∀ {vs : List Value},
    (∀ v ∈ vs, O.WF (.has_type P env v T)) → O.WF (.all_have_type P env vs T)
  | [], _ => by wf_leaf
  | v :: vs, h => Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [(h v List.mem_cons_self).agree hqa Oracle.consistent_detAnswer,
      (wf_all_of fun v hv => h v (List.mem_cons_of_mem _ hv)).agree hqa Oracle.consistent_detAnswer]

theorem wf_bag_of {P : Program} {env : Env} {T : Ty} : ∀ {xs : List BagEntry},
    (∀ x n, .BagEntry x n ∈ xs → O.WF (.has_type P env x T)) → O.WF (.bag_has_type P env xs T)
  | [], _ => by wf_leaf
  | .BagEntry x n :: xs, h => Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [(h x n List.mem_cons_self).agree hqa Oracle.consistent_detAnswer,
      (wf_bag_of fun x n hv => h x n (List.mem_cons_of_mem _ hv)).agree hqa Oracle.consistent_detAnswer]

theorem wf_map_of {P : Program} {env : Env} {T U : Ty} : ∀ {xs : List MapEntry},
    (∀ x y, .MapEntry x y ∈ xs → O.WF (.has_type P env x T) ∧ O.WF (.has_type P env y U)) →
      O.WF (.map_has_type P env xs T U)
  | [], _ => by wf_leaf
  | .MapEntry x y :: xs, h => Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [(h x y List.mem_cons_self).1.agree hqa Oracle.consistent_detAnswer,
      (h x y List.mem_cons_self).2.agree hqa Oracle.consistent_detAnswer,
      (wf_map_of fun x y hv => h x y (List.mem_cons_of_mem _ hv)).agree hqa Oracle.consistent_detAnswer]

/-- **Whether a value is of a type of `wfTyB` is a well-founded question.** -/
theorem wfTyB_ok {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eq : FunctionEquality} {ft : FunctionTypes} {ns : List Id} (hns : ns.all (wfSortB cs ss ns) = true) (N : Nat) :
    ∀ (v : Value), sizeOf v < N → ∀ (k : Nat) (T : Ty), wfTyB ns k T = true → ∀ (tys : List TypeBinding) (vars : List Binding),
      EnvWf O (.Program fs cs ss is eq ft) N tys → O.WF (.has_type (.Program fs cs ss is eq ft) (.Env tys vars) v T) := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro v hv k T hT tys vars hE
  cases k with
  | zero => cases hT
  | succ k =>
  have ih : ∀ w, sizeOf w < sizeOf v → ∀ {j : Nat} {U : Ty}, wfTyB ns j U = true → ∀ vars,
      O.WF (.has_type (.Program fs cs ss is eq ft) (.Env tys vars) w U) := fun w hw j U hU vars =>
    IH (sizeOf v) hv w hw j U hU tys vars fun x vars u hu => hE x vars u (hu.trans hv)
  simp only [wfTyB, Bool.or_eq_true] at hT
  rcases hT with hT | hT
  · exact Oracle.WF.intro fun qa _ => by
      cases T <;> simp [primTyB] at hT <;> simp only [Oracle.rhsWith]
  cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at hT
  case TypeParameter x => exact hE x vars v hv
  case TupleType Ts =>
    have hT := List.all_eq_true.mp hT
    cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
    rename_i vs
    have hw : O.WF (.have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs Ts) := wf_have_types_of fun w hw U hU =>
      ih w (by have := List.sizeOf_lt_of_mem hw; simp; omega) (hT U hU) vars
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
  case SetType U =>
    cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
    rename_i B xs
    have hw : O.WF (.all_have_type (.Program fs cs ss is eq ft) (.Env tys vars) xs U) := wf_all_of fun w hw =>
      ih w (by have := List.sizeOf_lt_of_mem hw; simp; omega) hT vars
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
  case BagType U =>
    cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
    rename_i B xs
    have hw : O.WF (.bag_has_type (.Program fs cs ss is eq ft) (.Env tys vars) xs U) := wf_bag_of fun w n hw =>
      ih w (by have := List.sizeOf_lt_of_mem hw; simp at this ⊢; omega) hT vars
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]; rw [hw.agree hqa Oracle.consistent_detAnswer]
  case MapType U W =>
    cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
    rename_i B B' xs d
    have hd := ih d (by simp) hT.2 vars
    have hw : O.WF (.map_has_type (.Program fs cs ss is eq ft) (.Env tys vars) xs U W) := wf_map_of fun x y hw =>
      ⟨ih x (by have := List.sizeOf_lt_of_mem hw; simp at this ⊢; omega) hT.1 vars,
        ih y (by have := List.sizeOf_lt_of_mem hw; simp at this ⊢; omega) hT.2 vars⟩
    exact Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      rw [hw.agree hqa Oracle.consistent_detAnswer, hd.agree hqa Oracle.consistent_detAnswer]
  case ADTType s args =>
    cases v <;> try (refine Oracle.WF.intro fun qa _ => ?_; simp only [Oracle.rhsWith]; done)
    rename_i c tps vs
    have hs := List.all_eq_true.mp hns s (by simpa using hT.1)
    simp only [wfSortB, Bool.and_eq_true] at hs
    have hargs := List.all_eq_true.mp hT.2
    refine wf_adt fun c1 s2 fields s3 tparams inv eqf hc hls hss _ => ?_
    have hinv : inv = none := by
      have h1 := hs.1
      rw [hls] at h1
      cases inv with
      | none => rfl
      | some f => simp at h1
    have hfs : ∀ U ∈ param_types fields, wfTyB ns 100 U = true := by
      have := List.all_eq_true.mp hs.2 _ (Inox.Simplified.lookup_ctor_mem hc).1
      simp only [← hss, bne_self_eq_false, Bool.false_or] at this
      exact List.all_eq_true.mp this
    have hE' : EnvWf O (.Program fs cs ss is eq ft) (sizeOf (Value.ADTV c tps vs)) (bind_types tparams args tys) :=
      envWf_bind fun U hU w hw => ih w hw (hargs U hU) []
    obtain ⟨β, hβ⟩ : O.WF (.params_have_types (.Program fs cs ss is eq ft) (.Env (bind_types tparams args tys) []) vs fields) :=
      wf_params_of fun w hw U hU vars => IH _ hv w (by have := List.sizeOf_lt_of_mem hw; simp; omega) 100 U (hfs U hU) _ vars hE'
    exact ⟨β, hβ, fun _ f hf => by rw [hinv] at hf; cases hf⟩

theorem wfSorts_ok (cs : List Constructor) (ss : List ADTSort) :
    (wfSorts cs ss).all (wfSortB cs ss (wfSorts cs ss)) = true := filterFix_all (Nat.lt_succ_self _)

/-- The typing of values at parameters of types of `wfTyB` is well-founded. -/
theorem wf_params_wfTy (P : Program) {ps : List Param}
    (h : (param_types ps).all (wfTyB (wfSorts (pCs P) (pSs P)) 100) = true) (vars : List Binding) (vs : List Value) :
    O.WF (.params_have_types P (.Env [] vars) vs ps) := by
  cases P with
  | Program fs cs ss is eq ft =>
  exact wf_params_of fun v _ T hT vars =>
    wfTyB_ok (wfSorts_ok cs ss) (sizeOf v + 1) v (Nat.lt_succ_self _) 100 T (List.all_eq_true.mp h T hT) [] vars envWf_nil

end Inox.Joined
