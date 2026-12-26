/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Quant
public import Inox.Scoped
import all Inox.Semantics

@[expose] public section


/-!
# Lambdas that are the same up to the names of their parameters

A lambda whose parameters are renamed, where neither body reads the other's names and both are of
`inScope` of their parameters and the variables that the first captures (`lamRen`), has closures
with the same results at the same arguments (`apply_lamRen`), wherever the environments of the
closures agree on these variables.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Steps.Quant Inox.Steps.Drop Inox.Scoped Inox.Merged
open Inox.Bridge
open Inox.Lowered (exprEq exprEq_eq)

mutual
/-- The free variables of an expression, possibly with repetitions. -/
def fvsE : Expr → List Id
  | .Variable x => [x]
  | .Let y a b => fvsE a ++ (fvsE b).filter (· != y)
  | .Assume a b | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .StringConcat a b | .BVAnd a b | .BVOr a b
  | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b
  | .FPMax a b | .FPMin a b | .FPRound a b | .Sqrt a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .PropAssume a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    fvsE a ++ fvsE b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c
  | .FPDiv a b c | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c => fvsE a ++ fvsE b ++ fvsE c
  | .FPFMA a b c d => fvsE a ++ fvsE b ++ fvsE c ++ fvsE d
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .StringLength a | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a | .FPUMinus a
  | .FPAbs a | .FPToReal a | .FPFromBinary _ _ a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a | .PropNot a => fvsE a
  | .Application f es => fvsE f ++ fvsL es
  | .FunctionInvocation _ _ es | .ADT _ _ es | .Tuple es | .And es | .Or es
  | .UninterpretedCall _ _ es | .FiniteSet es _ | .PropAnd es | .PropOr es => fvsL es
  | .Lambda ps b | .Forall ps b => (fvsE b).filter fun x => !(param_ids ps).contains x
  | .FiniteBag ps _ => fvsP ps
  | .FiniteMap ps a _ _ => fvsP ps ++ fvsE a
  | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => []
/-- `fvsE` of each expression. -/
def fvsL : List Expr → List Id
  | [] => []
  | e :: es => fvsE e ++ fvsL es
/-- `fvsE` of both expressions of each pair. -/
def fvsP : List ExprPair → List Id
  | [] => []
  | .ExprPair a b :: ps => fvsE a ++ fvsE b ++ fvsP ps
end

/-- The variables that the lambda of the parameters `ps` and the body `b` captures. -/
def capsOf (ps : List Param) (b : Expr) : List Id :=
  ((fvsE b).filter fun x => !(param_ids ps).contains x).eraseDups


section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

theorem esubst_list {x : Id} {w : Expr} {m : Nat} {env : Env}
    (ih : ∀ e e', subst x w m e = some e' → eval_with O qa P true n env e = eval_with O qa P true n env e') :
    ∀ (es es' : List Expr), es.mapM (subst x w m) = some es' →
      eval_list_with O qa P true n env es = eval_list_with O qa P true n env es' ∧
      eval_and_with O qa P true n env es = eval_and_with O qa P true n env es' ∧
      eval_or_with O qa P true n env es = eval_or_with O qa P true n env es'
  | [], es', h => by
    simp at h; subst h
    exact ⟨rfl, rfl, rfl⟩
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := esubst_list ih as as' has
    have hae := ih a a' ha
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_list_with, eval_list_with, hae, h1]
    · rw [eval_and_with, eval_and_with, eval_bool_with, eval_bool_with, hae, h2]
    · rw [eval_or_with, eval_or_with, eval_bool_with, eval_bool_with, hae, h3]

theorem esubst_pairs {x : Id} {w : Expr} {m : Nat} {env : Env}
    (ih : ∀ e e', subst x w m e = some e' → eval_with O qa P true n env e = eval_with O qa P true n env e') :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (subst x w m)) = some ps' →
      (∀ acc, eval_map_entries_with O qa P true n env acc ps = eval_map_entries_with O qa P true n env acc ps') ∧
      ∀ acc, eval_bag_entries_with O qa P true n env acc ps = eval_bag_entries_with O qa P true n env acc ps'
  | [], ps', h => by
    simp at h; subst h
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | p :: ps, ps', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨p', hp, qs, hps, rfl⟩ := h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv⟩ := substPair_spec hp
    obtain ⟨h1, h2⟩ := esubst_pairs ih ps qs hps
    exact ⟨fun acc => by
        rw [eval_map_entries_with, eval_map_entries_with, ih _ _ hk, ih _ _ hv]; simp only [h1],
      fun acc => by
        rw [eval_bag_entries_with, eval_bag_entries_with, eval_int_with, eval_int_with, ih _ _ hk,
          ih _ _ hv]
        simp only [h2]⟩

/-- Where the variable `x` has the value of `w` in `env`, an expression has the value of the
expression where `x` is `w`. -/
theorem esubst_eval {x : Id} {w : Expr} {env : Env}
    (hvar : ∀ y, eval_with O qa P true n env (.Variable y) = eval_with O qa P true n env (if y = x then w else .Variable y)) :
    ∀ m e e', subst x w m e = some e' → eval_with O qa P true n env e = eval_with O qa P true n env e'
  | 0, _, _, h => by simp [substW] at h
  | m + 1, e, e', h => by
    have ih := esubst_eval hvar m
    unfold subst substW at h
    simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h
    split at h
    · next y =>
      cases h
      exact hvar y
    all_goals try (cases h; rfl)
    all_goals first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         first
           | (simp only [eval_with, eval_bool_with, eval_string_with, eval_int_with, ih _ _ ha])
           | (obtain ⟨l1, l2, l3⟩ := esubst_list ih _ _ ha
              first
                | (simp only [eval_with, l1]; done)
                | (simp only [eval_with]; exact l2)
                | (simp only [eval_with]; exact l3))
           | (simp only [eval_with, (esubst_pairs ih _ _ ha).2]))
      | (split at h
         · next a' b' ha hb =>
           cases h
           first
             | (simp only [eval_with, eval_bool_with, eval_string_with, eval_int_with, eval_set_with,
                  eval_bag_with, eval_rm_with, ih _ _ ha, ih _ _ hb]; done)
             | (simp only [eval_with, (esubst_pairs ih _ _ ha).1, ih _ _ hb])
             | (simp only [eval_with, ih _ _ ha, (esubst_list ih _ _ hb).1])
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [eval_with, eval_bool_with, eval_string_with, eval_int_with, eval_set_with,
             eval_rm_with, ih _ _ hc, ih _ _ ha, ih _ _ hb]
         · cases h)

/-- Where the variables of each pair have the same value in `env`, an expression has the value
of its renaming. -/
theorem esubsts_eval {env : Env} : ∀ (prs : List (Id × Id)),
    (∀ p ∈ prs, lookup_var (env_vars env) p.1 = lookup_var (env_vars env) p.2) →
    ∀ e e', substs prs e = some e' → eval_with O qa P true n env e = eval_with O qa P true n env e'
  | [], _, e, e', h => by simp [substs] at h; subst h; rfl
  | (a, a') :: prs, hp, e, e', h => by
    simp only [substs] at h
    cases hs : subst a (.Variable a') 1000 e with
    | none => simp [hs] at h
    | some e1 =>
      simp only [hs, Option.bind_some] at h
      rw [esubst_eval (x := a) (w := .Variable a') (fun y => by
          by_cases hy : y = a
          · subst hy
            simp only [ite_true]
            rw [eval_with, eval_with]
            exact hp (y, a') List.mem_cons_self
          · simp [hy]) 1000 e e1 hs]
      exact esubsts_eval prs (fun p hpm => hp p (List.mem_cons_of_mem _ hpm)) e1 e' h

end

/-- The parameters `ps'` are those of `ps` renamed, of the same types, and the body `b'` is `b`
with them renamed, where neither reads the other's names and both are of `inScope` of their
parameters and the variables that `b` captures. -/
def lamRen (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  let xs := param_ids ps
  let ys := param_ids ps'
  let C := capsOf ps b
  ys.length == xs.length && Inox.Lowered.tysEqB (param_types ps') (param_types ps) && decide xs.Nodup && decide ys.Nodup &&
    ys.all (fun y => !xs.contains y && !C.contains y) &&
    (substs (xs.zip ys) b).any (fun e => exprEq 1000 e b') &&
    inScope (xs ++ C) b && inScope (ys ++ C) b' &&
    C.all (fun x => occurs_free x (.Lambda ps b) && occurs_free x (.Lambda ps' b'))

theorem bind_all_length : ∀ {ids : List Id} {ws : List Value} {bs : List Binding},
    bind_all ids ws = .Ok bs → ws.length = ids.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ids, _ :: ws, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' hb => simp [bind_all_length hb]
    · cases h
    · cases h

theorem not_mem_capsOf {ps : List Param} {b : Expr} {x : Id} (h : x ∈ capsOf ps b) :
    x ∉ param_ids ps := by
  simp only [capsOf, List.mem_eraseDups, List.mem_filter] at h
  simpa using h.2

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

/-- The closures of a lambda and of its renaming have the same results at the same arguments,
where their environments agree on the variables that the lambda captures. -/
theorem apply_with_lamRen (hO : O.Sound) {ps ps' : List Param} {b b' : Expr}
    (h : lamRen ps b ps' b' = true) {tys tys' : List TypeBinding} {vs vs' : List Binding}
    (hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var vs' x) (ws : List Value) (r : Value) :
    apply_with O qa P true n (.ClosureV ps b (.Env tys vs)) ws = .Ok r ↔
      apply_with O qa P true n (.ClosureV ps' b' (.Env tys' vs')) ws = .Ok r := by
  unfold lamRen at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hly, -⟩, hnd⟩, hnd'⟩, hdis⟩, hsb⟩, hsc⟩, hsc'⟩, -⟩ := h
  replace hdis : ∀ y ∈ param_ids ps', y ∉ param_ids ps ∧ y ∉ capsOf ps b := fun y hy => by
    simpa using hdis y hy
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  by_cases hl : ws.length = (param_ids ps).length
  · obtain ⟨cs, hcs⟩ := bind_of_length (param_ids ps) ws hl
    obtain ⟨cs', hcs'⟩ := bind_of_length (param_ids ps') ws (by rw [hly]; exact hl)
    simp only [hcs, hcs']
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have hk' : bkeys cs' = param_ids ps' := bind_all_keys hcs'
    cases hs : substs ((param_ids ps).zip (param_ids ps')) b with
    | none => simp [hs] at hsb
    | some e1 =>
    have he : exprEq 1000 e1 b' = true := by simpa [hs] using hsb
    rw [← exprEq_eq _ _ _ he] at hsc' ⊢
    -- the bindings of the new names don't change the value of `b`
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc (tys := tys) (tys' := tys)
      (vs := append_env cs vs) (vs' := append_env cs (append_env cs' vs)) (fun x hx => by
        rw [← hk] at hx
        exact lookup_append_eq (X := capsOf ps b) (fun y hy =>
          (Inox.Steps.Drop.lookup_append_out cs' vs y (by
            rw [hk']; exact fun hm => (hdis y hm).2 hy)).symm) cs x hx) r
    -- where the parameters and their new names have the same values, `b` has the value of `e1`
    have h2 : eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs))) b =
        eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs))) e1 := by
      refine esubsts_eval _ (fun p hp => ?_) b e1 hs
      obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [← hl]) (by rw [hly, ← hl]) hp
      have hp2 : p.2 ∉ param_ids ps := (hdis p.2 (List.of_mem_zip hp).2).1
      simp only [env_vars]
      rw [lookup_bind_mem _ hcs hnd hw1, Inox.Steps.Drop.lookup_append_out cs _ _
        (by rw [hk]; exact hp2), lookup_bind_mem _ hcs' hnd' hw2]
    -- the bindings of the parameters don't change the value of `e1`
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc' (tys := tys) (tys' := tys')
      (vs := append_env cs (append_env cs' vs)) (vs' := append_env cs' vs') (fun x hx => by
        have hxs : x ∉ param_ids ps := by
          rcases List.mem_append.mp hx with hx | hx
          · exact (hdis x hx).1
          · exact not_mem_capsOf hx
        rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact hxs)]
        rw [← hk'] at hx
        exact lookup_append_eq hv cs' x hx) r
    rw [h1, h2, h3]
  · have hn : ∀ {ids : List Id}, ws.length ≠ ids.length → ∀ {X : Result (List Binding)},
        bind_all ids ws = X → ∀ bs, X ≠ .Ok bs := fun hne _ hX bs hb =>
      hne (bind_all_length (hX.trans hb))
    split
    · next bs hb => exact absurd hb (hn hl rfl bs)
    · split
      · next bs hb => exact absurd hb (hn (by rw [hly]; exact hl) rfl bs)
      · simp
      · simp
    · split
      · next bs hb => exact absurd hb (hn (by rw [hly]; exact hl) rfl bs)
      · simp
      · simp


/-- `apply_with_lamRen`, with the oracle's answers. -/
theorem apply_lamRen (hO : O.Sound) {ps ps' : List Param} {b b' : Expr}
    (h : lamRen ps b ps' b' = true) {tys tys' : List TypeBinding} {vs vs' : List Binding}
    (hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var vs' x) (ws : List Value) (r : Value) :
    apply O P true n (.ClosureV ps b (.Env tys vs)) ws = .Ok r ↔
      apply O P true n (.ClosureV ps' b' (.Env tys' vs')) ws = .Ok r := by
  have := apply_with_lamRen (qa := O.answer) (P := P) (n := n) hO h (tys := tys) (tys' := tys') hv ws r
  simpa only [apply_with_answer'] using this

end

theorem lamRen_spec {ps ps' : List Param} {b b' : Expr} (h : lamRen ps b ps' b' = true) :
    param_types ps' = param_types ps ∧ ∀ x ∈ capsOf ps b,
      occurs_free x (.Lambda ps b) = true ∧ occurs_free x (.Lambda ps' b') = true := by
  unfold lamRen at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨Inox.Lowered.tysEqB_eq h.1.1.1.1.1.1.1.2, h.2⟩

end Inox.Joined
