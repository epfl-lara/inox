/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics
import Inox.MonoAll

/-!
# Types whose values are the same in two programs

The values of a type of integers, booleans, sorts, maps from integers to integers or booleans,
and refinements of these by predicates on integers and booleans are typed in a program by the
definitions of its sorts and the meaning of the predicates alone. Two programs that define these
sorts alike type their values alike (`has_type_same`), whatever else they define and whatever the
values of the variables.
-/

namespace Inox.Semantics

/-! The erasure of the refinements of types, which the type arguments of ADT values go through. -/

@[simp] theorem erase_all_nil : erase_all [] = [] := rfl
@[simp] theorem erase_all_cons (t : Ty) (ts : List Ty) :
    erase_all (t :: ts) = erase t :: erase_all ts := rfl
@[simp] theorem erase_int : erase .IntegerType = .IntegerType := rfl
@[simp] theorem erase_bool : erase .BooleanType = .BooleanType := rfl
@[simp] theorem erase_tparam (x : Id) : erase (.TypeParameter x) = .TypeParameter x := rfl
@[simp] theorem erase_refinement (x : Id) (u : Ty) (p : Expr) :
    erase (.RefinementType x u p) = erase u := rfl
@[simp] theorem erase_adt (s : Id) (ts : List Ty) :
    erase (.ADTType s ts) = .ADTType s (erase_all ts) := rfl
@[simp] theorem erase_params_nil : erase_params [] = [] := rfl
@[simp] theorem erase_params_cons (x : Id) (t : Ty) (ps : List Param) :
    erase_params (.Param x t :: ps) = erase t :: erase_params ps := rfl

theorem erase_all_append : ∀ (ts us : List Ty),
    erase_all (append_types ts us) = append_types (erase_all ts) (erase_all us)
  | [], _ => rfl
  | t :: ts, us => by
    show erase t :: erase_all (append_types ts us) = erase t :: _
    rw [erase_all_append ts us] <;> try rfl

mutual
/-- Erasing the refinements of a type twice erases them once. -/
theorem erase_erase : ∀ t : Ty, erase (erase t) = erase t
  | .TupleType ts => by
    show Ty.TupleType (erase_all (erase_all ts)) = _; rw [erase_all_erase_all ts] <;> try rfl
  | .SetType u => by show Ty.SetType (erase (erase u)) = _; rw [erase_erase u] <;> try rfl
  | .BagType u => by show Ty.BagType (erase (erase u)) = _; rw [erase_erase u] <;> try rfl
  | .MapType u w => by
    show Ty.MapType (erase (erase u)) (erase (erase w)) = _; rw [erase_erase u, erase_erase w] <;> try rfl
  | .FunctionType ts u => by
    show Ty.FunctionType (erase_all (erase_all ts)) (erase (erase u)) = _
    rw [erase_all_erase_all ts, erase_erase u] <;> try rfl
  | .ADTType s ts => by
    show Ty.ADTType s (erase_all (erase_all ts)) = _; rw [erase_all_erase_all ts] <;> try rfl
  | .RefinementType _ u _ => by show erase (erase u) = erase u; exact erase_erase u
  | .PiType ps u => by
    show Ty.FunctionType (erase_all (erase_params ps)) (erase (erase u)) = _
    rw [erase_all_erase_params ps, erase_erase u] <;> try rfl
  | .SigmaType ps u => by
    show Ty.TupleType (erase_all (append_types (erase_params ps) [erase u])) = _
    rw [erase_all_append, erase_all_erase_params ps]
    show Ty.TupleType (append_types (erase_params ps) [erase (erase u)]) = _
    rw [erase_erase u] <;> try rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
theorem erase_all_erase_all : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => rfl
  | t :: ts => by
    show erase (erase t) :: erase_all (erase_all ts) = _
    rw [erase_erase t, erase_all_erase_all ts] <;> try rfl
theorem erase_all_erase_params : ∀ ps : List Param, erase_all (erase_params ps) = erase_params ps
  | [] => rfl
  | .Param _ t :: ps => by
    show erase (erase t) :: erase_all (erase_params ps) = _
    rw [erase_erase t, erase_all_erase_params ps] <;> try rfl
end

end Inox.Semantics

namespace Inox.Typing

open Inox.Semantics

/-- The predicates on the variable `x` alone, of integers and booleans. -/
inductive PureExpr (x : Id) : Expr → Prop where
  | var : PureExpr x (.Variable x)
  | int (n : Int) : PureExpr x (.IntegerLiteral n)
  | bool (b : Bool) : PureExpr x (.BooleanLiteral b)
  | plus {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Plus a b)
  | minus {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.Minus a b)
  | lt {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.LessThan a b)
  | gt {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.GreaterThan a b)
  | le {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.LessEquals a b)
  | ge {a b : Expr} : PureExpr x a → PureExpr x b → PureExpr x (.GreaterEquals a b)
  | not {a : Expr} : PureExpr x a → PureExpr x (.Not a)

variable {O : Oracle}

/-- A predicate on `x` evaluates alike in any program, whatever the other variables. -/
theorem eval_pure {Q Q' : Program} {x : Id} {v : Value} {p : Expr} (h : PureExpr x p)
    (fuel : Int) (t t' : List TypeBinding) (vs vs' : List Binding) :
    eval O Q fuel (.Env t (.Binding x v :: vs)) p =
      eval O Q' fuel (.Env t' (.Binding x v :: vs')) p := by
  induction h with
  | var => simp [eval, env_vars, lookup_var]
  | int n => simp [eval]
  | bool b => simp [eval]
  | plus _ _ iha ihb => simp only [eval, iha, ihb]
  | minus _ _ iha ihb => simp only [eval, iha, ihb]
  | lt _ _ iha ihb => simp only [eval, iha, ihb]
  | gt _ _ iha ihb => simp only [eval, iha, ihb]
  | le _ _ iha ihb => simp only [eval, iha, ihb]
  | ge _ _ iha ihb => simp only [eval, iha, ihb]
  | not _ iha => simp only [eval, eval_bool, iha]

/-- A predicate on `x` that is not a suspended proposition evaluates to no suspended
proposition. -/
theorem eval_pure_np {Q : Program} {x : Id} {v : Value} {p : Expr} (h : PureExpr x p)
    (hv : ∀ t e, v ≠ .PropV t e) {fuel : Int} {t : List TypeBinding} {vs : List Binding}
    {w : Value} (hw : eval O Q fuel (.Env t (.Binding x v :: vs)) p = .Ok w) :
    ∀ t e, w ≠ .PropV t e := by
  induction h generalizing w with
  | var => simp [eval, env_vars, lookup_var] at hw; subst hw; exact hv
  | not _ =>
    simp only [eval, eval_bool] at hw
    repeat' split at hw
    all_goals (try cases hw); all_goals (intro _ _ h; cases h)
  | _ =>
    simp only [eval, arith_plus, arith_minus] at hw
    repeat' split at hw
    all_goals (try cases hw)
    all_goals (try (simp only [real] at hw; repeat' split at hw) <;> try cases hw)
    all_goals (intro _ _ h; cases h)

/-- Sorts: their type parameters and their constructors, with their fields. -/
abbrev Sorts := Id → Option (List Id × List (Id × List Param))

def paramTy : Param → Ty
  | .Param _ t => t

/-- The types of integers, booleans and refinements of these. -/
inductive FlatTy : Ty → Prop where
  | int : FlatTy .IntegerType
  | bool : FlatTy .BooleanType
  | refine {x : Id} {t : Ty} {p : Expr} (ht : FlatTy t) : FlatTy (.RefinementType x t p)

/-- The types of integers, booleans, the type parameters `B`, sorts of `D` with arguments of
these that satisfy `ok`, maps from integers to integers or booleans, and refinements of these
by predicates on integers and booleans. -/
inductive PureTy (D : Sorts) (ok : Ty → Prop) : List Id → Ty → Prop where
  | int (B : List Id) : PureTy D ok B .IntegerType
  | bool (B : List Id) : PureTy D ok B .BooleanType
  | tparam {B : List Id} {a : Id} (h : a ∈ B) : PureTy D ok B (.TypeParameter a)
  | adt {B : List Id} {s : Id} {args : List Ty} {tps : List Id}
      {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors))
      (hl : args.length = tps.length) (ha : ∀ t ∈ args, PureTy D ok B t)
      (hok : ∀ t ∈ args, ok t) : PureTy D ok B (.ADTType s args)
  | refine {B : List Id} {x : Id} {t : Ty} {p : Expr} (ht : PureTy D ok B t)
      (hp : PureExpr x p) : PureTy D ok B (.RefinementType x t p)
  | map {B : List Id} {t : Ty} (ht : PureTy D ok B t) (hf : FlatTy t) :
      PureTy D ok B (.MapType .IntegerType t)

/-- The fields of the sorts are of these types, of their type parameters. -/
def SortsWF (D : Sorts) (ok : Ty → Prop) : Prop :=
  ∀ s tps ctors, D s = some (tps, ctors) → ∀ c ps, (c, ps) ∈ ctors → ∀ p ∈ ps,
    PureTy D ok tps (paramTy p)

/-- The program defines the sorts as `D` does, without invariants nor equalities. -/
def SortsIn (D : Sorts) : Program → Prop
  | .Program _ cs ss _ _ _ => ∀ s tps ctors, D s = some (tps, ctors) →
      lookup_sort ss s = .Ok (.Sort s tps none none) ∧
      (∀ c ps, (c, ps) ∈ ctors → lookup_ctor cs c = .Ok (.Constructor c s ps)) ∧
      (∀ c c' ps, lookup_ctor cs c = .Ok (.Constructor c' s ps) → (c, ps) ∈ ctors)

/-- The type parameters `B` are bound alike in `tenv` and `tenv'`, to types of `PureTy`, up to
`n` bindings deep. -/
def Cond (D : Sorts) (ok : Ty → Prop) : Nat → List Id → List TypeBinding → List TypeBinding →
    Prop
  | 0, B, _, _ => B = []
  | n + 1, B, tenv, tenv' => ∀ a ∈ B, ∃ y u uenv uenv' B', lookup_type tenv a =
      some (.TypeBinding y u uenv) ∧ lookup_type tenv' a = some (.TypeBinding y u uenv') ∧
      PureTy D ok B' u ∧ ok u ∧ Cond D ok n B' uenv uenv'

theorem lookup_bind : ∀ (tps : List Id) (args : List Ty) (a : Id),
    a ∈ tps → args.length = tps.length →
      ∃ t ∈ args, ∀ tenv', lookup_type (bind_types tps args tenv') a =
        some (.TypeBinding a t tenv')
  | [], _, a, h, _ => by simp at h
  | b :: tps, [], a, _, hl => by simp at hl
  | b :: tps, t :: args, a, h, hl => by
    by_cases hab : a = b
    · subst hab
      exact ⟨t, by simp, fun tenv' => by simp [bind_types, lookup_type]⟩
    · have h' : a ∈ tps := by simpa [hab] using h
      obtain ⟨t', ht', e⟩ := lookup_bind tps args a h' (by simpa using hl)
      exact ⟨t', by simp [ht'], fun tenv' => by simp [bind_types, lookup_type, hab, e tenv']⟩

theorem cond_bind {D : Sorts} {ok : Ty → Prop} {n : Nat} {B tps : List Id} {args : List Ty}
    {tenv tenv' : List TypeBinding} (ha : ∀ t ∈ args, PureTy D ok B t) (hok : ∀ t ∈ args, ok t)
    (hl : args.length = tps.length) (hC : Cond D ok n B tenv tenv') :
    Cond D ok (n + 1) tps (bind_types tps args tenv) (bind_types tps args tenv') := by
  intro a hab
  obtain ⟨t, ht, e⟩ := lookup_bind tps args a hab hl
  exact ⟨a, t, tenv, tenv', B, e tenv, e tenv', ha t ht, hok t ht, hC⟩

/-- Types of `PureTy` resolve alike where their type parameters are bound alike. -/
theorem resolve_same (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} :
    ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}, PureTy D ok B T →
      Cond D ok n B tenv tenv' → O.resolve tenv T = O.resolve tenv' T := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' hT
  induction hT generalizing tenv tenv' with
  | int => intro _; rw [hO.resolve, hO.resolve]
  | bool => intro _; rw [hO.resolve, hO.resolve]
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      rw [hO.resolve, hO.resolve]
      simp only []
      rw [h1, h2]
      exact ihn m (Nat.lt_succ_self m) hu hC'
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [Ty.ADTType.injEq, true_and]
    have : ∀ ts : List Ty, (∀ t ∈ ts, O.resolve tenv t = O.resolve tenv' t) →
        O.resolve_all tenv ts = O.resolve_all tenv' ts := by
      intro ts h
      induction ts with
      | nil => rw [hO.resolve_all, hO.resolve_all]
      | cons t ts ih =>
        rw [hO.resolve_all, hO.resolve_all (ts := t :: ts)]
        simp only [h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))]
    exact this args (fun t ht => iha t ht hC)
  | refine _ _ ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [ih hC]
  | map _ _ ih =>
    intro hC
    have hi : ∀ e, O.resolve e .IntegerType = .IntegerType := fun e => by rw [hO.resolve]
    rw [hO.resolve, hO.resolve]
    simp only [ih hC, hi]

theorem mem_of_lookup' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: rest, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp
    · have hb : (c == d) = false := by simpa using hcd
      have h' : rest.lookup c = some v := by simpa only [List.lookup, hb] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup' h')

theorem lookup_of_mem' {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    (c, v) ∈ l → ∃ w, l.lookup c = some w
  | [], _, _, h => by simp at h
  | (d, w) :: rest, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      exact ⟨w, by simp [List.lookup]⟩
    · have h' : (c, v) ∈ rest := by
        rcases List.mem_cons.1 h with h | h
        · simp at h; exact absurd h.1 hcd
        · exact h
      obtain ⟨w', e⟩ := lookup_of_mem' h'
      have hb : (c == d) = false := by simpa using hcd
      exact ⟨w', by simp only [List.lookup, hb, e]⟩

/-- How a value of a sort of `D` is typed in a program that defines the sorts of `D`. -/
theorem has_type_adt (hO : O.Sound) {D : Sorts} {Q : Program} (hQ : SortsIn D Q) {s : Id}
    {tps : List Id} {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors))
    (tenv : List TypeBinding) (vars : List Binding) (c : Id) (vtps : List Ty)
    (vs : List Value) (args : List Ty)
    (hw : O.WF (.has_type Q (.Env tenv vars) (.ADTV c vtps vs) (.ADTType s args))) :
    O.has_type Q (.Env tenv vars) (.ADTV c vtps vs) (.ADTType s args) = true ↔
      ∃ fs, ctors.lookup c = some fs ∧ vtps = erase_all (O.resolve_all tenv args) ∧
        O.params_have_types Q (.Env (bind_types tps args tenv) []) vs fs = true := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨hsort, hctor, hcompl⟩ := hQ s tps ctors hs
  rw [hO.has_type _ _ _ _ hw]
  cases hl : ctors.lookup c with
  | some fs =>
    have hc := hctor c fs (mem_of_lookup' hl)
    simp [hc, hsort]
    exact Iff.rfl
  | none =>
    cases hc : lookup_ctor cs c with
    | Ok k =>
      cases k with
      | Constructor c1 s2 fs =>
      by_cases hss : s = s2
      · subst hss
        obtain ⟨w, hw⟩ := lookup_of_mem' (hcompl c c1 fs hc)
        rw [hw] at hl
        cases hl
      · simp [hc, hsort, hss]
    | Stuck => simp [hc]
    | OutOfFuel => simp [hc]

/-- Lists of integers have distinct values in any program alike, at any fuel. -/
theorem distinct_ints (hO : O.Sound) {Q Q' : Program} {f f' : Int} :
    ∀ {ks : List Value}, (∀ k ∈ ks, ∃ n, k = .IntV n) →
      distinct_values O Q f ks = distinct_values O Q' f' ks
  | [], _ => by simp [distinct_values]
  | k :: ks, h => by
    have hc : ∀ (rest : List Value), (∀ k ∈ rest, ∃ n, k = .IntV n) → ∀ n,
        O.set_contains Q f rest (.IntV n) = O.set_contains Q' f' rest (.IntV n) := by
      intro rest hr n
      induction rest with
      | nil => rw [hO.set_contains, hO.set_contains]
      | cons x rest ih =>
        obtain ⟨m, rfl⟩ := hr x List.mem_cons_self
        rw [hO.set_contains, hO.set_contains (P := Q')]
        simp only [hO.value_eq, ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))]
    obtain ⟨n, rfl⟩ := h k List.mem_cons_self
    have hks : ∀ k ∈ ks, ∃ n, k = .IntV n := fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [distinct_values]
    rw [hc ks hks n, distinct_ints hO hks]

/-- Lists of integers have distinct values or not, at any fuel. -/
theorem distinct_ints_ok (hO : O.Sound) {Q : Program} {f : Int} :
    ∀ {ks : List Value}, (∀ k ∈ ks, ∃ n, k = .IntV n) → ∃ b, distinct_values O Q f ks = .Ok b
  | [], _ => ⟨true, by simp [distinct_values]⟩
  | k :: ks, h => by
    have hc : ∀ (rest : List Value), (∀ k ∈ rest, ∃ n, k = .IntV n) → ∀ n,
        ∃ b, O.set_contains Q f rest (.IntV n) = .Ok b := by
      intro rest hr n
      induction rest with
      | nil => rw [hO.set_contains]; exact ⟨_, rfl⟩
      | cons x rest ih =>
        obtain ⟨m, rfl⟩ := hr x List.mem_cons_self
        obtain ⟨b, hb⟩ := ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))
        rw [hO.set_contains]
        simp only [hO.value_eq, hb]
        split <;> simp
    obtain ⟨n, rfl⟩ := h k List.mem_cons_self
    have hks : ∀ k ∈ ks, ∃ n, k = .IntV n := fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨b, hb⟩ := hc ks hks n
    obtain ⟨b', hb'⟩ := distinct_ints_ok hO (Q := Q) (f := f) hks
    simp only [distinct_values, hb, hb']
    cases b <;> simp

theorem map_keys_int (hO : O.Sound) {Q : Program} {env : Env} {t : Ty} :
    ∀ {xs : List MapEntry}, O.WF (.map_has_type Q env xs .IntegerType t) →
      O.map_has_type Q env xs .IntegerType t = true → ∀ k ∈ map_keys xs, ∃ n, k = .IntV n
  | [], _, _ => by simp [map_keys]
  | .MapEntry k v :: xs, hwf, h => by
    have h0 := h
    rw [hO.map_has_type _ _ _ _ _ hwf] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    have hwr : O.WF (.map_has_type Q env xs .IntegerType t) := hO.wf_sub hwf _ (by
      rw [show O.rhsWith O.answer _ = O.answer _ from (hO.answer hwf).symm]
      simp [Oracle.rhsWith, Oracle.answer, flipAt, hk, hv, hr, h0])
    intro w hw
    simp only [map_keys, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hk
      cases w <;> simp [prim_has_type] at hk
      exact ⟨_, rfl⟩
    · exact map_keys_int hO hwr hr w hw

/-! Typing at a fuel: the types of `PureTy` have no invariants to call, and their refinements
are predicates whose evaluation takes no fuel, so their typing at any fuel is the typing of the
oracle. -/

/-- A predicate evaluates alike at any fuel. -/
theorem eval_pure_fuel {Q : Program} {x : Id} {v : Value} {p : Expr} (h : PureExpr x p)
    (fuel fuel' : Int) (t : List TypeBinding) (vs : List Binding) :
    eval O Q fuel (.Env t (.Binding x v :: vs)) p =
      eval O Q fuel' (.Env t (.Binding x v :: vs)) p := by
  induction h with
  | var => simp [eval, env_vars, lookup_var]
  | int n => simp [eval]
  | bool b => simp [eval]
  | plus _ _ iha ihb => simp only [eval, iha, ihb]
  | minus _ _ iha ihb => simp only [eval, iha, ihb]
  | lt _ _ iha ihb => simp only [eval, iha, ihb]
  | gt _ _ iha ihb => simp only [eval, iha, ihb]
  | le _ _ iha ihb => simp only [eval, iha, ihb]
  | ge _ _ iha ihb => simp only [eval, iha, ihb]
  | not _ iha => simp only [eval, eval_bool, iha]

/-- Arithmetic never runs out of fuel. -/
theorem arith_nf (a b : Value) : arith_plus a b ≠ .OutOfFuel ∧ arith_minus a b ≠ .OutOfFuel ∧
    arith_lt a b ≠ .OutOfFuel ∧ arith_le a b ≠ .OutOfFuel := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases a <;> cases b <;>
    simp [arith_plus, arith_minus, arith_lt, arith_le, real] <;>
    (repeat' split) <;> simp <;> (split at * <;> simp_all)

/-- A predicate never runs out of fuel. -/
theorem eval_pure_nf {Q : Program} {x : Id} {v : Value} {p : Expr} (h : PureExpr x p)
    {fuel : Int} {t : List TypeBinding} {vs : List Binding} :
    eval O Q fuel (.Env t (.Binding x v :: vs)) p ≠ .OutOfFuel := by
  induction h with
  | var => simp [eval, env_vars, lookup_var]
  | int n => simp [eval]
  | bool b => simp [eval]
  | not _ iha =>
    simp only [eval, eval_bool]
    revert iha
    generalize eval O Q fuel _ _ = r
    rcases r with ((_|_|_) | _) | _ | _ <;> simp
  | _ =>
    rename_i iha ihb
    simp only [eval]
    revert iha ihb
    generalize eval O Q fuel _ _ = r1
    generalize eval O Q fuel _ _ = r2
    rcases r1 with _ | _ | _ <;> rcases r2 with _ | _ | _ <;> simp <;>
      first | exact (arith_nf _ _).1 | exact (arith_nf _ _).2.1 | (split <;> simp_all [arith_nf])

theorem and_then_ok_ok (a b : Bool) : and_then (.Ok a) (.Ok b) = .Ok (a && b) := by
  cases a <;> rfl

/-- The typing at a fuel of the types of `PureTy` has a value, `false` on suspended
propositions. -/
theorem typed_at_pure_ok (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program}
    (hQ : SortsIn D Q) (hW : SortsWF D ok) (fuel : Int) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars : List Binding), PureTy D ok B T →
        Cond D ok n B tenv tenv' →
          ∃ b, O.typed_at Q fuel (.Env tenv vars) v T = .Ok b ∧
            ∀ t e, v = .PropV t e → b = false := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars hT
  induction hT generalizing tenv tenv' vars with
  | int => intro _; rw [hO.typed_at]; exact ⟨_, rfl, by rintro _ _ rfl; rfl⟩
  | bool => intro _; rw [hO.typed_at]; exact ⟨_, rfl, by rintro _ _ rfl; rfl⟩
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, _, hu, _, hC'⟩ := hC a h
      rw [hO.typed_at]
      simp only [env_types]
      rw [h1]
      exact ihn m (Nat.lt_succ_self m) [] hu hC'
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    cases v
    case ADTV c vtps vs =>
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv') ha hok hl hC
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hfields : ∀ fs : List Param, (∀ p ∈ fs, PureTy D ok tps (paramTy p)) →
          ∃ b, O.params_typed_at Q fuel (.Env (bind_types tps args tenv) []) vs fs = .Ok b := by
        intro fs hfs
        generalize ([] : List Binding) = vars0
        clear hv ihn iha
        induction vs generalizing fs vars0 with
        | nil => cases fs <;> rw [hO.params_typed_at] <;> exact ⟨_, rfl⟩
        | cons w rest ih =>
          cases fs with
          | nil => rw [hO.params_typed_at]; exact ⟨_, rfl⟩
          | cons p fs =>
            cases p with
            | Param x t =>
            rw [hO.params_typed_at]
            simp only [env_bind]
            obtain ⟨b1, h1, _⟩ := ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0
                (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2
            obtain ⟨b2, h2⟩ := ih (fun w hw => hsz w (by simp [hw])) fs
              (fun p hp => hfs p (by simp [hp])) (.Binding x w :: vars0)
            rw [h1, h2]
            cases b1 <;> exact ⟨_, rfl⟩
      cases Q with
      | Program fns cs ss is eqs ft =>
      obtain ⟨hss, _, hcs'⟩ := hQ s tps ctors hs
      rw [hO.typed_at]
      simp only [env_types, hss]
      refine (?_ : ∃ b : Bool, _ = Result.Ok b).imp fun b h => ⟨h, by rintro _ _ ⟨⟩⟩
      cases hlc : lookup_ctor cs c with
      | Ok k =>
        cases k with
        | Constructor c1 s2 fs =>
        simp only []
        by_cases hss2 : s = s2
        · subst hss2
          have hmem := hcs' c c1 fs hlc
          obtain ⟨b, hb⟩ := hfields fs (fun p hp => hW s tps ctors hs c fs hmem p hp)
          rw [hb, and_then_ok_ok, and_then_ok_ok]
          exact ⟨_, rfl⟩
        · simp [hss2, and_then]
      | Stuck => simp
      | OutOfFuel => simp
    all_goals (rw [hO.typed_at]; exact ⟨_, rfl, fun _ _ _ => rfl⟩)
  | @map t ht hf ih =>
    intro hC
    cases v
    case MapV kt vt xs d =>
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      obtain ⟨bd, hd, _⟩ := ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars ht hC
      have hm : ∀ ys : List MapEntry, (∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf w < sz) →
          ∃ b, O.map_typed_at Q fuel (.Env tenv vars) ys .IntegerType t = .Ok b ∧
            (b = true → ∀ k ∈ map_keys ys, ∃ n, k = .IntV n) := by
        intro ys hys
        induction ys with
        | nil => rw [hO.map_typed_at]; exact ⟨_, rfl, by simp [map_keys]⟩
        | cons e ys ihy =>
          cases e with
          | MapEntry k w =>
          rw [hO.map_typed_at]
          simp only []
          obtain ⟨bw, hw, _⟩ := ihs (sizeOf w) (hys k w (by simp)) w (Nat.le_refl _) n vars ht hC
          obtain ⟨br, hr, hrk⟩ := ihy (fun k w hw => hys k w (by simp [hw]))
          rw [hO.typed_at (t := .IntegerType), hw, hr]
          cases hk : prim_has_type k .IntegerType <;> cases bw <;> cases br <;>
            refine ⟨_, rfl, ?_⟩ <;> simp [and_then] <;> try simp [map_keys]
          refine ⟨?_, hrk rfl⟩
          cases k <;> simp_all [prim_has_type]
      obtain ⟨bm, hbm, hks⟩ := hm xs hsz.2
      rw [hO.typed_at]
      simp only [hd, hbm]
      cases bd <;> cases bm
      · exact ⟨_, rfl, by rintro _ _ ⟨⟩⟩
      · exact ⟨_, rfl, by rintro _ _ ⟨⟩⟩
      · exact ⟨_, rfl, by rintro _ _ ⟨⟩⟩
      · obtain ⟨b, hb⟩ := distinct_ints_ok hO (Q := Q) (f := fuel) (hks rfl)
        simp only [and_then, hb]
        exact ⟨_, rfl, by rintro _ _ ⟨⟩⟩
    all_goals (rw [hO.typed_at]; exact ⟨_, rfl, fun _ _ _ => rfl⟩)
  | @refine x t p ht hp ih =>
    intro hC
    rw [hO.typed_at]
    obtain ⟨b0, h0, hp0⟩ := ih vars hC
    simp only [h0]
    cases b0
    · exact ⟨false, rfl, fun _ _ _ => rfl⟩
    have hnp : ∀ t' e', v ≠ .PropV t' e' := fun t' e' e => by cases hp0 t' e' e
    simp only [holds_at, env_bind, and_then]
    refine (?_ : ∃ b : Bool, _ = Result.Ok b).imp fun b h => ⟨h, fun t' e' e => absurd e (hnp t' e')⟩
    cases he : eval O Q fuel (.Env tenv (.Binding x v :: vars)) p with
    | Ok w =>
      have hnw := eval_pure_np hp hnp he
      cases w <;> first | exact ⟨_, rfl⟩ | exact absurd rfl (hnw _ _)
    | Stuck => exact ⟨_, rfl⟩
    | OutOfFuel => exact absurd he (eval_pure_nf hp)

theorem Cond.symm {D : Sorts} {ok : Ty → Prop} : ∀ {n : Nat} {B : List Id}
    {tenv tenv' : List TypeBinding}, Cond D ok n B tenv tenv' → Cond D ok n B tenv' tenv
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun a ha =>
    let ⟨y, u, uenv, uenv', B', h1, h2, hu, hok, hC⟩ := h a ha
    ⟨y, u, uenv', uenv, B', h2, h1, hu, hok, Cond.symm hC⟩

/-- The typing of the values of a type of `PureTy` is well-founded. -/
theorem pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program}
    (hQ : SortsIn D Q) (hW : SortsWF D ok) {n : Nat} {B : List Id} {T : Ty}
    {tenv tenv' : List TypeBinding} (vars : List Binding) (hT : PureTy D ok B T)
    (hC : Cond D ok n B tenv tenv') (v : Value) : O.WF (.has_type Q (.Env tenv vars) v T) :=
  let ⟨_, h, _⟩ := typed_at_pure_ok hO hQ hW 0 _ v (Nat.le_refl _) n vars hT hC
  ⟨_, Inox.Bridge.typed_at_det hO h⟩

/-- The typing of values of parameters of types of `PureTy` is well-founded. -/
theorem params_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program}
    (hQ : SortsIn D Q) (hW : SortsWF D ok) {n : Nat} {B : List Id}
    {tenv tenv' : List TypeBinding} (hC : Cond D ok n B tenv tenv') :
    ∀ (vs : List Value) (fs : List Param) (vars : List Binding),
      (∀ p ∈ fs, PureTy D ok B (paramTy p)) →
        O.WF (.params_have_types Q (.Env tenv vars) vs fs) := by
  suffices h : ∀ (vs : List Value) (fs : List Param) (vars : List Binding),
      (∀ p ∈ fs, PureTy D ok B (paramTy p)) →
        ∃ b, O.params_typed_at Q 0 (.Env tenv vars) vs fs = .Ok b from
    fun vs fs vars hfs => let ⟨_, hb⟩ := h vs fs vars hfs; ⟨_, Inox.Bridge.params_typed_at_det hO hb⟩
  intro vs
  induction vs with
  | nil => intro fs vars _; cases fs <;> rw [hO.params_typed_at] <;> exact ⟨_, rfl⟩
  | cons w rest ih =>
    intro fs vars hfs
    cases fs with
    | nil => rw [hO.params_typed_at]; exact ⟨_, rfl⟩
    | cons p fs =>
      cases p with
      | Param x t =>
      rw [hO.params_typed_at]
      simp only [env_bind]
      obtain ⟨b1, h1, _⟩ := typed_at_pure_ok hO hQ hW 0 _ w (Nat.le_refl _) n vars
        (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC
      obtain ⟨b2, h2⟩ := ih fs (.Binding x w :: vars) (fun p hp => hfs p (by simp [hp]))
      rw [h1, h2]
      cases b1 <;> exact ⟨_, rfl⟩

/-- The typing of the entries of maps from integers to values of a type of `PureTy` is
well-founded. -/
theorem map_pure_wf (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program}
    (hQ : SortsIn D Q) (hW : SortsWF D ok) {n : Nat} {B : List Id} {t : Ty}
    {tenv tenv' : List TypeBinding} (vars : List Binding) (ht : PureTy D ok B t)
    (hC : Cond D ok n B tenv tenv') (xs : List MapEntry) :
    O.WF (.map_has_type Q (.Env tenv vars) xs .IntegerType t) := by
  suffices h : ∃ b, O.map_typed_at Q 0 (.Env tenv vars) xs .IntegerType t = .Ok b from
    let ⟨_, hb⟩ := h
    ⟨_, Inox.Bridge.sound_map_typed_at hO (fun _ _ _ =>
      ⟨fun _ _ _ h => Inox.Bridge.typed_at_det hO h, fun _ _ _ h => Inox.Bridge.typed_at_det hO h⟩)
      _ _ _ _ hb⟩
  induction xs with
  | nil => rw [hO.map_typed_at]; exact ⟨_, rfl⟩
  | cons e ys ihy =>
    cases e with
    | MapEntry k w =>
    rw [hO.map_typed_at]
    simp only []
    obtain ⟨bw, hw, _⟩ := typed_at_pure_ok hO hQ hW 0 _ w (Nat.le_refl _) n vars ht hC
    obtain ⟨br, hr⟩ := ihy
    rw [hO.typed_at (t := .IntegerType), hw, hr]
    cases prim_has_type k .IntegerType <;> cases bw <;> exact ⟨_, rfl⟩

/-- The truth of a predicate on `x`, of a value that is not a suspended proposition, is
well-founded. -/
theorem holds_pure_wf (hO : O.Sound) {Q : Program} {x : Id} {v : Value} {p : Expr}
    (hp : PureExpr x p) (hv : ∀ t e, v ≠ .PropV t e) (t : List TypeBinding)
    (vs : List Binding) : O.WF (.holds Q (.Env t (.Binding x v :: vs)) p) := by
  suffices h : ∃ b, holds_at O Q 0 (.Env t (.Binding x v :: vs)) p = .Ok b from
    let ⟨_, hb⟩ := h; ⟨_, Inox.Bridge.holds_at_det hO hb⟩
  simp only [holds_at]
  cases he : eval O Q 0 (.Env t (.Binding x v :: vs)) p with
  | Ok w =>
    have hnw := eval_pure_np hp hv he
    cases w <;> first | exact ⟨_, rfl⟩ | exact absurd rfl (hnw _ _)
  | Stuck => exact ⟨_, rfl⟩
  | OutOfFuel => exact absurd he (eval_pure_nf hp)

/-- A suspended proposition has no type of `PureTy`. -/
theorem has_type_prop_det {D : Sorts} {ok : Ty → Prop} {Q : Program} (t : Expr)
    (e : Env) : ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}
      (vars : List Binding), PureTy D ok B T → Cond D ok n B tenv tenv' →
        O.Det (.has_type Q (.Env tenv vars) (.PropV t e) T) false := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars hT
  induction hT generalizing tenv tenv' vars with
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      apply Oracle.Det.step; intro qa hqa
      simp only [Oracle.rhsWith, env_types]
      rw [h1]
      exact hqa _ _ (ihn m (Nat.lt_succ_self m) [] hu hC')
  | refine ht hp ih =>
    intro hC
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (ih vars hC)]
    rfl
  | _ => intro _; exact Oracle.Det.step fun qa _ => rfl

theorem has_type_prop (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program} (t : Expr)
    (e : Env) (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}
    (vars : List Binding) (hT : PureTy D ok B T) (hC : Cond D ok n B tenv tenv') :
    O.has_type Q (.Env tenv vars) (.PropV t e) T = false ∧
      O.has_type Q (.Env tenv' vars) (.PropV t e) T = false :=
  ⟨hO.det (has_type_prop_det t e n vars hT hC), hO.det (has_type_prop_det t e n vars hT hC.symm)⟩

macro "pty" : tactic => `(tactic| first | assumption | exact Cond.symm ‹_› | exact PureTy.int _ | exact PureTy.bool _ | exact PureTy.tparam ‹_› | exact PureTy.adt ‹_› ‹_› ‹_› ‹_› | exact PureTy.map ‹_› ‹_› | exact PureTy.refine ‹_› ‹_›)

macro "pcond" : tactic => `(tactic| first | assumption | exact Cond.symm ‹_›)

/-- Discharges the well-foundedness of a question of the typing of `PureTy` types. -/
macro "pwf" : tactic => `(tactic| first | wf_leaf | assumption | exact pure_wf ‹_› ‹_› ‹_› _ (by pty) (by pcond) _ | exact params_pure_wf ‹_› ‹_› ‹_› (by pcond) _ _ _ ‹_› | exact map_pure_wf ‹_› ‹_› ‹_› _ (by pty) (by pcond) _ | exact holds_pure_wf ‹_› ‹_› ‹_› _ _)

/-- Values of types of `PureTy` are typed alike in two programs that define the sorts alike,
where the type parameters are bound alike, whatever the values of the variables. -/
theorem has_type_same (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Ps P : Program}
    (hS : SortsIn D Ps) (hP : SortsIn D P) (hW : SortsWF D ok) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars vars' : List Binding), PureTy D ok B T →
        Cond D ok n B tenv tenv' →
          O.has_type Ps (.Env tenv vars) v T = O.has_type P (.Env tenv' vars') v T := by
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars vars' hT
  induction hT generalizing tenv tenv' vars vars' with
  | int => intro _; (rw [hO.has_type, hO.has_type] <;> try pwf)
  | bool => intro _; (rw [hO.has_type, hO.has_type] <;> try pwf)
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [Cond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, uenv, uenv', B', h1, h2, hu, _, hC'⟩ := hC a h
      rw [hO.has_type _ _ _ _ (pure_wf hO hS hW _ (.tparam h) hC _), hO.has_type _ _ _ _ (pure_wf hO hP hW _ (.tparam h) hC.symm _)]
      simp only [env_types]
      rw [h1, h2]
      exact ihn m (Nat.lt_succ_self m) [] [] hu hC'
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC
    cases v
    case ADTV c vtps vs =>
      have hres : O.resolve_all tenv args = O.resolve_all tenv' args := by
        have : ∀ ts : List Ty, (∀ t ∈ ts, PureTy D ok B t) →
            O.resolve_all tenv ts = O.resolve_all tenv' ts := by
          intro ts h
          induction ts with
          | nil => rw [hO.resolve_all, hO.resolve_all]
          | cons t ts ih =>
            rw [hO.resolve_all, hO.resolve_all (ts := t :: ts)]
            simp only [resolve_same hO n (h t (by simp)) hC,
              ih (fun t' ht' => h t' (by simp [ht']))]
        exact this args ha
      have hC2 := cond_bind (tenv := tenv) (tenv' := tenv') ha hok hl hC
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hfields : ∀ fs, ctors.lookup c = some fs →
          O.params_have_types Ps (.Env (bind_types tps args tenv) []) vs fs =
            O.params_have_types P (.Env (bind_types tps args tenv') []) vs fs := by
        intro fs hlc
        have hfs : ∀ p ∈ fs, PureTy D ok tps (paramTy p) :=
          hW s tps ctors hs c fs (mem_of_lookup' hlc)
        generalize ([] : List Binding) = vars0
        clear hlc hv ihn iha
        induction vs generalizing fs vars0 with
        | nil =>
          cases fs <;> (rw [hO.params_have_types, hO.params_have_types] <;> try pwf)
        | cons w rest ih =>
          cases fs with
          | nil => (rw [hO.params_have_types, hO.params_have_types] <;> try pwf)
          | cons p fs =>
            cases p with
            | Param x t =>
            (rw [hO.params_have_types, hO.params_have_types] <;> try pwf)
            simp only [env_bind]
            rw [ihs (sizeOf w) (hsz w (by simp)) w (Nat.le_refl _) (n + 1) vars0 vars0
                (by simpa [paramTy] using hfs (.Param x t) (by simp)) hC2,
              ih (fun w hw => hsz w (by simp [hw])) fs (fun p hp => hfs p (by simp [hp]))]
      rw [Bool.eq_iff_iff, has_type_adt hO hS hs _ _ _ _ _ _ (by pwf), has_type_adt hO hP hs _ _ _ _ _ _ (by pwf)]
      constructor
      · rintro ⟨fs, h1, h2, h3⟩
        exact ⟨fs, h1, hres ▸ h2, (hfields fs h1) ▸ h3⟩
      · rintro ⟨fs, h1, h2, h3⟩
        exact ⟨fs, h1, hres ▸ h2, (hfields fs h1) ▸ h3⟩
    all_goals (rw [hO.has_type, hO.has_type] <;> try pwf)
  | @map t ht hf ih =>
    intro hC
    cases v
    case MapV kt vt xs d =>
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      have hd := ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars vars' ht hC
      have hm : ∀ ys : List MapEntry, (∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf w < sz) →
          O.map_has_type Ps (.Env tenv vars) ys .IntegerType t =
            O.map_has_type P (.Env tenv' vars') ys .IntegerType t := by
        intro ys hys
        induction ys with
        | nil => (rw [hO.map_has_type, hO.map_has_type] <;> try pwf)
        | cons e ys ihy =>
          cases e with
          | MapEntry k w =>
          (rw [hO.map_has_type, hO.map_has_type (P := P)] <;> try pwf)
          simp (disch := pwf) only [hO.has_type (t := .IntegerType),
            ihs (sizeOf w) (hys k w (by simp)) w (Nat.le_refl _) n vars vars' ht hC,
            ihy (fun k w hw => hys k w (by simp [hw]))]
      (rw [hO.has_type, hO.has_type (P := P)] <;> try pwf)
      simp only [hd, hm xs hsz.2]
      cases hmt : O.map_has_type P (.Env tenv' vars') xs .IntegerType t
      · simp
      · have hk := map_keys_int hO (by pwf) hmt
        have hd' : ∀ f, distinct_values O Ps f (map_keys xs) = distinct_values O P f (map_keys xs) :=
          fun f => distinct_ints hO (Q := Ps) (Q' := P) (f := f) (f' := f) hk
        classical
        have he : (∃ f, decide (distinct_values O Ps f (map_keys xs) = .Ok true) = true) ↔
            (∃ f, decide (distinct_values O P f (map_keys xs) = .Ok true) = true) := by
          simp only [hd']
        simp only [Bool.true_and, decide_eq_decide.mpr he]
    all_goals (rw [hO.has_type, hO.has_type] <;> try pwf)
  | @refine x t p ht hp ih =>
    intro hC
    have e := fun fuel => eval_pure (O := O) (Q := Ps) (Q' := P) (v := v) hp fuel tenv tenv'
      vars vars'
    (rw [hO.has_type, hO.has_type] <;> try pwf)
    simp only [ih vars vars' hC, env_bind]
    cases hvt : O.has_type P (.Env tenv' vars') v t
    · simp
    have hnp : ∀ t' e', v ≠ .PropV t' e' := by
      rintro t' e' rfl
      rw [(has_type_prop hO t' e' n vars' ht hC).2] at hvt
      cases hvt
    have hh : O.holds Ps (.Env tenv (.Binding x v :: vars)) p =
        O.holds P (.Env tenv' (.Binding x v :: vars')) p := by
      (rw [Bool.eq_iff_iff, hO.holds, hO.holds] <;> try pwf)
      simp only [decide_eq_true_eq, e]
      refine exists_congr fun fuel => exists_congr fun w => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [e fuel]
      refine and_congr_right fun hw => ?_
      have := eval_pure_np hp hnp hw
      cases w <;> simp_all [value_holds]
    simp only [hh]

/-- The typing at a fuel of the types of `PureTy` is the typing of the oracle. -/
theorem typed_at_pure (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {Q : Program}
    (hQ : SortsIn D Q) (hW : SortsWF D ok) (fuel : Int) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars : List Binding), PureTy D ok B T →
        Cond D ok n B tenv tenv' →
          O.typed_at Q fuel (.Env tenv vars) v T = .Ok (O.has_type Q (.Env tenv vars) v T) := by
  intro sz v hv n B T tenv tenv' vars hT hC
  obtain ⟨b, h, _⟩ := typed_at_pure_ok hO hQ hW fuel sz v hv n vars hT hC
  rw [h, Inox.Bridge.typed_at_sound hO h]

/-! The termination that `TotalFunctions` puts in the types of functions. -/

/-- Values that aren't as many as the types don't have them. -/
theorem have_types_len_det {P : Program} {env : Env} :
    ∀ (vs : List Value) (Ts : List Ty), vs.length ≠ Ts.length →
      O.Det (.have_types P env vs Ts) false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Oracle.Det.step fun _ _ => rfl
  | _ :: _, [], _ => Oracle.Det.step fun _ _ => rfl
  | _ :: vs, _ :: Ts, h => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (have_types_len_det vs Ts (by simpa using h))]
    simp

theorem params_have_types_len_det {P : Program} :
    ∀ {env : Env} (vs : List Value) (ps : List Param), vs.length ≠ ps.length →
      O.Det (.params_have_types P env vs ps) false
  | _, [], [], h => absurd rfl h
  | _, [], _ :: _, _ => Oracle.Det.step fun _ _ => rfl
  | _, _ :: _, [], _ => Oracle.Det.step fun _ _ => rfl
  | _, _ :: vs, .Param _ _ :: ps, h => Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [hqa _ _ (params_have_types_len_det vs ps (by simpa using h))]
    simp

theorem have_types_length (hO : O.Sound) {P : Program} {env : Env} (vs : List Value)
    (Ts : List Ty) (h : O.have_types P env vs Ts = true) : vs.length = Ts.length :=
  Classical.byContradiction fun hl => by
    rw [show O.have_types P env vs Ts = false from hO.det (have_types_len_det vs Ts hl)] at h
    cases h

theorem params_have_types_length (hO : O.Sound) {P : Program} {env : Env} (vs : List Value)
    (ps : List Param) (h : O.params_have_types P env vs ps = true) : vs.length = ps.length :=
  Classical.byContradiction fun hl => by
    rw [show O.params_have_types P env vs ps = false from
      hO.det (params_have_types_len_det vs ps hl)] at h
    cases h

theorem bind_all_of_length : ∀ (ids : List Id) (vs : List Value), vs.length = ids.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_of_length ids vs (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem param_ids_length' : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length' ps]

/-- A closure whose body has a value in every environment, with some fuel, has a value on every
list of arguments as long as its parameters. -/
theorem apply_ok_of_body {P : Program} {ps : List Param} {body : Expr} {cenv : Env}
    (hb : ∀ env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval O P fuel env' body = .Ok r)
    {vs : List Value} (hlen : vs.length = ps.length) :
    ∃ fuel r, apply O P fuel (.ClosureV ps body cenv) vs = .Ok r := by
  obtain ⟨bs, hbs⟩ := bind_all_of_length (param_ids ps) vs (by rw [param_ids_length']; exact hlen)
  obtain ⟨tys, vars⟩ := cenv
  obtain ⟨fuel, hf, r, hr⟩ := hb (.Env tys (append_env bs vars))
  refine ⟨fuel + 1, r, ?_⟩
  have h1 : ¬ fuel + 1 ≤ 0 := by omega
  simp only [apply, h1, dite_false, hbs, Int.add_sub_cancel]
  exact hr

/-- Such a closure is of the termination of any type of functions with as many parameters. -/
theorem function_terminates_of_body_det {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {Ts : List Ty} (hlen : ps.length = Ts.length)
    (hb : ∀ env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval O P fuel env' body = .Ok r) :
    O.Det (.function_terminates P env (.ClosureV ps body cenv) Ts) true := by
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  split
  · rfl
  · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    intro vs
    by_cases hl : vs.length = Ts.length
    · obtain ⟨fuel, r, h⟩ := apply_ok_of_body hb (vs := vs) (by rw [hl, hlen])
      exact .inr ⟨fuel, r, by simpa using h⟩
    · exact .inl (hqa _ _ (have_types_len_det vs Ts hl))

theorem function_terminates_of_body (hO : O.Sound) {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {Ts : List Ty} (hlen : ps.length = Ts.length)
    (hb : ∀ env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval O P fuel env' body = .Ok r) :
    O.function_terminates P env (.ClosureV ps body cenv) Ts = true :=
  hO.det (function_terminates_of_body_det hlen hb)

/-- Such a closure is of the termination of any dependent type of functions with as many
parameters. -/
theorem pi_terminates_of_body_det {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {qs : List Param} (hlen : ps.length = qs.length)
    (hb : ∀ env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval O P fuel env' body = .Ok r) :
    O.Det (.pi_terminates P env (.ClosureV ps body cenv) qs) true := by
  apply Oracle.Det.step; intro qa hqa
  simp only [Oracle.rhsWith]
  split
  · rfl
  · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    intro vs
    by_cases hl : vs.length = qs.length
    · obtain ⟨fuel, r, h⟩ := apply_ok_of_body hb (vs := vs) (by rw [hl, hlen])
      exact .inr ⟨fuel, r, by simpa using h⟩
    · exact .inl (hqa _ _ (params_have_types_len_det vs qs hl))

theorem pi_terminates_of_body (hO : O.Sound) {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {qs : List Param} (hlen : ps.length = qs.length)
    (hb : ∀ env', ∃ fuel, 0 ≤ fuel ∧ ∃ r, eval O P fuel env' body = .Ok r) :
    O.pi_terminates P env (.ClosureV ps body cenv) qs = true :=
  hO.det (pi_terminates_of_body_det hlen hb)

/-- Whether the function types of a program are partial (`PartialFunctions`), so that a function
type has values whatever its result type. -/
def PartialFns : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .PartialFunctions

theorem function_terminates_of_partial_det {P : Program} (hP : PartialFns P)
    {env : Env} {f : Value} {Ts : List Ty} : O.Det (.function_terminates P env f Ts) true := by
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases hP
  exact Oracle.Det.step fun _ _ => rfl

theorem function_terminates_of_partial (hO : O.Sound) {P : Program} (hP : PartialFns P)
    {env : Env} {f : Value} {Ts : List Ty} : O.function_terminates P env f Ts = true :=
  hO.det (function_terminates_of_partial_det hP)

theorem function_terminates_congr (hO : O.Sound) {P : Program} {env1 env2 : Env} {f : Value}
    {Ts : List Ty} (hw1 : O.WF (.function_terminates P env1 f Ts))
    (hw2 : O.WF (.function_terminates P env2 f Ts))
    (h : ∀ vs, O.have_types P env1 vs Ts = O.have_types P env2 vs Ts) :
    O.function_terminates P env1 f Ts = O.function_terminates P env2 f Ts := by
  rw [hO.function_terminates _ _ _ _ hw1, hO.function_terminates _ _ _ _ hw2]
  obtain ⟨_, _, _, _, _, _ | _⟩ := P
  · rfl
  · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h vs])

theorem pi_terminates_congr (hO : O.Sound) {P : Program} {env1 env2 : Env} {f : Value}
    {ps : List Param} (hw1 : O.WF (.pi_terminates P env1 f ps))
    (hw2 : O.WF (.pi_terminates P env2 f ps))
    (h : ∀ vs, O.params_have_types P env1 vs ps = O.params_have_types P env2 vs ps) :
    O.pi_terminates P env1 f ps = O.pi_terminates P env2 f ps := by
  rw [hO.pi_terminates _ _ _ _ hw1, hO.pi_terminates _ _ _ _ hw2]
  obtain ⟨_, _, _, _, _, _ | _⟩ := P
  · rfl
  · exact decide_eq_decide.mpr (forall_congr' fun vs => by rw [h vs])


/-! The value of a Boolean quantifier. -/

theorem typed_instance_of {Q : Program} {fuel : Int} {env : Env} {ps : List Param}
    {vs : List Value} {body : Expr} {b : Bool}
    (h : O.params_typed_at Q (fuel - 1) env vs ps = .Ok b) :
    typed_instance O Q fuel env ps vs body =
      if b then instance_ O Q fuel env ps vs body else .Ok (.BoolV true) := by
  simp only [typed_instance, h]
  cases b <;> rfl

open Classical in
theorem bool_forall_false (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr} (hf : 0 < fuel)
    (h : ∃ vs, typed_instance O Q fuel env ps vs body = .Ok (.BoolV false)) :
    O.bool_forall_result Q fuel env ps body = .Ok (.BoolV false) := by
  rw [hO.bool_forall_result, dif_neg (show ¬ fuel ≤ 0 by omega),
    dif_pos (show decide (∃ vs, decide (typed_instance O Q fuel env ps vs body =
      .Ok (.BoolV false)) = true) = true by simpa using h)]

open Classical in
theorem bool_forall_true (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr} (hf : 0 < fuel)
    (h : ∀ vs, typed_instance O Q fuel env ps vs body = .Ok (.BoolV true)) :
    O.bool_forall_result Q fuel env ps body = .Ok (.BoolV true) := by
  rw [hO.bool_forall_result, dif_neg (show ¬ fuel ≤ 0 by omega),
    dif_neg (show ¬ decide (∃ vs, decide (typed_instance O Q fuel env ps vs body =
      .Ok (.BoolV false)) = true) = true by simp [h]),
    dif_neg (show ¬ decide (∃ vs, decide (typed_instance O Q fuel env ps vs body =
      .OutOfFuel) = true) = true by simp [h]),
    dif_pos (show decide (∀ vs, decide (typed_instance O Q fuel env ps vs body =
      .Ok (.BoolV true)) = true) = true by simpa using h)]

/-- A Boolean quantifier is `false` at an instance that is `false`, and `true` where all its
instances are. -/
theorem bool_forall_inv (hO : O.Sound) {Q : Program} {fuel : Int} {env : Env}
    {ps : List Param} {body : Expr} {v : Value}
    (h : O.bool_forall_result Q fuel env ps body = .Ok v) :
    0 < fuel ∧ ((v = .BoolV false ∧ ∃ vs, typed_instance O Q fuel env ps vs body =
      .Ok (.BoolV false)) ∨
      (v = .BoolV true ∧ ∀ vs, typed_instance O Q fuel env ps vs body = .Ok (.BoolV true))) := by
  rw [hO.bool_forall_result] at h
  split at h
  · cases h
  refine ⟨by omega, ?_⟩
  split at h
  · next hA => cases h; exact .inl ⟨rfl, by simpa using hA⟩
  split at h
  · cases h
  split at h
  · next hC => cases h; exact .inr ⟨rfl, by simpa using hC⟩
  · cases h


/-- The typing at a fuel of one parameter whose type is typed at a fuel as by the oracle. -/
theorem params_typed_one {Q : Program} {fuel : Int} {env : Env} {x : Id} {T : Ty}
    (hO : O.Sound) (hT : ∀ v, O.typed_at Q fuel env v T = .Ok (O.has_type Q env v T))
    (vs : List Value) :
    O.params_typed_at Q fuel env vs [.Param x T] =
      .Ok (O.params_have_types Q env vs [.Param x T]) := by
  have : ∃ b, O.params_typed_at Q fuel env vs [.Param x T] = .Ok b := by
    cases vs with
    | nil => rw [hO.params_typed_at]; exact ⟨_, rfl⟩
    | cons v rest =>
      rw [hO.params_typed_at]
      simp only []
      rw [hT v]
      cases rest <;> rw [hO.params_typed_at] <;> simp only [and_then_ok_ok] <;> exact ⟨_, rfl⟩
  obtain ⟨b, h⟩ := this
  rw [h, Inox.Bridge.params_typed_at_sound hO h]

/-- Integers and Booleans are typed at a fuel as by the oracle. -/
theorem typed_at_prim {Q : Program} {fuel : Int} {env : Env} {T : Ty} (hO : O.Sound)
    (hT : T = .IntegerType ∨ T = .BooleanType) (v : Value) :
    O.typed_at Q fuel env v T = .Ok (O.has_type Q env v T) := by
  rcases hT with rfl | rfl <;> rw [hO.typed_at, hO.has_type _ _ _ _ (by wf_leaf)]

end Inox.Typing
