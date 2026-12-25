/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.RenameLam
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Lambdas that the operands of an extensional equality become

A call that returns a lambda gives its closure over the arguments of the call. Inox evaluates such a
call, where the arguments are literals, to the lambda with the literals in the place of the parameters,
as `k(1)` to `y => y + 1` for a `k(x)` of the body `y => y + x`. The closure of that lambda captures
nothing, so it is another value, which the extensional equality compares as the first one: it has the
same results at the same arguments, whatever the oracle answers (`apply_lamLit`), so that the questions
of the extensional equalities of the two are determined alike (`AppSame`, `ext_equal_same`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Steps.Quant Inox.Steps.Drop Inox.Scoped Inox.Merged
open Inox.Steps.RenameLam
open Inox.Lowered (exprEq exprEq_eq)

/-- The value of a literal. -/
def litV : Expr → Option Value
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .StringLiteral s => some (.StringV s)
  | .CharLiteral c => some (.CharV c)
  | .BVLiteral s w x => some (.BVV s w x)
  | .UnitLiteral => some .UnitV
  | _ => none

/-- `e` with the expressions of the pairs `σ` in the place of their variables, one after the other. -/
def substsE : List (Id × Expr) → Expr → Option Expr
  | [], e => some e
  | (x, w) :: σ, e => (subst x w 1000 e).bind (substsE σ)

/-- The lambda of the parameters `ps'` and the body `b'` is that of `ps` and `b` with its parameters
renamed and with the literals of `σ` in the place of the variables that it captures. -/
def lamLit (σ : List (Id × Expr)) (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  let xs := param_ids ps
  let ys := param_ids ps'
  let C := capsOf ps b
  ys.length == xs.length && Inox.Lowered.tysEqB (param_types ps') (param_types ps) &&
    decide xs.Nodup && decide ys.Nodup && ys.all (fun y => !xs.contains y && !C.contains y) &&
    C.all (fun x => ((σ.lookup x).bind litV).isSome) &&
    ((substs (xs.zip ys) b).bind (substsE (C.map fun x => (x, (σ.lookup x).getD .UnitLiteral)))).any
      (fun e => exprEq 1000 e b') &&
    inScope (xs ++ C) b && inScope ys b' && C.all (fun x => occurs_free x (.Lambda ps b))

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

theorem litV_eval {w : Expr} {v : Value} (h : litV w = some v) (env : Env) :
    eval_with O qa P true n env w = .Ok v := by
  cases w <;> simp only [litV, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rw [eval_with]

theorem litV_feval {A : Asm} {G : Graph} {w : Expr} {v : Value} (h : litV w = some v) (env : Env) :
    fevalA A G O P n env w = .Ok v := by
  cases w <;> simp only [litV, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rw [fevalA]

theorem litV_list {A : Asm} {G : Graph} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    es.mapM litV = some vs → feval_listA A G O P n env es = .Ok vs
  | [], vs, h => by simp at h; subst h; rw [feval_listA]
  | e :: es, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, ws, hw, rfl⟩ := h
    rw [feval_listA, litV_feval hv, litV_list hw]

/-- The parameters of a call with literal arguments have the values of the literals. -/
theorem litV_lookup : ∀ {ids : List Id} {es : List Expr} {vs : List Value} {bs : List Binding},
    es.mapM litV = some vs → bind_all ids vs = .Ok bs → ∀ {x : Id} {w : Expr},
      (ids.zip es).lookup x = some w → ∃ v, litV w = some v ∧ lookup_var bs x = .Ok v
  | [], _, _, _, _, _, x, w, hl => by simp at hl
  | _ :: _, [], _, _, _, _, x, w, hl => by simp at hl
  | i :: ids, e :: es, vs, bs, h, hb, x, w, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, ws, hw, rfl⟩ := h
    simp only [bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      simp only [List.zip_cons_cons, List.lookup_cons] at hl
      simp only [lookup_var]
      by_cases hx : x = i
      · subst hx
        simp only [beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        exact ⟨v, hv, by simp⟩
      · rw [show (x == i) = false by simpa using hx] at hl
        obtain ⟨u, hu, hxu⟩ := litV_lookup hw hb' hl
        exact ⟨u, hu, by simpa [show ¬ i = x from fun h => hx h.symm, hx] using hxu⟩
    · cases hb
    · cases hb

theorem substsE_eval {env : Env} : ∀ (σ : List (Id × Expr)),
    (∀ p ∈ σ, eval_with O qa P true n env (.Variable p.1) = eval_with O qa P true n env p.2) →
    ∀ e e', substsE σ e = some e' → eval_with O qa P true n env e = eval_with O qa P true n env e'
  | [], _, e, e', h => by simp [substsE] at h; subst h; rfl
  | (x, w) :: σ, hp, e, e', h => by
    simp only [substsE] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [esubst_eval (x := x) (w := w) (fun y => by
      by_cases hy : y = x
      · subst hy; rw [ite_eq_left rfl]; exact hp _ (.head _)
      · rw [ite_eq_right hy]) 1000 e e1 h1]
    exact substsE_eval σ (fun p hm => hp p (.tail _ hm)) e1 e' h2

/-- The closure of a lambda whose captured variables have the values of literals, and that of the
lambda with the literals in their place, have the same results at the same arguments. -/
theorem apply_lamLit (hO : O.Sound) {σ : List (Id × Expr)} {ps ps' : List Param} {b b' : Expr}
    (h : lamLit σ ps b ps' b' = true) {tys tys' : List TypeBinding} {bs vs : List Binding}
    (hσ : ∀ x w, σ.lookup x = some w → ∃ v, litV w = some v ∧ lookup_var bs x = .Ok v)
    (ws : List Value) (r : Value) :
    apply_with O qa P true n (.ClosureV ps b (capture (.Env tys bs) (.Lambda ps b))) ws = .Ok r ↔
      apply_with O qa P true n (.ClosureV ps' b' (.Env tys' vs)) ws = .Ok r := by
  unfold lamLit at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hly, -⟩, hnd⟩, hnd'⟩, hdis⟩, hlit⟩, hsb⟩, hsc⟩, hsc'⟩, hfr⟩ := h
  replace hdis : ∀ y ∈ param_ids ps', y ∉ param_ids ps ∧ y ∉ capsOf ps b := fun y hy => by
    simpa using hdis y hy
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] bs)) x = lookup_var bs x :=
    fun x hx => Inox.Canon.lookup_sort_trim (by simpa using hfr x hx) bs
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] bs) = vs1 at hv1
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  by_cases hl : ws.length = (param_ids ps).length
  · obtain ⟨cs, hcs⟩ := bind_of_length (param_ids ps) ws hl
    obtain ⟨cs', hcs'⟩ := bind_of_length (param_ids ps') ws (by rw [hly]; exact hl)
    simp only [hcs, hcs']
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have hk' : bkeys cs' = param_ids ps' := bind_all_keys hcs'
    cases hs : (substs ((param_ids ps).zip (param_ids ps')) b).bind
        (substsE ((capsOf ps b).map fun x => (x, (σ.lookup x).getD .UnitLiteral))) with
    | none => simp [hs] at hsb
    | some e2 =>
    have he : exprEq 1000 e2 b' = true := by simpa [hs] using hsb
    obtain ⟨e1, hs1, hs2⟩ := Option.bind_eq_some_iff.mp hs
    rw [← exprEq_eq _ _ _ he] at hsc' ⊢
    -- the body has its value where the new parameters have theirs too
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc
      (tys := env_types (.Env tys vs1)) (tys' := tys) (vs := append_env cs vs1)
      (vs' := append_env cs (append_env cs' vs1))
      (fun x hx => by
        rw [← hk] at hx
        exact lookup_append_eq (X := capsOf ps b) (fun y hy =>
          (Inox.Steps.Drop.lookup_append_out cs' vs1 y (by
            rw [hk']; exact fun hm => (hdis y hm).2 hy)).symm) cs x hx) r
    -- the parameters have the values of the new ones
    have h2 : eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs1))) b =
        eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs1))) e1 := by
      refine esubsts_eval _ (fun p hq => ?_) b e1 hs1
      simp only [env_vars]
      obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [← hl]) (by rw [hly, ← hl]) hq
      have hp2 : p.2 ∉ param_ids ps := (hdis p.2 (List.of_mem_zip hq).2).1
      rw [lookup_bind_mem _ hcs hnd hw1, Inox.Steps.Drop.lookup_append_out cs _ _
        (by rw [hk]; exact hp2), lookup_bind_mem _ hcs' hnd' hw2]
    -- and the captured variables those of the literals
    have h3 : eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs1))) e1 =
        eval_with O qa P true (n - 1) (.Env tys (append_env cs (append_env cs' vs1))) e2 := by
      refine substsE_eval _ (fun p hp => ?_) e1 e2 hs2
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hlit x hx)
      obtain ⟨w, hw, hwu⟩ := Option.bind_eq_some_iff.mp hu
      obtain ⟨u', hu', hxu⟩ := hσ x w hw
      rw [hw, Option.getD_some, litV_eval hu', eval_with]
      simp only [env_vars]
      rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact not_mem_capsOf hx),
        Inox.Steps.Drop.lookup_append_out cs' _ _ (by
          rw [hk']; exact fun hm => (hdis x hm).2 hx), hv1 x hx, hxu]
    -- the new body reads its parameters only
    have h4 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hsc' (tys := tys)
      (tys' := env_types (.Env tys' vs))
      (vs := append_env cs (append_env cs' vs1)) (vs' := append_env cs' vs) (fun x hx => by
        rw [Inox.Steps.Drop.lookup_append_out cs _ _ (by rw [hk]; exact (hdis x hx).1)]
        rw [← hk'] at hx
        exact lookup_append_eq (X := []) (fun _ h => by simp at h) cs' x (List.mem_append_left _ hx)) r
    simp only [env_types] at h1 h4
    rw [h1, h2, h3, h4]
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

end

/-- The operand `t'` is a lambda that the extensional equality compares as `t`: `t` is a call with
literal arguments of a function of this lambda up to the arguments (`lamLit`), or a lambda that it
renames (`lamRenS`). -/
def operandLam (fns : List FunDef) (t t' : Expr) : Bool :=
  match t, t' with
  | .FunctionInvocation f [] args, .Lambda ps' b' =>
    match lookup_fun fns f, args.mapM litV with
    | .Ok (.FunDef _ [] xs _ _ (.Lambda ps b)), some _ => lamLit (xs.zip args) ps b ps' b'
    | _, _ => false
  | .Lambda ps b, .Lambda ps' b' => lamRenS [] ps b ps' b'
  | _, _ => false

/-- Where the one operand has a value, the other has one that the extensional equality compares
alike. -/
theorem operandLam_same {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {A : Asm} {t t' : Expr} (h : operandLam fns t t' = true) {fuel : Int} {vars : List Binding}
    {v : Value} (hv : fevalA A noGraph O (.Program fns cs ss is eqm ft) fuel (.Env [] vars) t = .Ok v) :
    ∃ v', fevalA A noGraph O (.Program fns cs ss is eqm ft) fuel (.Env [] vars) t' = .Ok v' ∧
      AppSame O (.Program fns cs ss is eqm ft) v v' := by
  unfold operandLam at h
  split at h
  · next f args ps' b' =>
    split at h
    · next g xs Ts U ps b vals hf hvals =>
      rw [fevalA, litV_list hvals] at hv
      simp only at hv
      rw [fcallA] at hv
      split at hv
      · cases hv
      simp only [hf] at hv
      split at hv
      · next bs hb =>
        rw [fevalA] at hv
        cases hv
        refine ⟨_, by rw [fevalA], .inr ⟨ps, b, _, ps', b', _, rfl, rfl, ?_, ?_, fun qa n ws r => ?_⟩⟩
        · unfold lamLit at h
          simp only [Bool.and_eq_true] at h
          exact (Inox.Lowered.tysEqB_eq h.1.1.1.1.1.1.1.1.2).symm
        · simp only [capture, env_types, bind_types]
        · exact apply_lamLit hO h (fun x w hx => litV_lookup hvals hb hx) ws r
      · cases hv
      · cases hv
    · cases h
  · next ps b ps' b' =>
    rw [fevalA] at hv ⊢
    cases hv
    exact ⟨_, rfl, .inr ⟨ps, b, _, ps', b', _, rfl, rfl, lamRenS_types h, rfl, fun qa n ws r =>
      apply_lamRenS hO h (fun p hp => by simp at hp) ws r⟩⟩
  · cases h

end Inox.Joined
