/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeSubst
public import Inox.Intended
import all Inox.Semantics

@[expose] public section


/-!
# Closures at an instance of their type parameters

A lambda whose types name the type parameters `X`, such as one of the body of a function of these
parameters, has closures whose environments bind the parameters to the types of an instance.
Where these resolve to the types that `σ` gives, without refinements, such a closure is equivalent
to that of the lambda with these types in place of the parameters, in an environment that binds
none (`ev_inst_clo`).
-/

namespace Inox.TypeSubst

open Inox.Semantics Inox.Equivalent Inox.Semantics.Intended

/-- The substitution that replaces each type parameter but those of `X` by the unit type: an
expression that it leaves alone names no type parameter but those of `X`. -/
def outS (X : Id → Bool) : Id → Option Ty := fun x => if X x then none else some .UnitType

section
variable {X : Id → Bool} {σ : Id → Option Ty} {tys1 tys2 : List TypeBinding}

theorem inst_exprs : ∀ (es : List Expr) (rho : List IdPair), esubsts (outS X) es = es →
    (∀ e ∈ es, esubst (outS X) e = e → ∀ rho,
      pair_expr tys1 tys2 rho e (esubst σ e) = pair_expr tys1 tys1 rho e e) →
    pair_exprs tys1 tys2 rho es (esubsts σ es) = pair_exprs tys1 tys1 rho es es
  | [], _, _, _ => by simp only [esubsts, pair_exprs]
  | e :: es, rho, hs, h => by
    simp only [esubsts, List.cons.injEq] at hs
    simp only [esubsts, pair_exprs]
    rw [h e List.mem_cons_self hs.1 rho,
      inst_exprs es rho hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem inst_types : ∀ (ts : List Ty) (rho : List IdPair), dsubsts (outS X) ts = ts →
    (∀ t ∈ ts, dsubst (outS X) t = t → ∀ rho,
      pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) →
    pair_types tys1 tys2 rho ts (dsubsts σ ts) = pair_types tys1 tys1 rho ts ts
  | [], _, _, _ => by simp only [dsubsts, pair_types]
  | t :: ts, rho, hs, h => by
    simp only [dsubsts, List.cons.injEq] at hs
    simp only [dsubsts, pair_types]
    rw [h t List.mem_cons_self hs.1 rho,
      inst_types ts rho hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem inst_params : ∀ (ps : List Param) (rho : List IdPair), psubst (outS X) ps = ps →
    (∀ x t, Param.Param x t ∈ ps → dsubst (outS X) t = t → ∀ rho,
      pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) →
    pair_params tys1 tys2 rho ps (psubst σ ps) = pair_params tys1 tys1 rho ps ps
  | [], _, _, _ => by simp only [psubst, pair_params]
  | .Param x t :: ps, rho, hs, h => by
    simp only [psubst, List.cons.injEq, Param.Param.injEq, true_and] at hs
    simp only [psubst, pair_params]
    rw [h x t List.mem_cons_self hs.1 rho,
      inst_params ps _ hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem inst_entries : ∀ (es : List ExprPair) (rho : List IdPair), epsubst (outS X) es = es →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (esubst (outS X) a = a → ∀ rho,
        pair_expr tys1 tys2 rho a (esubst σ a) = pair_expr tys1 tys1 rho a a) ∧
      (esubst (outS X) b = b → ∀ rho,
        pair_expr tys1 tys2 rho b (esubst σ b) = pair_expr tys1 tys1 rho b b)) →
    pair_entries tys1 tys2 rho es (epsubst σ es) = pair_entries tys1 tys1 rho es es
  | [], _, _, _ => by simp only [epsubst, pair_entries]
  | .ExprPair a b :: es, rho, hs, h => by
    simp only [epsubst, List.cons.injEq, ExprPair.ExprPair.injEq] at hs
    simp only [epsubst, pair_entries]
    have h1 := h a b List.mem_cons_self
    rw [h1.1 hs.1.1 rho, h1.2 hs.1.2 rho,
      inst_entries es rho hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

/-- Each type parameter of `X`, replaced by what `σ` gives it, matches as it matches itself. -/
def TSubOn (X : Id → Bool) (σ : Id → Option Ty) (tys1 tys2 : List TypeBinding) : Prop :=
  ∀ x, X x = true → pair_type tys1 tys2 [] (.TypeParameter x) (dsubst σ (.TypeParameter x)) =
    pair_type tys1 tys1 [] (.TypeParameter x) (.TypeParameter x)

set_option hygiene false in
/-- One step of `inst_all`: the subterms are smaller than `s`. -/
macro "inst_auto" : tactic => `(tactic| repeat' (first
  | exact ih.1 _ (by omega) (by assumption) _
  | exact ih.2 _ (by omega) (by assumption) _
  | exact inst_exprs _ _ (by assumption)
      fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact inst_types _ _ (by assumption)
      fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact inst_params _ _ (by assumption)
      fun x t ha => ih.2 t (by have := Equivalent.param_size ha; omega)
  | exact inst_entries _ _ (by assumption) fun a b ha =>
      ⟨ih.1 a (by have := Equivalent.pair_size_left ha; omega),
       ih.1 b (by have := Equivalent.pair_size_left ha; omega)⟩
  | apply join_congr
  | rfl))

theorem inst_all (hS : TSubOn X σ tys1 tys2) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → esubst (outS X) e = e → ∀ rho,
      pair_expr tys1 tys2 rho e (esubst σ e) = pair_expr tys1 tys1 rho e e) ∧
    (∀ t : Ty, sizeOf t < s → dsubst (outS X) t = t → ∀ rho,
      pair_type tys1 tys2 rho t (dsubst σ t) = pair_type tys1 tys1 rho t t) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs he rho
      cases e <;> simp at hs <;> simp only [esubst] at he <;> (try injections) <;>
        simp only [esubst] <;> unfold pair_expr <;> simp only [bind_pairs_psubst] <;> inst_auto
    · intro t hs ht rho
      by_cases htp : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := htp
        have hx : X x = true := by
          cases hx : X x with
          | true => rfl
          | false => simp [dsubst, outS, hx] at ht
        rw [Equivalent.pair_type_tp_left tys1 tys2 rho [], hS x hx]
        exact Equivalent.pair_type_tp_left _ _ _ _ _ _
      have ht' : ∀ x, t ≠ .TypeParameter x := fun x h => htp ⟨x, h⟩
      rw [Equivalent.pair_type_shape ht' (Equivalent.not_bound (dsubst_not_tp ht')),
        Equivalent.pair_type_shape ht' (Equivalent.not_bound ht')]
      cases t <;> simp at hs <;> (try exact absurd ⟨_, rfl⟩ htp) <;>
        simp only [dsubst] at ht <;> (try injections) <;> simp only [dsubst] <;>
        unfold pair_shape <;> dsimp only <;>
        (try simp only [bind_pairs_psubst, bind_pairs_seq_psubst]) <;> inst_auto

end

/-! ## Types without refinements match what they resolve to -/

/-- A type without its refinements is no refinement. -/
theorem erase_ne_refine (t : Ty) {x : Id} {u : Ty} {p : Expr} : erase t ≠ .RefinementType x u p := by
  suffices h : ∀ n (t : Ty), sizeOf t < n → erase t ≠ .RefinementType x u p from
    h _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t ht
    cases t
    case RefinementType y b q => rw [erase]; exact ih b (by simp at ht; omega)
    all_goals (unfold erase; intro h; cases h)

/-- A type matches what it resolves to in `tys`, in an environment that binds nothing, where this
has no refinements, and it matches itself. -/
theorem pair_resolved : ∀ (n : Nat) (tys : List TypeBinding), sizeOf tys < n → ∀ m : Nat,
    (∀ t : Ty, sizeOf t < m → erase (resolveT tys t) = resolveT tys t →
      pair_type tys [] [] t (resolveT tys t) = some [] ∧ pair_type tys tys [] t t = some []) ∧
    (∀ ts : List Ty, sizeOf ts < m → erase_all (resolveA tys ts) = resolveA tys ts →
      pair_types tys [] [] ts (resolveA tys ts) = some [] ∧ pair_types tys tys [] ts ts = some [])
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, tys, hn, m + 1 => by
    have ih := pair_resolved (n + 1) tys hn m
    refine ⟨fun t ht he => ?_, fun ts hts he => ?_⟩
    · by_cases htp : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := htp
        cases hl : lookup_type tys x with
        | none =>
          rw [resolveT_tp_none hl, pair_type_unbound _ hl (by simp [lookup_type]),
            pair_type_unbound _ hl hl]
          simp [pairs_if]
        | some bd =>
          obtain ⟨a, u, uenv⟩ := bd
          have hs := Inox.Equivalent.lookup_type_size hl
          rw [resolveT_tp_some hl] at he ⊢
          obtain ⟨h1, h2⟩ := (pair_resolved n uenv (by omega) (sizeOf u + 1)).1 u (Nat.lt_succ_self _) he
          rw [pair_type_bound _ hl hl, h2, pair_type_unfold,
            ite_eq_left (Equivalent.bound_iff.2 ⟨_, _, _, hl⟩), bound_nil]
          simp only [Bool.false_eq_true, ite_false]
          rw [unfold_left_eq, hl]
          dsimp only
          rw [h1]
          exact ⟨rfl, rfl⟩
      have ht' : ∀ x, t ≠ .TypeParameter x := fun x h => htp ⟨x, h⟩
      rw [pair_type_shape ht' (bound_nil _), pair_type_shape ht' (not_bound ht')]
      cases t <;> simp at ht <;> (try exact absurd ⟨_, rfl⟩ htp) <;>
        simp only [resolveT, erase, Ty.TupleType.injEq, Ty.SetType.injEq, Ty.BagType.injEq,
          Ty.MapType.injEq, Ty.FunctionType.injEq, Ty.ADTType.injEq, true_and, reduceCtorEq] at he ⊢ <;>
        (try (refine ⟨?_, ?_⟩ <;> simp [pair_shape, pairs_if] <;> done))
      case RefinementType x b p =>
        exact absurd he (erase_ne_refine _)
      case TupleType ts | ADTType s ts =>
        obtain ⟨h1, h2⟩ := ih.2 ts (by omega) he
        simp [pair_shape, h1, h2]
      case SetType u | BagType u =>
        obtain ⟨h1, h2⟩ := ih.1 u (by omega) he
        simp [pair_shape, h1, h2]
      case MapType u w =>
        obtain ⟨h1, h2⟩ := ih.1 u (by omega) he.1
        obtain ⟨h3, h4⟩ := ih.1 w (by omega) he.2
        simp [pair_shape, h1, h2, h3, h4, join_pairs]
      case FunctionType ts u =>
        obtain ⟨h1, h2⟩ := ih.2 ts (by omega) he.1
        obtain ⟨h3, h4⟩ := ih.1 u (by omega) he.2
        simp [pair_shape, h1, h2, h3, h4, join_pairs]
    · cases ts with
      | nil => simp [resolveA, pair_types]
      | cons t ts =>
        simp only [resolveA, erase_all, List.cons.injEq] at he ⊢
        simp only [List.cons.sizeOf_spec] at hts
        obtain ⟨h1, h2⟩ := ih.1 t (by omega) he.1
        obtain ⟨h3, h4⟩ := ih.2 ts (by omega) he.2
        simp [pair_types, h1, h2, h3, h4, join_pairs]

/-! ## The variables of a substituted expression -/

theorem param_ids_psubst (σ : Id → Option Ty) : ∀ ps : List Param,
    param_ids (psubst σ ps) = param_ids ps
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, param_ids, param_ids_psubst σ ps]

section
variable {z : Id} {σ : Id → Option Ty}

theorem occ_exprs : ∀ es : List Expr,
    (∀ e ∈ es, occurs_free z (esubst σ e) = occurs_free z e) →
    occurs_free_exprs z (esubsts σ es) = occurs_free_exprs z es
  | [], _ => by simp only [esubsts]
  | e :: es, h => by
    simp only [esubsts, occurs_free_exprs]
    rw [h e List.mem_cons_self, occ_exprs es fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem occ_types : ∀ ts : List Ty,
    (∀ t ∈ ts, occurs_free_type z (dsubst σ t) = occurs_free_type z t) →
    occurs_free_types z (dsubsts σ ts) = occurs_free_types z ts
  | [], _ => by simp only [dsubsts]
  | t :: ts, h => by
    simp only [dsubsts, occurs_free_types]
    rw [h t List.mem_cons_self, occ_types ts fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem occ_params : ∀ ps : List Param,
    (∀ x t, Param.Param x t ∈ ps → occurs_free_type z (dsubst σ t) = occurs_free_type z t) →
    occurs_free_params z (psubst σ ps) = occurs_free_params z ps
  | [], _ => by simp only [psubst]
  | .Param x t :: ps, h => by
    simp only [psubst, occurs_free_params]
    rw [h x t List.mem_cons_self, occ_params ps fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem occ_entries : ∀ es : List ExprPair,
    (∀ a b, ExprPair.ExprPair a b ∈ es → occurs_free z (esubst σ a) = occurs_free z a ∧
      occurs_free z (esubst σ b) = occurs_free z b) →
    occurs_free_entries z (epsubst σ es) = occurs_free_entries z es
  | [], _ => by simp only [epsubst]
  | .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    simp only [epsubst, occurs_free_entries]
    rw [h1.1, h1.2, occ_entries es fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

/-- Types without free variables in place of type parameters keep the variables of an
expression. -/
theorem occ_all (hσ : ∀ x u, σ x = some u → occurs_free_type z u = false) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → occurs_free z (esubst σ e) = occurs_free z e) ∧
    (∀ t : Ty, sizeOf t < s → occurs_free_type z (dsubst σ t) = occurs_free_type z t) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    have hE : ∀ es : List Expr, sizeOf es < s + 1 →
        occurs_free_exprs z (esubsts σ es) = occurs_free_exprs z es := fun es hs =>
      occ_exprs es fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hT : ∀ ts : List Ty, sizeOf ts < s + 1 →
        occurs_free_types z (dsubsts σ ts) = occurs_free_types z ts := fun ts hs =>
      occ_types ts fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hP : ∀ ps : List Param, sizeOf ps < s + 1 →
        occurs_free_params z (psubst σ ps) = occurs_free_params z ps := fun ps hs =>
      occ_params ps fun x t ha => ih.2 t (by have := Equivalent.param_size ha; omega)
    have hN : ∀ es : List ExprPair, sizeOf es < s + 1 →
        occurs_free_entries z (epsubst σ es) = occurs_free_entries z es := fun es hs =>
      occ_entries es fun a b ha =>
        ⟨ih.1 a (by have := Equivalent.pair_size_left ha; omega),
         ih.1 b (by have := Equivalent.pair_size_left ha; omega)⟩
    constructor
    · intro e hs
      cases e <;> simp at hs <;> simp only [esubst, occurs_free, param_ids_psubst] <;>
        simp (disch := omega) only [ih.1, ih.2, hE, hT, hP, hN]
    · intro t hs
      cases t
      case TypeParameter x =>
        simp only [dsubst]
        cases h : σ x with
        | none => rfl
        | some u => simp only [hσ x u h, occurs_free_type]
      all_goals
        simp at hs; simp only [dsubst, occurs_free_type, param_ids_psubst]
      all_goals
        simp (disch := omega) only [ih.1, ih.2, hT, hP]

end

mutual
/-- Types without their refinements have no variables. -/
theorem occ_erase (z : Id) : ∀ t : Ty, occurs_free_type z (erase t) = false
  | .TypeParameter _ | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    simp only [erase, occurs_free_type]
  | .TupleType ts | .ADTType _ ts => by simp only [erase, occurs_free_type, occ_erase_all z ts]
  | .SetType u | .BagType u => by simp only [erase, occurs_free_type, occ_erase z u]
  | .MapType u w => by simp only [erase, occurs_free_type, occ_erase z u, occ_erase z w, Bool.or_self]
  | .FunctionType ts u => by
    simp only [erase, occurs_free_type, occ_erase_all z ts, occ_erase z u, Bool.or_self]
  | .RefinementType _ b _ => by simp only [erase, occ_erase z b]
  | .PiType ps u => by
    simp only [erase, occurs_free_type, occ_erase_params z ps, occ_erase z u, Bool.or_self]
  | .SigmaType ps u => by
    simp only [erase, occurs_free_type]
    exact occ_append z _ _ (occ_erase_params z ps) (by
      simp only [occurs_free_types, occ_erase z u, Bool.or_self])
theorem occ_erase_all (z : Id) : ∀ ts : List Ty, occurs_free_types z (erase_all ts) = false
  | [] => by simp only [erase_all, occurs_free_types]
  | t :: ts => by
    simp only [erase_all, occurs_free_types, occ_erase z t, occ_erase_all z ts, Bool.or_self]
theorem occ_erase_params (z : Id) : ∀ ps : List Param, occurs_free_types z (erase_params ps) = false
  | [] => by simp only [erase_params, occurs_free_types]
  | .Param _ t :: ps => by
    simp only [erase_params, occurs_free_types, occ_erase z t, occ_erase_params z ps, Bool.or_self]
theorem occ_append (z : Id) : ∀ ts us : List Ty, occurs_free_types z ts = false →
    occurs_free_types z us = false → occurs_free_types z (append_types ts us) = false
  | [], _, _, h => by simpa only [append_types] using h
  | t :: ts, us, h1, h2 => by
    simp only [occurs_free_types, Bool.or_eq_false_iff] at h1
    simp only [append_types, occurs_free_types, h1.1, occ_append z ts us h1.2 h2, Bool.or_self]
end

/-- `occ_all`, where the types have no refinements. -/
theorem occ_inst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → erase u = u) (z : Id) (e : Expr) :
    occurs_free z (esubst σ e) = occurs_free z e :=
  (occ_all (fun x u h => by rw [← hσ x u h]; exact occ_erase z u) _).1 e (Nat.lt_succ_self _)

/-! ## Substitutions that agree on the type parameters of an expression -/

section
variable {X : Id → Bool} {σ1 σ2 : Id → Option Ty}

theorem congr_exprs : ∀ es : List Expr, esubsts (outS X) es = es →
    (∀ e ∈ es, esubst (outS X) e = e → esubst σ1 e = esubst σ2 e) →
    esubsts σ1 es = esubsts σ2 es
  | [], _, _ => by simp only [esubsts]
  | e :: es, hs, h => by
    simp only [esubsts, List.cons.injEq] at hs
    simp only [esubsts]
    rw [h e List.mem_cons_self hs.1, congr_exprs es hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem congr_types : ∀ ts : List Ty, dsubsts (outS X) ts = ts →
    (∀ t ∈ ts, dsubst (outS X) t = t → dsubst σ1 t = dsubst σ2 t) →
    dsubsts σ1 ts = dsubsts σ2 ts
  | [], _, _ => by simp only [dsubsts]
  | t :: ts, hs, h => by
    simp only [dsubsts, List.cons.injEq] at hs
    simp only [dsubsts]
    rw [h t List.mem_cons_self hs.1, congr_types ts hs.2 fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem congr_params : ∀ ps : List Param, psubst (outS X) ps = ps →
    (∀ x t, Param.Param x t ∈ ps → dsubst (outS X) t = t → dsubst σ1 t = dsubst σ2 t) →
    psubst σ1 ps = psubst σ2 ps
  | [], _, _ => by simp only [psubst]
  | .Param x t :: ps, hs, h => by
    simp only [psubst, List.cons.injEq, Param.Param.injEq, true_and] at hs
    simp only [psubst]
    rw [h x t List.mem_cons_self hs.1,
      congr_params ps hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem congr_entries : ∀ es : List ExprPair, epsubst (outS X) es = es →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (esubst (outS X) a = a → esubst σ1 a = esubst σ2 a) ∧
      (esubst (outS X) b = b → esubst σ1 b = esubst σ2 b)) →
    epsubst σ1 es = epsubst σ2 es
  | [], _, _ => by simp only [epsubst]
  | .ExprPair a b :: es, hs, h => by
    simp only [epsubst, List.cons.injEq, ExprPair.ExprPair.injEq] at hs
    have h1 := h a b List.mem_cons_self
    simp only [epsubst]
    rw [h1.1 hs.1.1, h1.2 hs.1.2,
      congr_entries es hs.2 fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

/-- Substitutions that give the type parameters of an expression the same types give the same
expression. -/
theorem congr_all (hσ : ∀ x, X x = true → (σ1 x).getD (.TypeParameter x) =
    (σ2 x).getD (.TypeParameter x)) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → esubst (outS X) e = e → esubst σ1 e = esubst σ2 e) ∧
    (∀ t : Ty, sizeOf t < s → dsubst (outS X) t = t → dsubst σ1 t = dsubst σ2 t) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    have hE : ∀ es : List Expr, sizeOf es < s + 1 → esubsts (outS X) es = es →
        esubsts σ1 es = esubsts σ2 es := fun es hs hx =>
      congr_exprs es hx fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hT : ∀ ts : List Ty, sizeOf ts < s + 1 → dsubsts (outS X) ts = ts →
        dsubsts σ1 ts = dsubsts σ2 ts := fun ts hs hx =>
      congr_types ts hx fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hP : ∀ ps : List Param, sizeOf ps < s + 1 → psubst (outS X) ps = ps →
        psubst σ1 ps = psubst σ2 ps := fun ps hs hx =>
      congr_params ps hx fun x t ha => ih.2 t (by have := Equivalent.param_size ha; omega)
    have hN : ∀ es : List ExprPair, sizeOf es < s + 1 → epsubst (outS X) es = es →
        epsubst σ1 es = epsubst σ2 es := fun es hs hx =>
      congr_entries es hx fun a b ha =>
        ⟨ih.1 a (by have := Equivalent.pair_size_left ha; omega),
         ih.1 b (by have := Equivalent.pair_size_left ha; omega)⟩
    constructor
    · intro e hs he
      cases e <;> simp at hs <;> simp only [esubst] at he <;> (try injections) <;>
        simp only [esubst] <;> congr 1 <;>
        first
        | exact ih.1 _ (by omega) (by assumption)
        | exact ih.2 _ (by omega) (by assumption)
        | exact hE _ (by omega) (by assumption)
        | exact hT _ (by omega) (by assumption)
        | exact hP _ (by omega) (by assumption)
        | exact hN _ (by omega) (by assumption)
    · intro t hs ht
      cases t
      case TypeParameter x =>
        have hx : X x = true := by
          cases hx : X x with
          | true => rfl
          | false => simp [dsubst, outS, hx] at ht
        have := hσ x hx
        simp only [dsubst]
        cases h1 : σ1 x <;> cases h2 : σ2 x <;> simp_all
      all_goals
        simp at hs; simp only [dsubst] at ht; (try injections); simp only [dsubst]
      all_goals
        congr 1 <;>
        first
        | exact ih.1 _ (by omega) (by assumption)
        | exact ih.2 _ (by omega) (by assumption)
        | exact hT _ (by omega) (by assumption)
        | exact hP _ (by omega) (by assumption)

end

/-! ## Closures of an instance -/

/-- The types that `Θ` gives type parameters, as a substitution. -/
abbrev instS (Θ : List (Id × Ty)) : Id → Option Ty := fun x => Θ.lookup x

/-- The type parameters to which `Θ` gives types. -/
def domS (Θ : List (Id × Ty)) (x : Id) : Bool := (Θ.lookup x).isSome

theorem tsubOn_of {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) :
    TSubOn (domS Θ) (instS Θ) tys [] := fun x hx => by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
  have h := hr x u hu
  obtain ⟨h1, h2⟩ := (pair_resolved _ tys (Nat.lt_succ_self _) _).1 (.TypeParameter x)
    (Nat.lt_succ_self _) (by rw [h]; exact he x u hu)
  simp only [dsubst, instS, hu]
  rw [h2, ← h, h1]

/-- A closure of a lambda whose type parameters `Θ` gives the types that the type environment of
the closure gives them, without refinements, is equivalent to that of the lambda with these types in
their place, over the same values and in an environment that binds no type. -/
theorem ev_inst_clo {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {ps : List Param} {b : Expr}
    (hp : psubst (outS (domS Θ)) ps = ps) (hb : esubst (outS (domS Θ)) b = b)
    (vars : List Binding) :
    EV (.ClosureV ps b (.Env tys vars))
      (.ClosureV (psubst (instS Θ) ps) (esubst (instS Θ) b) (.Env [] vars)) := by
  have hS := tsubOn_of hr he
  obtain ⟨xs, hx, dx⟩ := Equivalent.refl_params ps [] Equivalent.Diag.nil fun x t _ rho hd =>
    Equivalent.refl_type (Equivalent.TEq.self tys) hd t
  obtain ⟨ys, hy, dy⟩ :=
    Equivalent.refl_expr (Equivalent.TEq.self tys) (Equivalent.Diag.bind Equivalent.Diag.nil ps) b
  refine Equivalent.ev_closure (pairs := xs ++ ys) ?_ ?_
  · rw [inst_params ps [] hp fun x t _ => (inst_all hS _).2 t (Nat.lt_succ_self _),
      bind_pairs_psubst, (inst_all hS _).1 b (Nat.lt_succ_self _) hb, hx, hy]
    simp [join_pairs]
  · rw [Equivalent.captures_iff]
    intro x y hm
    have hxy : x = y := by
      rcases List.mem_append.1 hm with hm | hm
      · exact dx x y hm
      · exact dy x y hm
    subst hxy
    exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v

end Inox.TypeSubst
