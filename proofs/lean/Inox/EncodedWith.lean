/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
public import Inox.MonoWith
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The encoding and the evaluator of the oracle

The theorems of `Inox/Encoded.lean` and `Inox/EncodedBack.lean` are about the evaluator of the
checker (`fevalA`). The questions of the oracle are about its own evaluator (`eval_with O qa`),
which differs from it only on assumptions of propositions (`PropAssume`), which it reads from
the answers `qa`. This module shows both directions for that evaluator, for the encodings
without operations of bags: an encoded term evaluates where the term of the input does, to a
value that relates, and conversely, given answers to the assumptions of related propositions
that agree (`QaRel`). The proofs are those of `encodes_both` and `encodes_back`.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

section With
variable {qa qa' : Question → Bool} {O : Oracle} {Ps P : Program} {N : Names}
  {K : Value → Prop} {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- The bound on the fuel of an encoding without operations of bags, from those of its parts. -/
local macro "bnd" hu:ident : tactic => `(tactic| first
  | exact absurd $hu (by decide)
  | (subst $hu; (try simp only [eq_self_iff_true, true_implies, forall_const] at *); omega))

/-- The answers `qa` for the input and `qa'` for the encoded program to the assumptions of
propositions agree where the propositions relate: one is what the encoder makes of the other
and their variables have values that relate. -/
abbrev QaRel (qa qa' : Question → Bool) (O : Oracle) (Ps P : Program) (N : Names)
    (K : Value → Prop) (E : Value → Value → Bool) (T0 : Ty) (Ko : Value → Prop) (S : Sig) :
    Prop :=
  ∀ {Te : Ty} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te Γ p p' kp u →
    ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
      qa (.assumption_holds Ps (capture env p) p) =
          qa' (.assumption_holds P (capture env' p') p') ∧
        qa (.assumption_fails Ps (capture env p) p) =
          qa' (.assumption_fails P (capture env' p') p')

/-! The lemmas on evaluation of `Inox/PrimOp.lean`, `Inox/Encoded.lean`, `Inox/Bags.lean` and
`Inox/EncodedBack.lean`, for the evaluator of the oracle. -/

section Helpers
variable {Q : Program} {P' : Program} {O' : Oracle} {g g' : Bool} {fuel fuel' : Int} {env : Env}
open Inox.Prim

theorem rmA_okW {e : Expr} {m : RoundingMode} (h : eval_rm_with O qa P g fuel env e = .Ok m) :
    eval_with O qa P g fuel env e = .Ok (.RoundingModeV m) := by
  simp only [eval_rm_with] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

theorem intA_okW {e : Expr} {n : Int} (h : eval_int_with O qa P g fuel env e = .Ok n) :
    eval_with O qa P g fuel env e = .Ok (.IntV n) := by
  simp only [eval_int_with] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

/-- The operands of an operator that has a value have values. -/
theorem primOp_argsW {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK} {v : Value}
    (hp : PrimOp e e' es es' ks k) (he : eval_with O qa P g fuel env e = .Ok v) :
    ∃ ws, eval_list_with O qa P g fuel env es = .Ok ws := by
  cases hp <;> simp only [eval_with] at he <;> simp only [eval_list_with] <;>
    (repeat' split at he) <;>
    (try (cases he; done)) <;>
    simp_all [rmA_okW, intA_okW]


theorem listA_consW {e : Expr} {es : List Expr} {ws : List Value} :
    eval_list_with O qa P g fuel env (e :: es) = .Ok ws ↔
      ∃ w ws', eval_with O qa P g fuel env e = .Ok w ∧ eval_list_with O qa P g fuel env es = .Ok ws' ∧
        ws = w :: ws' := by
  rw [eval_list_with]
  constructor
  · intro h
    split at h
    · next w hw =>
      split at h
      · next ws' hws => cases h; exact ⟨w, ws', hw, hws, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · rintro ⟨w, ws', hw, hws, rfl⟩
    simp only [hw, hws]

theorem listA_nilW {ws : List Value} : eval_list_with O qa P g fuel env [] = .Ok ws ↔ ws = [] := by
  rw [eval_list_with]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

/-- An operator whose operands have the values of those of another has its value. -/
theorem primOp_congW {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : eval_list_with O qa P g fuel env es = .Ok ws)
    (h2 : eval_list_with O' qa' P' g' fuel' env' es' = .Ok ws)
    (he : eval_with O qa P g fuel env e = .Ok v) : eval_with O' qa' P' g' fuel' env' e' = .Ok v := by
  cases hp
  all_goals
    simp only [listA_consW, listA_nilW] at h1 h2
    (try casesm* ∃ _, _, _ ∧ _)
    subst_vars
    simp only [List.cons.injEq, and_true] at *
    (try casesm* _ ∧ _)
    subst_vars
    simp_all [eval_with, eval_rm_with, eval_int_with]

/-- The value of an operator is of the kind of its result. -/
theorem primOp_hasW {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK} {v : Value}
    (hp : PrimOp e e' es es' ks k) (he : eval_with O qa P g fuel env e = .Ok v) : k.Has v := by
  cases hp <;> simp only [eval_with, arith_plus, arith_minus, arith_times, arith_rem, arith_mod,
      arith_neg, arith_lt, arith_le, bv_binary, bv_cast, fp_binary, fp_rel, fp_class, fp_fma,
      fp_neg, fp_abs, fp_cast, fp_sqrt, fp_round_integral, real] at he <;>
    (repeat' split at he) <;> (try (cases he; done)) <;> (cases he) <;>
    simp [PrimK.Has, bv, bit_op]

end Helpers

theorem estr_ofW {O : Oracle} {P : Program} {fuel : Int} {env : Env} {a : Expr} {cs : List Int}
    (h : eval_string_with O qa P true fuel env a = .Ok cs) : eval_with O qa P true fuel env a = .Ok (.StringV cs) := by
  rw [eval_string_with] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem eint_ofW {O : Oracle} {P : Program} {fuel : Int} {env : Env} {a : Expr} {i : Int}
    (h : eval_int_with O qa P true fuel env a = .Ok i) : eval_with O qa P true fuel env a = .Ok (.IntV i) := by
  rw [eval_int_with] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem eval_set_okW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Value}
    (h : eval_set_with O qa Q true fuel env e = .Ok b) :
    eval_with O qa Q true fuel env e = .Ok b ∧ ∃ t xs, b = .SetV t xs := by
  rw [eval_set_with] at h
  split at h
  · next v hv =>
    split at h
    · next t xs => cases h; exact ⟨hv, t, xs, rfl⟩
    · cases h
  · cases h
  · cases h

theorem eval_tuple_invW {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : eval_with O qa Q true fuel env (.Tuple es) = .Ok (.TupleV vs)) :
    eval_list_with O qa Q true fuel env es = .Ok vs := by
  simp only [eval_with] at h
  split at h
  · next ws hws => cases h; exact hws
  · cases h
  · cases h

theorem construct_ctorW {Q : Program} {c s : Id} {fs : List (Id × Kind)} (h : CtorIn c s fs Q)
    (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    construct_with O qa Q true fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, _, hs⟩ := h
  rw [construct_with]
  simp only [hc, hs]

theorem sel_invW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {sel : Id} {v : Value}
    (h : eval_with O qa Q true fuel env (.ADTSelector e sel) = .Ok v) :
    ∃ w, eval_with O qa Q true fuel env e = .Ok w := by
  simp only [eval_with] at h
  split at h
  · next w hw => exact ⟨w, hw⟩
  · cases h
  · cases h


theorem sel_evalW {Q : Program} {c s : Id} {fs : List (Id × Kind)} (h : CtorIn c s fs Q)
    {fuel : Int} {env : Env} {e : Expr} {tps : List Ty} {vs : List Value}
    (he : eval_with O qa Q true fuel env e = .Ok (.ADTV c tps vs)) (sel : Id) :
    paramNames (fieldsOf Q c) = fs.map Prod.fst ∧
      eval_with O qa Q true fuel env (.ADTSelector e sel) = select_field (fieldsOf Q c) vs sel := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨params, tparams, hc, hp, hs⟩ := h
  exact ⟨by simp only [fieldsOf, hc, hp], by simp only [eval_with, he, hc, fieldsOf]⟩

theorem call_invW {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {v : Value} (hc : call_with O qa Q true fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      eval_with O qa Q true (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call_with] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem call_funW {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel) (tps : List Ty)
    (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    call_with O qa Q true fuel f tps tenv vs =
      eval_with O qa Q true (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [h, hbs]

theorem uninterp_invW {Q : Program} {f : Id} {tps tps0 : List Ty} {params : List Id}
    {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr} {v : Value}
    (hc : eval_with O qa Q true fuel env (.UninterpretedCall f tps es) = .Ok v) :
    ∃ vs, eval_list_with O qa Q true fuel env es = .Ok vs ∧ 0 < fuel ∧
      ∃ bs, bind_all params vs = .Ok bs ∧
        eval_with O qa Q true (fuel - 1) (Env.Env [] bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_interpretation is f tps0 = .Ok (.Interpretation f tps0 params body) := h
  rw [eval_with] at hc
  split at hc
  · next vs hvs =>
    by_cases hf : fuel ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
      cases hc
    · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
      simp only [hr, h] at hc
      split at hc
      · next bs hbs => exact ⟨vs, hvs, by omega, bs, hbs, hc⟩
      · cases hc
      · cases hc
  · cases hc
  · cases hc

theorem uninterp_funW {Q : Program} {f : Id} {tps tps0 : List Ty} {params : List Id}
    {body : Expr} (h : InterpIn f tps0 params body Q) {fuel : Int} {env : Env}
    (hr : erase_all (O.resolve_all (env_types env) tps) = tps0) {es : List Expr} {vs : List Value}
    (hvs : eval_list_with O qa Q true fuel env es = .Ok vs) (hf : 0 < fuel) {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    eval_with O qa Q true fuel env (.UninterpretedCall f tps es) =
      eval_with O qa Q true (fuel - 1) (Env.Env [] bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  have h : lookup_interpretation is f tps0 = .Ok (.Interpretation f tps0 params body) := h
  rw [eval_with, hvs]
  simp only []
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hr, h, hbs]

theorem eval_bool_okW {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : eval_bool_with O qa P true fuel env e = .Ok b) : eval_with O qa P true fuel env e = .Ok (.BoolV b) := by
  rw [eval_bool_with] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem bool_of_evalW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : eval_with O qa Q true fuel env e = .Ok (.BoolV b)) :
    eval_bool_with O qa Q true fuel env e = .Ok b := by
  simp only [eval_bool_with, h]

theorem tuple_of_listW {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : eval_list_with O qa Q true fuel env es = .Ok vs) :
    eval_with O qa Q true fuel env (.Tuple es) = .Ok (.TupleV vs) := by
  simp only [eval_with, h]

theorem list_of_tupleW {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {t : Value} (h : eval_with O qa Q true fuel env (.Tuple es) = .Ok t) :
    ∃ ts, eval_list_with O qa Q true fuel env es = .Ok ts ∧ t = .TupleV ts := by
  simp only [eval_with] at h
  split at h
  · next ws hws => cases h; exact ⟨ws, hws, rfl⟩
  · cases h
  · cases h

theorem str_of_evalW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {cs : List Int}
    (h : eval_with O qa Q true fuel env e = .Ok (.StringV cs)) :
    eval_string_with O qa Q true fuel env e = .Ok cs := by
  simp only [eval_string_with, h]

theorem int_of_evalW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {i : Int}
    (h : eval_with O qa Q true fuel env e = .Ok (.IntV i)) :
    eval_int_with O qa Q true fuel env e = .Ok i := by
  simp only [eval_int_with, h]

theorem set_of_evalW {Q : Program} {fuel : Int} {env : Env} {e : Expr} {t : Ty}
    {xs : List Value} (h : eval_with O qa Q true fuel env e = .Ok (.SetV t xs)) :
    eval_set_with O qa Q true fuel env e = .Ok (.SetV t xs) := by
  simp only [eval_set_with, h]

/-- `encodes_both` for the evaluator of the oracle, for the encodings without operations of
bags: an encoded term evaluates, with no more fuel, to a value that relates to the value of the
term of the input. -/
theorem encodes_fwd_with (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2)
    (hF : Funs O Ps P N T0 S) (hQ : QaRel qa qa' O Ps P N K E T0 Ko S) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u → u = true →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value), eval_with O qa Ps true fuel env e = .Ok v →
          ∃ (v' : Value) (m : Int), (u = true → m ≤ max fuel 0) ∧
            Rel O P N K E T0 Ko S k v v' ∧
            ∀ fuel' : Int, m ≤ fuel' → eval_with O qa' P true fuel' env' e' = .Ok v' := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te Γ e e' k u h
  induction h with
  | var x k hx =>
    intro hu env env' hT hΓ fuel hfn v hv
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    simp only [eval_with, h1] at hv
    cases hv
    exact ⟨w', 0, fun hu => by bnd hu, hR, fun _ _ => by simp only [eval_with, h2]⟩
  | int n =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .int n, fun _ _ => by simp only [eval_with]⟩
  | bool b =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool b, fun _ _ => by simp only [eval_with]⟩
  | plus _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        simp only [arith_plus] at hv
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), arith_plus]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | minus _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        simp only [arith_minus] at hv
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), arith_minus]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | lt _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [eval_with, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | gt _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [eval_with, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | le _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [eval_with, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | ge _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        split at hv
        · next same hsame =>
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp only [eval_with, e1 f (by omega), e2 f (by omega), hsame]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | times _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_times] at hv
          cases hv; exact ⟨_, rfl⟩
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | idiv _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_div] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | irem _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_rem] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | imod _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        obtain ⟨r, rfl⟩ : ∃ r, v = .IntV r := by
          simp only [arith_mod] at hv
          split at hv <;> first | (cases hv; done) | (cases hv; exact ⟨_, rfl⟩)
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .int _, fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | uminus _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      simp only [arith_neg] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .int _, fun f hf => by
        simp only [eval_with, e1 f (by omega), arith_neg]⟩
    · cases hv
    · cases hv
  | eq hS hk hN hub _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨va', n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨vb', n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        split at hv
        · next same hsame =>
          cases hv
          obtain ⟨n3, bd3, e3⟩ := rel_value_eq hB hS hN hR1 hk hR2 hsame
          exact ⟨_, max (max n1 n2) n3, fun hu => by have := bd3 (hub hu); bnd hu, .bool _,
            fun f hf => by
              simp only [eval_with, e1 f (by omega), e2 f (by omega), e3 f (by omega)]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | not _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next a ha =>
      cases hv
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_okW ha)
      cases hR
      exact ⟨_, n1, fun hu => by bnd hu,
          .bool _, fun f hf => by simp only [eval_with, eval_bool_with, e1 f hf]⟩
    · cases hv
    · cases hv
  | andNil =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    rw [eval_and_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [eval_with]; rw [eval_and_with]⟩
  | andCons _ _ iha ihr =>
    intro hu
    replace iha := (iha hu)
    replace ihr := (ihr hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    rw [eval_and_with] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
      cases hR
      cases b with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ :=
          ihr env env' hT hΓ fuel hfn v (by simp only [eval_with]; exact hv)
        refine ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [eval_with] at h2 ⊢
        rw [eval_and_with]
        simp only [eval_bool_with, e1 f (by omega), dite_true, h2]
      | false =>
        simp at hv
        cases hv
        refine ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => ?_⟩
        simp only [eval_with]
        rw [eval_and_with]
        simp [eval_bool_with, e1 f hf]
    · cases hv
    · cases hv
  | orNil =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    rw [eval_or_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .bool _, fun _ _ => by simp only [eval_with]; rw [eval_or_with]⟩
  | orCons _ _ iha ihr =>
    intro hu
    replace iha := (iha hu)
    replace ihr := (ihr hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    rw [eval_or_with] at hv
    split at hv
    · next b hb =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
      cases hR
      cases b with
      | false =>
        simp at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ :=
          ihr env env' hT hΓ fuel hfn v (by simp only [eval_with]; exact hv)
        refine ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => ?_⟩
        have h2 := e2 f (by omega)
        simp only [eval_with] at h2 ⊢
        rw [eval_or_with]
        simp [eval_bool_with, e1 f (by omega), h2]
      | true =>
        simp only [dite_true] at hv
        cases hv
        refine ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => ?_⟩
        simp only [eval_with]
        rw [eval_or_with]
        simp [eval_bool_with, e1 f hf]
    · cases hv
    · cases hv
  | implies _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next a ha =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn _ (eval_bool_okW ha)
      cases hR
      cases a with
      | true =>
        simp only [dite_true] at hv
        split at hv
        · next b hb =>
          obtain ⟨_, n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
          cases hR
          cases hv
          exact ⟨_, max n1 n2, fun hu => by bnd hu, .bool _, fun f hf => by
            simp [eval_with, eval_bool_with, e1 f (by omega), e2 f (by omega)]⟩
        · cases hv
        · cases hv
      | false =>
        simp at hv
        cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .bool _,
          fun f hf => by simp [eval_with, eval_bool_with, e1 f hf]⟩
    · cases hv
    · cases hv
  | ite _ _ _ ihc iha ihb =>
    intro hu
    replace ihc := (ihc hu)
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := ihc env env' hT hΓ fuel hfn _ (eval_bool_okW hc)
      cases hR
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := iha env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [eval_with, eval_bool_with, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [eval_with, eval_bool_with, e1 f (by omega), e2 f (by omega)]⟩
    · cases hv
    · cases hv
  | let_ x _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := iha env env' hT hΓ fuel hfn w hw
      obtain ⟨v', n2, bd2, hR2, e2⟩ := ihb (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v hv
      exact ⟨v', max n1 n2, fun hu => by bnd hu, hR2, fun f hf => by
        simp only [eval_with, e1 f (by omega)]
        exact e2 f (by omega)⟩
    · cases hv
    · cases hv
  | assume _ _ ihp ihb =>
    intro hu
    replace ihp := (ihp hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next c hc =>
      obtain ⟨_, n1, bd1, hR, e1⟩ := ihp env env' hT hΓ fuel hfn _ (eval_bool_okW hc)
      cases hR
      cases c with
      | true =>
        simp only [dite_true] at hv
        obtain ⟨v', n2, bd2, hR, e2⟩ := ihb env env' hT hΓ fuel hfn v hv
        exact ⟨v', max n1 n2, fun hu => by bnd hu, hR, fun f hf => by
          simp [eval_with, eval_bool_with, e1 f (by omega), e2 f (by omega)]⟩
      | false =>
        simp at hv
    · cases hv
    · cases hv
  | empty => intro hu; cases hu
  | single => intro hu; cases hu
  | singleZero => intro hu; cases hu
  | singleIf => intro hu; cases hu
  | add => intro hu; cases hu
  | union => intro hu; cases hu
  | difference => intro hu; cases hu
  | intersection => intro hu; cases hu
  | mult => intro hu; cases hu
  | tupleNil =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with, eval_list_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .tupleNil, fun _ _ => by simp only [eval_with, eval_list_with]⟩
  | tupleCons _ _ ihe ihr =>
    intro hu
    replace ihe := (ihe hu)
    replace ihr := (ihr hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    rw [eval_list_with] at hv
    split at hv
    · next vs hvs =>
      cases hv
      split at hvs
      · next w hw =>
        split at hvs
        · next ws hws =>
          cases hvs
          obtain ⟨w', n1, bd1, hR1, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
          obtain ⟨t', n2, bd2, hR2, e2⟩ :=
            ihr env env' hT hΓ fuel hfn (.TupleV ws) (by simp only [eval_with, hws])
          obtain ⟨_, ws', h1, rfl⟩ := rel_tuple_inv hR2 rfl
          cases h1
          refine ⟨_, max n1 n2, fun hu => by bnd hu, .tupleCons hR1 hR2, fun f hf => ?_⟩
          simp only [eval_with]
          rw [eval_list_with]
          simp only [e1 f (by omega), eval_tuple_invW (e2 f (by omega))]
        · cases hvs
        · cases hvs
      · cases hvs
      · cases hvs
    · cases hv
    · cases hv
  | tupleSelect i _ hk iht =>
    intro hu
    replace iht := (iht hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next tv htv =>
      obtain ⟨t', n1, bd1, hR, e1⟩ := iht env env' hT hΓ fuel hfn tv htv
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      simp only [] at hv
      obtain ⟨v', k2, hk2, hn, hRv⟩ := rel_nth hR hv
      rw [hk] at hk2
      cases hk2
      exact ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => by simp only [eval_with, e1 f hf, hn]⟩
    · cases hv
    · cases hv
  | adt tps hc htps _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next vs hvs =>
      rw [construct_ctorW (hB.ctorS _ _ _ hc)] at hv
      cases hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      have hr : O.resolve_all (env_types env') tps = O.resolve_all (env_types env) tps := by
        rw [resolve_all_te hO hT.2.1 tps htps, resolve_all_te hO hT.1 tps htps]
      exact ⟨.ADTV _ (erase_all (O.resolve_all (env_types env) tps)) vs', n1, fun hu => by bnd hu,
          .adt hc hR, fun f hf => by
        simp only [eval_with, eval_tuple_invW (e1 f hf), construct_ctorW (hB.ctor _ _ _ hc), hr]⟩
    · cases hv
    · cases hv
  | sel sel _ hk ihe =>
    intro hu
    replace ihe := (ihe hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, hw⟩ := sel_invW hv
    obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
    cases hR with
    | @adt c _ fs tps vs vs' hc hr =>
    obtain ⟨hps, hsel⟩ := sel_evalW (hB.ctorS _ _ _ hc) hw sel
    rw [hsel] at hv
    obtain ⟨hps', _⟩ := sel_evalW (hB.ctor _ _ _ hc) (e1 n1 (Int.le_refl _)) sel
    obtain ⟨v', k2, hk2, hs', hRv⟩ := rel_select hps hps' hr hv
    cases hk c fs hc k2 hk2
    refine ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => ?_⟩
    rw [(sel_evalW (hB.ctor _ _ _ hc) (e1 f hf) sel).2]
    exact hs'
  | isCtor c _ ihe =>
    intro hu
    replace ihe := (ihe hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
      cases hR with
      | adt hc hr =>
      simp only [] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => by simp only [eval_with, e1 f hf]⟩
    · cases hv
    · cases hv
  | adtApp tps tps' hc _ htps hnb iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next vs hvs =>
      rw [construct_ctorW (hB.pctorS _ _ _ hc)] at hv
      cases hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      exact ⟨.ADTV _ (erase_all (O.resolve_all (env_types env') tps')) vs', n1, fun hu => by bnd hu,
          .app hc hR (by rw [htps]; exact (tps_enc hO N hT.2.2 hnb).1) (tps_enc hO N hT.2.2 hnb).2,
          fun f hf => by
        simp only [eval_with, eval_tuple_invW (e1 f hf), construct_ctorW (hB.pctor _ _ _ hc)]⟩
    · cases hv
    · cases hv
  | @selApp Γ u e e' s ks sel k _ hk ihe =>
    intro hu
    replace ihe := (ihe hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨w, hw⟩ := sel_invW hv
    obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
    cases hR with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps, hsel⟩ := sel_evalW (hB.pctorS _ _ _ hc) hw sel
    rw [hsel] at hv
    obtain ⟨hps', _⟩ := sel_evalW (hB.pctor _ _ _ hc) (e1 n1 (Int.le_refl _)) sel
    rw [← substFields_names ks] at hps hps'
    obtain ⟨v', k2, hk2, hs', hRv⟩ := rel_select hps hps' hr hv
    rw [fieldKind_subst] at hk2
    obtain ⟨k3, hk3, rfl⟩ := Option.map_eq_some_iff.1 hk2
    cases hk c fs hc k3 hk3
    refine ⟨v', n1, fun hu => by bnd hu, hRv, fun f hf => ?_⟩
    rw [(sel_evalW (hB.pctor _ _ _ hc) (e1 f hf) sel).2]
    exact hs'
  | isCtorApp c _ ihe =>
    intro hu
    replace ihe := (ihe hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next w hw =>
      obtain ⟨w', n1, bd1, hR, e1⟩ := ihe env env' hT hΓ fuel hfn w hw
      cases hR with
      | app hc hr =>
      simp only [] at hv
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .bool _, fun f hf => by simp only [eval_with, e1 f hf]⟩
    · cases hv
    · cases hv
  | @callPoly Γ u f A ks k es es' hf hu0 _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', hFS, hFP, hEnc, _⟩ := hF.1 _ _ _ _ _ hf
    simp only [eval_with] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := call_invW hFS hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
        (Env.Env (bind_types [A] [Te] (env_types env)) bs)
        (Env.Env (bind_types [A] [Te] (env_types env')) bs')
        (by
          have hte := teOk_of_simple (N := N) hO hB.elemTy.simple
            (fun s h => (hB.adtK s h).2) hT.1
          have hb := TysRel.bind hT.2.2 [A] (tps := [Te]) (by simp [noBags, hte.2])
          simp only [encTys, hte.1] at hb
          simpa [env_types, resolve_bind hO] using And.intro hT.1 (And.intro hT.2.1 hb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
      simp only [eval_with, eval_tuple_invW (e1 f' (by omega))]
      rw [call_funW hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | @callMono Γ u f Tf ks k tps es es' hf hu0 _ _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ _ hf
    simp only [eval_with] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨hpos, bs, hbs, hbody⟩ := call_invW hFS hv
      obtain ⟨t', n1, bd1, hR, e1⟩ :=
        iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
      obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
        (Env.Env (bind_types [] tps (env_types env)) bs)
        (Env.Env (bind_types [] [] (env_types env')) bs')
        ⟨by simpa [env_types, bind_types] using hTf rfl, by simpa [env_types, bind_types] using hTf rfl,
          by simp only [env_types, bind_types]; exact TysRel.nil N⟩
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
      refine ⟨v', max (max n1 (m2 + 1)) 1,
        fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
      simp only [eval_with, eval_tuple_invW (e1 f' (by omega))]
      rw [call_funW hFP (by omega) _ _ hbs']
      exact e2 (f' - 1) (by omega)
    · cases hv
    · cases hv
  | callAt => intro hu; cases hu
  | mapMerge => intro hu; cases hu
  | @lambda Γ u Γ0 ps ps' body body' ks k hΓ0 hfree hfree' hp _ hps hnb _ =>
    intro hu env env' hT hΓ fuel hfn v hv
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    simp only [eval_with] at hv
    cases hv
    obtain ⟨vs, vs', hr, h1, h2⟩ := rel_capture
      (vars := sort_bindings (trim_vars (.Lambda ps body) [] vars))
      (vars' := sort_bindings (trim_vars (.Lambda ps' body') [] vars'))
      Γ0 (fun p hp => by
        obtain ⟨v, v', e1, e2, hR⟩ := hΓ p.1 p.2 (hΓ0 p hp)
        refine ⟨v, v', ?_, ?_, hR⟩
        · rw [Inox.Canon.lookup_sort_trim (hfree p hp)]; exact e1
        · rw [Inox.Canon.lookup_sort_trim (hfree' p hp)]; exact e2)
    exact ⟨_, 0, fun hu => by bnd hu,
        .closure Γ0 hp (by simpa [env_types] using hT) (by assumption) hr h1 h2 hps hnb,
      fun _ _ => by rw [eval_with]; rfl⟩
  | app _ _ ihf iha =>
    intro hu
    replace ihf := (ihf hu)
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next fv hfv =>
      split at hv
      · next vs hvs =>
        obtain ⟨fv', n1, bd1, hRf, e1⟩ := ihf env env' hT hΓ fuel hfn fv hfv
        obtain ⟨t', n2, bd2, hR, e2⟩ :=
          iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
        obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
        cases h1
        cases hRf with
        | @closure Tc Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [apply_with] at hv
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv
            cases hv
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
            split at hv
            · next bs hbs =>
              obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨v', m2, bdm, hRv, e3⟩ := (ihn m (Nat.lt_succ_self m) hb rfl)
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v hv
              refine ⟨v', max (max n1 n2) (max (m2 + 1) 1),
                fun hu => by have := bd1 hu; have := bd2 hu; have := bdm rfl; omega, hRv,
                fun f' hf' => ?_⟩
              simp only [eval_with, e1 f' (by omega), eval_tuple_invW (e2 f' (by omega))]
              rw [apply_with, dite_eq_right_of_eq_false (eq_false (by omega))]
              simp only [← hp, hbs']
              exact e3 (f' - 1) (by omega)
            · cases hv
            · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @uninterp Γ u p f ks k es es' hf hu0 _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨params, body, body', Tu, hIS, hIP, hEnc, hTu⟩ := hF.2.1 _ _ _ _ hf
    have hr : ∀ tys, O.resolve_all tys [Te] = [T0] →
        O.resolve_all tys (if p then [Te] else []) = if p then [T0] else [] := by
      intro tys h
      cases p
      · simp [hO.resolve_all]
      · exact h
    have hr' : ∀ tys, O.resolve_all tys [Te] = [T0] →
        erase_all (O.resolve_all tys (if p then [Te] else [])) = if p then [T0] else [] := by
      intro tys h
      rw [hr tys h]
      cases p
      · simp
      · exact SimpleTy.erase_all hB.elemTy.simple
    obtain ⟨vs, hvs, hpos, bs, hbs, hbody⟩ := uninterp_invW hIS (hr' _ hT.1) hv
    obtain ⟨t', n1, bd1, hR, e1⟩ :=
      iha env env' hT hΓ fuel hfn (.TupleV vs) (by simp only [eval_with, hvs])
    obtain ⟨_, vs', h1, rfl⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs', hbs', hl⟩ := rel_bind hR hbs
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v', m2, bdm, hRv, e2⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
      (Env.Env [] bs) (Env.Env [] bs') ⟨hTu, hTu, TysRel.nil N⟩
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v hbody
    refine ⟨v', max (max n1 (m2 + 1)) 1,
      fun hu => by have := bd1 hu; have := bdm (hu0 hu); omega, hRv, fun f' hf' => ?_⟩
    rw [uninterp_funW hIP (hr' _ hT.2.1) (eval_tuple_invW (e1 f' (by omega))) (by omega) hbs']
    exact e2 (f' - 1) (by omega)
  | error k =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
  | setUnion _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨hb, _⟩ := eval_set_okW hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_insert_all_same hB hk hxs hys] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_insert_all_rel hxs hys hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_insert_all hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setInter _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨hb, _⟩ := eval_set_okW hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_filter_same hB hk hys true hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_filter_rel hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_filter hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | subset _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨hb, _⟩ := eval_set_okW hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems] at hv
        split at hv
        · next b hsb =>
          cases hv
          rw [subset_same hB hk hys hxs] at hsb
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, .bool b, fun f hf => by
            have hsb := (Inox.Bridge.le_subset' hO (ve_up hO (by omega : fuel ≤ f))).ok hsb
            simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hsb]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | setDiff _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨hb, _⟩ := eval_set_okW hb
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1 with
        | set t xs hk hxs =>
        cases hR2 with
        | set t2 ys _ hys =>
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_filter_same hB hk hys false hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_filter_rel hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_filter hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | frac n d =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ (real_prim hv), fun _ _ => by simp only [eval_with, hv]⟩
  | bvLit sg w x =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ rfl, fun _ _ => by simp only [eval_with]⟩
  | div _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next vb hb =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn vb hb
        cases hR1
        cases hR2
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ (arith_div_prim hv), fun f hf => by
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLit cs =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun hu => by bnd hu, .prim _ rfl, fun _ _ => by simp only [eval_with]⟩
  | strConcat _ _ iha ihb =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next x hx =>
      split at hv
      · next y hy =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_ofW hx)
        obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn _ (estr_ofW hy)
        cases hR1
        cases hR2
        cases hv
        exact ⟨_, max n1 n2, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [eval_with, eval_string_with, e1 f (by omega), e2 f (by omega)]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | strLen _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next x hx =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_ofW hx)
      cases hR1
      cases hv
      exact ⟨_, n1, fun hu => by bnd hu, .int _, fun f hf => by
        simp only [eval_with, eval_string_with, e1 f hf]⟩
    · cases hv
    · cases hv
  | substr _ _ _ iha ihb ihc =>
    intro hu
    replace iha := (iha hu)
    replace ihb := (ihb hu)
    replace ihc := (ihc hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next x hx =>
      split at hv
      · next i hi =>
        split at hv
        · next j hj =>
          obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn _ (estr_ofW hx)
          obtain ⟨_, n2, bd2, hR2, e2⟩ := ihb env env' hT hΓ fuel hfn _ (eint_ofW hi)
          obtain ⟨_, n3, bd3, hR3, e3⟩ := ihc env env' hT hΓ fuel hfn _ (eint_ofW hj)
          cases hR1
          cases hR2
          cases hR3
          have hp : IsPrim v = true := by split at hv <;> (cases hv; rfl)
          exact ⟨_, max n1 (max n2 n3), fun hu => by bnd hu, .prim _ hp, fun f hf => by
            simp only [eval_with, eval_string_with, eval_int_with, e1 f (by omega), e2 f (by omega),
              e3 f (by omega)]
            exact hv⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | toSigned _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [eval_with, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | toUnsigned _ iha =>
    intro hu
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
      cases hR1
      split at hv
      · cases hv
        exact ⟨_, n1, fun hu => by bnd hu, .prim _ rfl, fun f hf => by
          simp only [eval_with, e1 f hf]⟩
      · cases hv
    · cases hv
    · cases hv
  | primOp hp _ hk iha =>
    intro hu
    subst hk
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    obtain ⟨ws, hws⟩ := primOp_argsW hp hv
    obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn (.TupleV ws)
      (by simp only [eval_with, hws])
    obtain ⟨_, ws', h1, rfl⟩ := rel_tuple_inv hR1 rfl
    cases h1
    cases rel_primKinds hR1
    exact ⟨_, n1, fun hu => by bnd hu, rel_of_has (primOp_hasW hp hv), fun f hf =>
      primOp_congW hp hws (eval_tuple_invW (e1 f hf)) hv⟩
  | mapEmpty hk hv hkt hvt _ ihd =>
    intro hu
    replace ihd := (ihd hu)
    intro env env' hT hΓ fuel hfn v hv'
    simp only [eval_with, eval_map_entries_with] at hv'
    split at hv'
    · next dv hd =>
      cases hv'
      obtain ⟨dv', n1, bd1, hR, e1⟩ := ihd env env' hT hΓ fuel hfn dv hd
      have h1 := rel_set_elem hv hR
      subst h1
      rw [closed_resolve hO hkt hT.1 hT.2.1, closed_resolve hO hvt hT.1 hT.2.1]
      exact ⟨_, n1, fun hu => by bnd hu, .map _ _ [] _ hk hv (by simp) (by simp) hR,
        fun f hf => by simp only [eval_with, eval_map_entries_with, e1 f hf]⟩
    · cases hv'
    · cases hv'
  | mapApply _ _ ihm ihk =>
    intro hu
    replace ihm := (ihm hu)
    replace ihk := (ihk hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next kv hk =>
        obtain ⟨_, n1, bd1, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn mv hm
        obtain ⟨kv', n2, bd2, hR2, e2⟩ := ihk env env' hT hΓ fuel hfn kv hk
        cases hR1 with
        | map kt vt xs d hkk hkv hks hws hd =>
        have h2 := rel_set_elem hkk hR2
        subst h2
        simp only [] at hv
        rw [map_get_same hB hkk hR2 d hks] at hv
        exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, map_get_rel hO hd hws hv, fun f hf => by
          have hv := (Inox.Bridge.le_map_get' hO (ve_up hO (by omega : fuel ≤ f))).ok hv
          simp only [eval_with, e1 f (by omega), e2 f (by omega), hv]⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | mapUpdated _ _ _ ihm ihk ihw =>
    intro hu
    replace ihm := (ihm hu)
    replace ihk := (ihk hu)
    replace ihw := (ihw hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next mv hm =>
      split at hv
      · next kv hk =>
        split at hv
        · next wv hw =>
          obtain ⟨_, n1, bd1, hR1, e1⟩ := ihm env env' hT hΓ fuel hfn mv hm
          obtain ⟨kv', n2, bd2, hR2, e2⟩ := ihk env env' hT hΓ fuel hfn kv hk
          obtain ⟨wv', n3, bd3, hR3, e3⟩ := ihw env env' hT hΓ fuel hfn wv hw
          cases hR1 with
          | map kt vt xs d hkk hkv hks hws hd =>
          have h2 := rel_set_elem hkk hR2
          subst h2
          have h3 := rel_set_elem hkv hR3
          subst h3
          simp only [] at hv
          split at hv
          · next ys hys =>
            cases hv
            simp only [map_put] at hys
            rw [map_remove_same hB hkk hR2 hks] at hys
            have hput : map_put O P fuel xs kv' wv' = .Ok ys := by
              simp only [map_put]; exact hys
            have hsub := map_put_sub (Q := P) hput
            refine ⟨_, max (max (max n1 n2) n3) fuel, fun hu => by bnd hu,
              .map kt vt ys d hkk hkv (fun k w hm => ?_) (fun k w hm => ?_) hd,
              fun f hf => by
                have hput := (Inox.Bridge.le_map_put (ve_up hO (by omega : fuel ≤ f))).ok hput
                simp only [eval_with, e1 f (by omega), e2 f (by omega), e3 f (by omega), hput]⟩
            · rcases hsub _ hm with e | e
              · cases e; exact hR2
              · exact hks k w e
            · rcases hsub _ hm with e | e
              · cases e; exact hR3
              · exact hws k w e
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @setEmpty Γ u k hk =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with, eval_list_with, set_insert_all] at hv
    cases hv
    have h1 := hT.1
    have h2 := hT.2.1
    simp only [hO.resolve_all, List.cons.injEq, and_true] at h1 h2
    rw [h1]
    exact ⟨_, 0, fun hu => by bnd hu, .set T0 [] hk (by simp), fun f hf => by
      simp only [eval_with, eval_list_with, set_insert_all, h2]⟩
  | setAdd _ _ iha ihe =>
    intro hu
    replace iha := (iha hu)
    replace ihe := (ihe hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next va ha =>
      split at hv
      · next ve he =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        cases hR1 with
        | set t xs hk hxs =>
        have hR2' : ve' = ve := rel_set_elem hk hR2
        subst hR2'
        simp only [set_elems, set_with] at hv
        split at hv
        · next zs hzs =>
          cases hv
          rw [set_insert_same hB hk hR2 hxs] at hzs
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu,
            .set t zs hk (set_insert_rel hR2 hxs hzs), fun f hf => by
              have hzs := (Inox.Bridge.le_set_insert hO (ve_up hO (by omega : fuel ≤ f))).ok hzs
              simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hzs,
                set_with]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | member _ _ ihe iha =>
    intro hu
    replace ihe := (ihe hu)
    replace iha := (iha hu)
    intro env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    split at hv
    · next ve he =>
      split at hv
      · next va ha =>
        obtain ⟨ha, _⟩ := eval_set_okW ha
        obtain ⟨ve', n2, bd2, hR2, e2⟩ := ihe env env' hT hΓ fuel hfn ve he
        obtain ⟨_, n1, bd1, hR1, e1⟩ := iha env env' hT hΓ fuel hfn va ha
        cases hR1 with
        | set t xs hk hxs =>
        have hR2' : ve' = ve := rel_set_elem hk hR2
        subst hR2'
        simp only [set_elems] at hv
        split at hv
        · next b hb =>
          cases hv
          rw [set_contains_same hB hk hR2 hxs] at hb
          exact ⟨_, max (max n1 n2) fuel, fun hu => by bnd hu, .bool b, fun f hf => by
            have hb := (Inox.Bridge.le_set_contains' hO (ve_up hO (by omega : fuel ≤ f))).ok hb
            simp only [eval_with, eval_set_with, e1 f (by omega), e2 f (by omega), set_elems, hb]⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  | @forall_ Γ u ps ps' body body' ks kb hk hkb hb _ =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forall_ (u := u) hk hkb hb) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @forallUnused Γ u ps body body' kb hps hne hnf hkb hb _ =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.forallUnused (u := u) hps hne hnf hkb hb) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propNot Γ u a a' ka hka ha0 iha =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propNot hka ha0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propImplies Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propImplies hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propEquals Γ u a a' b b' ka kb hka ha0 hkb hb0 iha ihb =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propEquals hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propIf Γ u c c' a a' b b' kc ka kb hkc hc0 hka ha0 hkb hb0 ihc iha ihb =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propIf hkc hc0 hka ha0 hkb hb0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propAndNil Γ u =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndNil (Γ := Γ) (u := u)) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propAndCons Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propAndCons hka ha0 hr0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propOrNil Γ u =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrNil (Γ := Γ) (u := u)) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propOrCons Γ u a a' es es' ka hka ha0 hr0 iha ihr =>
    intro hu env env' hT hΓ fuel hfn v hv
    simp only [eval_with] at hv
    cases hv
    exact ⟨_, 0, fun _ => by omega, rel_prop (Te := Te) (.propOrCons hka ha0 hr0) hT.2.2 hΓ, fun f _ => by rw [eval_with]⟩
  | @propAssume Γ u p p' b b' kp k hkp hpE _ _ ihb =>
    intro hu env env' hT hΓ fuel hfn v hv
    obtain ⟨hh, _⟩ := hQ hpE env env' hT hΓ
    rw [eval_with] at hv
    simp only [dite_true] at hv
    split at hv
    · next hq =>
      obtain ⟨v', m, bd, hR, e2⟩ := ihb hu env env' hT hΓ fuel hfn v hv
      refine ⟨v', m, bd, hR, fun f hf => ?_⟩
      rw [eval_with]
      simp only [dite_true, ← hh, hq]
      exact e2 f hf
    · split at hv <;> cases hv


/-- Where both a term without operations of bags and its encoded term evaluate at the same
fuel, with the evaluator of the oracle, their values relate. -/
theorem fwd_relW (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2)
    (hF : Funs O Ps P N T0 S) (hQ : QaRel qa qa' O Ps P N K E T0 Ko S) {Te : Ty}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te Γ e e' k u) (hu : u = true) {env env' : Env}
    (hT : O.resolve_all (env_types env) [Te] = [T0] ∧
      O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v')
    {fuel : Int} {v v' : Value} (hv : eval_with O qa Ps true fuel env e = .Ok v)
    (hv' : eval_with O qa' P true fuel env' e' = .Ok v') :
    Rel O P N K E T0 Ko S k v v' := by
  obtain ⟨w', m, bd, hR, ew⟩ := encodes_fwd_with hB hF hQ fuel.toNat h hu env env' hT hΓ fuel
    (Int.self_le_toNat fuel) v hv
  have h1 := ew (max fuel 0) (bd hu)
  have h2 := (Inox.BridgeWith.eval_mono_all hB.sound (Int.le_max_left fuel 0) e' env').ok hv'
  rw [h1] at h2
  cases h2
  exact hR

/-- The converse of `encodes_fwd_with`: where the encoded term evaluates at some fuel, with the
evaluator of the oracle, the term of the input does at that fuel. -/
theorem encodes_back_with (hB : Base O Ps P N K E T0 Ko S inv bi eq b1 b2)
    (hF : Funs O Ps P N T0 S) (hQ : QaRel qa qa' O Ps P N K E T0 Ko S) :
    ∀ (n : Nat) {Te : Ty} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te Γ e e' k u → u = true →
      ∀ (env env' : Env), O.resolve_all (env_types env) [Te] = [T0] ∧
        O.resolve_all (env_types env') [Te] = [T0] ∧ TysRel N (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N K E T0 Ko S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          eval_with O qa' P true fuel env' e' = .Ok v' →
          ∃ v, eval_with O qa Ps true fuel env e = .Ok v := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te Γ e e' k u h
  induction h with
  | var x k hx =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    exact ⟨w, by simp only [eval_with, h1]⟩
  | int n =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨.IntV n, by simp only [eval_with]⟩
  | bool b =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BoolV b, by simp only [eval_with]⟩
  | plus ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | minus ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | lt ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | gt ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | le ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | ge ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | times ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | idiv ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | irem ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | imod ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | uminus ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
      cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [eval_with, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | not ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
      cases fwd_relW hB hF hQ ha hu hT hΓ ea (eval_bool_okW hb)
      exact ⟨_, by simp only [eval_with, bool_of_evalW ea]; rfl⟩
    · cases hv'
    · cases hv'
  | andNil =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [eval_with]; rw [eval_and_with]⟩
  | andCons ha hr iha ihr =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    rw [eval_and_with] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
      cases fwd_relW hB hF hQ ha hu hT hΓ ea (eval_bool_okW hb)
      cases b with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihr hu) env env' hT hΓ fuel hfn v' (by simp only [eval_with]; exact hv')
        refine ⟨w, ?_⟩
        simp only [eval_with] at ew ⊢
        rw [eval_and_with]
        simp only [bool_of_evalW ea, dite_true, ew]
      | false =>
        exact ⟨_, by simp only [eval_with]; rw [eval_and_with]; simp [bool_of_evalW ea]; rfl⟩
    · cases hv'
    · cases hv'
  | orNil =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [eval_with]; rw [eval_or_with]⟩
  | orCons ha hr iha ihr =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    rw [eval_or_with] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hb)
      cases fwd_relW hB hF hQ ha hu hT hΓ ea (eval_bool_okW hb)
      cases b with
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihr hu) env env' hT hΓ fuel hfn v' (by simp only [eval_with]; exact hv')
        refine ⟨w, ?_⟩
        simp only [eval_with] at ew ⊢
        rw [eval_or_with]
        simp [bool_of_evalW ea, ew]
      | true =>
        exact ⟨_, by simp only [eval_with]; rw [eval_or_with]; simp [bool_of_evalW ea]; rfl⟩
    · cases hv'
    · cases hv'
  | implies ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next a ha' =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (eval_bool_okW ha')
      cases fwd_relW hB hF hQ ha hu hT hΓ ea (eval_bool_okW ha')
      cases a with
      | true =>
        simp only [dite_true] at hv'
        split at hv'
        · next b hb' =>
          obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hb')
          cases fwd_relW hB hF hQ hb hu hT hΓ eb (eval_bool_okW hb')
          exact ⟨_, by simp [eval_with, bool_of_evalW ea, bool_of_evalW eb]; rfl⟩
        · cases hv'
        · cases hv'
      | false =>
        exact ⟨_, by simp [eval_with, bool_of_evalW ea]; rfl⟩
    · cases hv'
    · cases hv'
  | ite hc ha hb ihc iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihc hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hc')
      cases fwd_relW hB hF hQ hc hu hT hΓ ec (eval_bool_okW hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (iha hu) env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [eval_with, bool_of_evalW ec, ew]⟩
      | false =>
        simp at hv'
        obtain ⟨w, ew⟩ := (ihb hu) env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [eval_with, bool_of_evalW ec, ew]⟩
    · cases hv'
    · cases hv'
  | let_ x ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (iha hu) env env' hT hΓ fuel hfn w' hw'
      have hR := fwd_relW hB hF hQ ha hu hT hΓ ew hw'
      obtain ⟨v, ev⟩ := (ihb hu) (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v' hv'
      exact ⟨v, by simp only [eval_with, ew]; exact ev⟩
    · cases hv'
    · cases hv'
  | assume hp hb ihp ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨vc, ec⟩ := (ihp hu) env env' hT hΓ fuel hfn _ (eval_bool_okW hc')
      cases fwd_relW hB hF hQ hp hu hT hΓ ec (eval_bool_okW hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨w, ew⟩ := (ihb hu) env env' hT hΓ fuel hfn v' hv'
        exact ⟨w, by simp [eval_with, bool_of_evalW ec, ew]⟩
      | false => simp at hv'
    · cases hv'
    · cases hv'
  | empty => intro hu; cases hu
  | single => intro hu; cases hu
  | singleZero => intro hu; cases hu
  | singleIf => intro hu; cases hu
  | add => intro hu; cases hu
  | union => intro hu; cases hu
  | difference => intro hu; cases hu
  | intersection => intro hu; cases hu
  | mult => intro hu; cases hu
  | callAt => intro hu; cases hu
  | mapMerge => intro hu; cases hu
  | tupleNil =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [eval_with, eval_list_with]; rfl⟩
  | tupleCons he hr ihe ihr =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨vs', hvs', rfl⟩ := list_of_tupleW hv'
    rw [eval_list_with] at hvs'
    split at hvs'
    · next w' hw' =>
      split at hvs'
      · next ws' hws' =>
        cases hvs'
        obtain ⟨w, ew⟩ := (ihe hu) env env' hT hΓ fuel hfn w' hw'
        obtain ⟨t, et⟩ := (ihr hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hws')
        obtain ⟨ts, hts, rfl⟩ := list_of_tupleW et
        exact ⟨.TupleV (w :: ts), by simp only [eval_with]; rw [eval_list_with]; simp only [ew, hts]⟩
      · cases hvs'
      · cases hvs'
    · cases hvs'
    · cases hvs'
  | tupleSelect i ht hk iht =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next tv' htv' =>
      obtain ⟨tv, etv⟩ := (iht hu) env env' hT hΓ fuel hfn tv' htv'
      have hR := fwd_relW hB hF hQ ht hu hT hΓ etv htv'
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      obtain ⟨v, hv⟩ := nth_back (rel_tuple_len hR) hv'
      exact ⟨v, by simp only [eval_with, etv]; exact hv⟩
    · cases hv'
    · cases hv'
  | eq hS hk hN hub ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        have hRa := fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        have hRb := fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        split at hv'
        · next same hsame =>
          have e := rel_value_eq_back hB hN hRa (hub hu) hRb hsame
          exact ⟨_, by simp only [eval_with, ea, eb, e]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | adt tps hc htps ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tupleW et
      exact ⟨_, by simp only [eval_with, hts, construct_ctorW (hB.ctorS _ _ _ hc)]; rfl⟩
    · cases hv'
    · cases hv'
  | adtApp tps tps' hc ha _ _ iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
      obtain ⟨ts, hts, rfl⟩ := list_of_tupleW et
      exact ⟨_, by simp only [eval_with, hts, construct_ctorW (hB.pctorS _ _ _ hc)]; rfl⟩
    · cases hv'
    · cases hv'
  | sel sel he hk ihe =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_invW hv'
    obtain ⟨w, ew⟩ := (ihe hu) env env' hT hΓ fuel hfn w' hw'
    cases fwd_relW hB hF hQ he hu hT hΓ ew hw' with
    | @adt c _ fs tps vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_evalW (hB.ctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_evalW (hB.ctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | selApp sel he hk ihe =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_invW hv'
    obtain ⟨w, ew⟩ := (ihe hu) env env' hT hΓ fuel hfn w' hw'
    cases fwd_relW hB hF hQ he hu hT hΓ ew hw' with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_evalW (hB.pctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_evalW (hB.pctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨v, by rw [hsel]; exact hv⟩
  | isCtor c he ihe =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu) env env' hT hΓ fuel hfn w' hw'
      cases fwd_relW hB hF hQ he hu hT hΓ ew hw' with
      | adt hc hr => exact ⟨_, by simp only [eval_with, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | isCtorApp c he ihe =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨w, ew⟩ := (ihe hu) env env' hT hΓ fuel hfn w' hw'
      cases fwd_relW hB hF hQ he hu hT hΓ ew hw' with
      | app hc hr => exact ⟨_, by simp only [eval_with, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | @callPoly Γ u f Ap ks k es es' hf hu0 ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', hFS, hFP, hEnc, _⟩ := hF.1 _ _ _ _ _ hf
    simp only [eval_with] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_invW hFP hv'
      obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
      have hR := fwd_relW hB hF hQ ha hu hT hΓ et (tuple_of_listW hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
        (Env.Env (bind_types [Ap] [Te] (env_types env)) bs)
        (Env.Env (bind_types [Ap] [Te] (env_types env')) bs')
        (by
          have hte := teOk_of_simple (N := N) hO hB.elemTy.simple
            (fun s h => (hB.adtK s h).2) hT.1
          have hb := TysRel.bind hT.2.2 [Ap] (tps := [Te]) (by simp [noBags, hte.2])
          simp only [encTys, hte.1] at hb
          simpa [env_types, resolve_bind hO] using And.intro hT.1 (And.intro hT.2.1 hb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      refine ⟨v, ?_⟩
      simp only [eval_with, eval_tuple_invW et]
      rw [call_funW hFS hpos _ _ hbs]
      exact ev
    · cases hv'
    · cases hv'
  | @callMono Γ u f Tf ks k tps es es' hf hu0 ha _ iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ _ hf
    simp only [eval_with] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_invW hFP hv'
      obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
      have hR := fwd_relW hB hF hQ ha hu hT hΓ et (tuple_of_listW hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
        (Env.Env (bind_types [] tps (env_types env)) bs)
        (Env.Env (bind_types [] [] (env_types env')) bs')
        ⟨by simpa [env_types, bind_types] using hTf rfl, by simpa [env_types, bind_types] using hTf rfl,
          by simp only [env_types, bind_types]; exact TysRel.nil N⟩
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      refine ⟨v, ?_⟩
      simp only [eval_with, eval_tuple_invW et]
      rw [call_funW hFS hpos _ _ hbs]
      exact ev
    · cases hv'
    · cases hv'
  | lambda =>
    intro _
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | app hf ha ihf iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next fv' hfv' =>
      split at hv'
      · next vs' hvs' =>
        obtain ⟨fv, efv⟩ := (ihf hu) env env' hT hΓ fuel hfn fv' hfv'
        obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
        have hR := fwd_relW hB hF hQ ha hu hT hΓ et (tuple_of_listW hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        cases fwd_relW hB hF hQ hf hu hT hΓ efv hfv' with
        | @closure Tc Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [apply_with] at hv'
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'
            cases hv'
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv'
            split at hv'
            · next bs' hbs' =>
              obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
                (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
              obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              rw [hp, hbs'] at hbs''
              cases hbs''
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hb rfl)
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v' hv'
              refine ⟨v, ?_⟩
              simp only [eval_with, efv, eval_tuple_invW et]
              rw [apply_with, dite_eq_right_of_eq_false (eq_false hf0)]
              simp only [hbs]
              exact ev
            · cases hv'
            · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | @uninterp Γ u p f ks k es es' hf hu0 ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨params, body, body', Tu, hIS, hIP, hEnc, hTu⟩ := hF.2.1 _ _ _ _ hf
    have hr : ∀ tys, O.resolve_all tys [Te] = [T0] →
        O.resolve_all tys (if p then [Te] else []) = if p then [T0] else [] := by
      intro tys h
      cases p
      · simp [hO.resolve_all]
      · exact h
    have hr' : ∀ tys, O.resolve_all tys [Te] = [T0] →
        erase_all (O.resolve_all tys (if p then [Te] else [])) = if p then [T0] else [] := by
      intro tys h
      rw [hr tys h]
      cases p
      · simp
      · exact SimpleTy.erase_all hB.elemTy.simple
    obtain ⟨vs', hvs', hpos, bs', hbs', hbody'⟩ := uninterp_invW hIP (hr' _ hT.2.1) hv'
    obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hvs')
    have hR := fwd_relW hB hF hQ ha hu hT hΓ et (tuple_of_listW hvs')
    obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc (hu0 hu))
      (Env.Env [] bs) (Env.Env [] bs') ⟨hTu, hTu, TysRel.nil N⟩
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
    refine ⟨v, ?_⟩
    rw [uninterp_funW hIS (hr' _ hT.1) (eval_tuple_invW et) hpos hbs]
    exact ev
  | error k =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    cases hv'
  | frac n d =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨v', by simp only [eval_with] at hv' ⊢; exact hv'⟩
  | bvLit sg w x =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨.BVV sg w x, by simp only [eval_with]⟩
  | strLit cs =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨.StringV cs, by simp only [eval_with]⟩
  | div ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn vb' hb'
        cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
        cases fwd_relW hB hF hQ hb hu hT hΓ eb hb'
        exact ⟨_, by simp only [eval_with, ea, eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | toSigned ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
      cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [eval_with, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | toUnsigned ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn va' ha'
      cases fwd_relW hB hF hQ ha hu hT hΓ ea ha'
      exact ⟨_, by simp only [eval_with, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | strConcat ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next y hy =>
        obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (estr_ofW hx)
        obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn _ (estr_ofW hy)
        cases fwd_relW hB hF hQ ha hu hT hΓ ea (estr_ofW hx)
        cases fwd_relW hB hF hQ hb hu hT hΓ eb (estr_ofW hy)
        exact ⟨v', by simp only [eval_with, str_of_evalW ea, str_of_evalW eb]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | strLen ha iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next x hx =>
      obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (estr_ofW hx)
      cases fwd_relW hB hF hQ ha hu hT hΓ ea (estr_ofW hx)
      exact ⟨v', by simp only [eval_with, str_of_evalW ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | substr ha hb hc iha ihb ihc =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next i hi =>
        split at hv'
        · next j hj =>
          obtain ⟨va, ea⟩ := (iha hu) env env' hT hΓ fuel hfn _ (estr_ofW hx)
          obtain ⟨vb, eb⟩ := (ihb hu) env env' hT hΓ fuel hfn _ (eint_ofW hi)
          obtain ⟨vc, ec⟩ := (ihc hu) env env' hT hΓ fuel hfn _ (eint_ofW hj)
          cases fwd_relW hB hF hQ ha hu hT hΓ ea (estr_ofW hx)
          cases fwd_relW hB hF hQ hb hu hT hΓ eb (eint_ofW hi)
          cases fwd_relW hB hF hQ hc hu hT hΓ ec (eint_ofW hj)
          exact ⟨v', by
            simp only [eval_with, str_of_evalW ea, int_of_evalW eb, int_of_evalW ec]; exact hv'⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | primOp hp ha hk iha =>
    intro hu
    subst hk
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨ws', hws'⟩ := primOp_argsW (primOp_symm hp) hv'
    obtain ⟨t, et⟩ := (iha hu) env env' hT hΓ fuel hfn _ (tuple_of_listW hws')
    have hR := fwd_relW hB hF hQ ha hu hT hΓ et (tuple_of_listW hws')
    obtain ⟨ws, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    cases rel_primKinds hR
    exact ⟨v', primOp_congW (primOp_symm hp) hws' (eval_tuple_invW et) hv'⟩
  | mapEmpty hk hv hkt hvt hd ihd =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with, eval_map_entries_with] at hv'
    split at hv'
    · next dv' hd' =>
      obtain ⟨dv, ed⟩ := (ihd hu) env env' hT hΓ fuel hfn dv' hd'
      exact ⟨_, by simp only [eval_with, eval_map_entries_with, ed]; rfl⟩
    · cases hv'
    · cases hv'
  | mapApply hm hk ihm ihk =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        obtain ⟨mv, em⟩ := (ihm hu) env env' hT hΓ fuel hfn mv' hm'
        obtain ⟨kv, ek⟩ := (ihk hu) env env' hT hΓ fuel hfn kv' hk'
        have hR2 := fwd_relW hB hF hQ hk hu hT hΓ ek hk'
        cases fwd_relW hB hF hQ hm hu hT hΓ em hm' with
        | map kt vt xs d hkk hkv hks hws hd =>
        have h2 := rel_set_elem hkk hR2
        subst h2
        simp only [] at hv'
        rw [← map_get_same hB hkk hR2 d hks] at hv'
        exact ⟨v', by simp only [eval_with, em, ek]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapUpdated hm hk hw ihm ihk ihw =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        split at hv'
        · next wv' hw' =>
          obtain ⟨mv, em⟩ := (ihm hu) env env' hT hΓ fuel hfn mv' hm'
          obtain ⟨kv, ek⟩ := (ihk hu) env env' hT hΓ fuel hfn kv' hk'
          obtain ⟨wv, ew⟩ := (ihw hu) env env' hT hΓ fuel hfn wv' hw'
          have hR2 := fwd_relW hB hF hQ hk hu hT hΓ ek hk'
          have hR3 := fwd_relW hB hF hQ hw hu hT hΓ ew hw'
          cases fwd_relW hB hF hQ hm hu hT hΓ em hm' with
          | map kt vt xs d hkk hkv hks hws hd =>
          have h2 := rel_set_elem hkk hR2
          subst h2
          have h3 := rel_set_elem hkv hR3
          subst h3
          refine ⟨v', ?_⟩
          simp only [eval_with, em, ek, ew]
          simp only [map_put] at hv' ⊢
          rw [map_remove_same hB hkk hR2 hks]
          exact hv'
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setEmpty hk =>
    intro _ env env' hT hΓ fuel hfn v' hv'
    exact ⟨_, by simp only [eval_with, eval_list_with, set_insert_all]; rfl⟩
  | setAdd ha he iha ihe =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next sa' ha' =>
      split at hv'
      · next ve' he' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu) env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_relW hB hF hQ he hu hT hΓ ee he'
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        have h2 := rel_set_elem hk hR2
        subst h2
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, ee]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_insert_same hB hk hR2 hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | member he ha ihe iha =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next ve' he' =>
      split at hv'
      · next sa' ha' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨ve, ee⟩ := (ihe hu) env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_relW hB hF hQ he hu hT hΓ ee he'
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        have h2 := rel_set_elem hk hR2
        subst h2
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, ee]
        simp only [set_elems] at hv' ⊢
        rw [set_contains_same hB hk hR2 hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | subset ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_okW hb'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu) env env' hT hΓ fuel hfn _ hb1
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_relW hB hF hQ hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, set_of_evalW ey]
        simp only [set_elems] at hv' ⊢
        rw [subset_same hB hk hys hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setUnion ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_okW hb'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu) env env' hT hΓ fuel hfn _ hb1
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_relW hB hF hQ hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, set_of_evalW ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_insert_all_same hB hk hxs hys]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setInter ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_okW hb'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu) env env' hT hΓ fuel hfn _ hb1
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_relW hB hF hQ hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, set_of_evalW ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_filter_same hB hk hys true hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setDiff ha hb iha ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    simp only [eval_with] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_okW ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_okW hb'
        obtain ⟨x, ex⟩ := (iha hu) env env' hT hΓ fuel hfn _ ha1
        obtain ⟨y, ey⟩ := (ihb hu) env env' hT hΓ fuel hfn _ hb1
        cases fwd_relW hB hF hQ ha hu hT hΓ ex ha1 with
        | set _ _ hk hxs =>
        cases fwd_relW hB hF hQ hb hu hT hΓ ey hb1 with
        | set _ _ _ hys =>
        refine ⟨v', ?_⟩
        simp only [eval_with, set_of_evalW ex, set_of_evalW ey]
        simp only [set_elems, set_with] at hv' ⊢
        rw [set_filter_same hB hk hys false hxs]
        exact hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | forall_ hk hkb hb ihb =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | forallUnused hps hne hnf hkb hb ihb =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propNot hka ha iha =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propImplies hka ha hkb hb iha ihb =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propEquals hka ha hkb hb iha ihb =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propIf hkc hc hka ha hkb hb ihc iha ihb =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propAndNil =>
    intro _
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propAndCons hka ha hr iha ihr =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propOrNil =>
    intro _
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propOrCons hka ha hr iha ihr =>
    intro hu
    exact fun env env' hT hΓ fuel hfn v' hv' => ⟨_, by rw [eval_with]⟩
  | propAssume hkp hpE hb ihp ihb =>
    intro hu env env' hT hΓ fuel hfn v' hv'
    obtain ⟨hh, _⟩ := hQ hpE env env' hT hΓ
    rw [eval_with] at hv'
    simp only [dite_true] at hv'
    split at hv'
    · next hq =>
      obtain ⟨w, ew⟩ := (ihb hu) env env' hT hΓ fuel hfn v' hv'
      refine ⟨w, ?_⟩
      rw [eval_with]
      simp only [dite_true, hh, hq]
      exact ew
    · split at hv' <;> cases hv'

end With

end Inox.Encoded
