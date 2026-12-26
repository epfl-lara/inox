/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.TypedTerms.Results
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The arguments of calls

What the calls of the query share, whether they are calls of functions of the input or applications
of function values: names bound to the values of the arguments in the input and in the query
(`lookup_kinds`), and the values that function values have at arguments of the types of their
parameters, where the functions are total (`has_of_parts`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- A function value of a type of function values, dependent or not, in a program whose functions are
total, has a value at arguments of the types of its parameters. -/
theorem has_of_parts {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsTyped O P (.Env tenv bs) vs ps) :
    ∃ n a, apply O P true n f vs = .Ok a := by
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV qs b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨-, ⟨hterm, -⟩, -⟩ := hf
      have hr := (hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, (have_types_iff hO hTW).mpr
        (Inox.TypedTerms.forall₂_of_params hO hTW hn (fun _ _ => rfl) hvs), Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨-, ⟨hterm, -⟩, -⟩ := hf
      have hr := (hTW.true_detC (.pi_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      have hp := params_have_types_of hTW hvs
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf

/-- The variables `ids` of the kinds `ks` are lowered to themselves. -/
theorem lowers_vars {S : LSig} {Γ : Id → Option (Expr × LK)} : ∀ {ids : List Id} {ks : List LK},
    List.Forall₂ (fun x k => Γ x = some (.Variable x, k)) ids ks →
      Lowers S Γ (.Tuple (ids.map .Variable)) (.Tuple (ids.map .Variable)) (.tuple ks)
  | [], [], .nil => .tupleNil
  | _ :: _, _ :: _, .cons h hs => .tupleCons (.var h) (lowers_vars hs)

theorem lookup_zip_kinds : ∀ {ids : List Id} {ks : List LK}, ids.Nodup → ids.length = ks.length →
    List.Forall₂ (fun x k => (ids.zip ks).lookup x = some k) ids ks
  | [], [], _, _ => .nil
  | x :: ids, k :: ks, hnd, hl => by
    simp only [List.nodup_cons] at hnd
    refine .cons (by simp) (forall2_imp_mem (lookup_zip_kinds hnd.2 (by simpa using hl))
      fun y j hy h => ?_)
    have : (y == x) = false := beq_false_of_ne fun h => hnd.1 (h ▸ hy)
    simpa [List.lookup, this] using h

/-- Names bound to related values are bound to values of their kinds. -/
theorem lookup_kinds {K : CMap} {C : Codes} {CT : DCodes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ids : List Id} {ks : List LK} {vs ws : List Value} {bs bs' : List Binding},
      bind_all ids vs = .Ok bs → bind_all ids ws = .Ok bs' → Has T Cd (.tuple ks) (.TupleV vs) →
      VKs K C ks vs ws CT → ∀ x k, (ids.zip ks).lookup x = some k →
        ∃ v w, lookup_var bs x = .Ok v ∧ lookup_var bs' x = .Ok w ∧ Has T Cd k v ∧ VK K C k v w CT
  | [], _, _, _, _, _, _, _, _, _, x, k, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, x, k, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h1, _, _, _, _, _, _ => by simp [bind_all] at h1
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h2, _, _, _, _, _ => by simp [bind_all] at h2
  | y :: ids, j :: ks, v :: vs, w :: ws, bs, bs', h1, h2, hH, hV, x, k, h => by
    rw [bind_all] at h1 h2
    split at h1 <;> cases h1
    next bs1 hb1 =>
    split at h2 <;> cases h2
    next bs2 hb2 =>
    cases hH with
    | tupleCons hv hvs =>
      simp only [VKs] at hV
      by_cases hxy : x = y
      · subst hxy
        simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨v, w, by simp [lookup_var], by simp [lookup_var], hv, hV.1⟩
      · have hne : (x == y) = false := beq_false_of_ne hxy
        simp only [List.zip_cons_cons, List.lookup_cons, hne] at h
        obtain ⟨v', w', a1, a2, a3⟩ := lookup_kinds hb1 hb2 hvs hV.2 x k h
        exact ⟨v', w', by simpa [lookup_var, Ne.symm hxy, hxy] using a1,
          by simpa [lookup_var, Ne.symm hxy, hxy] using a2, a3⟩

end Inox.Joined
