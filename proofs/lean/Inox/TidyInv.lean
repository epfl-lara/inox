/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagTyping
public import Inox.SumTree
public import Inox.BagDrop
public import Inox.Joined.TreeVals
public import Inox.Joined.CheckedInv
import all Inox.Semantics
import all Inox.FEval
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
# The invariant of encoded datatypes that hold bags

Where the results of functions are datatypes whose fields hold bags of refined elements, the encoder gives the
encoded sorts an invariant: their trees give each of their keys a positive multiplicity. The invariant calls `pos`,
a function of the encoded program that goes through a tree without reading its type arguments, so that it holds at
every instance of the sort (`posBody`). Where it gives `true`, the tree is a sum (`pos_sumTree`).
-/

namespace Inox.Bags
open Inox.Semantics Inox.FMono
open Inox.Encoded (SumTree)
open Inox.Joined

/-- The body of `pos`, as the encoder defines it: whether the tree is made of unions only, and gives each of its keys
a positive multiplicity. -/
def posBody (N : Names) (pos : Id) : Expr :=
  let b := Expr.Variable N.b
  let T := Ty.TypeParameter N.T
  .IfExpr (.IsConstructor b N.node)
    (.IfExpr (.Equals (.ADTSelector b N.op) (.IntegerLiteral 0))
      (.IfExpr (.FunctionInvocation pos [T] [.ADTSelector b N.left])
        (.FunctionInvocation pos [T] [.ADTSelector b N.right])
        (.BooleanLiteral false))
      (.BooleanLiteral false))
    (.IfExpr (.IsConstructor b N.elem)
      (.LessThan (.IntegerLiteral 0) (.ADTSelector b N.value))
      (.BooleanLiteral true))

/-- The program has the function `pos`. -/
def HasPos (N : Names) (pos : Id) : Program → Prop
  | .Program fs _ _ _ _ _ => ∃ pts r, lookup_fun fs pos = .Ok (.FunDef pos [N.T] [N.b] pts r (posBody N pos))

section
variable {A : Asm} {O : Oracle} {P : Program} {N : Names} {pos : Id}

/-- **A tree on which `pos` gives `true` is a sum.** -/
theorem pos_sumTree (hO : O.Sound) (hN : N.Distinct) (hB : HasBags N P) (hP : HasPos N pos P)
    {K : Value → Prop} {t : Value} {d : Nat} {ks : List Value} (ht : Shape N K t d ks) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding),
      fcallA A noGraph O P fuel pos tps tenv [t] = .Ok (.BoolV true) → SumTree N t := by
  induction ht with
  | leaf tps => intro _ _ _ _; exact .leaf tps
  | elem tps k n _ =>
    intro fuel tps' tenv h
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hB
    obtain ⟨_, _, hpos⟩ := hP
    rw [fcallA] at h
    split at h
    · cases h
    simp only [hpos, bind_all, posBody] at h
    refine .elem tps k n ?_
    revert h
    simp [fevalA, feval_boolA, lookup_var, env_vars, hN.node_elem, helem, select_field, hN.key_value, arith_lt]
  | node tps op a b _ _ _ _ _ _ iha ihb =>
    intro fuel tps' tenv h
    have hB' := hB
    have hP' := hP
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hB'
    obtain ⟨_, _, hpos⟩ := hP'
    rw [fcallA] at h
    split at h
    · cases h
    simp only [hpos, bind_all, posBody] at h
    simp only [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, hnode, select_field, hN.op_left,
      hN.op_right, hN.left_right, hO.value_eq, decide_true, dite_true, dite_false] at h
    by_cases h0 : op ≠ 0
    · simp [h0] at h
    simp only [ne_eq, Decidable.not_not] at h0
    subst h0
    simp only [decide_true, dite_true] at h
    split at h
    · rename_i r hr
      split at h
      · rename_i hb
        subst hb
        split at hr
        · rename_i v hv
          split at hr
          · cases hr
            exact .node tps (iha _ _ _ hv) (ihb _ _ _ h)
          · cases hr
        all_goals cases hr
      · cases h
    all_goals cases h
end

/-- The checks of the invariant of an encoded sort, of its value `x`: for each `(c, f, Y)`, where `x` is of the
constructor `c`, `pos` at `Y` gives `true` on the tree of the bag of its field `f`. -/
def invChecks (N : Names) (pos x : Id) : List (Id × Id × Ty) → Expr
  | [] => .BooleanLiteral true
  | (c, f, Y) :: rest =>
    .IfExpr (.IsConstructor (.Variable x) c)
      (.IfExpr (.FunctionInvocation pos [Y] [.ADTSelector (.ADTSelector (.Variable x) f) N.tree])
        (invChecks N pos x rest) (.BooleanLiteral false))
      (invChecks N pos x rest)

section
variable {A : Asm} {O : Oracle} {P : Program} {N : Names} {pos : Id} {fuel : Int}

theorem ev_bool_true {env : Env} {e : Expr} (h : feval_boolA A noGraph O P fuel env e = .Ok true) :
    fevalA A noGraph O P fuel env e = .Ok (.BoolV true) := by
  simp only [feval_boolA] at h
  split at h
  · rename_i v hv
    cases v <;> simp at h
    rw [hv, h]
  all_goals cases h

/-- Where the checks give `true` on a value of the constructor `c`, `pos` gives `true` on the trees of the fields
that they check of `c`. -/
theorem invChecks_true {env : Env} {x c : Id} {tps : List Ty} {vs : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c tps vs)) :
    ∀ {cks : List (Id × Id × Ty)}, fevalA A noGraph O P fuel env (invChecks N pos x cks) = .Ok (.BoolV true) →
      ∀ f Y, (c, f, Y) ∈ cks → ∃ u,
        fevalA A noGraph O P fuel env (.ADTSelector (.ADTSelector (.Variable x) f) N.tree) = .Ok u ∧
        fcallA A noGraph O P fuel pos [Y] (env_types env) [u] = .Ok (.BoolV true)
  | [], _, _, _, hm => by cases hm
  | (c0, f0, Y0) :: rest, h, f, Y, hm => by
    obtain ⟨b, hb, h⟩ := ev_if h
    simp only [feval_boolA, fevalA, hx] at hb
    cases hb
    by_cases hc : c0 = c
    · subst hc
      simp only [decide_true, ite_true] at h
      obtain ⟨b', hb', h⟩ := ev_if h
      cases b'
      · simp [fevalA] at h
      simp only [ite_true] at h
      rcases List.mem_cons.1 hm with e | hm
      · simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl, rfl⟩ := e
        have hb' := ev_bool_true hb'
        rw [fevalA] at hb'
        simp only [feval_listA] at hb'
        cases hu : fevalA A noGraph O P fuel env (((Expr.Variable x).ADTSelector f).ADTSelector N.tree) with
        | Ok u => rw [hu] at hb'; exact ⟨u, rfl, hb'⟩
        | _ => rw [hu] at hb'; cases hb'
      · exact invChecks_true hx h f Y hm
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at h
      rcases List.mem_cons.1 hm with e | hm
      · simp only [Prod.mk.injEq] at e; exact absurd e.1.symm hc
      · exact invChecks_true hx h f Y hm

end

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {q : FunctionEquality} {ft : FunctionTypes} {N : Names}
open Inox.Joined

/-- The values of the encoder's trees have their shape, where the program has the encoder's trees. -/
theorem shape_of_tcva {A : Ask} {inv bi : Id} (hB : HasBags N (.Program fs cs ss is q ft))
    (hS : HasSort N inv bi (.Program fs cs ss is q ft)) (hOt : OnlyTrees N (.Program fs cs ss is q ft)) {K : Ty}
    (hK : erase K = K) :
    ∀ (s : Nat) (t : Value), sizeOf t < s → TCVA A (.Program fs cs ss is q ft) (.ADTType N.bag [K]) t →
      ∃ d ks, Shape N (fun _ => True) t d ks
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | s + 1, t, hs, ht => by
    obtain ⟨⟨_, _, -⟩, hn, he⟩ := id hB
    obtain ⟨-, hsr', hl⟩ := id hS
    obtain ⟨c, xs, Fs, rfl, hFs, hxs⟩ := tcv_adt ht
    have hc : c = N.node ∨ c = N.elem ∨ c = N.leaf := by
      simp only [ctorTys, pCs, pSs] at hFs
      split at hFs
      · next hk _ =>
        split at hFs
        · next hb =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          cases hb.1
          exact hOt _ _ _ hk
        · cases hFs
      · cases hFs
    rcases hc with rfl | rfl | rfl
    · simp [ctorTys, pCs, pSs, hn, hsr', param_types, Inox.Local.tsubst, Inox.Local.tsubsts, esubst, List.lookup] at hFs
      subst hFs
      simp only [erase_all, erase, hK] at hxs
      obtain _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ := hxs
      obtain ⟨n, rfl⟩ := tree_int h1
      obtain ⟨d1, ks1, k1⟩ := shape_of_tcva hB hS hOt hK s _ (by simp at hs ⊢; omega) h2
      obtain ⟨d2, ks2, k2⟩ := shape_of_tcva hB hS hOt hK s _ (by simp at hs ⊢; omega) h3
      exact ⟨_, _, .node _ _ _ _ _ _ _ _ k1 k2⟩
    · simp [ctorTys, pCs, pSs, he, hsr', param_types, Inox.Local.tsubst, esubst, List.lookup] at hFs
      subst hFs
      simp only [erase_all, erase, hK] at hxs
      obtain _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ := hxs
      obtain ⟨n, rfl⟩ := tree_int h2
      exact ⟨_, _, .elem _ _ _ trivial⟩
    · simp [ctorTys, pCs, pSs, hl, hsr', param_types] at hFs
      subst hFs
      cases hxs
      exact ⟨_, _, .leaf _⟩
end

/-- The program gives the sort `s` the invariant of the checks `cks`. -/
def HasInvChecks (N : Names) (pos s : Id) (cks : List (Id × Id × Ty)) : Program → Prop
  | .Program fs _ ss _ _ _ => ∃ k tparams f eqf, lookup_sort ss s = .Ok (.Sort k tparams (some f) eqf) ∧
      ∃ g tps x pts r, lookup_fun fs f = .Ok (.FunDef g tps [x] pts r (invChecks N pos x cks))

/-- The checks `cks` check every field of the constructors of the sort `s` whose type is a bag, and the fields of
each constructor have distinct names. -/
def Covers (N : Names) (s : Id) (cks : List (Id × Id × Ty)) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c c' fs, lookup_ctor cs c = .Ok (.Constructor c' s fs) →
      (param_ids fs).Nodup ∧ ∀ f Y, Param.Param f (.ADTType N.wbag [Y]) ∈ fs → (c, f, Y) ∈ cks

/-- The fields `xs` of a value of the constructor `c` of the sort `s`, where their types are bags, wrap trees that are
sums. -/
def FieldTrees (P : Program) (N : Names) (s c : Id) (xs : List Value) : Prop :=
  ∀ c' fs, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) → ∀ (j : Nat) f Y,
    fs[j]? = some (.Param f (.ADTType N.wbag [Y])) → ∃ tps t, xs[j]? = some (.ADTV N.wrap tps [t]) ∧ SumTree N t

theorem select_field_at : ∀ {fs : List Param} {xs : List Value} {j : Nat} {f : Id} {T : Ty} {w : Value},
    (param_ids fs).Nodup → fs[j]? = some (.Param f T) → xs[j]? = some w → select_field fs xs f = .Ok w
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | .Param g U :: fs, x :: xs, 0, f, T, w, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    subst h2
    simp [select_field]
  | .Param g U :: fs, x :: xs, j + 1, f, T, w, hd, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [param_ids, List.nodup_cons] at hd
    have hne : g ≠ f := by
      rintro rfl
      apply hd.1
      clear hd h2
      induction fs generalizing j with
      | nil => simp at h1
      | cons p fs ih =>
        obtain ⟨g', U'⟩ := p
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at h1
          simp [param_ids, h1.1]
        | succ j =>
          simp only [List.getElem?_cons_succ] at h1
          simp only [param_ids, List.mem_cons]; exact .inr (ih j h1)
    simp only [select_field, hne, dite_false]
    exact select_field_at hd.2 h1 h2

theorem tcvla_getElem {A' : Ask} {P : Program} : ∀ {Ts : List Ty} {xs : List Value} {j : Nat} {T : Ty},
    TCVLA A' P Ts xs → Ts[j]? = some T → ∃ w, xs[j]? = some w ∧ TCVA A' P T w
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, .cons h _, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨_, rfl, h⟩
  | _ :: _, _ :: _, j + 1, _, .cons _ h, e => by
    simp only [List.getElem?_cons_succ] at e ⊢; exact tcvla_getElem h e

section
variable {O : Oracle} {P : Program}
open Inox.QaFree

/-- A call without the guard that reads no answers has its value in the evaluator of the proofs. -/
theorem fcall_of_call_false (hO : O.Sound) {F : Id → Bool} (hF : QaProg F P) {n : Int} {f : Id} (hf : F f = true)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (h : call O P false n f tps tenv vs = .Ok r) :
    fcallA (asmC noGraph O P) noGraph O P n f tps tenv vs = .Ok r := by
  rw [feq_call (fun _ env e => feval_eq_asmC O P (n - 1) env e) f tps tenv vs]
  exact call_with_of_false hO hF hf h

end

theorem param_types_getElem : ∀ {fs : List Param} {j : Nat} {f : Id} {T : Ty},
    fs[j]? = some (.Param f T) → (param_types fs)[j]? = some T
  | [], _, _, _, h => by simp at h
  | .Param _ _ :: _, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at h
    simp [param_types, h.2]
  | .Param _ _ :: _, j + 1, _, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [param_types, List.getElem?_cons_succ]; exact param_types_getElem h

theorem erase_all_getElem : ∀ {ts : List Ty} {j : Nat} {T : Ty}, ts[j]? = some T → (erase_all ts)[j]? = some (erase T)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; simp [erase_all, h]
  | _ :: _, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h; simp only [erase_all, List.getElem?_cons_succ]; exact erase_all_getElem h

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {q : FunctionEquality} {ft : FunctionTypes} {N : Names}
open Inox.QaFree

/-- **Where the invariant of the checks holds, the fields of bags wrap trees that are sums**, in values of the sort
as `TCVA` asks, where the checks cover the fields of bags of the sort. -/
theorem fieldTrees_of_invAt (hO : O.Sound) (hN : N.Distinct) {inv bi eq : Id}
    (hB : HasBags N (.Program fs cs ss is q ft)) (hS : HasSort N inv bi (.Program fs cs ss is q ft))
    (hW : HasWrap N eq (.Program fs cs ss is q ft)) (hOt : OnlyTrees N (.Program fs cs ss is q ft))
    (hOw : OnlyWrap N (.Program fs cs ss is q ft)) {F : Id → Bool} (hF : QaProg F (.Program fs cs ss is q ft))
    {pos s : Id} {cks : List (Id × Id × Ty)} (hP : HasPos N pos (.Program fs cs ss is q ft))
    (hI : HasInvChecks N pos s cks (.Program fs cs ss is q ft)) (hC : Covers N s cks (.Program fs cs ss is q ft))
    {A : Ask} {tps : List Ty} {v : Value} (hv : TCVA A (.Program fs cs ss is q ft) (.ADTType s tps) v)
    (ha : InvAt O (.Program fs cs ss is q ft) s tps v) :
    ∃ c xs, v = .ADTV c tps xs ∧ FieldTrees (.Program fs cs ss is q ft) N s c xs := by
  obtain ⟨c, xs, Fs, rfl, hFs, hxs⟩ := tcv_adt hv
  refine ⟨c, xs, rfl, ?_⟩
  obtain ⟨k, tparams, f, eqf, hs, g, tps0, x, pts, r, hfd⟩ := hI
  obtain ⟨us, tenv, n, -, hc⟩ := ha k tparams f eqf hs
  have hff : F f = true := (hF.2 _ _ _ _ _ hs).1
  have hc := fcall_of_call_false hO hF hff hc
  rw [fcallA] at hc
  split at hc
  · cases hc
  simp only [hfd, bind_all] at hc
  intro c' fs' hcl j f' Y hj
  simp only [pCs] at hcl
  obtain ⟨hnd, hcov⟩ := hC c c' fs' hcl
  have hm := hcov f' Y (List.mem_of_getElem? hj)
  obtain ⟨u, hu, hpos⟩ := invChecks_true (x := x) (c := c) (tps := tps) (vs := xs) (by simp [lookup_var, env_vars]) hc f' Y hm
  simp only [ctorTys, pCs, pSs, hcl, hs] at hFs
  split at hFs
  swap
  · cases hFs
  cases hFs
  have hT := erase_all_getElem (by rw [List.getElem?_map, param_types_getElem hj]; rfl :
    ((param_types fs').map (esubst fun x => (tparams.zip tps).lookup x))[j]? =
      some (esubst (fun x => (tparams.zip tps).lookup x) (.ADTType N.wbag [Y])))
  obtain ⟨w, hwj, hw⟩ := tcvla_getElem hxs hT
  simp only [esubst, erase, erase_all, Inox.Local.tsubst, Inox.Local.tsubsts] at hw
  obtain ⟨c2, xs2, Fs2, rfl, hFs2, hxs2⟩ := tcv_adt hw
  obtain ⟨hwc, hws⟩ := hW
  have hc2 : c2 = N.wrap := by
    simp only [ctorTys, pCs, pSs] at hFs2
    split at hFs2
    · next hk _ =>
      split at hFs2
      · next hb =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        cases hb.1
        exact hOw _ _ _ hk
      · cases hFs2
    · cases hFs2
  subst hc2
  simp [ctorTys, pCs, pSs, hwc, hws, param_types, Inox.Local.tsubst, Inox.Local.tsubsts, esubst, List.lookup] at hFs2
  subst hFs2
  obtain _ | ⟨ht, _ | _⟩ := hxs2
  rename_i t
  simp only [erase_all, erase] at ht
  obtain ⟨d, ks, hsh⟩ := shape_of_tcva hB hS hOt (erase_erase _) _ t (Nat.lt_succ_self _) ht
  refine ⟨_, t, hwj, ?_⟩
  have hsel := select_field_at hnd hj hwj
  simp [fevalA, lookup_var, env_vars, hcl, hsel, hwc, select_field] at hu
  subst hu
  exact pos_sumTree hO hN hB hP hsh _ _ _ hpos

end

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {q : FunctionEquality} {ft : FunctionTypes} {N : Names}
open Inox.QaFree

/-- The values that `Ask.checked` asks for satisfy the invariants of their sorts. -/
theorem tcva_checked_invAt {P : Program} {s : Id} {tps : List Ty} {v : Value}
    (h : TCVA (.checked O P) P (.ADTType s tps) v) : InvAt O P s tps v := by
  cases h with
  | base h => simp [baseV] at h
  | adt hF h _ hta => rename_i hA; exact hA.out.2 s tps rfl

/-- The conditions on the encoded program under which the fields of bags of the values of the sort `s` wrap sums:
it has the encoder's bags, `pos`, and the invariant of the checks `cks` that cover the fields of bags of `s`. -/
structure InvSums (O : Oracle) (N : Names) (pos s : Id) (cks : List (Id × Id × Ty)) (P : Program) : Prop where
  distinct : N.Distinct
  bags : HasBags N P
  sorts : ∃ inv bi eq, HasSort N inv bi P ∧ HasWrap N eq P
  trees : OnlyTrees N P
  wraps : OnlyWrap N P
  hasPos : HasPos N pos P
  invs : HasInvChecks N pos s cks P
  covers : Covers N s cks P

/-- **The data that evaluation gives has its fields of bags tidy**: the values of a sort whose invariant checks its
fields of bags (`InvSums`), as `Ask.checked` asks, have these fields wrap trees that are sums. -/
theorem checked_fieldTrees (hO : O.Sound) {F : Id → Bool} (hF : QaProg F (.Program fs cs ss is q ft))
    {pos s : Id} {cks : List (Id × Id × Ty)} (hI : InvSums O N pos s cks (.Program fs cs ss is q ft))
    {tps : List Ty} {v : Value}
    (h : TCVA (.checked O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft) (.ADTType s tps) v) :
    ∃ c xs, v = .ADTV c tps xs ∧ FieldTrees (.Program fs cs ss is q ft) N s c xs :=
  have ⟨_, _, _, hS, hW⟩ := hI.sorts
  fieldTrees_of_invAt hO hI.distinct hI.bags hS hW hI.trees hI.wraps hF hI.hasPos hI.invs hI.covers h
    (tcva_checked_invAt h)

/-- `checked_fieldTrees` of the results of evaluation, in environments of data as `Ask.checked` asks
(`eval_checked`). -/
theorem eval_fieldTrees [KeepsAdmitted O (.Program fs cs ss is q ft)]
    [EvalAdmits (.admitted O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft)] (hO : O.Sound)
    {F : Id → Bool} (hF : QaProg F (.Program fs cs ss is q ft)) (hB : AllInvsBool O (.Program fs cs ss is q ft))
    {pos s : Id} {cks : List (Id × Id × Ty)} (hI : InvSums O N pos s cks (.Program fs cs ss is q ft))
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk (.Program fs cs ss is q ft) GT) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hT : tcE cs ss GT σ Γ e = some T) (hL : LamsOk (.admitted O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft) GT σ Γ e)
    {tys : List TypeBinding} {vs : List Binding}
    (hE : CtxVA (.checked O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft) Γ vs)
    (hb : CtxBound Γ vs e) (hag : TyAgree σ tys) (hTI : TysOk (.Program fs cs ss is q ft) σ tys) {n : Int}
    {v : Value} (hv : eval_with O qa (.Program fs cs ss is q ft) true n (.Env tys vs) e = .Ok v) {tps : List Ty}
    (he : erase T = .ADTType s tps) :
    ∃ c xs, v = .ADTV c tps xs ∧ FieldTrees (.Program fs cs ss is q ft) N s c xs := by
  have h := eval_checked hO hF hB hqa hGT hT hL hE hb hag hTI hv
  rw [he] at h
  exact checked_fieldTrees hO hF hI h

/-- `checked_fieldTrees` of the results of function values, as `Ask.checked` asks, on arguments as it asks, such as
the values of types without function values (`checked_of_typed`). -/
theorem apply_fieldTrees [KeepsAdmitted O (.Program fs cs ss is q ft)]
    [EvalAdmits (.admitted O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft)] (hO : O.Sound)
    {F : Id → Bool} (hF : QaProg F (.Program fs cs ss is q ft)) (hB : AllInvsBool O (.Program fs cs ss is q ft))
    {pos s : Id} {cks : List (Id × Id × Ty)} (hI : InvSums O N pos s cks (.Program fs cs ss is q ft))
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {Ts : List Ty} {tps : List Ty} {f : Value}
    (hf : TCVA (.checked O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft) (.FunctionType Ts (.ADTType s tps)) f)
    {xs : List Value} (hx : TCVLA (.checked O (.Program fs cs ss is q ft)) (.Program fs cs ss is q ft) Ts xs) {n : Int}
    {r : Value} (hr : apply_with O qa (.Program fs cs ss is q ft) true n f xs = .Ok r) :
    ∃ c ys, r = .ADTV c tps ys ∧ FieldTrees (.Program fs cs ss is q ft) N s c ys := by
  have := collsOk_checked hO hF hB hqa
  exact checked_fieldTrees hO hF hI (apply_with_tcv hO qa hf hx hr)

end

end Inox.Bags
