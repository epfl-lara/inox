/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.BodyInst2Sound
public import Inox.Reached.LetAlls
public import Inox.Rules.Typed
public import Inox.AdtTypings.Sound
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# N-ary, arbitrary-term, and refined-program function-body quantifier instantiation

This module generalizes `Inox/Reached/BodyInst2.lean` and `Inox/Reached/BodyInst2Sound.lean`
from 2-variable `.UConst` instantiation to:
1. Arbitrary-arity (`≥ 1`), arbitrary well-typed binder-free SMT term quantifier instantiation
   (`stripExs`, `matchBoundVars`, `substVars`, `instN`, `forallN_inst`, `instN_sound`).
2. Extended body quantifier extraction (`bodyAssumesN`) traversing `PropAssume`, `Assume`, `And`,
   `PropAnd`, `Let`, and `IfExpr`.
3. Plain N-ary body quantifier rules (`bodyInstNB`, `Paths.bodyInstN`) and refined-program N-ary
   body quantifier rules (`bodyInstNR`, `Paths.bodyInstNR`) for ground and `AdtOk`-typed
   parameters; both also after the local values of a body (`qasms`, `letInstNB`, `letInstNRB`).
4. Intended-model bridge (`bodyInstNI`, `holds_bodyInstNI`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Semantics
open Inox.Model

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## 1. Arbitrary-arity, arbitrary-term quantifier instantiation on SMT terms -/

/-- Peels nested `.exists s T ...` binders from an SMT term, returning the binder list and inner
body. -/
def stripExs : SmtTerm → List (native_String × SmtType) × SmtTerm
  | .exists s T b =>
    let res := stripExs b
    ((s, T) :: res.1, res.2)
  | t => ([], t)

set_option linter.internalConstructors false in
theorem stripExs_eq : ∀ {t : SmtTerm} {ks : List (native_String × SmtType)} {b : SmtTerm},
    stripExs t = (ks, b) → t = exs ks b
  | .exists s T t', ks, b, h => by
    simp only [stripExs] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp only [exs]
    congr 1
    exact stripExs_eq rfl
  | .None, _, _, h | .Boolean _, _, _, h | .Numeral _, _, _, h | .Rational _, _, _, h
  | .String _, _, _, h | .Binary _ _, _, _, h | .Apply _ _, _, _, h | .Var _ _, _, _, h
  | .DtCons _ _ _, _, _, h | .DtSel _ _ _ _, _, _, h | .DtTester _ _ _, _, _, h
  | .UConst _ _, _, _, h | .ite _ _ _, _, _, h | .not _, _, _, h | .or _ _, _, _, h
  | .and _ _, _, _, h | .imp _ _, _, _, h | .xor _ _, _, _, h | .eq _ _, _, _, h
  | ._at_purify _, _, _, h | .plus _ _, _, _, h | .neg _ _, _, _, h | .mult _ _, _, _, h
  | .lt _ _, _, _, h | .leq _ _, _, _, h | .gt _ _, _, _, h | .geq _ _, _, _, h
  | .to_real _, _, _, h | .to_int _, _, _, h | .is_int _, _, _, h | .abs _, _, _, h
  | .uneg _, _, _, h | .div _ _, _, _, h | .mod _ _, _, _, h | .divisible _ _, _, _, h
  | .int_pow2 _, _, _, h | .int_log2 _, _, _, h | .div_total _ _, _, _, h
  | .mod_total _ _, _, _, h | .select _ _, _, _, h | .store _ _ _, _, _, h
  | .map_diff _ _, _, _, h | .concat _ _, _, _, h | .extract _ _ _, _, _, h
  | .repeat _ _, _, _, h | .bvnot _, _, _, h | .bvand _ _, _, _, h | .bvor _ _, _, _, h
  | .bvnand _ _, _, _, h | .bvnor _ _, _, _, h | .bvxor _ _, _, _, h | .bvxnor _ _, _, _, h
  | .bvcomp _ _, _, _, h | .bvneg _, _, _, h | .bvadd _ _, _, _, h | .bvmul _ _, _, _, h
  | .bvudiv _ _, _, _, h | .bvurem _ _, _, _, h | .bvsub _ _, _, _, h | .bvsdiv _ _, _, _, h
  | .bvsrem _ _, _, _, h | .bvsmod _ _, _, _, h | .bvult _ _, _, _, h | .bvule _ _, _, _, h
  | .bvugt _ _, _, _, h | .bvuge _ _, _, _, h | .bvslt _ _, _, _, h | .bvsle _ _, _, _, h
  | .bvsgt _ _, _, _, h | .bvsge _ _, _, _, h | .bvshl _ _, _, _, h | .bvlshr _ _, _, _, h
  | .bvashr _ _, _, _, h | .zero_extend _ _, _, _, h | .sign_extend _ _, _, _, h
  | .rotate_left _ _, _, _, h | .rotate_right _ _, _, _, h | .bvuaddo _ _, _, _, h
  | .bvnego _, _, _, h | .bvsaddo _ _, _, _, h | .bvumulo _ _, _, _, h | .bvsmulo _ _, _, _, h
  | .bvusubo _ _, _, _, h | .bvssubo _ _, _, _, h | .bvsdivo _ _, _, _, h
  | .seq_empty _, _, _, h | .str_len _, _, _, h | .str_concat _ _, _, _, h
  | .str_substr _ _ _, _, _, h | .str_contains _ _, _, _, h | .str_replace _ _ _, _, _, h
  | .str_indexof _ _ _, _, _, h | .str_at _ _, _, _, h | .str_prefixof _ _, _, _, h
  | .str_suffixof _ _, _, _, h | .str_rev _, _, _, h | .str_update _ _ _, _, _, h
  | .str_to_lower _, _, _, h | .str_to_upper _, _, _, h | .str_to_code _, _, _, h
  | .str_from_code _, _, _, h | .str_is_digit _, _, _, h | .str_to_int _, _, _, h
  | .str_from_int _, _, _, h | .str_lt _ _, _, _, h | .str_leq _ _, _, _, h
  | .str_replace_all _ _ _, _, _, h | .str_replace_re _ _ _, _, _, h
  | .str_replace_re_all _ _ _, _, _, h | .str_indexof_re _ _ _, _, _, h
  | .re_allchar, _, _, h | .re_none, _, _, h | .re_all, _, _, h | .str_to_re _, _, _, h
  | .re_mult _, _, _, h | .re_plus _, _, _, h | .re_exp _ _, _, _, h | .re_opt _, _, _, h
  | .re_comp _, _, _, h | .re_range _ _, _, _, h | .re_concat _ _, _, _, h
  | .re_inter _ _, _, _, h | .re_union _ _, _, _, h | .re_diff _ _, _, _, h
  | .re_loop _ _ _, _, _, h | .str_in_re _ _, _, _, h | .seq_unit _, _, _, h
  | .seq_nth _ _, _, _, h | .str_indexof_re_split _ _ _, _, _, h | .seq_diff _ _, _, _, h
  | ._at_strings_occur_index _ _ _, _, _, h | ._at_strings_occur_index_re _ _ _, _, _, h
  | .choice _ _ _, _, _, h | .set_empty _, _, _, h | .set_singleton _, _, _, h
  | .set_union _ _, _, _, h | .set_inter _ _, _, _, h | .set_minus _ _, _, _, h
  | .set_member _ _, _, _, h | .set_subset _ _, _, _, h | .qdiv _ _, _, _, h
  | .qdiv_total _ _, _, _, h | .forall _ _ _, _, _, h | .bind _ _ _ _, _, _, h
  | .int_to_bv _ _, _, _, h | .ubv_to_int _, _, _, h | .sbv_to_int _, _, _, h => by
    simp only [stripExs] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl

def addBoundBinding (s : native_String) (T : SmtType) (u : SmtTerm)
    (acc : List (native_String × SmtType × SmtTerm)) :
    Option (List (native_String × SmtType × SmtTerm)) :=
  match acc.find? (fun e => e.1 == s && e.2.1 == T) with
  | some (_, _, u') => if u == u' then some acc else none
  | none => some ((s, T, u) :: acc)

set_option linter.internalConstructors false in
def matchBoundVarsAux : SmtTerm → SmtTerm →
    List (native_String × SmtType × SmtTerm) →
    Option (List (native_String × SmtType × SmtTerm))
  | .Var s T, ψ, acc => addBoundBinding s T ψ acc
  | .None, .None, acc => some acc
  | .Boolean b1, .Boolean b2, acc => if b1 == b2 then some acc else none
  | .Numeral i1, .Numeral i2, acc => if i1 == i2 then some acc else none
  | .Rational r1, .Rational r2, acc => if r1 == r2 then some acc else none
  | .String s1, .String s2, acc => if s1 == s2 then some acc else none
  | .Binary i1 j1, .Binary i2 j2, acc => if i1 == i2 && j1 == j2 then some acc else none
  | .DtCons s1 dd1 i1, .DtCons s2 dd2 i2, acc =>
    if s1 == s2 && dd1 == dd2 && i1 == i2 then some acc else none
  | .DtSel s1 dd1 i1 j1, .DtSel s2 dd2 i2 j2, acc =>
    if s1 == s2 && dd1 == dd2 && i1 == i2 && j1 == j2 then some acc else none
  | .DtTester s1 dd1 i1, .DtTester s2 dd2 i2, acc =>
    if s1 == s2 && dd1 == dd2 && i1 == i2 then some acc else none
  | .UConst s1 T1, .UConst s2 T2, acc =>
    if s1 == s2 && T1 == T2 then some acc else none
  | .seq_empty T1, .seq_empty T2, acc => if T1 == T2 then some acc else none
  | .re_allchar, .re_allchar, acc => some acc
  | .re_none, .re_none, acc => some acc
  | .re_all, .re_all, acc => some acc
  | .set_empty T1, .set_empty T2, acc => if T1 == T2 then some acc else none
  | .not a1, .not a2, acc => matchBoundVarsAux a1 a2 acc
  | ._at_purify a1, ._at_purify a2, acc => matchBoundVarsAux a1 a2 acc
  | .to_real a1, .to_real a2, acc => matchBoundVarsAux a1 a2 acc
  | .to_int a1, .to_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .is_int a1, .is_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .abs a1, .abs a2, acc => matchBoundVarsAux a1 a2 acc
  | .uneg a1, .uneg a2, acc => matchBoundVarsAux a1 a2 acc
  | .int_pow2 a1, .int_pow2 a2, acc => matchBoundVarsAux a1 a2 acc
  | .int_log2 a1, .int_log2 a2, acc => matchBoundVarsAux a1 a2 acc
  | .bvnot a1, .bvnot a2, acc => matchBoundVarsAux a1 a2 acc
  | .bvneg a1, .bvneg a2, acc => matchBoundVarsAux a1 a2 acc
  | .bvnego a1, .bvnego a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_len a1, .str_len a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_rev a1, .str_rev a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_to_lower a1, .str_to_lower a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_to_upper a1, .str_to_upper a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_to_code a1, .str_to_code a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_from_code a1, .str_from_code a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_is_digit a1, .str_is_digit a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_to_int a1, .str_to_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_from_int a1, .str_from_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .str_to_re a1, .str_to_re a2, acc => matchBoundVarsAux a1 a2 acc
  | .re_mult a1, .re_mult a2, acc => matchBoundVarsAux a1 a2 acc
  | .re_plus a1, .re_plus a2, acc => matchBoundVarsAux a1 a2 acc
  | .re_opt a1, .re_opt a2, acc => matchBoundVarsAux a1 a2 acc
  | .re_comp a1, .re_comp a2, acc => matchBoundVarsAux a1 a2 acc
  | .seq_unit a1, .seq_unit a2, acc => matchBoundVarsAux a1 a2 acc
  | .set_singleton a1, .set_singleton a2, acc => matchBoundVarsAux a1 a2 acc
  | .ubv_to_int a1, .ubv_to_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .sbv_to_int a1, .sbv_to_int a2, acc => matchBoundVarsAux a1 a2 acc
  | .Apply a1 b1, .Apply a2 b2, acc
  | .or a1 b1, .or a2 b2, acc
  | .and a1 b1, .and a2 b2, acc
  | .imp a1 b1, .imp a2 b2, acc
  | .xor a1 b1, .xor a2 b2, acc
  | .eq a1 b1, .eq a2 b2, acc
  | .plus a1 b1, .plus a2 b2, acc
  | .neg a1 b1, .neg a2 b2, acc
  | .mult a1 b1, .mult a2 b2, acc
  | .lt a1 b1, .lt a2 b2, acc
  | .leq a1 b1, .leq a2 b2, acc
  | .gt a1 b1, .gt a2 b2, acc
  | .geq a1 b1, .geq a2 b2, acc
  | .div a1 b1, .div a2 b2, acc
  | .mod a1 b1, .mod a2 b2, acc
  | .divisible a1 b1, .divisible a2 b2, acc
  | .div_total a1 b1, .div_total a2 b2, acc
  | .mod_total a1 b1, .mod_total a2 b2, acc
  | .select a1 b1, .select a2 b2, acc
  | .map_diff a1 b1, .map_diff a2 b2, acc
  | .concat a1 b1, .concat a2 b2, acc
  | .repeat a1 b1, .repeat a2 b2, acc
  | .bvand a1 b1, .bvand a2 b2, acc
  | .bvor a1 b1, .bvor a2 b2, acc
  | .bvnand a1 b1, .bvnand a2 b2, acc
  | .bvnor a1 b1, .bvnor a2 b2, acc
  | .bvxor a1 b1, .bvxor a2 b2, acc
  | .bvxnor a1 b1, .bvxnor a2 b2, acc
  | .bvcomp a1 b1, .bvcomp a2 b2, acc
  | .bvadd a1 b1, .bvadd a2 b2, acc
  | .bvmul a1 b1, .bvmul a2 b2, acc
  | .bvudiv a1 b1, .bvudiv a2 b2, acc
  | .bvurem a1 b1, .bvurem a2 b2, acc
  | .bvsub a1 b1, .bvsub a2 b2, acc
  | .bvsdiv a1 b1, .bvsdiv a2 b2, acc
  | .bvsrem a1 b1, .bvsrem a2 b2, acc
  | .bvsmod a1 b1, .bvsmod a2 b2, acc
  | .bvult a1 b1, .bvult a2 b2, acc
  | .bvule a1 b1, .bvule a2 b2, acc
  | .bvugt a1 b1, .bvugt a2 b2, acc
  | .bvuge a1 b1, .bvuge a2 b2, acc
  | .bvslt a1 b1, .bvslt a2 b2, acc
  | .bvsle a1 b1, .bvsle a2 b2, acc
  | .bvsgt a1 b1, .bvsgt a2 b2, acc
  | .bvsge a1 b1, .bvsge a2 b2, acc
  | .bvshl a1 b1, .bvshl a2 b2, acc
  | .bvlshr a1 b1, .bvlshr a2 b2, acc
  | .bvashr a1 b1, .bvashr a2 b2, acc
  | .zero_extend a1 b1, .zero_extend a2 b2, acc
  | .sign_extend a1 b1, .sign_extend a2 b2, acc
  | .rotate_left a1 b1, .rotate_left a2 b2, acc
  | .rotate_right a1 b1, .rotate_right a2 b2, acc
  | .bvuaddo a1 b1, .bvuaddo a2 b2, acc
  | .bvsaddo a1 b1, .bvsaddo a2 b2, acc
  | .bvumulo a1 b1, .bvumulo a2 b2, acc
  | .bvsmulo a1 b1, .bvsmulo a2 b2, acc
  | .bvusubo a1 b1, .bvusubo a2 b2, acc
  | .bvssubo a1 b1, .bvssubo a2 b2, acc
  | .bvsdivo a1 b1, .bvsdivo a2 b2, acc
  | .str_concat a1 b1, .str_concat a2 b2, acc
  | .str_contains a1 b1, .str_contains a2 b2, acc
  | .str_at a1 b1, .str_at a2 b2, acc
  | .str_prefixof a1 b1, .str_prefixof a2 b2, acc
  | .str_suffixof a1 b1, .str_suffixof a2 b2, acc
  | .str_lt a1 b1, .str_lt a2 b2, acc
  | .str_leq a1 b1, .str_leq a2 b2, acc
  | .re_exp a1 b1, .re_exp a2 b2, acc
  | .re_range a1 b1, .re_range a2 b2, acc
  | .re_concat a1 b1, .re_concat a2 b2, acc
  | .re_inter a1 b1, .re_inter a2 b2, acc
  | .re_union a1 b1, .re_union a2 b2, acc
  | .re_diff a1 b1, .re_diff a2 b2, acc
  | .str_in_re a1 b1, .str_in_re a2 b2, acc
  | .seq_nth a1 b1, .seq_nth a2 b2, acc
  | .seq_diff a1 b1, .seq_diff a2 b2, acc
  | .set_union a1 b1, .set_union a2 b2, acc
  | .set_inter a1 b1, .set_inter a2 b2, acc
  | .set_minus a1 b1, .set_minus a2 b2, acc
  | .set_member a1 b1, .set_member a2 b2, acc
  | .set_subset a1 b1, .set_subset a2 b2, acc
  | .qdiv a1 b1, .qdiv a2 b2, acc
  | .qdiv_total a1 b1, .qdiv_total a2 b2, acc
  | .int_to_bv a1 b1, .int_to_bv a2 b2, acc =>
    match matchBoundVarsAux a1 a2 acc with
    | some acc' => matchBoundVarsAux b1 b2 acc'
    | none => none
  | .ite a1 b1 c1, .ite a2 b2 c2, acc
  | .store a1 b1 c1, .store a2 b2 c2, acc
  | .extract a1 b1 c1, .extract a2 b2 c2, acc
  | .str_substr a1 b1 c1, .str_substr a2 b2 c2, acc
  | .str_replace a1 b1 c1, .str_replace a2 b2 c2, acc
  | .str_indexof a1 b1 c1, .str_indexof a2 b2 c2, acc
  | .str_update a1 b1 c1, .str_update a2 b2 c2, acc
  | .str_replace_all a1 b1 c1, .str_replace_all a2 b2 c2, acc
  | .str_replace_re a1 b1 c1, .str_replace_re a2 b2 c2, acc
  | .str_replace_re_all a1 b1 c1, .str_replace_re_all a2 b2 c2, acc
  | .str_indexof_re a1 b1 c1, .str_indexof_re a2 b2 c2, acc
  | .re_loop a1 b1 c1, .re_loop a2 b2 c2, acc
  | .str_indexof_re_split a1 b1 c1, .str_indexof_re_split a2 b2 c2, acc
  | ._at_strings_occur_index a1 b1 c1, ._at_strings_occur_index a2 b2 c2, acc
  | ._at_strings_occur_index_re a1 b1 c1, ._at_strings_occur_index_re a2 b2 c2, acc =>
    match matchBoundVarsAux a1 a2 acc with
    | some acc1 =>
      match matchBoundVarsAux b1 b2 acc1 with
      | some acc2 => matchBoundVarsAux c1 c2 acc2
      | none => none
    | none => none
  | _, _, _ => none

/-- Structural matcher against a binder-free template body `b` and a candidate instance `ψ`,
collecting consistent bindings for bound `.Var` occurrences. -/
def matchBoundVars (b ψ : SmtTerm) : Option (List (native_String × SmtType × SmtTerm)) :=
  matchBoundVarsAux b ψ []

/-- Iterated bound-variable substitution (`substVar` applied from innermost to outermost). -/
def substVars : List (native_String × SmtType × SmtTerm) → SmtTerm → SmtTerm
  | [], t => t
  | (s, T, u) :: bs, t => substVar s T u (substVars bs t)

/-- Computes the ordered substitution list for binders `ks` using structural matches `rawBs`,
defaulting any unused bound variable `(s, T)` to `.Var s T`. -/
def mkInstSubst (ks : List (native_String × SmtType))
    (rawBs : List (native_String × SmtType × SmtTerm)) :
    List (native_String × SmtType × SmtTerm) :=
  ks.map fun k =>
    match rawBs.find? (fun e => e.1 == k.1 && e.2.1 == k.2) with
    | some (_, _, u) => (k.1, k.2, u)
    | none => (k.1, k.2, .Var k.1 k.2)

/-- Computable N-ary quantifier instantiation check on SMT terms: checks that `φ` has shape
`.not (exs ks (.not b))` with `noBinder b`, `__smtx_typeof b = .Bool`, every matched
substitution pair `(s, T, u)` satisfies `noBinder u`, `plainHead u`, `__smtx_typeof u = T`,
and `__smtx_type_wf T`, and `ψ = substVars bs b`. -/
def instN (φ ψ : SmtTerm) : Bool :=
  match φ with
  | .not inner =>
    let (ks, nb) := stripExs inner
    match nb with
    | .not b =>
      noBinder b && decide (__smtx_typeof b = .Bool) &&
      match matchBoundVars b ψ with
      | some rawBs =>
        let bs := mkInstSubst ks rawBs
        bs.all (fun e =>
          noBinder e.2.2 && plainHead e.2.2 &&
            decide (__smtx_typeof e.2.2 = e.2.1) && __smtx_type_wf e.2.1) &&
          decide (ψ = substVars bs b)
      | none => false
    | _ => false
  | _ => false

theorem noBinder_substVars_zip : ∀ (ks : List (native_String × SmtType)) (us : List SmtTerm)
    (b : SmtTerm),
    (∀ p ∈ ks.zip us, noBinder p.2 = true) →
    noBinder b = true →
    noBinder (substVars (ks.zipWith (fun k u => (k.1, k.2, u)) us) b) = true
  | [], _, b, _, hb => by simp [substVars, hb]
  | _, [], b, _, hb => by simp [substVars, hb]
  | k :: ks, u :: us, b, h, hb => by
    simp only [List.zipWith_cons_cons, substVars]
    exact noBinder_substVar k.1 k.2 (h (k, u) (.head _)) _
      (noBinder_substVars_zip ks us b (fun p hp => h p (.tail _ hp)) hb)

set_option linter.internalConstructors false in
theorem plainHead_substVar (s : native_String) (T : SmtType) {k : SmtTerm}
    (hkp : plainHead k = true) :
    ∀ t : SmtTerm, plainHead t = true → plainHead (substVar s T k t) = true
  | .Var x X, _ => by
    simp only [substVar]
    split
    · exact hkp
    · simp [plainHead]
  | .DtSel _ _ _ _, h => by simp [plainHead] at h
  | .DtTester _ _ _, h => by simp [plainHead] at h
  | .None, _ | .Boolean _, _ | .Numeral _, _ | .Rational _, _ | .String _, _
  | .Binary _ _, _ | .Apply _ _, _ | .DtCons _ _ _, _ | .UConst _ _, _
  | .ite _ _ _, _ | .not _, _ | .or _ _, _ | .and _ _, _ | .imp _ _, _ | .xor _ _, _
  | .eq _ _, _ | ._at_purify _, _ | .plus _ _, _ | .neg _ _, _ | .mult _ _, _
  | .lt _ _, _ | .leq _ _, _ | .gt _ _, _ | .geq _ _, _ | .to_real _, _ | .to_int _, _
  | .is_int _, _ | .abs _, _ | .uneg _, _ | .div _ _, _ | .mod _ _, _ | .divisible _ _, _
  | .int_pow2 _, _ | .int_log2 _, _ | .div_total _ _, _ | .mod_total _ _, _
  | .select _ _, _ | .store _ _ _, _ | .map_diff _ _, _ | .concat _ _, _
  | .extract _ _ _, _ | .repeat _ _, _ | .bvnot _, _ | .bvand _ _, _ | .bvor _ _, _
  | .bvnand _ _, _ | .bvnor _ _, _ | .bvxor _ _, _ | .bvxnor _ _, _ | .bvcomp _ _, _
  | .bvneg _, _ | .bvadd _ _, _ | .bvmul _ _, _ | .bvudiv _ _, _ | .bvurem _ _, _
  | .bvsub _ _, _ | .bvsdiv _ _, _ | .bvsrem _ _, _ | .bvsmod _ _, _ | .bvult _ _, _
  | .bvule _ _, _ | .bvugt _ _, _ | .bvuge _ _, _ | .bvslt _ _, _ | .bvsle _ _, _
  | .bvsgt _ _, _ | .bvsge _ _, _ | .bvshl _ _, _ | .bvlshr _ _, _ | .bvashr _ _, _
  | .zero_extend _ _, _ | .sign_extend _ _, _ | .rotate_left _ _, _ | .rotate_right _ _, _
  | .bvuaddo _ _, _ | .bvnego _, _ | .bvsaddo _ _, _ | .bvumulo _ _, _ | .bvsmulo _ _, _
  | .bvusubo _ _, _ | .bvssubo _ _, _ | .bvsdivo _ _, _ | .seq_empty _, _
  | .str_len _, _ | .str_concat _ _, _ | .str_substr _ _ _, _ | .str_contains _ _, _
  | .str_replace _ _ _, _ | .str_indexof _ _ _, _ | .str_at _ _, _ | .str_prefixof _ _, _
  | .str_suffixof _ _, _ | .str_rev _, _ | .str_update _ _ _, _ | .str_to_lower _, _
  | .str_to_upper _, _ | .str_to_code _, _ | .str_from_code _, _ | .str_is_digit _, _
  | .str_to_int _, _ | .str_from_int _, _ | .str_lt _ _, _ | .str_leq _ _, _
  | .str_replace_all _ _ _, _ | .str_replace_re _ _ _, _ | .str_replace_re_all _ _ _, _
  | .str_indexof_re _ _ _, _ | .re_allchar, _ | .re_none, _ | .re_all, _ | .str_to_re _, _
  | .re_mult _, _ | .re_plus _, _ | .re_exp _ _, _ | .re_opt _, _ | .re_comp _, _
  | .re_range _ _, _ | .re_concat _ _, _ | .re_inter _ _, _ | .re_union _ _, _
  | .re_diff _ _, _ | .re_loop _ _ _, _ | .str_in_re _ _, _ | .seq_unit _, _
  | .seq_nth _ _, _ | .str_indexof_re_split _ _ _, _ | .seq_diff _ _, _
  | ._at_strings_occur_index _ _ _, _ | ._at_strings_occur_index_re _ _ _, _
  | .choice _ _ _, _ | .set_empty _, _ | .set_singleton _, _ | .set_union _ _, _
  | .set_inter _ _, _ | .set_minus _ _, _ | .set_member _ _, _ | .set_subset _ _, _
  | .qdiv _ _, _ | .qdiv_total _ _, _ | .forall _ _ _, _ | .exists _ _ _, _
  | .bind _ _ _ _, _ | .int_to_bv _ _, _ | .ubv_to_int _, _ | .sbv_to_int _, _ => by
    simp [substVar, plainHead]

theorem eval_apply_plainHead (M : SmtModel) {f a : SmtTerm} (hf : plainHead f = true) :
    __smtx_model_eval M (.Apply f a) =
      __smtx_model_eval_apply M (__smtx_model_eval M f) (__smtx_model_eval M a) := by
  cases f <;> simp_all [plainHead, __smtx_model_eval]

set_option linter.internalConstructors false in
/-- Generalizes `eval_substVar` to arbitrary `plainHead` terms `k` (allowing `.Var` inside `k`). -/
theorem eval_substVar_nb (s : native_String) (T : SmtType) {k : SmtTerm}
    (hkp : plainHead k = true) (M : SmtModel) :
    ∀ (t : SmtTerm), noBinder t = true →
      __smtx_model_eval M (substVar s T k t) =
        __smtx_model_eval (native_model_push M s T (__smtx_model_eval M k)) t
  | .Var x X, _ => by
    simp only [substVar]
    by_cases h : x = s ∧ X = T
    · rcases h with ⟨rfl, rfl⟩
      simp [__smtx_model_eval, var_push_self]
    · split
      · next heq => exact absurd heq h
      · simp only [__smtx_model_eval]
        exact (Inox.Fresh.var_push_other M (__smtx_model_eval M k) h).symm
  | .UConst x X, _ => by
    simp only [substVar, __smtx_model_eval]
    exact (lookup_push M s T (__smtx_model_eval M k) x X).symm
  | .choice _ _ _, hb | .forall _ _ _, hb | .exists _ _ _, hb | .bind _ _ _ _, hb => by
    simp [noBinder] at hb
  | .Apply f a, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    have iha := eval_substVar_nb s T hkp M a hb.2
    cases hfp : plainHead f with
    | false =>
      cases f with
      | DtSel _ _ _ _ =>
        simp only [substVar, __smtx_model_eval, iha, __smtx_model_eval_dt_sel,
          lookup_push, model_eval_apply_push]
      | DtTester _ _ _ =>
        simp only [substVar, __smtx_model_eval, iha]
      | _ =>
        simp only [plainHead] at hfp
        cases hfp
    | true =>
      have ihf := eval_substVar_nb s T hkp M f hb.1
      have hp : plainHead (substVar s T k f) = true := plainHead_substVar s T hkp f hfp
      simp only [substVar]
      rw [eval_apply_plainHead M hp, eval_apply_plainHead _ hfp, ihf, iha, model_eval_apply_push]
  | .div x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2, lookup_push, model_eval_apply_push]
  | .mod x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2, lookup_push, model_eval_apply_push]
  | .qdiv x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2, lookup_push, model_eval_apply_push]
  | .map_diff x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2, map_diff_push]
  | .seq_nth x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2, seq_nth_push]
  | .None, _ | .Boolean _, _ | .Numeral _, _ | .Rational _, _ | .String _, _
  | .Binary _ _, _ | .DtCons _ _ _, _ | .DtSel _ _ _ _, _ | .DtTester _ _ _, _
  | .seq_empty _, _ | .re_allchar, _ | .re_none, _ | .re_all, _ | .set_empty _, _ => rfl
  | ._at_purify x, hb | .not x, hb | .to_real x, hb | .to_int x, hb | .is_int x, hb
  | .abs x, hb | .uneg x, hb | .int_pow2 x, hb | .int_log2 x, hb | .bvnot x, hb
  | .bvneg x, hb | .bvnego x, hb | .str_len x, hb | .str_rev x, hb | .str_to_lower x, hb
  | .str_to_upper x, hb | .str_to_code x, hb | .str_from_code x, hb | .str_is_digit x, hb
  | .str_to_int x, hb | .str_from_int x, hb | .str_to_re x, hb | .re_mult x, hb
  | .re_plus x, hb | .re_opt x, hb | .re_comp x, hb | .seq_unit x, hb
  | .set_singleton x, hb | .ubv_to_int x, hb | .sbv_to_int x, hb => by
    simp only [noBinder] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb]
  | .or x y, hb | .and x y, hb | .imp x y, hb | .xor x y, hb | .eq x y, hb
  | .plus x y, hb | .neg x y, hb | .mult x y, hb | .lt x y, hb | .leq x y, hb
  | .gt x y, hb | .geq x y, hb | .divisible x y, hb | .div_total x y, hb
  | .mod_total x y, hb | .select x y, hb | .concat x y, hb | .repeat x y, hb
  | .bvand x y, hb | .bvor x y, hb | .bvnand x y, hb | .bvnor x y, hb | .bvxor x y, hb
  | .bvxnor x y, hb | .bvcomp x y, hb | .bvadd x y, hb | .bvmul x y, hb | .bvudiv x y, hb
  | .bvurem x y, hb | .bvsub x y, hb | .bvsdiv x y, hb | .bvsrem x y, hb | .bvsmod x y, hb
  | .bvult x y, hb | .bvule x y, hb | .bvugt x y, hb | .bvuge x y, hb | .bvslt x y, hb
  | .bvsle x y, hb | .bvsgt x y, hb | .bvsge x y, hb | .bvshl x y, hb | .bvlshr x y, hb
  | .bvashr x y, hb | .zero_extend x y, hb | .sign_extend x y, hb | .rotate_left x y, hb
  | .rotate_right x y, hb | .bvuaddo x y, hb | .bvsaddo x y, hb | .bvumulo x y, hb
  | .bvsmulo x y, hb | .bvusubo x y, hb | .bvssubo x y, hb | .bvsdivo x y, hb
  | .str_concat x y, hb | .str_contains x y, hb | .str_at x y, hb | .str_prefixof x y, hb
  | .str_suffixof x y, hb | .str_lt x y, hb | .str_leq x y, hb | .re_exp x y, hb
  | .re_range x y, hb | .re_concat x y, hb | .re_inter x y, hb | .re_union x y, hb
  | .re_diff x y, hb | .str_in_re x y, hb | .seq_diff x y, hb | .set_union x y, hb
  | .set_inter x y, hb | .set_minus x y, hb | .set_member x y, hb | .set_subset x y, hb
  | .qdiv_total x y, hb | .int_to_bv x y, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1,
      eval_substVar_nb s T hkp M y hb.2]
  | .ite x y z, hb | .store x y z, hb | .extract x y z, hb | .str_substr x y z, hb
  | .str_replace x y z, hb | .str_indexof x y z, hb | .str_update x y z, hb
  | .str_replace_all x y z, hb | .str_replace_re x y z, hb | .str_replace_re_all x y z, hb
  | .str_indexof_re x y z, hb | .re_loop x y z, hb | .str_indexof_re_split x y z, hb
  | ._at_strings_occur_index x y z, hb | ._at_strings_occur_index_re x y z, hb => by
    simp only [noBinder, Bool.and_eq_true] at hb
    simp [substVar, __smtx_model_eval, eval_substVar_nb s T hkp M x hb.1.1,
      eval_substVar_nb s T hkp M y hb.1.2, eval_substVar_nb s T hkp M z hb.2]

theorem typeof_exs_bool {b : SmtTerm} (hb : __smtx_typeof b = SmtType.Bool) :
    ∀ ks : List (native_String × SmtType), (∀ k ∈ ks, __smtx_type_wf k.2 = true) →
      __smtx_typeof (exs ks (.not b)) = SmtType.Bool
  | [], _ => by
    simp [exs, __smtx_typeof, native_ite, native_Teq, hb]
  | (s, T) :: ks, hwf => by
    have h1 := typeof_exs_bool hb ks (fun k hk => hwf k (.tail _ hk))
    have hT : __smtx_type_wf T = true := hwf (s, T) (.head _)
    simp [exs, __smtx_typeof, h1, native_Teq, __smtx_typeof_guard_wf, hT, native_ite]

theorem eval_forall1_inst (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {s : native_String} {T : SmtType} (_hT : __smtx_type_wf T = true)
    {body : SmtTerm} (hb : __smtx_typeof body = SmtType.Bool)
    (h : __smtx_model_eval M (.not (.exists s T body)) = SmtValue.Boolean true)
    {w : SmtValue} (hwT : __smtx_typeof_value w = T)
    (hwc : __smtx_value_canonical M.usortDom w = true) :
    __smtx_model_eval (native_model_push M s T w) (.not body) = SmtValue.Boolean true := by
  have hw' : model_wf (native_model_push M s T w) := wf_push hw s hwT hwc
  obtain ⟨hTbody, _⟩ := hty.1 (native_model_push M s T w) body hw' (by rw [hb]; simp)
  rw [hb] at hTbody
  obtain ⟨bv, hbv⟩ := hty.2 _ hTbody
  cases bv with
  | false =>
    simp [__smtx_model_eval, __smtx_model_eval_not, hbv, native_not]
  | true =>
    have hex := eval_exs_true (M := M) (ks := [(s, T)]) (ws := [w]) (body := body)
      ⟨⟨hwT, hwc⟩, trivial⟩ (by simpa [pushAll] using hbv)
    simp only [exs] at hex
    rw [eval_not_def, hex] at h
    cases h

/-- N-ary quantifier instantiation on SMT terms for arbitrary well-typed binder-free terms,
generalizing `forall2_inst` by induction on `ks : List (native_String × SmtType)`. -/
theorem forallN_inst (hty : LogosTyping) :
    ∀ (ks : List (native_String × SmtType)) (us : List SmtTerm) {M : SmtModel}, model_wf M →
      ∀ (b : SmtTerm),
      ks.length = us.length →
      noBinder b = true →
      __smtx_typeof b = SmtType.Bool →
      (∀ k ∈ ks, __smtx_type_wf k.2 = true) →
      (∀ p ∈ ks.zip us, noBinder p.2 = true ∧ plainHead p.2 = true ∧ __smtx_typeof p.2 = p.1.2) →
      __smtx_model_eval M (.not (exs ks (.not b))) = SmtValue.Boolean true →
      __smtx_model_eval M (substVars (ks.zipWith (fun k u => (k.1, k.2, u)) us) b) =
        SmtValue.Boolean true
  | [], [], M, hw, b, _, _, hb, _, _, h => by
    simp only [List.zipWith_nil_left, substVars, exs] at h ⊢
    obtain ⟨hTb, _⟩ := hty.1 M b hw (by rw [hb]; simp)
    rw [hb] at hTb
    obtain ⟨bv, hbv⟩ := hty.2 _ hTb
    rw [eval_not_def, eval_not_def, hbv] at h
    cases bv with
    | false => simp [__smtx_model_eval_not, native_not] at h
    | true => exact hbv
  | (s, T) :: ks, u :: us, M, hw, b, hlen, hnb, hb, hwf, hu, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hT : __smtx_type_wf T = true := hwf (s, T) (.head _)
    have hu0 := hu ((s, T), u) (.head _)
    dsimp only at hu0
    have hne : __smtx_typeof u ≠ SmtType.None := by
      rw [hu0.2.2]
      intro hnone
      rw [hnone] at hT
      simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, native_and] at hT
    obtain ⟨hwT, hwc⟩ := hty.1 M u hw hne
    rw [hu0.2.2] at hwT
    have hexTy := typeof_exs_bool hb ks (fun k hk => hwf k (.tail _ hk))
    have hstep := eval_forall1_inst hty hw hT hexTy h hwT hwc
    have hw1 := wf_push hw s hwT hwc
    have hih := forallN_inst hty ks us hw1 b hlen hnb hb
      (fun k hk => hwf k (.tail _ hk)) (fun p hp => hu p (.tail _ hp)) hstep
    have hnb_sub : noBinder (substVars (ks.zipWith (fun k u => (k.1, k.2, u)) us) b) = true :=
      noBinder_substVars_zip ks us b (fun p hp => (hu p (.tail _ hp)).1) hnb
    simp only [List.zipWith_cons_cons, substVars]
    rw [eval_substVar_nb s T hu0.2.1 M _ hnb_sub]
    exact hih
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen

private theorem mkInstSubst_keys (ks : List (native_String × SmtType))
    (rawBs : List (native_String × SmtType × SmtTerm)) :
    (mkInstSubst ks rawBs).map (fun e => (e.1, e.2.1)) = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [mkInstSubst, List.map_cons] at ih ⊢
    cases rawBs.find? (fun e => e.1 == k.1 && e.2.1 == k.2) <;> simp_all

private theorem mkInstSubst_zipWith :
    ∀ (ks : List (native_String × SmtType))
      (rawBs : List (native_String × SmtType × SmtTerm)),
      ks.zipWith (fun k u => (k.1, k.2, u)) ((mkInstSubst ks rawBs).map (fun e => e.2.2)) =
        mkInstSubst ks rawBs
  | [], _ => rfl
  | k :: ks, rawBs => by
    simp only [mkInstSubst, List.map_cons, List.zipWith_cons_cons]
    cases rawBs.find? (fun e => e.1 == k.1 && e.2.1 == k.2) <;>
      dsimp only <;>
      exact congrArg (List.cons _) (mkInstSubst_zipWith ks rawBs)

private theorem mem_zip_mkInstSubst :
    ∀ (ks : List (native_String × SmtType))
      (rawBs : List (native_String × SmtType × SmtTerm))
      (p : (native_String × SmtType) × SmtTerm),
      p ∈ ks.zip ((mkInstSubst ks rawBs).map (fun e => e.2.2)) →
      ∃ e ∈ mkInstSubst ks rawBs, e.1 = p.1.1 ∧ e.2.1 = p.1.2 ∧ e.2.2 = p.2
  | [], _, _, h => by simp at h
  | k :: ks, rawBs, p, h => by
    simp only [mkInstSubst, List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · cases hfind : rawBs.find? (fun e => e.1 == k.1 && e.2.1 == k.2) with
      | none =>
        refine ⟨(k.1, k.2, .Var k.1 k.2), ?_, rfl, rfl, ?_⟩ <;> simp [mkInstSubst, hfind]
      | some e =>
        refine ⟨(k.1, k.2, e.2.2), ?_, rfl, rfl, ?_⟩ <;> simp [mkInstSubst, hfind]
    · obtain ⟨e, he, h1, h2, h3⟩ := mem_zip_mkInstSubst ks rawBs p h
      exact ⟨e, List.mem_cons_of_mem _ he, h1, h2, h3⟩

/-- Soundness of `instN`. -/
theorem instN_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {φ ψ : SmtTerm}
    (hφ : __smtx_model_eval M φ = SmtValue.Boolean true)
    (hi : instN φ ψ = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  unfold instN at hi
  split at hi
  · next inner =>
    dsimp only at hi
    rcases hst : stripExs inner with ⟨ks, nb⟩
    rw [hst] at hi
    dsimp only at hi
    split at hi
    · next b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      obtain ⟨⟨hnb, hb⟩, hm⟩ := hi
      cases hmatch : matchBoundVars b ψ with
      | none => rw [hmatch] at hm; simp at hm
      | some rawBs =>
        rw [hmatch] at hm
        dsimp only at hm
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
        obtain ⟨hpair, rfl⟩ := hm
        have hst_eq := stripExs_eq hst
        rw [hst_eq] at hφ
        let bs := mkInstSubst ks rawBs
        have hlen : ks.length = (bs.map (fun e => e.2.2)).length := by
          simp [bs, mkInstSubst]
        have hwf_ks : ∀ k ∈ ks, __smtx_type_wf k.2 = true := by
          intro k hk
          have hk' : k ∈ bs.map (fun e => (e.1, e.2.1)) := by
            rw [mkInstSubst_keys]
            exact hk
          obtain ⟨e, he, hke⟩ := List.mem_map.mp hk'
          have hp := hpair e he
          rw [← hke]
          exact hp.2
        have hu_zip : ∀ p ∈ ks.zip (bs.map (fun e => e.2.2)),
            noBinder p.2 = true ∧ plainHead p.2 = true ∧ __smtx_typeof p.2 = p.1.2 := by
          intro p hp
          obtain ⟨e, he, h1, h2, h3⟩ := mem_zip_mkInstSubst ks rawBs p hp
          have hpe := hpair e he
          exact ⟨h3 ▸ hpe.1.1.1, h3 ▸ hpe.1.1.2, h2 ▸ h3 ▸ hpe.1.2⟩
        have hmain := forallN_inst hty ks (bs.map (fun e => e.2.2)) hw b hlen hnb hb hwf_ks
          hu_zip hφ
        have hzw : ks.zipWith (fun k u => (k.1, k.2, u)) (bs.map (fun e => e.2.2)) = bs :=
          mkInstSubst_zipWith ks rawBs
        rwa [hzw] at hmain
    · cases hi
  · cases hi

/-! ## 2. Extended body quantifier extraction -/

mutual
/-- Extracts candidate assumptions/quantifiers from a function body expression. -/
def bodyAssumesN : Expr → List Expr
  | .PropAssume p b => p :: bodyAssumesN p ++ bodyAssumesN b
  | .Assume p b => p :: bodyAssumesN p ++ bodyAssumesN b
  | .And es => bodyAssumesNL es
  | .PropAnd es => bodyAssumesNL es
  | .Let _ v b => bodyAssumesN v ++ bodyAssumesN b
  | .IfExpr c a b => bodyAssumesN c ++ bodyAssumesN a ++ bodyAssumesN b
  | _ => []

/-- Auxiliary list traversal for `bodyAssumesN`. -/
def bodyAssumesNL : List Expr → List Expr
  | [] => []
  | e :: es => bodyAssumesN e ++ bodyAssumesNL es
end

/-! ## 3. Computable N-ary body quantifier recognizers (plain and refined) -/

/-- Flattens outer implications `.imp g1 (.imp g2 ... body)` into `K` literals and inner body. -/
def stripImpsLits : SmtTerm → List (SmtTerm × Bool) → List (SmtTerm × Bool) × SmtTerm
  | .imp g u, K => stripImpsLits u (lits g true ++ K)
  | u, K => (K, u)

/-- Checks whether the call `q.2` of `q ∈ J` is justified under `prem0` and `K` via `p` and `J`. -/
def callOk (p : Paths) (J : List (SmtTerm × SmtTerm)) (prem0 : SmtTerm)
    (K : List (SmtTerm × Bool)) (q : SmtTerm × SmtTerm) : Bool :=
  q.1 == .Boolean true || q.1 == prem0 || K.contains (q.1, true) || verify [] K q.1 ||
    J.contains (prem0, q.2) || reachedBy p.eqs p.base p.alls J (p.under prem0) q.2 ||
    reachedBy p.eqs p.base p.alls J K q.2

/-- Plain N-ary, arbitrary-term function-body quantifier instantiation (`Rf = []`). -/
def bodyInstNB (D : List Data) (S : List Sig) (eqs : List Equation)
    (K : List (SmtTerm × Bool)) (ψ c' : SmtTerm) : Bool :=
  let args := smtArgs c'
  args.all noVarB &&
  eqs.any fun e =>
    smtHead (lhsOf e) == smtHead c' &&
    Inox.paramsB e.params args &&
    let σ := bindParams e.params args
    (bodyAssumesN (bodyOf e)).any fun asm =>
      match asm with
      | .Forall qps q =>
        !qps.isEmpty &&
        let φ := substSmt σ (tr D S (sigOf e).params (.Forall qps q))
        assumesW D S (sigOf e).params (substSmt σ) K φ (bodyOf e) && instN φ ψ && qNoReal φ
      | _ => false

/-- `bodyInstNB`, for the quantifiers that the body assumes after its local values (`qasms`). -/
def letInstNB (D : List Data) (S : List Sig) (eqs : List Equation)
    (K : List (SmtTerm × Bool)) (ψ c' : SmtTerm) : Bool :=
  let args := smtArgs c'
  args.all noVarB &&
  eqs.any fun e =>
    smtHead (lhsOf e) == smtHead c' &&
    Inox.paramsB e.params args &&
    (qasms D S K (sigOf e).params (bindParams e.params args) (bodyOf e)).any fun a =>
      let φ := substSmt a.σ (tr D S a.ctx (.Forall a.ps a.q))
      instN φ ψ && qNoReal φ

/-- Decomposes an SMT implication `.imp g u` into `(g, u)`. -/
def asImpB : SmtTerm → Option (SmtTerm × SmtTerm)
  | .imp g u => some (g, u)
  | _ => none

/-- `bodyInstNB` lifted to `Paths` and call guards `J`, handling arbitrary implication chains. -/
def Paths.bodyInstN (p : Paths) (D : List Data) (S : List Sig)
    (J : List (SmtTerm × SmtTerm)) (φ : SmtTerm) : Bool :=
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImpB φ with
  | some (g, u) =>
    let (K, body) := stripImpsLits u (p.under g)
    J.any fun q => callOk p J g K q && (bodyInstNB D S p.eqs K body q.2 || letInstNB D S p.eqs K body q.2)
  | none =>
    let K := p.under (.Boolean true)
    J.any fun q => callOk p J (.Boolean true) K q &&
      (bodyInstNB D S p.eqs K φ q.2 || letInstNB D S p.eqs K φ q.2)

/-- Primitive Inox types whose SMT sort values are all inhabited and unrefined (`Int`, `Bool`,
`BV`). -/
def primTy : Ty → Bool
  | .IntegerType => true
  | .BooleanType => true
  | .BVType _ _ => true
  | _ => false

/-- Restricts non-primitive types in `argOkR` to sorts where `trT D` cannot conflate a `TupleType`
with an `ADTType` (`!d.tuple` on ADTs, excluding `TupleType` and `BVType` inside sets/maps). -/
def nonTupleADT (D : List Data) : Ty → Bool
  | .IntegerType => true
  | .BooleanType => true
  | .RealType => true
  | .StringType => true
  | .ADTType s [] =>
    match findData D s with
    | some d => !d.tuple
    | none => false
  | .SetType E => nonTupleADT D E
  | .MapType K V => nonTupleADT D K && nonTupleADT D V
  | _ => false

/-- Checks whether SMT term `u` is a valid instantiating term for parameter type `A` under
refinements `R` and typed query context `(Γ, typed)`. -/
def argOkR (D : List Data) (R : List Refinement) (Γ : List (Id × Ty)) (typed : Bool)
    (u : SmtTerm) (A : Ty) : Bool :=
  noBinder u && noVarB u && plainHead u && decide (__smtx_typeof u = trT D A) &&
    __smtx_type_wf (trT D A) &&
  (primTy A ||
    (nonTupleADT D A && (groundV D R 64 u A).isSome) ||
    (typed && flatTy A && simpleTy A && nonTupleADT D A &&
      Γ.any (fun p =>
        match Γ.lookup p.1 with
        | some B => tyBeq B A && decide (u = .UConst (nm p.1) (trT D A))
        | none => false)))

/-- Refined-program N-ary body quantifier instantiation (`Rf ≠ []` supported via `primTy`,
`groundV`, and `AdtOk`-typed query variables). -/
def bodyInstNRB (D : List Data) (S : List Sig) (R : List Refinement) (Γ : List (Id × Ty))
    (typed : Bool) (eqs : List Equation) (K : List (SmtTerm × Bool)) (ψ c' : SmtTerm) : Bool :=
  let args := smtArgs c'
  args.all noVarB &&
  eqs.any fun e =>
    smtHead (lhsOf e) == smtHead c' &&
    Inox.paramsB e.params args &&
    let σ := bindParams e.params args
    (bodyAssumesN (bodyOf e)).any fun asm =>
      match asm with
      | .Forall qps q =>
        let psQ := paramPairs qps
        let ks := ptys D psQ
        let φ := substSmt σ (tr D S (sigOf e).params (.Forall qps q))
        let b0 := substSmt (boundSubst ks) (tr D S (psQ ++ (sigOf e).params) q)
        let bφ := substSmt σ b0
        !qps.isEmpty &&
        assumesW D S (sigOf e).params (substSmt σ) K φ (bodyOf e) &&
        decide (φ = .not (exs ks (.not bφ))) &&
        noBinder bφ && decide (__smtx_typeof bφ = .Bool) &&
        match matchBoundVars bφ ψ with
        | some rawBs =>
          let bs := mkInstSubst ks rawBs
          (psQ.zip bs).all (fun p => argOkR D R Γ typed p.2.2.2 p.1.2) &&
            decide (ψ = substVars bs bφ)
        | none => false
      | _ => false

/-- `bodyInstNRB`, for the quantifiers that the body assumes after its local values (`qasms`). -/
def letInstNRB (D : List Data) (S : List Sig) (R : List Refinement) (Γ : List (Id × Ty))
    (typed : Bool) (eqs : List Equation) (K : List (SmtTerm × Bool)) (ψ c' : SmtTerm) : Bool :=
  let args := smtArgs c'
  args.all noVarB &&
  eqs.any fun e =>
    smtHead (lhsOf e) == smtHead c' &&
    Inox.paramsB e.params args &&
    (qasms D S K (sigOf e).params (bindParams e.params args) (bodyOf e)).any fun a =>
      let psQ := paramPairs a.ps
      let ks := ptys D psQ
      let φ := substSmt a.σ (tr D S a.ctx (.Forall a.ps a.q))
      let b0 := substSmt (boundSubst ks) (tr D S (psQ ++ a.ctx) a.q)
      let bφ := substSmt a.σ b0
      decide (φ = .not (exs ks (.not bφ))) &&
      match matchBoundVars bφ ψ with
      | some rawBs =>
        let bs := mkInstSubst ks rawBs
        (psQ.zip bs).all (fun p => argOkR D R Γ typed p.2.2.2 p.1.2) && decide (ψ = substVars bs bφ)
      | none => false

/-- `bodyInstNRB` lifted to `Paths` and call guards `J`. -/
def Paths.bodyInstNR (p : Paths) (D : List Data) (S : List Sig) (R : List Refinement)
    (Γ : List (Id × Ty)) (typed : Bool) (J : List (SmtTerm × SmtTerm)) (φ : SmtTerm) : Bool :=
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImpB φ with
  | some (g, u) =>
    let (K, body) := stripImpsLits u (p.under g)
    J.any fun q => callOk p J g K q && (Inox.Bridge.bodyInstNRB D S R Γ typed p.eqs K body q.2 ||
      letInstNRB D S R Γ typed p.eqs K body q.2)
  | none =>
    let K := p.under (.Boolean true)
    J.any fun q => callOk p J (.Boolean true) K q && (Inox.Bridge.bodyInstNRB D S R Γ typed p.eqs K φ q.2 ||
      letInstNRB D S R Γ typed p.eqs K φ q.2)

/-! ## 4. Soundness of plain N-ary body quantifier instantiation -/

private theorem kSound_paths_under {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} (hty : LogosTyping) {p : Paths}
    {M : SmtModel} (hC : Ctx G O P D S Γ env p M) {g : SmtTerm}
    (hg : __smtx_model_eval M g = SmtValue.Boolean true) :
    Inox.KSound M (p.under g) := by
  simp only [Paths.under]
  refine kSound_under hty hC.wf (Inox.kSound_append ?_ hC.known)
  exact kSound_closeK hC.close _ (fun _ hp => Inox.lits_sound g true hg _ hp)

private theorem called_of_callOk {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {env : Env} (hO : O.Sound) (hTW : O.Answered)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) (hEnv : EnvTy D Γ env)
    {p : Paths} {M : SmtModel} (hC : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inox.Bridge.Inv G O P D S M J)
    {prem0 : SmtTerm} (hprem : __smtx_model_eval M prem0 = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK0 : Inox.KSound M (p.under prem0)) (hK : Inox.KSound M K)
    {q : SmtTerm × SmtTerm} (hq : q ∈ J) (hok : callOk p J prem0 K q = true) :
    Called G O P D S M q.2 := by
  simp only [callOk, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  rcases hok with ((((((h | h) | h) | h) | h) | h) | h)
  · exact hJ q hq (by rw [h]; rfl)
  · exact hJ q hq (by rw [h, hprem])
  · exact hJ q hq (hK _ h)
  · exact hJ q hq (Inox.verify_sound hty (eqs := []) (fun _ hc => by cases hc) hC.wf q.1 hK h)
  · exact hJ (prem0, q.2) h hprem
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hC hJ hK0 h
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hC hJ hK h

set_option linter.internalConstructors false in
private theorem stripImpsLits_of_asImpB_none {u : SmtTerm} {K : List (SmtTerm × Bool)}
    (h : asImpB u = none) : stripImpsLits u K = (K, u) := by
  cases u with
  | imp => cases h
  | _ => rfl

set_option linter.internalConstructors false in
private theorem asImpB_eq_some {u g v : SmtTerm} (h : asImpB u = some (g, v)) :
    u = .imp g v := by
  cases u with
  | imp a b =>
    simp only [asImpB, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  | _ => cases h

def stripImpsDepth : SmtTerm → Nat
  | .imp _ u => stripImpsDepth u + 1
  | _ => 0

private theorem stripImpsDepth_imp (g u : SmtTerm) :
    stripImpsDepth (.imp g u) = stripImpsDepth u + 1 := rfl

private theorem eval_stripImpsLits_aux (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) :
    ∀ (n : Nat) (u : SmtTerm) (K K' : List (SmtTerm × Bool)) (body : SmtTerm),
      stripImpsDepth u ≤ n →
      __smtx_typeof u = SmtType.Bool →
      Inox.KSound M K →
      stripImpsLits u K = (K', body) →
      (Inox.KSound M K' → __smtx_model_eval M body = SmtValue.Boolean true) →
      __smtx_model_eval M u = SmtValue.Boolean true
  | 0, u, K, K', body, hlen, hu, hK, hst, hbody => by
    cases himp : asImpB u with
    | none =>
      rw [stripImpsLits_of_asImpB_none himp] at hst
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      exact hbody hK
    | some p =>
      obtain ⟨g, u'⟩ := p
      obtain rfl := asImpB_eq_some himp
      simp only [stripImpsDepth_imp] at hlen
      omega
  | n + 1, u, K, K', body, hlen, hu, hK, hst, hbody => by
    cases himp : asImpB u with
    | none =>
      rw [stripImpsLits_of_asImpB_none himp] at hst
      rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
      exact hbody hK
    | some p =>
      obtain ⟨g, u'⟩ := p
      obtain rfl := asImpB_eq_some himp
      simp only [stripImpsLits] at hst
      simp only [stripImpsDepth_imp] at hlen
      have ⟨hg, hu'⟩ := typeof_imp_bool hu
      obtain ⟨bg, hbg⟩ := eval_bool hty hw hg
      cases bg with
      | false =>
        obtain ⟨bu, hbu⟩ := eval_bool hty hw hu'
        simp only [__smtx_model_eval, hbg, hbu]
        cases bu <;> rfl
      | true =>
        have hK1 : Inox.KSound M (Inox.lits g true ++ K) :=
          Inox.kSound_append (fun _ hp => Inox.lits_sound g true hbg _ hp) hK
        have hu_true := eval_stripImpsLits_aux hty hw n u' (Inox.lits g true ++ K) K' body
          (by omega) hu' hK1 hst hbody
        simp only [__smtx_model_eval, hbg, hu_true]
        rfl

private theorem eval_stripImpsLits (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (u : SmtTerm) (K K' : List (SmtTerm × Bool)) (body : SmtTerm)
    (hu : __smtx_typeof u = SmtType.Bool) (hK : Inox.KSound M K)
    (hst : stripImpsLits u K = (K', body))
    (hbody : Inox.KSound M K' → __smtx_model_eval M body = SmtValue.Boolean true) :
    __smtx_model_eval M u = SmtValue.Boolean true :=
  eval_stripImpsLits_aux hty hw (stripImpsDepth u) u K K' body (Nat.le_refl _) hu hK hst hbody

/-- Soundness of plain N-ary function-body quantifier instantiation `bodyInstNB`. -/
theorem bodyInstNB_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : Inox.KSound M K) {ψ c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : bodyInstNB D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [bodyInstNB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnv, e, he, hrest⟩ := h
  simp only [beq_iff_eq] at hrest
  obtain ⟨⟨hhead, hparams⟩, asm, _, hasm⟩ := hrest
  obtain ⟨hs, hbody, hbty, hpe, hterm, _⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, smtHead_spine] at hhead
  have hss : s' = sigOf e :=
    (sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))).symm
  subst hss
  have hargs : smtArgs (spine (SmtTerm.UConst (nm (sigOf e).name) (Sig.toDef D (sigOf e)).ty) us) = us := by
    simp only [smtArgs_spine, smtArgs, List.nil_append]
  rw [hargs] at hnv hparams
  rw [hpe] at hparams
  obtain ⟨hσ, _⟩ := Inox.params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model hS hs hw hvs
  have hc' : ∀ m, CallsOk G O P D S m
      (setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) :=
    fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (Inox.bindParams (ptys D (sigOf e).params) us)) =
      setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [Inox.bindingValues_bindParams, hus]
  have hT : Through D S (sigOf e).params
      (substSmt (Inox.bindParams (ptys D (sigOf e).params) us)) M
      (setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' he'
    rw [← hM']
    exact eval_subst hσ M (tr D S (sigOf e).params e') (noBinder_tr he')
  cases asm with
  | Forall qps q =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hasm
    obtain ⟨_, ⟨hr, hi⟩, hRq⟩ := hasm
    rw [hpe, hargs] at hr hi hRq
    obtain ⟨bs, _, hbs, hA⟩ := assumed_of_call hO hty hS hP hbody hbty hvs
      (SRes.call hcall hP hs hbody) hw' hc' hV' hw hT hK hr
    have hnvσ : ∀ q ∈ Inox.bindParams (ptys D (sigOf e).params) us, noVarB q.2.2 = true :=
      fun q hq => hnv q.2.2 (mem_bindParams_snd hq)
    have hEnv' : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
      intro y U hy v' hv'
      obtain ⟨u', hu', hu'T⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
      rw [lookup_var_det hv' hu']
      exact hu'T
    have hBd' : EnvBd (sigOf e).params (Env.Env (bind_types [] [] []) bs) := fun y U hy => by
      obtain ⟨u', hu', -⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
      exact ⟨u', hu'⟩
    have hφ : __smtx_model_eval M
        (substSmt (Inox.bindParams (ptys D (sigOf e).params) us)
          (tr D S (sigOf e).params (.Forall qps q))) = SmtValue.Boolean true := by
      rcases hA with ⟨_, hA⟩ | ⟨x, T, q', hB, hq, hsq, hφ', hF⟩ | ⟨ps, q', hl, hB, hn, hq, hsq, hφ', hF⟩
      · exact hA
      · have hne : [(x, T)] ≠ [] := by simp
        have hB' : ∀ p ∈ [(x, T)], QBinder D S p.1 p.2 := fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl
          exact hB
        have hn : ([(x, T)].map Prod.fst).Nodup := by simp
        have hR' := qNoReal_forall (qNoReal_substSmt _ _ (hφ' ▸ hRq))
        have hQ := ev_foralls hO hS (ProgTy.data hP) hpl hne hB'
          (fun p hp => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            subst hp; exact hR' _ (List.mem_singleton_self _)) hn hq
          (fun m => ev hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq)
          (fun _ m => noStuck hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq hsq)
          (Env.Env (bind_types [] [] []) bs) true hEnv' hBd' hF _ hw' hc' (hV' bs hbs)
        rw [← hφ']
        have hpm : ([Param.Param x T] : List Param) = [(x, T)].map (fun p => Param.Param p.1 p.2) := rfl
        rw [hpm, eval_substQ (fun b hb => ⟨(hσ b hb).1, (hσ b hb).2, hnvσ b hb⟩) M _
          (quantOnly_tr_foralls (ps := [(x, T)]) hq), hM']
        exact hQ
      · have hne : ps ≠ [] := fun hne => by simp [hne] at hl
        have hR' := qNoReal_forall (qNoReal_substSmt _ _ (hφ' ▸ hRq))
        have hQ := ev_foralls hO hS (ProgTy.data hP) hpl hne hB
          (fun p hp => hR' p (by simpa [paramPairs_map] using hp)) hn hq
          (fun m => ev hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq)
          (fun _ m => noStuck hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq hsq)
          (Env.Env (bind_types [] [] []) bs) true hEnv' hBd' hF _ hw' hc' (hV' bs hbs)
        rw [← hφ']
        rw [eval_substQ (fun b hb => ⟨(hσ b hb).1, (hσ b hb).2, hnvσ b hb⟩) M _
          (quantOnly_tr_foralls (ps := ps) hq), hM']
        exact hQ
    exact instN_sound hty hw hφ hi
  | _ => simp at hasm

/-- Soundness of `letInstNB`. -/
theorem letInstNB_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : Inox.KSound M K) {ψ c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : letInstNB D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [letInstNB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hnv, e, he, ⟨hhead, hparams⟩, a, ha, hi, hRq⟩ := h
  obtain ⟨ps, bs, hps, hne, hB, hn, hq, hsq, hC, hF⟩ :=
    qasms_of_called hO hty hS hP (hE e he) hw hcalls hK hpar hnv hhead hparams a ha
  rw [hps] at hi hRq hF
  have hR' := qNoReal_forall (qNoReal_substSmt _ _ hRq)
  have hQ := ev_foralls hO hS (ProgTy.data hP) hpl hne hB
    (fun p hp => hR' p (by simpa [paramPairs_map] using hp)) hn hq
    (fun m => ev hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq)
    (fun _ m => noStuck hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hq hsq)
    _ true hC.ty hC.bound hF _ hC.wf hC.calls hC.vars
  refine instN_sound hty hw ?_ hi
  rw [eval_substQ (fun b hb => ⟨(hC.subst b hb).1.1, (hC.subst b hb).1.2, (hC.subst b hb).2⟩) M _
    (quantOnly_tr_foralls (ps := ps) hq)]
  exact hQ

/-- Soundness of `Paths.bodyInstN` for plain programs (`ProgPlain D P`). -/
theorem bodyInstN_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) (hE : ∀ e ∈ p.eqs, EqBody G O P D S e)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inox.Bridge.Inv G O P D S M J) {φ : SmtTerm}
    (h : p.bodyInstN D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [Paths.bodyInstN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hφTy, h⟩ := h
  cases himp : asImpB φ with
  | none =>
    rw [himp] at h
    dsimp only at h
    obtain ⟨q, hq, hok, hbi⟩ := by simpa only [List.any_eq_true, Bool.and_eq_true] using h
    have hK0 := kSound_paths_under hty hM (g := .Boolean true) rfl
    have hcal := called_of_callOk hO hTW hty hS hP hEnv hM hJ rfl hK0 hK0 hq hok
    exact (Bool.or_eq_true_iff.mp hbi).elim
      (bodyInstNB_sound hO hty hS hP hpl hE hM.wf hM.calls hK0 hcal)
      (letInstNB_sound hO hty hS hP hpl hE hM.wf hM.calls hK0 hcal)
  | some pr =>
    obtain ⟨g, u⟩ := pr
    rw [himp] at h
    dsimp only at h
    rcases hst : stripImpsLits u (p.under g) with ⟨K, body⟩
    rw [hst] at h
    dsimp only at h
    obtain ⟨q, hq, hok, hbi⟩ := by simpa only [List.any_eq_true, Bool.and_eq_true] using h
    obtain rfl := asImpB_eq_some himp
    have ⟨hg, hu⟩ := typeof_imp_bool hφTy
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg with
    | false =>
      obtain ⟨bu, hbu⟩ := eval_bool hty hM.wf hu
      simp only [__smtx_model_eval, hbg, hbu]
      cases bu <;> rfl
    | true =>
      have hK0 := kSound_paths_under hty hM hbg
      have hu_true := eval_stripImpsLits hty hM.wf u (p.under g) K body hu hK0 hst fun hK =>
        let hcal := called_of_callOk hO hTW hty hS hP hEnv hM hJ hbg hK0 hK hq hok
        (Bool.or_eq_true_iff.mp hbi).elim
          (bodyInstNB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hcal)
          (letInstNB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hcal)
      simp only [__smtx_model_eval, hbg, hu_true]
      rfl

private theorem trT_ne_none_of_fragTy {D : List Data} {T : Ty} (h : FragTy D T) :
    trT D T ≠ SmtType.None := by
  cases T with
  | ADTType s args =>
    cases args with
    | nil =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
      simp [trT, hd]
    | cons => cases h
  | TupleType Ts =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h.2
    simp [trT, hd]
  | _ =>
    first | exact False.elim h | simp [trT]

private theorem nonTupleADT_cases {D : List Data} : ∀ {A : Ty}, nonTupleADT D A = true →
    A = .IntegerType ∨ A = .BooleanType ∨ A = .RealType ∨ A = .StringType ∨
      (∃ s d, A = .ADTType s [] ∧ findData D s = some d ∧ d.tuple = false) ∨
      (∃ E, A = .SetType E ∧ nonTupleADT D E = true) ∨
      (∃ K V, A = .MapType K V ∧ nonTupleADT D K = true ∧ nonTupleADT D V = true)
  | .IntegerType, _ => Or.inl rfl
  | .BooleanType, _ => Or.inr (Or.inl rfl)
  | .RealType, _ => Or.inr (Or.inr (Or.inl rfl))
  | .StringType, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | .ADTType s [], h => by
    simp only [nonTupleADT] at h
    cases hfd : findData D s with
    | none => simp [hfd] at h
    | some d =>
      simp only [hfd, Bool.not_eq_true'] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, d, rfl, hfd, h⟩))))
  | .ADTType _ (_ :: _), h => by simp [nonTupleADT] at h
  | .SetType E, h => by
    simp only [nonTupleADT] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨E, rfl, h⟩)))))
  | .MapType K V, h => by
    simp only [nonTupleADT, Bool.and_eq_true] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨K, V, rfl, h.1, h.2⟩)))))
  | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [nonTupleADT] at h

private theorem trT_nonTupleADT_eq_of_qbase {D : List Data} (hD : DataOk D) {B A : Ty}
    (hBF : FragTy D B) (hBQ : QBaseTy D B) (hnt : nonTupleADT D A = true)
    (heq : trT D B = trT D A) : B = A := by
  rcases nonTupleADT_cases hnt with
    rfl | rfl | rfl | rfl | ⟨sa, da, rfl, hfa, hta⟩ | ⟨EA, rfl, _⟩ | ⟨KA, VA, rfl, _, _⟩
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · rfl
    · cases heq
    · cases heq
    · first | (cases heq)
    · cases B with
      | IntegerType => rfl
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · cases heq
    · rfl
    · cases heq
    · first | (cases heq)
    · cases B with
      | BooleanType => rfl
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · cases heq
    · cases heq
    · cases heq
    · first | (cases heq)
    · cases B with
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · cases heq
    · cases heq
    · cases heq
    · first | rfl
    · cases B with
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | rfl | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · simp [trT, hfa] at heq
    · simp [trT, hfa] at heq
    · simp [trT, hfa] at heq
    · first | (cases heq) | (simp [trT, hfa] at heq)
    · cases B with
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp only [trT, hfb, hfa, SmtType.Datatype.injEq] at heq
          rcases nm_inj heq.1 with rfl
          rfl
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        obtain ⟨hdb_mem, hdb_tup⟩ := findTuple_spec hfb
        have hdb_is_tup := (tupSorts_spec hdb_tup).1
        have hfdb := findData_of_mem hD.nodup hdb_mem
        simp only [trT, hfb, hfa, SmtType.Datatype.injEq] at heq
        have hname : db.name = sa := nm_inj heq.1
        rw [hname, hfa] at hfdb
        have hEqD := Option.some.inj hfdb
        rw [← hEqD, hta] at hdb_is_tup
        cases hdb_is_tup
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · cases heq
    · cases heq
    · cases heq
    · first | (cases heq)
    · cases B with
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)
  · rcases hBQ with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
    · cases heq
    · cases heq
    · cases heq
    · first | (cases heq)
    · cases B with
      | ADTType sb args =>
        cases args with
        | nil =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF
          simp [trT, hfb] at heq
        | cons => cases hBF
      | TupleType Ts =>
        obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hBF.2
        simp [trT, hfb] at heq
      | _ => first | exact False.elim hBF | (simp only [qTopN] at hsym; cases hsym)

private theorem qbind_trT_eq {D : List Data} (hD : DataOk D) :
    ∀ {B : Ty}, QBindTy D B → FragTy D B → ∀ {A : Ty}, nonTupleADT D A = true →
      trT D B = trT D A → B = A
  | _, .base hb, hBF, _, hnt, heq => trT_nonTupleADT_eq_of_qbase hD hBF hb hnt heq
  | .SetType E, .set hq, hBF, _, hnt, heq => by
    rcases nonTupleADT_cases hnt with
      rfl | rfl | rfl | rfl | ⟨sa, da, rfl, hfa, _⟩ | ⟨EA, rfl, hntE⟩ | ⟨KA, VA, rfl, _, _⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · simp [trT, hfa] at heq
    · simp only [trT, SmtType.Set.injEq] at heq
      rw [qbind_trT_eq hD hq hBF.1 hntE heq]
    · cases heq
  | _, .real, _, _, hnt, heq => by
    rcases nonTupleADT_cases hnt with
      rfl | rfl | rfl | rfl | ⟨sa, da, rfl, hfa, _⟩ | ⟨EA, rfl, hntE⟩ | ⟨KA, VA, rfl, hntK, hntV⟩
    · cases heq
    · cases heq
    · rfl
    · cases heq
    · simp [trT, hfa] at heq
    · cases heq
    · cases heq
  | .MapType K V, .map hk hv, hBF, _, hnt, heq => by
    rcases nonTupleADT_cases hnt with
      rfl | rfl | rfl | rfl | ⟨sa, da, rfl, hfa, _⟩ | ⟨EA, rfl, hntE⟩ | ⟨KA, VA, rfl, hntK, hntV⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · simp [trT, hfa] at heq
    · cases heq
    · simp only [trT, SmtType.Map.injEq] at heq
      rw [qbind_trT_eq hD hk hBF.1 hntK heq.1, qbind_trT_eq hD hv hBF.2.1 hntV heq.2]

private theorem nonTupleADT_trT_eq {D : List Data} {S : List Sig} (hD : DataOk D)
    {x : Id} {B A : Ty} (hQB : QBinder D S x B) (hnt : nonTupleADT D A = true)
    (heq : trT D B = trT D A) : B = A :=
  qbind_trT_eq hD hQB.data hQB.ty hnt heq

private theorem primTy_trT_eq {D : List Data} {S : List Sig} {x : Id} {B A : Ty}
    (hQB : QBinder D S x B) (hp : primTy A = true) (heq : trT D B = trT D A) :
    (A = .IntegerType ∧ B = .IntegerType) ∨
    (A = .BooleanType ∧ B = .BooleanType) ∨
    (∃ sg w sg' w', A = .BVType sg w ∧ B = .BVType sg' w' ∧ w'.toNat = w.toNat ∧ 0 < w') := by
  rcases hQB.data with hBase | hE | hE | _
  · cases A with
    | IntegerType =>
      refine Or.inl ⟨rfl, ?_⟩
      rcases hBase with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
      · rfl
      · cases heq
      · cases heq
      · first | (cases heq)
      · cases B with
        | IntegerType => rfl
        | ADTType sb args =>
          cases args with
          | nil =>
            obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty
            simp [trT, hfb] at heq
          | cons => cases hQB.ty
        | TupleType Ts =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty.2
          simp [trT, hfb] at heq
        | _ => first | exact False.elim hQB.ty | (simp only [qTopN] at hsym; cases hsym)
    | BooleanType =>
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rcases hBase with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨_, hsym, _⟩
      · cases heq
      · rfl
      · cases heq
      · first | (cases heq)
      · cases B with
        | BooleanType => rfl
        | ADTType sb args =>
          cases args with
          | nil =>
            obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty
            simp [trT, hfb] at heq
          | cons => cases hQB.ty
        | TupleType Ts =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty.2
          simp [trT, hfb] at heq
        | _ => first | exact False.elim hQB.ty | (simp only [qTopN] at hsym; cases hsym)
    | BVType sg w =>
      refine Or.inr (Or.inr ?_)
      rcases hBase with rfl | rfl | ⟨sg', w', rfl⟩ | rfl | ⟨_, hsym, _⟩
      · cases heq
      · cases heq
      · simp only [trT, SmtType.BitVec.injEq] at heq
        exact ⟨sg, w, sg', w', rfl, rfl, heq, hQB.ty⟩
      · first | (cases heq)
      · cases B with
        | ADTType sb args =>
          cases args with
          | nil =>
            obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty
            simp [trT, hfb] at heq
          | cons => cases hQB.ty
        | TupleType Ts =>
          obtain ⟨db, hfb⟩ := Option.isSome_iff_exists.mp hQB.ty.2
          simp [trT, hfb] at heq
        | _ => first | exact False.elim hQB.ty |
            (rename_i sgB wB; simp only [trT, SmtType.BitVec.injEq] at heq
             exact ⟨sg, w, sgB, wB, rfl, rfl, heq, hQB.ty⟩) | (simp only [qTopN] at hsym; cases hsym)
    | _ => simp [primTy] at hp
  · cases A <;> simp [primTy] at hp <;> simp [trT] at heq
  · cases A <;> simp [primTy] at hp <;> simp [trT] at heq
  · cases A <;> simp [primTy] at hp <;> simp [trT] at heq

private theorem exs_not_inj : ∀ (ks1 ks2 : List (native_String × SmtType)) (b1 b2 : SmtTerm),
    exs ks1 (.not b1) = exs ks2 (.not b2) → ks1 = ks2 ∧ b1 = b2
  | [], [], _, _, h => ⟨rfl, SmtTerm.not.inj h⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (s1, T1) :: ks1, (s2, T2) :: ks2, b1, b2, h => by
    simp only [exs, SmtTerm.exists.injEq] at h
    obtain ⟨rfl, rfl, hrest⟩ := h
    obtain ⟨hks, hb⟩ := exs_not_inj ks1 ks2 b1 b2 hrest
    exact ⟨congrArg (List.cons (s1, T1)) hks, hb⟩

private theorem substSmt_exs (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (ks : List (native_String × SmtType)) (t : SmtTerm),
      substSmt σ (exs ks t) = exs ks (substSmt σ t)
  | [], _ => rfl
  | (s, T) :: ks, t => by
    change substSmt σ (.exists s T (exs ks t)) = .exists s T (exs ks (substSmt σ t))
    rw [← substSmt_exs σ ks t]
    rfl

private theorem params_have_types_of {O : Oracle} {P : Program}
    (hTW : O.Answered) (hO : O.Sound) :
    ∀ (ps : List (Id × Ty)) (vs : List Value) (envQ : Env),
      env_types envQ = [] →
      List.Forall₂ (fun p v => ∀ eQ, env_types eQ = [] → O.has_type P eQ v p.2 = true) ps vs →
      O.params_have_types P envQ vs (ps.map (fun p => .Param p.1 p.2)) = true
  | [], [], envQ, _, _ => by
    apply hTW.params_up hO
    simp [Oracle.rhsWith]
  | (x, B) :: ps, v :: vs, envQ, hQtys, List.Forall₂.cons hp hrest => by
    apply hTW.params_up hO
    simp only [List.map_cons, Oracle.rhsWith, Bool.and_eq_true]
    refine ⟨hp envQ hQtys, ?_⟩
    exact params_have_types_of hTW hO ps vs (env_bind envQ x v)
      (by cases envQ; simpa [env_bind, env_types] using hQtys) hrest

private theorem argOkR_spec {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) (hS : SigOk D S) (_hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {M : SmtModel} (hw : model_wf M) (hVars : VarsOk D Γ env M)
    {u : SmtTerm} {A B : Ty} {x : Id} (hQB : QBinder D S x B) (hT : trT D B = trT D A)
    (harg : argOkR D R Γ typed u A = true) :
    ∃ v : Value, HasV D v B ∧ trV D v = __smtx_model_eval M u ∧
      (∀ (envQ : Env), env_types envQ = [] → O.has_type P envQ v B = true) ∧
      noBinder u = true ∧ noVarB u = true ∧ plainHead u = true ∧
      __smtx_typeof u = trT D B ∧ __smtx_value_canonical M.usortDom (__smtx_model_eval M u) = true := by
  simp only [argOkR, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at harg
  obtain ⟨⟨⟨⟨⟨hnb, hnv⟩, hph⟩, huTy⟩, _huWf⟩, hbr⟩ := harg
  have hne : __smtx_typeof u ≠ SmtType.None := by
    rw [huTy, ← hT]
    exact trT_ne_none_of_fragTy hQB.ty
  obtain ⟨hw_ty, hcan⟩ := hty.1 M u hw hne
  have huTyB : __smtx_typeof u = trT D B := huTy.trans hT.symm
  rw [huTyB] at hw_ty
  rcases hbr with (hprim | ⟨hnt, hgv⟩) | ⟨⟨⟨⟨rfl, hflat⟩, _hsym⟩, hnt⟩, hΓ⟩
  · rcases primTy_trT_eq hQB hprim hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨sg, wd, sg', wd', rfl, rfl, _hwd, _hwdpos⟩
    · obtain ⟨i, hi⟩ := int_of_typeof hw_ty
      refine ⟨.IntV i, by trivial, by simp [trV, hi], fun envQ _ => ?_, hnb, hnv, hph, huTyB, hcan⟩
      have hwfQ : O.WF (.has_type P envQ (.IntV i) .IntegerType) := Oracle.WF.leaf fun _ _ => rfl
      simpa [prim_has_type] using hO.has_type P envQ (.IntV i) .IntegerType hwfQ
    · obtain ⟨b, hb⟩ := bool_of_typeof hw_ty
      refine ⟨.BoolV b, by trivial, by simp [trV, hb], fun envQ _ => ?_, hnb, hnv, hph, huTyB, hcan⟩
      have hwfQ : O.WF (.has_type P envQ (.BoolV b) .BooleanType) := Oracle.WF.leaf fun _ _ => rfl
      simpa [prim_has_type] using hO.has_type P envQ (.BoolV b) .BooleanType hwfQ
    · have hBaseB : QBaseTy D (.BVType sg' wd') := Or.inr (Or.inr (Or.inl ⟨sg', wd', rfl⟩))
      obtain ⟨v, htrv, hv, -⟩ := value_of_typeof_base hS.data hQB.ty hBaseB (by simp [trT, smtNoReal]) hw_ty hcan
      exact ⟨v, hv, htrv, fun envQ _ => has_type_bv_of_hasV hO hv, hnb, hnv, hph, huTyB, hcan⟩
  · obtain rfl := nonTupleADT_trT_eq hS.data hQB hnt hT
    obtain ⟨v, hgv'⟩ := Option.isSome_iff_exists.mp hgv
    obtain ⟨heval, hv⟩ := groundV_spec hS.data M 64 u B v hgv'
    refine ⟨v, hv, heval.symm, fun envQ _ => ?_, hnb, hnv, hph, huTyB, hcan⟩
    rw [hpw]
    exact groundV_has_type hO hS.data eqs extra 64 u B v envQ hgv'
  · obtain rfl := nonTupleADT_trT_eq hS.data hQB hnt hT
    simp only [List.any_eq_true] at hΓ
    obtain ⟨p, _, hp⟩ := hΓ
    cases hlu : Γ.lookup p.1 with
    | none => simp [hlu] at hp
    | some B0 =>
      simp only [hlu, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨htyB, huEq⟩ := hp
      obtain rfl := tyBeq_eq B0 B htyB
      obtain ⟨v, hv⟩ := hbound rfl p.1 B0 (flatTy_fixedTy hflat) hlu
      have hvHas : HasV D v B0 := hEnv p.1 B0 hlu v hv
      have hVar : __smtx_model_eval M (.UConst (nm p.1) (trT D B0)) = trV D v :=
        hVars p.1 B0 hlu v hv
      refine ⟨v, hvHas, ?_, fun envQ hQtys => ?_, hnb, hnv, hph, huTyB, hcan⟩
      · rw [huEq, hVar]
      · cases envQ with
        | Env tys vs =>
          cases hQtys
          exact hTW.detC _ _ (has_type_vars_det vs [] v hflat (hAdt rfl p.1 B0 v hlu hv))

private theorem lookup_var_capture_ok {e : Expr} {env : Env} {z : Id} {v : Value}
    (h : lookup_var (env_vars (capture env e)) z = Result.Ok v) :
    lookup_var (env_vars env) z = Result.Ok v := by
  cases env with
  | Env tys vars =>
    simp only [capture, env_vars] at h ⊢
    exact ((Inox.Canon.mem_trim e [] vars z v).mp
      (Inox.Canon.mem_sort.mp (Inox.Canon.lookup_ok_mem h))).2.2

private theorem map_diff_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_map_diff (native_model_push M s T w) = __smtx_map_diff M := rfl

private theorem seq_nth_wrong_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (sq : SmtSeq) (n : native_Int) (U : SmtType) :
    __smtx_seq_nth_wrong (native_model_push M s T w) sq n U = __smtx_seq_nth_wrong M sq n U := by
  cases U <;> simp only [__smtx_seq_nth_wrong, lookup_push]

private theorem seq_nth_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (v1 v2 : SmtValue) :
    __smtx_seq_nth (native_model_push M s T w) v1 v2 = __smtx_seq_nth M v1 v2 := by
  cases v1 <;> cases v2 <;> simp only [__smtx_seq_nth, seq_nth_wrong_push]

private theorem dt_sel_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (a : native_String) (dd : SmtDatatypeDecl) (n m : native_Nat) (v : SmtValue) :
    __smtx_model_eval_dt_sel (native_model_push M s T w) a dd n m v =
      __smtx_model_eval_dt_sel M a dd n m v := by
  simp only [__smtx_model_eval_dt_sel, lookup_push, model_eval_apply_push]

private theorem model_eval_apply_term (M : SmtModel) (f a : SmtTerm)
    (hdt : ∀ fn dd n m, f ≠ .DtSel fn dd n m)
    (htest : ∀ fn dd n, f ≠ .DtTester fn dd n) :
    __smtx_model_eval M (.Apply f a) =
      __smtx_model_eval_apply M (__smtx_model_eval M f) (__smtx_model_eval M a) := by
  cases f <;> first
    | exact absurd rfl (hdt _ _ _ _)
    | exact absurd rfl (htest _ _ _)
    | rfl

set_option linter.internalConstructors false in
private theorem eval_push_noVarB (s : native_String) (T : SmtType) (w : SmtValue)
    (t : SmtTerm) (M : SmtModel) (hv : noVarB t = true) :
    __smtx_model_eval (native_model_push M s T w) t = __smtx_model_eval M t := by
  cases t with
  | Var _ _ => simp [noVarB] at hv
  | Apply f a =>
    simp only [noVarB, Bool.and_eq_true] at hv
    have hf := eval_push_noVarB s T w f M hv.1
    have ha := eval_push_noVarB s T w a M hv.2
    by_cases hdt : ∃ fn dd n m, f = .DtSel fn dd n m
    · obtain ⟨fn, dd, n, m, rfl⟩ := hdt
      simp only [__smtx_model_eval, ha, dt_sel_push]
    · by_cases htest : ∃ fn dd n, f = .DtTester fn dd n
      · obtain ⟨fn, dd, n, rfl⟩ := htest
        simp only [__smtx_model_eval, ha]
      · have hnd : ∀ fn dd n m, f ≠ .DtSel fn dd n m := fun fn dd n m h => hdt ⟨fn, dd, n, m, h⟩
        have hnt : ∀ fn dd n, f ≠ .DtTester fn dd n := fun fn dd n h => htest ⟨fn, dd, n, h⟩
        rw [model_eval_apply_term _ f a hnd hnt, model_eval_apply_term _ f a hnd hnt,
          model_eval_apply_push, hf, ha]
  | «forall» _ _ _ => simp [noVarB] at hv
  | «exists» _ _ _ => simp [noVarB] at hv
  | choice _ _ _ => simp [noVarB] at hv
  | bind _ _ _ _ => simp [noVarB] at hv
  | _ =>
    simp_all [__smtx_model_eval, lookup_push, model_eval_apply_push, map_diff_push, seq_nth_push,
      noVarB, Bool.and_eq_true, eval_push_noVarB s T w]

private theorem eval_pushAll_noVarB : ∀ (ks : List (native_String × SmtType))
    (ws : List SmtValue) (M : SmtModel) (t : SmtTerm), noVarB t = true →
      __smtx_model_eval (pushAll M ks ws) t = __smtx_model_eval M t
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | (s, T) :: ks, w :: ws, M, t, ht => by
    change __smtx_model_eval (pushAll (native_model_push M s T w) ks ws) t = __smtx_model_eval M t
    rw [eval_pushAll_noVarB ks ws (native_model_push M s T w) t ht, eval_push_noVarB s T w t M ht]

private theorem push_setConsts (cs : List (native_String × SmtType × SmtValue))
    (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    native_model_push (setConsts M cs) s T w = setConsts (native_model_push M s T w) cs := by
  cases M
  simp only [native_model_push, setConsts, SmtModel.mk.injEq, and_true]
  funext k
  by_cases hkv : k = { isVar := true, name := s, ty := T }
  · subst hkv
    simp
  · simp [hkv]

private theorem pushAll_setConsts (cs : List (native_String × SmtType × SmtValue)) :
    ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue) (M : SmtModel),
      pushAll (setConsts M cs) ks ws = setConsts (pushAll M ks ws) cs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (s', T') :: ks, w :: ws, M => by
    change pushAll (native_model_push (setConsts M cs) s' T' w) ks ws =
      setConsts (pushAll (native_model_push M s' T' w) ks ws) cs
    rw [push_setConsts cs M s' T' w, pushAll_setConsts cs ks ws]

private theorem bindingValues_pushAll_noVarB {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ q ∈ σ, noVarB q.2.2 = true) (ks : List (native_String × SmtType))
    (ws : List SmtValue) (M : SmtModel) :
    bindingValues (pushAll M ks ws) σ = bindingValues M σ := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    simp only [bindingValues, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
    exact ⟨eval_pushAll_noVarB ks ws M q.2.2 (hσ q List.mem_cons_self),
      ih (fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq'))⟩

private theorem noBinder_substVars_zipWith : ∀ (ks : List (native_String × SmtType))
    (us : List SmtTerm) (b : SmtTerm),
    (∀ u ∈ us, noBinder u = true) → noBinder b = true →
    noBinder (substVars (List.zipWith (fun k u => (k.1, k.2, u)) ks us) b) = true
  | [], _, b, _, hb => hb
  | _ :: _, [], b, _, hb => hb
  | (s, T) :: ks, u :: us, b, hu, hb => by
    simp only [List.zipWith_cons_cons, substVars]
    exact noBinder_substVar s T (hu u List.mem_cons_self) _
      (noBinder_substVars_zipWith ks us b (fun u' hu' => hu u' (List.mem_cons_of_mem _ hu')) hb)

private theorem eval_substVars_pushAll : ∀ (ks : List (native_String × SmtType))
    (us : List SmtTerm) (M : SmtModel) (b : SmtTerm),
    ks.length = us.length → noBinder b = true →
    (∀ u ∈ us, noBinder u = true ∧ noVarB u = true ∧ plainHead u = true) →
    __smtx_model_eval M (substVars (List.zipWith (fun k u => (k.1, k.2, u)) ks us) b) =
      __smtx_model_eval (pushAll M ks (us.map (__smtx_model_eval M))) b
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | (s, T) :: ks, u :: us, M, b, hlen, hb, hus => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hu := hus u List.mem_cons_self
    have hus' : ∀ u' ∈ us, noBinder u' = true ∧ noVarB u' = true ∧ plainHead u' = true :=
      fun u' hu' => hus u' (List.mem_cons_of_mem _ hu')
    have hnb_zip := noBinder_substVars_zipWith ks us b (fun u' hu' => (hus' u' hu').1) hb
    change __smtx_model_eval M (substVar s T u (substVars (List.zipWith (fun k u => (k.1, k.2, u)) ks us) b)) =
      __smtx_model_eval (pushAll (native_model_push M s T (__smtx_model_eval M u)) ks (us.map (__smtx_model_eval M))) b
    rw [eval_substVar_nb s T hu.2.2 M _ hnb_zip]
    have ih := eval_substVars_pushAll ks us (native_model_push M s T (__smtx_model_eval M u)) b hlen hb hus'
    have hmap : us.map (__smtx_model_eval (native_model_push M s T (__smtx_model_eval M u))) =
        us.map (__smtx_model_eval M) :=
      List.map_congr_left fun u' hu' => eval_push_noVarB s T (__smtx_model_eval M u) u' M (hus' u' hu').2.1
    rw [ih, hmap]

private theorem paramPairs_map_param : ∀ (ps : List (Id × Ty)),
    paramPairs (ps.map fun p => Param.Param p.1 p.2) = ps
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, paramPairs, paramPairs_map_param ps]

private theorem param_ids_map_param : ∀ (ps : List (Id × Ty)),
    param_ids (ps.map fun p => Param.Param p.1 p.2) = ps.map Prod.fst
  | [] => rfl
  | _ :: ps => by simp only [List.map_cons, param_ids, param_ids_map_param ps]

private theorem tr_forall_map (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (ps : List (Id × Ty)) (b : Expr) :
    tr D S Γ (.Forall (ps.map fun p => Param.Param p.1 p.2) b) =
      .not (exs (ptys D ps) (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) b)))) := by
  simp only [tr, paramPairs_map_param]

private theorem typedAll_usortDom_congr {M1 M2 : SmtModel} (hdom : M1.usortDom = M2.usortDom) :
    ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue),
      TypedAll M1 ks ws → TypedAll M2 ks ws
  | [], [], _ => by trivial
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (_, T) :: ks, w :: ws, h => by
    change (Smtm.__smtx_typeof_value w = T ∧ Smtm.__smtx_value_canonical M1.usortDom w = true) ∧
      TypedAll M1 ks ws at h
    change (Smtm.__smtx_typeof_value w = T ∧ Smtm.__smtx_value_canonical M2.usortDom w = true) ∧
      TypedAll M2 ks ws
    refine ⟨⟨h.1.1, hdom ▸ h.1.2⟩, typedAll_usortDom_congr hdom ks ws h.2⟩

private theorem setConsts_usortDom : ∀ (cs : List (native_String × SmtType × SmtValue))
    (M : SmtModel), (setConsts M cs).usortDom = M.usortDom
  | [], _ => rfl
  | (s, T, v) :: cs, M => by
    change (setConsts (setConst s T M v) cs).usortDom = M.usortDom
    rw [setConsts_usortDom cs (setConst s T M v)]
    rfl

private theorem inst_args_of_argOkR {D : List Data} {R : List Refinement} {Γ : List (Id × Ty)}
    {typed : Bool} :
    ∀ (psQ : List (Id × Ty)) (bs : List (native_String × SmtType × SmtTerm)),
      bs.map (fun e => (e.1, e.2.1)) = ptys D psQ →
      (∀ p ∈ psQ.zip bs, argOkR D R Γ typed p.2.2.2 p.1.2 = true) →
      (∀ k ∈ ptys D psQ, __smtx_type_wf k.2 = true) ∧
      (∀ p ∈ (ptys D psQ).zip (bs.map fun e => e.2.2),
        noBinder p.2 = true ∧ plainHead p.2 = true ∧ __smtx_typeof p.2 = p.1.2)
  | [], [], _, _ => ⟨fun _ hk => (by cases hk), fun _ hp => (by cases hp)⟩
  | [], _ :: _, hkeys, _ => by simp [ptys] at hkeys
  | _ :: _, [], hkeys, _ => by simp [ptys] at hkeys
  | (x, A) :: psQ, (s, T, u) :: bs, hkeys, hok => by
    simp only [ptys, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hkeys
    obtain ⟨⟨rfl, rfl⟩, hkeys'⟩ := hkeys
    have h1 := hok ((x, A), (nm x, trT D A, u)) List.mem_cons_self
    simp only [argOkR, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨⟨hnb, _hnv⟩, hph⟩, huTy⟩, huWf⟩, _⟩ := h1
    have ih := inst_args_of_argOkR psQ bs hkeys' fun p hp => hok p (List.mem_cons_of_mem _ hp)
    refine ⟨fun k hk => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact huWf
      · exact ih.1 k hk
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hnb, hph, huTy⟩
      · exact ih.2 p hp

private theorem argOkR_list_spec {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {M : SmtModel} (hw : model_wf M) (hVars : VarsOk D Γ env M) :
    ∀ (psP psQ : List (Id × Ty)) (bs : List (native_String × SmtType × SmtTerm)),
      ptys D psP = ptys D psQ →
      bs.map (fun e => (e.1, e.2.1)) = ptys D psQ →
      (∀ p ∈ psP, QBinder D S p.1 p.2) →
      (∀ p ∈ psQ.zip bs, argOkR D R Γ typed p.2.2.2 p.1.2 = true) →
      ∃ vsQ : List Value,
        psP.length = vsQ.length ∧
        List.Forall₂ (fun v p => HasV D v p.2) vsQ psP ∧
        vsQ.map (trV D) = (bs.map fun e => e.2.2).map (__smtx_model_eval M) ∧
        List.Forall₂ (fun p v => ∀ envQ, env_types envQ = [] → O.has_type P envQ v p.2 = true) psP vsQ ∧
        (∀ u ∈ bs.map (fun e => e.2.2), noBinder u = true ∧ noVarB u = true ∧ plainHead u = true) ∧
        TypedAll M (ptys D psP) (vsQ.map (trV D))
  | [], [], [], _, _, _, _ => ⟨[], rfl, .nil, rfl, .nil, (fun _ hu => by cases hu), (by trivial)⟩
  | [], _ :: _, _, hptys, _, _, _ => by simp [ptys] at hptys
  | _ :: _, [], _, hptys, _, _, _ => by simp [ptys] at hptys
  | _ :: _, _ :: _, [], _, hkeys, _, _ => by simp [ptys] at hkeys
  | (xP, B) :: psP, (xQ, A) :: psQ, (s, T, u) :: bs, hptys, hkeys, hQB, hok => by
    simp only [ptys, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hptys hkeys
    obtain ⟨⟨_, hT⟩, hptys'⟩ := hptys
    obtain ⟨_, hkeys'⟩ := hkeys
    have hok1 := hok ((xQ, A), (s, T, u)) List.mem_cons_self
    have hQB1 := hQB (xP, B) List.mem_cons_self
    obtain ⟨v, hvHas, hvEval, hvTy, hnb, hnv, hph, huTyB, hcan⟩ :=
      argOkR_spec hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars hQB1 hT hok1
    obtain ⟨vsQ, hLen, hHas, hEv, hTypes, hArgs, hTA⟩ :=
      argOkR_list_spec hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars psP psQ bs hptys' hkeys'
        (fun p hp => hQB p (List.mem_cons_of_mem _ hp))
        (fun p hp => hok p (List.mem_cons_of_mem _ hp))
    refine ⟨v :: vsQ, by simp [hLen], .cons hvHas hHas, by simp [hvEval, hEv], .cons hvTy hTypes,
      fun u' hu' => ?_, ?_⟩
    · rcases List.mem_cons.mp hu' with rfl | hu'
      · exact ⟨hnb, hnv, hph⟩
      · exact hArgs u' hu'
    · change (Smtm.__smtx_typeof_value (trV D v) = trT D B ∧
        Smtm.__smtx_value_canonical M.usortDom (trV D v) = true) ∧
        TypedAll M (ptys D psP) (vsQ.map (trV D))
      have hw_v : Smtm.__smtx_typeof_value (trV D v) = trT D B := by
        rw [hvEval]
        have hne : __smtx_typeof u ≠ SmtType.None := by
          rw [huTyB]; exact trT_ne_none_of_fragTy hQB1.ty
        exact (hty.1 M u hw hne).1.trans huTyB
      exact ⟨⟨hw_v, hvEval ▸ hcan⟩, hTA⟩

private theorem hasV_boolean_iff {D : List Data} {v : Value} (h : HasV D v .BooleanType) :
    ∃ c : Bool, v = .BoolV c := by
  cases v with
  | BoolV c => exact ⟨c, rfl⟩
  | TupleV _ => simp [HasV] at h
  | SetV _ _ => simp [HasV] at h
  | BagV _ _ => simp [HasV] at h
  | MapV _ _ _ _ => simp [HasV] at h
  | ADTV _ _ _ => simp [HasV] at h
  | _ => cases h

private theorem bodyInstNRB_asmC_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {M : SmtModel} (hw : model_wf M) (hVars : VarsOk D Γ env M)
    {Δ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}
    (bs0 : List Binding)
    (hσ : ∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true)
    (hnvσ : ∀ e ∈ σ, noVarB e.2.2 = true)
    (hw' : model_wf (setConsts M (bindingValues M σ)))
    (hc' : ∀ m, CallsOk G O P D S m
      (setConsts M (bindingValues M σ)))
    (hV' : VarsOk D Δ (Env.Env (bind_types [] [] []) bs0)
      (setConsts M (bindingValues M σ)))
    (hEnv' : EnvTy D Δ (Env.Env (bind_types [] [] []) bs0))
    {qps : List Param} {psP : List (Id × Ty)} {q qA : Expr}
    (hB : ∀ p ∈ psP, QBinder D S p.1 p.2) (hndP : (psP.map Prod.fst).Nodup)
    (hqA : HasTy D S (psP ++ Δ) qA .BooleanType)
    (hsqA : safeB D S (psP ++ Δ) qA = true)
    (hBd' : EnvBd Δ (Env.Env (bind_types [] [] []) bs0))
    {rawBs : List (native_String × SmtType × SmtTerm)} {ψ : SmtTerm}
    (hφShape : substSmt σ (tr D S Δ (.Forall qps q)) =
      .not (exs (ptys D (paramPairs qps)) (.not (substSmt σ
        (substSmt (boundSubst (ptys D (paramPairs qps)))
          (tr D S (paramPairs qps ++ Δ) q))))))
    (hargsOk : ∀ p ∈ (paramPairs qps).zip (mkInstSubst (ptys D (paramPairs qps)) rawBs),
      argOkR D R Γ typed p.2.2.2 p.1.2 = true)
    (hψEq : ψ = substVars (mkInstSubst (ptys D (paramPairs qps)) rawBs)
      (substSmt σ
        (substSmt (boundSubst (ptys D (paramPairs qps)))
          (tr D S (paramPairs qps ++ Δ) q))))
    (hφ' : substSmt σ
        (tr D S Δ (.Forall (psP.map fun p => .Param p.1 p.2) qA)) =
      substSmt σ (tr D S Δ (.Forall qps q)))
    (hF : asmC G O P (Env.Env (bind_types [] [] []) bs0) (psP.map fun p => .Param p.1 p.2) qA =
      some true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  let psQ := paramPairs qps
  let ks := ptys D psQ
  let ksP := ptys D psP
  let tA := tr D S (psP ++ Δ) qA
  let bA0 := substSmt (boundSubst ksP) tA
  let bφ := substSmt σ (substSmt (boundSubst ks) (tr D S (psQ ++ Δ) q))
  have hLHS : substSmt σ (tr D S Δ (.Forall (psP.map fun p => .Param p.1 p.2) qA)) =
      SmtTerm.not (exs ksP (SmtTerm.not (substSmt σ bA0))) := by
    rw [tr_forall_map]
    change SmtTerm.not (substSmt σ (exs ksP (SmtTerm.not bA0))) =
      SmtTerm.not (exs ksP (SmtTerm.not (substSmt σ bA0)))
    rw [substSmt_exs]
    rfl
  rw [hLHS, hφShape] at hφ'
  obtain ⟨hks, hbA⟩ := exs_not_inj ksP ks (substSmt σ bA0) bφ (SmtTerm.not.inj hφ')
  let bs := mkInstSubst ks rawBs
  obtain ⟨vsQ, hLenQ, hHasQ, hEvalQ, hTypesQ, hArgsNB, hTA⟩ :=
    argOkR_list_spec hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars psP psQ bs
      (show ptys D psP = ptys D psQ from hks) (mkInstSubst_keys ks rawBs) hB hargsOk
  let env' := Env.Env (bind_types [] [] []) bs0
  let psA := psP.map (fun p => Param.Param p.1 p.2)
  -- the instance doesn't get stuck: its body can't
  have hasm := (Inox.FLocal.asmC_true_iff hO).mp hF vsQ (fun _ =>
    params_have_types_of hTW hO psP vsQ (capture env' (.Forall psA (.BooleanLiteral true)))
      (by simp [env', capture, env_types, bind_types]) hTypesQ)
    (ns_many (fun m => noStuck hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hqA hsqA)
      hEnv' hBd' hHasQ)
  obtain ⟨m, hft⟩ := hasm
  rw [← Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local] at hft
  let envCap := capture env' (.Forall psA qA)
  have hEnvCap : EnvTy D Δ envCap := by
    intro z U hz v' hv'
    exact hEnv' z U hz v' (lookup_var_capture_ok hv')
  have hVarsCap : VarsOk D Δ envCap
      (setConsts M (bindingValues M σ)) := by
    intro z U hz v' hv'
    exact hV' z U hz v' (lookup_var_capture_ok hv')
  have hCapEq : envCap = Env.Env (bind_types [] [] []) (env_vars envCap) := rfl
  have hCapRaw : capture (Env.Env (bind_types [] [] []) bs0)
      (.Forall (psP.map fun p => Param.Param p.1 p.2) qA) =
      Env.Env (bind_types [] [] []) (env_vars envCap) := hCapEq
  let M' := setConsts M (bindingValues M σ)
  let wsQ := vsQ.map (trV D)
  let M'' := boundModels D M' psP wsQ
  have hDom : M.usortDom = M'.usortDom := (setConsts_usortDom (bindingValues M σ) M).symm
  have hw'' : model_wf M'' :=
    wf_bounds hw' (typedAll_usortDom_congr hDom ksP wsQ hTA)
  have hc'' : ∀ k, CallsOk G O P D S k M'' := fun k => callsOk_bounds hB (hc' k) wsQ
  have hev_m := ev hO hty hS (ProgTy.data hP) (call_ty' hO hty hS hP m) hqA
  have hbools : ∀ v : Value, finstanceA (asmC G O P) G O P m envCap psA vsQ qA = Result.Ok v →
      ∃ c : Bool, v = .BoolV c := by
    intro v hv
    simp only [finstanceA, psA, param_ids_map_param] at hv
    rw [hCapEq] at hv
    cases hba : bind_all (psP.map Prod.fst) vsQ with
    | Stuck => simp [hba] at hv
    | OutOfFuel => simp [hba] at hv
    | Ok bsQ =>
      simp only [hba] at hv
      have hEnvQ := envTy_bounds (hCapEq ▸ hEnvCap) hHasQ hba
      exact hasV_boolean_iff (hev_m _ _ hEnvQ hv).1
  have hfin := Inox.FMono.ftinstance_bool hft hbools
  simp only [finstanceA, param_ids_map_param] at hfin
  rw [hCapRaw] at hfin
  cases hba : bind_all (psP.map Prod.fst) vsQ with
  | Stuck => simp [hba] at hfin
  | OutOfFuel => simp [hba] at hfin
  | Ok bsQ =>
    simp only [hba] at hfin
    have hEnvQ := envTy_bounds (hCapEq ▸ hEnvCap) hHasQ hba
    have hVarsQ := varsOk_bounds hndP (hCapEq ▸ hVarsCap) hHasQ hba
    have hEvalTrue := (hev_m _ _ hEnvQ hfin).2 M'' hw'' (hc'' m) hVarsQ
    have hBndEq := eval_bounds hB hndP M' (ws := wsQ) (by simp [wsQ, hLenQ]) hqA
    have hPushM' : __smtx_model_eval (pushAll M' ksP wsQ) bA0 = SmtValue.Boolean true := by
      rw [hBndEq]
      simpa [M'', tA, trV] using hEvalTrue
    have hnbA0 : noBinder bA0 = true := by
      refine Inox.Fresh.noBinder_substSmt (fun e he => ?_) tA (noBinder_tr hqA)
      simp only [boundSubst, List.mem_map] at he
      obtain ⟨⟨x, T⟩, _, rfl⟩ := he
      rfl
    have hSubPush : __smtx_model_eval (pushAll M ksP wsQ) (substSmt σ bA0) =
        SmtValue.Boolean true := by
      rw [eval_subst hσ (pushAll M ksP wsQ) bA0 hnbA0]
      rw [bindingValues_pushAll_noVarB hnvσ ksP wsQ M]
      rw [← pushAll_setConsts (bindingValues M σ) ksP wsQ M]
      exact hPushM'
    rw [hbA] at hSubPush
    rw [hψEq, ← mkInstSubst_zipWith ks rawBs]
    rw [eval_substVars_pushAll ks (bs.map fun e => e.2.2) M bφ
      (by simpa using (congrArg List.length (mkInstSubst_keys ks rawBs)).symm)
      (by
        rw [← hbA]
        exact Inox.Fresh.noBinder_substSmt (fun e he => Inox.Fresh.noBinder_of_noVarB _ (hnvσ e he))
          bA0 hnbA0)
      hArgsNB]
    simpa [ks, wsQ, hks, hEvalQ] using hSubPush

/-- Soundness of refined N-ary function-body quantifier instantiation `bodyInstNRB`. -/
theorem bodyInstNRB_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqsP extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e)
    {M : SmtModel} (hw : model_wf M) (hVars : VarsOk D Γ env M)
    (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : Inox.KSound M K) {ψ c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : bodyInstNRB D S R Γ typed eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [bodyInstNRB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnv, e, he, hrest⟩ := h
  simp only [beq_iff_eq] at hrest
  obtain ⟨⟨hhead, hparams⟩, asm, _, hasm⟩ := hrest
  obtain ⟨hs, hbody, hbty, hpe, hterm, _⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, smtHead_spine] at hhead
  have hss : s' = sigOf e :=
    (sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))).symm
  subst hss
  have hargs : smtArgs (spine (SmtTerm.UConst (nm (sigOf e).name) (Sig.toDef D (sigOf e)).ty) us) = us := by
    simp only [smtArgs_spine, smtArgs, List.nil_append]
  rw [hargs] at hnv hparams
  rw [hpe] at hparams
  obtain ⟨hσ, _⟩ := Inox.params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model hS hs hw hvs
  have hc' : ∀ m, CallsOk G O P D S m
      (setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) :=
    fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (Inox.bindParams (ptys D (sigOf e).params) us)) =
      setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [Inox.bindingValues_bindParams, hus]
  have hT : Through D S (sigOf e).params
      (substSmt (Inox.bindParams (ptys D (sigOf e).params) us)) M
      (setConsts M (Inox.bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' he'
    rw [← hM']
    exact eval_subst hσ M (tr D S (sigOf e).params e') (noBinder_tr he')
  cases asm with
  | Forall qps q =>
    rw [hpe, hargs] at hasm
    cases hm : matchBoundVars
        (substSmt (Inox.bindParams (ptys D (sigOf e).params) us)
          (substSmt (boundSubst (ptys D (paramPairs qps)))
            (tr D S (paramPairs qps ++ (sigOf e).params) q))) ψ with
    | none => simp [hm] at hasm
    | some rawBs =>
      simp only [hm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hasm
      obtain ⟨⟨⟨⟨⟨_hneQ, hr⟩, hφShape⟩, hbφNB⟩, hbφTy⟩, hargsOk, hψEq⟩ := hasm
      obtain ⟨bs0, _, hbs0, hA⟩ := assumed_of_call hO hty hS hP hbody hbty hvs
        (SRes.call hcall hP hs hbody) hw' hc' hV' hw hT hK hr
      have hnvσ : ∀ q ∈ Inox.bindParams (ptys D (sigOf e).params) us, noVarB q.2.2 = true :=
        fun q hq => hnv q.2.2 (mem_bindParams_snd hq)
      have hEnv' : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs0) := by
        intro y U hy v' hv'
        obtain ⟨u', hu', hu'T⟩ := bind_lookup (sigOf e).params vs bs0 hbs0 hvs y U hy
        rw [lookup_var_det hv' hu']
        exact hu'T
      have hBd' : EnvBd (sigOf e).params (Env.Env (bind_types [] [] []) bs0) := fun y U hy => by
        obtain ⟨u', hu', -⟩ := bind_lookup (sigOf e).params vs bs0 hbs0 hvs y U hy
        exact ⟨u', hu'⟩
      rcases hA with ⟨_, hA⟩ | ⟨x, T, q', hB, hq, hsq, hφ', hF⟩ |
        ⟨ps, q', _hl, hB, hn, hq, hsq, hφ', hF⟩
      · let psQ := paramPairs qps
        let ks := ptys D psQ
        let bφ := substSmt (Inox.bindParams (ptys D (sigOf e).params) us)
          (substSmt (boundSubst ks) (tr D S (psQ ++ (sigOf e).params) q))
        let bs := mkInstSubst ks rawBs
        let usInst := bs.map (fun e => e.2.2)
        have hkeys := mkInstSubst_keys ks rawBs
        have hzip := mkInstSubst_zipWith ks rawBs
        obtain ⟨hwfK, hArgsK⟩ := inst_args_of_argOkR psQ bs hkeys hargsOk
        have hArgProp : ∀ p ∈ ks.zip usInst,
            noBinder p.2 = true ∧ plainHead p.2 = true ∧ __smtx_typeof p.2 = p.1.2 := by
          simpa [ks, usInst] using hArgsK
        have hLen : ks.length = usInst.length := by
          simpa [usInst] using congrArg List.length hkeys.symm
        rw [hψEq, ← hzip]
        exact forallN_inst hty ks usInst hw bφ hLen hbφNB hbφTy hwfK hArgProp (hφShape ▸ hA)
      · have hB' : ∀ p ∈ [(x, T)], QBinder D S p.1 p.2 := fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl
          exact hB
        have hnd' : ([(x, T)].map Prod.fst).Nodup := by simp
        have hpm : ([Param.Param x T] : List Param) = [(x, T)].map (fun p => Param.Param p.1 p.2) := rfl
        rw [hpm] at hφ' hF
        rw [← hM'] at hw' hc' hV'
        exact bodyInstNRB_asmC_sound hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars bs0
          hσ hnvσ hw' hc' (hV' bs0 hbs0) hEnv' hB' hnd' hq hsq hBd' hφShape hargsOk hψEq hφ' hF
      · rw [← hM'] at hw' hc' hV'
        exact bodyInstNRB_asmC_sound hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars bs0
          hσ hnvσ hw' hc' (hV' bs0 hbs0) hEnv' hB hn hq hsq hBd' hφShape hargsOk hψEq hφ' hF
  | _ => simp at hasm

/-- Soundness of `letInstNRB`. -/
theorem letInstNRB_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqsP extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e)
    {M : SmtModel} (hw : model_wf M) (hVars : VarsOk D Γ env M)
    (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : Inox.KSound M K) {ψ c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : letInstNRB D S R Γ typed eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [letInstNRB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hnv, e, he, ⟨hhead, hparams⟩, a, ha, hφShape, h⟩ := h
  split at h
  swap
  · cases h
  rename_i rawBs _
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h hφShape
  obtain ⟨hargsOk, hψEq⟩ := h
  obtain ⟨ps, bs, hps, _, hB, hn, hq, hsq, hC, hF⟩ :=
    qasms_of_called hO hty hS hP (hE e he) hw hcalls hK hpar hnv hhead hparams a ha
  exact bodyInstNRB_asmC_sound hO hTW hty hS hP hpw hEnv hbound hAdt hw hVars bs
    (fun e he => (hC.subst e he).1) (fun e he => (hC.subst e he).2) hC.wf hC.calls hC.vars hC.ty
    hB hn hq hsq hC.bound hφShape hargsOk hψEq (by rw [hps]) (hps ▸ hF)

/-- Soundness of `Paths.bodyInstNR` for refined programs. -/
theorem bodyInstNR_sound {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqsP : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqsP extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G O P D S e)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inox.Bridge.Inv G O P D S M J) {φ : SmtTerm}
    (h : p.bodyInstNR D S R Γ typed J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [Paths.bodyInstNR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hφTy, h⟩ := h
  cases himp : asImpB φ with
  | none =>
    rw [himp] at h
    dsimp only at h
    obtain ⟨q, hq, hok, hbi⟩ := by simpa only [List.any_eq_true, Bool.and_eq_true] using h
    have hK0 := kSound_paths_under hty hM (g := .Boolean true) rfl
    have hcal := called_of_callOk hO hTW hty hS hP hEnv hM hJ rfl hK0 hK0 hq hok
    exact (Bool.or_eq_true_iff.mp hbi).elim
      (bodyInstNRB_sound hO hTW hty hS hP hpw hEnv hbound hAdt hE hM.wf hM.vars hM.calls hK0 hcal)
      (letInstNRB_sound hO hTW hty hS hP hpw hEnv hbound hAdt hE hM.wf hM.vars hM.calls hK0 hcal)
  | some pr =>
    obtain ⟨g, u⟩ := pr
    rw [himp] at h
    dsimp only at h
    rcases hst : stripImpsLits u (p.under g) with ⟨K, body⟩
    rw [hst] at h
    dsimp only at h
    obtain ⟨q, hq, hok, hbi⟩ := by simpa only [List.any_eq_true, Bool.and_eq_true] using h
    obtain rfl := asImpB_eq_some himp
    have ⟨hg, hu⟩ := typeof_imp_bool hφTy
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg with
    | false =>
      obtain ⟨bu, hbu⟩ := eval_bool hty hM.wf hu
      simp only [__smtx_model_eval, hbg, hbu]
      cases bu <;> rfl
    | true =>
      have hK0 := kSound_paths_under hty hM hbg
      have hu_true := eval_stripImpsLits hty hM.wf u (p.under g) K body hu hK0 hst fun hK =>
        let hcal := called_of_callOk hO hTW hty hS hP hEnv hM hJ hbg hK0 hK hq hok
        (Bool.or_eq_true_iff.mp hbi).elim
          (bodyInstNRB_sound hO hTW hty hS hP hpw hEnv hbound hAdt hE hM.wf hM.vars hM.calls hK hcal)
          (letInstNRB_sound hO hTW hty hS hP hpw hEnv hbound hAdt hE hM.wf hM.vars hM.calls hK hcal)
      simp only [__smtx_model_eval, hbg, hu_true]
      rfl

end Inox.Bridge

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

/-- Raw SMT-term body-instantiation recognizer at `pathsI r` and `callsI r`, dispatching to
`Paths.bodyInstN` when `Rf` is empty and `Paths.bodyInstNR` when `Rf` is nonempty. -/
def bodyInstNIRaw (r : TermSteps) (Rf : List Refinement) (typed : Bool) (φ : SmtTerm) : Bool :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  if Rf.isEmpty then
    (pathsI r).bodyInstN D S (callsI r) φ
  else
    (pathsI r).bodyInstNR D S Rf Γ typed (callsI r) φ

/-- Intended-model N-ary body quantifier instantiation recognizer over `pathsI r` and `callsI r`,
with `substituted r` wrapper. -/
def bodyInstNI (r : TermSteps) (Rf : List Refinement) (typed : Bool) (t : Term) : Bool :=
  bodyInstNIRaw r Rf typed (__eo_to_smt t) ||
    (substituted r).any fun q => decide (q.1 = t) && bodyInstNIRaw r Rf typed q.2

variable [FunTyping] [FunCodes]

/-- Raw soundness of `bodyInstNIRaw` at `pathsI r` and `callsI r`. -/
theorem holds_bodyInstNIRaw {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M)
    (hJ : Inox.Bridge.Inv G O P D S M (callsI r))
    {φ : SmtTerm} (h : bodyInstNIRaw r Rf typed φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [bodyInstNIRaw] at h
  cases hrf : Rf.isEmpty with
  | true =>
    simp only [hrf, ↓reduceIte] at h
    have hpl := progPlain_programWithR_nil hpw (List.isEmpty_iff.mp hrf)
    subst hDr hSr
    exact bodyInstN_sound hO hTW hty hS hP hpl hEnv hC hEB hJ h
  | false =>
    simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
    subst hDr hSr hΓr
    exact bodyInstNR_sound hO hTW hty hS hP hpw hEnv hbound hAdt hC hEB hJ h

/-- Any fact accepted by `bodyInstNI` holds in the intended models of `r` satisfying `extend r.base r.fresh`. -/
theorem holds_bodyInstNI {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {typed : Bool}
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = Result.Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, fevalA (asmC G O P) G O P n env q = Result.Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls)
    {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Inox.Satisfies M assums)
    {t : Term} (h : bodyInstNI r Rf typed t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  have hC := ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hJ := inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM hC
  simp only [bodyInstNI, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨q, hq, rfl, hraw⟩
  · exact holds_bodyInstNIRaw hO hTW hty hS hP hpw hEnv hbound hAdt hDr hSr hΓr hEB hC hJ h
  · rw [eval_of_substituted hty hsub hsat hq]
    exact holds_bodyInstNIRaw hO hTW hty hS hP hpw hEnv hbound hAdt hDr hSr hΓr hEB hC hJ hraw

end Inox.Rules
