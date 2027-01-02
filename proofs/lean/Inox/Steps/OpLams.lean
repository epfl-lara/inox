/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.LamBeta
import all Inox.FEval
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
# Operations of the bodies of quantifiers as applications of lambdas

Inox makes an operation of the body of a quantifier whose operands read the parameters, such as
`((f a) 2)`, the application `((lambda (v) (v 2)) (f a))` of a lambda of its own, which reads none
of them, so that the instances of the quantifier share the lambda. `opCheck` checks a step
`operation` that puts one such application in the body of a quantifier. The quantifier then holds or
fails where it did (`opCheck_refines`): the instances have the same values (`Joined.beta_up`), and
those that get stuck still do (`beta_stuck`), as a quantifier under partial functions skips these.

An operation that gets stuck on an operand may only be made an application whose other arguments
have values then: the lambda has the operands that aren't its own in their order, and those of its
own that come before them never get stuck (`inOrder`).
-/

namespace Inox.Steps.OpLams

open Inox.Semantics Inox.Lowered Inox.Simplified Inox.FMono Inox.FLocal Inox.Closures Inox.Local
open Inox.Joined (opArgs withArgs betaB operandB EvalsTo refinedBy opsIn)

/-- Whether the operand `e` of the body of a lambda is one of the parameters `ids`. -/
def isParam (ids : List Id) : Expr → Bool
  | .Variable x => ids.contains x
  | _ => false

/-- The operands that the lambda of the parameters `ids` is applied to, of the pairs `zs` of the
operands of the operation and of those of the body of the lambda. -/
def paramArgs (ids : List Id) (zs : List (Expr × Expr)) : List Expr :=
  zs.filterMap fun z => if isParam ids z.2 then some z.1 else none

/-- Whether the operands of the lambda's own that come before arguments of it never get stuck where
the variables `B` have values. -/
def inOrder (cs : List Constructor) (nc : Id → Bool) (B ids : List Id) : List (Expr × Expr) → Bool
  | [] => true
  | z :: zs => (isParam ids z.2 || zs.all (fun z => !isParam ids z.2) || noStuck [] cs nc B 100 z.1) &&
      inOrder cs nc B ids zs

/-- Whether the application `t'` of a lambda gets stuck where the operation `t` does, where the
variables `B` have values. -/
def stuckB (cs : List Constructor) (nc : Id → Bool) (B : List Id) (t t' : Expr) : Bool :=
  match t' with
  | .Application (.Lambda ps b) as => match opArgs t, opArgs b with
    | some es, some es' => inOrder cs nc B (param_ids ps) (es.zip es') &&
        exprEq 1000 (.Tuple as) (.Tuple (paramArgs (param_ids ps) (es.zip es')))
    | _, _ => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- An operation that gets stuck does so on an operand, or on their values. -/
theorem opArgs_stuck {t : Expr} {es : List Expr} (ht : opArgs t = some es) {n : Int} {env : Env}
    (h : feval noGraph O P n env t = .Stuck) :
    feval_list noGraph O P n env es = .Stuck ∨ ∃ vs, EvalsTo O P n env es vs := by
  have two : ∀ a b : Expr, (∀ x y, feval noGraph O P n env a = .Ok x →
      feval noGraph O P n env b = .Ok y → EvalsTo O P n env [a, b] [x, y]) := fun a b x y ha hb =>
    .cons ha (.cons hb .nil)
  unfold opArgs at ht
  split at ht
  all_goals try (cases ht; done)
  all_goals cases ht
  all_goals rw [fevalA] at h
  · split at h
    · next a ha =>
      split at h
      · next b hb => exact .inr ⟨_, two _ _ _ _ ha hb⟩
      · next hb => exact .inl (by simp only [feval_listA, ha, hb])
      · cases h
    · next ha => exact .inl (by simp only [feval_listA, ha])
    · cases h
  · split at h
    · next a ha =>
      split at h
      · next b hb => exact .inr ⟨_, two _ _ _ _ ha hb⟩
      · next hb => exact .inl (by simp only [feval_listA, ha, hb])
      · cases h
    · next ha => exact .inl (by simp only [feval_listA, ha])
    · cases h
  · split at h
    · next a ha =>
      split at h
      · next b hb => exact .inr ⟨_, two _ _ _ _ ha hb⟩
      · next hb => exact .inl (by simp only [feval_listA, ha, hb])
      · cases h
    · next ha => exact .inl (by simp only [feval_listA, ha])
    · cases h
  · split at h
    · next f hf =>
      split at h
      · next vs hvs => exact .inr ⟨f :: vs, .cons hf (Inox.Joined.vals_list.mp hvs)⟩
      · next hvs => exact .inl (by simp only [feval_listA, hf, hvs])
      · cases h
    · next hf => exact .inl (by simp only [feval_listA, hf])
    · cases h
  · split at h
    · next vs hvs => exact .inr ⟨vs, Inox.Joined.vals_list.mp hvs⟩
    · next hvs => exact .inl hvs
    · cases h
  · split at h
    · next vs hvs => exact .inr ⟨vs, Inox.Joined.vals_list.mp hvs⟩
    · next hvs => exact .inl hvs
    · cases h
  · split at h
    · next vs hvs => exact .inr ⟨vs, Inox.Joined.vals_list.mp hvs⟩
    · next hvs => exact .inl hvs
    · cases h

/-- An operation gets stuck where its operands do. -/
theorem stuck_of_args {t : Expr} {es : List Expr} (ht : opArgs t = some es) {n : Int} {env : Env}
    (h : feval_list noGraph O P n env es = .Stuck) : feval noGraph O P n env t = .Stuck := by
  unfold opArgs at ht
  split at ht
  all_goals try (cases ht; done)
  all_goals cases ht
  all_goals rw [fevalA]
  all_goals try simp only [h]
  · next a b =>
    cases ha : feval noGraph O P n env a <;> cases hb : feval noGraph O P n env b <;>
      simp_all [feval_listA]
  · next a b =>
    cases ha : feval noGraph O P n env a <;> cases hb : feval noGraph O P n env b <;>
      simp_all [feval_listA]
  · next a b =>
    cases ha : feval noGraph O P n env a <;> cases hb : feval noGraph O P n env b <;>
      simp_all [feval_listA]
  · rw [feval_listA] at h
    repeat' split at h
    all_goals simp_all

/-- Where the operands get stuck, the arguments of the lambda get stuck or all have values. -/
theorem args_stuck {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {nc : Id → Bool} (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {ids B : List Id} {n : Int} {env : Env} (hB : BoundIn B env) :
    ∀ {zs : List (Expr × Expr)}, inOrder cs nc B ids zs = true →
      feval_list noGraph O P n env (zs.map Prod.fst) = .Stuck →
      feval_list noGraph O P n env (paramArgs ids zs) = .Stuck ∨
        ∃ vs, EvalsTo O P n env (paramArgs ids zs) vs
  | [], _, h => by simp [feval_listA] at h
  | z :: zs, ho, h => by
    simp only [inOrder, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at ho
    obtain ⟨hz, ho⟩ := ho
    rw [List.map_cons, feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · cases h
      · next hs =>
        rcases args_stuck hP hnc hB ho hs with ih | ⟨vs, ih⟩
        · refine .inl ?_
          simp only [paramArgs, List.filterMap_cons] at ih ⊢
          split
          · exact ih
          · next e he =>
            split at he
            · cases he; simp only [feval_listA, hv, ih]
            · cases he
        · refine .inr ?_
          simp only [paramArgs, List.filterMap_cons] at ih ⊢
          split
          · exact ⟨vs, ih⟩
          · next e he =>
            split at he
            · cases he; exact ⟨v :: vs, .cons hv ih⟩
            · cases he
      · cases h
    · next hv =>
      by_cases hp : isParam ids z.2 = true
      · refine .inl ?_
        simp only [paramArgs, List.filterMap_cons, hp, ite_true, feval_listA, hv]
      · rcases hz with (hz | hz) | hz
        · exact absurd hz hp
        · refine .inr ⟨[], ?_⟩
          have : paramArgs ids (z :: zs) = [] := by
            simp only [paramArgs, List.filterMap_eq_nil_iff, List.mem_cons]
            rintro w (rfl | hw)
            · simp [hp]
            · simp [hz w hw]
          rw [this]; exact .nil
        · exact absurd hv (noStuck_never hP (fun _ _ h => by simp [lookup_fun] at h) hnc 100 B z.1 n env hz hB)
    · cases h

/-- Where the operands get stuck and the arguments of the lambda have the values `avs`, those of the
body of the lambda get stuck. -/
theorem body_stuck (hO : O.Sound) {n : Int} {ids : List Id} {as : List Expr} {avs : List Value}
    {bs : List Binding} (hl : as.length = ids.length) (hb : bind_all ids avs = .Ok bs)
    {tys : List TypeBinding} {vars : List Binding} (ha : EvalsTo O P n (.Env tys vars) as avs) :
    ∀ {zs : List (Expr × Expr)}, (∀ z ∈ zs, operandB (ids.zip as) z.1 z.2 = true) →
      feval_list noGraph O P n (.Env tys vars) (zs.map Prod.fst) = .Stuck →
      feval_list noGraph O P n (.Env tys (append_env bs vars)) (zs.map Prod.snd) = .Stuck
  | [], _, h => by simp [feval_listA] at h
  | z :: zs, hop, h => by
    have hz := hop z List.mem_cons_self
    rw [List.map_cons, feval_listA] at h
    rw [List.map_cons, feval_listA]
    split at h
    · next v hv =>
      rw [(Inox.Joined.operandB_eval hO (Int.le_refl n) hl hb ha hz v).2 hv]
      split at h
      · cases h
      · next hs =>
        simp only [body_stuck hO hl hb ha (fun z hm => hop z (List.mem_cons_of_mem _ hm)) hs]
      · cases h
    · next hv =>
      have : feval noGraph O P n (.Env tys (append_env bs vars)) z.2 = .Stuck := by
        unfold operandB at hz
        rcases Bool.or_eq_true_iff.mp hz with hz | hz
        · split at hz
          · next x hx =>
            obtain ⟨a, hxa, he⟩ := Option.any_eq_true _ _ |>.mp hz
            cases exprEq_eq _ _ _ he
            obtain ⟨w, hw, hwa⟩ := Inox.Joined.bind_all_at (vars := vars) hb ha hxa
            rw [hwa] at hv; cases hv
          · cases hz
        · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hz
          obtain ⟨he, hall⟩ := hz
          have he := exprEq_eq _ _ _ he
          have hag : Agree z.1 vars (append_env bs vars) :=
            Inox.Joined.agree_out hb (fun y hy => by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
              exact hall (ids[i], as[i]'(by omega)) (by
                rw [← List.getElem_zip (h := by simp; omega)]
                exact List.getElem_mem _)) vars
          rw [← he, ← feval_local hag]; exact hv
      rw [this]
    · cases h

/-- **Where the operation gets stuck, so does the application of the lambda.** -/
theorem beta_stuck (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {nc : Id → Bool} (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {B : List Id} {t t' : Expr} (h : betaB t t' = true) (hs : stuckB cs nc B t t' = true) {n : Int}
    {env : Env} (hB : BoundIn B env) (ht : feval noGraph O P n env t = .Stuck) :
    ∃ m, feval noGraph O P m env t' = .Stuck := by
  obtain ⟨ps, b, as, es, es', rfl, h1, h2, h3, hl, hnd, hal, hop, has⟩ := Inox.Joined.betaB_inv h
  simp only [stuckB, h1, h2, Bool.and_eq_true] at hs
  obtain ⟨ho, has'⟩ := hs
  have hasE : as = paramArgs (param_ids ps) (es.zip es') := by
    have := exprEq_eq _ _ _ has'
    injection this
  cases env with
  | Env tys vars =>
  let N := max n 0
  have ht := stuck_up hO ht (show n ≤ N by omega)
  -- the application runs the body of the lambda
  have run : ∀ {avs bs}, EvalsTo O P N (.Env tys vars) as avs → bind_all (param_ids ps) avs = .Ok bs →
      feval noGraph O P N (.Env tys (append_env bs vars)) b = .Stuck →
      feval noGraph O P (N + 1) (.Env tys vars) (.Application (.Lambda ps b) as) = .Stuck := by
    intro avs bs havs hbs hb
    rw [fevalA]
    simp only [fevalA, Inox.Joined.vals_list.mpr
      (Inox.Joined.vals_mono hO (show N ≤ N + 1 by omega) havs)]
    rw [fapply_capture asmC_local, fapplyA, dite_eq_right (by omega)]
    simp only [hbs, Int.add_sub_cancel]
    exact hb
  have bind : ∀ {avs}, EvalsTo O P N (.Env tys vars) as avs →
      ∃ bs, bind_all (param_ids ps) avs = .Ok bs := fun havs =>
    Inox.Joined.bind_all_ex (by rw [← hal]; exact List.Forall₂.length_eq havs)
  rcases opArgs_stuck h1 ht with hst | ⟨vs, hvs⟩
  · have hfst : (es.zip es').map Prod.fst = es := List.map_fst_zip (by omega)
    have hsnd : (es.zip es').map Prod.snd = es' := List.map_snd_zip (by omega)
    have hst' : feval_list noGraph O P N (.Env tys vars) ((es.zip es').map Prod.fst) = .Stuck := by
      rw [hfst]; exact hst
    rcases args_stuck hP hnc hB ho hst' with hq | ⟨avs, havs⟩
    · rw [← hasE] at hq
      exact ⟨N, by rw [fevalA]; simp only [fevalA, hq]⟩
    · rw [← hasE] at havs
      obtain ⟨bs, hbs⟩ := bind havs
      refine ⟨N + 1, run havs hbs (stuck_of_args h2 ?_)⟩
      have := body_stuck hO hal hbs havs hop hst'
      rwa [hsnd] at this
  · obtain ⟨avs, havs⟩ : ∃ avs, EvalsTo O P N (.Env tys vars) as avs := by
      clear hop hal h hasE has' run bind
      induction as with
      | nil => exact ⟨[], .nil⟩
      | cons a as ih =>
        obtain ⟨avs, ih⟩ := ih fun a ha => has a (by simp [ha])
        obtain ⟨i, hi, hia⟩ := List.getElem_of_mem (has a (by simp))
        have := List.forall₂_iff_get.mp hvs
        exact ⟨_, .cons (by simpa [hia] using this.2 i hi (this.1 ▸ hi)) ih⟩
    obtain ⟨bs, hbs⟩ := bind havs
    refine ⟨N + 1, run havs hbs ?_⟩
    have hvs' : EvalsTo O P N (.Env tys (append_env bs vars)) es' vs :=
      Inox.Joined.vals_zip hl
        (fun p hp v => (Inox.Joined.operandB_eval hO (Int.le_refl N) hal hbs havs (hop p hp) v).2) hvs
    rw [← Inox.Joined.withArgs_eval h1 h3 hvs hvs', ht]

end

/-! ## In the body of a quantifier -/

/-- The operation `e` as the application of a lambda that the fact `Fs` gives, where the variables `B`
have values. -/
def opStep (cs : List Constructor) (nc : Id → Bool) (Fs : List Fact) (B : List Id) (e : Expr) :
    Option Expr :=
  match refinedBy Fs e with
  | some e' => if betaB e e' && stuckB cs nc B e e' then some e' else none
  | none => none

/-- `opStep` at the position `q` of `e`, through the arguments of applications of function values.
These need the same values, and not only ones that are equal up to closures as `rewriteX` keeps,
since a function value may tell these apart. -/
def opInArgs (cs : List Constructor) (nc : Id → Bool) (Fs : List Fact) (B : List Id) :
    List Nat → Expr → Option Expr
  | (i + 2) :: q, .Application a es => (atIdx (opInArgs cs nc Fs B q) i es).map (.Application a)
  | [], e => opStep cs nc Fs B e
  | _, _ => none

/-- `b` with `t'` in the place of `t` at the position `p`, where the variables `B` have values and
`t'` is an application of a lambda that is the operation `t`. The end of the position may go through
the arguments of applications (`opInArgs`). -/
def opAt (cs : List Constructor) (nc : Id → Bool) (fe : Bool) (t t' : Expr) : List Id → List Nat → Expr → Option Expr
  | B, 2 :: p, .Let x v b => (opAt cs nc fe t t' (x :: B) p b).map (.Let x v)
  | B, p, b => (List.range (p.length + 1)).findSome? fun k =>
      rewriteX (fun _ _ => []) fe (fun c _ => nc c) (fun _ Fs B _ e => opInArgs cs nc Fs B (p.drop k) e)
        true [.refines t t'] B [] (p.take k) b

/-- `operation`: a quantifier whose body has an operation as the application of a lambda, where the
step gives that of the other quantifier. -/
def opCheck (cs : List Constructor) (ss : List ADTSort) (fe : Bool) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall _ b' => noEq ss && (opsIn 1000 b').any fun (p, u') =>
      match (opsIn 1000 b).lookup p with
      | some u => betaB u u' && (opAt cs (noInvCtor cs ss) fe u u' (param_ids ps) p b).any fun b1 =>
          exprEq 1000 (.Forall ps b1) t'
      | none => false
  | _, _ => false

/-- `e` after the step `s`, where it is an `operation` of a quantifier at the position `p`. -/
def stepO (cs : List Constructor) (ss : List ADTSort) (fe : Bool) (s : Step) (p : List Nat)
    (e : Expr) : Option Expr :=
  if s.rule == "operation" then
    rewriteT (fun _ _ => []) (fun _ t => if opCheck cs ss fe t s.result then some s.result else none)
      (fun _ _ _ => none) (fun _ _ _ _ => none) [] p e
  else none

section
variable {O : Oracle} {P : Program}

/-- `b'` has values related to those of `b`, with some fuel. -/
def Up (O : Oracle) (P : Program) (b b' : Expr) : Prop :=
  ∀ n env v, feval noGraph O P n env b = .Ok v →
    ∃ m v', feval noGraph O P m env b' = .Ok v' ∧ Ext O P true v v'

theorem up_truth (hO : O.Sound) {Fs : List Fact} {b b' : Expr} (h : Up O P b b') :
    RefinesT O P Fs b b' := by
  intro n env r _ ht
  obtain ⟨v, hv, hvt⟩ := ftruth_vt ht
  obtain ⟨m, v', hv', hx⟩ := h n env v hv
  exact vt_ftruth hO hv' (ext_vt hx hvt)

/-- The step of the fact gives the same value with the same fuel, and gets stuck where the operation
does. -/
theorem opStep_ok (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {nc : Id → Bool}
    (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {Fs : List Fact} {B : List Id} {e e' : Expr} (h : opStep cs nc Fs B e = some e') {k : Int} {env : Env} :
    ((∀ f ∈ Fs, f.Holds O P k env) → ∀ {v}, feval noGraph O P k env e = .Ok v →
      feval noGraph O P k env e' = .Ok v) ∧
    (BoundIn B env → feval noGraph O P k env e = .Stuck → ∃ m, feval noGraph O P m env e' = .Stuck) := by
  unfold opStep at h
  split at h
  · next a' ha =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      refine ⟨fun hF v hv => ?_, fun hB hv => beta_stuck hO hP hnc hc.1 hc.2 hB hv⟩
      obtain ⟨f, hf, hfa⟩ := List.exists_of_findSome?_eq_some ha
      split at hfa
      · next c c' =>
        split at hfa
        · next hce =>
          cases hfa
          cases exprEq_eq _ _ _ hce
          exact (hF _ hf).2 k v (Int.le_refl k) hv
        · cases hfa
      · cases hfa
    · cases h
  · cases h

/-- `opStep_ok` through the arguments of applications. -/
theorem opInArgs_ok (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {nc : Id → Bool}
    (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} :
    ∀ (q : List Nat) (e e' : Expr), opInArgs cs nc Fs B q e = some e' →
      (∀ {k : Int} {env : Env}, (∀ f ∈ Fs, f.Holds O P k env) → ∀ {v},
        feval noGraph O P k env e = .Ok v → feval noGraph O P k env e' = .Ok v) ∧
      StuckG (O := O) (P := P) Fs B G e e' := by
  intro q
  induction q with
  | nil =>
    intro e e' h
    have h : opStep cs nc Fs B e = some e' := by cases e <;> exact h
    exact ⟨fun hF => (opStep_ok hO hP hnc h).1 hF, fun k env _ hB _ => (opStep_ok hO hP hnc h).2 hB⟩
  | cons n q ih =>
    intro e e' h
    unfold opInArgs at h
    split at h
    case h_2 => contradiction
    case h_3 => cases h
    rename_i i q' a es heq
    cases heq
    obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, t', post, hd, ht, rfl⟩ := atIdx_some hes
    obtain ⟨hv', hs'⟩ := ih _ _ ht
    have hes : es = es.take i ++ t :: post := by rw [← hd, List.take_append_drop]
    have hval : ∀ {k : Int} {env : Env}, (∀ f ∈ Fs, f.Holds O P k env) → ∀ {vs},
        feval_list noGraph O P k env es = .Ok vs →
          feval_list noGraph O P k env (es.take i ++ t' :: post) = .Ok vs := by
      intro k env hF vs hvs
      rw [hes] at hvs
      refine Inox.Joined.vals_list.mpr ?_
      have hvs := Inox.Joined.vals_list.mp hvs
      have gen : ∀ {pre : List Expr} {vs}, EvalsTo O P k env (pre ++ t :: post) vs →
          EvalsTo O P k env (pre ++ t' :: post) vs := by
        intro pre
        induction pre with
        | nil =>
          intro vs h
          cases h with
          | cons h1 h2 => exact .cons (hv' hF h1) h2
        | cons x pre ih =>
          intro vs h
          cases h with
          | cons h1 h2 => exact .cons h1 (ih h2)
      exact gen hvs
    constructor
    · intro k env hF v hv
      rw [fevalA] at hv ⊢
      split at hv
      · next f hf =>
        split at hv
        · next vs hvs =>
          rw [hval hF hvs]
          exact hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · intro k env hF hB hG hv
      rw [fevalA] at hv
      split at hv
      · next f hf =>
        split at hv
        · next vs hvs => exact ⟨k, by rw [fevalA, hf, hval hF hvs]; exact hv⟩
        · next hvs =>
          obtain ⟨m, hm, hm'⟩ := list_stuck_at hO
            (fun k env v hF _ hv => ⟨v, hv' hF hv, .refl v⟩) hs' hF hB hG i es post hd hvs
          exact ⟨m, by rw [fevalA, (feval_mono_all hO hm _ _).ok hf, hm']⟩
        · cases hv
      · next hf => exact ⟨k, by rw [fevalA, hf]⟩
      · cases hv

theorem opAt_sound (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft)
    (hEq : ∀ c, sort_equality P c = none) {fe : Bool}
    (hfe : fe = false → funEq P = false) {nc : Id → Bool}
    (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {t t' : Expr} (ht : betaB t t' = true) :
    ∀ (B : List Id) (p : List Nat) (b b' : Expr), opAt cs nc fe t t' B p b = some b' →
      Up O P b b' ∧ StuckG (O := O) (P := P) [] B [] b b' := by
  intro B p b
  induction B, p, b using opAt.induct with
  | case1 B p x v b ih =>
    intro b' hb
    rw [opAt] at hb
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨ih1, ih2⟩ := ih b1 hb1
    constructor
    · intro n env w hw
      rw [fevalA] at hw
      split at hw
      · next vv hvv =>
        obtain ⟨m, w', hm, hx⟩ := ih1 _ _ _ hw
        refine ⟨max n m, w', ?_, hx⟩
        rw [fevalA, (feval_mono_all hO (show n ≤ max n m by omega) _ _).ok hvv]
        exact (feval_mono_all hO (show m ≤ max n m by omega) _ _).ok hm
      · cases hw
      · cases hw
    · intro n env _ hB _ hw
      rw [fevalA] at hw
      split at hw
      · next vv hvv =>
        obtain ⟨m, hm⟩ := ih2 _ _ (by simp) (boundIn_bind hB x vv) (fun _ _ h => by simp at h) hw
        refine ⟨max n m, ?_⟩
        rw [fevalA, (feval_mono_all hO (show n ≤ max n m by omega) _ _).ok hvv]
        exact stuck_up hO hm (by omega)
      · next hvv => exact ⟨n, by rw [fevalA, hvv]⟩
      · cases hw
  | case2 B p b hne =>
    intro b' hb
    rw [opAt.eq_2 _ _ _ _ _ _ _ _ hne] at hb
    obtain ⟨k, -, hb⟩ := List.exists_of_findSome?_eq_some hb
    obtain ⟨h1, h2⟩ := rewriteX_refines hO (fun _ _ => bodyFacts_nil) hfe (fun c _ h => ⟨.inl hEq, hnc c h⟩) (r := _) (by
      intro sp Fs B G e e' he
      obtain ⟨hv, hs⟩ := opInArgs_ok hO hP hnc (G := G) _ _ _ he
      exact ⟨fun k env v hF _ h => ⟨v, hv hF h, .refl v⟩, fun _ => hs⟩) true _ B [] _ b b' hb
    -- the fact holds with enough fuel
    have fact : ∀ (n : Int) (env : Env), ∃ N, n ≤ N ∧
        ∀ f ∈ [Fact.refines t t'], f.Holds O P N env := by
      intro n env
      have key : ∀ N, (∀ k w, N ≤ k → feval noGraph O P k env t = .Ok w →
          feval noGraph O P k env t' = .Ok w) → ∀ f ∈ [Fact.refines t t'], f.Holds O P N env := by
        intro N hf f hm
        cases List.mem_singleton.mp hm
        exact ⟨fun m env' e w hle => (feval_mono_all hO hle e env').ok, fun k w => hf k w⟩
      by_cases hk : ∃ k w, feval noGraph O P k env t = .Ok w
      · obtain ⟨k, w, hw⟩ := hk
        obtain ⟨m, hm⟩ := Inox.Joined.beta_up hO ht hw
        refine ⟨max n (max k m), by omega, key _ fun j w' hj hw' => ?_⟩
        rw [(feval_mono_all hO (show k ≤ j by omega) _ _).ok hw] at hw'
        cases hw'
        exact (feval_mono_all hO (show m ≤ j by omega) _ _).ok hm
      · exact ⟨n, Int.le_refl n, key n fun k w _ hw => absurd ⟨k, w, hw⟩ hk⟩
    constructor
    · intro n env v hv
      obtain ⟨N, hN, hF⟩ := fact n env
      exact ⟨N, h1 N env v hF (fun _ _ h => by simp at h) ((feval_mono_all hO hN _ _).ok hv)⟩
    · intro n env _ hB hG hv
      obtain ⟨N, hN, hF⟩ := fact n env
      exact h2 rfl N env hF hB (fun _ _ h => by simp at h) (stuck_up hO hv hN)

/-- **A quantifier with an operation of its body as an application of a lambda holds or fails where
it did.** -/
theorem opCheck_refines {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound)
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    {Fs : List Fact} {t t' : Expr} (h : opCheck cs ss fe t t' = true) : RefinesT O P Fs t t' := by
  unfold opCheck at h
  split at h
  · next ps b _ b' =>
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hne, ⟨p, u'⟩, -, h⟩ := h
    split at h
    · next u _ =>
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨hB, b1, hb1, he⟩ := h
      rw [← exprEq_eq _ _ _ he]
      obtain ⟨h1, h2⟩ := opAt_sound hO hP (fun c => (hP ▸ sort_equality_none (fs := fns) (is := is) (eqm := eqm) hne c :
        sort_equality P c = none)) hfe (fun c hc tps => construct_noinv' hO hP hc) hB _ _ _ _ hb1
      exact refinesT_Forall hO bodyFacts_nil (up_truth hO h1) h2
    · cases h
  · cases h

theorem stepO_refines {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound)
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    {Fs : List Fact} {s : Step} {p : List Nat} {e e1 : Expr}
    (h : stepO cs ss fe s p e = some e1) : RefinesT O P Fs e e1 := by
  unfold stepO at h
  split at h
  · have := rewriteT_refines (O := O) (P := P) hO (fun _ _ => bodyFacts_nil) (fun Fs t t' ht => by
      split at ht
      · next hc => cases ht; exact opCheck_refines hO hP hfe hc
      · cases ht) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) [] p e e1 h
    exact fun n env r _ ht => this n env r (fun _ h => by simp at h) ht
  · cases h

end

end Inox.Steps.OpLams
