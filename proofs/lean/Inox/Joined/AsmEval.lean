/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmTruth
public import Inox.Joined.StuckBody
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
# Evaluation where no recursion reaches an assumption

`AsmRanks` gives the functions of a program ranks: the parts `Q k` of the expressions of the rank `k` call functions
of ranks up to `k`, and in the bodies of their lambdas and in what they assume only ones of lower ranks. Then what an
expression evaluates to with any consistent answers, it evaluates to, up to `funRel`, where only the
assumptions that are determined to hold do (`eval_ranked`), and what it assumes is determined (`asm_ranked`): by
induction on the rank, and then on the fuel. In programs of partial functions, whose sorts have no equality of their own, where
it is stuck, it is stuck there too: what is assumed may quantify over expressions that are stuck.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst

/-- The calls of the function `g` keep the typed relation, whatever the answers: they ask for no assumption. -/
def SilentCall (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (g : Id) : Prop :=
  ∀ {X : List Ty → Ty → Value → Value → Prop} {tps Ts : List Ty} {U : Ty}, findInst GT g tps = some (Ts, U) →
    ∀ (qs qt : Question → Bool) (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value},
      TRLs P X (erase_all Ts) xs ys → (∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) →
      PFwd P (TRs P X (erase U)) (call (O.withAnswers qs) P true n g tps0 tenv xs)
        (fun m => call (O.withAnswers qt) P true m g tps0 tenv ys)

/-- The calls of the interpretation of the uninterpreted function `f` keep the typed relation, whatever the answers. -/
def SilentInterp (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) : Prop :=
  ∀ {X : List Ty → Ty → Value → Value → Prop} {tps Ts : List Ty} {U : Ty}, findInterp GT f tps = some (Ts, U) →
    ∀ (qs qt : Question → Bool) (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value},
      TRLs P X (erase_all Ts) xs ys → erase_all (O.resolve_all tenv tps0) = tps →
      PFwd P (TRs P X (erase U)) (callInterp (O.withAnswers qs) P true n f tps0 tenv xs)
        (fun m => callInterp (O.withAnswers qt) P true m f tps0 tenv ys)

/-- Both are closures. -/
def bothClo (_ : List Ty) (_ : Ty) (f g : Value) : Prop := IsClo f ∧ IsClo g

/-- The context `Γ` without the refinements of its types. -/
abbrev eraseCtx (Γ : List (Id × Ty)) : List (Id × Ty) := Γ.map fun p => (p.1, erase p.2)

theorem ctxBound_eraseCtx {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} : CtxBound (eraseCtx Γ) vs e ↔ CtxBound Γ vs e := by
  simp only [CtxBound, eraseCtx, ibVarTy_map_erase, Option.isSome_map]

/-- The parts of the expressions of each rank, with the type instances that `Good` takes: they have no
propositions but the assumed ones, whose operands are of a lower rank, as are the bodies of lambdas. The functions that are
called have bodies of no higher rank, unless their evaluation asks for no assumption. -/
structure AsmRanks (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) : Prop where
  gt : ∀ {GT}, Good GT → GTOk P GT
  prop : ∀ k GT σ tys, (Q k GT σ tys).prop = false
  ctor : ∀ {k GT σ tys c g}, (Q k GT σ tys).ctor c = true → ctorInv P c = some g → (Q k GT σ tys).call g = true
  call : ∀ {k GT σ tys g}, Good GT → (Q k GT σ tys).call g = true → SilentCall O P GT g ∨
    ∃ j ≤ k, ∀ q ∈ GT, q.1 = .DefinedFun g → ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ tys, partsOk (Q j GT (tparams.zip q.2.1) tys) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1)) (ids.zip q.2.2.1) body = true
  interp : ∀ {k GT σ tys f}, Good GT → (Q k GT σ tys).call f = true → SilentInterp O P GT f ∨
    ∃ j ≤ k, ∀ q ∈ GT, q.1 = .UninterpretedFun f → ∀ {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
      {body : Expr}, lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
      ∀ tys, partsOk (Q j GT [] tys) (tcE (pCs P) (pSs P) GT []) (ps.zip q.2.2.1) body = true
  lam : ∀ {k GT σ tys Γ ps b}, Good GT → (Q k GT σ tys).lam Γ ps b = true →
    ∃ j < k, partsOk (Q j GT σ tys) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b = true
  /-- what is assumed type checks with some instances, which may be others than those of the code that assumes it, in
  the context without refinements -/
  asm : ∀ {k GT σ tys Γ p}, Good GT → (Q k GT σ tys).asm Γ p = true →
    ∃ GT' j, Good GT' ∧ j < k ∧ OperR P (Q j GT' σ tys) GT' σ tys (eraseCtx Γ) p

section
variable (O : Oracle) (P : Program) (C : Id → Nat)

/-- Evaluation with the fuel `n` of the expressions of the parts `Q`: what it gives with consistent answers, it
gives where only the determined assumptions hold, and with partial functions, where it is stuck, it is stuck there too. -/
def EvalR (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) (n : Int) : Prop :=
  ∀ {GT}, Good GT → ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvs P (funRel O P C) Γ vs1 vs2 → TyAgree σ tys →
    CtxBound Γ vs1 e → CtxBound Γ vs2 e → partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ∀ {qa : Question → Bool}, O.ConsistentC qa →
      PFwd P (TRs P (funRel O P C) (erase T)) (eval (O.withAnswers qa) P true n (.Env tys vs1) e)
        (fun m => eval (O.withAnswers (detAns O)) P true m (.Env tys vs2) e)
end

section
variable {O : Oracle} {P : Program} {C : Id → Nat} {Good : List (Callee × List Ty × List Ty × Ty) → Prop}

/-- Closures of a lambda in related environments are related, if the evaluation of its body keeps the relation. -/
theorem closure_rel (hC : FieldLvls C P) {Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts}
    (hB : ∀ n, EvalR O P C Good Q n) {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    (hU : tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U)
    {tys : List TypeBinding} (hQ : partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b = true)
    (hag : TyAgree σ tys) {vs1 vs2 : List Binding} (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (b1 : CtxBound Γ vs1 (.Lambda ps b)) (b2 : CtxBound Γ vs2 (.Lambda ps b)) :
    TRs P (funRel O P C) (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  refine .sem (hs := id) ((funRel_iff hC).2 ⟨⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩, fun qa hqa xs ys hxy n => ?_⟩) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
  have hlen : (param_ids ps).length = (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).length := by
    simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (hlen.trans (TRLq.length hxy).1.symm)
  obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) hE
    (by rw [erase_all_erase_all]; exact hxy) hbs
  have hb := hB (n - 1) hGT hU hE' hag
    (.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]))
    (.bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])) hQ hqa
  by_cases hn : n ≤ 0
  · constructor
    · intro r hr; rw [apply, dite_eq_left hn] at hr; cases hr
    · intro _ hr; rw [apply, dite_eq_left hn] at hr; cases hr
  rw [apply, dite_eq_right hn, hbs]
  refine ⟨fun r hr => ?_, fun hpp hr => ?_⟩
  · obtain ⟨N, r', hrr, hN⟩ := hb.1 r hr
    refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
    dsimp only
    rw [apply, dite_eq_right (by omega), hbs']
    exact hN _ (by omega)
  · obtain ⟨N, hN⟩ := hb.2 hpp hr
    refine ⟨max (N + 1) 1, fun m hm => ?_⟩
    dsimp only
    rw [apply, dite_eq_right (by omega), hbs']
    exact hN _ (by omega)

/-! ## What is assumed is determined -/

/-- The definition of a question that holds with some consistent answers holds with some. -/
theorem rhs_of_ans (hT : O.Answered) {r : Question} {qa : Question → Bool} (hqa : O.ConsistentC qa) (h : qa r = true) :
    ∃ qa', O.ConsistentC qa' ∧ O.rhsWith qa' r = true := by
  by_cases hn : ∃ qa', O.ConsistentC qa' ∧ O.rhsWith qa' r = true
  · exact hn
  · have := hqa.2 _ _ (det_of_rhs hT (r := r) (β := false) fun qa' h' => by
      simpa using fun h => hn ⟨qa', h', h⟩)
    rw [this] at h; cases h

theorem tenv_capture {X : List Ty → Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : TEnvs P X Γ vs1 vs2) (tys : List TypeBinding) (e : Expr) : TEnvs P X Γ (cvars tys vs1 e) (cvars tys vs2 e) := by
  simp only [cvars_eq]; exact tenv_trim h e

theorem ctxBound_capture {Γ : List (Id × Ty)} {vs : List Binding} {a e : Expr} (h : CtxBound Γ vs e) (hs : SubFree a e)
    (tys : List TypeBinding) : CtxBound Γ (cvars tys vs e) a := fun x hx => by
  rw [cvars_eq, Inox.Canon.lookup_sort_trim (hs x hx)]; exact h x (hs x hx)

/-- The body of a quantifier in what the quantifier captures. -/
theorem ctxBound_body {σ Γ : List (Id × Ty)} {vs : List Binding} {ps : List Param} {b : Expr} {xs : List Value}
    {bs : List Binding} (h : CtxBound Γ vs (.Forall ps b)) (hbs : bind_all (param_ids ps) xs = .Ok bs)
    (tys : List TypeBinding) : CtxBound (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs (.Forall ps b))) b := by
  refine .bind (by simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]) hbs
    fun x hx hxb => ?_
  have hf : occurs_free x (.Forall ps b) = true := by simp [occurs_free, hx, hxb]
  rw [cvars_eq, Inox.Canon.lookup_sort_trim hf]; exact h x hf

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered)
  {Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts} (hB : ∀ n, EvalR O P C Good Q n)
include hO hR hT hB

omit hR hB in
/-- The values that a quantifier ranges over are the same with other consistent answers, and give related environments. -/
theorem quant_ranked {X : List Ty → Ty → Value → Value → Prop} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {ps : List Param} (hq : ∀ T ∈ param_types ps, QuantOk P tys T) {vs1 vs2 : List Binding}
    (hE : TEnvs P X Γ vs1 vs2) {qa qa' : Question → Bool} (hqa : O.ConsistentC qa) (hqa' : O.ConsistentC qa') {b : Expr}
    (xs : List Value) :
    qa (.params_have_types P (.Env tys (cvars tys vs1 (.Forall ps (.BooleanLiteral true)))) xs ps) =
      qa' (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) xs ps) ∧
    (qa' (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) xs ps) = true →
      ∀ bs, bind_all (param_ids ps) xs = .Ok bs →
        TEnvs P X (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs1 (.Forall ps b))) (append_env bs (cvars tys vs2 (.Forall ps b)))) := by
  obtain ⟨⟨β, hd⟩, hv⟩ := params_det hO hT hq (cvars tys vs2 (.Forall ps (.BooleanLiteral true))) xs
  refine ⟨(hqa.2 _ _ (params_same hT hq hd)).trans (hqa'.2 _ _ hd).symm, fun h bs hbs => ?_⟩
  rw [hqa'.2 _ _ hd] at h
  subst h
  have hrel : TRLs P X (erase_all (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) xs xs := by
    rw [erase_all_erase_all, quant_closed hag hq]; exact quant_sole (quant_types hq) (hv hd)
  obtain ⟨bs', hbs', hE'⟩ := tenv_bind (tenv_capture hE tys (.Forall ps b)) hrel hbs
  cases hbs.symm.trans hbs'
  exact hE'

omit hO hR hT in
/-- The value of a Boolean expression with consistent answers is its value in related environments with any. -/
theorem bool_ranked {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {e : Expr} {U : Ty}
    {vs1 vs2 : List Binding} (ht : tcE (pCs P) (pSs P) GT σ Γ e = some U) (hU : erase U = .BooleanType)
    (hq : partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) Γ e = true) (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (hb1 : CtxBound Γ vs1 e) (hb2 : CtxBound Γ vs2 e) {qa qa' : Question → Bool} (hqa : O.ConsistentC qa)
    (hqa' : O.ConsistentC qa') {n : Int} {v : Value} (hv : eval_with O qa P true n (.Env tys vs1) e = .Ok v) :
    (∃ c, v = .BoolV c) ∧ ∃ N, eval_with O qa' P true N (.Env tys vs2) e = .Ok v := by
  rw [eval_with_eq] at hv
  obtain ⟨N, w, hw, hN⟩ := (hB n hGT ht hE hag hb1 hb2 hq hqa).1 v hv
  obtain ⟨rfl, hc⟩ := trq_bool hw hU
  exact ⟨hc, N, by rw [eval_with_eq]; exact detAns_eval hqa' (hN N (Int.le_refl _))⟩

omit hO hR hT hB in
/-- The value of a proposition is the question whether it holds. -/
theorem holds_propV {qa : Question → Bool} {tys : List TypeBinding} {vs : List Binding} {b : Expr} :
    value_holds_with O qa P (.PropV b (capture (.Env tys vs) b)) = qa (propQ P true (.Env tys (cvars tys vs b)) b) := by
  have := valT_prop (O := O) (P := P) (qa := qa) (pos := true) (env := capture (.Env tys vs) b) (p := b)
  simpa only [valT, ite_true, Inox.AsmConverse.capture_env] using this

omit hR hT hB in
/-- Evaluations that end end alike. -/
theorem ends_uniq {qa : Question → Bool} {env : Env} {b : Expr} {n m : Int} {a : Value} {r : Result Value}
    (h1 : eval_with O qa P true n env b = .Ok a) (h2 : eval_with O qa P true m env b = r) (h3 : r ≠ .OutOfFuel) : r = .Ok a := by
  have := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [h2]; exact h3)
  rw [h1, h2] at this
  exact this.symm

/-- Where what a quantifier that holds says of a Boolean body is so, the body ends in related environments with partial functions,
and is true or stuck. -/
theorem body_bool {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {b : Expr} {U : Ty}
    {vs1 vs2 : List Binding} (ht : tcE (pCs P) (pSs P) GT σ Γ b = some U) (hU : erase U = .BooleanType)
    (hq : partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) Γ b = true) (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (hb1 : CtxBound Γ vs1 b) (hb2 : CtxBound Γ vs2 b) {qa qa' : Question → Bool} (hqa : O.ConsistentC qa)
    (hqa' : O.ConsistentC qa') (h : BodyHolds O P qa (.Env tys vs1) b) :
    (progPartial P = true → ∃ n, eval_with O qa' P true n (.Env tys vs2) b ≠ .OutOfFuel) ∧
      ∀ n r, eval_with O qa' P true n (.Env tys vs2) b = .Ok r → r = .BoolV true := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hpp : progPartial P = true
  · obtain ⟨n, hn⟩ := h2 hpp
    cases hr : eval_with O qa P true n (.Env tys vs1) b with
    | OutOfFuel => exact absurd hr hn
    | Ok v =>
      obtain ⟨⟨c, rfl⟩, N, hN⟩ := bool_ranked hB hGT hag ht hU hq hE hb1 hb2 hqa hqa' hr
      refine ⟨fun _ => ⟨N, by rw [hN]; simp⟩, fun m r hr' => ?_⟩
      cases ends_uniq hO hN hr' (by simp)
      have := h3 n _ hr
      simp only [value_holds_with] at this
      rw [this]
    | Stuck =>
      rw [eval_with_eq] at hr
      obtain ⟨N, hN⟩ := (hB n hGT ht hE hag hb1 hb2 hq hqa).2 hpp hr
      have hN := detAns_stuck hO hR hT hqa' (hN N (Int.le_refl _))
      rw [← eval_with_eq] at hN
      refine ⟨fun _ => ⟨N, by rw [hN]; simp⟩, fun m r hr' => ?_⟩
      cases ends_uniq hO hr' hN (by simp)
  · have hpp : progPartial P = false := by simpa using hpp
    obtain ⟨qa1, hqa1, hr⟩ := rhs_of_ans hT hqa (h1 hpp)
    obtain ⟨n, v, hv, hv'⟩ := (rhs_holds_iff (pos := true)).1 hr
    obtain ⟨⟨c, rfl⟩, N, hN⟩ := bool_ranked hB hGT hag ht hU hq hE hb1 hb2 hqa1 hqa' hv
    refine ⟨fun h => absurd h (by simp [hpp]), fun m r hr' => ?_⟩
    cases ends_uniq hO hN hr' (by simp)
    simp only [valT, ite_true, value_holds_with] at hv'
    rw [hv']

/-- What a quantifier that holds says of its body, it says in related environments with other consistent answers, if the body
holds alike. -/
theorem body_ranked {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {b : Expr}
    {vs1 vs2 : List Binding} (hb : OperR P (Q GT σ tys) GT σ tys Γ b) (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (hb1 : CtxBound Γ vs1 b) (hb2 : CtxBound Γ vs2 b) {qa qa' : Question → Bool} (hqa : O.ConsistentC qa)
    (hqa' : O.ConsistentC qa')
    (hp : PropR P (Q GT σ tys) GT σ tys Γ b → qa (propQ P true (.Env tys (cvars tys vs1 b)) b) = true →
      qa' (propQ P true (.Env tys (cvars tys vs2 b)) b) = true)
    (hh : qa (.holds P (.Env tys vs1) b) = true → qa' (.holds P (.Env tys vs2) b) = true)
    (h : BodyHolds O P qa (.Env tys vs1) b) : BodyHolds O P qa' (.Env tys vs2) b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun h => hh (h1 h), ?_⟩
  cases hb with
  | prop hp' =>
    have hv := h3 0 _ (Inox.Truth.eval_with_propForm hp'.form)
    have ev : ∀ n, eval_with O qa' P true n (.Env tys vs2) b = _ := fun n => Inox.Truth.eval_with_propForm hp'.form
    rw [holds_propV] at hv
    refine ⟨fun _ => ⟨0, by rw [ev]; simp⟩, fun n r hr => ?_⟩
    rw [ev] at hr
    cases hr
    rw [holds_propV]; exact hp hp' hv
  | bool ht hU hq _ =>
    have hv := body_bool hO hR hT hB hGT hag ht hU hq hE hb1 hb2 hqa hqa' ⟨h1, h2, h3⟩
    exact ⟨hv.1, fun n r hr => by rw [hv.2 n r hr, value_holds_with]⟩

/-- **An operand of an assumption whose definition holds with some consistent answers is determined to hold**, in
related environments. -/
theorem oper_ranked {GT} (hGT : Good GT) {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) :
    ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ (Γ : List (Id × Ty)) (vs1 vs2 : List Binding),
      OperR P (Q GT σ tys) GT σ tys Γ e → TEnvs P (funRel O P C) Γ vs1 vs2 → CtxBound Γ vs1 e → CtxBound Γ vs2 e → ∀ pos : Bool,
      (∀ {qa : Question → Bool}, O.ConsistentC qa → O.rhsWith qa (asksHolds P pos (.Env tys vs1) e) = true →
        O.DetC SQ (asksHolds P pos (.Env tys vs2) e) true) ∧
      (PropR P (Q GT σ tys) GT σ tys Γ e → ∀ {qa : Question → Bool}, O.ConsistentC qa → qa (propQ P pos (.Env tys vs1) e) = true →
        O.DetC SQ (propQ P pos (.Env tys vs2) e) true)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | s + 1, e, hs => by
    intro Γ vs1 vs2 he hE hb1 hb2 pos
    have ih := fun (a : Expr) (ha : sizeOf a < sizeOf e) => oper_ranked hGT hag s a (by omega)
    -- propositions
    have hprop : PropR P (Q GT σ tys) GT σ tys Γ e → ∀ {ws1 ws2 : List Binding}, TEnvs P (funRel O P C) Γ ws1 ws2 → CtxBound Γ ws1 e →
        CtxBound Γ ws2 e → ∀ pos, ∀ {qa : Question → Bool}, O.ConsistentC qa → qa (propQ P pos (.Env tys ws1) e) = true →
          O.DetC SQ (propQ P pos (.Env tys ws2) e) true := by
      intro hp ws1 ws2 hE hb1 hb2 pos qa hqa hh
      obtain ⟨qa1, hqa1, hr⟩ := rhs_of_ans hT hqa hh
      refine det_of_rhs hT fun qa2 hqa2 => prop_rhs hp ?_ ?_ pos hr
      · intro a _ ha ho hsub pos h
        obtain ⟨qa3, hqa3, h⟩ := rhs_of_ans hT hqa1 h
        exact hqa2.2 _ _ ((ih a ha _ _ _ ho (tenv_capture hE tys e) (ctxBound_capture hb1 hsub tys) (ctxBound_capture hb2 hsub tys)
          pos).1 hqa3 h)
      · rintro ps b rfl hq hb xs
        obtain ⟨h0, hv⟩ := quant_ranked hO hT hag hq hE hqa1 hqa2 (b := b) xs
        refine ⟨h0, fun h bs hbs => ?_⟩
        have hE' := hv h bs hbs
        have c1 := ctxBound_body (σ := σ) hb1 hbs tys
        have c2 := ctxBound_body (σ := σ) hb2 hbs tys
        have ih' := ih b (by simp) _ _ _ hb hE' c1 c2
        have hh : ∀ pos, qa1 (asksHolds P pos _ b) = true → qa2 (asksHolds P pos _ b) = true := fun pos h => by
          obtain ⟨qa3, hqa3, h⟩ := rhs_of_ans hT hqa1 h
          exact hqa2.2 _ _ ((ih' pos).1 hqa3 h)
        refine ⟨hh false, body_ranked hO hR hT hB hGT hag hb hE' c1 c2 hqa1 hqa2 (fun hp h => ?_) (hh true)⟩
        exact hqa2.2 _ _ ((ih b (by simp) _ _ _ hb (tenv_capture hE' tys b) (ctxBound_capture c1 (fun _ h => h) tys)
          (ctxBound_capture c2 (fun _ h => h) tys) true).2 hp hqa1 h)
    refine ⟨fun {qa1} hqa1 hr => ?_, fun hp {qa} hqa hh => hprop hp hE hb1 hb2 pos hqa hh⟩
    refine det_of_rhs hT fun qa2 hqa2 => ?_
    obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
    cases he with
    | bool ht hU hq hl =>
      obtain ⟨⟨c, rfl⟩, N, hN⟩ := bool_ranked hB hGT hag ht hU hq hE hb1 hb2 hqa1 hqa2 hv
      exact (rhs_holds_iff pos).2 ⟨N, _, hN, by rw [valT_bool]; exact hh⟩
    | prop hp =>
      rw [Inox.Truth.eval_with_propForm hp.form] at hv
      cases hv
      rw [valT_prop] at hh
      refine (rhs_holds_iff pos).2 ⟨0, _, Inox.Truth.eval_with_propForm hp.form, ?_⟩
      rw [valT_prop]
      simp only [Inox.AsmConverse.capture_env] at hh ⊢
      exact hqa2.2 _ _ (hprop hp (tenv_capture hE tys e) (ctxBound_capture hb1 (fun _ h => h) tys)
        (ctxBound_capture hb2 (fun _ h => h) tys) pos hqa1 hh)

omit hO hT hB in
/-- The definition of an assumption is that of its proposition in what it captures. -/
theorem rhs_asm_at {qa : Question → Bool} (hqa : Respecting SQ qa) (pos : Bool) (tys : List TypeBinding)
    (vs : List Binding) (p : Expr) :
    O.rhsWith qa (if pos then .assumption_holds P (capture (.Env tys vs) p) p else .assumption_fails P (capture (.Env tys vs) p) p) =
      O.rhsWith qa (asksHolds P pos (.Env tys (cvars tys vs p)) p) := by
  rw [rhs_asm hR hqa pos, Inox.FMono.capture_idem, Inox.AsmConverse.capture_env]; rfl

/-- **What is assumed is determined**: to hold where it does, and to fail where it does. -/
theorem asm_ranked {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {p : Expr}
    {vs1 vs2 : List Binding} (hp : OperR P (Q GT σ tys) GT σ tys Γ p) (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (hb1 : CtxBound Γ vs1 p) (hb2 : CtxBound Γ vs2 p) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    (qa (.assumption_holds P (capture (.Env tys vs1) p) p) = true →
      O.DetC SQ (.assumption_holds P (capture (.Env tys vs2) p) p) true) ∧
    (qa (.assumption_fails P (capture (.Env tys vs1) p) p) = true →
      O.DetC SQ (.assumption_fails P (capture (.Env tys vs2) p) p) true) := by
  have hsf : SubFree p p := fun _ h => h
  have cap := tenv_capture hE tys p
  have d1 := ctxBound_capture hb1 hsf tys
  have d2 := ctxBound_capture hb2 hsf tys
  have key : ∀ pos : Bool, qa (if pos then .assumption_holds P (capture (.Env tys vs1) p) p
      else .assumption_fails P (capture (.Env tys vs1) p) p) = true →
      O.DetC SQ (if pos then .assumption_holds P (capture (.Env tys vs2) p) p
        else .assumption_fails P (capture (.Env tys vs2) p) p) true := fun pos h => by
    obtain ⟨qa1, hqa1, hr⟩ := rhs_of_ans hT hqa h
    rw [rhs_asm_at hR hqa1.1] at hr
    refine det_of_rhs hT fun qa2 hqa2 => ?_
    rw [rhs_asm_at hR hqa2.1]
    exact rhs_of_detC ((oper_ranked hO hR hT hB hGT hag _ p (Nat.lt_succ_self _) _ _ _ hp cap d1 d2 pos).1 hqa1 hr) hqa2
  exact ⟨key true, key false⟩
end

/-! ## The induction -/

variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hEq : progPartial P = true → ∀ c, sort_equality P c = none)
  (hC : FieldLvls C P)
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts} (hQ : AsmRanks O P Good Q)
include hO hR hT hEq hC hQ

omit hO hR hT hEq hC hQ in
theorem bothClo_symm {Ws : Oracle → Prop} : SymmAt Ws P (some (soleLeaf bothClo)) := fun L h => by
  cases h
  refine ⟨fun Ts U a b c hab _ hbc => ?_, fun _ _ _ _ _ h => ⟨h.2, h.1⟩⟩
  cases hab with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(soleLeaf bothClo).syn›).elim
  | perm hF | permK hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (soleLeaf bothClo)) _›.out _ rfl).1).elim
  | sem h _ _ => exact .sem (hs := id) ⟨hbc.2, h.1⟩ hbc.2 h.1

/-- The step: evaluation with the fuel `n` at the rank `k`, given evaluation at the lower ranks, and with less fuel
at this one. -/
theorem eval_ranked_step {k : Nat} {n : Int} (hlow : ∀ j < k, ∀ n, EvalR O P C Good (Q j) n)
    (hpred : 0 < n → ∀ j ≤ k, EvalR O P C Good (Q j) (n - 1)) : EvalR O P C Good (Q k) n := by
  intro GT hGT σ Γ e T tys vs1 vs2 hok hE hag hb1 hb2 hq qa hqa
  have hG := hQ.gt hGT
  have hM := callMono_of_sound (P := P) hO
  have hS : StepOk (fun _ => False) (O.withAnswers qa) O (O.withAnswers (detAns O)) P (some (soleLeaf (funRel O P C))) n GT σ
      (Q k GT σ tys) (fun tys' _ _ _ => tys' = tys) := {
    app := fun hfg hxy _ _ => (funRel_app hC hfg hqa hxy n).1
    call := fun {g _ _ _} hg hf tps0 tenv _ _ hxy hx hy hag' _ => by
      rcases hQ.call hGT hg with h | ⟨j, hj, h⟩
      · exact (h hf _ _ n tps0 tenv hxy hag').1
      · exact tr_call_body hG.fns tps0 tenv (fun hn q hq hqg _ _ _ _ _ _ _ hl _ _ hok hE hag hB _ =>
          (hpred hn j hj hGT hok hE hag (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqg hl _) hqa).1) hf hxy hx hy hag'
    interp := fun {f _ _ _} hg hf tps0 tenv _ _ hxy hx hy htps => by
      rcases hQ.interp hGT hg with h | ⟨j, hj, h⟩
      · exact (h hf _ _ n tps0 tenv hxy htps).1
      · exact tr_interp_body hG (fun hn q hq hqf _ _ _ _ _ _ hl _ _ hok hE hB _ =>
          (hpred hn j hj hGT hok hE tyAgree_nil (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqf hl _) hqa).1) hf tps0 tenv hxy hx hy
          htps rfl
    ctor := hQ.ctor
    lam := fun hl hw hU hE _ _ hag _ hB => by
      obtain ⟨_, _, rfl, -⟩ := hw
      obtain ⟨j, hj, h⟩ := hQ.lam hGT hl
      exact closure_rel hC (hlow j hj) hGT hU h hag hE (hB.out _ rfl).1 (hB.out _ rfl).2
    prop := fun h => by rw [hQ.prop] at h; cases h
    keeps := fun _ h => by cases h; exact soleLeaf_keeps
    asks := fun _ _ _ _ _ _ _ _ _ => soleLeaf_asks
    near := ⟨⟨qa, rfl⟩, ⟨detAns O, rfl⟩⟩
    asm := fun hp _ hE _ _ hag _ hB hI h => by
      subst hI
      obtain ⟨GT', j, hg, hj, hp⟩ := hQ.asm hGT hp
      exact detAns_iff.2 ((asm_ranked hO hR hT (hlow j hj) hg hag hp hE.erased
        (ctxBound_eraseCtx.2 (hB.out _ rfl).1) (ctxBound_eraseCtx.2 (hB.out _ rfl).2) hqa).1 h)
    icons := fun _ _ _ _ h => h }
  refine ⟨tr_step_s hO.toSoundRest hM hS (eqResp_all hO.toSoundRest hM n) ⟨GT, hG, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys
    vs1 vs2 hok hE soleLeaf_env soleLeaf_env hag soleLeaf_tys ⟨fun _ _ => ⟨hb1, hb2⟩⟩ hq rfl, fun hpp => ?_⟩
  refine stuck_step_s (l' := some (soleLeaf bothClo)) hO hM (hEq hpp) hS ?_ (eqResp_all hO.toSoundRest hM)
    ⟨GT, hG, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE soleLeaf_env soleLeaf_env hag soleLeaf_tys
    ⟨fun _ _ => ⟨hb1, hb2⟩⟩ hq rfl
  exact {
    app := fun hfg hxy _ _ => (funRel_app hC hfg hqa hxy n).2 hpp
    call := fun {g _ _ _} hg hf tps0 tenv _ _ hxy hx hy hag' _ => by
      rcases hQ.call hGT hg with h | ⟨j, hj, h⟩
      · exact (h hf _ _ n tps0 tenv hxy hag').2 hpp
      · exact stk_call_body hG.fns tps0 tenv (fun hn q hq hqg _ _ _ _ _ _ _ hl _ _ hok hE hag hB _ =>
          (hpred hn j hj hGT hok hE hag (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqg hl _) hqa).2 hpp) hf hxy hx hy hag'
    interp := fun {f _ _ _} hg hf tps0 tenv _ _ hxy hx hy htps => by
      rcases hQ.interp hGT hg with h | ⟨j, hj, h⟩
      · exact (h hf _ _ n tps0 tenv hxy htps).2 hpp
      · exact stk_interp_body hG (fun hn q hq hqf _ _ _ _ _ _ hl _ _ hok hE hB _ =>
          (hpred hn j hj hGT hok hE tyAgree_nil (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqf hl _) hqa).2 hpp) hf tps0 tenv hxy hx hy
          htps rfl
    fails := fun {Γ p tys' vs1 vs2} hp _ hE _ _ hag _ hB hI _ h => by
      subst hI
      obtain ⟨GT', j, hg, hj, hp⟩ := hQ.asm hGT hp
      have hd := (asm_ranked hO hR hT (hlow j hj) hg hag hp hE.erased
        (ctxBound_eraseCtx.2 (hB.out _ rfl).1) (ctxBound_eraseCtx.2 (hB.out _ rfl).2) hqa).2 h
      refine ⟨Bool.eq_false_iff.2 fun h => ?_, detAns_iff.2 hd⟩
      cases Oracle.DetC.classFun sq_equivalence hT.rhs_sq (dual_det hO hR hT rfl hd) (sq_equivalence.refl _) (detAns_iff.1 h)
    flip := fun h => ⟨trq_symm_of (trs_mono (G := fun _ => True) partTys_all (fun _ _ _ _ _ h => ((funRel_iff hC).1 h).1) trivial h.1)
      bothClo_symm, soleLeaf_asks, soleLeaf_asks⟩
    tys' := soleLeaf_tys }

/-- **Evaluation where no recursion reaches an assumption**: what an expression of the parts of some rank evaluates
to with consistent answers, it evaluates to in related environments, up to `funRel`, where only the
assumptions that are determined to hold do. -/
theorem eval_ranked (k : Nat) : ∀ n, EvalR O P C Good (Q k) n := by
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have : ∀ (m : Nat) (n : Int), n.toNat ≤ m → EvalR O P C Good (Q k) n := by
      intro m
      induction m with
      | zero => exact fun n hn => eval_ranked_step hO hR hT hEq hC hQ ihk fun h => absurd hn (by omega)
      | succ m ihm =>
        exact fun n hn => eval_ranked_step hO hR hT hEq hC hQ ihk fun h j hj =>
          (Nat.lt_or_eq_of_le hj).elim (fun h => ihk j h _) (fun h => h ▸ ihm (n - 1) (by omega))
    exact fun n => this _ n (Nat.le_refl _)
end

end Inox.Joined
