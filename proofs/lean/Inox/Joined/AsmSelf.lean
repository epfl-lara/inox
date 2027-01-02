/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmEval
public import Inox.Joined.PureClo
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
# Assumptions hold alike where no recursion reaches one

The values that the semantics admits are related to themselves by `funRel` (`self_rel`), where the parts of the bodies
of admitted closures have ranks (`AsmPlan`). So what they evaluate to with some consistent answers is what they
evaluate to with all others, and an operand of an assumption that holds with some of them is determined to
hold (`oper_self`). From this, what is assumed holds alike of function values that any leaf relation relates:
`asmsAlike_of_plan`, by induction on determination.
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst Inox.Classes

/-- `AsmRanks` for the parts of what a program assumes, and of the closures that the semantics admits. -/
structure AsmPlan (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) : Prop
    extends AsmRanks O P Good Q where
  clo : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}, GTOk P GT → tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA (.admitted O P) P Γ vs → TyAgree σ tys →
    CloAsk (.admitted O P) (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs)) →
    ∃ GT' k, Good GT' ∧ tcE (pCs P) (pSs P) GT' σ (paramCtx σ ps ++ Γ) b = some U ∧
      partsOk (Q k GT' σ tys) (tcE (pCs P) (pSs P) GT' σ) (paramCtx σ ps ++ Γ) b = true
  asms : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    {p : Expr}, GTOk P GT → TyAgree σ tys → assumedAt GT σ Γ p = true → AsmFrom P tys p →
    eqVarsE (pCs P) (pSs P) Γ p = false → CtxBound Γ vs p → CtxVA (.admitted O P) P Γ vs →
    ∃ GT' k, Good GT' ∧ OperR P (Q k GT' σ tys) GT' σ tys (eraseCtx Γ) p

section
variable {O : Oracle} {P : Program} {C : Id → Nat} {Good : List (Callee × List Ty × List Ty × Ty) → Prop}
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts}

/-- A closure applies as with the variables that it captures alone. -/
theorem apply_cvars (W : Oracle) (n : Int) (ps : List Param) (b : Expr) (tys : List TypeBinding) (vs : List Binding)
    (xs : List Value) : apply W P true n (.ClosureV ps b (.Env tys (cvars tys vs (.Lambda ps b)))) xs =
      apply W P true n (.ClosureV ps b (.Env tys vs)) xs := by
  rw [apply, apply]
  split
  · rfl
  · cases hb : bind_all (param_ids ps) xs with
    | Ok bs =>
      exact Inox.Local.eval_local (Inox.FLocal.agree_binder (e := .Lambda ps b)
        (fun z hz hm => by simp [occurs_free, hz, hm]) hb vs tys) _
    | _ => rfl

/-- What a term captures is related to itself, if the values of its free variables are. -/
theorem tenv_self {X : List Ty → Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}
    (h : ∀ x T a, ibVarTy Γ x = some T → occurs_free x e = true → lookup_var vs x = .Ok a → TRs P X (erase T) a a)
    (tys : List TypeBinding) : TEnvs P X Γ (cvars tys vs e) (cvars tys vs e) := by
  refine ⟨fun x T a _ ha => by simp [ha], fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  rw [ha] at ha'; cases ha'
  rw [cvars_eq] at ha
  obtain ⟨hf, ha⟩ := lookup_trim_ok ha
  exact h x T a hx hf ha

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hEq : progPartial P = true → ∀ c, sort_equality P c = none) (hC : FieldLvls C P)
  (hQ : AsmPlan O P Good Q)
include hO hR hT hEq hC hQ

/-- **The values that the semantics admits are related to themselves.** -/
theorem self_rel {T : Ty} {v : Value} (h : TCV O P T v) : TRs P (funRel O P C) T v v := by
  refine tcv_sole (G := fun _ => True) selfTys_all ?_ h trivial
  intro GT σ Γ ps b U tys vs hGT hU hbd hval ih hag hA _
  obtain ⟨GT', k, hg, hU', hq⟩ := hQ.clo hGT hU hbd hval hag hA
  have hc := closure_rel hC (eval_ranked hO hR hT hEq hC hQ.toAsmRanks k) hg hU' hq hag
    (tenv_self (fun x T a hx hf ha => ih x T a hx ha trivial) tys)
    (ctxBound_capture hbd (fun _ h => h) tys) (ctxBound_capture hbd (fun _ h => h) tys)
  refine .sem (hs := id) ((funRel_iff hC).2 ⟨⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩, fun qa hqa xs ys hxy n => ?_⟩) ⟨_, _, _, rfl⟩
    ⟨_, _, _, rfl⟩
  simpa only [apply_cvars] using funRel_app hC hc hqa hxy n

/-- **The value of a Boolean expression with some consistent answers is its value with all others.** -/
theorem bool_self {GT} (hGT : Good GT) {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {e : Expr} {U : Ty} {vs : List Binding} (ht : tcE (pCs P) (pSs P) GT σ Γ e = some U) (hU : erase U = .BooleanType)
    (hq : partsOk (Q k GT σ tys) (tcE (pCs P) (pSs P) GT σ) Γ e = true) (hb : CtxBound Γ vs e)
    (hv : CtxVA (.admitted O P) P Γ vs) {qa qa' : Question → Bool} (hqa : O.ConsistentC qa) (hqa' : O.ConsistentC qa') {n : Int}
    {v : Value} (h : eval_with O qa P true n (.Env tys vs) e = .Ok v) :
    (∃ c, v = .BoolV c) ∧ ∃ N, eval_with O qa' P true N (.Env tys vs) e = .Ok v := by
  have loc : ∀ qa n, eval_with O qa P true n (.Env tys vs) e = eval_with O qa P true n (.Env tys (cvars tys vs e)) e := fun qa n =>
    Inox.Local.eval_with_local (fun z hz => by rw [cvars_eq, Inox.Canon.lookup_sort_trim hz]) n
  have hb' := ctxBound_capture hb (fun _ h => h) tys
  simp only [loc] at h ⊢
  exact bool_ranked (eval_ranked hO hR hT hEq hC hQ.toAsmRanks k) hGT hag ht hU hq
    (tenv_self (fun x T a hx hf ha => self_rel hO hR hT hEq hC hQ (hv x T a hx ha)) tys) hb' hb' hqa hqa' h

/-- **An operand of an assumption whose definition holds with some consistent answers is determined to hold.** -/
theorem oper_self {GT} (hGT : Good GT) {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {e : Expr} {vs : List Binding} (he : OperR P (Q k GT σ tys) GT σ tys Γ e) (hb : CtxBound Γ vs e)
    (hv : CtxVA (.admitted O P) P Γ vs)
    {pos : Bool} {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (h : O.rhsWith qa (asksHolds P pos (.Env tys vs) e) = true) : O.DetC SQ (asksHolds P pos (.Env tys vs) e) true := by
  have key : ∀ qa, O.rhsWith qa (asksHolds P pos (.Env tys vs) e) =
      O.rhsWith qa (asksHolds P pos (.Env tys (cvars tys vs e)) e) := fun qa => by
    refine Bool.eq_iff_iff.2 ((rhs_holds_iff pos).trans (Iff.trans ?_ (rhs_holds_iff pos).symm))
    have : ∀ n, eval_with O qa P true n (.Env tys vs) e = eval_with O qa P true n (.Env tys (cvars tys vs e)) e := fun n =>
      Inox.Local.eval_with_local (fun z hz => by rw [cvars_eq, Inox.Canon.lookup_sort_trim hz]) n
    simp only [this]
  refine Oracle.DetC.of_rhs ?_ key
  rw [key] at h
  have hE := tenv_self (e := e) (P := P) (X := funRel O P C) (fun x T a hx hf ha => self_rel hO hR hT hEq hC hQ (hv x T a hx ha)) tys
  have hb' := ctxBound_capture hb (fun _ h => h) tys
  exact (oper_ranked hO hR hT (eval_ranked hO hR hT hEq hC hQ.toAsmRanks k) hGT hag _ e (Nat.lt_succ_self _) _ _ _ he
    hE hb' hb' pos).1 hqa h
end
end

/-! ## Assumptions of related environments -/

/-- The question asks whether values are of the types of parameters. -/
def isPht : Question → Bool
  | .params_have_types .. => true
  | _ => false

theorem sq_isPht {q q' : Question} (h : SQ q q') : isPht q = isPht q' := by
  rcases h with rfl | h
  · rfl
  · induction h with
    | step h => cases h <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The semantics admits the closures of the lambdas of `LamsPlain`. -/
theorem lamsPlain_at {O : Oracle} {P : Program} (hO : O.SoundRest) (hD : DistinctEv O P) (hP : AdmitsPure O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ Γ0 : List (Id × Ty)} {tys : List TypeBinding}
    {vs0 : List Binding} {e : Expr} {T : Ty} (h : LamsPlain P GT σ tys Γ e) (he : tcE (pCs P) (pSs P) GT σ Γ e = some T) :
    LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hU hag vs hbd hv _ => by
    have ht := h.1 Δ ps b hm
    have hp : pure_expr (pSs P) b = true := by
      simp only [typesE, Bool.and_eq_true] at ht
      exact typesE_pure (fun T hT => by
        simp only [argAt, Bool.and_eq_true] at hT; exact declared_of_resolve tys T hT.1 hT.2) b ht.2
    exact hP.cloAsk hp (admissible_pure hO hD hGT hU hag ht hbd (declFree_lamIn hm he) hv),
  fun Δ p hp => absurd hp (h.2 Δ p)⟩

/-! ## What assumed quantifiers range over ends -/

section
variable (O : Oracle) (P : Program) (tys : List TypeBinding)

mutual
/-- The bodies of the quantifiers of the operand `e` end, in the environment `vs`. -/
inductive OperEnds : List Binding → Expr → Prop
  | bool {vs : List Binding} {e : Expr} (h : Inox.FMono.propForm e = false) : OperEnds vs e
  | prop {vs : List Binding} {p : Expr} (h : PropEnds (cvars tys vs p) p) : OperEnds vs p

/-- The bodies of the quantifiers of the proposition `p` end, in the environment `vs`: for the values that they range over, with any
consistent answers. They may be stuck. -/
inductive PropEnds : List Binding → Expr → Prop
  | all {vs : List Binding} {ps : List Param} {b : Expr}
      (h : ∀ xs bs, O.DetC SQ (.params_have_types P (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) true →
        bind_all (param_ids ps) xs = .Ok bs → ∀ qa, O.ConsistentC qa →
          ∃ n, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vs (.Forall ps b)))) b ≠ .OutOfFuel)
      (h' : ∀ xs bs, O.DetC SQ (.params_have_types P (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) true →
        bind_all (param_ids ps) xs = .Ok bs → OperEnds (append_env bs (cvars tys vs (.Forall ps b))) b) :
      PropEnds vs (.Forall ps b)
  | parts {vs : List Binding} {p : Expr} (hp : ∀ ps b, p ≠ .Forall ps b)
      (h : ∀ e ∈ propKids p, OperEnds (cvars tys vs p) e) : PropEnds vs p
end
end

section
variable {O : Oracle} {P : Program} {tys : List TypeBinding} {vs : List Binding}

theorem OperEnds.prop_inv {p : Expr} (h : OperEnds O P tys vs p) (hp : Inox.FMono.propForm p = true) :
    PropEnds O P tys (cvars tys vs p) p := by
  cases h with
  | bool h => rw [hp] at h; cases h
  | prop h => exact h

theorem PropEnds.kid {p e : Expr} (h : PropEnds O P tys vs p) (he : e ∈ propKids p) : OperEnds O P tys (cvars tys vs p) e := by
  cases h with
  | all => cases he
  | parts _ h => exact h e he

theorem PropEnds.body {ps : List Param} {b : Expr} (h : PropEnds O P tys vs (.Forall ps b)) {xs : List Value} {bs : List Binding}
    (hx : O.DetC SQ (.params_have_types P (.Env tys (cvars tys vs (.Forall ps (.BooleanLiteral true)))) xs ps) true)
    (hbs : bind_all (param_ids ps) xs = .Ok bs) :
    (∀ qa, O.ConsistentC qa →
      ∃ n, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vs (.Forall ps b)))) b ≠ .OutOfFuel) ∧
      OperEnds O P tys (append_env bs (cvars tys vs (.Forall ps b))) b := by
  cases h with
  | all h h' => exact ⟨h xs bs hx hbs, h' xs bs hx hbs⟩
  | parts hp _ => exact absurd rfl (hp ps b)
end

/-- **What the assumed quantifiers of a program of partial functions range over ends**, for values of type-checked closures that the
semantics admits. For others, a function value that is stuck where another with the same results doesn't end would tell
them apart in what is assumed. -/
def AssumedEnds (O : Oracle) (P : Program) : Prop :=
  progPartial P = true → ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs : List Binding} {p : Expr}, GTOk P GT → TyAgree σ tys → assumedAt GT σ Γ p = true → AsmFrom P tys p →
    eqVarsE (pCs P) (pSs P) Γ p = false → CtxBound Γ vs p → CtxVA (.admitted O P) P Γ vs →
    OperEnds O P tys (cvars tys vs p) p

section
variable (Ws : Oracle → Prop) (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
  (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) (L : LeafRel)

/-- Environments that the leaf relation `L` relates, for the term `e`. -/
structure EnvL (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) (e : Expr) : Prop where
  rel : TEnvq Ws P (some L) Γ vs1 vs2
  asks1 : leafEnv (some L) Γ vs1
  asks2 : leafEnv (some L) Γ vs2
  b1 : CtxBound Γ vs1 e
  b2 : CtxBound Γ vs2 e

theorem EnvL.erased {Ws : Oracle → Prop} {P : Program} {L : LeafRel} {Γ : List (Id × Ty)}
    {vs1 vs2 : List Binding} {e : Expr} (h : EnvL Ws P L Γ vs1 vs2 e) : EnvL Ws P L (eraseCtx Γ) vs1 vs2 e := by
  have hx : ∀ {x T}, ibVarTy (eraseCtx Γ) x = some T → ∃ U, ibVarTy Γ x = some U ∧ T = erase U := fun hT => by
    rw [eraseCtx, ibVarTy_map_erase] at hT
    obtain ⟨U, h, rfl⟩ := Option.map_eq_some_iff.1 hT
    exact ⟨U, h, rfl⟩
  refine ⟨h.rel.erased, fun x T a hT ha => ?_, fun x T a hT ha => ?_, ctxBound_eraseCtx.2 h.b1, ctxBound_eraseCtx.2 h.b2⟩ <;> obtain ⟨U, hU, rfl⟩ := hx hT <;> rw [erase_erase]
  · exact h.asks1 x U a hU ha
  · exact h.asks2 x U a hU ha

/-- The truths of operands and propositions, and assumptions, in environments of `EnvL`. -/
inductive LikeQ : Question → Question → Prop
  | oper {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : OperR P (Q k GT σ tys) GT σ tys Γ e) (hE : EnvL Ws P L Γ vs1 vs2 e)
      (hn : progPartial P = true → OperEnds O P tys vs2 e) (pos : Bool) :
      LikeQ (asksHolds P pos (.Env tys vs1) e) (asksHolds P pos (.Env tys vs2) e)
  | prop {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : PropR P (Q k GT σ tys) GT σ tys Γ e) (hE : EnvL Ws P L Γ vs1 vs2 e)
      (hn : progPartial P = true → PropEnds O P tys vs2 e) (pos : Bool) :
      LikeQ (propQ P pos (.Env tys vs1) e) (propQ P pos (.Env tys vs2) e)
  | asm {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : OperR P (Q k GT σ tys) GT σ tys Γ e) (hE : EnvL Ws P L Γ vs1 vs2 e)
      (hn : progPartial P = true → OperEnds O P tys (cvars tys vs2 e) e) (pos : Bool) :
      LikeQ (if pos then .assumption_holds P (capture (.Env tys vs1) e) e else .assumption_fails P (capture (.Env tys vs1) e) e)
        (if pos then .assumption_holds P (capture (.Env tys vs2) e) e else .assumption_fails P (capture (.Env tys vs2) e) e)
end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {C : Id → Nat}
  {Good : List (Callee × List Ty × List Ty × Ty) → Prop}
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts} {L : LeafRel}

theorem EnvL.capture {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} {e a : Expr} (h : EnvL Ws P L Γ vs1 vs2 e)
    (hs : SubFree a e) (tys : List TypeBinding) : EnvL Ws P L Γ (cvars tys vs1 e) (cvars tys vs2 e) a where
  rel := by simp only [cvars_eq]; exact tenv_trim h.rel e
  asks1 := by simp only [cvars_eq]; exact leafEnv_trim h.asks1 e
  asks2 := by simp only [cvars_eq]; exact leafEnv_trim h.asks2 e
  b1 := ctxBound_capture h.b1 hs tys
  b2 := ctxBound_capture h.b2 hs tys

theorem asks_tcvl {A : Ask} [ht : Takes A P (some L)] : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs →
    List.Forall₂ (leafAsks (some L)) Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (ht.asks h) (asks_tcvl t)

theorem EnvL.body [ht : Takes (.admitted O P) P (some L)] {σ Γ : List (Id × Ty)} {vs1 vs2 : List Binding} {ps : List Param} {b : Expr}
    (h : EnvL Ws P L Γ vs1 vs2 (.Forall ps b))
    {tys : List TypeBinding} (hag : TyAgree σ tys) (hq : ∀ T ∈ param_types ps, QuantOk P tys T) {xs : List Value}
    (hx : TCVL O P (Intended.resolveA tys (param_types ps)) xs) {bs : List Binding} (hbs : bind_all (param_ids ps) xs = .Ok bs) :
    EnvL Ws P L (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs1 (.Forall ps b)))
      (append_env bs (cvars tys vs2 (.Forall ps b))) b := by
  have hc := h.capture (a := .Forall ps b) (fun _ h => h) tys
  have hx' : TCVL O P (erase_all (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) xs := by
    rw [erase_all_erase_all, quant_closed hag hq]; exact hx
  obtain ⟨bs', hbs', hE⟩ := tenv_bind hc.rel (tcvl_tr hx') hbs
  cases hbs.symm.trans hbs'
  refine ⟨hE, leafEnv_bind hc.asks1 (asks_tcvl hx') hbs, leafEnv_bind hc.asks2 (asks_tcvl hx') hbs,
    ctxBound_body h.b1 hbs tys, ctxBound_body h.b2 hbs tys⟩

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hEq : progPartial P = true → ∀ c, sort_equality P c = none) (hC : FieldLvls C P)
  (hQ : AsmPlan O P Good Q) (hP : AdmitsPure O P) [ht : Takes (.admitted O P) P (some L)] (hl : LeafOk Ws P (some L)) {q : Question → Bool}
  (hsy : LeafSym P L) (hq : O.ConsistentC q) (hW : Ws (O.withAnswers q)) (hN : AssumedEnds O P)
include hO hR hT hEq hC hQ hP ht hl hsy hq hW hN

/-- A question that is determined to be true is true of environments that `L` relates. -/
theorem ask_alike {r : Question} (h : O.DetC SQ r true) : ∀ r1, SQ r r1 → ∀ r2, LikeQ Ws O P Good Q L r1 r2 →
    O.DetC SQ r2 true := by
  have key := Oracle.DetC.induct (S := SQ) (fun r β => O.DetC SQ r β ∧ (β = true →
    ∀ r1, SQ r r1 → ∀ r2, LikeQ Ws O P Good Q L r1 r2 → O.DetC SQ r2 true)) ?_ h
  · exact key.2 rfl
  rintro r β ⟨E, hE, hf, hs⟩
  have hdr : O.DetC SQ r β := Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  refine ⟨hdr, ?_⟩
  rintro rfl r1 hr1 r2 hrel
  have hcf : ∀ {r r' : Question} {β γ : Bool}, SQ r r' → O.DetC SQ r β → O.DetC SQ r' γ → β = γ := fun hs d d' =>
    Oracle.DetC.classFun sq_equivalence hT.rhs_sq d hs d'
  -- the answers that say no more than the step needs, and what is determined of the types of quantifiers
  let E' : Question → Bool → Prop := fun r γ => isPht r = true ∧ O.DetC SQ r γ
  let qE := classAnswers SQ E E'
  obtain ⟨hq1, hq2, hq3⟩ := classAnswers_spec (S := SQ) sq_equivalence (E := E) (E' := E') hf
    (fun _ _ _ _ hs d d' => hcf hs d.2 d'.2) fun _ _ _ _ hs d d' => hcf hs (hE _ _ d).1 d'.2
  have hr : O.rhsWith qE r1 = true := (hT.rhs_sq _ _ qE hr1 hq1).symm.trans (hs qE hq1 hq2)
  have f0 : ∀ {x}, qE x = true → O.DetC SQ x true := fun h => by
    rcases classAnswers_true h with ⟨r0, hs, h⟩ | ⟨r0, hs, h⟩
    · exact (hE _ _ h).1.inv hT.rhs_sq hs
    · exact h.2.inv hT.rhs_sq hs
  have f1 : ∀ {x y}, qE x = true → isPht x = false → LikeQ Ws O P Good Q L x y → O.DetC SQ y true := fun h hp hxy => by
    rcases classAnswers_true h with ⟨r0, hs, h⟩ | ⟨r0, hs, h⟩
    · exact (hE _ _ h).2 rfl _ hs _ hxy
    · have := h.1; rw [sq_isPht hs, hp] at this; cases this
  have f2 : ∀ {x β}, isPht x = true → O.DetC SQ x β → qE x = β := fun hp h => hq3 _ _ ⟨hp, h⟩
  have hop : Opposed O qE := fun _ _ h e => ⟨f0 h, dual_det hO hR hT e (f0 h)⟩
  have hnp : ∀ pos env e, isPht (asksHolds P pos env e) = false := fun pos _ _ => by cases pos <;> rfl
  have hnp' : ∀ pos env e, isPht (propQ P pos env e) = false := fun pos _ _ => by cases pos <;> rfl
  -- assumptions
  have hA' : ∀ GT, GTOk P GT → ∀ {σ Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding}
      {vs1 vs2 : List Binding}, assumedAt GT σ Γ p = true → TEnvq Ws P (some L) Γ vs1 vs2 →
      leafEnv (some L) Γ vs1 → leafEnv (some L) Γ vs2 → TyAgree σ tys → leafTys (some L) σ tys → leafAsms (some L) tys Γ p →
      eqVarsE (pCs P) (pSs P) Γ p = false → Side (some L) (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) → ∀ pos : Bool,
      qE (if pos then .assumption_holds P (capture (.Env tys vs1) p) p else .assumption_fails P (capture (.Env tys vs1) p) p) = true →
      O.DetC SQ (if pos then .assumption_holds P (capture (.Env tys vs2) p) p else .assumption_fails P (capture (.Env tys vs2) p) p)
        true := by
    intro GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys ha hv hbd pos hh
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    have ha := ((ht.asms ha L rfl).resolve_left (by simp [hv])).resolve_left not_asksNoClo_admitted
    have hv2 : CtxVA (.admitted O P) P Γ vs2 := fun x T a hx ha => ht.tcv L rfl (h2 x T a hx ha L rfl)
    obtain ⟨GT', k, hg, hp'⟩ := hQ.asms hGT hag hp ha hv hb1 fun x T a hx ha => ht.tcv L rfl (h1 x T a hx ha L rfl)
    exact f1 hh (by cases pos <;> rfl) (.asm hg hag htys hp' (EnvL.erased ⟨hE, h1, h2, hb1, hb2⟩)
      (fun hpp => hN hpp hGT hag hp ha hv hb2 hv2) pos)
  have hA : AsmAt Ws (O.withAnswers qE) (O.withAnswers q) P (some L) := fun GT hGT _ _ _ _ _ _ hp hE h1 h2 hag htys ha hv hbd hh =>
    hq.2 _ _ (hA' GT hGT hp hE h1 h2 hag htys ha hv hbd true hh)
  have hF : AsmFailsAt Ws O qE q P (some L) := fun GT hGT _ _ _ _ _ _ hp hE h1 h2 hag htys ha hv hbd hh =>
    hq.2 _ _ (dual_det hO hR hT rfl (hA' GT hGT hp hE h1 h2 hag htys ha hv hbd false hh))
  -- Boolean expressions
  have side : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} {U : Ty}, Good GT → tcE (pCs P) (pSs P) GT σ Γ e = some U → LamsPlain P GT σ tys Γ e →
      EnvL Ws P L Γ vs1 vs2 e → Side (some L) ((CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) ∧
        (leafEnv (some L) Γ vs1 ∧ leafEnv (some L) Γ vs2) ∧ ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧
          Rooted r.ctx r.vs2 Γ vs2) ∧ partsOk (leafParts (some L) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true) := by
    intro GT σ Γ tys vs1 vs2 e U hg ht' hlam hE
    have hlams := fun vs0 => lamsPlain_at hO.toSoundRest (distinctEv_of_respecting hO.toSoundRest hT.respecting) hP (hQ.gt hg) hlam ht'
      (Γ0 := []) (vs0 := vs0)
    exact ⟨fun _ _ => ⟨⟨hE.b1, hE.b2⟩, ⟨hE.asks1, hE.asks2⟩, ⟨[], tys, vs1, vs2⟩, ⟨rfl, rooted_self, rooted_self⟩,
      ht.partsAt ⟨[], tys, vs1, vs2⟩ (hlams vs1) (hlams vs2)⟩⟩
  have hval : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} {U : Ty}, Good GT → TyAgree σ tys → leafTys (some L) σ tys →
      tcE (pCs P) (pSs P) GT σ Γ e = some U → erase U = .BooleanType → LamsPlain P GT σ tys Γ e → EnvL Ws P L Γ vs1 vs2 e →
      ∀ {n : Int} {v : Value}, eval_with O qE P true n (.Env tys vs1) e = .Ok v →
        (∃ c, v = .BoolV c) ∧ ∃ N, eval_with O q P true N (.Env tys vs2) e = .Ok v := by
    intro GT σ Γ tys vs1 vs2 e U hg hag htys ht' hU hlam hE n v hv
    rw [eval_with_eq] at hv
    obtain ⟨N, w, hw, hN⟩ := tr_congr_k (qs := qE) (qt := q) hW (hop.ansTo hq).holds hO.toSoundRest
      (callMono_of_sound (P := P) hO) hl hA _ n (Nat.le_refl _) GT (hQ.gt hg) σ Γ e _ tys vs1 vs2 ht' hE.rel hag htys
      (side hg ht' hlam hE) v hv
    obtain ⟨rfl, hc⟩ := trq_bool hw hU
    exact ⟨hc, N, by rw [eval_with_eq]; exact hN N (Int.le_refl _)⟩
  -- propositions
  have hprop : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr}, Good GT → TyAgree σ tys → leafTys (some L) σ tys →
      PropR P (Q k GT σ tys) GT σ tys Γ e → EnvL Ws P L Γ vs1 vs2 e → (progPartial P = true → PropEnds O P tys vs2 e) →
        ∀ pos, O.rhsWith qE (propQ P pos (.Env tys vs1) e) = true → O.DetC SQ (propQ P pos (.Env tys vs2) e) true := by
    intro GT k σ Γ tys vs1 vs2 e hg hag htys he hE hn pos hr
    refine det_of_rhs hT fun qa2 hqa2 => prop_rhs he ?_ ?_ pos hr
    · intro a hm _ ho hsub pos h
      exact hqa2.2 _ _ (f1 h (hnp _ _ _) (.oper hg hag htys ho (hE.capture hsub tys) (fun hpp => (hn hpp).kid hm) pos))
    · rintro ps b rfl hq' hb xs
      obtain ⟨⟨β, hd⟩, hv⟩ := params_det hO hT hq' (cvars tys vs2 (.Forall ps (.BooleanLiteral true))) xs
      refine ⟨(f2 rfl (params_same hT hq' hd)).trans (hqa2.2 _ _ hd).symm, fun h bs hbs => ?_⟩
      rw [hqa2.2 _ _ hd] at h
      subst h
      have hE' := hE.body hag hq' (hv hd) hbs
      have hn' := fun hpp => (hn hpp).body hd hbs
      have hh := fun pos h => f1 h (hnp pos _ _) (.oper hg hag htys hb hE' (fun hpp => (hn' hpp).2) pos)
      refine ⟨fun h => hqa2.2 _ _ (hh false h), fun h => ?_⟩
      by_cases hpp : progPartial P = true
      · refine ⟨fun h => absurd hpp (by simp [h]), fun _ => (hn' hpp).1 qa2 hqa2, fun m r hr => ?_⟩
        cases hb with
        | prop hp =>
          rw [Inox.Truth.eval_with_propForm hp.form] at hr
          cases hr
          have hv := h.2.2 0 _ (Inox.Truth.eval_with_propForm hp.form)
          rw [holds_propV] at hv ⊢
          exact hqa2.2 _ _ (f1 hv (hnp' true _ _) (.prop hg hag htys hp (hE'.capture (fun _ h => h) tys)
            (fun hpp => (hn' hpp).2.prop_inv hp.form) true))
        | bool ht' hU hq' hlam =>
          have hv2 : CtxVA (.admitted O P) P _ _ := fun x T a hx ha => ht.tcv L rfl (hE'.asks2 x T a hx ha L rfl)
          obtain ⟨n, hne⟩ := h.2.1 hpp
          cases hv : eval_with O qE P true n _ b with
          | OutOfFuel => exact absurd hv hne
          | Ok v =>
            obtain ⟨⟨c, rfl⟩, N, hN⟩ := hval hg hag htys ht' hU hlam hE' hv
            obtain ⟨-, M, hM⟩ := bool_self hO hR hT hEq hC hQ hg hag ht' hU hq' hE'.b2 hv2 hq hqa2 hN
            cases ends_uniq hO hM hr (by simp)
            simpa only [value_holds_with] using h.2.2 n _ hv
          | Stuck =>
            obtain ⟨-, M, hM⟩ := bool_self hO hR hT hEq hC hQ hg hag ht' hU hq' hE'.b2 hv2 hqa2 hq hr
            rw [eval_with_eq] at hv hM
            exact absurd hv (tr_ends ht hsy hW (hop.ansTo hq) hO hl hA hF _ n (Nat.le_refl _) _ (hQ.gt hg) _ _ b _ tys _ _ ht' hE'.rel
              hag htys (side hg ht' hlam hE') M r hM)
      · have := hh true (h.1 (by simpa using hpp))
        exact bodyHolds_total hO (by simpa using hpp) (hqa2.2 _ _ this) (rhs_of_detC this hqa2)
  -- operands
  have hoper : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr}, Good GT → TyAgree σ tys → leafTys (some L) σ tys →
      OperR P (Q k GT σ tys) GT σ tys Γ e → EnvL Ws P L Γ vs1 vs2 e → (progPartial P = true → OperEnds O P tys vs2 e) →
        ∀ pos, O.rhsWith qE (asksHolds P pos (.Env tys vs1) e) = true →
        O.DetC SQ (asksHolds P pos (.Env tys vs2) e) true := by
    intro GT k σ Γ tys vs1 vs2 e hg hag htys he hE hn pos hr
    have he' := he
    cases he with
    | prop hp =>
      obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
      rw [Inox.Truth.eval_with_propForm hp.form] at hv
      cases hv
      rw [valT_prop] at hh
      refine det_of_rhs hT fun qa2 hqa2 => (rhs_holds_iff pos).2 ⟨0, _, Inox.Truth.eval_with_propForm hp.form, ?_⟩
      rw [valT_prop]
      simp only [Inox.AsmConverse.capture_env] at hh ⊢
      exact hqa2.2 _ _ (f1 hh (hnp' _ _ _) (.prop hg hag htys hp (hE.capture (fun _ h => h) tys)
        (fun hpp => (hn hpp).prop_inv hp.form) pos))
    | bool ht' hU _ hlam =>
      refine oper_self hO hR hT hEq hC hQ hg hag he' hE.b2 (fun x T a hx ha => ht.tcv L rfl (hE.asks2 x T a hx ha L rfl))
        hq ?_
      obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
      obtain ⟨⟨c, rfl⟩, N, hN⟩ := hval hg hag htys ht' hU hlam hE hv
      exact (rhs_holds_iff pos).2 ⟨N, _, hN, by rw [valT_bool]; exact hh⟩
  cases hrel with
  | prop hg hag htys he hE hn pos => exact hprop hg hag htys he hE hn pos hr
  | oper hg hag htys he hE hn pos => exact hoper hg hag htys he hE hn pos hr
  | @asm GT k σ Γ tys vs1 vs2 e hg hag htys he hE hn pos =>
    rw [rhs_asm_at hR hq1] at hr
    refine det_of_rhs hT fun qa2 hqa2 => ?_
    rw [rhs_asm_at hR hqa2.1]
    exact rhs_of_detC (hoper hg hag htys he (hE.capture (fun _ h => h) tys) hn pos hr) hqa2
end

/-- **What type-checked code assumes about function values holds alike of values that give the same results, where no
recursion reaches an assumption.** -/
theorem asmsAlike_of_plan (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hEq : progPartial P = true → ∀ c, sort_equality P c = none)
    (hC : FieldLvls C P) (hQ : AsmPlan O P Good Q) (hP : AdmitsPure O P) (hN : AssumedEnds O P) : AsmsAlike O P where
  asms := by
    intro q hq A Ws L ht hsy hW hl hA GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys ha hv hbd hh
    obtain rfl := askOf_withAnswers.1 hA
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    have ha := ((ht.asms ha L rfl).resolve_left (by simp [hv])).resolve_left not_asksNoClo_admitted
    have hv1 : CtxVA (.admitted O P) P Γ vs1 := fun x T a hx ha => ht.tcv L rfl (h1 x T a hx ha L rfl)
    have hv2 : CtxVA (.admitted O P) P Γ vs2 := fun x T a hx ha => ht.tcv L rfl (h2 x T a hx ha L rfl)
    obtain ⟨GT', k, hg, hpr⟩ := hQ.asms hGT hag hp ha hv hb1 hv1
    have hsf : SubFree p p := fun _ h => h
    have hself := tenv_self (P := P) (X := funRel O P C) (e := p)
      (fun x T a hx hf ha => self_rel hO hR hT hEq hC hQ (hv1 x T a hx ha)) tys
    have hb' := ctxBound_capture hb1 hsf tys
    -- the assumption is determined to hold in the first environment
    have hd : O.DetC SQ (.assumption_holds P (capture (.Env tys vs1) p) p) true := by
      have := (asm_ranked hO hR hT (eval_ranked hO hR hT hEq hC hQ.toAsmRanks k) hg hag hpr hself.erased (ctxBound_eraseCtx.2 hb') (ctxBound_eraseCtx.2 hb') hq).1
      rw [← Inox.AsmConverse.capture_env, Inox.FMono.capture_idem] at this
      exact this hh
    exact hq.2 _ _ (ask_alike hO hR hT hEq hC hQ hP hl hsy hq hW hN hd _ (.inl rfl) _
      (.asm hg hag htys hpr (EnvL.erased ⟨hE, h1, h2, hb1, hb2⟩)
        (fun hpp => hN hpp hGT hag hp ha hv hb2 hv2) true))
end

end Inox.Joined
