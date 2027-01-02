/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimView
public import Inox.Joined.AsmsFixed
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
# The run of a term after a step follows the run before it

`sim_step`: where the variables have values of type-checked closures and the facts of the path to a
step hold, the run of the term after the step follows the run before it, at any position of the step
(`XR`), and in environments of related values. Nothing is asked of the terms but that they type
check, so they may diverge and, with `S`, get stuck.
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

section
variable {O : Oracle} {P : Program} {S : Prop}

/-- What the values of an invariant say of a data value. -/
theorem Sim.bool_or {R : Value → Value → Prop} {v w : Value} (h : R v w) (b : Bool) :
    Sim S R (match Value.BoolV b with
        | .BoolV true => .Ok v
        | .PropV _ _ => .Ok v
        | _ => .Stuck) (fun _ => match Value.BoolV b with
        | .BoolV true => .Ok w
        | .PropV _ _ => .Ok w
        | _ => .Stuck) := by
  cases b
  · exact .stuck
  · exact .ok h

/-- A call of a function whose body gives Booleans (`boolInv`) gives a Boolean. -/
theorem boolInv_call {O : Oracle} {fs : List FunDef} {cs ss is eqs ft} {f : Id} (h : boolInv fs f = true)
    {g : Bool} {fuel : Int} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (hc : call O (.Program fs cs ss is eqs ft) g fuel f tps tenv vs = .Ok r) : ∃ b, r = .BoolV b :=
  boolInv_call_with (qa := O.answer) h (by rw [Inox.QEquiv.call_with_eq, withAnswers_self]; exact hc)

section
variable (hO : EvalOk O P) {n : Int} (H : 0 < n → SimH O P S (n - 1))
variable {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
variable {tys : List TypeBinding} {vs vs' : List Binding}
include hO

section
include H

theorem sim_app (W : Two O P S GT σ Γ tys vs vs') {f f' : Expr} {es es' : List Expr}
    (hf : Run O P S n tys vs vs' f f') (h : List.Forall₂ (Run O P S n tys vs vs') es es')
    (hBf : CtxBound Γ vs' f') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.Application f' es') = some T) :
    Run O P S n tys vs vs' (.Application f es) (.Application f' es') := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · next Ts U As h1 h2 =>
    simp only [Option.ite_none_right_eq_some] at ht
    have hTs := ebeqs_sound ht.1
    open_eval
    follow run_vt hO W hBf h1 hf with x y N hxy hr hg
    follow sim_list hO W h hB h2 with xs ys N' hx hr' hg'
    rw [erase] at hxy
    exact sim_apply hO H hxy.1 hxy.2 hx.1 (hTs ▸ hx.2)
  · cases ht

theorem sim_invocation (W : Two O P S GT σ Γ tys vs vs') {g : Id} {tps : List Ty} {es es' : List Expr}
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.FunctionInvocation g tps es') = some T) :
    Run O P S n tys vs vs' (.FunctionInvocation g tps es) (.FunctionInvocation g tps es') := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · next Ts U As h1 h2 =>
    simp only [Option.ite_none_right_eq_some] at ht
    have hTs := ebeqs_sound ht.1
    open_eval
    follow sim_list hO W h hB h2 with xs ys N' hx hr' hg'
    have hx2 := hx.2
    rw [hTs, erase_all_erase_all] at hx2
    exact sim_call hO H W.gt h1 _ _ hx.1 hx2 fun tparams => tyAgree_bind W.tys tparams tps
  · cases ht

theorem sim_uninterpreted (W : Two O P S GT σ Γ tys vs vs') {f : Id} {tps : List Ty}
    {es es' : List Expr} (h : List.Forall₂ (Run O P S n tys vs vs') es es')
    (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.UninterpretedCall f tps es') = some T) :
    Run O P S n tys vs vs' (.UninterpretedCall f tps es) (.UninterpretedCall f tps es') := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · next Ts U As h1 h2 =>
    simp only [Option.ite_none_right_eq_some] at ht
    have hTs := ebeqs_sound ht.1
    simp only [eval_uninterpreted, env_types]
    follow sim_list hO W h hB h2 with xs ys N' hx hr' hg'
    have hx2 := hx.2
    rw [hTs, erase_all_erase_all] at hx2
    exact sim_interp hO H W.gt h1 _ _ hx.1 hx2
      (by rw [construct_tags hO.rest W.tys, erase_all_erase_all])
  · cases ht

theorem sim_adt (hI : invsFixed P = true) (W : Two O P S GT σ Γ tys vs vs') {c : Id} {tps : List Ty} {es es' : List Expr}
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.ADT c tps es') = some T) :
    Run O P S n tys vs vs' (.ADT c tps es) (.ADT c tps es') := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · next s0 hs =>
    split at ht
    · next Fs As hF hAs =>
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
      obtain ⟨⟨⟨⟨hni, hq⟩, hsame⟩, hce⟩, -⟩ := ht
      have hAF := ebeqs_sound hsame
      subst hAF
      open_eval
      follow sim_list hO W h hB hAs with xs ys N hx hr hg
      obtain ⟨hx, hX⟩ := hx
      rw [erase_all_erase_all] at hX
      have hyx : sort_equality P c ≠ none → ys = xs := fun hne => by
        obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
        simp only [sortEq_of_ctorTys hF hf, Bool.not_true, Bool.false_or] at hce
        have := vr_eq _ (Nat.lt_succ_self _) (VR.tuple hx) (.tuple hX)
          (by rw [eqTy]; exact hce)
        cases this; rfl
      obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
      rw [erase_all_erase_all] at hF'
      have hA : ∀ {t : List Ty}, VR O P S (.ADTV c t xs) (.ADTV c t ys) := .adt hx hyx
      have heq : sortEq (pSs P) s0 = true → EqEv P s0 _ Fs' := fun hs => (eqEv_erase he.symm).mp
        ⟨by simpa [hs] using hce, GT, W.gt, hq⟩
      have hT := TCVA.adt (A := .none O) hF' (he ▸ hX) heq ((construct_tags hO.rest W.tys tps).trans (erase_all_erase_all _))
      obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
      simp only [ctorSortP, pCs] at hs
      simp only [invOk, pSs] at hni
      rw [construct]
      refine Sim.late 0 (fun m _ => by rw [construct]) ?_
      dsimp only
      split at hs
      · next k s' fl hk =>
        simp only [Option.some.injEq] at hs
        subst hs
        simp only [hk]
        split at hni
        · next hl => simp only [hl]; exact .ok hA
        · next inv _ hl =>
          simp only [hl, env_types]
          split at hni
          · next Ts B hi =>
            simp only [Bool.and_eq_true] at hni
            have hTs := ebeqs_sound hni.2
            have hc := sim_call hO H W.gt hi tps tys (.cons (hA (t := erase_all (O.resolve_all tys tps))) .nil)
              (by rw [hTs]; exact .cons (by rw [← erase_all_erase_all]; exact (by rw [erase_all_erase_all]; exact hT)) .nil)
              (fun tparams => tyAgree_bind W.tys tparams tps)
            follow hc with b b' N' hb hr' hg'
            rcases invsFixed_lookup hI hl with hbi | ⟨rfl, hE⟩
            · obtain ⟨bb, rfl⟩ := boolInv_call hbi hr'
              have hi := hb.inv
              simp only at hi
              subst hi
              cases bb
              · exact .stuck
              · exact .ok hA
            · have hnil : erase_all (List.map (esubst fun x => List.lookup x σ) tps) = [] := by
                have h0 := hF
                simp only [ctorTys, pCs, pSs, hk, hl] at h0
                split at h0
                · next hc =>
                  simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hc
                  exact List.eq_nil_of_length_eq_zero hc.2.symm
                · cases h0
              have hyx' := vr_eq (B := false) _ (Nat.lt_succ_self _)
                (hA (t := erase_all (O.resolve_all tys tps))) hT
                (by
                  rw [hnil]
                  simp only [eqTy, eqTys, Bool.false_and, Bool.false_or, Bool.and_true,
                    sortArity, pSs, pCs, hl, List.length_nil, Nat.le_refl, decide_true]
                  exact decide_eq_true hE)
              cases hyx'
              have h1 := (hO.call true n (max n N') (le_max_left _ _) inv tps tys _).ok hr'
              rw [hg' _ (le_max_right _ _)] at h1
              cases h1
              repeat' (first | exact .ok hA | exact .stuck | exact .oof | split)
          · cases hni
        · cases hni
      · cases hs
    · cases ht
  · cases ht

omit hO H in
/-- A fused multiplication and addition. -/
theorem sim_fma {r r' a a' b b' c c' : Expr} (hr : Run O P S n tys vs vs' r r')
    (ha : Run O P S n tys vs vs' a a') (hb : Run O P S n tys vs vs' b b') (hc : Run O P S n tys vs vs' c c') :
    Run O P S n tys vs vs' (.FPFMA r a b c) (.FPFMA r' a' b' c') := by
  unfold Run
  open_eval
  follow sim_rm hr with m m' N1 hm e1 g1
  follow ha with x x' N2 hx e2 g2
  follow hb with y y' N3 hy e3 g3
  follow hc with z z' N4 hz e4 g4
  subst hm
  have fx := hx.form
  have fy := hy.form
  have fz := hz.form
  have hx := hx.inv
  have hy := hy.inv
  have hz := hz.inv
  cases x <;> cases x' <;> try first | (cases fx; done) | exact .stuck
  cases y <;> cases y' <;> try first | (cases fy; done) | exact .stuck
  cases z <;> cases z' <;> try first | (cases fz; done) | exact .stuck
  cases hx; cases hy; cases hz
  exact .const .refl _

/-- An operation follows if its operands do. -/
theorem sim_view (hI : invsFixed P = true) (W : Two O P S GT σ Γ tys vs vs') {e e' : Expr} {op : List Expr → Expr}
    {es es' : List Expr} (hv : view e = some (op, es)) (hv' : view e' = some (op, es'))
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : CtxBound Γ vs' e') {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ e' = some T) : Run O P S n tys vs vs' e e' := by
  have hb : ∀ a ∈ es', CtxBound Γ vs' a := fun a ha x hx => hB x ((view_sub hv' ha).2 x hx)
  obtain rfl := (view_op hv').1
  clear hv' hB
  cases e <;> simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv <;>
    obtain ⟨rfl, rfl⟩ := hv
  case FunctionInvocation => exact sim_invocation hO H W h hb ht
  case UninterpretedCall => exact sim_uninterpreted hO H W h hb ht
  case ADT => exact sim_adt hO H hI W h hb ht
  case Tuple => exact sim_tuple hO W h hb ht
  case FiniteSet => exact sim_finite_set hO W h hb ht
  case Application =>
    cases h with
    | cons hf h => exact sim_app hO H W hf h (hb _ (.head _)) (fun a ha => hb a (.tail _ ha)) ht
  case FiniteBag es B =>
    have := sim_finite_bag hO W (parts_length es) h hb ht
    rwa [pairs_parts] at this
  case FiniteMap es d K V =>
    cases h with
    | cons hd h =>
      have := sim_finite_map hO W (parts_length es) hd h (fun a ha => hb a (.tail _ ha)) ht
      rwa [pairs_parts] at this
  all_goals first
    | (rcases h with _ | ⟨h1, _ | _⟩
       have k := fun c (hc : Op1 c) => sim_op1 hc h1
       first
       | exact k _ (by constructor)
       | exact k (.IsConstructor · _) (.IsConstructor _)
       | exact k (.ADTSelector · _) (.ADTSelector _)
       | exact k (.TupleSelect · _) (.TupleSelect _)
       | exact k (.BVNarrowingCast · _) (.BVNarrowingCast _)
       | exact k (.BVWideningCast · _) (.BVWideningCast _))
    | (rcases h with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
       have k := fun c (hc : Op2 c) ht => sim_op2 hO W hc (hb _ (.head _)) (hb _ (.tail _ (.head _))) (T := T) ht h1 h2
       exact k _ (by constructor) ht)
    | (rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩
       have k := fun c (hc : Op3 c) ht => sim_op3 hO W hc (hb _ (.head _)) (hb _ (.tail _ (.head _)))
         (hb _ (.tail _ (.tail _ (.head _)))) (T := T) ht h1 h2 h3
       exact k _ (by constructor) ht)
    | (rcases h with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | _⟩⟩⟩⟩
       exact sim_fma h1 h2 h3 h4)

end

/-! ## Terms that don't evaluate all their operands -/

omit hO in
theorem sim_let {x : Id} {v v' b b' : Expr} (h : Run O P S n tys vs vs' v v')
    (hb : ∀ w w' m, VR O P S w w' → eval O P true m (.Env tys vs') v' = .Ok w' →
      Run O P S n tys (.Binding x w :: vs) (.Binding x w' :: vs') b b') :
    Run O P S n tys vs vs' (.Let x v b) (.Let x v' b') := by
  unfold Run
  open_eval
  follow h with w w' N hw hr hg
  exact hb w w' N hw (hg N (Int.le_refl _))

omit hO in
/-- The value of a condition after the step. -/
theorem bool_at {c' : Expr} {b : Bool} {N : Int}
    (h : ∀ m, N ≤ m → eval_bool O P true m (.Env tys vs') c' = .Ok b) :
    ∃ m, eval O P true m (.Env tys vs') c' = .Ok (.BoolV b) :=
  ⟨N, by
    have h := h N (Int.le_refl _)
    rw [eval_bool] at h
    split at h
    · split at h
      · next hv => cases h; exact hv
      · cases h
    all_goals cases h⟩

omit hO in
theorem sim_if {c c' a a' b b' : Expr} (h : Run O P S n tys vs vs' c c')
    (ha : (∃ m, eval O P true m (.Env tys vs') c' = .Ok (.BoolV true)) → Run O P S n tys vs vs' a a')
    (hb : (∃ m, eval O P true m (.Env tys vs') c' = .Ok (.BoolV false)) → Run O P S n tys vs vs' b b') :
    Run O P S n tys vs vs' (.IfExpr c a b) (.IfExpr c' a' b') := by
  unfold Run
  open_eval
  follow sim_bool h with x y N hxy hr hg
  subst hxy
  cases x
  · exact hb (bool_at hg)
  · exact ha (bool_at hg)

omit hO in
theorem sim_assume {c c' a a' : Expr} (h : Run O P S n tys vs vs' c c')
    (ha : (∃ m, eval O P true m (.Env tys vs') c' = .Ok (.BoolV true)) → Run O P S n tys vs vs' a a') :
    Run O P S n tys vs vs' (.Assume c a) (.Assume c' a') := by
  unfold Run
  open_eval
  follow sim_bool h with x y N hxy hr hg
  subst hxy
  cases x
  · exact .stuck
  · exact ha (bool_at hg)

omit hO in
theorem sim_implies {c c' a a' : Expr} (h : Run O P S n tys vs vs' c c')
    (ha : (∃ m, eval O P true m (.Env tys vs') c' = .Ok (.BoolV true)) → Run O P S n tys vs vs' a a') :
    Run O P S n tys vs vs' (.Implies c a) (.Implies c' a') := by
  unfold Run
  open_eval
  follow sim_bool h with x y N hxy hr hg
  subst hxy
  cases x
  · exact .const .refl _
  · refine (?_ : Sim _ _ _ _)
    simp only [dite_true]
    follow sim_bool (ha (bool_at hg)) with z w N' hzw hr' hg'
    subst hzw
    exact .const .refl _

/-- The parts of a conjunction (`q` true) or a disjunction (`q` false), where each follows if the
ones before it are true, or false. -/
def PartRuns (O : Oracle) (P : Program) (S : Prop) (n : Int) (tys : List TypeBinding)
    (vs vs' : List Binding) (q : Bool) : List Expr → List Expr → Prop
  | [], [] => True
  | a :: es, a' :: es' => Run O P S n tys vs vs' a a' ∧
      ((∃ m, eval O P true m (.Env tys vs') a' = .Ok (.BoolV q)) → PartRuns O P S n tys vs vs' q es es')
  | _, _ => False

omit hO in
theorem sim_and : ∀ {es es' : List Expr}, PartRuns O P S n tys vs vs' true es es' →
    Sim S (VR O P S) (eval_and O P true n (.Env tys vs) es) (fun m => eval_and O P true m (.Env tys vs') es')
  | [], [], _ => by simp only [eval_and]; exact .const .refl _
  | a :: es, a' :: es', h => by
    rw [eval_and]
    refine Sim.late 0 (fun m _ => by rw [eval_and]) ?_
    follow sim_bool h.1 with x y N hxy hr hg
    subst hxy
    cases x
    · exact .const .refl _
    · exact sim_and (h.2 (bool_at hg))

omit hO in
theorem sim_or : ∀ {es es' : List Expr}, PartRuns O P S n tys vs vs' false es es' →
    Sim S (VR O P S) (eval_or O P true n (.Env tys vs) es) (fun m => eval_or O P true m (.Env tys vs') es')
  | [], [], _ => by simp only [eval_or]; exact .const .refl _
  | a :: es, a' :: es', h => by
    rw [eval_or]
    refine Sim.late 0 (fun m _ => by rw [eval_or]) ?_
    follow sim_bool h.1 with x y N hxy hr hg
    subst hxy
    cases x
    · exact sim_or (h.2 (bool_at hg))
    · exact .const .refl _

omit hO in
theorem partRuns_refl {q : Bool} : ∀ {es : List Expr}, (∀ a ∈ es, Run O P S n tys vs vs' a a) →
    PartRuns O P S n tys vs vs' q es es
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), fun _ => partRuns_refl fun a ha => h a (.tail _ ha)⟩

omit hO in
theorem partRuns_at {q : Bool} {a a' : Expr} {r : List Expr} : ∀ {l : List Expr},
    (∀ b ∈ l, Run O P S n tys vs vs' b b) →
    ((∀ b ∈ l, ∃ m, eval O P true m (.Env tys vs') b = .Ok (.BoolV q)) → Run O P S n tys vs vs' a a') →
    (∀ b ∈ r, Run O P S n tys vs vs' b b) →
    PartRuns O P S n tys vs vs' q (l ++ a :: r) (l ++ a' :: r)
  | [], _, ha, hr => ⟨ha (by simp), fun _ => partRuns_refl hr⟩
  | _ :: _, hl, ha, hr => ⟨hl _ (.head _), fun hb => partRuns_at (fun b h => hl b (.tail _ h))
      (fun h => ha fun b hb' => (List.mem_cons.1 hb').elim (fun e => e ▸ hb) (h b)) hr⟩

omit hO in
/-- The step in the environments keeps what a term captures whose variables are of types whose related values are
the same. -/
theorem capture_sameVar (W : Two O P S GT σ Γ tys vs vs') {p : Expr}
    (he : ∀ z ∈ fvE p, SameVar P Γ z) : capture (.Env tys vs) p = capture (.Env tys vs') p := by
  simp only [capture]
  congr 1
  refine Inox.Canon.sort_trim_eq fun z hz => ?_
  obtain ⟨T, hT, hz'⟩ := he z (fvE_sound p hz)
  rcases Inox.Canon.lookup_cases vs' z with ⟨a, h1⟩ | h1
  · obtain ⟨b, h2⟩ := (W.env.dom z).2 ⟨a, h1⟩
    rw [h1, h2, vr_eq _ (Nat.lt_succ_self _) (W.env.rel z b a h2 h1) (W.val z T a hT h1) hz']
  · rcases Inox.Canon.lookup_cases vs z with ⟨a, h2⟩ | h2
    · obtain ⟨b, h3⟩ := (W.env.dom z).1 ⟨a, h2⟩
      rw [h1] at h3; cases h3
    · rw [h1, h2]

omit hO in
theorem sameVar_eqVars {p : Expr} (he : eqVars (pCs P) (pSs P) Γ p = true) : ∀ z ∈ fvE p, SameVar P Γ z := by
  intro z hz
  have hz' := List.all_eq_true.mp he z hz
  cases hT : ibVarTy Γ z with
  | none => simp [hT] at hz'
  | some T => simp only [hT] at hz'; exact ⟨T, hT, eqTy_erase hz'⟩

/-- What the program assumes about function values holds alike of those after a step, and of those that the typed
relation relates, whatever the leaf relation. -/
class AsmsSim (P : Program) : Prop where
  same : ∀ {O : Oracle} {S : Prop} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs vs' : List Binding} {p : Expr}, Two O P S GT σ Γ tys vs vs' →
    assumedAt GT σ Γ p = true →
      O.assumption_holds P (capture (.Env tys vs) p) p = O.assumption_holds P (capture (.Env tys vs') p) p ∧
        O.assumption_fails P (capture (.Env tys vs) p) p = O.assumption_fails P (capture (.Env tys vs') p) p
  alike : ∀ {O : Oracle} {Ws : Oracle → Prop} {l : Leaf}, AsmAt Ws O O P l
  /-- The invariants of the program give Booleans, so that building related data values asks for
  no assumption. -/
  invs : invsFixed P = true

omit hO in
/-- They do where the functions of the program assume nothing about function values and its
invariants give Booleans. -/
theorem asmsSim_of_fixed (h : asmsInvsFixed P = true) : AsmsSim P where
  same W ha := by
    rw [capture_sameVar W (sameVars_of_fixed ((Bool.and_eq_true ..).mp h).1 W.gt ha)]
    exact ⟨rfl, rfl⟩
  alike := asmAt_of_fixed ((Bool.and_eq_true ..).mp h).1
  invs := ((Bool.and_eq_true ..).mp h).2

variable [hAs : AsmsSim P]

omit hO in
theorem sim_propAssume (W : Two O P S GT σ Γ tys vs vs') {p a a' : Expr}
    (he : (eqVars (pCs P) (pSs P) Γ p || assumedAt GT σ Γ p) = true) (h : Run O P S n tys vs vs' a a') :
    Run O P S n tys vs vs' (.PropAssume p a) (.PropAssume p a') := by
  obtain ⟨h1, h2⟩ : O.assumption_holds P (capture (.Env tys vs) p) p = O.assumption_holds P (capture (.Env tys vs') p) p ∧
      O.assumption_fails P (capture (.Env tys vs) p) p = O.assumption_fails P (capture (.Env tys vs') p) p := by
    rcases (Bool.or_eq_true ..).mp he with he | he
    · rw [capture_sameVar W (sameVar_eqVars he)]; exact ⟨rfl, rfl⟩
    · exact hAs.same W he
  unfold Run
  open_eval
  rw [h1, h2]
  simp only [dite_true]
  split
  · exact h
  · split
    · exact .stuck
    · exact .oof

omit hO in
theorem sim_lambda (W : Two O P S GT σ Γ tys vs vs') {ps : List Param} {b b' : Expr} {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.Lambda ps b') = some T) (hB : CtxBound Γ vs' (.Lambda ps b'))
    {Fs : List Fact}
    (hX : b = b' ∨ (σ = [] → tys = []) ∧ Bnd Γ vs' ∧ PathH O P Fs (.Env tys vs') ∧
      XR O P S GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) (Fs.filterMap (dropPath (param_ids ps))) b b') :
    Run O P S n tys vs vs' (.Lambda ps b) (.Lambda ps b') := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  case isFalse => cases ht
  obtain ⟨U, hb, _⟩ := Option.map_eq_some_iff.1 ht
  open_eval
  exact .ok (.clo GT W.gt σ Γ Fs hb W.val W.tys W.env.dom W.env.rel hB hX rfl rfl)

/-! ## The term itself, in environments of related values -/

section
include H

/-- A type-checked term run in an environment of related values follows its run before. -/
theorem sim_refl : ∀ (k : Nat) {e : Expr}, sizeOf e < k → ∀ {Γ : List (Id × Ty)} {T : Ty}
    {vs vs' : List Binding}, Two O P S GT σ Γ tys vs vs' → tcE (pCs P) (pSs P) GT σ Γ e = some T →
    CtxBound Γ vs' e → Run O P S n tys vs vs' e e
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, e, hk, Γ, T, vs, vs', W, ht, hB => by
    have ih : ∀ {a : Expr} {U : Ty}, sizeOf a < k → (∀ x, occurs_free x a = true → occurs_free x e = true) →
        tcE (pCs P) (pSs P) GT σ Γ a = some U → Run O P S n tys vs vs' a a :=
      fun ha hf hU => sim_refl k ha W hU fun x hx => hB x (hf x hx)
    cases hv : view e with
    | some q =>
      obtain ⟨op, es⟩ := q
      refine sim_view hO H hAs.invs W hv hv (List.forall₂_same.2 fun a ha => ?_) hB ht
      obtain ⟨U, hU⟩ := view_typed hv ht a ha
      have := view_sub hv ha
      exact ih (by omega) this.2 hU
    | none =>
      have boolT : ∀ {c : Expr}, isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ c) = true →
          ∃ U, tcE (pCs P) (pSs P) GT σ Γ c = some U := fun {c} h => by
        cases h1 : tcE (pCs P) (pSs P) GT σ Γ c
        · simp [h1, isTy] at h
        · exact ⟨_, rfl⟩
      have err : ∀ {a : Expr}, isError a = true → Run O P S n tys vs vs' a a := fun {a} h => by
        cases a <;> simp only [isError, Bool.false_eq_true] at h
        unfold Run; simp only [eval]; exact .stuck
      cases e <;> simp only [view, reduceCtorEq] at hv
      case Variable x =>
        unfold Run
        simp only [eval, env_vars]
        rcases Inox.Canon.lookup_cases vs x with ⟨a, h⟩ | h
        · obtain ⟨a', h'⟩ := (W.env.dom x).1 ⟨a, h⟩
          rw [h, h']; exact .ok (W.env.rel x a a' h h')
        · rcases Inox.Canon.lookup_cases vs' x with ⟨a, h'⟩ | h'
          · obtain ⟨a', h''⟩ := (W.env.dom x).2 ⟨a, h'⟩
            rw [h] at h''; cases h''
          · rw [h, h']; exact .stuck
      case Let x v b =>
        simp only [Expr.Let.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next U hU =>
          have hBv : CtxBound Γ vs' v := fun y hy => hB y (by simp [occurs_free, hy])
          refine sim_let (ih (by omega) (fun y hy => by simp [occurs_free, hy]) hU) fun w w' m hw hm => ?_
          exact sim_refl k (by omega) ⟨W.gt, W.tys, ctxV_cons W.val x (tcv_eval hO.rest hO.call m GT
            W.gt σ Γ v U tys vs' hU W.val hBv W.tys w' hm), W.env.cons x hw⟩ ht
            (.cons (fun y hy hyb => hB y (by simp [occurs_free, hy, hyb])) _ _)
        · cases ht
      case Lambda ps b => exact sim_lambda (Fs := []) W ht hB (.inl rfl)
      case IfExpr c a b =>
        simp only [Expr.IfExpr.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next hc =>
          obtain ⟨_, hc⟩ := boolT hc
          have ha' : isError a = true ∨ ∃ U, tcE (pCs P) (pSs P) GT σ Γ a = some U := by
            cases h1 : isError a
            · refine .inr ?_
              cases h2 : tcE (pCs P) (pSs P) GT σ Γ a
              · simp [h1, h2] at ht
              · exact ⟨_, rfl⟩
            · exact .inl rfl
          have hb' : isError b = true ∨ ∃ U, tcE (pCs P) (pSs P) GT σ Γ b = some U := by
            cases h1 : isError b
            · refine .inr ?_
              cases h2 : tcE (pCs P) (pSs P) GT σ Γ b
              · simp [h1, h2] at ht
              · exact ⟨_, rfl⟩
            · exact .inl rfl
          exact sim_if (ih (by omega) (fun y hy => by simp [occurs_free, hy]) hc)
            (fun _ => ha'.elim err fun ⟨_, h⟩ => ih (by omega) (fun y hy => by simp [occurs_free, hy]) h)
            (fun _ => hb'.elim err fun ⟨_, h⟩ => ih (by omega) (fun y hy => by simp [occurs_free, hy]) h)
        · cases ht
      case Assume c a =>
        simp only [Expr.Assume.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next hc =>
          obtain ⟨_, hc⟩ := boolT hc
          exact sim_assume (ih (by omega) (fun y hy => by simp [occurs_free, hy]) hc)
            fun _ => ih (by omega) (fun y hy => by simp [occurs_free, hy]) ht
        · cases ht
      case Implies c a =>
        simp only [Expr.Implies.sizeOf_spec] at hk
        simp only [tcE, Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
        obtain ⟨_, hc⟩ := boolT ht.1.1
        obtain ⟨_, ha⟩ := boolT ht.1.2
        exact sim_implies (ih (by omega) (fun y hy => by simp [occurs_free, hy]) hc)
          fun _ => ih (by omega) (fun y hy => by simp [occurs_free, hy]) ha
      case PropAssume p a =>
        simp only [Expr.PropAssume.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next hp =>
          exact sim_propAssume W hp (ih (by omega) (fun y hy => by simp [occurs_free, hy]) ht)
        · cases ht
      case And es =>
        simp only [Expr.And.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next As hAs =>
          unfold Run
          simp only [eval]
          refine sim_and (partRuns_refl fun a ha => ?_)
          obtain ⟨U, _, hU⟩ := tcL_mem hAs a ha
          have := List.sizeOf_lt_of_mem ha
          exact ih (by omega) (fun y hy => by simp [occurs_free, occurs_free_exprs_of_mem hy ha]) hU
        · cases ht
      case Or es =>
        simp only [Expr.Or.sizeOf_spec] at hk
        simp only [tcE] at ht
        split at ht
        · next As hAs =>
          unfold Run
          simp only [eval]
          refine sim_or (partRuns_refl fun a ha => ?_)
          obtain ⟨U, _, hU⟩ := tcL_mem hAs a ha
          have := List.sizeOf_lt_of_mem ha
          exact ih (by omega) (fun y hy => by simp [occurs_free, occurs_free_exprs_of_mem hy ha]) hU
        · cases ht
      all_goals first
        | (simp [tcE] at ht; done)
        | (unfold Run; simp only [eval]; exact .const .refl _)
        | (unfold Run; simp only [eval]; exact .ok (.prop _ _ _ _))

/-- The term after a step at any position of it, run in an environment of related values, follows
the term before the step. -/
theorem sim_step (h0 : σ = [] → tys = []) {Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr}
    (h : XR O P S GT σ Γ Fs e e') :
    ∀ {vs vs' : List Binding}, Two O P S GT σ Γ tys vs vs' → Bnd Γ vs' → PathH O P Fs (.Env tys vs') →
    (isError e' = true ∨ ∃ T, tcE (pCs P) (pSs P) GT σ Γ e' = some T) → Run O P S n tys vs vs' e e' := by
  have boolT : ∀ {Γ : List (Id × Ty)} {c : Expr}, isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ c) = true →
      ∃ U, tcE (pCs P) (pSs P) GT σ Γ c = some U := fun {Γ c} h => by
    cases h1 : tcE (pCs P) (pSs P) GT σ Γ c
    · simp [h1, isTy] at h
    · exact ⟨_, rfl⟩
  have err : ∀ {vs vs' : List Binding} {a : Expr}, isError a = true → Run O P S n tys vs vs' a a :=
    fun {vs vs' a} h => by
      cases a <;> simp only [isError, Bool.false_eq_true] at h
      unfold Run; simp only [eval]; exact .stuck
  have self : ∀ {Γ : List (Id × Ty)} {vs vs' : List Binding} {a : Expr}, Two O P S GT σ Γ tys vs vs' →
      Bnd Γ vs' → (isError a = true ∨ ∃ T, tcE (pCs P) (pSs P) GT σ Γ a = some T) →
      Run O P S n tys vs vs' a a := fun W hb h =>
    h.elim err fun ⟨_, h⟩ => sim_refl hO H _ (Nat.lt_succ_self _) W h (bnd_bound hb _)
  have ifT : ∀ {Γ : List (Id × Ty)} {c a b : Expr} {T : Ty},
      tcE (pCs P) (pSs P) GT σ Γ (.IfExpr c a b) = some T →
      (∃ U, tcE (pCs P) (pSs P) GT σ Γ c = some U) ∧
        (isError a = true ∨ ∃ U, tcE (pCs P) (pSs P) GT σ Γ a = some U) ∧
        (isError b = true ∨ ∃ U, tcE (pCs P) (pSs P) GT σ Γ b = some U) := by
    intro Γ c a b T ht
    simp only [tcE] at ht
    split at ht
    · next hc =>
      refine ⟨boolT hc, ?_, ?_⟩
      · cases h1 : isError a
        · refine .inr ?_
          cases h2 : tcE (pCs P) (pSs P) GT σ Γ a
          · simp [h1, h2] at ht
          · exact ⟨_, rfl⟩
        · exact .inl rfl
      · cases h1 : isError b
        · refine .inr ?_
          cases h2 : tcE (pCs P) (pSs P) GT σ Γ b
          · simp [h1, h2] at ht
          · exact ⟨_, rfl⟩
        · exact .inl rfl
    · cases ht
  induction h with
  | root h =>
    rename_i Γ Fs e e'
    intro vs vs' W hb hP _
    obtain ⟨⟨T, ht⟩, hr⟩ := h
    obtain ⟨h1, h2⟩ := hr tys vs' W.tys h0 hb W.val hP
    have hs := self W hb (.inr ⟨T, ht⟩)
    constructor
    · intro x hx
      obtain ⟨N, y, hxy, hN⟩ := hs.1 x hx
      obtain ⟨k, hk⟩ := h1 N y (hN N (Int.le_refl _))
      exact ⟨k, y, hxy, fun m hm => eval_le hO hm hk⟩
    · intro hS hx
      obtain ⟨N, hN⟩ := hs.2 hS hx
      obtain ⟨k, hk⟩ := h2 hS N (hN N (Int.le_refl _))
      exact ⟨k, fun m hm => (hO.eval hm _ _).stuck hk⟩
  | op hv hv' _ ih =>
    intro vs vs' W hb hP ht
    rcases ht with he | ⟨T, ht⟩
    · rename_i e' _ _ _ _ _ _
      cases e' <;> simp only [isError, Bool.false_eq_true] at he
      simp [view] at hv'
    · have typed := view_typed hv' ht
      refine sim_view hO H hAs.invs W hv hv' ?_ (bnd_bound hb _) ht
      refine List.rel_append (List.forall₂_same.2 fun a ha => ?_)
        (.cons (ih W hb hP (.inr (typed _ (by simp)))) (List.forall₂_same.2 fun a ha => ?_))
      · exact self W hb (.inr (typed a (by simp [ha])))
      · exact self W hb (.inr (typed a (by simp [ha])))
  | letVal _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE] at ht
    split at ht
    · next U hU =>
      refine sim_let (ih W hb hP (.inr ⟨U, hU⟩)) fun w w' m hw hm => ?_
      exact self ⟨W.gt, W.tys, ctxV_cons W.val _ (tcv_eval hO.rest hO.call m GT W.gt σ _ _ U tys vs' hU
        W.val (bnd_bound hb _) W.tys w' hm), W.env.cons _ hw⟩ (bnd_cons hb _ _ _) (.inr ⟨T, ht⟩)
    · cases ht
  | letBody hT _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, hT] at ht
    refine sim_let (self W hb (.inr ⟨_, hT⟩)) fun w w' m hw hm => ?_
    exact ih ⟨W.gt, W.tys, ctxV_cons W.val _ (tcv_eval hO.rest hO.call m GT W.gt σ _ _ _ tys vs' hT
      W.val (bnd_bound hb _) W.tys w' hm), W.env.cons _ hw⟩ (bnd_cons hb _ _ _) (letPath_hold hP hm)
      (.inr ⟨T, ht⟩)
  | lambda h _ =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    exact sim_lambda W ht (bnd_bound hb _) (.inr ⟨h0, hb, hP, h⟩)
  | ifC _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    obtain ⟨h1, h2, h3⟩ := ifT ht
    exact sim_if (ih W hb hP (.inr h1)) (fun _ => self W hb h2) fun _ => self W hb h3
  | ifT _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    obtain ⟨h1, h2, h3⟩ := ifT ht
    exact sim_if (self W hb (.inr h1)) (fun hc => ih W hb (pathH_snoc hP hc) h2) fun _ => self W hb h3
  | ifF _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    obtain ⟨h1, h2, h3⟩ := ifT ht
    exact sim_if (self W hb (.inr h1)) (fun _ => self W hb h2) fun hc =>
      ih W hb (pathH_snoc hP (eval_not_false hc)) h3
  | assumeC _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, Option.ite_none_right_eq_some] at ht
    exact sim_assume (ih W hb hP (.inr (boolT ht.1))) fun _ => self W hb (.inr ⟨T, ht.2⟩)
  | assumeB _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, Option.ite_none_right_eq_some] at ht
    exact sim_assume (self W hb (.inr (boolT ht.1))) fun hc => ih W hb (pathH_snoc hP hc) (.inr ⟨T, ht.2⟩)
  | impliesC _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
    exact sim_implies (ih W hb hP (.inr (boolT ht.1.1))) fun _ => self W hb (.inr (boolT ht.1.2))
  | impliesB _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
    exact sim_implies (self W hb (.inr (boolT ht.1.1))) fun hc =>
      ih W hb (pathH_snoc hP hc) (.inr (boolT ht.1.2))
  | propAssume _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE, Option.ite_none_right_eq_some] at ht
    exact sim_propAssume W ht.1 (ih W hb hP (.inr ⟨T, ht.2⟩))
  | and _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE] at ht
    split at ht
    · next As hAs =>
      have typed := fun a ha => let ⟨U, _, hU⟩ := tcL_mem hAs a ha; self W hb (.inr ⟨U, hU⟩)
      unfold Run
      simp only [eval]
      refine sim_and (partRuns_at (fun a ha => typed a (by simp [ha])) (fun hl => ?_)
        fun a ha => typed a (by simp [ha]))
      obtain ⟨U, _, hU⟩ := tcL_mem hAs _ (List.mem_append_right _ (.head _))
      refine ih W hb (pathH_append hP fun f hf => ?_) (.inr ⟨U, hU⟩)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact hl b hb
    · cases ht
  | or _ ih =>
    intro vs vs' W hb hP ht
    obtain he | ⟨T, ht⟩ := ht
    · simp [isError] at he
    simp only [tcE] at ht
    split at ht
    · next As hAs =>
      have typed := fun a ha => let ⟨U, _, hU⟩ := tcL_mem hAs a ha; self W hb (.inr ⟨U, hU⟩)
      unfold Run
      simp only [eval]
      refine sim_or (partRuns_at (fun a ha => typed a (by simp [ha])) (fun hl => ?_)
        fun a ha => typed a (by simp [ha]))
      obtain ⟨U, _, hU⟩ := tcL_mem hAs _ (List.mem_append_right _ (.head _))
      refine ih W hb (pathH_append hP fun f hf => ?_) (.inr ⟨U, hU⟩)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact eval_not_false (hl b hb)
    · cases ht

end

omit hO in
theorem simH_of (hO : EvalOk O P) : ∀ (k : Nat) (n : Int), n.toNat ≤ k → SimH O P S n := by
  have step : ∀ n : Int, (0 < n → SimH O P S (n - 1)) → SimH O P S n := by
    intro n H GT σ Γ tys vs vs' W e e' T ht hB hs
    rcases hs with rfl | ⟨Fs, h0, hb, hP, hx⟩
    · exact sim_refl hO H _ (Nat.lt_succ_self _) W ht hB
    · exact sim_step hO H h0 hx W hb hP (.inr ⟨T, ht⟩)
  intro k
  induction k with
  | zero => exact fun n hn => step n fun h => absurd h (by omega)
  | succ k ih => exact fun n hn => step n fun h => ih (n - 1) (by omega)

/-- The term after a step has the values of the term before it up to closures whose bodies differ by
steps, and, given `S`, it gets stuck where the term before does. -/
theorem run_step {Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr} (hx : XR O P S GT σ Γ Fs e e')
    (hGT : GTOk P GT) (hσ : TyAgree σ tys) (h0 : σ = [] → tys = []) (hb : Bnd Γ vs) (hV : CtxW O P Γ vs)
    (hP : PathH O P Fs (.Env tys vs)) {T : Ty} (ht : tcE (pCs P) (pSs P) GT σ Γ e' = some T) (n : Int) :
    Run O P S n tys vs vs e e' :=
  simH_of hO _ n (Nat.le_refl _) GT σ Γ tys vs vs ⟨hGT, hσ, hV, .refl vs⟩ e e' T ht (bnd_bound hb _)
    (.inr ⟨Fs, h0, hb, hP, hx⟩)

omit hO in
theorem split_at {es : List Expr} {i : Nat} {t : Expr} (h : es[i]? = some t) (a : Expr) :
    es = es.take i ++ t :: es.drop (i + 1) ∧ es.set i a = es.take i ++ a :: es.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨by simp, by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]⟩

omit hO in
/-- `stepIn` takes a step at a position. -/
theorem stepIn_xr {r : List (Id × Ty) → List Fact → Expr → Option Expr}
    (hr : ∀ Γ Fs e e', r Γ Fs e = some e' → PartStep O P S GT σ Γ Fs e e') :
    ∀ (p : List Nat) (Γ : List (Id × Ty)) (Fs : List Fact) (e e' : Expr),
      stepIn (pCs P) (pSs P) GT σ r Γ Fs p e = some e' → XR O P S GT σ Γ Fs e e'
  | [], Γ, Fs, e, e', h => .root (hr Γ Fs e e' (by simpa only [stepIn] using h))
  | i :: p, Γ, Fs, e, e', h => by
    have ih := stepIn_xr hr p
    rw [stepIn.eq_def] at h
    simp only at h
    split at h
    · split at h
      · obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .letBody hT (ih _ _ _ _ hb)
      · split at h
        · next q =>
          obtain ⟨v', hv, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .letVal (stepIn_xr hr q _ _ _ _ hv)
        · cases h
    · split at h
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .lambda (ih _ _ _ _ hb)
      · cases h
    · split at h
      · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .ifC (ih _ _ _ _ hs)
      · split at h
        · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .ifT (ih _ _ _ _ hs)
        · split at h
          · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .ifF (ih _ _ _ _ hs)
          · cases h
    · split at h
      · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .assumeC (ih _ _ _ _ hs)
      · split at h
        · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .assumeB (ih _ _ _ _ hs)
        · cases h
    · split at h
      · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .impliesC (ih _ _ _ _ hs)
      · split at h
        · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact .impliesB (ih _ _ _ _ hs)
        · cases h
    · split at h
      · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .propAssume (ih _ _ _ _ hs)
      · cases h
    · next es =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨h1, h2⟩ := split_at ht a
      have := XR.and (r := es.drop (i - 1 + 1)) (ih _ _ _ _ ha)
      rwa [← h1, ← h2] at this
    · next es =>
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨h1, h2⟩ := split_at ht a
      have := XR.or (r := es.drop (i - 1 + 1)) (ih _ _ _ _ ha)
      rwa [← h1, ← h2] at this
    · obtain ⟨⟨op, es⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨h1, h2⟩ := split_at ht a
      have hw' := (view_op hw).2 (es.set (i - 1) a) (by simp)
      simp only at ht ha h1 h2
      simp only [h2] at hw' ⊢
      rw [h1] at hw
      exact .op hw hw' (ih _ _ _ _ ha)
termination_by p => p.length

end

end

end Inox.Joined.Follow
