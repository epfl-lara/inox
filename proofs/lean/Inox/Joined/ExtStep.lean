/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtArg
public import Inox.Joined.LamTR
public import Inox.Bridge.Complete
public import Inox.Truth
public import Inox.TypedTerms.PairTypes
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
# Steps inside the operands of extensional equalities

An operand of an extensional equality may be a lambda whose body a step rewrites: `x => x + 0` is `x => x`. It may be
a call that evaluates to a lambda: `add(1)` is `x => x + 1`. The closures before and after the step are different
values with the same results at all arguments (`SameUpTo`), or tuples or datatypes of such values. So the extensional
equality of one with any value of its type is determined where that of the other is, with the same answer
(`ext_same`), whatever the types of the arguments and of the results are. `extStep` takes such steps.

An extensional equality of an operand with itself, up to the names of the parameters of lambdas, holds wherever it
is decided (`sameOperands`), also where the operand is a curried lambda or has captures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow
open Inox.Lowered (exprEq exprEq_eq)
open Inox.ClosedEval (noSortEq)

section
variable {O : Oracle} {P : Program}

/-! ## Operands that are the same -/

/-- The types at which `ext_refl` shows values extensionally equal to themselves: the first-order ones, tuples of such
types, and the types of functions to such types. -/
def reflTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ U => reflTy cs ss U
  | .TupleType Ts => Ts.attach.all fun T => reflTy cs ss T.1
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
termination_by T => sizeOf T
decreasing_by all_goals first | (have := List.sizeOf_lt_of_mem T.2; simp only [Ty.TupleType.sizeOf_spec]; omega) | (simp only [Ty.FunctionType.sizeOf_spec]; omega)

/-- Whether the semantics types only values of type-checked closures at the types of the arguments of the functions
in the parts of `T` (`argsOk`). -/
def partArgsOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (ctxTy fns cs ss) && partArgsOk fns cs ss U
  | .TupleType Ts => Ts.attach.all fun T => partArgsOk fns cs ss T.1
  | _ => true
termination_by T => sizeOf T
decreasing_by all_goals first | (have := List.sizeOf_lt_of_mem T.2; simp only [Ty.TupleType.sizeOf_spec]; omega) | (simp only [Ty.FunctionType.sizeOf_spec]; omega)

/-- **A value is extensionally equal to itself**, where the program compares functions by their values. -/
theorem ext_refl (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hE : IsExt P) : ∀ (n : Nat) (T : Ty), sizeOf T < n →
    erase T = T → reflTy (pCs P) (pSs P) T = true → partArgsOk (progFuns P) (pCs P) (pSs P) T = true →
    ∀ {v : Value}, TCW O P T v → O.ext_equal P v v = true := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
  intro T hn hT hS hA v hv
  have fo : (foTy (pSs P) (foSorts (pCs P) (pSs P)) T && foKeys (pCs P) (pSs P) T) = true →
      O.ext_equal P v v = true := fun h =>
    (ext_canonD hO hEC (sizeOf v + 1) T v v (by omega) (by omega) (Bool.and_eq_true_iff.1 h).1
      (.of_foKeys (Bool.and_eq_true_iff.1 h).2) (tcv_valTy hv) (tcv_valTy hv)).2 rfl
  cases T <;> try (exact fo (by simpa only [reflTy] using hS))
  case TupleType Ts =>
    simp only [reflTy, partArgsOk, List.all_eq_true] at hS hA
    simp only [erase, Ty.TupleType.injEq] at hT
    simp only [Ty.TupleType.sizeOf_spec] at hn
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rw [ext_tuple hEC]
    have key : ∀ (Us : List Ty) (ys : List Value), (∀ U ∈ Us, U ∈ Ts) → erase_all Us = Us → TCWL O P Us ys →
        all_ext_equal O P ys ys = true := by
      intro Us
      induction Us with
      | nil => intro ys _ _ h; cases h; simp [all_ext_equal]
      | cons U Us ihU =>
        intro ys hm he h
        simp only [erase_all, List.cons.injEq] at he
        cases h with
        | cons h hs =>
        have hU := hm U (.head _)
        exact all_ext_cons.2 ⟨ih U (by have := List.sizeOf_lt_of_mem hU; omega) he.1 (hS ⟨U, hU⟩ (List.mem_attach _ _))
          (hA ⟨U, hU⟩ (List.mem_attach _ _)) h, ihU _ (fun U h => hm U (.tail _ h)) he.2 hs⟩
    exact key Ts xs (fun _ h => h) hT hx
  case FunctionType Ts U =>
    simp only [reflTy, partArgsOk, Bool.and_eq_true] at hS hA
    simp only [erase, Ty.FunctionType.injEq] at hT
    simp only [Ty.FunctionType.sizeOf_spec] at hn
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure hv
    rw [ext_equal_closure hO hE (hEC.out P _ _), tcv_params hO.toSoundRest hv]
    intro xs hx
    have hx' : TCWL O P Ts xs := by
      have := open_tcwl hO hTW hA.1 (openAns_of (qa := O.answer) ⟨hTW.respecting, hTW.detC⟩ hx)
      rwa [hT.1] at this
    by_cases hr : ∃ r, Has O P (.ClosureV ps b e) xs r
    · obtain ⟨r, m, hm⟩ := hr
      have hQ := evalOk_of_sound (P := P) hO
      exact .inr ⟨r, r, ⟨m, hm⟩, ⟨m, hm⟩, ih U (by omega) hT.2 hS hA.2
        (tcva_apply (fun _ => tcva_eval_at hQ.rest hQ.call _) hv hx' hm)⟩
    · exact .inl ⟨fun r h => hr ⟨r, h⟩, fun r h => hr ⟨r, h⟩⟩

/-- Whether `e` is the extensional equality of an operand with itself, up to the names of the parameters of lambdas,
where the program compares functions by their values. -/
def sameOperands (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (fe : Bool) (Γ : List (Id × Ty)) : Expr → Bool
  | .ExtEquals a b => fe && (Inox.Lowered.exprEq 1000 a b || (match a, b with
        | .Lambda ps c, .Lambda ps' c' =>
          (Inox.TypedTerms.pairEx (exprDepth c + 2) [] [] [] (.Lambda ps c) (.Lambda ps' c')).join.any fun xs => xs.all fun | .IdPair x y => x == y
        | _, _ => false)) &&
      inCtx Γ a && (tcE cs ss (gt a) [] Γ a).any fun T => reflTy cs ss (erase T) && partArgsOk fns cs ss (erase T)
  | _ => false

theorem sameOperands_true (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {fe : Bool} (hfe : fe = true → IsExt P)
    {Γ : List (Id × Ty)} {e : Expr} (h : sameOperands (pCs P) (pSs P) gt (progFuns P) fe Γ e = true)
    (Fs : List Fact) : RefinesH O P (CtxH O P Γ) Fs e (.BooleanLiteral true) := by
  unfold sameOperands at h
  split at h
  swap
  · cases h
  next a b =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf, hs⟩, hi⟩, hT⟩ := h
  obtain ⟨T, hT, hS⟩ : ∃ T, tcE (pCs P) (pSs P) (gt a) [] Γ a = some T ∧
    (reflTy (pCs P) (pSs P) (erase T) && partArgsOk (progFuns P) (pCs P) (pSs P) (erase T)) = true := by
      simpa only [Option.any_eq_true] using hT
  rw [Bool.and_eq_true] at hS
  intro n env r _ hH ht
  obtain ⟨vars, rfl, -⟩ := id hH
  rw [ftruthA] at ht
  split at ht <;> try cases ht
  next v hv =>
  split at ht <;> try cases ht
  next w hw =>
  split at ht
  swap
  · cases ht
  cases ht
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, hk⟩ := ctxH_keep ansAsm_mix hH
  have tv : TCW O P (erase T) v := by
    have hv := hv
    rw [hk a hi] at hv
    exact tcv_oracle (tcv_eval_sub hE.rest hE.call n (hG _) hT hV (fun x _ => hB x) tyAgree_nil hv)
  have self := ext_refl hO hTW hEC (hfe hf) _ (erase T) (Nat.lt_succ_self _) (erase_erase T) hS.1 hS.2 tv
  -- the values of the operands are equivalent
  have ev : Inox.Equivalent.EV v w := by
    rcases Bool.or_eq_true _ _ ▸ hs with hs | hs
    · cases exprEq_eq _ _ _ hs
      rw [hv] at hw; cases hw
      exact Inox.Equivalent.eqv_refl v
    · split at hs
      swap
      · cases hs
      next ps c ps' c' =>
      rw [Option.any_eq_true] at hs
      obtain ⟨xs, hp, hx⟩ := hs
      have hp := Inox.TypedTerms.pairEx_eq (Option.join_eq_some_iff.mp hp)
      rw [fevalA] at hv hw
      cases hv; cases hw
      refine clo_ev_pairs hp fun x y hm => ?_
      have : x = y := by simpa using List.all_eq_true.1 hx _ hm
      subst this
      obtain ⟨f1, f2⟩ := Inox.Equivalent.fr_expr hp hm
      rw [Inox.Canon.lookup_sort_trim f1, Inox.Canon.lookup_sort_trim f2]
      cases lookup_var vars x with
      | Ok u => exact Inox.Equivalent.eqv_refl u
      | _ => trivial
  have : O.ext_equal P v w = O.ext_equal P v v :=
    hTW.respecting _ _ (.inr (.step (.ext_equal (Inox.Equivalent.eqv_refl v) (Inox.Equivalent.eqv_symm ev))))
  exact ⟨0, by rw [this, self]; exact Inox.FMono.ftruth_of_bool (by rw [fevalA])⟩

/-! ## The steps -/

section
variable (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef)

/-- The term `e` whose part at the position `i` is what `R` gives of it, where the variables have values of the types
`Γ`: a part that `e` may not evaluate, or whose results are those of `e`. These are the bodies of lambdas and of lets,
the parts of conditionals, assumptions and connectives, and the arguments of tuples and of datatypes. -/
def partStep (R : List (Id × Ty) → Expr → Option Expr) (i : Nat) (Γ : List (Id × Ty)) (e : Expr) : Option Expr :=
  match i, e with
  | 2, .Lambda ps b =>
    if parsOk ps then (R (parCtx (fun _ => true) Γ ps) b).map (.Lambda ps ·) else none
  | 2, .Let x v b => (R (stepLetCtx cs ss gt Γ x v) b).map (.Let x v ·)
  | 1, .IfExpr c a b => (R Γ c).map (.IfExpr · a b)
  | 2, .IfExpr c a b => (R Γ a).map (.IfExpr c · b)
  | 3, .IfExpr c a b => (R Γ b).map (.IfExpr c a ·)
  | 1, .Assume c a => (R Γ c).map (.Assume · a)
  | 2, .Assume c a => (R Γ a).map (.Assume c ·)
  | 1, .Implies c a => (R Γ c).map (.Implies · a)
  | 2, .Implies c a => (R Γ a).map (.Implies c ·)
  | i + 1, .And es => (es[i]?).bind fun a => (R Γ a).map fun a' => .And (es.set i a')
  | i + 1, .Or es => (es[i]?).bind fun a => (R Γ a).map fun a' => .Or (es.set i a')
  | i + 1, .Tuple es => (es[i]?).bind fun a => (R Γ a).map fun a' => .Tuple (es.set i a')
  | i + 1, .ADT c tps es => if noInvCtor cs ss c && noSortEq cs ss c then
      (es[i]?).bind fun a => (R Γ a).map fun a' => .ADT c tps (es.set i a') else none
  | _, _ => none

/-- The term `e` whose operand at the position `i` is what `R` gives of it (`operandTo`), where the variables have
values of the types `Γ`. -/
def extOperandStep (R : List (Id × Ty) → Expr → Option Expr) (i : Nat) (Γ : List (Id × Ty)) (e : Expr) : Option Expr :=
  match i with
  | 0 => none
  | i + 1 => (view e).bind fun p => (p.2[i]?).bind fun a => (R Γ a).bind fun a' =>
      let e' := p.1 (p.2.set i a')
      if (operandTo cs ss gt Γ e a a' (p.1 (p.2.set i (.Variable holeId)))).any (exprEq 1000 · e') then some e' else none

/-- The let `.Let x v b` where the value `v` becomes what `R` gives of it (`operandTo`). -/
def valueStep (R : List (Id × Ty) → Expr → Option Expr) (Γ : List (Id × Ty)) (e : Expr) : Option Expr :=
  match e with
  | .Let x v b => (R Γ v).bind fun v' =>
      if (operandTo cs ss gt Γ e v v' (.Let x (.Variable holeId) b)).any (exprEq 1000 · (.Let x v' b)) then
        some (.Let x v' b) else none
  | _ => none

/-- The term `e` after the step `s` at the position `p` of it, where the variables have values of the types `Γ`: inside
of the bodies of lambdas and any other part, with the same results of functions (`lamTo`), or with the same values
(`typedStep`). -/
def lamStep (s : Step) : List Nat → List (Id × Ty) → Expr → Option Expr
  | [], Γ, e => (if lamTo cs ss gt fns 30 Γ [] e s.result then some s.result else none).or
    (typedStep cs ss gt fns Γ e { s with pos := [] })
  | i :: p, Γ, e => ((partStep cs ss gt (lamStep s p) i Γ e).or
      ((extOperandStep cs ss gt (lamStep s p) i Γ e).or
        (match i, p with
          | 1, 0 :: 1 :: q => valueStep cs ss gt (lamStep s q) Γ e
          | _, _ => none))).or
    (typedStep cs ss gt fns Γ e { s with pos := i :: p })

/-- The Boolean term `e` after the step `s` at any position of it (`lamStep`). -/
def boolStep (Γ : List (Id × Ty)) (s : Step) (e : Expr) : Option Expr :=
  if Inox.FMono.propForm e || !inCtx Γ e || !isBoolE cs ss (gt e) Γ e then none else
    (lamStep cs ss gt fns s s.pos Γ e).bind fun e' => if Inox.FMono.propForm e' then none else some e'

/-- The operand `a` of an extensional equality with `b` after the step `s` at the position `p` of it (`lamStep`), where
the two are of a type of `argsOk`. -/
def stepSide (Γ : List (Id × Ty)) (s : Step) (p : List Nat) (a b : Expr) : Option Expr :=
  let GT := gt (.Tuple [a, b])
  if inCtx Γ a && inCtx Γ b then
    (tcE cs ss GT [] Γ a).bind fun T => (tcE cs ss GT [] Γ b).bind fun T' =>
      if ebeq (erase T) (erase T') && argsOk fns cs ss (erase T) then lamStep cs ss gt fns s p Γ a else none
  else none

/-- The extensional equality `e` after the step `s`, in the operands that it compares. -/
def extStep (Γ : List (Id × Ty)) (s : Step) (e : Expr) : Option Expr :=
  match s.pos, e with
  | 1 :: p, .ExtEquals a b => (stepSide cs ss gt fns Γ s p a b).map (.ExtEquals · b)
  | 2 :: p, .ExtEquals a b => (stepSide cs ss gt fns Γ s p b a).map (.ExtEquals a ·)
  | _, _ => none

end

theorem sameR_refl {qa : Question → Bool} (E : List Binding) (e : Expr) : SameR O P qa 0 E E e e :=
  ⟨fun m v h => ⟨m, v, h, rfl⟩, fun m v h => ⟨m, v, h, rfl⟩⟩

theorem sameR_set {qa : Question → Bool} {n : Nat} {E : List Binding} : ∀ {es : List Expr} {i : Nat} {a a' : Expr},
    es[i]? = some a → SameR O P qa n E E a a' → List.Forall₂ (SameR O P qa n E E) es (es.set i a')
  | [], _, _, _, h, _ => by simp at h
  | e :: es, 0, _, _, h, hs => by
    simp at h; subst h
    exact .cons hs (forall2_refl (fun a => (sameR_refl E a).mono (Nat.zero_le _)) es)
  | e :: es, i + 1, _, _, h, hs => .cons ((sameR_refl E e).mono (Nat.zero_le _)) (sameR_set (by simpa using h) hs)

/-- The types of the variables in the body of a let, with any answers. -/
theorem stepLetCtx_any (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    (Γ : List (Id × Ty)) (x : Id) (v : Expr) (qa : Question → Bool) (n : Int) (w : Value) {vars : List Binding}
    (hH : CtxH O P Γ (.Env [] vars)) (hw : eval (O.withAnswers qa) P true n (.Env [] vars) v = .Ok w) :
    CtxH O P (stepLetCtx (pCs P) (pSs P) gt Γ x v) (.Env [] (.Binding x w :: vars)) := by
  have hd : CtxH O P (dropCtx [x] Γ) (.Env [] (.Binding x w :: vars)) :=
    ctxH_drop hH fun y hy => by
      simp only [List.mem_singleton] at hy
      simp only [lookup_var, hy, dite_false]
  simp only [stepLetCtx]
  split
  · next T hT =>
    simp only [Option.ite_none_right_eq_some] at hT
    obtain ⟨hB, hV⟩ := ctxH_bound hH hT.1
    have hE := evalOk_withAnswers (P := P) hO qa
    have := tcv_eval_sub hE.rest hE.call n (hG v) hT.2
      (fun x T a hx ha => tcv_oracle (hV x T a hx ha)) hB tyAgree_nil hw
    obtain ⟨_, e, hd⟩ := hd
    cases e
    refine ⟨_, rfl, fun y U hy => ?_⟩
    simp only [ibVarTy] at hy
    split at hy
    · next e => subst e; cases hy; exact ⟨w, by simp [lookup_var], tcv_oracle this⟩
    · exact hd y U hy
  · exact hd

theorem lamStep_same [AsmsSim P] (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {s : Step} : ∀ (p : List Nat) (Γ : List (Id × Ty)) (e e' : Expr),
      lamStep (pCs P) (pSs P) gt (progFuns P) s p Γ e = some e' → SameE O P Γ e e' := by
  have leaf : ∀ {Γ : List (Id × Ty)} {e e' : Expr} {s : Step},
      typedStep (pCs P) (pSs P) gt (progFuns P) Γ e s = some e' → SameE O P Γ e e' := fun h => by
    obtain ⟨h1, h2⟩ := typedStep_vals (Fs := []) hO hG h
    exact ⟨0, fun qa hqa E hH => ⟨fun m v hv => let ⟨k, hk⟩ := h1 qa _ hH (by simp) m v hv; ⟨k, v, hk, rfl⟩,
      fun m v hv => let ⟨k, hk⟩ := h2 qa _ hH (by simp) m v hv; ⟨k, v, hk, rfl⟩⟩⟩
  have part : ∀ {R : List (Id × Ty) → Expr → Option Expr}, (∀ Γ e e', R Γ e = some e' → SameE O P Γ e e') →
      ∀ (i : Nat) (Γ : List (Id × Ty)) (e e' : Expr), partStep (pCs P) (pSs P) gt R i Γ e = some e' → SameE O P Γ e e' := by
    intro R ih i Γ e e' h
    unfold partStep at h
    split at h
    · next ps b =>
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨hp, b', hb, rfl⟩ := h
      obtain ⟨n, hs⟩ := ih _ _ _ hb
      refine ⟨n + 1, fun qa hqa E hH => ?_⟩
      have res : erase_all (O.resolve_all [] (param_types ps)) = erase_all (param_types ps) := by
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, tyAgree_map tyAgree_nil]
        exact Inox.Lowered.tysEqB_eq hp
      have clo := sameN_lams (P := P) hO (n := n) (ps := ps) (ps' := ps) (b := b) (b' := b') (E := E) (F := E)
        rfl rfl fun qa' hqa' xs bs bs' hx hb hb' => by
          cases hb.symm.trans hb'
          have tx : TCWL O P (erase_all (param_types ps)) xs := by rwa [res] at hx
          exact hs qa' hqa' _ (parCtx_typed hH tx hb)
      constructor
      all_goals
        intro m v hv
        rw [eval] at hv
        cases hv
        exact ⟨0, _, by rw [eval], clo⟩
    · next x v b =>
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ hb
      refine ⟨n, fun qa hqa E hH => sameR_let hO fun m w hw => hs qa hqa _ ?_⟩
      exact stepLetCtx_any hO hG Γ x v qa m w hH hw
    · next c a b =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ hc
      exact ⟨0, fun qa hqa E hH => sameR_iteB hO (hs qa hqa E hH).bools⟩
    · next c a b =>
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ ha
      exact ⟨n, fun qa hqa E hH => sameR_ite hO (sameR_refl E c) (hs qa hqa E hH) ((sameR_refl E b).mono (Nat.zero_le _))⟩
    · next c a b =>
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ hb
      exact ⟨n, fun qa hqa E hH => sameR_ite hO (sameR_refl E c) ((sameR_refl E a).mono (Nat.zero_le _)) (hs qa hqa E hH)⟩
    · next c a =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ hc
      exact ⟨0, fun qa hqa E hH => sameR_assume hO (hs qa hqa E hH).bools (sameR_refl E a)⟩
    · next c a =>
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ ha
      exact ⟨n, fun qa hqa E hH => sameR_assume hO (sameB_refl E c) (hs qa hqa E hH)⟩
    · next c a =>
      obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ hc
      exact ⟨0, fun qa hqa E hH => have b := (hs qa hqa E hH).bools
        have hE := evalOk_withAnswers (P := P) hO qa
        sameR_vals (implies_to hE b (sameB_refl E a)) (implies_to hE b.symm (sameB_refl E a))⟩
    · next c a =>
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨n, hs⟩ := ih _ _ _ ha
      exact ⟨0, fun qa hqa E hH => have b := (hs qa hqa E hH).bools
        have hE := evalOk_withAnswers (P := P) hO qa
        sameR_vals (implies_to hE (sameB_refl E c) b) (implies_to hE (sameB_refl E c) b.symm)⟩
    · next j es =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', hs, rfl⟩ := h
      obtain ⟨n, hs⟩ := ih _ _ _ hs
      exact ⟨0, fun qa hqa E hH => have b := sameB_forall2 ha (hs qa hqa E hH).bools
        have hE := evalOk_withAnswers (P := P) hO qa
        sameR_vals (and_to hE b) (and_to hE (forall2_symm (fun _ _ => SameB.symm) b))⟩
    · next j es =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', hs, rfl⟩ := h
      obtain ⟨n, hs⟩ := ih _ _ _ hs
      exact ⟨0, fun qa hqa E hH => have b := sameB_forall2 ha (hs qa hqa E hH).bools
        have hE := evalOk_withAnswers (P := P) hO qa
        sameR_vals (or_to hE b) (or_to hE (forall2_symm (fun _ _ => SameB.symm) b))⟩
    · next j es =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', hs, rfl⟩ := h
      obtain ⟨n, hs⟩ := ih _ _ _ hs
      exact ⟨n + 1, fun qa hqa E hH => sameR_tuple hO (sameR_set ha (hs qa hqa E hH))⟩
    · next j c tps es _ _ =>
      simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Bool.and_eq_true] at h
      obtain ⟨⟨hc, hq⟩, a, ha, a', hs, rfl⟩ := h
      obtain ⟨n, hs⟩ := ih _ _ _ hs
      exact ⟨n + 1, fun qa hqa E hH => sameR_ctor hO hc hq (sameR_set ha (hs qa hqa E hH))⟩
    · cases h
  have operand : ∀ {R : List (Id × Ty) → Expr → Option Expr}, (∀ Γ e e', R Γ e = some e' → SameE O P Γ e e') →
      ∀ (i : Nat) (Γ : List (Id × Ty)) (e e' : Expr), extOperandStep (pCs P) (pSs P) gt R i Γ e = some e' → SameE O P Γ e e' := by
    intro R ih i Γ e e' h
    unfold extOperandStep at h
    split at h
    · cases h
    next i =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.any_eq_true, Option.some.injEq] at h
    obtain ⟨⟨op, es⟩, hv, a, ha, a', hs, ⟨e2, h, he⟩, rfl⟩ := h
    cases exprEq_eq _ _ _ he
    have hv' := (view_op hv).2 (es.set i a') List.length_set
    have hi : i < es.length := (List.getElem?_eq_some_iff.1 ha).1
    exact operandTo_same hO hG h (ih _ _ _ hs) (fun qa m env v h => view_strict hv h a (List.mem_of_getElem? ha))
      (fun qa m env v h => view_strict hv' h a' (List.mem_set hi _))
  have value : ∀ {R : List (Id × Ty) → Expr → Option Expr}, (∀ Γ e e', R Γ e = some e' → SameE O P Γ e e') →
      ∀ (Γ : List (Id × Ty)) (e e' : Expr), valueStep (pCs P) (pSs P) gt R Γ e = some e' → SameE O P Γ e e' := by
    intro R ih Γ e e' h
    unfold valueStep at h
    split at h
    swap
    · cases h
    next x v b =>
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.any_eq_true, Option.some.injEq] at h
    obtain ⟨v', hs, ⟨e2, h, he⟩, rfl⟩ := h
    cases exprEq_eq _ _ _ he
    have val : ∀ {qa : Question → Bool} {m : Int} {env : Env} {a r : _}, eval (O.withAnswers qa) P true m env (.Let x a b) = .Ok r →
        ∃ w, eval (O.withAnswers qa) P true m env a = .Ok w := fun {qa m env a r} h => by
      rw [eval] at h
      split at h
      · next hw => exact ⟨_, hw⟩
      all_goals cases h
    exact operandTo_same hO hG h (ih _ _ _ hs) (fun _ _ _ _ => val) (fun _ _ _ _ => val)
  intro p Γ e e' h0
  induction hp : p.length using Nat.strongRecOn generalizing p Γ e e' with
  | ind k ih =>
  subst hp
  have ih : ∀ q : List Nat, q.length < p.length → ∀ Γ e e', lamStep (pCs P) (pSs P) gt (progFuns P) s q Γ e = some e' →
      SameE O P Γ e e' := fun q hq Γ e e' h => ih _ hq q Γ e e' h rfl
  cases p with
  | nil =>
    rw [lamStep] at h0
    rcases Option.or_eq_some_iff.1 h0 with h | ⟨-, h⟩
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨hl, rfl⟩ := h
      exact ⟨30, fun qa hqa E hH => lamTo_same hO hG 30 Γ [] e _ hl qa hqa E E hH fun _ _ _ => by simp [SubV]⟩
    · exact leaf h
  | cons i p =>
    unfold lamStep at h0
    rcases Option.or_eq_some_iff.1 h0 with h | ⟨-, h⟩
    swap
    · exact leaf h
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact part (ih p (Nat.lt_succ_self _)) _ _ _ _ h
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact operand (ih p (Nat.lt_succ_self _)) _ _ _ _ h
    split at h
    · exact value (ih _ (by simp only [List.length_cons]; omega)) _ _ _ h
    · cases h

/-- A term with the same results as another has the values in the evaluator of the proofs that it has there. -/
theorem sameE_feval (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) {n : Nat} {E : List Binding} {e e' : Expr}
    (hs : SameR O P O.answer n E E e e') {m : Int} {v : Value} (hv : feval noGraph O P m (.Env [] E) e = .Ok v) :
    ∃ k v', feval noGraph O P k (.Env [] E) e' = .Ok v' ∧ SameUpTo O P n v v' :=
  let ⟨k, v', hk, h⟩ := hs.1 m v (Inox.Truth.feval_sound_guarded hO hT hv)
  ⟨k, v', Inox.Complete.feval_of_eval hO hR hT hk, h⟩

/-- A step at any position of a Boolean term keeps its values. -/
theorem boolStep_refines [AsmsSim P] (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {s : Step} {e e' : Expr}
    (h : boolStep (pCs P) (pSs P) gt (progFuns P) Γ s e = some e') (Fs : List Fact) :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  simp only [boolStep, Option.ite_none_left_eq_some, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false',
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨⟨hp, hi⟩, hb⟩, _, hs, hp', rfl⟩ := h
  obtain ⟨n, hs⟩ := lamStep_same hO hG _ _ _ _ hs
  intro m env r _ hH ht
  obtain ⟨vars, rfl, -⟩ := id hH
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp] at ht
  obtain ⟨hB, hV, hk⟩ := ctxH_keep ansAsm_mix hH
  have val : ∃ b, feval noGraph O P m (.Env [] vars) e = .Ok (.BoolV b) := by
    cases hv : feval noGraph O P m (.Env [] vars) e with
    | Ok v =>
      have hv' := hv
      rw [hk e hi, ← feval_mix] at hv'
      obtain ⟨b, rfl⟩ := isBoolE_ok hO (hG e) tyAgree_nil hB hV hb m v hv'
      exact ⟨b, rfl⟩
    | _ => rw [hv] at ht; simp [Inox.FMono.leafT] at ht
  obtain ⟨b, hv⟩ := val
  rw [hv] at ht
  have : b = r := by simpa [Inox.FMono.leafT] using ht
  subst this
  obtain ⟨k, v', hk, hv'⟩ := sameE_feval hO hR hT (hs O.answer hT.consistentC _ hH) hv
  cases sameN_bool hv'
  exact ⟨k, Inox.FMono.ftruth_of_bool hk⟩

/-- The operand after the step has a value of `SameUpTo`, that is compared alike. -/
theorem stepSide_same [AsmsSim P] (hO : O.Sound) (hR : O.Respects) (hTA : O.Answered) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {s : Step} {p : List Nat} {a b a' : Expr}
    (h : stepSide (pCs P) (pSs P) gt (progFuns P) Γ s p a b = some a') :
    ∃ n S T, partTysOk (progFuns P) (pCs P) (pSs P) S = true ∧ T ∈ S ∧ ∀ env, CtxH O P Γ env →
      ∀ m v w, feval noGraph O P m env a = .Ok v → feval noGraph O P m env b = .Ok w →
        ∃ k v', feval noGraph O P k env a' = .Ok v' ∧ SameUpTo O P n v v' ∧ TCW O P T v ∧ TCW O P T w := by
  simp only [stepSide, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Bool.and_eq_true] at h
  obtain ⟨⟨ia, ib⟩, T, ta, T', tb, ⟨he, hA⟩, hs⟩ := h
  have he := ebeq_sound he
  simp only [argsOk, Bool.and_eq_true] at hA
  obtain ⟨hS, hT⟩ := hA
  obtain ⟨U, hU, hT⟩ := List.any_eq_true.1 hT
  cases ebeq_sound hT
  obtain ⟨n, hs⟩ := lamStep_same hO hG _ _ _ _ hs
  refine ⟨n, _, _, hS, hU, fun env hH m v w hv hw => ?_⟩
  obtain ⟨vars, rfl, -⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, hk⟩ := ctxH_keep ansAsm_mix hH
  have ty : ∀ {c : Expr} {T : Ty} {n : Int} {v : Value}, inCtx Γ c = true →
      tcE (pCs P) (pSs P) (gt (.Tuple [a, b])) [] Γ c = some T →
      feval noGraph O P n (.Env [] vars) c = .Ok v → TCW O P (erase T) v := fun {c T n v} hi hT hv => by
    rw [hk c hi] at hv
    exact tcv_oracle (tcv_eval_sub hE.rest hE.call n (hG _) hT hV (fun x _ => hB x) tyAgree_nil hv)
  obtain ⟨k, v', hk', hs⟩ := sameE_feval hO hR hTA (hs O.answer hTA.consistentC _ hH) hv
  exact ⟨k, v', hk', hs, ty ia ta hv, he ▸ ty ib tb hw⟩

/-- **A step in the bodies of the lambdas that an extensional equality compares** keeps whether it holds. -/
theorem extStep_refines [AsmsSim P] (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {s : Step} {e e' : Expr}
    (h : extStep (pCs P) (pSs P) gt (progFuns P) Γ s e = some e') (Fs : List Fact) :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  have wfc : ∀ {f g : Value}, O.Det (.ext_equal P f g) (O.ext_equal P f g) ∨ O.WFC (.ext_equal P f g) →
      O.DetC Inox.QEquiv.SQ (.ext_equal P f g) (O.ext_equal P f g) := fun h => by
    rcases h with h | ⟨β, h⟩
    · exact hTW.detC_of_det h
    · have : O.ext_equal P _ _ = β := hTW.detC _ _ h
      exact this ▸ h
  have mono : ∀ {m k : Int} {env : Env} {c : Expr} {v : Value}, m ≤ k → feval noGraph O P m env c = .Ok v →
      feval noGraph O P k env c = .Ok v := fun hm hv => by
    rw [feval_mix] at hv ⊢
    exact ((evalOk_withAnswers (P := P) hO (mixAns O P)).eval hm _ _).ok hv
  -- the equality of the values after the step
  have key : ∀ {a b a' b' : Expr} {env : Env} {k : Int} {f g f' g' : Value} {r : Bool},
      O.DetC Inox.QEquiv.SQ (.ext_equal P f' g') r → feval noGraph O P k env a' = .Ok f' →
      feval noGraph O P k env b' = .Ok g' → ftruth noGraph O P k env (.ExtEquals a' b') = .Ok r :=
    fun {_ _ a' b' env k _ _ f' g' r} hd ha hb => by
    have he : O.ext_equal P f' g' = r := hTW.detC _ _ hd
    rw [ftruthA]
    simp only [ha, hb]
    rw [dite_eq_left_of_eq_true (eq_true (.inr ⟨r, hd⟩)), he]
  intro n env r _ hH ht
  unfold extStep at h
  split at h
  · next p a b _ =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨n', S, T, hS, hT, hs⟩ := stepSide_same hO hR hTW hG ha
    rw [ftruthA] at ht
    split at ht <;> try cases ht
    next f hf =>
    split at ht <;> try cases ht
    next g hg =>
    split at ht
    swap
    · cases ht
    next hd =>
    cases ht
    obtain ⟨k, f', hf', sf, t1, t3⟩ := hs env hH n f g hf hg
    exact ⟨max n k, key (a := a) (b := b) (f := f) (g := g) (ext_same hO hTW hS n' hT t1 t3 sf (sameN_refl _ _) _ (wfc hd))
      (mono (Int.le_max_right _ _) hf') (mono (Int.le_max_left _ _) hg)⟩
  · next p a b _ =>
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨n', S, T, hS, hT, hs⟩ := stepSide_same hO hR hTW hG hb
    rw [ftruthA] at ht
    split at ht <;> try cases ht
    next f hf =>
    split at ht <;> try cases ht
    next g hg =>
    split at ht
    swap
    · cases ht
    next hd =>
    cases ht
    obtain ⟨k, g', hg', sg, t1, t3⟩ := hs env hH n g f hg hf
    exact ⟨max n k, key (a := a) (b := b) (f := f) (g := g) (ext_same hO hTW hS n' hT t3 t1 (sameN_refl _ _) sg _ (wfc hd))
      (mono (Int.le_max_left _ _) hf) (mono (Int.le_max_right _ _) hg')⟩
  · cases h

end

end Inox.Joined
