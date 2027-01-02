/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamInstances
public import Inox.Joined.LamResults
public import Inox.Bridge.Complete
public import Inox.Joined.LamsPure
public import Inox.Joined.SafeUnints
public import Inox.Joined.SemRec
public import Inox.Joined.TotalFun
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
# The types of lambdas for the semantics, where functions are total

Where functions are total, the semantics gives the closure of a lambda a type of functions only where it has a value, of the type of
its result, at every argument of the types of its parameters. `lamTyped` finds that the body has one where its variables have
values of their types for the semantics (`hasTyE`): a lambda may capture function values and data that hold some, and apply them. Its
parameters are of types whose values the semantics types as the checker does (`shTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- What is known in the body of the lambda `l`, of the parameters `ids`, where the conditions `C` have their values: of
lambdas and calls, and those of the conditions that are of variables that the lambda captures. -/
def Known.bare (K : Known) (C : List (Bool × Expr)) (l : Expr) (ids : List Id) : Known :=
  { lams := K.lams, calls := K.calls, trues := C.filter fun p => (fvE p.2).all fun x => occurs_free x l && !ids.contains x }

/-- The type of the values of the lambda `l` for the semantics where the conditions `C` have their values, as that what the
body divides by isn't zero, and the values of its variables are of the types `S` for the semantics: that of the checker, where the body has a value of the type of the result at values of the types of the parameters. -/
def lamTyped (R : InputRead) (K : Known) (C : List (Bool × Expr)) (S : List (Id × Ty)) (l : Expr) : Option Ty :=
  match l with
  | .Lambda ps b =>
    let Γ := (fvE (.Lambda ps b)).filterMap fun x => (S.lookup x).map fun T => (x, erase T)
    if !R.exact && (fvE (.Lambda ps b)).all (fun x => (S.lookup x).any fun T => tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T)) &&
        noAsm R.safe b then
      match tcE R.ctors R.sorts (instL (lamGtU R (.Lambda ps b))) [] Γ (.Lambda ps b) with
      | some (.FunctionType Ts U) =>
        if (lamsPure R.ctors R.sorts (instL (lamGtU R (.Lambda ps b))) [] Γ (.Lambda ps b) && (param_ids ps).length == Ts.length) &&
            (Ts.all (shTy R.sorts (shSorts R.ctors R.sorts) true fun _ => true) &&
              tcvTys R.sorts (tcvSorts R.ctors R.sorts) Ts && congTys R.ctors R.sorts Ts) &&
            (congTy R.ctors R.sorts U && closedIn 1000 [] U &&
              (hasTyE R.funs R.ctors R.sorts (instL (lamGtU R (.Lambda ps b))) 1000 [] (underS S (.Lambda ps b) (param_ids ps) (some Ts))
                (K.bare C (.Lambda ps b) (param_ids ps)) ((param_ids ps).zip Ts ++ Γ) b).any (ebeq U)) then some (.FunctionType Ts U)
        else none
      | _ => none
    else none
  | _ => none

/-- `K` with the types of lambdas of `lamTyped` too. -/
def Known.withLams (R : InputRead) (K : Known) : Known :=
  { K with lams := fun C S l => (K.lams C S l).or (lamTyped R K C S l) }

theorem ibVarTy_filterMap {L : List (Id × Ty)} : ∀ {xs : List Id} {x : Id} {T : Ty},
    ibVarTy (xs.filterMap fun x => (L.lookup x).map fun T => (x, erase T)) x = some T →
    x ∈ xs ∧ ∃ T0, L.lookup x = some T0 ∧ T = erase T0
  | [], _, _, h => by simp [ibVarTy] at h
  | y :: ys, x, T, h => by
    cases hy : L.lookup y with
    | none =>
      simp only [List.filterMap_cons, hy, Option.map_none] at h
      obtain ⟨h1, h2⟩ := ibVarTy_filterMap h
      exact ⟨.tail _ h1, h2⟩
    | some T0 =>
      simp only [List.filterMap_cons, hy, Option.map_some, ibVarTy] at h
      split at h
      · next he => subst he; cases h; exact ⟨.head _, T0, hy, rfl⟩
      · obtain ⟨h1, h2⟩ := ibVarTy_filterMap h
        exact ⟨.tail _ h1, h2⟩

theorem ibVarTy_filterMap_of {L : List (Id × Ty)} : ∀ {xs : List Id} {x : Id} {T0 : Ty}, x ∈ xs →
    L.lookup x = some T0 →
    ibVarTy (xs.filterMap fun x => (L.lookup x).map fun T => (x, erase T)) x =
      some (erase T0)
  | y :: ys, x, T0, hx, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.filterMap_cons, h, Option.map_some, ibVarTy, ite_true]
    · have ih := ibVarTy_filterMap_of (L := L) ((List.mem_cons.mp hx).resolve_left hxy) h
      cases hy : L.lookup y with
      | none => simpa only [List.filterMap_cons, hy, Option.map_none] using ih
      | some T1 => simpa only [List.filterMap_cons, hy, Option.map_some, ibVarTy, ite_eq_right hxy] using ih

variable {O : Oracle}

/-- The value of a lambda of `lamTyped` is of the type. -/
theorem lamTyped_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {K : Known} {vs0 : List Binding} (hK : KnownV (.none O) O R.program [] K vs0) {S : List (Id × Ty)}
    {l : Expr} {T : Ty} {C : List (Bool × Expr)} (h : lamTyped R K C S l = some T) {us : List Binding} (hS : TysV O R.program S us)
    (hC : ∀ p ∈ C, ∃ m, eval O R.program true m (.Env [] us) p.2 = .Ok (.BoolV p.1)) (hne : S ≠ []) :
    ∃ v m, eval O R.program true m (.Env [] us) l = .Ok v ∧ O.has_type R.program (.Env [] []) v T = true := by
  have hP := hS.1 hne
  unfold lamTyped at h
  split at h
  rotate_left
  · cases h
  next ps b =>
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hex, hv⟩, hnA⟩ := hc
  have hNO : O.NoOpaque R.program := InterpsOk.noOpaque hex
  split at h
  rotate_left
  · cases h
  next Ts U hU₀ =>
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hp, hl⟩, ⟨hsh, htc⟩, hcT⟩, ⟨hcU, hclU⟩, hb0⟩ := hc
  obtain ⟨U', hbT, hb⟩ := Option.any_eq_true _ _ |>.mp hb0
  obtain rfl := ebeq_sound hb
  -- the values of the variables are those that evaluation types
  have hvar : ∀ x ∈ fvE (.Lambda ps b), ∃ T v, S.lookup x = some T ∧ lookup_var us x = .Ok v ∧ TCV O R.program (erase T) v ∧
      O.AdmitNeed R.program v := by
    intro x hx
    obtain ⟨T, hT, ht⟩ := Option.any_eq_true _ _ |>.mp (hv x hx)
    obtain ⟨v, hv, hvt⟩ := hS.2 x T hT
    have ho := open_type hTW.toAnswered (openAns_true hTW (by simp [Question.IsExt]) hvt)
    exact ⟨T, v, hT, hv, tcv_of_open hO hTW ht (openAns_true hTW (by simp [Question.IsExt]) hvt),
      admitNeed_of_typed hO hTW v [] T [] (by rw [Inox.QEquiv.resolveT_nil]; exact ht) ho⟩
  generalize hΓ : ((fvE (.Lambda ps b)).filterMap fun x => (S.lookup x).map fun T => (x, erase T)) = Γ at hU₀ hp hbT
  have hlk : ∀ {x T}, ibVarTy Γ x = some T → x ∈ fvE (.Lambda ps b) ∧ ∃ T0, S.lookup x = some T0 ∧ T = erase T0 := by
    subst hΓ
    exact fun h => ibVarTy_filterMap h
  have hof : ∀ {x T0}, x ∈ fvE (.Lambda ps b) → S.lookup x = some T0 → ibVarTy Γ x = some (erase T0) := by
    subst hΓ
    exact fun h1 h2 => ibVarTy_filterMap_of h1 h2
  have hV : CtxV O R.program Γ us := by
    intro x T a hx ha
    obtain ⟨hm, T0, hT0, rfl⟩ := hlk hx
    obtain ⟨T1, v1, hT1, hl, hv1, -⟩ := hvar x hm
    rw [hT0] at hT1; cases hT1
    rw [ha] at hl; cases hl
    rw [erase_erase]; exact hv1
  have hB : CtxBound Γ us (.Lambda ps b) := by
    intro x hx
    have hm := fvE_sound _ hx
    obtain ⟨T1, v1, hT1, hl, -⟩ := hvar x hm
    exact ⟨fun _ => ⟨v1, hl⟩, fun _ => by rw [hof hm hT1]; rfl⟩
  obtain ⟨gt, hgt, hA, -⟩ := lamGtU_ext (instsOf_ok hO hTW) (.Lambda ps b)
  have hGT : GTSub R.program (instL (lamGtU R (.Lambda ps b))) := ⟨_, gtOk_of_instances_ok hgt, hA⟩
  have hev : eval O R.program true 0 (.Env [] us) (.Lambda ps b) =
      .Ok (.ClosureV ps b (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] us)))) := by
    rw [eval]; simp [capture]
  have hTe := tcE_erased' hU₀
  simp only [erase, Ty.FunctionType.injEq] at hTe
  have htcv := tcva_eval_sub (A := .admitted O R.program) hO.toSoundRest (evalOk_of_sound (P := R.program) hO).call 0 hGT hU₀
    ((KeepsAdmitted.lamsOk_sub (O := O) hO hGT hp).root (Γ0 := []) (vs0 := us) (.inr tysOk_nil)) rooted_self hV hB tyAgree_nil _ hev
  simp only [erase, hTe.1, hTe.2] at htcv
  -- the closure is one that the typings need
  have hN : O.AdmitNeed R.program (.ClosureV ps b (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] us)))) := by
    by_cases hN : O.AdmitsAny R.program ∨ progPartial R.program = true
    · exact hN.elim .inl fun h => .inr (.inl h)
    refine .inr (.inr ?_)
    have := lambda_noAsmV (noAsm_mono (safe_le hO hTW hN) hnA) (.Env [] us) fun x w hx hw => by
      obtain ⟨-, v, -, hl, -, hv⟩ := hvar x (fvE_sound _ hx)
      rw [show lookup_var us x = .Ok w from hw] at hl; cases hl
      exact admitNeed_or hv hN
    simpa [capture] using this
  refine ⟨_, 0, hev, hTW.detC _ _ (typed_lam_res hO hTW htcv (.inl hNO) htc hTe.1 hTe.2 hcT hcU (fun qa hqa _ ys hyt ha1 ha2 => ?_) [])⟩
  have hyh : List.Forall₂ (fun v T => O.has_type R.program (.Env [] []) v T = true) ys Ts := by
    clear ha1 ha2 h hb0 hbT hU₀ hp htcv hN hcT htc hl hTe
    induction Ts generalizing ys with
    | nil => cases hyt; exact .nil
    | cons T Ts ih =>
      cases hyt with
      | cons h1 h2 =>
        exact .cons ((has_type_sh hO hTW hTW _ T _ [] (Nat.lt_succ_self _) (hsh T (.head _))).mpr (tcv_valTy h1))
          (ih (fun T h => hsh T (.tail _ h)) _ h2)
  obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hyt))
  have htr : ∀ p ∈ (K.bare C (.Lambda ps b) (param_ids ps)).trues, ∃ m, eval O R.program true m
      (.Env [] (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] us)))) p.2 = .Ok (.BoolV p.1) := by
    intro p hp
    obtain ⟨hp, hq⟩ := List.mem_filter.mp hp
    obtain ⟨m, hm⟩ := hC p hp
    refine ⟨m, (Inox.Local.eval_local (fun z hz => ?_) m).trans hm⟩
    have hz := List.all_eq_true.mp hq z (fvE_sound _ hz)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hz
    rw [Inox.Bridge.lookup_bind_not _ hcs hz.2]
    exact Inox.Canon.lookup_sort_trim hz.1 us
  obtain ⟨r, k, hk, hr⟩ := hasTyE_sound (A := .none O) (evalOk_of_sound hO) hGT 1000 tyAgree_nil (.inl fun _ _ _ => trivial) _ _
    ((param_ids ps).zip Ts ++ Γ) b (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] us))) hbT
    (lamsOk_none.root (.inl fun _ _ _ => trivial)) rooted_self
    (ctxV_bind (ctxV_trim (fun x T a hx ha => (hV x T a hx ha).weak) _) (by rw [hTe.1]; exact hyt.weak) hcs)
    (CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2]))
    ⟨fun _ _ _ h => by simp [Known.bare] at h, fun _ h => by simp [Known.bare] at h, htr,
      hK.lams, hK.calls, fun _ h => by simp [Known.bare] at h⟩
    (tysV_under hS hP (l := .Lambda ps b) (fun x hx => Inox.Canon.lookup_sort_trim hx us) hcs fun _ h => by cases h; exact hyh)
  have hr' := Inox.Truth.feval_sound_guarded_with hO hTW hqa
    (Inox.Complete.feval_of_eval hO hRsp hTW (eval_up (evalOk_of_sound hO) (le_max_left k 0) hk))
  refine ⟨max k 0 + 1, r, ?_, fun E => ?_⟩
  · have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
    simp only [apply_with, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
    exact hr'
  · refine hTW.true_detC _ (by simp [Question.IsExt]) ?_
    exact (hTW.toAnswered.respecting _ _ (sq_has_type_closed (P := R.program) (v := r) (tys := []) (E := E) (E' := []) hclU)).trans hr

/-- What is known with the types of lambdas of `lamTyped` too. -/
theorem withLams_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {K : Known} {vs : List Binding} (hK : KnownV (.none O) O R.program [] K vs) :
    KnownV (.none O) O R.program [] (K.withLams R) vs :=
  ⟨hK.funs, hK.vals, hK.trues, fun C S l T us τ hl hne hS hτ hC => by
    obtain rfl : τ = [] := hτ.elim id id
    rcases Option.or_eq_some_iff.mp hl with h | ⟨-, h⟩
    · exact hK.lams C S l T us [] h hne hS (.inl rfl) hC
    · exact lamTyped_ok hO hRsp hTW hK h hS hC hne, hK.calls, hK.tvals⟩

/-- What is known with the functions that have values at all arguments that the semantics types (`semCallees`), and the types of the
lambdas whose bodies always have a value of the type of their results (`lamTyped`), each found with the others, `n` deep. -/
def semKnown (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) : Nat → Known → Known
  | 0, K => K
  | n + 1, K => semKnown R GT n ((semCallees R.funs R.ctors R.sorts GT 100 K).withLams R)

theorem semKnown_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (htot : R.total = true) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub R.program GT)
    {vs : List Binding} : ∀ (n : Nat) {K : Known}, KnownV (.none O) O R.program [] K vs →
      KnownV (.none O) O R.program [] (semKnown R GT n K) vs
  | 0, _, hK => hK
  | n + 1, _, hK => semKnown_ok hO hRsp hTW htot hGT n (withLams_ok hO hRsp hTW
      (semCallees_ok (evalOk_of_sound hO) ⟨hO, hTW, by simp [InputRead.program, TotalFns, htot]⟩ hGT 100 hK))

end Inox.Joined
