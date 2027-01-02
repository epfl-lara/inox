/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodySteps
public import Inox.Joined.PolLink
public import Inox.Joined.TruthTo
public import Inox.PropContext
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
# Steps in the bodies of predicates

A definition whose results are propositions is lowered to a predicate of the query, which holds and
fails where it does (`predPairOk`). So a step in its body only has to keep its truth, and not the
proposition that is its value: Inox reorders and merges the propositions of the body, renames the
variables that they bind, and unfolds the calls in them. These are the steps of `prop`
(`DeepSteps.lean`), taken where the body gives a proposition: in the body itself, and in the branches
of its conditionals, under its assumptions and in its lets (`truthStep`).

The predicate may call itself, so a step may not make the calls of the body larger
(`TruthAt`, `TruthTo.lean`). All steps here keep the truth with the same fuel (`SimF`). A call is
unfolded, which takes less fuel, but not folded.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.FMono Inox.Equivalent

section
variable {A : Asm} {O : Oracle} {P : Program}

/-! ## Values that hold alike -/

/-- `v'` is the Boolean `v`, or a proposition that holds and fails where the proposition `v` does, with
the same fuel. -/
def SameTr (A : Asm) (O : Oracle) (P : Program) (v v' : Value) : Prop :=
  (∀ b, v = .BoolV b → v' = .BoolV b) ∧ ∀ t penv, v = .PropV t penv → ∃ t' penv', v' = .PropV t' penv' ∧
    (propForm t = true → propForm t' = true ∧ ∀ r b, ftruthA A noGraph O P r penv t = .Ok b →
      ftruthA A noGraph O P r penv' t' = .Ok b)

theorem SameTr.refl (v : Value) : SameTr A O P v v :=
  ⟨fun _ h => h, fun t penv h => ⟨t, penv, h, fun hp => ⟨hp, fun _ _ h => h⟩⟩⟩

theorem SameTr.read {v v' : Value} (h : SameTr A O P v v') {r : Int} {b : Bool}
    (hb : leafT (.Ok v) (fun t penv => if propForm t then ftruthA A noGraph O P r penv t else .Stuck) =
      .Ok b) :
    leafT (.Ok v') (fun t penv => if propForm t then ftruthA A noGraph O P r penv t else .Stuck) =
      .Ok b := by
  cases v <;> simp only [leafT, reduceCtorEq] at hb
  · rw [h.1 _ rfl]; exact hb
  · obtain ⟨t', penv', rfl, h1⟩ := h.2 _ _ rfl
    split at hb
    · next hp =>
      obtain ⟨hp', h2⟩ := h1 hp
      simp only [leafT, hp', ite_true]
      exact h2 _ _ hb
    · cases hb

/-- Where `e` has a value in the environment `env`, `e'` has one in `env'` with the same fuel that holds
and fails where it does. -/
def ValsTr (A : Asm) (O : Oracle) (P : Program) (env env' : Env) (e e' : Expr) : Prop :=
  ∀ j v, fevalA A noGraph O P j env e = .Ok v →
    ∃ v', fevalA A noGraph O P j env' e' = .Ok v' ∧ SameTr A O P v v'

theorem ValsTr.readA {env env' : Env} {e e' : Expr} (h : ValsTr A O P env env' e e') {r j : Int} {b : Bool}
    (hb : ReadA A noGraph O P r j env e b) : ReadA A noGraph O P r j env' e' b := by
  obtain ⟨v, hv, hb⟩ := hb.val
  obtain ⟨v', hv', hs⟩ := h j v hv
  exact .of_val hv' (hs.read hb)

/-- `ValsTr` keeps the truth with the same fuel, unless it makes another expression of a proposition. -/
theorem ValsTr.truth (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {env env' : Env} {e e' : Expr}
    (h : ValsTr A O P env env' e e') (hp : propForm e = true → propForm e' = true) {m : Int} {b : Bool}
    (hb : ftruthA A noGraph O P m env e = .Ok b) : ftruthA A noGraph O P m env' e' = .Ok b := by
  cases hpe : propForm e with
  | true => exact (readA_prop hA (hp hpe)).1 (h.readA ((readA_prop hA (j := m) hpe).2 hb))
  | false =>
    by_cases hm : 0 < m
    · have hb := h.readA ((readA_leaf hm hpe).1 hb)
      cases hpe' : propForm e' with
      | true =>
        exact (ftruth_mono_allA hO (Asm.Le.refl A) (by omega) _ _).ok ((readA_prop hA hpe').1 hb)
      | false => exact (readA_leaf hm hpe').2 hb
    · rw [ftruthA_leaf _ _ _ _ _ _ hpe] at hb
      cases hv : fevalA A noGraph O P m env e with
      | Stuck => rw [hv] at hb; cases hb
      | OutOfFuel => rw [hv] at hb; cases hb
      | Ok v =>
        rw [hv] at hb
        cases v <;> simp only [leafT, reduceCtorEq] at hb
        · obtain ⟨v', hv', hs⟩ := h m _ hv
          cases hs.1 _ rfl
          cases hpe' : propForm e' with
          | true => rw [feval_propForm hpe'] at hv'; cases hv'
          | false => rw [ftruthA_leaf _ _ _ _ _ _ hpe', hv']; exact hb
        · rw [ite_eq_left (by omega)] at hb; cases hb

/-- Equivalent values hold alike. -/
theorem sameTr_of_eqv (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {v v' : Value} (h : EV v v') : SameTr A O P v v' := by
  replace h := (eqv_iff v v').1 h
  cases v
  case PropV t env =>
    obtain ⟨tys, vars⟩ := env
    obtain ⟨u, tys2, vars2, pairs, rfl, hp, hc⟩ := h
    refine ⟨fun _ h => (by cases h), fun t0 penv0 h0 => ?_⟩
    cases h0
    refine ⟨u, _, rfl, fun hpt => ⟨by rwa [← FEquivalent.propForm_pair hp], fun r b hb => ?_⟩⟩
    obtain ⟨_, hs, rfl⟩ := (hL.matching hO hR hTW (rho := []) ⟨pairs, hp, Rel.of_captures hc⟩ r).2.ok hb
    exact hs
  case ClosureV ps b env => exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩
  case BoolV b =>
    simp only [Equivalent.Inv] at h
    subst h
    exact .refl _
  all_goals exact ⟨fun _ h => (by cases h), fun _ _ h => by cases h⟩

/-! ## Names and unfolded calls -/

/-- Propositions that match up to the lets of variables have values that hold alike. -/
theorem alphaLets_vals (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {tys : List TypeBinding} {vs : List Binding} {t' : Expr} :
    ∀ (t : Expr) (ρ : List (Id × Id)) (bs : List Binding),
      alphaLets ρ t t' = true → (∀ x, lookup_var bs x = lookup_var vs (nameOf ρ x)) →
      ValsTr A O P (.Env tys bs) (.Env tys vs) t t'
  | t, ρ, bs, h, hb => by
    unfold alphaLets at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · split at h
      · next prs hprs =>
        have hp := (Inox.Alpha.pair_ok (tys := tys) 1000).1 _ _ _ _ hprs
        have hn : ∀ x y, IdPair.IdPair x y ∈ prs → nameOf ρ x = y := fun x y hm => by
          simpa using List.all_eq_true.mp h _ hm
        intro m v hv
        obtain ⟨v', hs, he⟩ := (hL.matching hO hR hTW (v1 := bs) (v2 := vs) ⟨_, hp, fun x y qs hq hm => by
          simp only [pair_var, Option.some.injEq] at hq
          subst hq
          obtain rfl := hn _ _ (hm _ (List.mem_singleton.mpr rfl))
          have := Equivalent.lookup_refl vs (nameOf ρ x) fun v _ => Equivalent.eqv_refl v
          rw [lookup_eq] at this ⊢
          rw [hb x]
          exact this⟩ m).1.ok hv
        exact ⟨v', hs, sameTr_of_eqv hO hR hTW hL he⟩
      · cases h
    · split at h
      · next x y e _ =>
        intro m v hv
        simp only [fevalA, env_vars] at hv
        cases hy : lookup_var bs y with
        | Ok w =>
          rw [hy] at hv
          refine alphaLets_vals hO hR hTW hL e _ (.Binding x w :: bs) h (fun z => ?_) m v hv
          by_cases hz : z = x
          · subst hz
            simp only [nameOf, List.lookup_cons, BEq.rfl, Option.getD_some, lookup_var, dite_true]
            rw [← hy]; exact hb y
          · simp only [nameOf, List.lookup_cons, show (z == x) = false by simpa using hz, lookup_var, hz,
              dite_false]
            exact hb z
        | Stuck => rw [hy] at hv; cases hv
        | OutOfFuel => rw [hy] at hv; cases hv
      · cases h

/-- What a call unfolds to has values that hold as those of the call do, with the same fuel. -/
theorem unfoldAt_vals (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {t q' : Expr} (h : unfoldAt (pFs P) t = some q') {tys : List TypeBinding}
    (hcl : tys = [] ∨ closedCall (pFs P) t = true) {vs : List Binding} :
    ValsTr A O P (.Env tys vs) (.Env tys vs) t q' := by
  have hA := hL.local hO
  obtain ⟨f, tps, args, g, tparams, ids, pts, U, body, q, rfl, hf, rfl, ha, hb, prs, hp, hd⟩ :=
    unfoldAt_spec h hcl
  intro k v hv
  have hl := letArgs_eval (As := A) (O := O) (P := P) (k := k) (tys := tys)
    (vs := vs) (b := q) (vs' := vs) hA ha fun _ _ _ _ => rfl
  have call : fevalA A noGraph O P k (.Env tys vs) (.FunctionInvocation f tps args) =
      match feval_listA A noGraph O P k (.Env tys vs) args with
      | .Ok xs => if k ≤ 0 then .OutOfFuel else match bind_all ids xs with
        | .Ok bs => fevalA A noGraph O P (k - 1) (.Env (bind_types tparams tps tys) bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [pFs] at hf
    simp only [fevalA, env_types]
    cases feval_listA A noGraph O (.Program fs cs ss is eqs ft) k (.Env tys vs) args with
    | Ok xs => dsimp only; unfold fcallA; simp only [hf]; rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  rw [call] at hv
  split at hv
  · next xs hxs =>
    split at hv
    · cases hv
    · split at hv
      · next bs hbs =>
        rw [hxs] at hl
        obtain ⟨bs', vs'', hbs', hz, hl⟩ := hl
        rw [hbs] at hbs'
        cases hbs'
        obtain ⟨v', hs, he⟩ := (hL.matching hO hR hTW (v1 := bs) (v2 := bs) ⟨_, hp, fun x y qs hq hm => by
          simp only [pair_var, Option.some.injEq] at hq
          subst hq
          obtain rfl := hd _ _ (hm _ (List.mem_singleton.mpr rfl))
          exact Equivalent.lookup_refl _ _ fun v _ => Equivalent.eqv_refl v⟩ (k - 1)).1.ok hv
        refine ⟨v', ?_, sameTr_of_eqv hO hR hTW hL he⟩
        rw [hl, unfold_env hA hbs hz hb]
        exact (feval_mono_allA hO (Asm.Le.refl A) (by omega) _ _).ok hs
      · cases hv
      · cases hv
  · cases hv
  · cases hv

/-- `matchCheckIn` where the term is unfolded or renamed, but no call takes the place of the body of its
function. -/
def matchUnfold (fns : List FunDef) (B : List Id) (part : Bool) (t t' : Expr) : Bool :=
  alphaLets [] t t' && (!part || letsBound B t) ||
  (unfoldAt fns t).any fun q => closedCall fns t && alphaLets [] q t' && (!part || letsBound B q)

theorem matchUnfold_in {fns : List FunDef} {B : List Id} {part : Bool} {t t' : Expr}
    (h : matchUnfold fns B part t t' = true) : matchCheckIn fns B part t t' = true := by
  unfold matchUnfold at h
  unfold matchCheckIn
  rw [h, Bool.true_or]

theorem matchUnfold_vals (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O P A)
    {B : List Id} {part : Bool} {t t' : Expr} (h : matchUnfold (pFs P) B part t t' = true) (env : Env) :
    ValsTr A O P env env t t' := by
  obtain ⟨tys, vs⟩ := env
  simp only [matchUnfold, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h, -⟩ | ⟨q, hq, ⟨hc, h⟩, -⟩
  · exact alphaLets_vals hO hR hTW hL t [] vs h fun _ => rfl
  · intro j v hv
    obtain ⟨v1, hv1, h1⟩ := unfoldAt_vals hO hR hTW hL hq (.inr hc) j v hv
    obtain ⟨v2, hv2, h2⟩ := alphaLets_vals hO hR hTW hL (tys := tys) q [] vs h (fun _ => rfl) j v1 hv1
    refine ⟨v2, hv2, fun b hb => h2.1 b (h1.1 b hb), fun t0 p0 h0 => ?_⟩
    obtain ⟨t1, p1, e1, k1⟩ := h1.2 _ _ h0
    obtain ⟨t2, p2, e2, k2⟩ := h2.2 _ _ e1
    exact ⟨t2, p2, e2, fun hp => ⟨(k2 (k1 hp).1).1, fun r b hb => (k2 (k1 hp).1).2 r b ((k1 hp).2 r b hb)⟩⟩

/-! ## Steps that keep the truth with the same fuel -/

/-- `e'` holds where `e` does and fails where it does, with the same fuel, where the facts hold with any. -/
def SimF (A : Asm) (O : Oracle) (P : Program) (Fs : List Fact) (e e' : Expr) : Prop :=
  ∀ env, FHolds A O P Fs env → ∀ m b, ftruthA A noGraph O P m env e = .Ok b →
    ftruthA A noGraph O P m env e' = .Ok b

/-- Steps that keep the truth of a quantifier keep it with any fuel. -/
theorem simF_forall {part : Bool} {Fs : List Fact} {ps ps' : List Param} {b b' : Expr}
    (h : Sim A O P part Fs (.Forall ps b) (.Forall ps' b')) : SimF A O P Fs (.Forall ps b) (.Forall ps' b') := by
  intro env hF m r hr
  have h := tr_forall.1 ((h env hF r).1 ⟨m, hr⟩)
  rw [ftruthA, h]

theorem SimF.not {Fs : List Fact} {a a' : Expr} (h : SimF A O P Fs a a') :
    SimF A O P Fs (.PropNot a) (.PropNot a') := by
  intro env hF m r hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx => rw [h env hF m x hx]; exact hr
  · cases hr
  · cases hr

theorem truth_and_cons {m : Int} {env : Env} {a : Expr} {es : List Expr} {r : Bool} :
    ftruthA A noGraph O P m env (.PropAnd (a :: es)) = .Ok r ↔
      (ftruthA A noGraph O P m env a = .Ok true ∧ ftruthA A noGraph O P m env (.PropAnd es) = .Ok r) ∨
      (ftruthA A noGraph O P m env a = .Ok false ∧ r = false) := by
  rw [ftruthA, ftruth_allA, ftruthA]
  cases ftruthA A noGraph O P m env a with
  | Ok b => cases b <;> simp [eq_comm]
  | Stuck => simp
  | OutOfFuel => simp

theorem truth_or_cons {m : Int} {env : Env} {a : Expr} {es : List Expr} {r : Bool} :
    ftruthA A noGraph O P m env (.PropOr (a :: es)) = .Ok r ↔
      (ftruthA A noGraph O P m env a = .Ok true ∧ r = true) ∨
      (ftruthA A noGraph O P m env a = .Ok false ∧ ftruthA A noGraph O P m env (.PropOr es) = .Ok r) := by
  rw [ftruthA, ftruth_anyA, ftruthA]
  cases ftruthA A noGraph O P m env a with
  | Ok b => cases b <;> simp [eq_comm]
  | Stuck => simp
  | OutOfFuel => simp

end

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fns cs ss is eqm ft

theorem simF_and (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {t t' : Expr} {post : List Expr}
    (pre : List Expr) {Fs : List Fact} (h : SimF A O PP (Fs ++ propFsL cs Fs pre true) t t') :
    SimF A O PP Fs (.PropAnd (pre ++ t :: post)) (.PropAnd (pre ++ t' :: post)) := by
  intro env hF m r
  suffices H : ∀ pre', (ftruthA A noGraph O PP m env (.PropAnd pre') = .Ok true → ∀ r,
      ftruthA A noGraph O PP m env t = .Ok r → ftruthA A noGraph O PP m env t' = .Ok r) →
      ftruthA A noGraph O PP m env (.PropAnd (pre' ++ t :: post)) = .Ok r →
      ftruthA A noGraph O PP m env (.PropAnd (pre' ++ t' :: post)) = .Ok r from
    H pre fun hp => h env (hF.append ((propFsL_hold hO hA hF A pre).1 ⟨m, hp⟩)) m
  intro pre' ht
  induction pre' with
  | nil =>
    have ht := ht (by rw [ftruthA, ftruth_allA])
    simp only [List.nil_append, truth_and_cons]
    exact .imp (.imp_left (ht true)) (.imp_left (ht false))
  | cons a pre' ih =>
    simp only [List.cons_append, truth_and_cons]
    exact .imp_left fun h1 => ⟨h1.1, ih (fun h2 => ht (truth_and_cons.2 (.inl ⟨h1.1, h2⟩))) h1.2⟩

theorem simF_or (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {t t' : Expr} {post : List Expr}
    (pre : List Expr) {Fs : List Fact} (h : SimF A O PP (Fs ++ propFsL cs Fs pre false) t t') :
    SimF A O PP Fs (.PropOr (pre ++ t :: post)) (.PropOr (pre ++ t' :: post)) := by
  intro env hF m r
  suffices H : ∀ pre', (ftruthA A noGraph O PP m env (.PropOr pre') = .Ok false → ∀ r,
      ftruthA A noGraph O PP m env t = .Ok r → ftruthA A noGraph O PP m env t' = .Ok r) →
      ftruthA A noGraph O PP m env (.PropOr (pre' ++ t :: post)) = .Ok r →
      ftruthA A noGraph O PP m env (.PropOr (pre' ++ t' :: post)) = .Ok r from
    H pre fun hp => h env (hF.append ((propFsL_hold hO hA hF A pre).2 ⟨m, hp⟩)) m
  intro pre' ht
  induction pre' with
  | nil =>
    have ht := ht (by rw [ftruthA, ftruth_anyA])
    simp only [List.nil_append, truth_or_cons]
    exact .imp (.imp_left (ht true)) (.imp_left (ht false))
  | cons a pre' ih =>
    simp only [List.cons_append, truth_or_cons]
    exact .imp_right fun h1 => ⟨h1.1, ih (fun h2 => ht (truth_or_cons.2 (.inr ⟨h1.1, h2⟩))) h1.2⟩

theorem simF_bin (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {a a' b b' c c' : Expr} :
    (SimF A O PP Fs a a' → SimF A O PP Fs (.PropImplies a b) (.PropImplies a' b)) ∧
    (SimF A O PP (Fs ++ propFs cs Fs a true) b b' →
      SimF A O PP Fs (.PropImplies a b) (.PropImplies a b')) ∧
    (SimF A O PP Fs c c' → SimF A O PP Fs (.PropIf c a b) (.PropIf c' a b)) ∧
    (SimF A O PP (Fs ++ propFs cs Fs c true) a a' → SimF A O PP Fs (.PropIf c a b) (.PropIf c a' b)) ∧
    (SimF A O PP (Fs ++ propFs cs Fs c false) b b' → SimF A O PP Fs (.PropIf c a b) (.PropIf c a b')) ∧
    (SimF A O PP Fs a a' → SimF A O PP Fs (.PropEquals a b) (.PropEquals a' b)) ∧
    (SimF A O PP Fs b b' → SimF A O PP Fs (.PropEquals a b) (.PropEquals a b')) := by
  have hf : ∀ {env e x m}, FHolds A O PP Fs env → ftruthA A noGraph O PP m env e = .Ok x →
      FHolds A O PP (Fs ++ propFs cs Fs e x) env := fun hF h =>
    hF.append (propFs_hold hO hA hF A _ _ ⟨_, h⟩)
  refine ⟨fun h env hF m r hr => ?_,
    fun h env hF m r hr => ?_, fun h env hF m r hr => ?_,
    fun h env hF m r hr => ?_, fun h env hF m r hr => ?_,
    fun h env hF m r hr => ?_,
    fun h env hF m r hr => ?_⟩
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx => rw [h env hF m x hx]; exact hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx =>
      cases x
      · exact hr
      · exact h env (hf hF hx) m r hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx => rw [h env hF m x hx]; exact hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx =>
      cases x
      · exact hr
      · exact h env (hf hF hx) m r hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx =>
      cases x
      · exact h env (hf hF hx) m r hr
      · exact hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx => rw [h env hF m x hx]; exact hr
    · cases hr
    · cases hr
  · rw [ftruthA] at hr ⊢
    split at hr
    · next x hx =>
      split at hr
      · next y hy => rw [h env hF m y hy]; exact hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr

/-- **The steps of `prop` keep the truth with the same fuel**, at each level, where the steps that `rt`
takes do. -/
theorem prop_simF (hO : O.Sound) (hTW : O.Answered) {r rt : StepRule} {tot : Bool}
    (ht : tot = true → ft = .TotalFunctions)
    (hr : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', r part Fs t = some t' → Keeps A O PP part Fs t t')
    (hrt : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', rt part Fs t = some t' → Sim A O PP part Fs t t')
    (hrf : ∀ part Fs t t', rt part Fs t = some t' → SimF A O PP Fs t t')
    (hL : Lv noGraph O PP A) : ∀ (n : Nat) (part : Bool) (Fs : List Fact) (p : List Nat) (e e' : Expr),
      prop cs ss r rt tot n part Fs p e = some e' → SimF A O PP Fs e e'
  | 0, _, _, _, _, _ => fun h => by simp [prop] at h
  | n + 1, part, Fs, p, e, e' => by
    intro h
    have hA := hL.local hO
    have ih := prop_simF hO hTW ht hr hrt hrf hL n
    have hs := (steps_ok hO hTW ht hr hrt hL (n + 1) part Fs p e e').2 h
    have hk : ∀ {p}, staysProp e (deep cs ss r rt tot n part Fs p e) = some e' → SimF A O PP Fs e e' :=
      fun h env hF m b hb => by
        obtain ⟨h, hp⟩ := staysProp_some h
        have hk := ((steps_ok hO hTW ht hr hrt hL n _ _ _ _ _).1 h).1
        exact ValsTr.truth hO hA (fun j v hv => ⟨v, hk j env v (fun f hf => hF f hf j) hv, .refl v⟩) hp hb
    have hbin := fun a a' b b' c c' => simF_bin (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm)
      (ft := ft) hO hA (Fs := Fs) (a := a) (a' := a') (b := b) (b' := b') (c := c) (c' := c')
    unfold prop at h
    split at h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (ih _ _ _ _ _ ha).not
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (simF_forall fun env hF b => by simpa [tr_not] using hs env hF (!b)).not
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (simF_forall fun env hF b => by simpa [tr_not] using hs env hF (!b)).not
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact simF_forall hs
    · next i p es =>
      split at h
      · next t post hd =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := simF_and hO hA (post := post) (es.take i) (ih _ _ _ _ _ ha)
        rwa [← hd, List.take_append_drop] at this
      · cases h
    · next i p es =>
      split at h
      · next t post hd =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        have := simF_or hO hA (post := post) (es.take i) (ih _ _ _ _ _ ha)
        rwa [← hd, List.take_append_drop] at this
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ _ _ .Error .Error .Error).1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ .Error _ _ .Error .Error).2.1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ .Error _ .Error _ _).2.2.1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ _ _ .Error _ .Error).2.2.2.1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ .Error _ _ _ .Error).2.2.2.2.1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ _ _ .Error .Error .Error).2.2.2.2.2.1 (ih _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbin _ .Error _ _ .Error .Error).2.2.2.2.2.2 (ih _ _ _ _ _ ha)
    · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact hrf _ _ _ _ h
      · exact hk h
    · exact hk h

end

/-! ## The steps of a body -/

/-- `e` after a step at the position `p` that keeps its truth, where the facts `Fs` hold: through the
branches of conditionals, assumptions and lets up to a proposition, where it is one of `prop`, or a call
that `rv` takes. -/
def truthStep (cs : List Constructor) (ss : List ADTSort) (r rt : StepRule) (rv : Expr → Option Expr)
    (tot : Bool) : Nat → List Fact → List Nat → Expr → Option Expr
  | 0, _, _, _ => none
  | n + 1, Fs, p, e =>
    if propForm e then prop cs ss r rt tot n false Fs p e
    else match p, e with
      | [], e => rv e
      | 2 :: p, .IfExpr c a b =>
        (truthStep cs ss r rt rv tot n (Fs ++ propFs cs Fs c true) p a).map (.IfExpr c · b)
      | 3 :: p, .IfExpr c a b =>
        (truthStep cs ss r rt rv tot n (Fs ++ propFs cs Fs c false) p b).map (.IfExpr c a ·)
      | 2 :: p, .Assume q a =>
        (truthStep cs ss r rt rv tot n (Fs ++ propFs cs Fs q true) p a).map (.Assume q ·)
      | 2 :: p, .PropAssume q a =>
        (truthStep cs ss r rt rv tot n (Fs ++ propFs cs (lowFacts Fs) q true) p a).map (.PropAssume q ·)
      | 2 :: p, .Let x v b => (truthStep cs ss r rt rv tot n [] p b).map (.Let x v ·)
      | _, _ => none

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fns cs ss is eqm ft

/-- The facts that a Boolean condition gives where it has the value `x`. -/
theorem condFs_hold (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {env : Env}
    (hF : FHolds A O PP Fs env) {c : Expr} {x : Bool}
    (hc : ∃ j, fevalA A noGraph O PP j env c = .Ok (.BoolV x)) :
    FHolds A O PP (Fs ++ propFs cs Fs c x) env := by
  obtain ⟨j, hc⟩ := hc
  exact hF.append (propFs_hold hO hA hF A _ _ ((tr_iff_val hO hA hc).2 rfl))

/-- What an assumption that holds at a level says of its proposition. -/
theorem levelFs_hold (hO : O.Sound) (hL : Lv noGraph O PP A) {Fs : List Fact} {env : Env}
    (hF : FHolds A O PP Fs env) {q : Expr} (hq : A.as env q = some true) :
    FHolds A O PP (Fs ++ propFs cs (lowFacts Fs) q true) env := by
  refine hF.append ?_
  cases hL with
  | zero => cases hq
  | mk L hL hbe _ =>
    obtain ⟨B, hB, h⟩ := (asmL_as_iff hO fun B hB => (hL B hB).le hO).1 hq
    exact propFs_hold hO ((hL B hB).local hO) (lowFacts_hold (n := 0) hO (hbe B hB) fun f hf => hF f hf 0) _ q true h

/-- **The steps of `truthStep` keep the truth of a body**, at each level. -/
theorem truthStep_at (hO : O.Sound) (hTW : O.Answered) {r rt : StepRule} {rv : Expr → Option Expr} {tot : Bool}
    (ht : tot = true → ft = .TotalFunctions)
    (hr : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', r part Fs t = some t' → Keeps A O PP part Fs t t')
    (hrt : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', rt part Fs t = some t' → Sim A O PP part Fs t t')
    (hrf : ∀ part Fs t t', rt part Fs t = some t' → SimF A O PP Fs t t')
    (hrv : ∀ t t', rv t = some t' → ∀ env, ValsTr A O PP env env t t')
    (hL : Lv noGraph O PP A) : ∀ (n : Nat) (Fs : List Fact) (p : List Nat) (e e' : Expr),
      truthStep cs ss r rt rv tot n Fs p e = some e' → ∀ env, FHolds A O PP Fs env →
        TruthAt A noGraph O PP env e e'
  | 0, _, _, _, _ => fun h => by simp [truthStep] at h
  | n + 1, Fs, p, e, e' => by
    intro h env hF
    have hA := hL.local hO
    have ih := truthStep_at hO hTW ht hr hrt hrf hrv hL n
    have mono : ∀ {j j' : Int} {env : Env} {e : Expr} {v : Value}, j ≤ j' →
        fevalA A noGraph O PP j env e = .Ok v → fevalA A noGraph O PP j' env e = .Ok v := fun hj h =>
      (feval_mono_allA hO (Asm.Le.refl A) hj _ _).ok h
    unfold truthStep at h
    split at h
    · next hp =>
      exact .of_truth hA hp fun m b hb => prop_simF hO hTW ht hr hrt hrf hL _ _ _ _ _ _ h env hF m b hb
    · split at h
      · exact fun r j b hr hj hb => ⟨r, j, .refl hr hj, (hrv _ _ h env).readA hb⟩
      · next p c a b _ =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        -- the condition decides the branch
        refine fun r j x hr hj hb => ?_
        obtain ⟨v, hv, hb'⟩ := hb.val
        obtain ⟨y, hc, hbr⟩ := fevalA_ifExpr_inv hv
        cases y
        · refine ⟨r, j, .refl hr hj, .of_val (v := v) ?_ hb'⟩
          rw [fevalA, Simplified.eval_bool_ok.mpr hc]
          simpa using hbr
        · refine TruthAt.part (env1 := env) hO (S := fun j => fevalA A noGraph O PP j env c = .Ok (.BoolV true))
            (fun hj h => mono hj h) (e := .IfExpr c a b) (a := a) (a' := a') (fun r j1 x hx => ?_)
            (fun r j x hs hx => ?_) (fun hs => ih _ _ _ _ ha env (condFs_hold hO hA hF hs)) r j x hr hj hb
          · obtain ⟨v1, hv1, hx⟩ := hx.val
            obtain ⟨z, hz, hbr1⟩ := fevalA_ifExpr_inv hv1
            have : z = true := by
              have h1 := mono (Int.le_max_left j j1) hc
              have h2 := mono (Int.le_max_right j j1) hz
              rw [h1] at h2; cases h2; rfl
            subst this
            exact ⟨hz, .of_val (by simpa using hbr1) hx⟩
          · obtain ⟨v1, hv1, hx⟩ := hx.val
            exact .of_val (by rw [fevalA, Simplified.eval_bool_ok.mpr hs]; simpa using hv1) hx
      · next p c a b _ =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        refine fun r j x hr hj hb => ?_
        obtain ⟨v, hv, hb'⟩ := hb.val
        obtain ⟨y, hc, hbr⟩ := fevalA_ifExpr_inv hv
        cases y
        · refine TruthAt.part (env1 := env) hO (S := fun j => fevalA A noGraph O PP j env c = .Ok (.BoolV false))
            (fun hj h => mono hj h) (e := .IfExpr c a b) (a := b) (a' := a') (fun r j1 x hx => ?_)
            (fun r j x hs hx => ?_) (fun hs => ih _ _ _ _ ha env (condFs_hold hO hA hF hs)) r j x hr hj hb
          · obtain ⟨v1, hv1, hx⟩ := hx.val
            obtain ⟨z, hz, hbr1⟩ := fevalA_ifExpr_inv hv1
            have : z = false := by
              have h1 := mono (Int.le_max_left j j1) hc
              have h2 := mono (Int.le_max_right j j1) hz
              rw [h1] at h2; cases h2; rfl
            subst this
            exact ⟨hz, .of_val (by simpa using hbr1) hx⟩
          · obtain ⟨v1, hv1, hx⟩ := hx.val
            exact .of_val (by rw [fevalA, Simplified.eval_bool_ok.mpr hs]; simpa using hv1) hx
        · refine ⟨r, j, .refl hr hj, .of_val (v := v) ?_ hb'⟩
          rw [fevalA, Simplified.eval_bool_ok.mpr hc]
          simpa using hbr
      · next p q a _ =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        refine TruthAt.part (env1 := env) hO (S := fun j => fevalA A noGraph O PP j env q = .Ok (.BoolV true))
          (fun hj h => mono hj h) (a := a) (a' := a') (fun r j1 x hx => ?_) (fun r j x hs hx => ?_)
          (fun hs => ih _ _ _ _ ha env (condFs_hold hO hA hF hs))
        · obtain ⟨v1, hv1, hx⟩ := hx.val
          rw [fevalA] at hv1
          split at hv1
          · next hq =>
            split at hv1
            · next hz => cases hz; exact ⟨Simplified.eval_bool_ok.mp hq, .of_val hv1 hx⟩
            · cases hv1
          all_goals cases hv1
        · obtain ⟨v1, hv1, hx⟩ := hx.val
          exact .of_val (by rw [fevalA, Simplified.eval_bool_ok.mpr hs]; simpa using hv1) hx
      · next p q a _ =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        refine TruthAt.part (env1 := env) hO (S := fun _ => A.as env q = some true)
          (fun _ h => h) (a := a) (a' := a') (fun r j1 x hx => ?_) (fun r j x hs hx => ?_)
          (fun ⟨_, hs⟩ => ih _ _ _ _ ha env (levelFs_hold hO hL hF hs))
        · obtain ⟨v1, hv1, hx⟩ := hx.val
          obtain ⟨hs, hv1⟩ := fevalA_propAssume_inv hv1
          exact ⟨hs, .of_val hv1 hx⟩
        · obtain ⟨v1, hv1, hx⟩ := hx.val
          exact .of_val (by rw [fevalA, hs]; exact hv1) hx
      · next p x v b _ =>
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
        refine fun r j y hr hj hb => ?_
        obtain ⟨v0, hv0, -⟩ := hb.val
        obtain ⟨w, hw, -⟩ : ∃ w, fevalA A noGraph O PP j env v = .Ok w ∧ True := by
          rw [fevalA] at hv0
          split at hv0
          · next w hw => exact ⟨w, hw, trivial⟩
          · cases hv0
          · cases hv0
        refine TruthAt.part (env1 := env_bind env x w) hO (S := fun j => fevalA A noGraph O PP j env v = .Ok w)
          (fun hj h => mono hj h) (e := .Let x v b) (a := b) (a' := b') (fun r j1 y hy => ?_)
          (fun r j y hs hy => ?_) (fun _ => ih _ _ _ _ hb' _ fun f hf => by cases hf) r j y hr hj hb
        · obtain ⟨v1, hv1, hy⟩ := hy.val
          rw [fevalA] at hv1
          split at hv1
          · next w' hw' =>
            have h1 := mono (Int.le_max_left j j1) hw
            have h2 := mono (Int.le_max_right j j1) hw'
            rw [h1] at h2
            cases h2
            exact ⟨hw', .of_val hv1 hy⟩
          · cases hv1
          · cases hv1
        · obtain ⟨v1, hv1, hy⟩ := hy.val
          exact .of_val (by rw [fevalA, hs]; exact hv1) hy
      · cases h

end

/-- `stepRuleT` where no call takes the place of the body of its function (`matchUnfold`). -/
def stepRuleF (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (s : Step)
    (q : List Nat) : StepRule := fun part Fs t =>
  (placed q s.result t).bind fun r =>
    if s.rule == "logic" && propLogic cs part Fs t r ||
      matchUnfold fns (valuedVars cs ss Fs t) part t r && (!propForm t || propForm r) then some r else none

/-- `t'` is the body of the let `t`, whose variable it doesn't mention. -/
def dropsLet (t t' : Expr) : Bool :=
  match t with
  | .Let x _ b => !occurs_free x b && exprEq 1000 t' b
  | _ => false

/-- The step `s` of a body, at its position or of an expression around the one that it changes, where it
keeps the truth of the body (`truthStep`). -/
def truthStepAt (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot : Bool)
    (Fs : List Fact) (s : Step) (e : Expr) : Option Expr :=
  (List.range (Nat.min 4 s.pos.length + 1)).findSome? fun k =>
    let p := s.pos.take (s.pos.length - k)
    let q := s.pos.drop (s.pos.length - k)
    truthStep cs ss (stepRule fns cs ss s q) (stepRuleF fns cs ss s q)
      (fun t => (placed q s.result t).filter fun t' => matchUnfold fns [] false t t' || dropsLet t t') tot
      (2 * p.length + 2) Fs p e

/-- `bodyStepsD`, with the steps that only keep the truth of the body too. -/
def truthStepsD (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot : Bool) (Fs : List Fact) :
    LeftOut → List Step → Expr → Expr
  | _, [], e => e
  | d, s :: steps, e => match (bodyStep fns cs ss tot false Fs (d.step s) e).or
      (truthStepAt fns cs ss tot Fs (d.step s) e) with
    | some e' => truthStepsD fns cs ss tot Fs (d.taken s) steps e'
    | none => truthStepsD fns cs ss tot Fs (d.leave e s) steps e

/-- The step `s` of a proposition that only has to hold and fail where it does (`bodyStep`, `truthStepAt`), also
in the operands of its negations, conjunctions and disjunctions, in at most `n` of them. -/
def truthStepC (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot : Bool) :
    Nat → Step → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, s, e =>
    ((bodyStep fns cs ss tot false [] s e).or (truthStepAt fns cs ss tot [] s e)).or
      (match s.pos, e with
      | 1 :: p, .PropNot a => (truthStepC fns cs ss tot n { s with pos := p } a).map .PropNot
      | (i + 1) :: p, .PropAnd es =>
        match es.drop i with
        | t :: post => (truthStepC fns cs ss tot n { s with pos := p } t).map fun t' =>
            .PropAnd (es.take i ++ t' :: post)
        | [] => none
      | (i + 1) :: p, .PropOr es =>
        match es.drop i with
        | t :: post => (truthStepC fns cs ss tot n { s with pos := p } t).map fun t' =>
            .PropOr (es.take i ++ t' :: post)
        | [] => none
      | _, _ => none)

/-- `bodySimp` for the body of a predicate, whose steps only have to keep its truth. -/
def predSimp (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (tot : Bool)
    (K : KindTab) (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  let Fs := bodyFacts fns K [] params ks
  match findSteps simps b with
  | some steps => splitAll cs ss false Fs (truthStepsD fns cs ss tot Fs {} steps b)
  | none => b

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fns cs ss is eqm ft

theorem Keeps.truthAt {part : Bool} {Fs : List Fact} {e e' : Expr} {P : Program} (h : Keeps A O P part Fs e e')
    {env : Env} (hF : FHolds A O P Fs env) : TruthAt A noGraph O P env e e' :=
  .of_vals fun j v hv => h.1 j env v (fun f hf => hF f hf j) hv

/-- A let whose variable its body doesn't mention has the values of its body. -/
theorem dropsLet_vals {P : Program} (hA : Inox.FLocal.ALocal A) {t t' : Expr} (h : dropsLet t t' = true)
    (env : Env) : ValsTr A O P env env t t' := by
  unfold dropsLet at h
  split at h
  · next x v b =>
    obtain ⟨hx, hb⟩ := Bool.and_eq_true_iff.mp h
    cases exprEq_eq _ _ _ hb
    intro j w hw
    refine ⟨w, ?_, .refl w⟩
    rw [fevalA] at hw
    split at hw
    · next w0 _ =>
      obtain ⟨tys, vs⟩ := env
      rw [env_bind] at hw
      rw [← hw]
      refine ((Inox.FLocal.flocal_all hA _).1 t' (Nat.lt_succ_self _) j tys _ _ fun z hz => ?_).symm
      have hzx : z ≠ x := by
        rintro rfl
        rw [hz] at hx
        cases hx
      simp [lookup_var, hzx]
    · cases hw
    · cases hw
  · cases h

/-- What holds or fails after steps that keep the truth, at a level (`TruthAt`), holds or fails with some fuel. -/
theorem TruthAt.ftruth {P : Program} (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {env : Env} {e e' : Expr}
    (h : TruthAt A noGraph O P env e e') {m : Int} {b : Bool} (hm : ftruthA A noGraph O P m env e = .Ok b) :
    ∃ m', ftruthA A noGraph O P m' env e' = .Ok b := by
  have hm' := (ftruth_mono_allA hO (Asm.Le.refl A) (Int.le_max_left m 0) _ _).ok hm
  obtain ⟨r, j, hB, hr⟩ := readA_of_truth hA (Int.le_max_right m 0) (j := 0) (by omega) hm'
  obtain ⟨r', j', hB', hr'⟩ := h r j b hB.1 hB.2.2.1 hr
  exact ⟨r' + 1, truth_of_readA hO hA hB'.1 hB'.2.2.1 hr'⟩

theorem truthStepAt_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O PP A)
    {tot : Bool} (ht : tot = true → ft = .TotalFunctions) {Fs : List Fact} {s : Step} {e e' : Expr}
    (h : truthStepAt fns cs ss tot Fs s e = some e') {env : Env} (hF : FHolds A O PP Fs env) :
    TruthAt A noGraph O PP env e e' := by
  obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  generalize s.pos.take (s.pos.length - k) = p at h
  generalize s.pos.drop (s.pos.length - k) = q at h
  have hv : ∀ {A}, Lv noGraph O PP A → ∀ {B part t t'}, matchUnfold fns B part t t' = true → ∀ env,
      ValsTr A O PP env env t t' := fun hL _ _ _ _ h env =>
    matchUnfold_vals (P := PP) hO hRsp hTW hL h env
  refine truthStep_at hO hTW ht (fun A hA part Fs t t' h => have h := stepRule_ok hO hRsp hTW hA h; ⟨h.1, h.2.2⟩)
    (fun A hA part Fs t t' h => ?_) (fun part Fs t t' h env hF m b hb => ?_) (fun t t' h env => ?_)
    hL _ _ _ _ _ h env hF
  · refine stepRuleT_sim (s := s) (q := q) hO hRsp hTW hA ?_
    unfold stepRuleF at h
    unfold stepRuleT
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      rw [hr, Option.bind_some, ite_eq_left ((Bool.or_eq_true _ _ ▸ hc).elim
        (fun h => by rw [h, Bool.true_or]) fun h => by
          rw [matchUnfold_in (Bool.and_eq_true_iff.mp h).1, Bool.or_true])]
      exact h
    · cases h
  · unfold stepRuleF at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      cases h
      rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact (propLogic_fuel (Bool.and_eq_true_iff.mp hc).2 hF m b).1 hb
      · obtain ⟨hc, hp⟩ := Bool.and_eq_true_iff.mp hc
        exact ValsTr.truth hO (hL.local hO) (hv hL hc env) (fun h => by simpa [h] using hp) hb
    · cases h
  · obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hv hL h env
    · exact dropsLet_vals (hL.local hO) h env

theorem truthStepsD_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) (hL : Lv noGraph O PP A)
    {tot : Bool} (ht : tot = true → ft = .TotalFunctions) {Fs : List Fact} {env : Env}
    (hF : FHolds A O PP Fs env) : ∀ (steps : List Step) (d : LeftOut) (e : Expr),
      TruthAt A noGraph O PP env e (truthStepsD fns cs ss tot Fs d steps e)
  | [], _, e => .refl e
  | s :: steps, d, e => by
    unfold truthStepsD
    split
    · next e1 h =>
      refine TruthAt.trans ?_ (truthStepsD_ok hO hRsp hTW hL ht hF steps (d.taken s) e1)
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact (bodyStep_keeps hO hRsp hTW hL ⟨is, eqm, ft, rfl, ht⟩ h).truthAt hF
      · exact truthStepAt_ok hO hRsp hTW hL ht h hF
    · exact truthStepsD_ok hO hRsp hTW hL ht hF steps _ e

/-- **The steps of `truthStepC` keep where a proposition holds and fails**, with some fuel. -/
theorem truthStepC_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {tot : Bool}
    (ht : tot = true → ft = .TotalFunctions) : ∀ (n : Nat) (s : Step) (e e' : Expr),
      truthStepC fns cs ss tot n s e = some e' → ∀ Cs, Inox.PropContext.RefinesC O PP [] Cs e e'
  | 0, _, _, _ => fun h => by simp [truthStepC] at h
  | n + 1, s, e, e' => by
    intro h Cs
    have hL : Lv noGraph O PP (asmC noGraph O PP) := Lv.asmC hO
    have hA := hL.local hO
    have hF : ∀ env, FHolds (asmC noGraph O PP) O PP [] env := fun _ f hf => by cases hf
    unfold truthStepC at h
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · intro fuel env r _ _ hr
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact ((bodyStep_keeps hO hRsp hTW hL ⟨is, eqm, ft, rfl, ht⟩ h).truthAt (hF env)).ftruth hO hA hr
      · exact (truthStepAt_ok hO hRsp hTW hL ht h (hF env)).ftruth hO hA hr
    · have ih := truthStepC_ok hO hRsp hTW ht n { s with pos := s.pos.tail }
      split at h
      · next p a hp _ =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Inox.PropContext.refinesC_PropNot (ih a a' (by simpa [hp] using ha) Cs)
      · next i p es hp _ =>
        split at h
        · next t post hd =>
          obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
          exact Inox.PropContext.refinesC_PropAnd hO hd (ih t t' (by simpa [hp] using ht') _)
        · cases h
      · next i p es hp _ =>
        split at h
        · next t post hd =>
          obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
          exact Inox.PropContext.refinesC_PropOr hO hd (ih t t' (by simpa [hp] using ht') _)
        · cases h
      · cases h

/-- **The body of a predicate after its steps keeps the truth of the body**, at arguments of the kinds of
its parameters. -/
theorem predSimp_to (hO : O.Sound) (hRsp : O.Respects) (hTW : O.Answered) {tot : Bool}
    (ht : tot = true → ft = .TotalFunctions) {K : KindTab} {Cd : Vals}
    (hK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧ ∃ fs, CtorIn c fs PP)
    (hPr : Inox.Simplified.Results K Cd noGraph O PP) (simps : List (Expr × List Step))
    {params : List Id} {ks : List LK} (b : Expr) {vs : List Value} {bs : List Binding}
    (h : Has K.kinds Cd (.tuple ks) (.TupleV vs)) (hb : bind_all params vs = .Ok bs)
    (tys : List TypeBinding) :
    TruthTo noGraph O PP (.Env tys bs) b (predSimp fns cs ss tot K simps params ks b) := by
  intro A hL
  have hF : FHolds A O PP (bodyFacts fns K [] params ks) (.Env tys bs) := fun f hf fuel =>
    bodyFacts_hold hK (hPr.le hO (hL.le hO)) h hb (tyOk_nil _ _) fuel f hf
  unfold predSimp
  dsimp only
  split
  · exact (truthStepsD_ok hO hRsp hTW hL ht hF _ _ b).trans ((splitAll_keeps hO hL _).truthAt hF)
  · exact .refl b

end

end Inox.Joined
