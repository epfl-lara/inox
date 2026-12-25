/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAnswers
public import Inox.Joined.TypedEval
public import Inox.Joined.EqFree
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The definitions of the questions of the class read agreeing answers alike

Answers `qa` about `P` and `qa'` about `P'` that agree through the map to `P'` on the questions of
the class, closed under equivalence, and that answer `false` to the questions determined `false`
in both programs (`AgreeVia`), make the definition of each question of the class (`Asks`) give the
same answer in both programs (`asks_readsAlike`).
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}

/-- What the proofs of `asks_readsAlike` take of the two programs: the semantics admits the same
closures in both, typings of values that aren't of type-checked closures at types of `tcvTy` are
determined `false` in both (`bothFalse_have_types`), functions of type-checked closures have, at
arguments of their types, the same results in both, which are of their result types, and the
fields of the constructors of the sorts are at types of the class. -/
structure InterpsHyps (O : Oracle) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is is' : List Interpretation) (eq : FunctionEquality) (ft : FunctionTypes) (A : Ask) :
    Prop where
  sound : O.Sound
  admitted : ∀ t v, admitted O (.Program fs cs ss is eq ft) t v = admitted O (.Program fs cs ss is' eq ft) t v
  types_false : ∀ tenv vars vs Ts, tcbTys cs ss (erase_all (Intended.resolveA tenv Ts)) = true →
    ¬TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tenv Ts)) vs →
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs Ts)
  params_false : ∀ tenv vars vs ps, tcbTys cs ss (erase_params (Intended.resolveP tenv ps)) = true →
    ¬TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tenv ps)) vs →
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.params_have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs ps)
  apply : ∀ (qa qa' : Question → Bool) Ts U f vs r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
    TCVLA A (.Program fs cs ss is eq ft) Ts vs →
    ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
      ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r)
  apply_typed : ∀ (qa : Question → Bool) Ts U f vs n r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
    TCVLA A (.Program fs cs ss is eq ft) Ts vs →
    apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r → TCVA A (.Program fs cs ss is eq ft) U r
  distinct : ∀ T xs, FoTy (.Program fs cs ss is eq ft) T → (∀ x ∈ xs, TCVA A (.Program fs cs ss is eq ft) T x) →
    ((∃ n, distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) ↔
      ∃ n, distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true)
  fields : ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
    lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
    tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
    TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv []) args →
    ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
      (.Env (bind_types tparams args tenv) []) fps

/-- The hypotheses on typings determined `false`, from the typings of values of type-checked closures
(`bothFalse_have_types`), where the values of type-checked closures of the second program are such
values of the first. -/
theorem InterpsHyps.ofTyped {A' : Ask} [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] [AdmitsBags A O (.Program fs cs ss is eq ft)]
    [AdmitsBags A' O (.Program fs cs ss is' eq ft)] (hO : O.Sound) (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
    (hA' : ∀ T v, A' T v → A T v)
    (hadm : ∀ t v, Inox.Semantics.admitted O (.Program fs cs ss is eq ft) t v = Inox.Semantics.admitted O (.Program fs cs ss is' eq ft) t v)
    (hap : ∀ (qa qa' : Question → Bool) Ts U f vs r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
      TCVLA A (.Program fs cs ss is eq ft) Ts vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r))
    (hapt : ∀ (qa : Question → Bool) Ts U f vs n r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
      TCVLA A (.Program fs cs ss is eq ft) Ts vs →
      apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r → TCVA A (.Program fs cs ss is eq ft) U r)
    (hdist : ∀ T xs, FoTy (.Program fs cs ss is eq ft) T → (∀ x ∈ xs, TCVA A (.Program fs cs ss is eq ft) T x) →
      ((∃ n, distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) ↔
        ∃ n, distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true))
    (hfields : ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
      tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
      TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv []) args →
      ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
        (.Env (bind_types tparams args tenv) []) fps) :
    InterpsHyps O fs cs ss is is' eq ft A where
  sound := hO
  admitted := hadm
  types_false _ _ _ _ hT h := bothFalse_have_types hO hTW hGT' hA' hT h
  params_false _ _ _ _ hT h := bothFalse_params_have_types hO hTW hGT' hA' hT h
  apply := hap
  apply_typed := hapt
  distinct := hdist
  fields := hfields

variable (hH : InterpsHyps O fs cs ss is is' eq ft A) {qa qa' : Question → Bool}
  (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
    (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')

include hag in
/-- Agreeing answers agree on the questions of the class. -/
theorem _root_.Inox.Semantics.AgreeVia.asks {r : Question}
    (h : Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A r) :
    qa r = qa' (Question.setProgram (.Program fs cs ss is' eq ft) r) :=
  hag.1 r ⟨r, QEquiv.sq_equivalence.refl r, h⟩

include hag in
theorem _root_.Inox.Semantics.AgreeVia.false {r : Question}
    (h : BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft)) r) :
    qa r = false ∧ qa' (Question.setProgram (.Program fs cs ss is' eq ft) r) = false :=
  hag.2 r h

theorem erase_resolve_fn (tenv : List TypeBinding) (ts : List Ty) (t : Ty) :
    erase (Intended.resolveT tenv (.FunctionType ts t)) =
      .FunctionType (erase_all (Intended.resolveA tenv ts)) (erase (Intended.resolveT tenv t)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_pi (tenv : List TypeBinding) (ps : List Param) (t : Ty) :
    erase (Intended.resolveT tenv (.PiType ps t)) =
      .FunctionType (erase_params (Intended.resolveP tenv ps)) (erase (Intended.resolveT tenv t)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_tuple (tenv : List TypeBinding) (ts : List Ty) :
    erase (Intended.resolveT tenv (.TupleType ts)) = .TupleType (erase_all (Intended.resolveA tenv ts)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_adt (tenv : List TypeBinding) (s : Id) (ts : List Ty) :
    erase (Intended.resolveT tenv (.ADTType s ts)) = .ADTType s (erase_all (Intended.resolveA tenv ts)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_refine (tenv : List TypeBinding) (x : Id) (u : Ty) (p : Expr) :
    erase (Intended.resolveT tenv (.RefinementType x u p)) = erase (Intended.resolveT tenv u) := by
  simp only [Intended.resolveT, erase]

theorem erase_params_resolveP (tenv : List TypeBinding) : ∀ ps : List Param,
    erase_params (Intended.resolveP tenv ps) = erase_all (Intended.resolveA tenv (param_types ps))
  | [] => by simp [Intended.resolveP, Intended.resolveA, param_types]
  | .Param x t :: ps => by
    simp only [Intended.resolveP, erase_params, param_types, Intended.resolveA, erase_all,
      erase_params_resolveP tenv ps]

theorem env_types_env_bind (env : Env) (x : Id) (v : Value) : env_types (env_bind env x v) = env_types env := by
  cases env; rfl

open Classical in
theorem decide_exists_ok {g g' : Int → Result Bool}
    (h : (∃ n, g n = .Ok true) ↔ ∃ n, g' n = .Ok true) :
    decide (∃ n, decide (g n = .Ok true) = true) = decide (∃ n, decide (g' n = .Ok true) = true) := by
  simp only [decide_eq_true_eq]
  exact decide_eq_decide.mpr h

theorem tcvba_elems {P : Program} {T : Ty} : ∀ {xs : List BagEntry}, TCVBA A P T xs →
    ∀ x ∈ bag_elems xs, TCVA A P T x
  | [], _, _, hm => by simp [bag_elems] at hm
  | .BagEntry _ _ :: _, .cons h t, x, hm => by
    simp only [bag_elems, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h
    · exact tcvba_elems t x hm

include hH hag in
/-- The definition of a typing of the class reads agreeing answers alike. -/
theorem readsAlike_has_type : ∀ (n : Nat) (env : Env) (v : Value) (t : Ty),
    sizeOf (env_types env) < n →
    TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env t →
    TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) t)) v →
    O.rhsWith qa (.has_type (.Program fs cs ss is eq ft) env v t) =
      O.rhsWith qa' (.has_type (.Program fs cs ss is' eq ft) env v t)
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, env, v, t, hn, ht, hv => by
    cases t with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => simp only [Oracle.rhsWith]
    | PropType => simp only [Oracle.rhsWith]
    | SetType _ | MapType _ _ | SigmaType _ _ =>
      cases ht with | prim h => simp [primTyC] at h
    | «PiType» ps t =>
      obtain ⟨hF, hc, hcs⟩ : PiC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps t ∧
          CongTy (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps))
            (erase (Intended.resolveT (env_types env) t)) ∧
          TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
            (erase_params (Intended.resolveP (env_types env) ps)) := by
        cases ht with
        | prim h => simp [primTyC] at h
        | pi hF hc hcs => exact ⟨hF, hc, hcs⟩
      obtain ⟨hps, hE⟩ : ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps ∧
          tcbTys cs ss (erase_params (Intended.resolveP (env_types env) ps)) = true := by
        cases hF with | mk hps _ hE _ _ => exact ⟨hps, hE⟩
      by_cases hcl : ∃ ps b e, v = .ClosureV ps b e
      · obtain ⟨qs, b, cenv, rfl⟩ := hcl
        have hv' := hv
        rw [erase_resolve_pi] at hv'
        simp only [Oracle.rhsWith]
        rw [hag.asks (r := .pi_has_type (.Program fs cs ss is eq ft) env (.ClosureV qs b cenv) ps t)
            ⟨rfl, hF, hv⟩,
          hag.asks (r := .pi_terminates (.Program fs cs ss is eq ft) env (.ClosureV qs b cenv) ps)
            ⟨rfl, hps, hE, _, hv'⟩, hH.admitted]
        by_cases hD : erase_all (O.resolve_all (env_types cenv) (param_types qs)) =
            erase_params (O.resolve_params (env_types env) ps)
        · have hD' := hD
          rw [Intended.soundRest_resolve_all_eq hH.sound.toSoundRest,
            Intended.soundRest_resolve_params_eq hH.sound.toSoundRest] at hD'
          rw [hag.asks (r := .congruent (.Program fs cs ss is eq ft) (.ClosureV qs b cenv))
            ⟨rfl, qs, b, cenv, _, rfl, by rw [hD']; exact hc, by rw [hD']; exact hcs, by rw [hD']; exact hE,
              by rw [hD']; exact hv'⟩]
          rfl
        · simp only [hD, decide_false, Bool.false_and]
      · cases v <;> simp only [Oracle.rhsWith]; exact absurd ⟨_, _, _, rfl⟩ hcl
    | BagType u =>
      obtain ⟨hu, hT⟩ : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env u ∧
          tcbTy cs ss (erase (Intended.resolveT (env_types env) (.BagType u))) = true := by
        cases ht with
        | prim h => simp [primTyC] at h
        | bag hu hT => exact ⟨hu, hT⟩
      simp only [Intended.resolveT, erase] at hT hv
      simp only [tcbTy, Bool.and_eq_true] at hT
      obtain ⟨⟨-, hfo⟩, -⟩ := hT
      cases hv with
      | base h => simp [baseV] at h
      | @bag _ t xs hx _ _ =>
        simp only [Oracle.rhsWith]
        rw [Intended.soundRest_resolve_eq hH.sound.toSoundRest,
          hag.asks (r := .bag_has_type (.Program fs cs ss is eq ft) env xs u) ⟨rfl, hu, hx⟩,
          decide_exists_ok (hH.distinct _ _ hfo (fun x hm => tcvba_elems hx x hm))]
        rfl
    | TypeParameter x =>
      cases hl : lookup_type (env_types env) x with
      | none => rw [Oracle.rhsWith_tparam_none _ hl, Oracle.rhsWith_tparam_none _ hl]
      | some b =>
        obtain ⟨y, u, uenv⟩ := b
        rw [Oracle.rhsWith_tparam _ hl, Oracle.rhsWith_tparam _ hl]
        have hu : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env uenv []) u := by
          cases ht with
          | prim h => simp [primTyC] at h
          | tp_none h => rw [hl] at h; cases h
          | tp_some h hu => rw [hl] at h; cases h; exact hu
        have hs := Intended.lookup_type_size hl
        rw [Intended.resolveT_tp_some hl] at hv
        exact readsAlike_has_type n (.Env uenv []) v u (by simp only [env_types]; omega) hu hv
    | TupleType ts =>
      have h : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts := by
        cases ht with
        | prim h => simp [primTyC] at h
        | tuple h => exact h
      rw [erase_resolve_tuple] at hv
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
      simp only [Oracle.rhsWith]
      exact hag.asks (r := .have_types (.Program fs cs ss is eq ft) env xs ts) ⟨rfl, h, hx⟩
    | RefinementType x u p =>
      obtain ⟨hu, hp⟩ : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env u ∧
          ∀ v, TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) u)) v →
            HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (env_bind env x v) p := by
        cases ht with
        | prim h => simp [primTyC] at h
        | refine hu hp => exact ⟨hu, hp⟩
      rw [erase_resolve_refine] at hv
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env v u) ⟨rfl, hu, hv⟩,
        hag.asks (r := .holds (.Program fs cs ss is eq ft) (env_bind env x v) p) ⟨rfl, hp v hv⟩]
      rfl
    | FunctionType ts t =>
      obtain ⟨hF, hc, hcs⟩ : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t ∧
          CongTy (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts))
            (erase (Intended.resolveT (env_types env) t)) ∧
          TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
            (erase_all (Intended.resolveA (env_types env) ts)) := by
        cases ht with
        | prim h => simp [primTyC] at h
        | fn hF hc hcs => exact ⟨hF, hc, hcs⟩
      obtain ⟨hts, hE⟩ : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts ∧
          tcbTys cs ss (erase_all (Intended.resolveA (env_types env) ts)) = true := by
        cases hF with | mk hts _ hE _ _ => exact ⟨hts, hE⟩
      by_cases hcl : ∃ ps b e, v = .ClosureV ps b e
      · obtain ⟨ps, b, cenv, rfl⟩ := hcl
        have hv' := hv
        rw [erase_resolve_fn] at hv'
        simp only [Oracle.rhsWith]
        rw [hag.asks (r := .function_has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts t)
            ⟨rfl, hF, hv⟩,
          hag.asks (r := .function_terminates (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts)
            ⟨rfl, hts, hE, _, hv'⟩, hH.admitted]
        by_cases hD : erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
            erase_all (O.resolve_all (env_types env) ts)
        · have hD' := hD
          rw [Intended.soundRest_resolve_all_eq hH.sound.toSoundRest] at hD'
          rw [hag.asks (r := .congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv))
            ⟨rfl, ps, b, cenv, _, rfl, by rw [hD']; exact hc, by rw [hD']; exact hcs, by rw [hD']; exact hE,
              by rw [hD']; exact hv'⟩]
          rfl
        · simp only [hD, decide_false, Bool.false_and]
      · cases v <;> simp only [Oracle.rhsWith]; exact absurd ⟨_, _, _, rfl⟩ hcl
    | ADTType s args =>
      obtain ⟨hT, hargs, hinv⟩ : tcvTy ss (tcvSorts cs ss)
            (erase (Intended.resolveT (env_types env) (.ADTType s args))) = true ∧
          TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env (env_types env) []) args ∧
          (∀ s3 tparams f eqf, lookup_sort ss s = .Ok (.Sort s3 tparams (some f) eqf) →
            ∀ v, TCVA A (.Program fs cs ss is eq ft)
              (erase (Intended.resolveT (env_types env) (.ADTType s args))) v →
              InvAlike O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) f args (env_types env) v) := by
        cases ht with
        | prim h => simp [primTyC] at h
        | adt hT hargs hinv => exact ⟨hT, hargs, hinv⟩
      have hv0 := hv
      rw [erase_resolve_adt] at hv
      obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt hv
      simp only [Oracle.rhsWith]
      cases hc : lookup_ctor cs c with
      | Stuck => rfl
      | OutOfFuel => rfl
      | Ok k =>
        obtain ⟨c', s2, fps⟩ := k
        cases hs : lookup_sort ss s with
        | Stuck => rfl
        | OutOfFuel => rfl
        | Ok srt =>
          obtain ⟨s3, tparams, inv, eqf⟩ := srt
          dsimp only
          by_cases hss : s = s2
          · subst hss
            obtain ⟨Fs', hF', he, -⟩ := (tcvTy_parts (.Program fs cs ss is eq ft)).fields hc hs hT
            have hFs : Fs = Fs' := by
              have := hF.symm.trans hF'
              cases this; rfl
            subst hFs
            have hx' : TCVLA A (.Program fs cs ss is eq ft)
                (erase_params (Intended.resolveP (bind_types tparams args (env_types env)) fps)) xs := by
              rw [erase_params_resolveP, he]; exact hx
            rw [hag.asks (r := .params_have_types (.Program fs cs ss is eq ft)
                (.Env (bind_types tparams args (env_types env)) []) xs fps)
              ⟨rfl, hH.fields c c' s fps s3 tparams inv eqf args (env_types env) hc hs hT hargs, hx'⟩]
            cases inv with
            | none => rfl
            | some f =>
              dsimp only
              rw [hag.asks (r := .invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
                (.ADTV c (erase_all (Intended.resolveA (env_types env) args)) xs))
                ⟨rfl, hinv s3 tparams f eqf hs _ hv0⟩]
              rfl
          · simp only [hss, decide_false, Bool.false_and]

include hag in
theorem readsAlike_have_types {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts →
    TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts)) vs →
    O.rhsWith qa (.have_types (.Program fs cs ss is eq ft) env vs ts) =
      O.rhsWith qa' (.have_types (.Program fs cs ss is' eq ft) env vs ts)
  | vs, [], _, hv => by
    rw [Intended.resolveA] at hv
    cases hv
    simp only [Oracle.rhsWith]
  | vs, t :: ts, .cons ht hts, hv => by
    rw [Intended.resolveA] at hv
    simp only [erase_all] at hv
    cases hv with
    | cons h1 h2 =>
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env _ t) ⟨rfl, ht, h1⟩,
        hag.asks (r := .have_types (.Program fs cs ss is eq ft) env _ ts) ⟨rfl, hts, h2⟩]
      rfl

include hag in
theorem readsAlike_params_have_types {env : Env} : ∀ {vs : List Value} {ps : List Param},
    ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps →
    TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps)) vs →
    O.rhsWith qa (.params_have_types (.Program fs cs ss is eq ft) env vs ps) =
      O.rhsWith qa' (.params_have_types (.Program fs cs ss is' eq ft) env vs ps)
  | vs, [], _, hv => by
    rw [Intended.resolveP] at hv
    cases hv
    simp only [Oracle.rhsWith]
  | vs, .Param x t :: ps, .cons ht hps, hv => by
    rw [Intended.resolveP] at hv
    simp only [erase_params] at hv
    cases hv with
    | cons h1 h2 =>
      rename_i v vs
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env v t) ⟨rfl, ht, h1⟩,
        hag.asks (r := .params_have_types (.Program fs cs ss is eq ft) (env_bind env x v) vs ps)
          ⟨rfl, hps v h1, by rw [env_types_env_bind]; exact h2⟩]
      rfl

/-- What evaluation gives in a holds question, it gives in both programs, and its truth is read
alike. -/
theorem holdable_alike (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')
    {v : Value}
    (h : ResC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A v) :
    value_holds_with O qa (.Program fs cs ss is eq ft) v =
        value_holds_with O qa' (.Program fs cs ss is' eq ft) v ∧
      value_fails_with O qa (.Program fs cs ss is eq ft) v =
        value_fails_with O qa' (.Program fs cs ss is' eq ft) v := by
  cases h with
  | bool b => exact ⟨rfl, rfl⟩
  | @prop t env' hp =>
    simp only [value_holds_with, value_fails_with]
    exact ⟨hag.asks (r := .prop_holds (.Program fs cs ss is eq ft) env' t) ⟨rfl, hp⟩,
      hag.asks (r := .prop_fails (.Program fs cs ss is eq ft) env' t) ⟨rfl, hp⟩⟩

/-- `(∃ fuel v, eval gives v ∧ F v)` alike in both programs, for `F` the truth or the falsity of
the value. -/
theorem holds_alike {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e)
    (F : (Question → Bool) → Program → Value → Bool)
    (hF : ∀ v, ResC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A v →
      F qa (.Program fs cs ss is eq ft) v = F qa' (.Program fs cs ss is' eq ft) v) :
    (∃ (fuel : Int) (v : Value), eval_with O qa (.Program fs cs ss is eq ft) true fuel env e = .Ok v ∧
        F qa (.Program fs cs ss is eq ft) v = true) ↔
      ∃ (fuel : Int) (v : Value), eval_with O qa' (.Program fs cs ss is' eq ft) true fuel env e = .Ok v ∧
        F qa' (.Program fs cs ss is' eq ft) v = true := by
  obtain ⟨hev, hres⟩ := h
  constructor
  · rintro ⟨n, v, he, hv⟩
    obtain ⟨m, hm⟩ := (hev qa qa' (.Ok v) (by simp)).1 ⟨n, he⟩
    exact ⟨m, v, hm, (hF v (hres qa n v he)) ▸ hv⟩
  · rintro ⟨m, v, hm, hv⟩
    obtain ⟨n, he⟩ := (hev qa qa' (.Ok v) (by simp)).2 ⟨m, hm⟩
    exact ⟨n, v, he, (hF v (hres qa n v he)).symm ▸ hv⟩

include hag in
theorem readsAlike_holds {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    O.rhsWith qa (.holds (.Program fs cs ss is eq ft) env e) =
      O.rhsWith qa' (.holds (.Program fs cs ss is' eq ft) env e) := by
  simp only [Oracle.rhsWith]
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact (holds_alike h (fun qa P v => value_holds_with O qa P v)
    fun v hv => (holdable_alike hag hv).1)

include hag in
theorem readsAlike_fails {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    O.rhsWith qa (.fails (.Program fs cs ss is eq ft) env e) =
      O.rhsWith qa' (.fails (.Program fs cs ss is' eq ft) env e) := by
  simp only [Oracle.rhsWith]
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact (holds_alike h (fun qa P v => value_fails_with O qa P v)
    fun v hv => (holdable_alike hag hv).2)

theorem readsAlike_invariant_holds {f : Id} {args : List Ty} {tenv : List TypeBinding} {v : Value}
    (h : InvAlike O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) f args tenv v) :
    O.rhsWith qa (.invariant_holds (.Program fs cs ss is eq ft) f args tenv v) =
      O.rhsWith qa' (.invariant_holds (.Program fs cs ss is' eq ft) f args tenv v) := by
  simp only [Oracle.rhsWith]
  obtain ⟨hev, hres⟩ := h
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨n, r, he, hr⟩ => ?_, fun ⟨m, r, hm, hr⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := (hev qa qa' r).1 ⟨n, he⟩
    obtain ⟨b, rfl⟩ := hres qa n r he
    exact ⟨m, _, hm, by simpa [value_holds_with] using hr⟩
  · obtain ⟨n, he⟩ := (hev qa qa' r).2 ⟨m, hm⟩
    obtain ⟨b, rfl⟩ := hres qa n r he
    exact ⟨n, _, he, by simpa [value_holds_with] using hr⟩

include hH hag in
/-- The definition of the typing of a function value of the class reads agreeing answers alike, of
two function values with the same results at the arguments of the erased types of the parameters. -/
theorem readsAlike_function_has_type' {env : Env} {f f' : Value} {ts : List Ty} {t : Ty}
    (hF : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t)
    (hap : ∀ vs r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts)) vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f' vs = .Ok r))
    (hapt : ∀ vs n r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts)) vs →
      apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r →
      TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) t)) r) :
    O.rhsWith qa (.function_has_type (.Program fs cs ss is eq ft) env f ts t) =
      O.rhsWith qa' (.function_has_type (.Program fs cs ss is' eq ft) env f' ts t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨hts, ht, hE, hts0, ht0⟩ := hF
  simp only [env_types, env_vars] at hts ht hE hts0 ht0 hap hapt
  simp only [Oracle.rhsWith, env_types, env_vars]
  rw [Intended.soundRest_resolve_all_eq hH.sound.toSoundRest, Intended.soundRest_resolve_eq hH.sound.toSoundRest]
  refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
  -- the answers that the definition reads at a result `r` of the arguments `vs`
  have hK : ∀ r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tys ts)) vs →
      TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT tys t)) r →
      ((!(qa (.have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs (erase_all (Intended.resolveA tys ts)))) ||
          qa (.has_type (.Program fs cs ss is eq ft) (.Env [] vars) r (erase (Intended.resolveT tys t)))) &&
        (!(qa (.have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs ts)) ||
          qa (.has_type (.Program fs cs ss is eq ft) (.Env tys vars) r t))) =
      ((!(qa' (.have_types (.Program fs cs ss is' eq ft) (.Env [] vars) vs (erase_all (Intended.resolveA tys ts)))) ||
          qa' (.has_type (.Program fs cs ss is' eq ft) (.Env [] vars) r (erase (Intended.resolveT tys t)))) &&
        (!(qa' (.have_types (.Program fs cs ss is' eq ft) (.Env tys vars) vs ts)) ||
          qa' (.has_type (.Program fs cs ss is' eq ft) (.Env tys vars) r t))) := by
    intro r hvs hr
    rw [hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs _)
        ⟨rfl, hts0, by simpa only [env_types, QEquiv.resolveA_nil, erase_all_erase_all] using hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env [] vars) r _)
        ⟨rfl, ht0, by simpa only [env_types, QEquiv.resolveT_nil, erase_erase] using hr⟩,
      hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs ts) ⟨rfl, hts, hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env tys vars) r t) ⟨rfl, ht, hr⟩]
    rfl
  by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tys ts)) vs
  · constructor
    · intro H n r
      by_cases ha : apply_with O qa' (.Program fs cs ss is' eq ft) true n f' vs = .Ok r
      · obtain ⟨m, hm⟩ := (hap vs r hvs).2 ⟨n, ha⟩
        have := H m r
        simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
        simp only [ha, decide_true, Bool.not_true, Bool.false_or]
        rwa [← hK r hvs (hapt vs m r hvs hm)]
      · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
    · intro H n r
      by_cases ha : apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r
      · obtain ⟨m, hm⟩ := (hap vs r hvs).1 ⟨n, ha⟩
        have := H m r
        simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
        simp only [ha, decide_true, Bool.not_true, Bool.false_or]
        rwa [hK r hvs (hapt vs n r hvs ha)]
      · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
  · -- arguments that aren't typed are typed by neither program
    have h0 := hag.false (hH.types_false [] vars vs (erase_all (Intended.resolveA tys ts))
      (by simpa only [pSs, pCs, QEquiv.resolveA_nil, erase_all_erase_all] using hE)
      (by simpa only [QEquiv.resolveA_nil, erase_all_erase_all] using hvs))
    have h1 := hag.false (hH.types_false tys vars vs ts (by simpa only [pSs, pCs] using hE) hvs)
    simp only [Question.setProgram] at h0 h1
    simp only [h0.1, h0.2, h1.1, h1.2, Bool.not_false, Bool.true_or, Bool.and_self, Bool.or_true]

include hH hag in
theorem readsAlike_function_has_type {env : Env} {f : Value} {ts : List Ty} {t : Ty}
    (hF : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t)
    (hf : TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) (.FunctionType ts t))) f) :
    O.rhsWith qa (.function_has_type (.Program fs cs ss is eq ft) env f ts t) =
      O.rhsWith qa' (.function_has_type (.Program fs cs ss is' eq ft) env f ts t) := by
  rw [erase_resolve_fn] at hf
  exact readsAlike_function_has_type' hH hag hF (fun vs r hvs => hH.apply qa qa' _ _ f vs r hf hvs)
    (fun vs n r hvs hn => hH.apply_typed qa _ _ f vs n r hf hvs hn)

include hH hag in
theorem readsAlike_function_terminates' {env : Env} {f f' : Value} {ts : List Ty}
    (hts : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts)
    (hE : tcbTys cs ss (erase_all (Intended.resolveA (env_types env) ts)) = true)
    (hap0 : ∀ vs r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts)) vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f' vs = .Ok r)) :
    O.rhsWith qa (.function_terminates (.Program fs cs ss is eq ft) env f ts) =
      O.rhsWith qa' (.function_terminates (.Program fs cs ss is' eq ft) env f' ts) := by
  obtain ⟨tys, vars⟩ := env
  simp only [env_types] at hts hE hap0
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith]
    refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
    by_cases hvs : TCVLA A (.Program fs cs ss is eq .TotalFunctions) (erase_all (Intended.resolveA tys ts)) vs
    · rw [hag.asks (r := .have_types (.Program fs cs ss is eq .TotalFunctions) (.Env tys vars) vs ts) ⟨rfl, hts, hvs⟩]
      have hap : (∃ (fuel : Int) (r : Value), apply_with O qa (.Program fs cs ss is eq .TotalFunctions) true fuel f vs = .Ok r) ↔
          ∃ (fuel : Int) (r : Value), apply_with O qa' (.Program fs cs ss is' eq .TotalFunctions) true fuel f' vs = .Ok r :=
        ⟨fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hap0 vs r hvs).1 ⟨n, h⟩; ⟨m, r, hm⟩,
          fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hap0 vs r hvs).2 ⟨n, h⟩; ⟨m, r, hm⟩⟩
      simp only [Question.setProgram, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hap]
    · have h1 := hag.false (hH.types_false tys vars vs ts hE hvs)
      simp only [Question.setProgram] at h1
      simp only [h1.1, h1.2, Bool.not_false, Bool.true_or]

include hH hag in
theorem readsAlike_function_terminates {env : Env} {f : Value} {ts : List Ty}
    (hts : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts)
    (hE : tcbTys cs ss (erase_all (Intended.resolveA (env_types env) ts)) = true)
    {U : Ty} (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType (erase_all (Intended.resolveA (env_types env) ts)) U) f) :
    O.rhsWith qa (.function_terminates (.Program fs cs ss is eq ft) env f ts) =
      O.rhsWith qa' (.function_terminates (.Program fs cs ss is' eq ft) env f ts) :=
  readsAlike_function_terminates' hH hag hts hE fun vs r hvs => hH.apply qa qa' _ _ f vs r hf hvs

open Classical in
/-- Quantifications over the results of applications and the bindings of their arguments read
alike. -/
theorem forall_ok_bind_iff {g g' : Int → Result Value} {b : Result (List Binding)}
    {K K' : Value → List Binding → Bool}
    (hg : ∀ r, (∃ n, g n = .Ok r) ↔ ∃ n, g' n = .Ok r)
    (hK : ∀ r bs, (∃ n, g n = .Ok r) → b = .Ok bs → K r bs = K' r bs) :
    (∀ (n : Int) (r : Value) (bs : List Binding),
        (!(decide (b = .Ok bs) && decide (g n = .Ok r)) || K r bs) = true) ↔
      ∀ (n : Int) (r : Value) (bs : List Binding),
        (!(decide (b = .Ok bs) && decide (g' n = .Ok r)) || K' r bs) = true := by
  constructor
  · intro H n r bs
    by_cases hb : b = .Ok bs
    · by_cases ha : g' n = .Ok r
      · obtain ⟨m, hm⟩ := (hg r).2 ⟨n, ha⟩
        have := H m r bs
        simp only [hb, hm, decide_true, Bool.true_and, Bool.not_true, Bool.false_or] at this
        simp only [hb, ha, decide_true, Bool.true_and, Bool.not_true, Bool.false_or]
        rwa [← hK r bs ⟨m, hm⟩ hb]
      · simp only [ha, decide_false, Bool.and_false, Bool.not_false, Bool.true_or]
    · simp only [hb, decide_false, Bool.false_and, Bool.not_false, Bool.true_or]
  · intro H n r bs
    by_cases hb : b = .Ok bs
    · by_cases ha : g n = .Ok r
      · obtain ⟨m, hm⟩ := (hg r).1 ⟨n, ha⟩
        have := H m r bs
        simp only [hb, hm, decide_true, Bool.true_and, Bool.not_true, Bool.false_or] at this
        simp only [hb, ha, decide_true, Bool.true_and, Bool.not_true, Bool.false_or]
        rwa [hK r bs ⟨n, ha⟩ hb]
      · simp only [ha, decide_false, Bool.and_false, Bool.not_false, Bool.true_or]
    · simp only [hb, decide_false, Bool.false_and, Bool.not_false, Bool.true_or]

include hH hag in
/-- The definition of the typing of a dependent function of the class reads agreeing answers
alike. -/
theorem readsAlike_pi_has_type' {env : Env} {f f' : Value} {ps : List Param} {t : Ty}
    (hF : PiC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps t)
    (hap : ∀ vs r, TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps)) vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f' vs = .Ok r))
    (hapt : ∀ vs n r, TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps)) vs →
      apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r →
      TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) t)) r) :
    O.rhsWith qa (.pi_has_type (.Program fs cs ss is eq ft) env f ps t) =
      O.rhsWith qa' (.pi_has_type (.Program fs cs ss is' eq ft) env f' ps t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨hps, ht, hE, hts0, ht0⟩ := hF
  simp only [env_types, env_vars] at hps ht hE hts0 ht0 hap hapt
  simp only [Oracle.rhsWith, env_types, env_vars]
  rw [Intended.soundRest_resolve_params_eq hH.sound.toSoundRest, Intended.soundRest_resolve_eq hH.sound.toSoundRest]
  refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
  have hEP := erase_params_resolveP tys ps
  by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs
  · refine forall_ok_bind_iff (fun r => hap vs r hvs) fun r bs ⟨n, hn⟩ hbs => ?_
    have hr := hapt vs n r hvs hn
    rw [hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs _)
        ⟨rfl, hts0, by simpa only [env_types, hEP, QEquiv.resolveA_nil, erase_all_erase_all] using hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env [] vars) r _)
        ⟨rfl, ht0, by simpa only [env_types, QEquiv.resolveT_nil, erase_erase] using hr⟩,
      hag.asks (r := .params_have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs ps) ⟨rfl, hps, hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env tys (append_env bs vars)) r t)
        ⟨rfl, ht vs bs hvs hbs, hr⟩]
    rfl
  · have h0 := hag.false (hH.types_false [] vars vs (erase_params (Intended.resolveP tys ps))
      (by simpa only [pSs, pCs, hEP, QEquiv.resolveA_nil, erase_all_erase_all] using hE)
      (by simpa only [hEP, QEquiv.resolveA_nil, erase_all_erase_all] using hvs))
    have h1 := hag.false (hH.params_false tys vars vs ps (by simpa only [pSs, pCs] using hE) hvs)
    simp only [Question.setProgram] at h0 h1
    simp only [h0.1, h0.2, h1.1, h1.2, Bool.not_false, Bool.true_or, Bool.and_self, Bool.or_true]

include hH hag in
theorem readsAlike_pi_has_type {env : Env} {f : Value} {ps : List Param} {t : Ty}
    (hF : PiC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps t)
    (hf : TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) (.PiType ps t))) f) :
    O.rhsWith qa (.pi_has_type (.Program fs cs ss is eq ft) env f ps t) =
      O.rhsWith qa' (.pi_has_type (.Program fs cs ss is' eq ft) env f ps t) := by
  rw [erase_resolve_pi] at hf
  exact readsAlike_pi_has_type' hH hag hF (fun vs r hvs => hH.apply qa qa' _ _ f vs r hf hvs)
    (fun vs n r hvs hn => hH.apply_typed qa _ _ f vs n r hf hvs hn)

include hH hag in
theorem readsAlike_pi_terminates' {env : Env} {f f' : Value} {ps : List Param}
    (hps : ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps)
    (hE : tcbTys cs ss (erase_params (Intended.resolveP (env_types env) ps)) = true)
    (hap0 : ∀ vs r, TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps)) vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f' vs = .Ok r)) :
    O.rhsWith qa (.pi_terminates (.Program fs cs ss is eq ft) env f ps) =
      O.rhsWith qa' (.pi_terminates (.Program fs cs ss is' eq ft) env f' ps) := by
  obtain ⟨tys, vars⟩ := env
  simp only [env_types] at hps hE hap0
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith]
    refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
    by_cases hvs : TCVLA A (.Program fs cs ss is eq .TotalFunctions) (erase_params (Intended.resolveP tys ps)) vs
    · rw [hag.asks (r := .params_have_types (.Program fs cs ss is eq .TotalFunctions) (.Env tys vars) vs ps)
        ⟨rfl, hps, hvs⟩]
      have hap : (∃ (fuel : Int) (r : Value), apply_with O qa (.Program fs cs ss is eq .TotalFunctions) true fuel f vs = .Ok r) ↔
          ∃ (fuel : Int) (r : Value), apply_with O qa' (.Program fs cs ss is' eq .TotalFunctions) true fuel f' vs = .Ok r :=
        ⟨fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hap0 vs r hvs).1 ⟨n, h⟩; ⟨m, r, hm⟩,
          fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hap0 vs r hvs).2 ⟨n, h⟩; ⟨m, r, hm⟩⟩
      simp only [Question.setProgram, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hap]
    · have h1 := hag.false (hH.params_false tys vars vs ps hE hvs)
      simp only [Question.setProgram] at h1
      simp only [h1.1, h1.2, Bool.not_false, Bool.true_or]

include hH hag in
theorem readsAlike_pi_terminates {env : Env} {f : Value} {ps : List Param}
    (hps : ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps)
    (hE : tcbTys cs ss (erase_params (Intended.resolveP (env_types env) ps)) = true)
    {U : Ty} (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType (erase_params (Intended.resolveP (env_types env) ps)) U) f) :
    O.rhsWith qa (.pi_terminates (.Program fs cs ss is eq ft) env f ps) =
      O.rhsWith qa' (.pi_terminates (.Program fs cs ss is' eq ft) env f ps) :=
  readsAlike_pi_terminates' hH hag hps hE fun vs r hvs => hH.apply qa qa' _ _ f vs r hf hvs

open Classical in
/-- Quantifications over the results of evaluations with the same results read alike. -/
theorem forall_ok_iff {g g' : Int → Result Value} {K K' : Value → Bool}
    (hg : ∀ r, (∃ n, g n = .Ok r) ↔ ∃ n, g' n = .Ok r) (hK : ∀ r n, g n = .Ok r → K r = K' r) :
    (∀ (n : Int) (r : Value), (!(decide (g n = .Ok r)) || K r) = true) ↔
      ∀ (n : Int) (r : Value), (!(decide (g' n = .Ok r)) || K' r) = true := by
  constructor
  · intro H n r
    by_cases ha : g' n = .Ok r
    · obtain ⟨m, hm⟩ := (hg r).2 ⟨n, ha⟩
      have := H m r
      simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
      simp only [ha, decide_true, Bool.not_true, Bool.false_or]
      rwa [← hK r m hm]
    · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
  · intro H n r
    by_cases ha : g n = .Ok r
    · obtain ⟨m, hm⟩ := (hg r).1 ⟨n, ha⟩
      have := H m r
      simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
      simp only [ha, decide_true, Bool.not_true, Bool.false_or]
      rwa [hK r n ha]
    · simp only [ha, decide_false, Bool.not_false, Bool.true_or]

theorem forall_and_const_iff {B B' : Int → Value → Bool} {c c' : Bool} (hc : c = c')
    (hB : (∀ n r, B n r = true) ↔ ∀ n r, B' n r = true) :
    (∀ (n : Int) (r : Value), (B n r && c) = true) ↔ ∀ (n : Int) (r : Value), (B' n r && c') = true := by
  subst hc
  have key : ∀ B : Int → Value → Bool,
      (∀ (n : Int) (r : Value), (B n r && c) = true) ↔ (∀ n r, B n r = true) ∧ c = true :=
    fun B => ⟨fun h => ⟨fun n r => (Bool.and_eq_true _ _ ▸ h n r).1,
      (Bool.and_eq_true _ _ ▸ h 0 (.BoolV true)).2⟩,
      fun ⟨h1, h2⟩ n r => by simp only [h1 n r, h2, Bool.and_self]⟩
  rw [key, key, hB]

open Classical in
/-- Termination of evaluations with the same results but running out of fuel. -/
theorem terminates_iff {g g' : Int → Result Value}
    (hg : ∀ r, r ≠ .OutOfFuel → ((∃ n, g n = r) ↔ ∃ n, g' n = r)) :
    (∃ n, (!(decide (g n = .OutOfFuel))) = true) ↔ ∃ n, (!(decide (g' n = .OutOfFuel))) = true := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (hg _ hn).1 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (hg _ hn).2 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩

section
variable (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
    (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')
  {env : Env}
include hag

theorem holds_ask (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    qa (.holds (.Program fs cs ss is eq ft) env e) = qa' (.holds (.Program fs cs ss is' eq ft) env e) :=
  hag.asks (r := .holds _ env e) ⟨rfl, h⟩

theorem fails_ask (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    qa (.fails (.Program fs cs ss is eq ft) env e) = qa' (.fails (.Program fs cs ss is' eq ft) env e) :=
  hag.asks (r := .fails _ env e) ⟨rfl, h⟩

theorem all_hold_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    all_hold_with O qa (.Program fs cs ss is eq ft) env es =
      all_hold_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [all_hold_with]
  | e :: es, h => by
    simp only [all_hold_with, holds_ask hag (h e (.head _)),
      all_hold_alike fun a ha => h a (.tail _ ha)]

theorem all_fail_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    all_fail_with O qa (.Program fs cs ss is eq ft) env es =
      all_fail_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [all_fail_with]
  | e :: es, h => by
    simp only [all_fail_with, fails_ask hag (h e (.head _)),
      all_fail_alike fun a ha => h a (.tail _ ha)]

theorem some_holds_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    some_holds_with O qa (.Program fs cs ss is eq ft) env es =
      some_holds_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [some_holds_with]
  | e :: es, h => by
    simp only [some_holds_with, holds_ask hag (h e (.head _)), fails_ask hag (h e (.head _)),
      some_holds_alike fun a ha => h a (.tail _ ha)]

theorem some_fails_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    some_fails_with O qa (.Program fs cs ss is eq ft) env es =
      some_fails_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [some_fails_with]
  | e :: es, h => by
    simp only [some_fails_with, holds_ask hag (h e (.head _)), fails_ask hag (h e (.head _)),
      some_fails_alike fun a ha => h a (.tail _ ha)]

end

include hH hag in
/-- The definitions of the truth and the falsity of a proposition of the class read agreeing answers
alike. -/
theorem readsAlike_prop {env : Env} {t : Expr}
    (h : PropC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env t) :
    O.rhsWith qa (.prop_holds (.Program fs cs ss is eq ft) env t) =
        O.rhsWith qa' (.prop_holds (.Program fs cs ss is' eq ft) env t) ∧
      O.rhsWith qa (.prop_fails (.Program fs cs ss is eq ft) env t) =
        O.rhsWith qa' (.prop_fails (.Program fs cs ss is' eq ft) env t) := by
  cases h with
  | and_ h => simp only [Oracle.rhsWith]; exact ⟨all_hold_alike hag h, some_fails_alike hag h⟩
  | or_ h => simp only [Oracle.rhsWith]; exact ⟨some_holds_alike hag h, all_fail_alike hag h⟩
  | implies hl hr =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hl, holds_ask hag hr, fails_ask hag hl, fails_ask hag hr]
  | not_ h =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag h, fails_ask hag h]
  | equals hl hr =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hl, holds_ask hag hr, fails_ask hag hl, fails_ask hag hr]
  | if_ hc ha hb =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hc, holds_ask hag ha, holds_ask hag hb, fails_ask hag hc,
      fails_ask hag ha, fails_ask hag hb]
  | @forall_ env ps body hps hT hb =>
    obtain ⟨tys, vars⟩ := env
    simp only [env_types, env_vars, capture] at hps hT hb
    have hpa : ∀ vs, TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs →
        qa (.params_have_types (.Program fs cs ss is eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) =
        qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) :=
      fun vs hvs => hag.asks (r := .params_have_types _ _ vs ps) ⟨rfl, hps, hvs⟩
    have hpf : ∀ vs, ¬TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs →
        qa (.params_have_types (.Program fs cs ss is eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) = false ∧
        qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) = false :=
      fun vs hvs => hag.false (hH.params_false tys _ vs ps hT hvs)
    constructor
    · simp only [Oracle.rhsWith, capture]
      refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
      by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs
      · rw [hpa vs hvs]
        cases qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) with
        | false => simp only [Bool.not_false, Bool.true_or]
        | true =>
          simp only [Bool.not_true, Bool.false_or]
          cases hbs : bind_all (param_ids ps) vs with
          | Stuck => exact Iff.rfl
          | OutOfFuel => exact Iff.rfl
          | Ok bs =>
            dsimp only
            obtain ⟨hev, hres⟩ := hb vs bs hvs hbs
            refine forall_and_const_iff ?_ (forall_ok_iff (fun r => hev qa qa' (.Ok r) (by simp))
              fun r n he => (holdable_alike hag (hres qa n r he)).1)
            cases ft with
            | PartialFunctions =>
              exact decide_eq_decide.mpr (terminates_iff fun r hr => hev qa qa' r hr)
            | TotalFunctions => exact holds_ask hag ⟨hev, hres⟩
      · obtain ⟨h1, h2⟩ := hpf vs hvs
        simp only [h1, h2, Bool.not_false, Bool.true_or]
    · simp only [Oracle.rhsWith, capture]
      refine decide_eq_decide.mpr (exists_congr fun vs => ?_)
      by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs
      · rw [hpa vs hvs]
        cases hbs : bind_all (param_ids ps) vs with
        | Stuck => exact Iff.rfl
        | OutOfFuel => exact Iff.rfl
        | Ok bs =>
          dsimp only
          rw [fails_ask hag (hb vs bs hvs hbs)]
      · obtain ⟨h1, h2⟩ := hpf vs hvs
        simp only [h1, h2, Bool.false_and]

/-! ## Congruence -/

theorem bool_shape {a b a' b' : Bool} {p p' q q' r r' : Prop} {_ : Decidable p} {_ : Decidable p'}
    {_ : Decidable q} {_ : Decidable q'} {_ : Decidable r} {_ : Decidable r'}
    (ha : a = a') (hb : b = b') (hp : p ↔ p') (hq : q ↔ q') (hr : r ↔ r') :
    (!(a && b && decide p) || (decide q || decide r)) =
      (!(a' && b' && decide p') || (decide q' || decide r')) := by
  subst ha hb
  rw [decide_eq_decide.mpr hp, decide_eq_decide.mpr hq, decide_eq_decide.mpr hr]

open Classical in
/-- Two evaluations reach no common result alike, where they have the same results. -/
theorem none_ok_iff {g1 g2 g1' g2' : Int → Result Value}
    (h1 : ∀ x, (∃ n, g1 n = .Ok x) ↔ ∃ n, g1' n = .Ok x)
    (h2 : ∀ x, (∃ n, g2 n = .Ok x) ↔ ∃ n, g2' n = .Ok x) :
    (∀ (n : Int) (x : Value), (!(decide (g1 n = .Ok x)) && !(decide (g2 n = .Ok x))) = true) ↔
      ∀ (n : Int) (x : Value), (!(decide (g1' n = .Ok x)) && !(decide (g2' n = .Ok x))) = true := by
  have key : ∀ g1 g2 : Int → Result Value,
      (∀ (n : Int) (x : Value), (!(decide (g1 n = .Ok x)) && !(decide (g2 n = .Ok x))) = true) ↔
        ∀ x, (¬∃ n, g1 n = .Ok x) ∧ ¬∃ n, g2 n = .Ok x := by
    intro g1 g2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h x => ⟨fun ⟨n, hn⟩ => (h n x).1 hn, fun ⟨n, hn⟩ => (h n x).2 hn⟩,
      fun h n x => ⟨fun hn => (h x).1 ⟨n, hn⟩, fun hn => (h x).2 ⟨n, hn⟩⟩⟩
  rw [key, key]
  simp only [h1, h2]

open Classical in
/-- Two evaluations reach related results at a common fuel alike, where they have the same results
and more fuel keeps them. -/
theorem some_ok_iff {g1 g2 g1' g2' : Int → Result Value} {K K' : Value → Value → Prop}
    (m1 : ∀ n m x, n ≤ m → g1 n = .Ok x → g1 m = .Ok x) (m2 : ∀ n m x, n ≤ m → g2 n = .Ok x → g2 m = .Ok x)
    (m1' : ∀ n m x, n ≤ m → g1' n = .Ok x → g1' m = .Ok x)
    (m2' : ∀ n m x, n ≤ m → g2' n = .Ok x → g2' m = .Ok x)
    (h1 : ∀ x, (∃ n, g1 n = .Ok x) ↔ ∃ n, g1' n = .Ok x)
    (h2 : ∀ x, (∃ n, g2 n = .Ok x) ↔ ∃ n, g2' n = .Ok x)
    (hK : ∀ x y, (∃ n, g1 n = .Ok x) → (∃ n, g2 n = .Ok y) → (K x y ↔ K' x y)) :
    (∃ (n : Int) (x y : Value), ((decide (g1 n = .Ok x) && decide (g2 n = .Ok y)) && decide (K x y)) = true) ↔
      ∃ (n : Int) (x y : Value), ((decide (g1' n = .Ok x) && decide (g2' n = .Ok y)) && decide (K' x y)) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨n, x, y, ⟨e1, e2⟩, k⟩
    obtain ⟨a, ha⟩ := (h1 x).1 ⟨n, e1⟩
    obtain ⟨b, hb⟩ := (h2 y).1 ⟨n, e2⟩
    exact ⟨max a b, x, y, ⟨m1' a _ x (le_max_left _ _) ha, m2' b _ y (le_max_right _ _) hb⟩,
      (hK x y ⟨n, e1⟩ ⟨n, e2⟩).1 k⟩
  · rintro ⟨n, x, y, ⟨e1, e2⟩, k⟩
    obtain ⟨a, ha⟩ := (h1 x).2 ⟨n, e1⟩
    obtain ⟨b, hb⟩ := (h2 y).2 ⟨n, e2⟩
    exact ⟨max a b, x, y, ⟨m1 a _ x (le_max_left _ _) ha, m2 b _ y (le_max_right _ _) hb⟩,
      (hK x y ⟨a, ha⟩ ⟨b, hb⟩).2 k⟩

/-- First-order values are the same in both programs alike, with any answers. -/
theorem sameRW_alike (hO : O.SoundRest) {T : Ty} (hT : FoTy (.Program fs cs ss is eq ft) T) {x y : Value}
    (hx : valTy cs ss T x = true) (hy : valTy cs ss T y = true) (n : Int) :
    sameRW O qa (.Program fs cs ss is eq ft) n x y ↔ sameRW O qa' (.Program fs cs ss is' eq ft) n x y := by
  exact Bool.eq_iff_iff.mp (same_upto_eqFree hO
    (eqFree_of_fo (P := .Program fs cs ss is eq ft) hT hx) (eqFree_of_fo (P := .Program fs cs ss is eq ft) hT hy))

/-- Values of first-order types, or bags of first-order elements, of type-checked closures, are the
same in both programs alike, with any answers. -/
theorem sameRW_alike_cg (hO : O.SoundRest) {T : Ty} (hT : cgTy ss (foSorts cs ss) T = true) {x y : Value}
    (hx : TCVA A (.Program fs cs ss is eq ft) T x) (hy : TCVA A (.Program fs cs ss is eq ft) T y) (n : Int) :
    sameRW O qa (.Program fs cs ss is eq ft) n x y ↔ sameRW O qa' (.Program fs cs ss is' eq ft) n x y := by
  cases T with
  | BagType E =>
    simp only [cgTy] at hT
    cases hx with
    | base h => simp [baseV] at h
    | @bag _ t xs hxs _ _ =>
      cases hy with
      | base h => simp [baseV] at h
      | @bag _ t' ys hys _ _ =>
        have hE := fun z (hz : TCVA A (.Program fs cs ss is eq ft) E z) =>
          eqFree_of_fo (P := .Program fs cs ss is eq ft) hT (tcv_valTy hz)
        exact Bool.eq_iff_iff.mp (same_upto_eqFree hO
          (eqFreeBag_elems fun z hz => hE z (tcvba_elems hxs z hz))
          (eqFreeBag_elems fun z hz => hE z (tcvba_elems hys z hz)))
  | _ => exact sameRW_alike hO (by simp only [cgTy] at hT; exact hT) (tcv_valTy hx) (tcv_valTy hy) n

theorem forall2_alike (hO : O.SoundRest) (n : Int) : ∀ {Ts : List Ty} {vs ws : List Value},
    cgTys ss (foSorts cs ss) Ts = true → TCVLA A (.Program fs cs ss is eq ft) Ts vs →
    TCVLA A (.Program fs cs ss is eq ft) Ts ws →
    (List.Forall₂ (sameRW O qa (.Program fs cs ss is eq ft) n) vs ws ↔
      List.Forall₂ (sameRW O qa' (.Program fs cs ss is' eq ft) n) vs ws)
  | [], _, _, _, .nil, .nil => iff_of_true .nil .nil
  | _ :: _, _, _, hT, .cons hx hxs, .cons hy hys => by
    simp only [cgTys, Bool.and_eq_true] at hT
    rw [List.forall₂_cons, List.forall₂_cons,
      sameRW_alike_cg hO hT.1 hx hy n, forall2_alike hO n hT.2 hxs hys]

include hH hag in
/-- The definition of the congruence of a closure reads agreeing answers alike, of two closures
with the same parameter types and the same results at the arguments of these types. -/
theorem readsAlike_congruent' {ps ps' : List Param} {b b' : Expr} {cenv cenv' : Env} {U : Ty}
    (hE : cgTys ss (foSorts cs ss) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) = true)
    (hU : foTy ss (foSorts cs ss) U = true)
    (hTs : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))))
    (hEt : tcbTys cs ss (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) = true)
    (hps : erase_all (Intended.resolveA (env_types cenv') (param_types ps')) =
      erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
    (hap : ∀ vs r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) vs →
      ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n (.ClosureV ps b cenv) vs = .Ok r) ↔
        ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n (.ClosureV ps' b' cenv') vs = .Ok r))
    (hapt : ∀ vs n r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) vs →
      apply_with O qa (.Program fs cs ss is eq ft) true n (.ClosureV ps b cenv) vs = .Ok r →
      TCVA A (.Program fs cs ss is eq ft) U r) :
    O.rhsWith qa (.congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv)) =
      O.rhsWith qa' (.congruent (.Program fs cs ss is' eq ft) (.ClosureV ps' b' cenv')) := by
  have hO := hH.sound
  simp only [Oracle.rhsWith]
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, hps]
  refine decide_eq_decide.mpr (forall_congr' fun vs => forall_congr' fun ws => ?_)
  have hasT : ∀ zs, TCVLA A (.Program fs cs ss is eq ft)
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) zs →
      qa (.have_types (.Program fs cs ss is eq ft) (.Env [] []) zs
        (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))) =
      qa' (.have_types (.Program fs cs ss is' eq ft) (.Env [] []) zs
        (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))) := fun zs hz =>
    hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env [] []) zs _)
      ⟨rfl, hTs, by simpa only [env_types, QEquiv.resolveA_nil, erase_all_erase_all] using hz⟩
  have hasF : ∀ zs, ¬TCVLA A (.Program fs cs ss is eq ft)
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) zs →
      qa (.have_types (.Program fs cs ss is eq ft) (.Env [] []) zs
        (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))) = false ∧
      qa' (.have_types (.Program fs cs ss is' eq ft) (.Env [] []) zs
        (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))) = false := fun zs hz => by
    have := hag.false (hH.types_false [] [] zs (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
      (by simpa only [pSs, pCs, QEquiv.resolveA_nil, erase_all_erase_all] using hEt)
      (by simpa only [QEquiv.resolveA_nil, erase_all_erase_all] using hz))
    simp only [Question.setProgram] at this
    exact this
  by_cases hv : TCVLA A (.Program fs cs ss is eq ft)
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) vs
  · by_cases hw : TCVLA A (.Program fs cs ss is eq ft)
        (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) ws
    · have ap := fun zs (hz : TCVLA A (.Program fs cs ss is eq ft)
          (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) zs) x => hap zs x hz
      have mono := fun (qa : Question → Bool) (Q : Program) (f : Value) zs n m x (hnm : n ≤ m)
          (hx : apply_with O qa Q true n f zs = .Ok x) =>
        (Inox.BridgeWith.apply_mono_all (qa := qa) (P := Q) (g := true) hO hnm f zs).ok hx
      refine Iff.of_eq (congrArg (· = true) (bool_shape (hasT vs hv) (hasT ws hw)
        (forall_congr' fun n => ?_) (none_ok_iff (ap vs hv) (ap ws hw))
        (some_ok_iff (mono _ _ _ vs) (mono _ _ _ ws) (mono _ _ _ vs) (mono _ _ _ ws) (ap vs hv) (ap ws hw)
          fun x y ⟨n, hx⟩ ⟨m, hy⟩ => forall_congr' fun d => ?_)))
      · rw [all_same_iffW, all_same_iffW]
        exact forall2_alike hO.toSoundRest n hE hv hw
      · exact sameRW_alike hO.toSoundRest hU
          (tcv_valTy (hapt vs n x hv hx))
          (tcv_valTy (hapt ws m y hw hy)) d
    · obtain ⟨h1, h2⟩ := hasF ws hw
      simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_or]
  · obtain ⟨h1, h2⟩ := hasF vs hv
    simp only [h1, h2, Bool.false_and, Bool.not_false, Bool.true_or]

include hH hag in
/-- The definition of the congruence of a closure of the class reads agreeing answers alike. -/
theorem readsAlike_congruent {f : Value}
    (h : Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
      (.congruent (.Program fs cs ss is eq ft) f)) :
    O.rhsWith qa (.congruent (.Program fs cs ss is eq ft) f) =
      O.rhsWith qa' (.congruent (.Program fs cs ss is' eq ft) f) := by
  obtain ⟨-, ps, b, cenv, U, rfl, ⟨hE, hU⟩, hTs, hEt, hf⟩ := h
  exact readsAlike_congruent' hH hag hE hU hTs hEt rfl
    (fun vs r hvs => hH.apply qa qa' _ _ _ vs r hf hvs) (fun vs n r hvs hn => hH.apply_typed qa _ _ _ vs n r hf hvs hn)

include hag in
/-- The definition of the typing of the entries of a bag of the class reads agreeing answers
alike. -/
theorem readsAlike_bag_has_type {env : Env} {u : Ty}
    (hu : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env u) :
    ∀ {xs : List BagEntry}, TCVBA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) u)) xs →
      O.rhsWith qa (.bag_has_type (.Program fs cs ss is eq ft) env xs u) =
        O.rhsWith qa' (.bag_has_type (.Program fs cs ss is' eq ft) env xs u)
  | [], _ => by simp only [Oracle.rhsWith]
  | .BagEntry x k :: xs, .cons hx hxs => by
    simp only [Oracle.rhsWith]
    rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env x u) ⟨rfl, hu, hx⟩,
      hag.asks (r := .bag_has_type (.Program fs cs ss is eq ft) env xs u) ⟨rfl, hu, hxs⟩]
    rfl

/-! ## The class -/

include hH in
/-- **The definitions of the questions of the class read agreeing answers alike.** -/
theorem asks_readsAlike :
    ReadsAlike O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A))
      (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A) := by
  intro q hq qa qa' _ _ hag
  cases q with
  | has_type Q env v t =>
    obtain ⟨rfl, ht, hv⟩ := hq
    exact readsAlike_has_type hH hag _ env v t (Nat.lt_succ_self _) ht hv
  | have_types Q env vs ts =>
    obtain ⟨rfl, h1, h2⟩ := hq
    exact readsAlike_have_types hag h1 h2
  | params_have_types Q env vs ps =>
    obtain ⟨rfl, h1, h2⟩ := hq
    exact readsAlike_params_have_types hag h1 h2
  | holds Q env e =>
    obtain ⟨rfl, h⟩ := hq
    exact readsAlike_holds hag h
  | fails Q env e =>
    obtain ⟨rfl, h⟩ := hq
    exact readsAlike_fails hag h
  | prop_holds Q env t =>
    obtain ⟨rfl, h⟩ := hq
    exact (readsAlike_prop hH hag h).1
  | prop_fails Q env t =>
    obtain ⟨rfl, h⟩ := hq
    exact (readsAlike_prop hH hag h).2
  | invariant_holds Q f args tenv v =>
    obtain ⟨rfl, h⟩ := hq
    exact readsAlike_invariant_holds h
  | function_has_type Q env f ts t =>
    obtain ⟨rfl, h1, h2⟩ := hq
    exact readsAlike_function_has_type hH hag h1 h2
  | function_terminates Q env f ts =>
    obtain ⟨rfl, h1, h2, U, h3⟩ := hq
    exact readsAlike_function_terminates hH hag h1 h2 h3
  | congruent Q f =>
    have h0 := hq.1
    subst h0
    exact readsAlike_congruent hH hag hq
  | bag_has_type Q env xs u =>
    obtain ⟨rfl, hu, hx⟩ := hq
    exact readsAlike_bag_has_type hag hu hx
  | pi_has_type Q env f ps t =>
    obtain ⟨rfl, h1, h2⟩ := hq
    exact readsAlike_pi_has_type hH hag h1 h2
  | pi_terminates Q env f ps =>
    obtain ⟨rfl, h1, h2, U, h3⟩ := hq
    exact readsAlike_pi_terminates hH hag h1 h2 h3
  | sigma_has_type | all_have_type | map_has_type
  | assumption_holds | assumption_fails | ext_equal => exact (hq : False).elim

include hH in
/-- **Determined answers agree across interpretations.** Of two programs with the same functions,
constructors, sorts, equality and totality, which differ only in the interpretations of their
uninterpreted functions, a question of the class (`Asks`, up to the equivalence of questions) that
is determined in the first is determined, with the same answer, of the second. -/
theorem Oracle.DetC.interps (hTW : O.Answered) {q : Question} {β : Bool} (h : O.DetC QEquiv.SQ q β)
    (hq : SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A) q) :
    O.DetC QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft) q) β :=
  Oracle.DetC.transfer QEquiv.sq_equivalence hTW.rhs_sq (fun _ _ => sq_setProgram _)
    (fun _ _ h hr => SClosure.closed QEquiv.sq_equivalence h hr)
    ((asks_readsAlike hH).closure hTW.rhs_sq (fun _ _ => sq_setProgram _)) h hq

end

end Inox.Joined
