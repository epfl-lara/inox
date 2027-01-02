/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.InhabProg
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the quantifier steps, over any test of the types that have values

`InhabProg` checks the steps `drop-variables`, `unused` and `prenex` with the test `inhabTyP` of
the types that have values. The checks here (`dropCheckG`, `dropSomeG`, `prenexAndG`,
`prenexBareAndG`, `truthCheckG`) are the same over any test `ih`, and they are sound in the
environments of the types `tys` where each list of parameters whose types pass `ih` has values
(`IhVals`). So a test that knows more types only needs this of them: `Inox.Joined.StepInhab` gives
it of the types of `Inox.Joined.inhabited`, whose functions are constant closures that the oracle
admits.
-/

namespace Inox.Steps.InhabGen

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.DropPart
open Inox.Merged Inox.Steps.Quant Inox.Steps.Prenex Inox.Steps.RenameLam Inox.Steps.InhabProg

variable {Gs : Graph}

/-- The types of the parameters pass the test. -/
def ihPs (ih : Ty → Bool) (ps : List Param) : Bool := ps.all fun | .Param _ T => ih T

/-- Where the environment binds the types `tys`, parameters whose types pass the test have values. -/
def IhVals (O : Oracle) (P : Program) (tys : List TypeBinding) (ih : Ty → Bool) : Prop :=
  ∀ ps, ihPs ih ps = true → ∀ E, env_types E = tys → ∃ vs, O.params_have_types P E vs ps = true

section
variable {O : Oracle} {P : Program} {ts : List TypeBinding}


/-- Program-aware `drop-variables` / `unused`: drops all `inhabP` parameters when `b` avoids or
does not contain them free. -/
def dropCheckG (ih : Ty → Bool)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b => exprEq 1000 b t' && (avoids (param_ids ps) b || offX (param_ids ps) b) &&
    ihPs ih ps
  | _ => false

theorem dropCheckG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) (hpf : partialFns P = false) (hTW : O.Answered)
    {Fs : List Fact} {t t' : Expr} (h : dropCheckG ih Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = ts →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ henv ht
  unfold dropCheckG at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hb]
    rw [Inox.FMono.ftruth_forall] at ht
    have key : ∀ vs m, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps
        = true → ftinstance Gs O P m env ps vs b = ftruth Gs O P m env b := by
      intro vs m hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      cases env with
      | Env tys vars =>
      simp only [ftinstanceA, hbs]
      rcases Bool.or_eq_true_iff.mp hav with hav | hav
      · exact ftruth_avoids (fun x hx => lookup_append_out bs vars x
          (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) hav
      · exact ftruth_off hav bs vars (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx) m
    cases r with
    | false =>
      obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
      exact ⟨m, (key vs m hvs) ▸ hm⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 ht
      obtain ⟨vs, hvs⟩ := hV ps hin env henv
      have hvs : O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true :=
        (pht_capture hO hTW).trans hvs
      obtain ⟨m, hm⟩ := hall vs fun _ => hvs
      exact ⟨m, (key vs m hvs) ▸ hm⟩
  · cases h

/-- Program-aware single-parameter drop using `inhabTyP`, allowing either `b` not to read `z` or
`z` to be shadowed by an earlier parameter in `pre`. -/
theorem drop1G_ext_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) (hTW : O.Answered)
    {pre post : List Param} {z : Id} {U : Ty} {b : Expr}
    (hz : occurs_free_params z post = false) (hin : ih U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true)
    {fuel : Int} {env : Env} {r : Bool} (henv : env_types env = ts)
    (ht : ftruth Gs O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  have hsqz : ∀ (V : List Binding) (w : Value) (us2 : List Value),
      QEquiv.SQ (.params_have_types P (.Env tys (.Binding z w :: V)) us2 post)
        (.params_have_types P (.Env tys V) us2 post) := fun V w us2 =>
    Inox.Local.sq_pht_agree fun y hy => by
      have hyz : y ≠ z := fun e => by subst e; rw [hz] at hy; cases hy
      simp [lookup_var, hyz]
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        simp only [append_env] at hi
        rw [ftruth_shadow_mid B1 _ w m hzm] at hi
        exact hi
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        rw [ftruth_avoids hag havb] at hi
        exact hi
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env] at hi
      rw [ftruth_off_mid hz0] at hi
      exact hi
  have hinstF : ∀ us1 w us2 m, us1.length = pre.length → us2.length = post.length →
      finstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        finstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b ∧
      ∃ bs, bind_all (param_ids (pre ++ post)) (us1 ++ us2) = .Ok bs := by
    intro us1 w us2 m hl1 hl2
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    refine ⟨?_, _, hs2⟩
    simp only [finstanceA, hs1, hs2]
    rw [append_env_append, append_env_append]
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        exact feval_shadow_mid B1 _ w m hzm
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        exact feval_avoids hag _ havb
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env]
      exact feval_off_mid hz0 _ _ _ _
  rcases hcase with ⟨rfl, us, -, hus, m, hm⟩ | ⟨rfl, hall⟩
  · rw [pht_capture hO hTW] at hus
    have hl := params_length hO hus
    simp only [List.length_append, List.length_cons] at hl
    rw [← List.take_append_drop pre.length us] at hus hm
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    cases hd : us.drop pre.length with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this; omega
    | cons w us2 =>
      rw [hd] at hus hm
      have hl2 : us2.length = post.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this; omega
      obtain ⟨h1, h2⟩ := pht_true_split hO hTW hl1 hus
      rw [pht_cons_true_iff hO hTW] at h2
      have hall := pht_true_mid hO hTW h1 ((answer_sq hTW (hsqz _ w us2)).symm.trans h2.2)
      rw [← pht_capture hO hTW] at hall
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨_, hTW.wf (q := .params_have_types _ _ _ _) hall,
        hall, m, hinst _ _ _ m false hl1 hl2 hm⟩
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus hns => ?_
    have hl := hTW.length_of_open hus
    have hus := (openVals_iff hTW).1 hus
    simp only [List.length_append] at hl
    rw [← List.take_append_drop pre.length us] at hus hns ⊢
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    have hl2 : (us.drop pre.length).length = post.length := by rw [List.length_drop]; omega
    obtain ⟨ws, hws⟩ := hV [.Param z U] (by simp [ihPs, hin])
      (.Env tys (bindSeq vars pre (us.take pre.length))) henv
    have hlw := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlw
    rw [pht_cons_true_iff hO hTW] at hws
    have hsrc : Open O P (.Env tys vars) (us.take pre.length ++ w :: us.drop pre.length)
        (pre ++ .Param z U :: post) := by
      intro hf
      rcases pht_false_split hTW hl1 hf with hf | hf
      · exact hus (pht_false_left hO hTW hl1 hf)
      · rcases (pht_cons_false_iff hTW).1 hf with hf | hf
        · exact Bool.noConfusion (hTW.detC_functional
            (hTW.true_detC (.has_type _ _ _ _) (by simp [Question.IsExt]) hws.1) hf)
        · exact hus (pht_false_mid hTW hl1 (hf.inv hTW.rhs_sq (hsqz _ w _)))
    obtain ⟨m, hm⟩ := hall _ ((openVals_iff hTW).2 hsrc)
      fun hp _ ⟨k, hk⟩ => hns hp (hinstF _ w _ k hl1 hl2).2 ⟨k, (hinstF _ w _ k hl1 hl2).1 ▸ hk⟩
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

/-- Program-aware subsequence drop (`DropPart.dropSubseq` generalized to `inhabTyP`). -/
def dropSubseqG (ih : Ty → Bool)
    (b : Expr) : List Param → List Param → List Param → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | pre, .Param z U :: ps, [] =>
    !occurs_free_params z ps && ih U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
    dropSubseqG ih b pre ps []
  | pre, .Param z U :: ps, .Param y V :: ps' =>
    (!occurs_free_params z ps && ih U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
      dropSubseqG ih b pre ps (.Param y V :: ps')) ||
    (decide (z = y) && Inox.tyBeq U V && dropSubseqG ih b (pre ++ [.Param z U]) ps ps')

theorem dropSubseqG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) (hTW : O.Answered)
    {b : Expr} :
    ∀ (ps ps' pre : List Param), dropSubseqG ih b pre ps ps' = true →
      ∀ (fuel : Int) (env : Env) (r : Bool), env_types env = ts →
        ftruth Gs O P fuel env (.Forall (pre ++ ps) b) = .Ok r →
        ∃ m, ftruth Gs O P m env (.Forall (pre ++ ps') b) = .Ok r
  | [], [], _, _, fuel, _, _, _, ht => ⟨fuel, ht⟩
  | [], _ :: _, _, h, _, _, _, _, _ => by simp [dropSubseqG] at h
  | .Param z U :: ps, [], pre, h, fuel, env, r, henv, ht => by
    simp only [dropSubseqG, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ := h
    obtain ⟨m, hm⟩ := drop1G_ext_sound hO hV hTW hz hin hav henv ht
    exact dropSubseqG_sound hO hV hTW ps [] pre hrest m env r henv hm
  | .Param z U :: ps, .Param y V :: ps', pre, h, fuel, env, r, henv, ht => by
    simp only [dropSubseqG, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ | ⟨⟨rfl, hUV⟩, hrest⟩
    · obtain ⟨m, hm⟩ := drop1G_ext_sound hO hV hTW hz hin (by simpa using hav) henv ht
      exact dropSubseqG_sound hO hV hTW ps (.Param y V :: ps') pre hrest m env r henv hm
    · have hUVeq : U = V := Inox.tyBeq_eq U V hUV
      subst hUVeq
      rw [show pre ++ .Param z U :: ps = (pre ++ [.Param z U]) ++ ps by simp] at ht
      obtain ⟨m, hm⟩ := dropSubseqG_sound hO hV hTW ps ps' (pre ++ [.Param z U]) hrest fuel env r henv ht
      exact ⟨m, by simpa [List.append_assoc] using hm⟩

/-- A quantifier whose body is `false` over `inhabP` parameters (including ADTs) is `false`, even
under partial functions. -/
theorem dropFalseG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) (hTW : O.Answered)
    {ps : List Param} (hin : ihPs ih ps = true)
    {fuel : Int} {env : Env} {r : Bool} (henv : env_types env = ts)
    (ht : ftruth Gs O P fuel env (.Forall ps (.BooleanLiteral false)) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.BooleanLiteral false) = .Ok r := by
  rw [Inox.FMono.ftruth_forall] at ht
  rcases Inox.FLocal.asmC_inv hO ht with ⟨rfl, _, _, _, _, _⟩ | ⟨rfl, hall⟩
  · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases env with
    | Env tys vars =>
    obtain ⟨vs, hvs⟩ := hV ps hin (.Env tys vars) henv
    have hopen : Open O P (.Env tys vars) vs ps := fun hf =>
      Bool.noConfusion (hTW.detC_functional
        (hTW.true_detC (.params_have_types _ _ _ _) (by simp [Question.IsExt]) hvs) hf)
    obtain ⟨m, hm⟩ := hall vs ((openVals_iff hTW).2 hopen) fun _ _ ⟨k, hk⟩ => by
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      simp [finstanceA, hbs, fevalA] at hk
    obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
      (by rw [param_ids_length]; exact params_length hO hvs)
    simp only [ftinstanceA, hbs] at hm
    have h0 : ftruth Gs O P m (.Env tys (append_env bs vars)) (.BooleanLiteral false) =
        .Ok false := Inox.FMono.ftruth_of_bool (by simp [fevalA])
    rw [h0] at hm
    cases hm

/-- Program-aware `dropSome`: accepts dropping any `inhabP` parameters (including ADTs) via
`dropSubseqG` or `Forall ps false → false` over `inhabP` parameters. -/
def dropSomeG (ih : Ty → Bool)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall ps' b' => exprEq 1000 b b' && dropSubseqG ih b [] ps ps'
  | .Forall ps (.BooleanLiteral false), .BooleanLiteral false => ihPs ih ps
  | _, _ => false

theorem dropSomeG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) (hTW : O.Answered)
    {Fs : List Fact} {t t' : Expr} (h : dropSomeG ih Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = ts →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ henv ht
  unfold dropSomeG at h
  split at h
  · next ps b ps' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hbe, hs⟩ := h
    obtain ⟨m, hm⟩ := dropSubseqG_sound hO hV hTW ps ps' [] hs fuel env r henv ht
    exact ⟨m, by rw [← exprEq_eq _ _ _ hbe]; exact hm⟩
  · next ps => exact dropFalseG_sound hO hV hTW h henv ht
  · cases h

/-! ## Program-aware `prenex` for conjunctions (including ADTs) -/

/-- The first quantifier among `es` whose parameter types satisfy `ihPs ih`, with the
operands before and after it. -/
def splitInhabForallG (ih : Ty → Bool) :
    List Expr → Option (List Expr × List Param × Expr × List Expr)
  | [] => none
  | e :: es =>
    match e with
    | .Forall zs b =>
      if ihPs ih zs then some ([], zs, b, es)
      else (splitInhabForallG ih es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)
    | _ => (splitInhabForallG ih es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)

theorem splitInhabForallG_eq {ih : Ty → Bool} :
    ∀ {es pre : List Expr} {zs : List Param} {b : Expr} {post : List Expr},
    splitInhabForallG ih es = some (pre, zs, b, post) →
      es = pre ++ .Forall zs b :: post ∧ ihPs ih zs = true
  | [], _, _, _, _, h => by simp [splitInhabForallG] at h
  | e :: es, pre, zs, b, post, h => by
    unfold splitInhabForallG at h
    split at h
    · split at h
      · next hin =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hin⟩
      · cases hs : splitInhabForallG ih es with
        | none => simp [hs] at h
        | some r =>
          obtain ⟨pre', zs', b', post'⟩ := r
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨heq, hin⟩ := splitInhabForallG_eq hs
          exact ⟨by rw [heq]; rfl, hin⟩
    · cases hs : splitInhabForallG ih es with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', zs', b', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨heq, hin⟩ := splitInhabForallG_eq hs
        exact ⟨by rw [heq]; rfl, hin⟩

/-- Program-aware generalization of `Prenex.and_lift` using `inhabP`. -/
theorem and_liftG {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih)
    (hpf : partialFns P = false) (hTW : O.Answered)
    {pre post : List Expr} {zs : List Param} {ys : List Id}
    {b b' : Expr} (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true)
    (hin : ihPs ih zs = true) (hpp : ∀ a ∈ pre ++ post, tav ys a = true) :
    (∀ m E, env_types E = ts → ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok true → ∀ ws,
      Open O P E ws (rn zs ys) →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok true) ∧
    (∀ m E, env_types E = ts → ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok false) := by
  have hly := renStep_len hn
  constructor
  · intro m E _ h ws hws
    have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
    have hl := open_length hTW hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    rw [ftruthA] at h
    have hq := allA_true_mem h (.Forall zs b) (by simp)
    have hq' := hq
    rw [Inox.FMono.ftruth_forall] at hq'
    obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
      ((open_iff hTW).2 hws0)
    have hb' := inst_renStep hO hTW hn hl hm1
    rw [hE] at hb'
    refine ⟨max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        rw [hq] at hc
        cases hc
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h
  · intro m E hE h
    rw [ftruthA] at h
    have key : ∃ ws, O.params_have_types P E ws zs = true ∧ ∃ m1, ∀ c,
        ftruth noGraph O P m E (.Forall zs b) = .Ok c →
          ftinstance noGraph O P m1 E zs ws b = .Ok c := by
      cases hq : ftruth noGraph O P m E (.Forall zs b) with
      | Ok d =>
        have hq' := hq
        rw [Inox.FMono.ftruth_forall] at hq'
        cases d with
        | true =>
          obtain ⟨ws, hws⟩ := hV zs hin E hE
          obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
            (fun _ => (pht_capture hO hTW).trans hws)
          exact ⟨ws, hws, m1, fun c hc => by cases hc; exact hm1⟩
        | false =>
          obtain ⟨ws, -, hws, m1, hm1⟩ := (Inox.FLocal.asmC_false_iff hO).1 hq'
          exact ⟨ws, (pht_capture hO hTW).symm.trans hws, m1, fun c hc => by cases hc; exact hm1⟩
      | Stuck =>
        obtain ⟨ws, hws⟩ := hV zs hin E hE
        exact ⟨ws, hws, 0, fun _ hc => by cases hc⟩
      | OutOfFuel =>
        obtain ⟨ws, hws⟩ := hV zs hin E hE
        exact ⟨ws, hws, 0, fun _ hc => by cases hc⟩
    obtain ⟨ws, hws0, m1, hrel⟩ := key
    have hl := params_length hO hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    refine ⟨ws, by rw [(pht_rnT hO hTW hrt hly E ws).1]; exact hws0, max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        have hb' := inst_renStep hO hTW hn hl (hrel c hc)
        rw [hE] at hb'
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h

/-- Program-aware single-step lift of an `inhabP` quantifier out of a conjunction under an outer
quantifier `Forall ps`. -/
def prenexAndG (ih : Ty → Bool)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps (.PropAnd es), .Forall ps' (.PropAnd es') =>
    match splitInhabForallG ih es with
    | some (pre, zs, b, post) =>
      let ys := (param_ids ps').drop ps.length |>.take zs.length
      match substBody zs ys b with
      | some b' =>
        liftOK_check ps zs ys b b' &&
        (pre ++ post).all (tav ys) &&
        exprEq 1000 (.Forall (ps ++ rn zs ys) (.PropAnd (pre ++ b' :: post)))
          (.Forall ps' (.PropAnd es'))
      | none => false
    | none => false
  | _, _ => false
where
  liftOK_check (ps zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
    match ps with
    | [] => false
    | .Param x T :: xr => liftOK x T xr zs ys b b'

theorem prenexAndG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih)
    (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact} {t t' : Expr}
    (h : prenexAndG ih Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = ts →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ henv ht
  unfold prenexAndG at h
  split at h
  · next ps es ps' es' =>
    cases hsp : splitInhabForallG ih es with
    | none => simp [hsp] at h
    | some sp =>
      obtain ⟨pre, zs, b, post⟩ := sp
      simp only [hsp] at h
      set ys := ((param_ids ps').drop ps.length).take zs.length
      cases hsb : substBody zs ys b with
      | none => simp [hsb] at h
      | some b' =>
        simp only [hsb, Bool.and_eq_true] at h
        obtain ⟨⟨hok, hpp⟩, he⟩ := h
        obtain ⟨hes, hin⟩ := splitInhabForallG_eq hsp
        cases ps with
        | nil => simp [prenexAndG.liftOK_check] at hok
        | cons p xr =>
          cases p with
          | Param x T =>
            obtain ⟨hs, hrt, hdis, hren⟩ := liftOK_spec hok
            have hly := renStep_len hren
            have hdis' : ∀ y ∈ param_ids (.Param x T :: xr), y ∉ param_ids (rn zs ys) := by
              rwa [rn_ids zs ys hly]
            have hlift := and_liftG hO hV hpf hTW hren hrt hin (List.all_eq_true.mp hpp)
            rw [hes] at ht
            rw [← exprEq_eq _ _ _ he]
            exact qextQ hO hTW (Q := fun E => env_types E = ts) hs hdis' (envInv _)
              (fun m E hE hm ws hws _ => hlift.1 m E hE hm ws hws)
              (fun _ _ _ _ hS => by simp only [fevalA] at hS; cases hS) hlift.2
              (fun _ _ _ h _ => by subst h; simpa [env_types] using henv) ht
  · cases h

/-- Program-aware single-step lift of a non-empty `inhabP` quantifier out of a bare conjunction
`PropAnd es`. -/
def prenexBareAndG (ih : Ty → Bool)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .PropAnd es, .Forall ps' (.PropAnd es') =>
    match splitInhabForallG ih es with
    | some (pre, zs, b, post) =>
      let ys := (param_ids ps').take zs.length
      match substBody zs ys b with
      | some b' =>
        !zs.isEmpty && rnTys zs ys && renStep zs ys b b' &&
        (pre ++ post).all (tav ys) &&
        exprEq 1000 (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post)))
          (.Forall ps' (.PropAnd es'))
      | none => false
    | none => false
  | _, _ => false

theorem prenexBareAndG_sound {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih)
    (hpf : partialFns P = false) (hTW : O.Answered) {Fs : List Fact} {t t' : Expr}
    (h : prenexBareAndG ih Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = ts →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ henv ht
  unfold prenexBareAndG at h
  split at h
  · next es ps' es' =>
    cases hsp : splitInhabForallG ih es with
    | none => simp [hsp] at h
    | some sp =>
      obtain ⟨pre, zs, b, post⟩ := sp
      simp only [hsp] at h
      set ys := (param_ids ps').take zs.length
      cases hsb : substBody zs ys b with
      | none => simp [hsb] at h
      | some b' =>
        simp only [hsb, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨_, hrt⟩, hren⟩, hpp⟩, he⟩ := h
        obtain ⟨hes, hin⟩ := splitInhabForallG_eq hsp
        have hlift := and_liftG hO hV hpf hTW hren hrt hin (List.all_eq_true.mp hpp)
        rw [hes] at ht
        rw [← exprEq_eq _ _ _ he]
        refine ⟨0, ?_⟩
        rw [Inox.FMono.ftruth_forall]
        cases r with
        | true =>
          exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun ws hws =>
            hlift.1 fuel env henv ht ws ((open_iff hTW).1 hws)
        | false =>
          obtain ⟨ws, hws, m', hm'⟩ := hlift.2 fuel env henv ht
          exact (Inox.FLocal.asmC_false_iff hO).2
            ⟨ws, hTW.wf (q := .params_have_types _ _ _ _) ((pht_capture hO hTW).trans hws),
             (pht_capture hO hTW).trans hws, m', hm'⟩
  · cases h

/-- The steps `drop-variables`, `unused` and `prenex` of `truthCheckP`, over the test `ih` of the
types that have values. -/
def truthCheckG (ih : Ty → Bool) (tot : Bool) (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ((rule == "drop-variables" || rule == "unused") &&
      (dropSomeG ih Fs t t' || (tot && dropCheckG ih Fs t t'))) ||
    (rule == "prenex" && tot && (prenexAndG ih Fs t t' || prenexBareAndG ih Fs t t'))

/-- `truthCheckG` refines where the environment binds the types `ts`. -/
theorem truthCheckG_refines {O : Oracle} {P : Program} {ih : Ty → Bool}
    (hO : O.Sound) (hV : IhVals O P ts ih) {tot : Bool}
    (htot : tot = true → partialFns P = false) (hTW : O.Answered) {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : truthCheckG ih tot rule Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = ts →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  unfold truthCheckG at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨_, h | ⟨ht, h⟩⟩ | ⟨⟨_, ht⟩, h | h⟩
  · exact dropSomeG_sound hO hV hTW h
  · exact dropCheckG_sound hO hV (htot ht) hTW h
  · exact prenexAndG_sound hO hV (htot ht) hTW h
  · exact prenexBareAndG_sound hO hV (htot ht) hTW h

/-- A test that passes more types accepts more steps. -/
theorem ihPs_mono {ih ih' : Ty → Bool} (hm : ∀ T, ih T = true → ih' T = true) :
    ∀ ps, ihPs ih ps = true → ihPs ih' ps = true := by
  intro ps h
  simp only [ihPs, List.all_eq_true] at h ⊢
  intro p hp
  rcases p with ⟨_, T⟩
  exact hm T (h _ hp)

/-! ## Converse acceptance theorems for `InhabGen` -/

private theorem exprEq_self (e : Expr) : exprEq 1000 e e = true := Inox.exprBeq_refl e

theorem dropCheckG_accepts (ih : Ty → Bool) (Fs : List Fact)
    (ps : List Param) (b : Expr)
    (hread : (avoids (param_ids ps) b || offX (param_ids ps) b) = true)
    (hin : ihPs ih ps = true) :
    dropCheckG ih Fs (.Forall ps b) b = true := by
  simp [dropCheckG, exprEq_self, hread, hin]

theorem dropSubseqG_refl (ih : Ty → Bool) (b : Expr) :
    ∀ (ps pre : List Param), dropSubseqG ih b pre ps ps = true
  | [], _ => rfl
  | .Param z U :: ps, pre => by
    simp only [dropSubseqG, decide_true, Inox.tyBeq_refl, Bool.true_and,
      dropSubseqG_refl ih b ps (pre ++ [.Param z U]), Bool.or_true]

theorem dropSubseqG_drop_one (ih : Ty → Bool) (b : Expr) :
    ∀ (pre : List Param) (z : Id) (U : Ty) (post pre0 : List Param),
      occurs_free_params z post = false →
      ih U = true →
      ((param_ids (pre0 ++ pre)).contains z || avoids [z] b || offX [z] b) = true →
      dropSubseqG ih b pre0 (pre ++ .Param z U :: post) (pre ++ post) = true
  | [], z, U, post, pre0, hz, hin, hav => by
    cases post with
    | nil =>
      simp only [List.nil_append, dropSubseqG, hz, Bool.not_false, hin, Bool.true_and]
      simpa using hav
    | cons p ps =>
      cases p with
      | Param y V =>
        rw [List.append_nil] at hav
        change ((!occurs_free_params z (.Param y V :: ps) && ih U &&
            ((param_ids pre0).contains z || avoids [z] b || offX [z] b) &&
            dropSubseqG ih b pre0 (.Param y V :: ps) (.Param y V :: ps)) ||
          (decide (z = y) && Inox.tyBeq U V &&
            dropSubseqG ih b (pre0 ++ [.Param z U]) (.Param y V :: ps) ps)) = true
        rw [hz, Bool.not_false, hin, hav, dropSubseqG_refl]
        simp only [Bool.true_and, Bool.true_or]
  | .Param y V :: pre, z, U, post, pre0, hz, hin, hav => by
    have ih := dropSubseqG_drop_one ih b pre z U post (pre0 ++ [.Param y V]) hz hin
      (by simpa [List.append_assoc] using hav)
    simp only [List.cons_append, dropSubseqG, decide_true, Inox.tyBeq_refl, Bool.true_and, ih,
      Bool.or_true]

theorem dropSomeG_drop_one (ih : Ty → Bool) (Fs : List Fact)
    (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hin : ih U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    dropSomeG ih Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true := by
  simp [dropSomeG, exprEq_self, dropSubseqG_drop_one ih b pre z U post [] hz hin (by simpa using hav)]

theorem dropSomeG_false (ih : Ty → Bool) (Fs : List Fact)
    (ps : List Param) (hin : ihPs ih ps = true) :
    dropSomeG ih Fs (.Forall ps (.BooleanLiteral false)) (.BooleanLiteral false) = true := by
  simp [dropSomeG, hin]


/-- No element of `es` is a quantifier whose parameters satisfy `ihPs ih`. -/
def NoInhabForallG (ih : Ty → Bool) (es : List Expr) : Prop :=
  ∀ e ∈ es, ∀ qs c, e = .Forall qs c → ihPs ih qs = false

theorem splitInhabForallG_cons_skip {ih : Ty → Bool}
    {e : Expr} {es : List Expr} (he : ∀ qs c, e = .Forall qs c → ihPs ih qs = false) :
    splitInhabForallG ih (e :: es) =
      (splitInhabForallG ih es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  conv_lhs => rw [splitInhabForallG.eq_def]
  simp only
  split
  · next qs c => simp [he qs c rfl]
  · rfl

theorem splitInhabForallG_at {ih : Ty → Bool} :
    ∀ {pre : List Expr} (zs : List Param) (b : Expr) (post : List Expr),
      NoInhabForallG ih pre → ihPs ih zs = true →
      splitInhabForallG ih (pre ++ .Forall zs b :: post) = some (pre, zs, b, post)
  | [], zs, b, post, _, hin => by simp [splitInhabForallG, hin]
  | e :: pre, zs, b, post, h, hin => by
    rw [List.cons_append, splitInhabForallG_cons_skip (h e List.mem_cons_self),
      splitInhabForallG_at zs b post (fun e' he' => h e' (List.mem_cons_of_mem _ he')) hin]
    rfl

theorem prenexAndG_accepts {ih : Ty → Bool} (Fs : List Fact)
    (x : Id) (T : Ty) (xr : List Param) (pre post : List Expr) (zs : List Param) (ys : List Id)
    (b b' : Expr) (hpre : NoInhabForallG ih pre) (hin : ihPs ih zs = true)
    (hly : ys.length = zs.length) (hsb : substBody zs ys b = some b')
    (hok : liftOK x T xr zs ys b b' = true)
    (hpp : (pre ++ post).all (tav ys) = true) :
    prenexAndG ih Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  have htake : ((param_ids (.Param x T :: (xr ++ rn zs ys))).drop
      (Param.Param x T :: xr).length).take zs.length = ys := by
    simp only [param_ids, param_ids_append, List.length_cons, rn_ids zs ys hly]
    rw [show xr.length + 1 = (x :: param_ids xr).length by simp [param_ids_length],
      ← List.cons_append, List.drop_left, ← hly, List.take_length]
  simp only [prenexAndG, splitInhabForallG_at zs b post hpre hin, htake, hsb,
    prenexAndG.liftOK_check, hok, hpp, List.cons_append, exprEq_self, Bool.and_self]

theorem prenexBareAndG_accepts {ih : Ty → Bool} (Fs : List Fact)
    (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hne : zs.isEmpty = false) (hpre : NoInhabForallG ih pre) (hin : ihPs ih zs = true)
    (hly : ys.length = zs.length) (hsb : substBody zs ys b = some b')
    (hrt : rnTys zs ys = true) (hren : renStep zs ys b b' = true)
    (hpp : (pre ++ post).all (tav ys) = true) :
    prenexBareAndG ih Fs
      (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
  have htake : (param_ids (rn zs ys)).take zs.length = ys := by
    rw [rn_ids zs ys hly, ← hly, List.take_length]
  simp only [prenexBareAndG, splitInhabForallG_at zs b post hpre hin, htake, hsb,
    hne, Bool.not_false, hrt, hren, hpp, exprEq_self, Bool.and_self]


end

end Inox.Steps.InhabGen
