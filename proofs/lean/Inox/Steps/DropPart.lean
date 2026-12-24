/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Quant
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Steps that drop some parameters of a quantifier

Inox's simplifier drops the parameters of a quantifier that its body doesn't read and whose types
have values, as the rule `drop-variables` or `unused`: `Drop.dropCheck` takes the steps that drop
them all, and `dropSome` those that keep some, one parameter at a time (`drop1_sound`). The
parameters are of any types, where the types of the parameters after the dropped one don't read it,
so an instance of the result is one of the source where the dropped parameter has any value of its
type where the parameters before it have their values, and the body has the same value there, as
it doesn't read it: it is of the fragment of `Drop.avoids`, or of any form where the parameter is
not free in it (`Drop.ftruth_off_mid`).

A quantifier of the body `true` is `true` (`trueBody`), whatever its parameters.
-/

namespace Inox.Steps.DropPart

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant

variable {Gs : Graph}

/-- `ps` without its first parameter named `z`: the parameters before it, its type and those
after it. -/
def split1 : List Param → Id → Option (List Param × Ty × List Param)
  | [], _ => none
  | .Param y U :: ps, z =>
    if y = z then some ([], U, ps)
    else (split1 ps z).map fun r => (.Param y U :: r.1, r.2.1, r.2.2)

theorem split1_eq : ∀ {ps : List Param} {z : Id} {pre : List Param} {U : Ty} {post : List Param},
    split1 ps z = some (pre, U, post) → ps = pre ++ .Param z U :: post
  | [], _, _, _, _, h => by simp [split1] at h
  | .Param y U' :: ps, z, pre, U, post, h => by
    unfold split1 at h
    split at h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hy
      rfl
    · cases hs : split1 ps z with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', U'', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [split1_eq hs]
        rfl

/-- Parameters `ps` without those named in `zs`, one at a time, where each dropped parameter has
values and isn't read by `b` or by the types of the parameters after it. -/
def dropNames (b : Expr) : List Id → List Param → Option (List Param)
  | [], ps => some ps
  | z :: zs, ps =>
    match split1 ps z with
    | some (pre, U, post) =>
      if !occurs_free_params z post && inhab [.Param z U] && (avoids [z] b || offX [z] b) then
        dropNames b zs (pre ++ post)
      else none
    | none => none

/-- Drops the parameters of the quantifier `t` that `t'` doesn't have. -/
def dropSome (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall ps' b' =>
    exprEq 1000 b b' &&
      ((dropNames b ((param_ids ps).filter fun y => !(param_ids ps').contains y) ps).any
        fun qs => exprEq 1000 (.Forall qs b) t')
  | _, _ => false

/-- `trueBody`: a quantifier of the body `true` is `true`. -/
def trueBody (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall _ (.BooleanLiteral true) => exprEq 1000 (.BooleanLiteral true) t'
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The quantifier without a parameter that its body doesn't read, of a type with values, and that
the types of the parameters after it don't read. -/
theorem drop1_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {pre post : List Param} {z : Id} {U : Ty} {b : Expr}
    (hz : occurs_free_params z post = false) (hin : inhab [.Param z U] = true)
    (hav : (avoids [z] b || offX [z] b) = true) {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  -- the typing of the parameters after `z` doesn't read it
  have hsqz : ∀ (V : List Binding) (w : Value) (us2 : List Value),
      QEquiv.SQ (.params_have_types P (.Env tys (.Binding z w :: V)) us2 post)
        (.params_have_types P (.Env tys V) us2 post) := fun V w us2 =>
    Inox.Local.sq_pht_agree fun y hy => by
      have hyz : y ≠ z := fun e => by subst e; rw [hz] at hy; cases hy
      simp [lookup_var, hyz]
  -- the instances, where `b` doesn't read `z`
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hz : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hz
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
        lookup_var (append_env B1 (append_env B2 vars)) y := by
      intro y hy
      have hyz : y ≠ z := by simpa using hy
      exact lookup_append_skip y z w _ hyz B1
    rcases Bool.or_eq_true_iff.mp hav with hav | hav
    · rw [ftruth_avoids hag hav] at hi
      exact hi
    · have hz : occurs_free z b = false := by simpa [offX] using hav
      simp only [append_env] at hi
      rw [ftruth_off_mid hz] at hi
      exact hi
  have hinstF : ∀ us1 w us2 m, us1.length = pre.length → us2.length = post.length →
      finstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        finstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b ∧
      ∃ bs, bind_all (param_ids (pre ++ post)) (us1 ++ us2) = .Ok bs := by
    intro us1 w us2 m hl1 hl2
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hz : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hz
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    refine ⟨?_, _, hs2⟩
    simp only [finstanceA, hs1, hs2]
    rw [append_env_append, append_env_append]
    have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
        lookup_var (append_env B1 (append_env B2 vars)) y := by
      intro y hy
      have hyz : y ≠ z := by simpa using hy
      exact lookup_append_skip y z w _ hyz B1
    rcases Bool.or_eq_true_iff.mp hav with hav | hav
    · exact feval_avoids hag _ hav
    · have hz : occurs_free z b = false := by simpa [offX] using hav
      simp only [append_env]
      exact feval_off_mid hz _ _ _ _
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
    -- a value of the type of `z` where the parameters before it have their values
    obtain ⟨ws, hws⟩ := inhab_vals (P := P) hO [.Param z U] hin
      (.Env tys (bindSeq vars pre (us.take pre.length)))
    have hlw := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlw
    rw [pht_cons_true_iff hO hTW] at hws
    have hsrc : Open O P (.Env tys vars) (us.take pre.length ++ w :: us.drop pre.length)
        (pre ++ .Param z U :: post) := by
      intro hf
      rcases pht_false_split hTW hl1 hf with hf | hf
      · exact hus (pht_false_left hO hTW hl1 hf)
      · rcases (pht_cons_false_iff hTW).1 hf with hf | hf
        · exact hTW.not_false (q := .has_type _ _ _ _) hws.1 (by simp [Question.IsExt]) hf
        · exact hus (pht_false_mid hTW hl1 (hf.inv hTW.rhs_sq (hsqz _ w _)))
    obtain ⟨m, hm⟩ := hall _ ((openVals_iff hTW).2 hsrc)
      fun hp _ ⟨k, hk⟩ => hns hp (hinstF _ w _ k hl1 hl2).2 ⟨k, (hinstF _ w _ k hl1 hl2).1 ▸ hk⟩
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

theorem dropNames_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {b : Expr} : ∀ (zs : List Id) (ps qs : List Param),
    dropNames b zs ps = some qs → ∀ (fuel : Int) (env : Env) (r : Bool),
      ftruth Gs O P fuel env (.Forall ps b) = .Ok r →
        ∃ m, ftruth Gs O P m env (.Forall qs b) = .Ok r
  | [], ps, qs, h, fuel, _, _, ht => by
    simp only [dropNames, Option.some.injEq] at h
    subst h
    exact ⟨fuel, ht⟩
  | z :: zs, ps, qs, h, fuel, env, r, ht => by
    unfold dropNames at h
    split at h
    · next pre U post hsp =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hs, hin⟩, hav⟩ := hc
        have he := split1_eq hsp
        rw [he] at ht
        obtain ⟨m, hm⟩ := drop1_sound hO hTW (by simpa using hs) hin hav ht
        exact dropNames_sound hO hTW zs _ qs h m env r hm
      · cases h
    · cases h

end

theorem dropSome_sound {O : Oracle} {P : Program} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {Fs : List Fact}
    {t t' : Expr} (h : dropSome Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropSome at h
  split at h
  · next ps b ps' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hd⟩ := h
    obtain ⟨qs, hqs, he⟩ := any_some hd
    obtain ⟨m, hm⟩ := dropNames_sound hO hTW _ ps qs hqs fuel env r ht
    exact ⟨m, by rw [← exprEq_eq _ _ _ he]; exact hm⟩
  · cases h

theorem trueBody_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : trueBody Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold trueBody at h
  split at h
  · next ps =>
    rw [← exprEq_eq _ _ _ h]
    rw [Inox.FMono.ftruth_forall] at ht
    rcases Inox.FLocal.asmC_inv hO ht with ⟨rfl, vs, _, _, m, hm⟩ | ⟨rfl, _⟩
    · cases env with
      | Env tys vars =>
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        simp only [ftinstanceA, hb] at hm
        have h1 : ftruth Gs O P m (.Env tys (append_env bs vars)) (.BooleanLiteral true) =
            .Ok true := Inox.FMono.ftruth_of_bool (by simp [fevalA])
        rw [h1] at hm
        cases hm
      | Stuck => simp [ftinstanceA, hb] at hm
      | OutOfFuel => simp [ftinstanceA, hb] at hm
    · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases h

end Inox.Steps.DropPart
