/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded
import Inox.Local

/-!
# Typing reads only the free variables of a type

A question of the oracle reads its environment only through the free variables of its type, or
of its predicate: the questions it consults are in the same environment, or in that environment
with more bindings in front, at the parts of the type, or in environments that it doesn't take
from its own. So two environments that keep the same bindings for these variables determine the
same answers (`det_swap`): the answer of the question in one environment is determined from the
answers of the questions it consults moved to the other (`det_rel`), as far as the environments
end in the variables `v1` and `v2` that differ.
-/

namespace Inox.Local
open Inox.Semantics

/-- Determination along a relation of questions whose definitions agree: where the definition of
`q'` is that of `q` with the questions it consults moved along `g`, within the relation. -/
theorem det_rel {O : Oracle} (R : Question → Question → Prop)
    (hcomm : ∀ q q', R q q' → ∃ g : Question → Question, (∀ r, R r (g r)) ∧
      ∀ qa, O.rhsWith qa q' = O.rhsWith (qa ∘ g) q)
    {q : Question} {β : Bool} (h : O.Det q β) : ∀ q', R q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', R q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, hE, _, hs⟩ q' hq
  obtain ⟨g, hg, hc⟩ := hcomm q q' hq
  exact Oracle.Det.step fun qa hqa => by
    rw [hc qa]
    exact hs (qa ∘ g) fun r γ e => hqa (g r) γ (hE r γ e (g r) (hg r))

/-! ## Erased types read no variable -/

theorem fv_append_types (z : Id) : ∀ (a b : List Ty),
    occurs_free_types z (append_types a b) = (occurs_free_types z a || occurs_free_types z b)
  | [], _ => by simp [append_types, occurs_free_types]
  | t :: a, b => by
    simp only [append_types, occurs_free_types, fv_append_types z a b, Bool.or_assoc]

mutual
theorem fv_erase (z : Id) : ∀ (t : Ty), occurs_free_type z (erase t) = false
  | .TupleType ts => by simp only [erase, occurs_free_type]; exact fv_erase_all z ts
  | .SetType u => by simp only [erase, occurs_free_type]; exact fv_erase z u
  | .BagType u => by simp only [erase, occurs_free_type]; exact fv_erase z u
  | .MapType u w => by simp only [erase, occurs_free_type, fv_erase z u, fv_erase z w, Bool.or_self]
  | .FunctionType ts u => by
    simp only [erase, occurs_free_type, fv_erase_all z ts, fv_erase z u, Bool.or_self]
  | .ADTType s ts => by simp only [erase, occurs_free_type]; exact fv_erase_all z ts
  | .RefinementType _ u _ => by simp only [erase]; exact fv_erase z u
  | .PiType ps u => by
    simp only [erase, occurs_free_type, fv_erase_params z ps, fv_erase z u, Bool.or_self]
  | .SigmaType ps u => by
    simp only [erase, occurs_free_type, fv_append_types, fv_erase_params z ps, occurs_free_types,
      fv_erase z u, Bool.or_self]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [erase, occurs_free_type]

theorem fv_erase_all (z : Id) : ∀ (ts : List Ty), occurs_free_types z (erase_all ts) = false
  | [] => by simp [erase_all, occurs_free_types]
  | t :: ts => by
    simp only [erase_all, occurs_free_types, fv_erase z t, fv_erase_all z ts, Bool.or_self]

theorem fv_erase_params (z : Id) : ∀ (ps : List Param), occurs_free_types z (erase_params ps) = false
  | [] => by simp [erase_params, occurs_free_types]
  | .Param _ t :: ps => by
    simp only [erase_params, occurs_free_types, fv_erase z t, fv_erase_params z ps, Bool.or_self]
end

/-! ## The environments of questions -/

/-- The variables that the question reads in its environment. -/
def fvQ : Question → Id → Bool
  | .has_type _ _ _ T => fun z => occurs_free_type z T
  | .holds _ _ p => fun z => occurs_free z p
  | .fails _ _ p => fun z => occurs_free z p
  | .prop_holds _ _ p => fun z => occurs_free z p
  | .prop_fails _ _ p => fun z => occurs_free z p
  | .function_has_type _ _ _ Ts U => fun z => occurs_free_type z (.FunctionType Ts U)
  | .pi_has_type _ _ _ ps U => fun z => occurs_free_type z (.PiType ps U)
  | .function_terminates _ _ _ Ts => fun z => occurs_free_types z Ts
  | .pi_terminates _ _ _ ps => fun z => occurs_free_params z ps
  | .sigma_has_type _ _ _ ps U => fun z => occurs_free_type z (.SigmaType ps U)
  | .have_types _ _ _ Ts => fun z => occurs_free_types z Ts
  | .params_have_types _ _ _ ps => fun z => occurs_free_params z ps
  | .all_have_type _ _ _ T => fun z => occurs_free_type z T
  | .bag_has_type _ _ _ T => fun z => occurs_free_type z T
  | .map_has_type _ _ _ T U => fun z => occurs_free_type z T || occurs_free_type z U
  | _ => fun _ => false

/-- The environment of the question. -/
def envQ : Question → Option Env
  | .has_type _ e _ _ | .holds _ e _ | .fails _ e _ | .prop_holds _ e _ | .prop_fails _ e _
  | .function_has_type _ e _ _ _ | .pi_has_type _ e _ _ _ | .function_terminates _ e _ _
  | .pi_terminates _ e _ _ | .sigma_has_type _ e _ _ _ | .have_types _ e _ _
  | .params_have_types _ e _ _ | .all_have_type _ e _ _ | .bag_has_type _ e _ _
  | .map_has_type _ e _ _ _ | .has_shape _ e _ _ | .function_has_shape _ e _ _ _
  | .have_shapes _ e _ _ | .all_have_shape _ e _ _ | .bag_has_shape _ e _ _
  | .map_has_shape _ e _ _ _ => some e
  | _ => none

/-- The question in another environment. -/
def setEnv (q : Question) (e : Env) : Question :=
  match q with
  | .has_type P _ v T => .has_type P e v T
  | .holds P _ p => .holds P e p
  | .fails P _ p => .fails P e p
  | .prop_holds P _ p => .prop_holds P e p
  | .prop_fails P _ p => .prop_fails P e p
  | .function_has_type P _ f Ts U => .function_has_type P e f Ts U
  | .pi_has_type P _ f ps U => .pi_has_type P e f ps U
  | .function_terminates P _ f Ts => .function_terminates P e f Ts
  | .pi_terminates P _ f ps => .pi_terminates P e f ps
  | .sigma_has_type P _ vs ps U => .sigma_has_type P e vs ps U
  | .have_types P _ vs Ts => .have_types P e vs Ts
  | .params_have_types P _ vs ps => .params_have_types P e vs ps
  | .all_have_type P _ vs T => .all_have_type P e vs T
  | .bag_has_type P _ xs T => .bag_has_type P e xs T
  | .map_has_type P _ xs T U => .map_has_type P e xs T U
  | .has_shape P _ v T => .has_shape P e v T
  | .function_has_shape P _ f Ts U => .function_has_shape P e f Ts U
  | .have_shapes P _ vs Ts => .have_shapes P e vs Ts
  | .all_have_shape P _ vs T => .all_have_shape P e vs T
  | .bag_has_shape P _ xs T => .bag_has_shape P e xs T
  | .map_has_shape P _ xs T U => .map_has_shape P e xs T U
  | q => q

/-- The environment with the variables `v2` in place of the variables `v1` that end it. -/
noncomputable def sw (v1 v2 : List Binding) : Env → Env
  | .Env t w => open Classical in
    if w.drop (w.length - v1.length) = v1 then .Env t (w.take (w.length - v1.length) ++ v2)
    else .Env t w

theorem sw_app (v1 v2 : List Binding) (t : List TypeBinding) (l : List Binding) :
    sw v1 v2 (.Env t (l ++ v1)) = .Env t (l ++ v2) := by
  simp [sw]

section
variable (v1 v2 : List Binding)

/-- The question is in an environment that ends in `v1`, which keeps the bindings of the
variables it reads that it would keep with `v2` in place of `v1`. -/
def Good (q : Question) : Prop :=
  ∃ t l, envQ q = some (.Env t (l ++ v1)) ∧
    ∀ z, fvQ q z = true → lookup_var (l ++ v1) z = lookup_var (l ++ v2) z

/-- The question with `v2` in place of `v1`. -/
noncomputable def swQ (q : Question) : Question :=
  match envQ q with
  | some e => setEnv q (sw v1 v2 e)
  | none => q

/-- The question with `v2` in place of `v1`, where that keeps the bindings it reads. -/
noncomputable def gsw (r : Question) : Question :=
  open Classical in if Good v1 v2 r then swQ v1 v2 r else r

end

/-- Questions in environments that keep the same bindings of the variables they read. -/
def Rel (q q' : Question) : Prop := q' = q ∨ ∃ v1 v2, Good v1 v2 q ∧ q' = swQ v1 v2 q

theorem gsw_rel {v1 v2 : List Binding} (r : Question) : Rel r (gsw v1 v2 r) := by
  unfold gsw
  split
  · next h => exact .inr ⟨v1, v2, h, rfl⟩
  · exact .inl rfl

theorem setEnv_of {q : Question} {e : Env} (h : envQ q = some e) : setEnv q e = q := by
  cases q <;> simp_all [envQ, setEnv]

/-- A question that the definition of a question of `Good` consults, in its environment with
bindings `bs` in front, that reads the variables it reads out of `bs`, is of `Good` too. -/
theorem gsw_sub {v1 v2 : List Binding} {p : Id → Bool} {t : List TypeBinding} {l : List Binding}
    (hq : ∀ z, p z = true → lookup_var (l ++ v1) z = lookup_var (l ++ v2) z) (bs : List Binding)
    {r : Question}
    (he : envQ r = some (.Env t (bs ++ (l ++ v1))))
    (hs : ∀ z, fvQ r z = true → (∀ b ∈ bs, match b with | .Binding x _ => z ≠ x) → p z = true) :
    gsw v1 v2 r = setEnv r (.Env t (bs ++ (l ++ v2))) := by
  have hg : Good v1 v2 r := ⟨t, bs ++ l, by simpa using he, fun z hz => by
    simp only [List.append_assoc]
    refine lookup_append_of bs fun hb => hq z (hs z hz fun b hb' => ?_)
    cases b with
    | Binding x _ => exact fun e => hb _ hb' e.symm⟩
  simp only [gsw, ite_eq_left hg, swQ, he]
  rw [← List.append_assoc, sw_app, List.append_assoc]

/-- The identifiers of bindings. -/
def bIds (bs : List Binding) : List Id := bs.map fun | .Binding x _ => x

theorem ids_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → bIds bs = ids
  | [], [], bs, h => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      simp only [Result.Ok.injEq] at h
      subst h
      simp [bIds, ← ids_bind_all hb]
    · cases h
    · cases h

theorem append_env_app : ∀ (bs vs : List Binding), append_env bs vs = bs ++ vs
  | [], _ => rfl
  | b :: bs, vs => by simp [append_env, append_env_app bs vs]

theorem mem_of_mem_id {z : Id} : ∀ {xs : List Id}, mem_id z xs = true → z ∈ xs
  | [], h => by simp [mem_id] at h
  | y :: xs, h => by
    simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_id h)

set_option hygiene false in
/-- Rewrites a consulted question of `Good` to the one with `v2` in place of `v1`. -/
macro "gsub" bs:term : tactic => `(tactic|
  (intros; first
    | (rw [gsw_sub h $bs rfl (by intro z hz _; simp_all [fvQ, occurs_free_type, fv_erase,
        fv_erase_all, fv_erase_params, occurs_free_params, occurs_free_types, param_ids, mem_id])]; rfl)
    | (rw [gsw_sub h $bs rfl (by
        intro z hz hb; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
        simp_all [fvQ, occurs_free_type, occurs_free_params, param_ids, mem_id])]; rfl)))

/-- The definitions of questions of `Rel` agree, with the questions they consult in `Rel`. -/
theorem rel_comm {O : Oracle} : ∀ q q', Rel q q' → ∃ g : Question → Question, (∀ r, Rel r (g r)) ∧
    ∀ qa, O.rhsWith qa q' = O.rhsWith (qa ∘ g) q := by
  rintro q q' (rfl | ⟨v1, v2, ⟨t, l, he, h⟩, rfl⟩)
  · exact ⟨id, fun r => .inl rfl, fun qa => rfl⟩
  have hid : ∀ r, Rel r (id r) := fun r => .inl rfl
  have hg : ∀ r, Rel r (gsw v1 v2 r) := gsw_rel
  -- The evaluation and the captures of the expression of a question of truth.
  have hev : ∀ (e : Expr), (∀ z, occurs_free z e = true → fvQ q z = true) → ∀ (qa : Question → Bool) P n,
      eval_with O qa P true n (.Env t (l ++ v2)) e = eval_with O qa P true n (.Env t (l ++ v1)) e :=
    fun e hs _ P n => (eval_with_local (fun z hz => h z (hs z hz)) n).symm
  -- Guarded evaluation asks questions that `gsw` doesn't move.
  have hga : ∀ qa : Question → Bool, apply_with O (fun r => qa (gsw v1 v2 r)) = apply_with O qa :=
    fun qa => by
      funext P g n f vs
      refine apply_with_congr' (fun _ => ⟨fun _ _ _ => ?_, fun _ _ _ => ?_⟩) n f vs <;>
        simp [gsw, Good, envQ]
  have hga' : ∀ qa : Question → Bool, apply_with O (qa ∘ gsw v1 v2) = apply_with O qa := hga
  have hcap : ∀ (e : Expr), (∀ z, occurs_free z e = true → fvQ q z = true) →
      capture (.Env t (l ++ v2)) e = capture (.Env t (l ++ v1)) e := fun e hs =>
    (Agree.capture_eq (fun z hz => h z (hs z hz)) t).symm
  -- The questions of shapes read no variable.
  have sh1 : ∀ Q v T, gsw v1 v2 (.has_shape Q (.Env t (l ++ v1)) v T) =
      .has_shape Q (.Env t (l ++ v2)) v T := by gsub []
  have sh2 : ∀ Q vs Ts, gsw v1 v2 (.have_shapes Q (.Env t (l ++ v1)) vs Ts) =
      .have_shapes Q (.Env t (l ++ v2)) vs Ts := by gsub []
  have sh3 : ∀ Q vs T, gsw v1 v2 (.all_have_shape Q (.Env t (l ++ v1)) vs T) =
      .all_have_shape Q (.Env t (l ++ v2)) vs T := by gsub []
  have sh4 : ∀ Q xs T, gsw v1 v2 (.bag_has_shape Q (.Env t (l ++ v1)) xs T) =
      .bag_has_shape Q (.Env t (l ++ v2)) xs T := by gsub []
  have sh5 : ∀ Q xs T U, gsw v1 v2 (.map_has_shape Q (.Env t (l ++ v1)) xs T U) =
      .map_has_shape Q (.Env t (l ++ v2)) xs T U := by gsub []
  have sh6 : ∀ Q f Ts U, gsw v1 v2 (.function_has_shape Q (.Env t (l ++ v1)) f Ts U) =
      .function_has_shape Q (.Env t (l ++ v2)) f Ts U := by gsub []
  have sh1' : ∀ Q v T, gsw v1 v2 (.has_shape Q (.Env [] (l ++ v1)) v T) =
      .has_shape Q (.Env [] (l ++ v2)) v T := by gsub []
  have sh2' : ∀ Q vs Ts, gsw v1 v2 (.have_shapes Q (.Env [] (l ++ v1)) vs Ts) =
      .have_shapes Q (.Env [] (l ++ v2)) vs Ts := by gsub []
  have sh6' : ∀ Q f Ts U, gsw v1 v2 (.function_has_shape Q (.Env [] (l ++ v1)) f Ts U) =
      .function_has_shape Q (.Env [] (l ++ v2)) f Ts U := by gsub []
  have ht1' : ∀ Q r U, gsw v1 v2 (.has_type Q (.Env [] (l ++ v1)) r (erase U)) =
      .has_type Q (.Env [] (l ++ v2)) r (erase U) := by gsub []
  have ht2' : ∀ Q vs Us, gsw v1 v2 (.have_types Q (.Env [] (l ++ v1)) vs (erase_all Us)) =
      .have_types Q (.Env [] (l ++ v2)) vs (erase_all Us) := by gsub []
  have ht3' : ∀ Q vs ps, gsw v1 v2 (.have_types Q (.Env [] (l ++ v1)) vs (erase_params ps)) =
      .have_types Q (.Env [] (l ++ v2)) vs (erase_params ps) := by gsub []
  cases q with
  | has_type P env v T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    cases T with
    | TypeParameter a => exact ⟨id, hid, fun qa => by simp only [Oracle.rhsWith, env_types]; rfl⟩
    | ADTType s args => exact ⟨id, hid, fun qa => by simp only [Oracle.rhsWith, env_types]; rfl⟩
    | PropType => exact ⟨id, hid, fun qa => rfl⟩
    | TupleType ts =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp]
      have e1 : ∀ vs, gsw v1 v2 (.have_types P (.Env t (l ++ v1)) vs ts) =
          .have_types P (.Env t (l ++ v2)) vs ts := by gsub []
      simp only [e1]
    | SetType u =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types]
      have e1 : ∀ vs, gsw v1 v2 (.all_have_type P (.Env t (l ++ v1)) vs u) =
          .all_have_type P (.Env t (l ++ v2)) vs u := by gsub []
      simp only [e1]; rfl
    | BagType u =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types]
      have e1 : ∀ vs, gsw v1 v2 (.bag_has_type P (.Env t (l ++ v1)) vs u) =
          .bag_has_type P (.Env t (l ++ v2)) vs u := by gsub []
      simp only [e1]; rfl
    | MapType u w =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types]
      have e1 : ∀ d, gsw v1 v2 (.has_type P (.Env t (l ++ v1)) d w) =
          .has_type P (.Env t (l ++ v2)) d w := by gsub []
      have e2 : ∀ xs, gsw v1 v2 (.map_has_type P (.Env t (l ++ v1)) xs u w) =
          .map_has_type P (.Env t (l ++ v2)) xs u w := by gsub []
      simp only [e1, e2]; rfl
    | FunctionType ts u =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types]
      have e1 : ∀ f, gsw v1 v2 (.function_has_type P (.Env t (l ++ v1)) f ts u) =
          .function_has_type P (.Env t (l ++ v2)) f ts u := by gsub []
      have e2 : ∀ f, gsw v1 v2 (.function_terminates P (.Env t (l ++ v1)) f ts) =
          .function_terminates P (.Env t (l ++ v2)) f ts := by gsub []
      simp only [e1, e2]; rfl
    | PiType ps u =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types]
      have e1 : ∀ f, gsw v1 v2 (.pi_has_type P (.Env t (l ++ v1)) f ps u) =
          .pi_has_type P (.Env t (l ++ v2)) f ps u := by gsub []
      have e2 : ∀ f, gsw v1 v2 (.pi_terminates P (.Env t (l ++ v1)) f ps) =
          .pi_terminates P (.Env t (l ++ v2)) f ps := by gsub []
      simp only [e1, e2]; rfl
    | SigmaType ps u =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp]
      have e1 : ∀ vs, gsw v1 v2 (.sigma_has_type P (.Env t (l ++ v1)) vs ps u) =
          .sigma_has_type P (.Env t (l ++ v2)) vs ps u := by gsub []
      simp only [e1]
    | RefinementType x u p =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_bind]
      have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v u) =
          .has_type P (.Env t (l ++ v2)) v u := by gsub []
      have e2 : gsw v1 v2 (.holds P (.Env t (.Binding x v :: (l ++ v1))) p) =
          .holds P (.Env t (.Binding x v :: (l ++ v2))) p := by gsub [.Binding x v]
      simp only [e1, e2]
    | _ => exact ⟨id, hid, fun qa => rfl⟩
  | holds P env p =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨id, hid, fun qa => ?_⟩
    simp only [Oracle.rhsWith, Function.comp_id]
    have := hev p (fun _ h => h) qa P
    exact decide_eq_decide.mpr (exists_congr fun n => by rw [this n])
  | fails P env p =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨id, hid, fun qa => ?_⟩
    simp only [Oracle.rhsWith, Function.comp_id]
    have := hev p (fun _ h => h) qa P
    exact decide_eq_decide.mpr (exists_congr fun n => by rw [this n])
  | prop_holds P env e =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨id, hid, fun qa => ?_⟩
    have h1 := hcap e (fun _ h => h)
    cases e with
    | Forall ps b =>
      have h2 := hcap (.Forall ps (.BooleanLiteral true)) (fun z hz => by
        simp only [fvQ, occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hz ⊢
        exact hz.imp_right fun h => ⟨h.1, by simp at h⟩)
      simp only [Oracle.rhsWith, Function.comp_id]
      rw [h1, h2]
    | PropAnd | PropOr | PropImplies | PropNot | PropEquals
    | PropIf | ExtEquals | ExtElementOfSet | ExtSubsetOf =>
      simp only [Oracle.rhsWith, Function.comp_id]; rw [h1]
    | _ => simp only [Oracle.rhsWith]
  | prop_fails P env e =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨id, hid, fun qa => ?_⟩
    have h1 := hcap e (fun _ h => h)
    cases e with
    | Forall ps b =>
      have h2 := hcap (.Forall ps (.BooleanLiteral true)) (fun z hz => by
        simp only [fvQ, occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hz ⊢
        exact hz.imp_right fun h => ⟨h.1, by simp at h⟩)
      simp only [Oracle.rhsWith, Function.comp_id]
      rw [h1, h2]
    | PropAnd | PropOr | PropImplies | PropNot | PropEquals
    | PropIf | ExtEquals | ExtElementOfSet | ExtSubsetOf =>
      simp only [Oracle.rhsWith, Function.comp_id]; rw [h1]
    | _ => simp only [Oracle.rhsWith]
  | function_has_type P env f ts u =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    simp only [Oracle.rhsWith, Function.comp]
    have e1 : ∀ Q vs Us, (∀ z, occurs_free_types z Us = true → occurs_free_type z (.FunctionType ts u) = true) →
        gsw v1 v2 (.have_types Q (.Env t (l ++ v1)) vs Us) = .have_types Q (.Env t (l ++ v2)) vs Us :=
      fun Q vs Us hs => gsw_sub h [] rfl (fun z hz _ => hs z hz)
    have e2 : ∀ Q r U, (∀ z, occurs_free_type z U = true → occurs_free_type z (.FunctionType ts u) = true) →
        gsw v1 v2 (.has_type Q (.Env t (l ++ v1)) r U) = .has_type Q (.Env t (l ++ v2)) r U :=
      fun Q r U hs => gsw_sub h [] rfl (fun z hz _ => hs z hz)
    rw [hga' qa]
    refine decide_eq_decide.mpr ?_
    simp only [env_types, env_vars, sh1', sh2', ht1', ht2',
      e1 _ _ ts (by intro z hz; simp [occurs_free_type, hz]),
      e2 _ _ u (by intro z hz; simp [occurs_free_type, hz])]
  | pi_has_type P env f ps u =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars]
    have e1 : ∀ Q vs Us, (∀ z, occurs_free_types z Us = true → occurs_free_type z (.PiType ps u) = true) →
        gsw v1 v2 (.have_types Q (.Env t (l ++ v1)) vs Us) = .have_types Q (.Env t (l ++ v2)) vs Us :=
      fun Q vs Us hs => gsw_sub h [] rfl (fun z hz _ => hs z hz)
    have e2 : ∀ Q r U, (∀ z, occurs_free_type z U = true → occurs_free_type z (.PiType ps u) = true) →
        gsw v1 v2 (.has_type Q (.Env t (l ++ v1)) r U) = .has_type Q (.Env t (l ++ v2)) r U :=
      fun Q r U hs => gsw_sub h [] rfl (fun z hz _ => hs z hz)
    have e3 : ∀ vs, gsw v1 v2 (.params_have_types P (.Env t (l ++ v1)) vs ps) =
        .params_have_types P (.Env t (l ++ v2)) vs ps :=
      fun vs => gsw_sub h [] rfl (fun z hz _ => by simp_all [fvQ, occurs_free_type])
    rw [hga' qa]
    refine decide_eq_decide.mpr ?_
    simp only [sh1', sh2', ht1', ht3', e3]
    refine (forall_congr' fun vs => forall_congr' fun fuel =>
      forall_congr' fun r => forall_congr' fun bs => ?_)
    by_cases hb : bind_all (param_ids ps) vs = .Ok bs
    · have e4 : gsw v1 v2 (.has_type P (.Env t (append_env bs (l ++ v1))) r u) =
          .has_type P (.Env t (append_env bs (l ++ v2))) r u := by
        simp only [append_env_app]
        refine gsw_sub h bs rfl (fun z hz hz' => ?_)
        simp only [fvQ, occurs_free_type, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hz ⊢
        refine .inr ⟨?_, hz⟩
        cases hm : mem_id z (param_ids ps)
        · rfl
        · exfalso
          have hm' := mem_of_mem_id hm
          rw [← ids_bind_all hb] at hm'
          simp only [bIds, List.mem_map] at hm'
          obtain ⟨b, hb', hbz⟩ := hm'
          have := hz' b hb'
          split at hbz
          exact this hbz.symm
      rw [e4]
    · simp [hb]
  | function_terminates P env f ts =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, ft⟩ := P
    cases ft
    · rfl
    · simp only [Oracle.rhsWith, Function.comp]
      have e1 : ∀ vs, gsw v1 v2 (.have_types (.Program a1 a2 a3 a4 a5 .TotalFunctions) (.Env t (l ++ v1)) vs ts) =
          .have_types (.Program a1 a2 a3 a4 a5 .TotalFunctions) (.Env t (l ++ v2)) vs ts := by gsub []
      rw [hga' qa]
      refine decide_eq_decide.mpr ?_
      simp only [e1]
  | pi_terminates P env f ps =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, ft⟩ := P
    cases ft
    · rfl
    · simp only [Oracle.rhsWith, Function.comp]
      have e1 : ∀ vs, gsw v1 v2 (.params_have_types (.Program a1 a2 a3 a4 a5 .TotalFunctions) (.Env t (l ++ v1)) vs ps) =
          .params_have_types (.Program a1 a2 a3 a4 a5 .TotalFunctions) (.Env t (l ++ v2)) vs ps := by gsub []
      rw [hga' qa]
      refine decide_eq_decide.mpr ?_
      simp only [e1]
  | sigma_has_type P env vs ps u =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases ps with
    | nil =>
      have e1 : ∀ v, gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v u) =
          .has_type P (.Env t (l ++ v2)) v u := by gsub []
      simp only [Oracle.rhsWith, Function.comp, e1]
    | cons q ps =>
      obtain ⟨x, T⟩ := q
      have e1 : ∀ v, gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v T) =
          .has_type P (.Env t (l ++ v2)) v T := by gsub []
      have e2 : ∀ v rest, gsw v1 v2 (.sigma_has_type P (.Env t (.Binding x v :: (l ++ v1))) rest ps u) =
          .sigma_has_type P (.Env t (.Binding x v :: (l ++ v2))) rest ps u := by
        intro v rest
        exact gsw_sub h [.Binding x v] rfl (fun z hz hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
          simp_all [fvQ, occurs_free_type, occurs_free_params, param_ids, mem_id]
          rcases hz with hz | hz
          · exact .inl (.inr hz)
          · exact .inr hz)
      simp only [Oracle.rhsWith, Function.comp, env_bind, e1, e2]
  | have_types P env vs ts =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases ts with
      | nil => rfl
      | cons T ts =>
        have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v T) =
            .has_type P (.Env t (l ++ v2)) v T := by gsub []
        have e2 : gsw v1 v2 (.have_types P (.Env t (l ++ v1)) vs ts) =
            .have_types P (.Env t (l ++ v2)) vs ts := by gsub []
        simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | params_have_types P env vs ps =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs =>
      cases ps with
      | nil => rfl
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v T) =
            .has_type P (.Env t (l ++ v2)) v T := by gsub []
        have e2 : gsw v1 v2 (.params_have_types P (.Env t (.Binding x v :: (l ++ v1))) vs ps) =
            .params_have_types P (.Env t (.Binding x v :: (l ++ v2))) vs ps := by gsub [.Binding x v]
        simp only [Oracle.rhsWith, Function.comp, env_bind, e1, e2]
  | all_have_type P env vs T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases vs with
    | nil => rfl
    | cons v vs =>
      have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) v T) =
          .has_type P (.Env t (l ++ v2)) v T := by gsub []
      have e2 : gsw v1 v2 (.all_have_type P (.Env t (l ++ v1)) vs T) =
          .all_have_type P (.Env t (l ++ v2)) vs T := by gsub []
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | bag_has_type P env xs T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) x T) =
          .has_type P (.Env t (l ++ v2)) x T := by gsub []
      have e2 : gsw v1 v2 (.bag_has_type P (.Env t (l ++ v1)) xs T) =
          .bag_has_type P (.Env t (l ++ v2)) xs T := by gsub []
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | map_has_type P env xs T U =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, w⟩ := b
      have e1 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) k T) =
          .has_type P (.Env t (l ++ v2)) k T := by gsub []
      have e2 : gsw v1 v2 (.has_type P (.Env t (l ++ v1)) w U) =
          .has_type P (.Env t (l ++ v2)) w U := by gsub []
      have e3 : gsw v1 v2 (.map_has_type P (.Env t (l ++ v1)) xs T U) =
          .map_has_type P (.Env t (l ++ v2)) xs T U := by gsub []
      simp only [Oracle.rhsWith, Function.comp, e1, e2, e3]
  | has_shape P env v T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    cases T with
    | TypeParameter a => exact ⟨id, hid, fun qa => by simp only [Oracle.rhsWith, env_types]; rfl⟩
    | ADTType s args => exact ⟨id, hid, fun qa => by simp only [Oracle.rhsWith, env_types]; rfl⟩
    | FunctionType _ _ | PiType _ _ =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types, env_vars, sh6, sh6']
      rfl
    | _ =>
      refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
      simp only [Oracle.rhsWith, Function.comp, env_types, env_vars, sh1, sh2, sh3, sh4, sh5,
        sh2']
  | function_has_shape P env f ts u =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    simp only [Oracle.rhsWith, Function.comp]
    rw [hga' qa]
    refine decide_eq_decide.mpr ?_
    simp only [sh1, sh2]
  | have_shapes P env vs ts =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases vs <;> cases ts <;> simp only [Oracle.rhsWith, Function.comp, sh1, sh2]
  | all_have_shape P env vs T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases vs <;> simp only [Oracle.rhsWith, Function.comp, sh1, sh3]
  | bag_has_shape P env xs T =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases xs with
    | nil => rfl
    | cons b xs => obtain ⟨x, k⟩ := b; simp only [Oracle.rhsWith, Function.comp, sh1, sh4]
  | map_has_shape P env xs T U =>
    simp only [envQ, Option.some.injEq] at he; subst he
    simp only [swQ, envQ, setEnv, sw_app]
    refine ⟨gsw v1 v2, hg, fun qa => ?_⟩
    cases xs with
    | nil => rfl
    | cons b xs => obtain ⟨k, w⟩ := b; simp only [Oracle.rhsWith, Function.comp, sh1, sh5]
  | invariant_holds => simp [envQ] at he
  | ext_equal => simp [envQ] at he
  | assumption_holds => simp [envQ] at he
  | assumption_fails => simp [envQ] at he

/-- A question is determined as it is with `v2` in place of the variables `v1` that end its
environment, where that keeps the bindings of the variables it reads. -/
theorem det_swap {O : Oracle} {v1 v2 : List Binding} {q : Question} {β : Bool}
    (hg : Good v1 v2 q) (h : O.Det q β) : O.Det (swQ v1 v2 q) β :=
  det_rel Rel rel_comm h _ (.inr ⟨v1, v2, hg, rfl⟩)

/-- Typing is determined alike in environments that keep the same bindings of the free variables
of the type. -/
theorem det_has_type_agree {O : Oracle} {P : Program} {tys : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {T : Ty} {β : Bool}
    (ha : ∀ z, occurs_free_type z T = true → lookup_var v1 z = lookup_var v2 z)
    (h : O.Det (.has_type P (.Env tys v1) v T) β) : O.Det (.has_type P (.Env tys v2) v T) β := by
  have := det_swap (v1 := v1) (v2 := v2) ⟨tys, [], rfl, by simpa [fvQ] using ha⟩ h
  simpa [swQ, envQ, setEnv, sw] using this

/-- Truth is determined alike in environments that keep the same bindings of the free variables
of the predicate. -/
theorem det_holds_agree {O : Oracle} {P : Program} {tys : List TypeBinding}
    {v1 v2 : List Binding} {p : Expr} {β : Bool}
    (ha : Agree p v1 v2) (h : O.Det (.holds P (.Env tys v1) p) β) :
    O.Det (.holds P (.Env tys v2) p) β := by
  have := det_swap (v1 := v1) (v2 := v2) ⟨tys, [], rfl, by simp only [fvQ, List.nil_append]; exact ha⟩ h
  simpa [swQ, envQ, setEnv, sw] using this

/-- Environments that keep the same bindings of the variables of a match that pairs variables
with themselves give them equivalent values. -/
theorem rel_agree {ps : List IdPair} (hd : Equivalent.Diag ps) {pe : Id → Prop}
    (hf : ∀ x y, IdPair.IdPair x y ∈ ps → pe x) {v1 v2 : List Binding}
    (ha : ∀ z, pe z → lookup_var v1 z = lookup_var v2 z) : Equivalent.Rel [] ps v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have hxy := hd x y (hm _ List.mem_cons_self)
  subst hxy
  rw [Equivalent.lookup_eq, ha x (hf x x (hm _ List.mem_cons_self)), ← Equivalent.lookup_eq]
  exact Equivalent.lookup_refl v2 x fun v _ => Equivalent.eqv_refl v

/-- Typings in environments that keep the same bindings of the free variables of the type are
equivalent questions. -/
theorem sq_has_type_agree {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {v : Value} {T : Ty}
    (ha : ∀ z, occurs_free_type z T = true → lookup_var v1 z = lookup_var v2 z) :
    QEquiv.SQ (.has_type P (.Env tys v1) v T) (.has_type P (.Env tys v2) v T) := by
  obtain ⟨ps, h, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, v1, v2, [], rfl, rfl, ps, h, ?_⟩))
  refine rel_agree hd (pe := fun z => occurs_free_type z T = true) (fun x y hm => ?_) ha
  exact ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps h x y hm).2.2.1

/-- Typings of parameters in environments that keep the same bindings of the free variables of
the parameters are equivalent questions. -/
theorem sq_pht_agree {P : Program} {tys : List TypeBinding} {v1 v2 : List Binding}
    {vs : List Value} {ps : List Param}
    (ha : ∀ z, occurs_free_params z ps = true → lookup_var v1 z = lookup_var v2 z) :
    QEquiv.SQ (.params_have_types P (.Env tys v1) vs ps)
      (.params_have_types P (.Env tys v2) vs ps) := by
  obtain ⟨xs, h, hd⟩ := Equivalent.refl_params (tys1 := tys) (tys2 := tys) ps [] Equivalent.Diag.nil
    fun _ t _ rho hd => Equivalent.refl_type (Equivalent.TEq.self tys) hd t
  refine .inr (.step (.params_have_types (Equivalent.values_refl' vs)
    ⟨tys, tys, v1, v2, [], rfl, rfl, xs, h, ?_⟩))
  refine rel_agree hd (pe := fun z => occurs_free_params z ps = true) (fun x y hm => ?_) ha
  exact (Equivalent.fr_params ps ps [] (fun _ t _ pre u =>
    (Equivalent.fr_all _).2 t (Nat.lt_succ_self _) pre u) xs h x y hm).2.2.1

/-- A value of the type of a parameter in what a quantifier over it captures of an environment
is of it in the environment, as the oracle answers equivalent questions alike. -/
theorem has_type_uncapture {O : Oracle} {P' : Program} (_hO : O.Sound) (hT : O.TypingWF P')
    {Q : Program} {tys : List TypeBinding} {vars : List Binding} {x : Id} {v : Value} {T : Ty}
    (h : O.has_type Q (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) v T = true) :
    O.has_type Q (.Env tys vars) v T = true := by
  have hc : capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc] at h
  have := hT.respecting _ _ (sq_has_type_agree (P := Q) (v := v) (T := T) (tys := tys)
    (v1 := env_vars (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))))
    (v2 := vars) (fun z hz => agree_capture _ tys vars z
      (by simp [occurs_free, occurs_free_params, hz])))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

/-- Parameter typing is determined alike in environments that keep the same bindings of the free
variables of the parameters. -/
theorem det_pht_agree {O : Oracle} {P : Program} {tys : List TypeBinding}
    {v1 v2 : List Binding} {vs : List Value} {ps : List Param} {β : Bool}
    (ha : ∀ z, occurs_free_params z ps = true → lookup_var v1 z = lookup_var v2 z)
    (h : O.Det (.params_have_types P (.Env tys v1) vs ps) β) :
    O.Det (.params_have_types P (.Env tys v2) vs ps) β := by
  have := det_swap (v1 := v1) (v2 := v2) ⟨tys, [], rfl, by simpa [fvQ] using ha⟩ h
  simpa [swQ, envQ, setEnv, sw] using this

/-- Values are of parameters in what a quantifier over them captures of an environment where
they are of them in the environment, as the oracle determines its true answers. -/
theorem pht_capture_iff {O : Oracle} {P' : Program} (_hO : O.Sound) (hT : O.TypingWF P')
    {Q : Program} {env : Env} {vs : List Value} {ps : List Param} :
    O.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ↔
      O.params_have_types Q env vs ps = true := by
  obtain ⟨tys, vars⟩ := env
  have heq : ∀ z, occurs_free_params z ps = true →
      lookup_var (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) z =
        lookup_var vars z := fun z hz =>
    agree_capture _ tys vars z (by simp [occurs_free, hz])
  have hc : capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc]
  have := hT.respecting _ _ (sq_pht_agree (P := Q) (vs := vs) (tys := tys) heq)
  simp only [Oracle.answer] at this
  rw [this]

end Inox.Local
