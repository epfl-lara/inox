/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ClosedTyping

/-!
# Typing where type parameters stand for closed types

A type parameter is typed at the type that the environment binds it to, under the bindings of
that type. Where the bindings of an environment make the type parameters that `σ` binds stand for
their types (`ERs`), a typing at a type `T` whose type parameters stand for a closed type
`tsubst σ T` is the typing at that closed type, in any environment (`det_has_type_bound`): the
questions it consults are those of the closed type, with their types moved along `σ`, except at
type parameters, whose definition only asks the typing at the type they are bound to, one step
down the chain of bindings (`det_rel_st`). Back the other way, a typing at the closed type is the
typing at `T` under these bindings (`det_has_type_unbound`): the questions that the closed question
consults are read back as those of `T` (`det_rev_st`), where a key and a value of a map that ask
the same closed question are read back as the one of the two whose answer decides the conjunction.
-/

namespace Inox.Local
open Inox.Semantics Classical

/-! ## Substitutions of types for type parameters -/

/-- No type parameter bound. -/
def noS : Id → Option Ty := fun _ => none

mutual
/-- The type with the type parameters that `σ` binds replaced by their types, outside of
refinements and dependent types. -/
def tsubst (σ : Id → Option Ty) : Ty → Ty
  | .TypeParameter x => match σ x with
    | some u => u
    | none => .TypeParameter x
  | .TupleType ts => .TupleType (tsubsts σ ts)
  | .SetType u => .SetType (tsubst σ u)
  | .BagType u => .BagType (tsubst σ u)
  | .MapType u w => .MapType (tsubst σ u) (tsubst σ w)
  | .FunctionType ts u => .FunctionType (tsubsts σ ts) (tsubst σ u)
  | .ADTType s ts => .ADTType s (tsubsts σ ts)
  | t => t
/-- `tsubst` of each type. -/
def tsubsts (σ : Id → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => tsubst σ t :: tsubsts σ ts
end

mutual
/-- The type has no type parameters outside of refinements and dependent types. -/
def tpFree : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts => tpFrees ts
  | .SetType u | .BagType u => tpFree u
  | .MapType u w => tpFree u && tpFree w
  | .FunctionType ts u => tpFrees ts && tpFree u
  | .ADTType _ ts => tpFrees ts
  | _ => true
/-- `tpFree` of each type. -/
def tpFrees : List Ty → Bool
  | [] => true
  | t :: ts => tpFree t && tpFrees ts
end

mutual
theorem tsubst_noS : ∀ t : Ty, tsubst noS t = t
  | .TypeParameter x => by simp [tsubst, noS]
  | .TupleType ts => by simp [tsubst, tsubsts_noS ts]
  | .SetType u => by simp [tsubst, tsubst_noS u]
  | .BagType u => by simp [tsubst, tsubst_noS u]
  | .MapType u w => by simp [tsubst, tsubst_noS u, tsubst_noS w]
  | .FunctionType ts u => by simp [tsubst, tsubsts_noS ts, tsubst_noS u]
  | .ADTType s ts => by simp [tsubst, tsubsts_noS ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [tsubst]
theorem tsubsts_noS : ∀ ts : List Ty, tsubsts noS ts = ts
  | [] => rfl
  | t :: ts => by simp [tsubsts, tsubst_noS t, tsubsts_noS ts]
end

mutual
theorem tsubst_free (σ : Id → Option Ty) : ∀ {t : Ty}, tpFree t = true → tsubst σ t = t
  | .TypeParameter x, h => by simp [tpFree] at h
  | .TupleType ts, h => by simp only [tpFree] at h; simp [tsubst, tsubsts_free σ h]
  | .SetType u, h => by simp only [tpFree] at h; simp [tsubst, tsubst_free σ h]
  | .BagType u, h => by simp only [tpFree] at h; simp [tsubst, tsubst_free σ h]
  | .MapType u w, h => by
    simp only [tpFree, Bool.and_eq_true] at h; simp [tsubst, tsubst_free σ h.1, tsubst_free σ h.2]
  | .FunctionType ts u, h => by
    simp only [tpFree, Bool.and_eq_true] at h
    simp [tsubst, tsubsts_free σ h.1, tsubst_free σ h.2]
  | .ADTType s ts, h => by simp only [tpFree] at h; simp [tsubst, tsubsts_free σ h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by
    simp [tsubst]
theorem tsubsts_free (σ : Id → Option Ty) : ∀ {ts : List Ty}, tpFrees ts = true →
    tsubsts σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpFrees, Bool.and_eq_true] at h
    simp [tsubsts, tsubst_free σ h.1, tsubsts_free σ h.2]
end

mutual
theorem tpFree_ground : ∀ {t : Ty}, tyGround t = true → tpFree t = true
  | .TupleType ts, h => by simp only [tyGround] at h; simp [tpFree, tpFrees_ground h]
  | .SetType u, h => by simp only [tyGround] at h; simp [tpFree, tpFree_ground h]
  | .BagType u, h => by simp only [tyGround] at h; simp [tpFree, tpFree_ground h]
  | .MapType u w, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    simp [tpFree, tpFree_ground h.1, tpFree_ground h.2]
  | .FunctionType ts u, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    simp [tpFree, tpFrees_ground h.1, tpFree_ground h.2]
  | .ADTType s ts, h => by simp only [tyGround] at h; simp [tpFree, tpFrees_ground h]
  | .TypeParameter _, h => by simp [tyGround] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by
    simp [tpFree]
theorem tpFrees_ground : ∀ {ts : List Ty}, tysGround ts = true → tpFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysGround, Bool.and_eq_true] at h
    simp [tpFrees, tpFree_ground h.1, tpFrees_ground h.2]
end

mutual
theorem ground_closed : ∀ {t : Ty}, tyClosed t = true → tyGround t = true
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [tyGround, grounds_closed h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [tyGround, ground_closed h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [tyGround, ground_closed h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [tyGround, ground_closed h.1, ground_closed h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [tyGround, grounds_closed h.1, ground_closed h.2]
  | .ADTType s ts, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [tyGround, tysGround]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [tyGround]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem grounds_closed : ∀ {ts : List Ty}, tysClosed ts = true → tysGround ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [tysGround, ground_closed h.1, grounds_closed h.2]
end

theorem tsubsts_length (σ : Id → Option Ty) : ∀ ts : List Ty, (tsubsts σ ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [tsubsts, tsubsts_length σ ts]

mutual
/-- Erasing commutes with the substitution, where it gives a closed type. -/
theorem erase_tsubst (σ : Id → Option Ty) :
    ∀ {t : Ty}, tyClosed (tsubst σ t) = true → tsubst σ (erase t) = erase (tsubst σ t)
  | .TypeParameter x, h => by
    cases hx : σ x with
    | none => simp [tsubst, hx, tyClosed] at h
    | some u =>
      simp only [tsubst, hx] at h
      simp [tsubst, hx, erase, erase_closed h]
  | .TupleType ts, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, tsubst, erase_tsubsts σ h]
  | .SetType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, tsubst, erase_tsubst σ h]
  | .BagType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, tsubst, erase_tsubst σ h]
  | .MapType u w, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, tsubst, erase_tsubst σ h.1, erase_tsubst σ h.2]
  | .FunctionType ts u, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, tsubst, erase_tsubsts σ h.1, erase_tsubst σ h.2]
  | .ADTType s ts, h => by
    simp only [tsubst, tyClosed, List.isEmpty_iff] at h
    have : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ ts, h]; rfl)
    subst this
    simp [erase, erase_all, tsubst, tsubsts]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [erase, tsubst]
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [tsubst, tyClosed] at h
/-- `erase_tsubst` of each type. -/
theorem erase_tsubsts (σ : Id → Option Ty) :
    ∀ {ts : List Ty}, tysClosed (tsubsts σ ts) = true →
      tsubsts σ (erase_all ts) = erase_all (tsubsts σ ts)
  | [], _ => by simp [erase_all, tsubsts]
  | t :: ts, h => by
    simp only [tsubsts, tysClosed, Bool.and_eq_true] at h
    simp [erase_all, tsubsts, erase_tsubst σ h.1, erase_tsubsts σ h.2]
end

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {x y : Id} {t : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y t uenv) →
    sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z t' uenv' :: rest, x, y, t, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h; simp; omega
    · have := lookup_type_size h; simp; omega

/-! ## Chains of bindings -/

mutual
/-- The type parameters that `σ` binds stand for their types, which are closed, in the types
`tenv`: they are bound there to types that stand for them under bindings of their own. -/
inductive ERs : (Id → Option Ty) → List TypeBinding → Prop where
  | mk {σ : Id → Option Ty} {tenv : List TypeBinding}
      (h : ∀ x u, σ x = some u → ERsb tenv x u) : ERs σ tenv
/-- The type parameter `x` is bound in `tenv` to a type that stands for `u`. -/
inductive ERsb : List TypeBinding → Id → Ty → Prop where
  | mk {tenv : List TypeBinding} {x : Id} {u : Ty} {y : Id} {t : Ty} {uenv : List TypeBinding}
      {σ' : Id → Option Ty} (hl : lookup_type tenv x = some (.TypeBinding y t uenv))
      (hE : ERs σ' uenv) (hs : tsubst σ' t = u) : ERsb tenv x u
end

theorem ers_noS (tenv : List TypeBinding) : ERs noS tenv :=
  .mk fun x u h => by simp [noS] at h

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- Types that stand for closed types resolve to these types. -/
theorem resolve_ers : ∀ {tenv : List TypeBinding} {σ : Id → Option Ty} (_ : ERs σ tenv)
    {t : Ty}, tyClosed (tsubst σ t) = true → O.resolve tenv t = tsubst σ t
  | tenv, σ, hE, .TypeParameter x, h => by
    simp only [tsubst] at h ⊢
    split at h
    · next u hx =>
      obtain ⟨hb⟩ := hE
      match hb x u hx with
      | @ERsb.mk _ _ _ y t uenv σ' hl hE' hs =>
        have := lookup_type_size hl
        rw [hO.resolve]; simp only [hl]
        rw [resolve_ers hE' (by rw [hs]; exact h), hs]
    · simp [tyClosed] at h
  | tenv, σ, hE, .TupleType ts, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_ers hE h]
  | tenv, σ, hE, .SetType u, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h]
  | tenv, σ, hE, .BagType u, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h]
  | tenv, σ, hE, .MapType u w, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h.1, resolve_ers hE h.2]
  | tenv, σ, hE, .FunctionType ts u, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_ers hE h.1, resolve_ers hE h.2]
  | tenv, σ, hE, .ADTType s ts, h => by
    simp only [tsubst, tyClosed, List.isEmpty_iff] at h
    have : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ ts, h]; rfl)
    subst this
    rw [hO.resolve]; simp [tsubst, tsubsts, hO.resolve_all]
  | _, _, _, .IntegerType, _ | _, _, _, .BooleanType, _ | _, _, _, .UnitType, _
  | _, _, _, .CharType, _ | _, _, _, .RealType, _ | _, _, _, .StringType, _
  | _, _, _, .BVType _ _, _ | _, _, _, .FPType _ _, _ | _, _, _, .RoundingModeType, _ => by
    rw [hO.resolve]; simp [tsubst]
  | _, _, _, .RefinementType _ _ _, h | _, _, _, .PropType, h | _, _, _, .PiType _ _, h
  | _, _, _, .SigmaType _ _, h => by simp [tsubst, tyClosed] at h
termination_by tenv _ _ t => (sizeOf tenv, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp <;> omega)
/-- `resolve_ers` of each type. -/
theorem resolve_all_ers : ∀ {tenv : List TypeBinding} {σ : Id → Option Ty} (_ : ERs σ tenv)
    {ts : List Ty}, tysClosed (tsubsts σ ts) = true → O.resolve_all tenv ts = tsubsts σ ts
  | _, _, _, [], _ => by rw [hO.resolve_all]; rfl
  | _, _, hE, t :: ts, h => by
    simp only [tsubsts, tysClosed, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [tsubsts, resolve_ers hE h.1, resolve_all_ers hE h.2]
termination_by tenv _ _ ts => (sizeOf tenv, sizeOf ts)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp <;> omega)
end

end

/-! ## Determination with stuttering -/

/-- `det_rel`, where the definition of a question of the relation may also be that of a question
that is related to the same question, and smaller by `m`: a type parameter reads the type it is
bound to through. The definition of the related question may also be that of the question read
two ways: where it asks one question for two of the related question, each is answered with that
question's answer. -/
theorem det_rel_st {O : Oracle} (R : Question → Question → Prop) (m : Question → Nat)
    (hcomm : ∀ q q', R q q' →
      (∃ g : Question → Question, (∀ r, R r (g r)) ∧ ∀ qa, O.rhsWith qa q' = O.rhsWith (qa ∘ g) q) ∨
      (∃ g1 g2 : Question → Question, (∀ r, R r (g1 r)) ∧ (∀ r, R r (g2 r)) ∧
        ∀ qa, O.rhsWith qa q' = (O.rhsWith (qa ∘ g1) q && O.rhsWith (qa ∘ g2) q)) ∨
      ∃ r, (∀ qa, O.rhsWith qa q = O.rhsWith qa r) ∧ R r q' ∧ m r < m q)
    {q : Question} {β : Bool} (h : O.Det q β) : ∀ q', R q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', R q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, hE, hf, hs⟩ q' hq
  suffices ∀ n q0, m q0 < n → (∀ qa, O.rhsWith qa q0 = O.rhsWith qa q) → ∀ q', R q0 q' →
      O.Det q' β from this _ q (Nat.lt_succ_self _) (fun _ => rfl) q' hq
  intro n
  induction n with
  | zero => intro q0 h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro q0 hn he q' hq
    rcases hcomm q0 q' hq with ⟨g, hg, hc⟩ | ⟨g1, g2, hg1, hg2, hc⟩ | ⟨r, hr, hrq, hlt⟩
    · exact Oracle.Det.step fun qa' hqa' => by
        rw [hc qa', he]
        exact hs (qa' ∘ g) fun r γ e => hqa' (g r) γ (hE r γ e (g r) (hg r))
    · exact Oracle.Det.step fun qa' hqa' => by
        rw [hc qa', he, he, hs (qa' ∘ g1) fun r γ e => hqa' (g1 r) γ (hE r γ e (g1 r) (hg1 r)),
          hs (qa' ∘ g2) fun r γ e => hqa' (g2 r) γ (hE r γ e (g2 r) (hg2 r))]
        cases β <;> rfl
    · exact ih r (by omega) (fun qa => (hr qa).symm.trans (he qa)) q' hrq

/-- The size of the types of a question, for the stuttering of type parameters. -/
noncomputable def mQ (q : Question) : Nat :=
  match tysOf q with
  | some t => sizeOf t
  | none => 0

/-! ## Questions at types that stand for closed types -/

/-- The question with the types `t2` and the values `w2` in its environment, and its types
replaced along `σ`. -/
def substQ (σ : Id → Option Ty) (t2 : List TypeBinding) (w2 : List Binding) :
    Question → Question
  | .has_type P _ v t => .has_type P (.Env t2 w2) v (tsubst σ t)
  | .has_shape P _ v t => .has_shape P (.Env t2 w2) v (tsubst σ t)
  | .all_have_type P _ vs t => .all_have_type P (.Env t2 w2) vs (tsubst σ t)
  | .all_have_shape P _ vs t => .all_have_shape P (.Env t2 w2) vs (tsubst σ t)
  | .bag_has_type P _ xs t => .bag_has_type P (.Env t2 w2) xs (tsubst σ t)
  | .bag_has_shape P _ xs t => .bag_has_shape P (.Env t2 w2) xs (tsubst σ t)
  | .have_types P _ vs ts => .have_types P (.Env t2 w2) vs (tsubsts σ ts)
  | .have_shapes P _ vs ts => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts)
  | .function_terminates P _ f ts => .function_terminates P (.Env t2 w2) f (tsubsts σ ts)
  | .map_has_type P _ xs t u => .map_has_type P (.Env t2 w2) xs (tsubst σ t) (tsubst σ u)
  | .map_has_shape P _ xs t u => .map_has_shape P (.Env t2 w2) xs (tsubst σ t) (tsubst σ u)
  | .function_has_type P _ f ts u =>
    .function_has_type P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u)
  | .function_has_shape P _ f ts u =>
    .function_has_shape P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u)
  | .invariant_holds P f args _ v => .invariant_holds P f (tsubsts σ args) t2 v
  | q => q

/-- Questions at types that stand for closed types, moved to these types and to other
environments. -/
def BRel (q q' : Question) : Prop :=
  q' = q ∨ ∃ σ t2 w2 tenv, tysOf q = some tenv ∧ ERs σ tenv ∧ CQ (substQ σ t2 w2 q) = true ∧
    q' = substQ σ t2 w2 q

/-- The questions in the types `tenv` that stand for closed types, moved. -/
noncomputable def gb (σ : Id → Option Ty) (tenv t2 : List TypeBinding) (w2 : List Binding)
    (r : Question) : Question :=
  if CQ (substQ σ t2 w2 r) = true ∧ tysOf r = some tenv then substQ σ t2 w2 r else r

theorem gb_rel {σ : Id → Option Ty} {tenv : List TypeBinding} (hE : ERs σ tenv)
    (t2 : List TypeBinding) (w2 : List Binding) (r : Question) : BRel r (gb σ tenv t2 w2 r) := by
  unfold gb
  split
  · next h => exact .inr ⟨σ, t2, w2, tenv, h.2, hE, h.1, rfl⟩
  · exact .inl rfl

theorem gb_of {σ : Id → Option Ty} {tenv t2 : List TypeBinding} {w2 : List Binding}
    {r : Question} (hc : CQ (substQ σ t2 w2 r) = true) (ht : tysOf r = some tenv) :
    gb σ tenv t2 w2 r = substQ σ t2 w2 r := by
  simp [gb, hc, ht]

set_option hygiene false in
/-- Moves a consulted question at types that stand for closed types. -/
macro "bmove" : tactic => `(tactic|
  (intros; apply gb_of <;> simp_all [CQ, tysOf, substQ, env_types, tsubst, tsubsts, tyClosed,
    tysClosed]))

/-- The question of the family `F` whose image by `G` is `r'`, and `k r'` outside the image. -/
noncomputable def hinv {α : Type} (G F : α → Question) (k : Question → Question) (r' : Question) :
    Question :=
  if h : ∃ x, G x = r' then F h.choose else k r'

theorem hinv_of {α : Type} {G F : α → Question} (hG : ∀ x y, G x = G y → x = y)
    (k : Question → Question) (x : α) : hinv G F k (G x) = F x := by
  have h : ∃ y, G y = G x := ⟨x, rfl⟩
  simp only [hinv, h, dite_true]
  rw [hG _ _ h.choose_spec]

theorem hinv_ne {α : Type} {G F : α → Question} {k : Question → Question} {r' : Question}
    (hn : ∀ x, G x ≠ r') : hinv G F k r' = k r' := by
  have h : ¬ ∃ x, G x = r' := fun ⟨x, e⟩ => hn x e
  simp only [hinv, h, dite_false]

theorem hinv_rel {α : Type} {R : Question → Question → Prop} {G F : α → Question}
    {k : Question → Question} (hFG : ∀ x, R (F x) (G x)) (hk : ∀ r', R (k r') r') :
    ∀ r', R (hinv G F k r') r' := by
  intro r'
  unfold hinv
  split
  · next h =>
    have e := h.choose_spec
    generalize h.choose = y at e ⊢
    subst e
    exact hFG y
  · exact hk r'

/-- The questions of four families read back as those of four others. -/
noncomputable def hinv4 {α β : Type} (GS FS GT FT : α → Question) (GH FH GU FU : β → Question) :
    Question → Question :=
  hinv GS FS (hinv GH FH (hinv GT FT (hinv GU FU id)))

section
variable {α β : Type} {GS FS GT FT : α → Question} {GH FH GU FU : β → Question}

theorem hinv4_s (hS : ∀ x y, GS x = GS y → x = y) (x : α) :
    hinv4 GS FS GT FT GH FH GU FU (GS x) = FS x := hinv_of hS _ x

theorem hinv4_h (hH : ∀ x y, GH x = GH y → x = y) (n1 : ∀ x y, GS x ≠ GH y) (y : β) :
    hinv4 GS FS GT FT GH FH GU FU (GH y) = FH y :=
  (hinv_ne fun x => n1 x y).trans (hinv_of hH _ y)

theorem hinv4_t (hT : ∀ x y, GT x = GT y → x = y) (n1 : ∀ x y, GS x ≠ GT y)
    (n2 : ∀ x y, GH x ≠ GT y) (y : α) : hinv4 GS FS GT FT GH FH GU FU (GT y) = FT y :=
  (hinv_ne fun x => n1 x y).trans ((hinv_ne fun x => n2 x y).trans (hinv_of hT _ y))

theorem hinv4_u (hU : ∀ x y, GU x = GU y → x = y) (n1 : ∀ x y, GS x ≠ GU y)
    (n2 : ∀ x y, GH x ≠ GU y) (n3 : ∀ x y, GT x ≠ GU y) (y : β) :
    hinv4 GS FS GT FT GH FH GU FU (GU y) = FU y :=
  (hinv_ne fun x => n1 x y).trans ((hinv_ne fun x => n2 x y).trans
    ((hinv_ne fun x => n3 x y).trans (hinv_of hU id y)))

theorem hinv4_rel {R : Question → Question → Prop} (hid : ∀ r, R (id r) r)
    (hS : ∀ x, R (FS x) (GS x)) (hT : ∀ x, R (FT x) (GT x)) (hH : ∀ x, R (FH x) (GH x))
    (hU : ∀ x, R (FU x) (GU x)) : ∀ r', R (hinv4 GS FS GT FT GH FH GU FU r') r' :=
  hinv_rel hS (hinv_rel hH (hinv_rel hT (hinv_rel hU hid)))

end

/-- A universal statement of three conjunctions is that of the first two, and that of the first
and the third. -/
theorem forall_split_and {α β γ : Type} (ap a b1 b2 : α → β → γ → Bool) :
    (∀ x y z, (!ap x y z || (a x y z && (b1 x y z && b2 x y z))) = true) ↔
      (∀ x y z, (!ap x y z || (a x y z && (b1 x y z && b1 x y z))) = true) ∧
        (∀ x y z, (!ap x y z || (a x y z && (b2 x y z && b2 x y z))) = true) := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.and_self]
  constructor
  · intro H
    refine ⟨fun x y z => ?_, fun x y z => ?_⟩
    · rcases H x y z with h | ⟨h1, h2, -⟩
      · exact .inl h
      · exact .inr ⟨h1, h2⟩
    · rcases H x y z with h | ⟨h1, -, h3⟩
      · exact .inl h
      · exact .inr ⟨h1, h3⟩
  · rintro ⟨H1, H2⟩ x y z
    rcases H1 x y z with h | ⟨h1, h2⟩
    · exact .inl h
    rcases H2 x y z with h | ⟨-, h3⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, h3⟩

/-- The questions that the typing of function values consults, sent to others: the shape
questions whose environment and types satisfy `SA` or `SB` to the environment `eS` at `XS` or
`YS`, and the type questions whose environment and types satisfy `TA` or `TB` to `eT` at `XT` or
`YT`. The values asked about are kept, and other questions are left alone. -/
noncomputable def fnMap (P : Program) (SA : Env → List Ty → Prop) (SB : Env → Ty → Prop)
    (eS : Env) (XS : List Ty) (YS : Ty) (TA : Env → List Ty → Prop) (TB : Env → Ty → Prop)
    (eT : Env) (XT : List Ty) (YT : Ty) : Question → Question
  | .have_shapes P' e vs Xs => if P' = P ∧ SA e Xs then .have_shapes P eS vs XS else
      .have_shapes P' e vs Xs
  | .has_shape P' e v Y => if P' = P ∧ SB e Y then .has_shape P eS v YS else .has_shape P' e v Y
  | .have_types P' e vs Xs => if P' = P ∧ TA e Xs then .have_types P eT vs XT else
      .have_types P' e vs Xs
  | .has_type P' e v Y => if P' = P ∧ TB e Y then .has_type P eT v YT else .has_type P' e v Y
  | r => r

/-- `fnMap` relates each question to its image, where it relates the questions it moves. -/
theorem fnMap_rel {R : Question → Question → Prop} (hid : ∀ r, R r r) {P : Program}
    {SA : Env → List Ty → Prop} {SB : Env → Ty → Prop} {eS : Env} {XS : List Ty} {YS : Ty}
    {TA : Env → List Ty → Prop} {TB : Env → Ty → Prop} {eT : Env} {XT : List Ty} {YT : Ty}
    (hSA : ∀ e Xs vs, SA e Xs → R (.have_shapes P e vs Xs) (.have_shapes P eS vs XS))
    (hSB : ∀ e Y v, SB e Y → R (.has_shape P e v Y) (.has_shape P eS v YS))
    (hTA : ∀ e Xs vs, TA e Xs → R (.have_types P e vs Xs) (.have_types P eT vs XT))
    (hTB : ∀ e Y v, TB e Y → R (.has_type P e v Y) (.has_type P eT v YT)) :
    ∀ r, R r (fnMap P SA SB eS XS YS TA TB eT XT YT r) := by
  intro r
  cases r <;> simp only [fnMap] <;> (try split) <;>
    first | exact hid _ | (next h => obtain ⟨rfl, h⟩ := h; first
      | exact hSA _ _ _ h | exact hSB _ _ _ h | exact hTA _ _ _ h | exact hTB _ _ _ h)

mutual
/-- Erasing leaves a type that stands for a closed type: it has no refinements. -/
theorem erase_bound (σ : Id → Option Ty) :
    ∀ {t : Ty}, tyClosed (tsubst σ t) = true → erase t = t
  | .TypeParameter x, _ => by simp [erase]
  | .TupleType ts, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bounds σ h]
  | .SetType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bound σ h]
  | .BagType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bound σ h]
  | .MapType u w, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_bound σ h.1, erase_bound σ h.2]
  | .FunctionType ts u, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_bounds σ h.1, erase_bound σ h.2]
  | .ADTType s ts, h => by
    simp only [tsubst, tyClosed, List.isEmpty_iff] at h
    have : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ ts, h]; rfl)
    subst this
    simp [erase, erase_all]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [erase]
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [tsubst, tyClosed] at h
/-- `erase_bound` of each type. -/
theorem erase_bounds (σ : Id → Option Ty) :
    ∀ {ts : List Ty}, tysClosed (tsubsts σ ts) = true → erase_all ts = ts
  | [], _ => by simp [erase_all]
  | t :: ts, h => by
    simp only [tsubsts, tysClosed, Bool.and_eq_true] at h
    simp [erase_all, erase_bound σ h.1, erase_bounds σ h.2]
end

set_option maxHeartbeats 4000000 in
/-- The definitions of questions of `BRel` agree, with the questions they consult in `BRel`, but
at type parameters, which only ask the typing at the type they are bound to. -/
theorem rel_comm_bound {O : Oracle} (hO : O.Sound) : ∀ q q', BRel q q' →
    (∃ g : Question → Question, (∀ r, BRel r (g r)) ∧
      ∀ qa, O.rhsWith qa q' = O.rhsWith (qa ∘ g) q) ∨
    (∃ g1 g2 : Question → Question, (∀ r, BRel r (g1 r)) ∧ (∀ r, BRel r (g2 r)) ∧
      ∀ qa, O.rhsWith qa q' = (O.rhsWith (qa ∘ g1) q && O.rhsWith (qa ∘ g2) q)) ∨
    ∃ r, (∀ qa, O.rhsWith qa q = O.rhsWith qa r) ∧ BRel r q' ∧ mQ r < mQ q := by
  rintro q q' (rfl | ⟨σ, t2, w2, tenv0, ht, hE, hc, rfl⟩)
  · exact .inl ⟨id, fun r => .inl rfl, fun qa => rfl⟩
  have hid : ∀ r, BRel r (id r) := fun r => .inl rfl
  cases q with
  | has_type P env v T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    have hg := gb_rel hE t2 w2
    simp only [CQ, substQ] at hc
    simp only [substQ]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact .inl ⟨id, hid, fun qa => rfl⟩
    | TypeParameter x =>
      simp only [tsubst] at hc ⊢
      split at hc
      · next u hx =>
        obtain ⟨hb⟩ := hE
        match hb x u hx with
        | @ERsb.mk _ _ _ y t' uenv σ' hl hE' hs =>
          refine .inr (.inr ⟨.has_type P (.Env uenv []) v t', fun qa => ?_, ?_, ?_⟩)
          · exact Oracle.rhsWith_tparam qa (env := .Env tenv w) hl
          · exact .inr ⟨σ', t2, w2, uenv, rfl, hE', by simp [CQ, substQ, hs, hc],
              by simp [substQ, hs]⟩
          · simp only [mQ, tysOf, env_types]; exact lookup_type_size hl
      · simp [tyClosed] at hc
    | TupleType ts =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gb σ tenv t2 w2 (.have_types P (.Env tenv w) vs ts) =
          .have_types P (.Env t2 w2) vs (tsubsts σ ts) := by bmove
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gb σ tenv t2 w2 (.all_have_type P (.Env tenv w) vs u) =
          .all_have_type P (.Env t2 w2) vs (tsubst σ u) := by bmove
      simp only [tsubst, tyClosed] at hc
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_ers hO hE hc, resolve_closed hO t2 hc])
    | BagType u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ xs, gb σ tenv t2 w2 (.bag_has_type P (.Env tenv w) xs u) =
          .bag_has_type P (.Env t2 w2) xs (tsubst σ u) := by bmove
      simp only [tsubst, tyClosed] at hc
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_ers hO hE hc, resolve_closed hO t2 hc])
    | MapType u u' =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      have e1 : ∀ d, gb σ tenv t2 w2 (.has_type P (.Env tenv w) d u') =
          .has_type P (.Env t2 w2) d (tsubst σ u') := by bmove
      have e2 : ∀ xs, gb σ tenv t2 w2 (.map_has_type P (.Env tenv w) xs u u') =
          .map_has_type P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u') := by bmove
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, e2, env_types]
      all_goals (try simp only [resolve_ers hO hE hc.1, resolve_closed hO t2 hc.1,
        resolve_ers hO hE hc.2, resolve_closed hO t2 hc.2])
    | FunctionType ts u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      have e1 : ∀ f, gb σ tenv t2 w2 (.function_has_type P (.Env tenv w) f ts u) =
          .function_has_type P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u) := by bmove
      have e2 : ∀ f, gb σ tenv t2 w2 (.function_terminates P (.Env tenv w) f ts) =
          .function_terminates P (.Env t2 w2) f (tsubsts σ ts) := by bmove
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, e2, env_types]
      all_goals (try simp only [resolve_all_ers hO hE hc.1, resolve_all_closed hO t2 hc.1,
        resolve_ers hO hE (t := .FunctionType ts u) (by simp [tsubst, tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType (tsubsts σ ts) (tsubst σ u))
          (by simp [tyClosed, hc.1, hc.2]), tsubst])
    | ADTType s args =>
      simp only [tsubst, tyClosed, List.isEmpty_iff] at hc
      have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
      subst this
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ f, gb σ tenv t2 w2 (.invariant_holds P f [] tenv v) =
          .invariant_holds P f [] t2 v := by
        intro f; rw [gb_of (by simp [CQ, substQ, tsubsts]) rfl]; simp [substQ, tsubsts]
      have e2 : ∀ vs fields, gb σ tenv t2 w2 (.params_have_types P (.Env [] []) vs fields) =
          .params_have_types P (.Env [] []) vs fields := by
        intros; simp [gb, CQ, substQ]
      simp only [tsubst, tsubsts, Oracle.rhsWith, Function.comp, env_types, bind_types_nil,
        resolve_all_ground hO tenv (rfl : tysGround [] = true),
        resolve_all_ground hO t2 (rfl : tysGround [] = true), e1, e2]
    | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tsubst, tyClosed] at hc
  | has_shape P env v T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    have hg := gb_rel hE t2 w2
    simp only [CQ, substQ] at hc
    simp only [substQ]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact .inl ⟨id, hid, fun qa => rfl⟩
    | TypeParameter x =>
      simp only [tsubst] at hc ⊢
      split at hc
      · next u hx =>
        obtain ⟨hb⟩ := hE
        match hb x u hx with
        | @ERsb.mk _ _ _ y t' uenv σ' hl hE' hs =>
          refine .inr (.inr ⟨.has_shape P (.Env uenv []) v t', fun qa => ?_, ?_, ?_⟩)
          · exact Oracle.rhsWith_hs_tparam qa (env := .Env tenv w) hl
          · exact .inr ⟨σ', t2, w2, uenv, rfl, hE', by simp [CQ, substQ, hs, hc],
              by simp [substQ, hs]⟩
          · simp only [mQ, tysOf, env_types]; exact lookup_type_size hl
      · simp [tyClosed] at hc
    | TupleType ts =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gb σ tenv t2 w2 (.have_shapes P (.Env tenv w) vs ts) =
          .have_shapes P (.Env t2 w2) vs (tsubsts σ ts) := by bmove
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ vs, gb σ tenv t2 w2 (.all_have_shape P (.Env tenv w) vs u) =
          .all_have_shape P (.Env t2 w2) vs (tsubst σ u) := by bmove
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | BagType u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ xs, gb σ tenv t2 w2 (.bag_has_shape P (.Env tenv w) xs u) =
          .bag_has_shape P (.Env t2 w2) xs (tsubst σ u) := by bmove
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | MapType u u' =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      have e1 : ∀ d, gb σ tenv t2 w2 (.has_shape P (.Env tenv w) d u') =
          .has_shape P (.Env t2 w2) d (tsubst σ u') := by bmove
      have e2 : ∀ xs, gb σ tenv t2 w2 (.map_has_shape P (.Env tenv w) xs u u') =
          .map_has_shape P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u') := by bmove
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1, e2]
    | FunctionType ts u =>
      refine .inl ⟨gb σ tenv t2 w2, hg, fun qa => ?_⟩
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      have e1 : ∀ f, gb σ tenv t2 w2 (.function_has_shape P (.Env tenv w) f ts u) =
          .function_has_shape P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u) := by bmove
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_all_ers hO hE hc.1, resolve_all_closed hO t2 hc.1,
        resolve_ers hO hE (t := .FunctionType ts u) (by simp [tsubst, tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType (tsubsts σ ts) (tsubst σ u))
          (by simp [tyClosed, hc.1, hc.2]), tsubst])
    | ADTType s args =>
      simp only [tsubst, tyClosed, List.isEmpty_iff] at hc
      have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
      subst this
      refine .inl ⟨id, hid, fun qa => ?_⟩
      simp only [tsubst, tsubsts, Oracle.rhsWith, Function.comp_id, env_types, bind_types_nil,
        resolve_all_ground hO tenv (rfl : tysGround [] = true),
        resolve_all_ground hO t2 (rfl : tysGround [] = true)]
    | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tsubst, tyClosed] at hc
  | have_types P env vs ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases vs with
    | nil => cases ts <;> rfl
    | cons v vs =>
      cases ts with
      | nil => rfl
      | cons T ts =>
        simp only [CQ, substQ, tsubsts, tysClosed, Bool.and_eq_true] at hc
        have e1 : gb σ tenv t2 w2 (.has_type P (.Env tenv w) v T) =
            .has_type P (.Env t2 w2) v (tsubst σ T) := gb_of (by simp [CQ, substQ, hc.1]) rfl
        have e2 : gb σ tenv t2 w2 (.have_types P (.Env tenv w) vs ts) =
            .have_types P (.Env t2 w2) vs (tsubsts σ ts) :=
          gb_of (by simp [CQ, substQ, hc.2]) rfl
        simp only [tsubsts, Oracle.rhsWith, Function.comp, e1, e2]
  | have_shapes P env vs ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases vs with
    | nil => cases ts <;> rfl
    | cons v vs =>
      cases ts with
      | nil => rfl
      | cons T ts =>
        simp only [CQ, substQ, tsubsts, tysClosed, Bool.and_eq_true] at hc
        have e1 : gb σ tenv t2 w2 (.has_shape P (.Env tenv w) v T) =
            .has_shape P (.Env t2 w2) v (tsubst σ T) := gb_of (by simp [CQ, substQ, hc.1]) rfl
        have e2 : gb σ tenv t2 w2 (.have_shapes P (.Env tenv w) vs ts) =
            .have_shapes P (.Env t2 w2) vs (tsubsts σ ts) :=
          gb_of (by simp [CQ, substQ, hc.2]) rfl
        simp only [tsubsts, Oracle.rhsWith, Function.comp, e1, e2]
  | all_have_type P env vs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [CQ, substQ] at hc
      have e1 : gb σ tenv t2 w2 (.has_type P (.Env tenv w) v T) =
          .has_type P (.Env t2 w2) v (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      have e2 : gb σ tenv t2 w2 (.all_have_type P (.Env tenv w) vs T) =
          .all_have_type P (.Env t2 w2) vs (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | all_have_shape P env vs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [CQ, substQ] at hc
      have e1 : gb σ tenv t2 w2 (.has_shape P (.Env tenv w) v T) =
          .has_shape P (.Env t2 w2) v (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      have e2 : gb σ tenv t2 w2 (.all_have_shape P (.Env tenv w) vs T) =
          .all_have_shape P (.Env t2 w2) vs (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | bag_has_type P env xs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ, substQ] at hc
      have e1 : gb σ tenv t2 w2 (.has_type P (.Env tenv w) x T) =
          .has_type P (.Env t2 w2) x (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      have e2 : gb σ tenv t2 w2 (.bag_has_type P (.Env tenv w) xs T) =
          .bag_has_type P (.Env t2 w2) xs (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | bag_has_shape P env xs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ, substQ] at hc
      have e1 : gb σ tenv t2 w2 (.has_shape P (.Env tenv w) x T) =
          .has_shape P (.Env t2 w2) x (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      have e2 : gb σ tenv t2 w2 (.bag_has_shape P (.Env tenv w) xs T) =
          .bag_has_shape P (.Env t2 w2) xs (tsubst σ T) := gb_of (by simp [CQ, substQ, hc]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2]
  | map_has_type P env xs T U =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, substQ, Bool.and_eq_true] at hc
      have e1 : gb σ tenv t2 w2 (.has_type P (.Env tenv w) k T) =
          .has_type P (.Env t2 w2) k (tsubst σ T) := gb_of (by simp [CQ, substQ, hc.1]) rfl
      have e2 : gb σ tenv t2 w2 (.has_type P (.Env tenv w) v U) =
          .has_type P (.Env t2 w2) v (tsubst σ U) := gb_of (by simp [CQ, substQ, hc.2]) rfl
      have e3 : gb σ tenv t2 w2 (.map_has_type P (.Env tenv w) xs T U) =
          .map_has_type P (.Env t2 w2) xs (tsubst σ T) (tsubst σ U) :=
        gb_of (by simp [CQ, substQ, hc.1, hc.2]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2, e3]
  | map_has_shape P env xs T U =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, substQ, Bool.and_eq_true] at hc
      have e1 : gb σ tenv t2 w2 (.has_shape P (.Env tenv w) k T) =
          .has_shape P (.Env t2 w2) k (tsubst σ T) := gb_of (by simp [CQ, substQ, hc.1]) rfl
      have e2 : gb σ tenv t2 w2 (.has_shape P (.Env tenv w) v U) =
          .has_shape P (.Env t2 w2) v (tsubst σ U) := gb_of (by simp [CQ, substQ, hc.2]) rfl
      have e3 : gb σ tenv t2 w2 (.map_has_shape P (.Env tenv w) xs T U) =
          .map_has_shape P (.Env t2 w2) xs (tsubst σ T) (tsubst σ U) :=
        gb_of (by simp [CQ, substQ, hc.1, hc.2]) rfl
      simp only [Oracle.rhsWith, Function.comp, e1, e2, e3]
  | function_has_type P env f ts u =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    simp only [CQ, substQ, Bool.and_eq_true] at hc
    have hts : tsubsts σ (tsubsts σ ts) = tsubsts σ ts :=
      tsubsts_free σ (tpFrees_ground (grounds_closed hc.1))
    have hu : tsubst σ (tsubst σ u) = tsubst σ u :=
      tsubst_free σ (tpFree_ground (ground_closed hc.2))
    have ea : erase_all (O.resolve_all tenv ts) = tsubsts σ ts := by
      rw [resolve_all_ers hO hE hc.1, erase_bounds σ (by rw [hts]; exact hc.1)]
    have ea' : erase_all (O.resolve_all t2 (tsubsts σ ts)) = tsubsts σ ts := by
      rw [resolve_all_closed hO t2 hc.1, erase_bounds σ (by rw [hts]; exact hc.1)]
    have eb : erase (O.resolve tenv u) = tsubst σ u := by
      rw [resolve_ers hO hE hc.2, erase_bound σ (by rw [hu]; exact hc.2)]
    have eb' : erase (O.resolve t2 (tsubst σ u)) = tsubst σ u := by
      rw [resolve_closed hO t2 hc.2, erase_bound σ (by rw [hu]; exact hc.2)]
    -- The erased questions are in an environment without type bindings, and the question at
    -- `ts` in `tenv`, which may be empty: the closed question asks its erased typing and its
    -- typing in `t2`, each read as both of these.
    have rS : ∀ vs, BRel (.have_shapes P (.Env [] w) vs (tsubsts σ ts))
        (.have_shapes P (.Env [] w2) vs (tsubsts σ ts)) := fun vs =>
      .inr ⟨noS, [], w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubsts_noS, hc.1],
        by simp [substQ, tsubsts_noS]⟩
    have rH : ∀ r, BRel (.has_shape P (.Env [] w) r (tsubst σ u))
        (.has_shape P (.Env [] w2) r (tsubst σ u)) := fun r =>
      .inr ⟨noS, [], w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubst_noS, hc.2],
        by simp [substQ, tsubst_noS]⟩
    have rT : ∀ t vs, BRel (.have_types P (.Env [] w) vs (tsubsts σ ts))
        (.have_types P (.Env t w2) vs (tsubsts σ ts)) := fun t vs =>
      .inr ⟨noS, t, w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubsts_noS, hc.1],
        by simp [substQ, tsubsts_noS]⟩
    have rU : ∀ t r, BRel (.has_type P (.Env [] w) r (tsubst σ u))
        (.has_type P (.Env t w2) r (tsubst σ u)) := fun t r =>
      .inr ⟨noS, t, w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubst_noS, hc.2],
        by simp [substQ, tsubst_noS]⟩
    have rT' : ∀ t vs, BRel (.have_types P (.Env tenv w) vs ts)
        (.have_types P (.Env t w2) vs (tsubsts σ ts)) := fun t vs =>
      .inr ⟨σ, t, w2, tenv, rfl, hE, by simp [CQ, substQ, hc.1], by simp [substQ]⟩
    have rU' : ∀ t r, BRel (.has_type P (.Env tenv w) r u)
        (.has_type P (.Env t w2) r (tsubst σ u)) := fun t r =>
      .inr ⟨σ, t, w2, tenv, rfl, hE, by simp [CQ, substQ, hc.2], by simp [substQ]⟩
    -- The source asks its erased typing, in the environment without type bindings of `w`, and
    -- its typing at `ts` in `tenv`, which is that environment when `tenv` is empty. The closed
    -- question asks its erased typing, in the environment without type bindings of `w2`, and
    -- its typing in `t2`: its definition is that of the source with both typings moved to the
    -- erased typing, and with both moved to the typing in `t2`.
    let g := fun t => fnMap P (fun e Xs => e = .Env [] w ∧ Xs = tsubsts σ ts)
      (fun e Y => e = .Env [] w ∧ Y = tsubst σ u) (.Env [] w2) (tsubsts σ ts) (tsubst σ u)
      (fun e Xs => (e = .Env [] w ∧ Xs = tsubsts σ ts) ∨ (e = .Env tenv w ∧ Xs = ts))
      (fun e Y => (e = .Env [] w ∧ Y = tsubst σ u) ∨ (e = .Env tenv w ∧ Y = u))
      (.Env t w2) (tsubsts σ ts) (tsubst σ u)
    have hg : ∀ t r, BRel r (g t r) := fun t => fnMap_rel (R := BRel) (fun r => .inl rfl)
      (by rintro e Xs vs ⟨rfl, rfl⟩; exact rS vs) (by rintro e Y v ⟨rfl, rfl⟩; exact rH v)
      (by rintro e Xs vs (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact rT t vs
          · exact rT' t vs)
      (by rintro e Y v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact rU t v
          · exact rU' t v)
    refine .inr (.inl ⟨g [], g t2, hg [], hg t2, fun qa => ?_⟩)
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars]
    simp (disch := (intros; simp [g, fnMap])) only [apply_with_comp]
    simp only [ea, ea', eb, eb', g, fnMap, true_and, and_self, true_or, or_true, ↓reduceIte]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact forall_split_and _ _ _ _
  | function_has_shape P env f ts u =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    simp only [CQ, substQ, Bool.and_eq_true] at hc
    have es : ∀ vs, gb σ tenv t2 w2 (.have_shapes P (.Env tenv w) vs ts) =
        .have_shapes P (.Env t2 w2) vs (tsubsts σ ts) := fun vs =>
      gb_of (by simp [CQ, substQ, hc.1]) rfl
    have eh : ∀ r, gb σ tenv t2 w2 (.has_shape P (.Env tenv w) r u) =
        .has_shape P (.Env t2 w2) r (tsubst σ u) := fun r =>
      gb_of (by simp [CQ, substQ, hc.2]) rfl
    simp only [Oracle.rhsWith, Function.comp, es, eh]
    simp (disch := (intros; simp [gb, CQ, substQ, tysOf])) only [apply_with_comp]
  | function_terminates P env f ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    refine .inl ⟨gb σ tenv t2 w2, gb_rel hE t2 w2, fun qa => ?_⟩
    simp only [substQ]
    simp only [CQ, substQ] at hc
    have et : ∀ vs, gb σ tenv t2 w2 (.have_types P (.Env tenv w) vs ts) =
        .have_types P (.Env t2 w2) vs (tsubsts σ ts) := fun vs =>
      gb_of (by simp [CQ, substQ, hc]) rfl
    obtain ⟨a1, a2, a3, a4, a5, ft⟩ := P
    cases ft
    · rfl
    · simp only [Oracle.rhsWith, Function.comp, et]
      simp (disch := (intros; simp [gb, CQ, substQ, tysOf])) only [apply_with_comp]
  | invariant_holds P f args t v =>
    simp only [CQ, substQ, List.isEmpty_iff] at hc
    have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
    subst this
    refine .inl ⟨id, hid, fun qa => ?_⟩
    simp only [substQ, tsubsts, Oracle.rhsWith, Function.comp_id, call_with_tys f t2 t]
  | holds | pi_has_type | pi_terminates | sigma_has_type | params_have_types | prop_holds
  | prop_fails | fails | ext_equal | assumption_holds | assumption_fails => simp [CQ, substQ] at hc

/-- A typing at a type whose type parameters stand for a closed type is the typing at that type,
in any environment. -/
theorem det_has_type_bound {O : Oracle} (hO : O.Sound) {P : Program} {σ : Id → Option Ty}
    {tenv : List TypeBinding} {w : List Binding} {v : Value} {T : Ty} {β : Bool}
    (hE : ERs σ tenv) (hT : tyClosed (tsubst σ T) = true)
    (h : O.Det (.has_type P (.Env tenv w) v T) β) (t2 : List TypeBinding) (w2 : List Binding) :
    O.Det (.has_type P (.Env t2 w2) v (tsubst σ T)) β :=
  det_rel_st BRel mQ (rel_comm_bound hO) h _
    (.inr ⟨σ, t2, w2, tenv, rfl, hE, by simp [CQ, substQ, hT], rfl⟩)

/-! ## Back from closed types -/

/-- Determination back along a relation: the definition of the question `q` related to `q'` is
that of `q'` with answers of questions related to those it consults, or `q` only asks a question
related to `q'` that is smaller by `m`. -/
theorem det_rev_st {O : Oracle} (R : Question → Question → Prop) (m : Question → Nat)
    (hcomm : ∀ q q', R q q' →
      (∀ qa : Question → Bool, ∃ h : Question → Question, (∀ r', R (h r') r') ∧
        O.rhsWith qa q = O.rhsWith (qa ∘ h) q') ∨
      (∀ qa : Question → Bool, ∃ h1 h2 : Question → Question, (∀ r', R (h1 r') r') ∧
        (∀ r', R (h2 r') r') ∧ O.rhsWith qa q = (O.rhsWith (qa ∘ h1) q' && O.rhsWith (qa ∘ h2) q')) ∨
      ∃ r, (∀ qa, O.rhsWith qa q = O.rhsWith qa r) ∧ R r q' ∧ m r < m q)
    {q' : Question} {β : Bool} (h : O.Det q' β) : ∀ q, R q q' → O.Det q β := by
  refine Oracle.Det.induct (fun q' β => ∀ q, R q q' → O.Det q β) ?_ h
  rintro q' β ⟨E, hE, _, hs⟩ q hq
  suffices ∀ n q, m q < n → R q q' → O.Det q β from this _ q (Nat.lt_succ_self _) hq
  intro n
  induction n with
  | zero => intro q h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro q hn hq
  rcases hcomm q q' hq with hc | hc | ⟨r, hr, hrq, hlt⟩
  · exact Oracle.Det.step fun qa hqa => by
      obtain ⟨g, hg, e⟩ := hc qa
      rw [e]
      exact hs (qa ∘ g) fun r' γ er => hqa (g r') γ (hE r' γ er (g r') (hg r'))
  · exact Oracle.Det.step fun qa hqa => by
      obtain ⟨g1, g2, hg1, hg2, e⟩ := hc qa
      rw [e, hs (qa ∘ g1) fun r' γ er => hqa (g1 r') γ (hE r' γ er (g1 r') (hg1 r')),
        hs (qa ∘ g2) fun r' γ er => hqa (g2 r') γ (hE r' γ er (g2 r') (hg2 r'))]
      cases β <;> rfl
  · exact (ih r (by omega) hrq).of_rhs hr


/-- `r'` answered as `b` where it is `a`, and as `k r'` elsewhere. -/
noncomputable def hone (a b : Question) (k : Question → Question) (r' : Question) : Question :=
  if r' = a then b else k r'

theorem hone_of (a b : Question) (k : Question → Question) : hone a b k a = b := by
  simp [hone]

theorem hone_ne {a b r' : Question} {k : Question → Question} (h : r' ≠ a) :
    hone a b k r' = k r' := by
  simp [hone, h]

theorem hone_rel {R : Question → Question → Prop} {a b : Question} {k : Question → Question}
    (hab : R b a) (hk : ∀ r', R (k r') r') : ∀ r', R (hone a b k r') r' := by
  intro r'
  unfold hone
  split
  · next h => subst h; exact hab
  · exact hk r'

set_option hygiene false in
/-- A question at types that stand for closed types, related to its closed question. -/
macro "rrel" : tactic => `(tactic|
  (intros; exact .inr ⟨σ, t2, w2, tenv, rfl, hE,
    by simp_all [CQ, substQ, tsubst, tsubsts, tyClosed, tysClosed],
    by simp [substQ, tsubst, tsubsts]⟩))

/-- Injectivity of a family of questions. -/
macro "finj" : tactic => `(tactic| (intro a b e; simpa using e))

/-- Distinct questions. -/
macro "fne" : tactic => `(tactic| (intros; simp_all))

set_option maxHeartbeats 4000000 in
/-- The definitions of questions of `BRel` agree, with the questions they consult in `BRel`,
read back from the closed questions, but at type parameters, which only ask the typing at the
type they are bound to, in smaller types. -/
theorem rel_comm_bound_rev {O : Oracle} (hO : O.Sound) : ∀ q q', BRel q q' →
    (∀ qa : Question → Bool, ∃ h : Question → Question, (∀ r', BRel (h r') r') ∧
      O.rhsWith qa q = O.rhsWith (qa ∘ h) q') ∨
    (∀ qa : Question → Bool, ∃ h1 h2 : Question → Question, (∀ r', BRel (h1 r') r') ∧
      (∀ r', BRel (h2 r') r') ∧ O.rhsWith qa q = (O.rhsWith (qa ∘ h1) q' && O.rhsWith (qa ∘ h2) q')) ∨
    ∃ r, (∀ qa, O.rhsWith qa q = O.rhsWith qa r) ∧ BRel r q' ∧ mQ r < mQ q := by
  rintro q q' (rfl | ⟨σ, t2, w2, tenv0, ht, hE, hc, rfl⟩)
  · exact .inl fun qa => ⟨id, fun r => .inl rfl, rfl⟩
  have hid : ∀ r, BRel (id r) r := fun r => .inl rfl
  cases q with
  | has_type P env v T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [CQ, substQ] at hc
    simp only [substQ]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact .inl fun qa => ⟨id, hid, rfl⟩
    | TypeParameter x =>
      simp only [tsubst] at hc ⊢
      split at hc
      · next u hx =>
        obtain ⟨hb⟩ := hE
        match hb x u hx with
        | @ERsb.mk _ _ _ y t' uenv σ' hl hE' hs =>
          refine .inr (.inr ⟨.has_type P (.Env uenv []) v t', fun qa => ?_, ?_, ?_⟩)
          · exact Oracle.rhsWith_tparam qa (env := .Env tenv w) hl
          · exact .inr ⟨σ', t2, w2, uenv, rfl, hE', by simp [CQ, substQ, hs, hc],
              by simp [substQ, hs]⟩
          · simp only [mQ, tysOf, env_types]; exact lookup_type_size hl
      · simp [tyClosed] at hc
    | TupleType ts =>
      refine .inl fun qa => ⟨hinv (fun vs => .have_types P (.Env t2 w2) vs (tsubsts σ ts))
        (fun vs => .have_types P (.Env tenv w) vs ts) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ vs, hinv (fun vs => .have_types P (.Env t2 w2) vs (tsubsts σ ts))
          (fun vs => .have_types P (.Env tenv w) vs ts) id
          (.have_types P (.Env t2 w2) vs (tsubsts σ ts)) = .have_types P (.Env tenv w) vs ts :=
        hinv_of (by finj) id
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine .inl fun qa => ⟨hinv (fun vs => .all_have_type P (.Env t2 w2) vs (tsubst σ u))
        (fun vs => .all_have_type P (.Env tenv w) vs u) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ vs, hinv (fun vs => .all_have_type P (.Env t2 w2) vs (tsubst σ u))
          (fun vs => .all_have_type P (.Env tenv w) vs u) id
          (.all_have_type P (.Env t2 w2) vs (tsubst σ u)) = .all_have_type P (.Env tenv w) vs u :=
        hinv_of (by finj) id
      simp only [tsubst, tyClosed] at hc
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_ers hO hE hc, resolve_closed hO t2 hc])
    | BagType u =>
      refine .inl fun qa => ⟨hinv (fun xs => .bag_has_type P (.Env t2 w2) xs (tsubst σ u))
        (fun xs => .bag_has_type P (.Env tenv w) xs u) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ xs, hinv (fun xs => .bag_has_type P (.Env t2 w2) xs (tsubst σ u))
          (fun xs => .bag_has_type P (.Env tenv w) xs u) id
          (.bag_has_type P (.Env t2 w2) xs (tsubst σ u)) = .bag_has_type P (.Env tenv w) xs u :=
        hinv_of (by finj) id
      simp only [tsubst, tyClosed] at hc
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_ers hO hE hc, resolve_closed hO t2 hc])
    | MapType u u' =>
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      refine .inl fun qa => ⟨hinv (fun d => .has_type P (.Env t2 w2) d (tsubst σ u'))
        (fun d => .has_type P (.Env tenv w) d u')
        (hinv (fun xs => .map_has_type P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
          (fun xs => .map_has_type P (.Env tenv w) xs u u') id),
        hinv_rel (by rrel) (hinv_rel (by rrel) hid), ?_⟩
      have e1 : ∀ d, hinv (fun d => .has_type P (.Env t2 w2) d (tsubst σ u'))
          (fun d => .has_type P (.Env tenv w) d u')
          (hinv (fun xs => .map_has_type P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
            (fun xs => .map_has_type P (.Env tenv w) xs u u') id)
          (.has_type P (.Env t2 w2) d (tsubst σ u')) = .has_type P (.Env tenv w) d u' :=
        hinv_of (by finj) _
      have e2 : ∀ xs, hinv (fun d => .has_type P (.Env t2 w2) d (tsubst σ u'))
          (fun d => .has_type P (.Env tenv w) d u')
          (hinv (fun xs => .map_has_type P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
            (fun xs => .map_has_type P (.Env tenv w) xs u u') id)
          (.map_has_type P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u')) =
          .map_has_type P (.Env tenv w) xs u u' :=
        fun xs => (hinv_ne (by fne)).trans (hinv_of (by finj) id xs)
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, e2, env_types]
      all_goals (try simp only [resolve_ers hO hE hc.1, resolve_closed hO t2 hc.1,
        resolve_ers hO hE hc.2, resolve_closed hO t2 hc.2])
    | FunctionType ts u =>
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      refine .inl fun qa => ⟨hinv (fun f => .function_has_type P (.Env t2 w2) f (tsubsts σ ts)
          (tsubst σ u)) (fun f => .function_has_type P (.Env tenv w) f ts u)
        (hinv (fun f => .function_terminates P (.Env t2 w2) f (tsubsts σ ts))
          (fun f => .function_terminates P (.Env tenv w) f ts) id),
        hinv_rel (by rrel) (hinv_rel (by rrel) hid), ?_⟩
      have e1 : ∀ f, hinv (fun f => .function_has_type P (.Env t2 w2) f (tsubsts σ ts)
          (tsubst σ u)) (fun f => .function_has_type P (.Env tenv w) f ts u)
          (hinv (fun f => .function_terminates P (.Env t2 w2) f (tsubsts σ ts))
            (fun f => .function_terminates P (.Env tenv w) f ts) id)
          (.function_has_type P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u)) =
          .function_has_type P (.Env tenv w) f ts u :=
        hinv_of (by finj) _
      have e2 : ∀ f, hinv (fun f => .function_has_type P (.Env t2 w2) f (tsubsts σ ts)
          (tsubst σ u)) (fun f => .function_has_type P (.Env tenv w) f ts u)
          (hinv (fun f => .function_terminates P (.Env t2 w2) f (tsubsts σ ts))
            (fun f => .function_terminates P (.Env tenv w) f ts) id)
          (.function_terminates P (.Env t2 w2) f (tsubsts σ ts)) =
          .function_terminates P (.Env tenv w) f ts :=
        fun f => (hinv_ne (by fne)).trans (hinv_of (by finj) id f)
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, e2, env_types]
      all_goals (try simp only [resolve_all_ers hO hE hc.1, resolve_all_closed hO t2 hc.1,
        resolve_ers hO hE (t := .FunctionType ts u) (by simp [tsubst, tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType (tsubsts σ ts) (tsubst σ u))
          (by simp [tyClosed, hc.1, hc.2]), tsubst])
    | ADTType s args =>
      simp only [tsubst, tyClosed, List.isEmpty_iff] at hc
      have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
      subst this
      refine .inl fun qa => ⟨hinv (fun f => .invariant_holds P f [] t2 v)
        (fun f => .invariant_holds P f [] tenv v) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ f, hinv (fun f => .invariant_holds P f [] t2 v)
          (fun f => .invariant_holds P f [] tenv v) id (.invariant_holds P f [] t2 v) =
          .invariant_holds P f [] tenv v := hinv_of (by finj) id
      have e2 : ∀ vs fields, hinv (fun f => .invariant_holds P f [] t2 v)
          (fun f => .invariant_holds P f [] tenv v) id
          (.params_have_types P (.Env [] []) vs fields) =
          .params_have_types P (.Env [] []) vs fields := fun _ _ => hinv_ne (by fne)
      simp only [tsubst, tsubsts, Oracle.rhsWith, Function.comp, env_types, bind_types_nil,
        resolve_all_ground hO tenv (rfl : tysGround [] = true),
        resolve_all_ground hO t2 (rfl : tysGround [] = true), e1, e2]
    | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tsubst, tyClosed] at hc
  | has_shape P env v T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [CQ, substQ] at hc
    simp only [substQ]
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => exact .inl fun qa => ⟨id, hid, rfl⟩
    | TypeParameter x =>
      simp only [tsubst] at hc ⊢
      split at hc
      · next u hx =>
        obtain ⟨hb⟩ := hE
        match hb x u hx with
        | @ERsb.mk _ _ _ y t' uenv σ' hl hE' hs =>
          refine .inr (.inr ⟨.has_shape P (.Env uenv []) v t', fun qa => ?_, ?_, ?_⟩)
          · exact Oracle.rhsWith_hs_tparam qa (env := .Env tenv w) hl
          · exact .inr ⟨σ', t2, w2, uenv, rfl, hE', by simp [CQ, substQ, hs, hc],
              by simp [substQ, hs]⟩
          · simp only [mQ, tysOf, env_types]; exact lookup_type_size hl
      · simp [tyClosed] at hc
    | TupleType ts =>
      refine .inl fun qa => ⟨hinv (fun vs => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
        (fun vs => .have_shapes P (.Env tenv w) vs ts) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ vs, hinv (fun vs => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
          (fun vs => .have_shapes P (.Env tenv w) vs ts) id
          (.have_shapes P (.Env t2 w2) vs (tsubsts σ ts)) = .have_shapes P (.Env tenv w) vs ts :=
        hinv_of (by finj) id
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | SetType u =>
      refine .inl fun qa => ⟨hinv (fun vs => .all_have_shape P (.Env t2 w2) vs (tsubst σ u))
        (fun vs => .all_have_shape P (.Env tenv w) vs u) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ vs, hinv (fun vs => .all_have_shape P (.Env t2 w2) vs (tsubst σ u))
          (fun vs => .all_have_shape P (.Env tenv w) vs u) id
          (.all_have_shape P (.Env t2 w2) vs (tsubst σ u)) =
          .all_have_shape P (.Env tenv w) vs u :=
        hinv_of (by finj) id
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | BagType u =>
      refine .inl fun qa => ⟨hinv (fun xs => .bag_has_shape P (.Env t2 w2) xs (tsubst σ u))
        (fun xs => .bag_has_shape P (.Env tenv w) xs u) id, hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ xs, hinv (fun xs => .bag_has_shape P (.Env t2 w2) xs (tsubst σ u))
          (fun xs => .bag_has_shape P (.Env tenv w) xs u) id
          (.bag_has_shape P (.Env t2 w2) xs (tsubst σ u)) = .bag_has_shape P (.Env tenv w) xs u :=
        hinv_of (by finj) id
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1]
    | MapType u u' =>
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      refine .inl fun qa => ⟨hinv (fun d => .has_shape P (.Env t2 w2) d (tsubst σ u'))
        (fun d => .has_shape P (.Env tenv w) d u')
        (hinv (fun xs => .map_has_shape P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
          (fun xs => .map_has_shape P (.Env tenv w) xs u u') id),
        hinv_rel (by rrel) (hinv_rel (by rrel) hid), ?_⟩
      have e1 : ∀ d, hinv (fun d => .has_shape P (.Env t2 w2) d (tsubst σ u'))
          (fun d => .has_shape P (.Env tenv w) d u')
          (hinv (fun xs => .map_has_shape P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
            (fun xs => .map_has_shape P (.Env tenv w) xs u u') id)
          (.has_shape P (.Env t2 w2) d (tsubst σ u')) = .has_shape P (.Env tenv w) d u' :=
        hinv_of (by finj) _
      have e2 : ∀ xs, hinv (fun d => .has_shape P (.Env t2 w2) d (tsubst σ u'))
          (fun d => .has_shape P (.Env tenv w) d u')
          (hinv (fun xs => .map_has_shape P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u'))
            (fun xs => .map_has_shape P (.Env tenv w) xs u u') id)
          (.map_has_shape P (.Env t2 w2) xs (tsubst σ u) (tsubst σ u')) =
          .map_has_shape P (.Env tenv w) xs u u' :=
        fun xs => (hinv_ne (by fne)).trans (hinv_of (by finj) id xs)
      simp only [tsubst, Oracle.rhsWith, Function.comp, e1, e2]
    | FunctionType ts u =>
      simp only [tsubst, tyClosed, Bool.and_eq_true] at hc
      refine .inl fun qa => ⟨hinv (fun f => .function_has_shape P (.Env t2 w2) f (tsubsts σ ts)
          (tsubst σ u)) (fun f => .function_has_shape P (.Env tenv w) f ts u) id,
        hinv_rel (by rrel) hid, ?_⟩
      have e1 : ∀ f, hinv (fun f => .function_has_shape P (.Env t2 w2) f (tsubsts σ ts)
          (tsubst σ u)) (fun f => .function_has_shape P (.Env tenv w) f ts u) id
          (.function_has_shape P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u)) =
          .function_has_shape P (.Env tenv w) f ts u :=
        hinv_of (by finj) _
      simp only [tsubst]
      cases v <;> simp (config := {failIfUnchanged := false}) only [Oracle.rhsWith,
        Function.comp, e1, env_types]
      all_goals (try simp only [resolve_all_ers hO hE hc.1, resolve_all_closed hO t2 hc.1,
        resolve_ers hO hE (t := .FunctionType ts u) (by simp [tsubst, tyClosed, hc.1, hc.2]),
        resolve_closed hO t2 (t := .FunctionType (tsubsts σ ts) (tsubst σ u))
          (by simp [tyClosed, hc.1, hc.2]), tsubst])
    | ADTType s args =>
      simp only [tsubst, tyClosed, List.isEmpty_iff] at hc
      have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
      subst this
      refine .inl fun qa => ⟨id, hid, ?_⟩
      simp only [tsubst, tsubsts, Oracle.rhsWith, Function.comp_id, env_types, bind_types_nil,
        resolve_all_ground hO tenv (rfl : tysGround [] = true),
        resolve_all_ground hO t2 (rfl : tysGround [] = true)]
    | RefinementType _ _ _ | PropType | PiType _ _ | SigmaType _ _ =>
      simp [tsubst, tyClosed] at hc
  | have_types P env vs ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases vs with
    | nil => exact .inl fun qa => ⟨id, hid, by cases ts <;> rfl⟩
    | cons v vs =>
      cases ts with
      | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
      | cons T ts =>
        simp only [CQ, substQ, tsubsts, tysClosed, Bool.and_eq_true] at hc
        refine .inl fun qa => ⟨hone (.has_type P (.Env t2 w2) v (tsubst σ T))
          (.has_type P (.Env tenv w) v T) (hone (.have_types P (.Env t2 w2) vs (tsubsts σ ts))
            (.have_types P (.Env tenv w) vs ts) id),
          hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
        simp (disch := simp) only [tsubsts, Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | have_shapes P env vs ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases vs with
    | nil => exact .inl fun qa => ⟨id, hid, by cases ts <;> rfl⟩
    | cons v vs =>
      cases ts with
      | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
      | cons T ts =>
        simp only [CQ, substQ, tsubsts, tysClosed, Bool.and_eq_true] at hc
        refine .inl fun qa => ⟨hone (.has_shape P (.Env t2 w2) v (tsubst σ T))
          (.has_shape P (.Env tenv w) v T) (hone (.have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
            (.have_shapes P (.Env tenv w) vs ts) id),
          hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
        simp (disch := simp) only [tsubsts, Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | all_have_type P env vs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases vs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons v vs =>
      simp only [CQ, substQ] at hc
      refine .inl fun qa => ⟨hone (.has_type P (.Env t2 w2) v (tsubst σ T))
        (.has_type P (.Env tenv w) v T) (hone (.all_have_type P (.Env t2 w2) vs (tsubst σ T))
          (.all_have_type P (.Env tenv w) vs T) id),
        hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
      simp (disch := simp) only [Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | all_have_shape P env vs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases vs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons v vs =>
      simp only [CQ, substQ] at hc
      refine .inl fun qa => ⟨hone (.has_shape P (.Env t2 w2) v (tsubst σ T))
        (.has_shape P (.Env tenv w) v T) (hone (.all_have_shape P (.Env t2 w2) vs (tsubst σ T))
          (.all_have_shape P (.Env tenv w) vs T) id),
        hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
      simp (disch := simp) only [Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | bag_has_type P env xs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases xs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ, substQ] at hc
      refine .inl fun qa => ⟨hone (.has_type P (.Env t2 w2) x (tsubst σ T))
        (.has_type P (.Env tenv w) x T) (hone (.bag_has_type P (.Env t2 w2) xs (tsubst σ T))
          (.bag_has_type P (.Env tenv w) xs T) id),
        hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
      simp (disch := simp) only [Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | bag_has_shape P env xs T =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases xs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons b xs =>
      obtain ⟨x, n⟩ := b
      simp only [CQ, substQ] at hc
      refine .inl fun qa => ⟨hone (.has_shape P (.Env t2 w2) x (tsubst σ T))
        (.has_shape P (.Env tenv w) x T) (hone (.bag_has_shape P (.Env t2 w2) xs (tsubst σ T))
          (.bag_has_shape P (.Env tenv w) xs T) id),
        hone_rel (by rrel) (hone_rel (by rrel) hid), ?_⟩
      simp (disch := simp) only [Oracle.rhsWith, Function.comp, hone_of, hone_ne]
  | map_has_type P env xs T U =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases xs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, substQ, Bool.and_eq_true] at hc
      -- the key and the value may ask the same closed question
      refine .inl fun qa => ⟨hone (.has_type P (.Env t2 w2) k (tsubst σ T))
        (if qa (.has_type P (.Env tenv w) k T) &&
            decide (Question.has_type P (.Env t2 w2) k (tsubst σ T) =
              .has_type P (.Env t2 w2) v (tsubst σ U))
          then .has_type P (.Env tenv w) v U else .has_type P (.Env tenv w) k T)
        (hone (.has_type P (.Env t2 w2) v (tsubst σ U)) (.has_type P (.Env tenv w) v U)
          (hone (.map_has_type P (.Env t2 w2) xs (tsubst σ T) (tsubst σ U))
            (.map_has_type P (.Env tenv w) xs T U) id)),
        hone_rel ?_ (hone_rel (by rrel) (hone_rel (by rrel) hid)), ?_⟩
      · split
        · next h =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.2]; rrel
        · rrel
      · simp only [Oracle.rhsWith, Function.comp]
        by_cases he : Question.has_type P (.Env t2 w2) k (tsubst σ T) =
            .has_type P (.Env t2 w2) v (tsubst σ U)
        · rw [← he, hone_of]
          simp (disch := simp) only [hone_ne, hone_of, id]
          cases hk : qa (.has_type P (.Env tenv w) k T) <;> simp [he, hk]
        · rw [hone_of, hone_ne (Ne.symm he), hone_of]
          simp (disch := simp) only [hone_ne, hone_of, id]
          cases hk : qa (.has_type P (.Env tenv w) k T) <;> simp [he, hk]
  | map_has_shape P env xs T U =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    cases xs with
    | nil => exact .inl fun qa => ⟨id, hid, rfl⟩
    | cons b xs =>
      obtain ⟨k, v⟩ := b
      simp only [CQ, substQ, Bool.and_eq_true] at hc
      refine .inl fun qa => ⟨hone (.has_shape P (.Env t2 w2) k (tsubst σ T))
        (if qa (.has_shape P (.Env tenv w) k T) &&
            decide (Question.has_shape P (.Env t2 w2) k (tsubst σ T) =
              .has_shape P (.Env t2 w2) v (tsubst σ U))
          then .has_shape P (.Env tenv w) v U else .has_shape P (.Env tenv w) k T)
        (hone (.has_shape P (.Env t2 w2) v (tsubst σ U)) (.has_shape P (.Env tenv w) v U)
          (hone (.map_has_shape P (.Env t2 w2) xs (tsubst σ T) (tsubst σ U))
            (.map_has_shape P (.Env tenv w) xs T U) id)),
        hone_rel ?_ (hone_rel (by rrel) (hone_rel (by rrel) hid)), ?_⟩
      · split
        · next h =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.2]; rrel
        · rrel
      · simp only [Oracle.rhsWith, Function.comp]
        by_cases he : Question.has_shape P (.Env t2 w2) k (tsubst σ T) =
            .has_shape P (.Env t2 w2) v (tsubst σ U)
        · rw [← he, hone_of]
          simp (disch := simp) only [hone_ne, hone_of, id]
          cases hk : qa (.has_shape P (.Env tenv w) k T) <;> simp [he, hk]
        · rw [hone_of, hone_ne (Ne.symm he), hone_of]
          simp (disch := simp) only [hone_ne, hone_of, id]
          cases hk : qa (.has_shape P (.Env tenv w) k T) <;> simp [he, hk]
  | function_has_type P env f ts u =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    simp only [CQ, substQ, Bool.and_eq_true] at hc
    have hts : tsubsts σ (tsubsts σ ts) = tsubsts σ ts :=
      tsubsts_free σ (tpFrees_ground (grounds_closed hc.1))
    have hu : tsubst σ (tsubst σ u) = tsubst σ u :=
      tsubst_free σ (tpFree_ground (ground_closed hc.2))
    have ea : erase_all (O.resolve_all tenv ts) = tsubsts σ ts := by
      rw [resolve_all_ers hO hE hc.1, erase_bounds σ (by rw [hts]; exact hc.1)]
    have ea' : erase_all (O.resolve_all t2 (tsubsts σ ts)) = tsubsts σ ts := by
      rw [resolve_all_closed hO t2 hc.1, erase_bounds σ (by rw [hts]; exact hc.1)]
    have eb : erase (O.resolve tenv u) = tsubst σ u := by
      rw [resolve_ers hO hE hc.2, erase_bound σ (by rw [hu]; exact hc.2)]
    have eb' : erase (O.resolve t2 (tsubst σ u)) = tsubst σ u := by
      rw [resolve_closed hO t2 hc.2, erase_bound σ (by rw [hu]; exact hc.2)]
    -- The closed question asks its erased typing and its typing in `t2`, which may be the same
    -- question: they are read back as the erased typing, and as the typing at `ts`.
    have rS : ∀ vs, BRel (.have_shapes P (.Env [] w) vs (tsubsts σ ts))
        (.have_shapes P (.Env [] w2) vs (tsubsts σ ts)) := fun vs =>
      .inr ⟨noS, [], w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubsts_noS, hc.1],
        by simp [substQ, tsubsts_noS]⟩
    have rH : ∀ r, BRel (.has_shape P (.Env [] w) r (tsubst σ u))
        (.has_shape P (.Env [] w2) r (tsubst σ u)) := fun r =>
      .inr ⟨noS, [], w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubst_noS, hc.2],
        by simp [substQ, tsubst_noS]⟩
    have rT : ∀ t vs, BRel (.have_types P (.Env [] w) vs (tsubsts σ ts))
        (.have_types P (.Env t w2) vs (tsubsts σ ts)) := fun t vs =>
      .inr ⟨noS, t, w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubsts_noS, hc.1],
        by simp [substQ, tsubsts_noS]⟩
    have rU : ∀ t r, BRel (.has_type P (.Env [] w) r (tsubst σ u))
        (.has_type P (.Env t w2) r (tsubst σ u)) := fun t r =>
      .inr ⟨noS, t, w2, [], rfl, ers_noS [], by simp [CQ, substQ, tsubst_noS, hc.2],
        by simp [substQ, tsubst_noS]⟩
    have rT' : ∀ t vs, BRel (.have_types P (.Env tenv w) vs ts)
        (.have_types P (.Env t w2) vs (tsubsts σ ts)) := fun t vs =>
      .inr ⟨σ, t, w2, tenv, rfl, hE, by simp [CQ, substQ, hc.1], by simp [substQ]⟩
    have rU' : ∀ t r, BRel (.has_type P (.Env tenv w) r u)
        (.has_type P (.Env t w2) r (tsubst σ u)) := fun t r =>
      .inr ⟨σ, t, w2, tenv, rfl, hE, by simp [CQ, substQ, hc.2], by simp [substQ]⟩
    -- The closed question's erased typing and its typing in `t2`, which are the same question
    -- when `t2` is empty, are both read back as the source's erased typing, and both as its
    -- typing at `ts` in `tenv`.
    let h := fun (eT : Env) (XT : List Ty) (YT : Ty) => fnMap P
      (fun e Xs => e = .Env [] w2 ∧ Xs = tsubsts σ ts)
      (fun e Y => e = .Env [] w2 ∧ Y = tsubst σ u) (.Env [] w) (tsubsts σ ts) (tsubst σ u)
      (fun e Xs => (e = .Env [] w2 ∨ e = .Env t2 w2) ∧ Xs = tsubsts σ ts)
      (fun e Y => (e = .Env [] w2 ∨ e = .Env t2 w2) ∧ Y = tsubst σ u) eT XT YT
    have hS : ∀ e Xs vs, e = .Env [] w2 ∧ Xs = tsubsts σ ts →
        BRel (.have_shapes P (.Env [] w) vs (tsubsts σ ts)) (.have_shapes P e vs Xs) := by
      rintro e Xs vs ⟨rfl, rfl⟩; exact rS vs
    have hH : ∀ e Y v, e = .Env [] w2 ∧ Y = tsubst σ u →
        BRel (.has_shape P (.Env [] w) v (tsubst σ u)) (.has_shape P e v Y) := by
      rintro e Y v ⟨rfl, rfl⟩; exact rH v
    have h1 : ∀ r', BRel (h (.Env [] w) (tsubsts σ ts) (tsubst σ u) r') r' :=
      fnMap_rel (R := fun a b => BRel b a) (fun r => .inl rfl) hS hH
        (by
          rintro e Xs vs ⟨rfl | rfl, rfl⟩
          · exact rT [] vs
          · exact rT t2 vs)
        (by
          rintro e Y v ⟨rfl | rfl, rfl⟩
          · exact rU [] v
          · exact rU t2 v)
    have h2 : ∀ r', BRel (h (.Env tenv w) ts u r') r' :=
      fnMap_rel (R := fun a b => BRel b a) (fun r => .inl rfl) hS hH
        (by
          rintro e Xs vs ⟨rfl | rfl, rfl⟩
          · exact rT' [] vs
          · exact rT' t2 vs)
        (by
          rintro e Y v ⟨rfl | rfl, rfl⟩
          · exact rU' [] v
          · exact rU' t2 v)
    refine .inr (.inl fun qa => ⟨h (.Env [] w) (tsubsts σ ts) (tsubst σ u), h (.Env tenv w) ts u,
      h1, h2, ?_⟩)
    simp only [Oracle.rhsWith, Function.comp, env_types, env_vars]
    simp (disch := (intros; simp [h, fnMap])) only [apply_with_comp]
    simp only [ea, ea', eb, eb', h, fnMap, true_and, and_self, true_or, or_true, ↓reduceIte]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact forall_split_and _ _ _ _
  | function_has_shape P env f ts u =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    simp only [CQ, substQ, Bool.and_eq_true] at hc
    refine .inl fun qa => ⟨hinv (fun vs => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
      (fun vs => .have_shapes P (.Env tenv w) vs ts)
      (hinv (fun r => .has_shape P (.Env t2 w2) r (tsubst σ u))
        (fun r => .has_shape P (.Env tenv w) r u) id),
      hinv_rel (by rrel) (hinv_rel (by rrel) hid), ?_⟩
    have es : ∀ vs, hinv (fun vs => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
      (fun vs => .have_shapes P (.Env tenv w) vs ts)
      (hinv (fun r => .has_shape P (.Env t2 w2) r (tsubst σ u))
        (fun r => .has_shape P (.Env tenv w) r u) id)
        (.have_shapes P (.Env t2 w2) vs (tsubsts σ ts)) = .have_shapes P (.Env tenv w) vs ts :=
      hinv_of (by finj) _
    have eh : ∀ r, hinv (fun vs => .have_shapes P (.Env t2 w2) vs (tsubsts σ ts))
      (fun vs => .have_shapes P (.Env tenv w) vs ts)
      (hinv (fun r => .has_shape P (.Env t2 w2) r (tsubst σ u))
        (fun r => .has_shape P (.Env tenv w) r u) id)
        (.has_shape P (.Env t2 w2) r (tsubst σ u)) = .has_shape P (.Env tenv w) r u :=
      fun r => (hinv_ne (by fne)).trans (hinv_of (by finj) id r)
    simp only [Oracle.rhsWith, Function.comp, es, eh]
    simp (disch := (intros; simp [hinv])) only [apply_with_comp]
  | function_terminates P env f ts =>
    obtain ⟨tenv, w⟩ := env
    simp only [tysOf, env_types, Option.some.injEq] at ht
    subst ht
    simp only [substQ]
    simp only [CQ, substQ] at hc
    refine .inl fun qa => ⟨hinv (fun vs => .have_types P (.Env t2 w2) vs (tsubsts σ ts))
      (fun vs => .have_types P (.Env tenv w) vs ts) id, hinv_rel (by rrel) hid, ?_⟩
    have et : ∀ vs, hinv (fun vs => .have_types P (.Env t2 w2) vs (tsubsts σ ts))
      (fun vs => .have_types P (.Env tenv w) vs ts) id
      (.have_types P (.Env t2 w2) vs (tsubsts σ ts)) = .have_types P (.Env tenv w) vs ts :=
      hinv_of (by finj) id
    obtain ⟨a1, a2, a3, a4, a5, ft⟩ := P
    cases ft
    · rfl
    · simp only [Oracle.rhsWith, Function.comp, et]
      simp (disch := (intros; simp [hinv])) only [apply_with_comp]
  | invariant_holds P f args t v =>
    simp only [CQ, substQ, List.isEmpty_iff] at hc
    have : args = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ args, hc]; rfl)
    subst this
    refine .inl fun qa => ⟨id, hid, ?_⟩
    simp only [substQ, tsubsts, Oracle.rhsWith, Function.comp_id, call_with_tys f t2 t]
  | holds | pi_has_type | pi_terminates | sigma_has_type | params_have_types | prop_holds
  | prop_fails | fails | ext_equal | assumption_holds | assumption_fails => simp [CQ, substQ] at hc

/-- A typing at the closed type that a type stands for, under bindings whose type parameters
stand for their types, is the typing at that type. -/
theorem det_has_type_unbound {O : Oracle} (hO : O.Sound) {P : Program} {σ : Id → Option Ty}
    {tenv : List TypeBinding} {w : List Binding} {v : Value} {T : Ty} {β : Bool}
    (hE : ERs σ tenv) (hT : tyClosed (tsubst σ T) = true) {t2 : List TypeBinding}
    {w2 : List Binding} (h : O.Det (.has_type P (.Env t2 w2) v (tsubst σ T)) β) :
    O.Det (.has_type P (.Env tenv w) v T) β :=
  det_rev_st BRel mQ (rel_comm_bound_rev hO) h _
    (.inr ⟨σ, t2, w2, tenv, rfl, hE, by simp [CQ, substQ, hT], rfl⟩)

end Inox.Local
