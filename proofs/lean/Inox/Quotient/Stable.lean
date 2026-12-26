/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Respect
public import Inox.Quotient.Decide
public import Inox.Quotient.Exists
public import Inox.Quotient.Match
import all Inox.Semantics

@[expose] public section


/-!
# Equivalent function values obey the discipline alike

The rules of a table of declarations give a function the same types at type arguments that match
(`Decls.stable`), and equivalent values are representations alike (`respRep_typed`). So the values
equivalent to one that obeys the discipline do (`disciplined_ev`), and the oracle of `Exists.lean`
admits all of them or none.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.Equivalent Inox.Semantics.Intended

section
variable {O : Oracle} {P : Program}

/-- Type arguments that match give the parameters of a function the same types. -/
theorem sameTys_pair (hO : O.SoundRest) {ta tb tys : List TypeBinding} {rho ps : List IdPair}
    {xs : List Id} {ts us : List Ty} (h : pair_types ta tb rho ts us = some ps)
    (hT : SameTys O (bind_types xs ts ta) tys)
    (hs : ∀ x, simpleT (O.resolve tys (.TypeParameter x)) = true) :
    SameTys O (bind_types xs us tb) tys := by
  intro t
  rw [← hT t]
  simp only [SameTys, soundRest_resolve_eq hO] at hT hs ⊢
  exact (resolve_congr (fun x => bind_resolve h fun _ => by rw [hT]; exact hs x) _).1 t
    (Nat.lt_succ_self _)

/-- The declared types are at type arguments without refinements, and no template is declared. -/
def Decls.flat (dc : Decls) : Bool := dc.exps.isEmpty && dc.sigs.all fun s => simpleA s.θ

/-- The rules of declarations at type arguments without refinements give the functions the same
types at type arguments that match. -/
theorem Decls.stable {dc : Decls} (hO : O.SoundRest) (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w) :
    (dc.rules P O).Stable P := by
  simp only [Decls.flat, Bool.and_eq_true] at hf
  have key : ∀ {law f g xs params ptypes r body tys tys' rho ps tps tps' Ts U},
      lookup_fun (funs P) f = .Ok (.FunDef g xs params ptypes r body) →
      pair_types tys tys' rho tps tps' = some ps → dc.Has P O law f (bind_types xs tps tys) Ts U →
        dc.Has P O law f (bind_types xs tps' tys') Ts U := by
    intro law f g xs params ptypes r body tys tys' rho ps tps tps' Ts U _ hp ⟨s, hm, h1, h2, h3, h4, h5⟩
    refine ⟨s, hm, h1, h2, h3, h4, sameTys_pair hO hp h5 fun x => ?_⟩
    rw [soundRest_resolve_eq hO]
    exact bind_simple (List.all_eq_true.1 hf.2 s hm)
  refine ⟨key, key, fun {tys tys' rho ps as bs Γ Γ' Ts} hp _ h => ?_,
    fun h => by simp [Decls.rules, List.isEmpty_iff.1 hf.1] at h, hn⟩
  simp only [Decls.rules, soundRest_resolve_all_eq hO] at h ⊢
  rw [pair_params_eq hp h.2.1]
  exact h

/-! ## Representations -/

/-- Equivalent values have the same types. -/
theorem has_type_ev (hT : O.Answered) {env : Env} {v w : Value} {t : Ty}
    (h : equiv_value v w = true) : O.has_type P env v t = O.has_type P env w t := by
  obtain ⟨tys, vs⟩ := env
  obtain ⟨ps, hp, hd⟩ := refl_type (TEq.self tys) Diag.nil t
  exact qe_eq hT.respecting (q := .has_type P _ v t) (q' := .has_type P _ w t)
    (.has_type h ⟨tys, tys, vs, vs, [], rfl, rfl, ps, hp, Rel.same hd fun x => lookup_refl vs x fun v _ => eqv_refl v⟩)

/-- Equivalent values are representations alike, for those of the types of the quotients. -/
theorem respRep_typed {C : List Ty → Prop} (hT : O.Answered) : RespRep P (TypedRep C O P) where
  rep := by
    rintro f θ v w h ⟨hC, c, env, s, args, h1, h2⟩
    exact ⟨hC, c, env, s, args, h1, by
      rw [← has_type_ev hT (ev_adt (c := c) (tps := θ) (vs := [v]) (ws := [w]) (by
        simpa only [EVs, values_cons, equiv_values, Bool.and_true] using h))]; exact h2⟩
  sort := by
    rintro f θ v ⟨-, c, -, -, -, h, -⟩
    exact ⟨c, h⟩

/-! ## Function values -/

/-- The function values equivalent to one that obeys the discipline obey it. -/
theorem disciplined_ev {E : Bool → Id → Bool} {D : Rules} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} (hO : O.Sound) (hR : O.Respects)
    (hL : Laws O P Rep) (hs : RespRep P Rep) (hr : ∀ tys, Te tys tys) (hS : D.Stable P) {T : Ty}
    {v w : Value} (h : Disciplined E D O P Rep Te T v) (hw : equiv_value v w = true) :
    Disciplined E D O P Rep Te T w :=
  let ⟨ts, u, h1, h2⟩ := h
  ⟨ts, u, h1, r_ev hR hO hL hs hr hS h2 hw⟩

end

/-- For the rules of declarations at type arguments without refinements, where the laws hold
whatever closures the oracle admits and the discipline doesn't hang on these, some oracle admits
exactly the closures that obey its discipline. -/
theorem exists_admits_iff {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hf : dc.flat = true)
    (hn : ∀ {Ts U v w}, dc.fn Ts U v → equiv_value v w = true → dc.fn Ts U w)
    {Rep : Oracle → Id → List Ty → Value → Prop}
    (hL : ∀ a, Admission P a → Laws (admitting a) P (Rep (admitting a)))
    (hs : ∀ a, Admission P a → RespRep P (Rep (admitting a)))
    (hi : ∀ a a', Admission P a → Admission P a' → ∀ T v,
      DisciplinedWith E (dc.rules P) P Rep SameTys a T v →
        DisciplinedWith E (dc.rules P) P Rep SameTys a' T v) :
    ∃ a, Admission P a ∧ ∀ T v, (admitting a).admits P T v = true ↔
      DisciplinedWith E (dc.rules P) P Rep SameTys a T v := by
  refine ⟨_, disciplinedAnswers_ok E (dc.rules P) P Rep SameTys, fun T v =>
    disciplinedAnswers_iff E (dc.rules P) P _ SameTys (fun a a' h h' v => hi a a' h h' T v)
      (fun a ha v w hw h => ?_) v⟩
  exact disciplined_ev ha.sound ha.respects (hL a ha) (hs a ha)
    (fun _ _ => rfl) (Decls.stable ha.sound.toSoundRest hf hn) h hw

end Inox.Quotient
