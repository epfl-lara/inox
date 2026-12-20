import Inox.Joined.LamTy
import Inox.Joined.LamSame
import Inox.SameClosures

/-!
# Closures whose class applies alike

A closure of a lambda of integer and Boolean parameters whose body gives integers or Booleans,
where the variables that it captures are integers, Booleans, or functions of integers and
Booleans to integers or Booleans, is of `SafeClass`: the values of its class (`Same`) apply
alike, because evaluation respects the class (`apply_same`) and a scalar is alone in its class.
Outside programs that compare functions, `lamCode` then codes the whole class alike, so the
closures of one lambda that capture values of one class have one code.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Equivalent


variable {O : Oracle} {P : Program}

/-- Values that Inox types at integer and Boolean types are integers and Booleans. -/
theorem ibv_of_have_types (hO : O.Sound) (env : Env) : ∀ {xs : List Value} {As : List Ty},
    (∀ T ∈ As, intOrBool T = true) → O.have_types P env xs As = true → List.Forall₂ IBV As xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; cases h
  | _ :: _, [], _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; cases h
  | x :: xs, T :: As, hA, h => by
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env (intOrBool_base hA))] at h
    simp only [Bool.and_eq_true] at h
    have hT := hA T List.mem_cons_self
    refine .cons ?_ (ibv_of_have_types hO env (fun U hU => hA U (List.mem_cons_of_mem _ hU)) h.2)
    have h1 := h.1
    cases T <;> simp [intOrBool] at hT <;>
      (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h1; cases x <;> simp_all [IBV])

/-- A type whose erasure is an integer or a Boolean type is one, without its refinements. -/
theorem baseTy_of_erase : ∀ {T : Ty}, intOrBool (erase T) = true → baseTy T = erase T
  | .RefinementType _ U _, h => by
    rw [erase] at h ⊢; rw [baseTy]; exact baseTy_of_erase h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, intOrBool] at h

/-- Arguments that are integers and Booleans of the erased types `Ts` bound to the parameters
`ids` give values of their types to the variables of `ibCtx ids Ts ++ Γ`. -/
theorem ibEnv_bindV {Γ : List (Id × Ty)} {vs : List Binding} (hE : IBEnv Γ vs) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts → bind_all ids xs = .Ok bs →
        IBEnv (ibCtx ids Ts ++ Γ) (append_env bs vs)
  | [], [], [], bs, _, hb => by
    rw [bind_all] at hb; cases hb; simpa [ibCtx, append_env] using hE
  | [], _ :: _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb => by simp [bind_all] at hb
  | x :: ids, v :: xs, T :: Ts, bs, .cons hv hr, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      exact ibEnv_cons (ibEnv_bindV hE hr hbs) x fun _ => hv
    · cases hb
    · cases hb

/-- Integers and Booleans of the erased types `Ts` are of the types `Ts` without refinements. -/
theorem ibv_baseTy : ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ erase_all Ts, intOrBool T = true) →
    List.Forall₂ IBV (erase_all Ts) xs → List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts
  | [], [], _, _ => .nil
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | x :: xs, T :: Ts, hA, h => by
    simp only [erase_all] at hA h
    cases h with
    | cons h1 h2 =>
      have hT := hA _ List.mem_cons_self
      refine .cons (by rw [baseTy_of_erase hT]; exact h1)
        (ibv_baseTy (fun U hU => hA U (List.mem_cons_of_mem _ hU)) h2)

theorem eraseAll_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => by simp [erase_all]
  | T :: Ts => by simp [erase_all, eraseAll_length Ts]

theorem ib_erase_all : ∀ l : List Ty, (∀ T ∈ l, intOrBool T = true) →
    ∀ T ∈ erase_all l, intOrBool T = true
  | [], _, T, hT => by simp [erase_all] at hT
  | U :: l, h, T, hT => by
    simp only [erase_all, List.mem_cons] at hT
    rcases hT with rfl | hT
    · have := h U List.mem_cons_self
      cases U <;> simp_all [intOrBool, erase]
    · exact ib_erase_all l (fun V hV => h V (List.mem_cons_of_mem _ hV)) T hT

/-- Values of one class have parameters of the same types, where these are of `BaseTy`. -/
theorem same_ptypes (hO : O.Sound) {As : List Ty} (hAs : ∀ T ∈ As, BaseTy T) {v w : Value}
    (h : Same v w) : ptypes O v = some As ↔ ptypes O w = some As := by
  induction h with
  | step h => exact ev_ptypes hO h hAs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A value of parameters of integer and Boolean types whose applications to arguments of these
types give scalars is of `SafeClass`. -/
theorem safeClass_of_scalar (hO : O.Sound) (hR : O.Respects) {v : Value} {As : List Ty}
    (hA : ∀ T ∈ As, intOrBool T = true) (hp : ptypes O v = some As)
    (hs : ∀ n xs r, O.have_types P noEnv xs As = true → apply O P true n v xs = .Ok r →
      scalar r = true) : SafeClass O P v := by
  refine ⟨As, hA, hp, fun w hw => ⟨(same_ptypes hO (intOrBool_base hA) hw).1 hp,
    fun xs hxs r => ⟨fun ⟨n, h⟩ => ⟨n, ?_⟩, fun ⟨n, h⟩ => ⟨n, ?_⟩⟩⟩⟩
  · exact (apply_same hR n hw (Sames.refl xs)).scalar h (hs n xs r hxs h)
  · obtain ⟨r', h', hrr⟩ := (apply_same (P := P) hR n hw.symm (Sames.refl xs)).rr.ok h
    rw [h', Inox.Classes.Same.scalar hrr.symm (hs n xs r' hxs h')]

/-- Outside programs that compare functions, values of one class code alike when one of them is
of `SafeClass`. -/
theorem lamCode_same (hE : ¬IsExt P) {u w : Value} (hS : SafeClass O P u) (h : Same u w) :
    lamCode O P u = lamCode O P w := by
  have hu : SafeClass O P (lamNorm P u) := hS.same (same_lamNorm P u)
  have hw : SafeClass O P (lamNorm P w) := hS.same (h.trans (same_lamNorm P w))
  simp only [lamCode, linkCode, hE, false_and, ite_false, ite_eq_left hu, ite_eq_left hw]
  rw [Inox.Classes.classCode_eq_iff.2
    ((same_lamNorm P u).symm.trans (h.trans (same_lamNorm P w)))]

/-- A closure of a lambda of `ibTy` whose parameters are integers and Booleans, where the
variables that it captures have values of their types (`IBEnv`, `IBFEnv`), is of `SafeClass`. -/
theorem safeClass_lam (hO : O.Sound) (hR : O.Respects) {Γ : List (Id × Ty)} {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {vs : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U))
    (hE : IBEnv Γ vs) (hF : IBFEnv O O.answer P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) :
    SafeClass O P (.ClosureV ps b (.Env [] vs)) := by
  have hA : ∀ T ∈ erase_all (param_types ps), intOrBool T = true := ib_erase_all _ hpi
  refine safeClass_of_scalar hO hR hA (by simp [ptypes, env_types, resolve_all_empty hO]) ?_
  intro n xs r hxs hr
  have hib := ibv_of_have_types hO noEnv hA hxs
  rw [hpe] at hA hib
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    have hpv := eval_primTy hU (ibEnv_bindV hE (ibv_baseTy hA hib) hbs)
      (ibfEnv_bind hF hTs (by rw [(List.Forall₂.length_eq hib).symm, eraseAll_length])
        hbs) (by rw [eval_with_answer]; exact hr)
    generalize baseTy U = B at hpv
    cases B <;> cases r <;> simp_all [IBV, scalar]
  · cases hr
  · cases hr

end Inox.Joined
