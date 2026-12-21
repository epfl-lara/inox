import Inox.Joined.LamSafe
import Inox.Joined.PropCodes

/-!
# Codes of closures that capture functions, in programs that compare functions

In a program that compares functions by their values, `lamCode` codes closures of integer and
Boolean parameters with integer or Boolean values by their values (`arep`). A value of the code of
such a closure has its values (`ext_decode_agrees`), and eventually its results at integers and
Booleans (`ext_decode_ib`). The closures of a lambda whose body is of `ibTy` give integers or
Booleans there (`lam_ib_result`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The values of a closure of a lambda of `ibTy` at integers and Booleans of the types of its
parameters are of the type of its body. -/
theorem lam_ib_result (hO : O.Sound) {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {vs : List Binding} {F : List (Id × List Ty × Ty)}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b F = some (baseTy U))
    (hE : IBEnv Γ vs) (hF : IBFEnv O O.answer P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    {xs : List Value} (hxs : O.have_types P noEnv xs (erase_all (param_types ps)) = true)
    {n : Int} {r : Value} (hr : apply O P true n (.ClosureV ps b (.Env [] vs)) xs = .Ok r)
    (hFk : ibFunsOk P F = true := by first | exact ibFuns_ok _ | rfl) :
    IBV (baseTy U) r := by
  have hA := ib_erase_all _ hpi
  have hib := ibv_of_have_types hO noEnv hA hxs
  rw [hpe] at hA hib
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    exact eval_primTyF (ibCalls_of_ok hFk _ _ le_rfl) hU (ibEnv_bindV hE (ibv_baseTy hA hib) hbs)
      (ibfEnv_bind hF hTs (by rw [(List.Forall₂.length_eq hib).symm, eraseAll_length]) hbs)
      (by rw [eval_with_answer]; exact hr)
  · cases hr
  · cases hr

/-- Integer and Boolean arguments of the erased types of the parameters of a closure of integer
and Boolean parameters are of the types `Ts` without refinements. -/
theorem args_ib (hO : O.Sound) {ps : List Param} {Ts : List Ty}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts) {xs : List Value}
    (hxs : O.have_types P noEnv xs (erase_all (param_types ps)) = true) :
    List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts := by
  have hA := ib_erase_all _ hpi
  have hib := ibv_of_have_types hO noEnv hA hxs
  rw [hpe] at hA hib
  exact ibv_baseTy hA hib

/-- In a program that compares functions by their values, a value of the code of a closure of
`ABase` has the values of the closure at the arguments of its types. -/
theorem ext_decode_agrees (hO : O.Sound) (hE : IsExt P) {As : List Ty} {w d : Value}
    (hw : ABase O P As w) (h : lamCode O P d = lamCode O P w) :
    ptypes O d = some As ∧ ∀ xs, O.have_types P noEnv xs As = true → ∀ a,
      Inox.Bridge.Has O P d xs a ↔ Inox.Bridge.Has O P w xs a := by
  have hwn := lamNorm_abase hO hw
  have hcw : lamCode O P w = 2 * Inox.Countable.valueCode (arep O P (lamNorm P w)) + 1 := by
    unfold lamCode linkCode; rw [ite_eq_left ⟨hE, As, hwn⟩]
  by_cases hd : IsExt P ∧ ∃ As', ABase O P As' (lamNorm P d)
  · obtain ⟨-, As', hdn⟩ := hd
    have hcd : lamCode O P d = 2 * Inox.Countable.valueCode (arep O P (lamNorm P d)) + 1 := by
      unfold lamCode linkCode; rw [ite_eq_left ⟨hE, As', hdn⟩]
    have harep : arep O P (lamNorm P d) = arep O P (lamNorm P w) :=
      Inox.Countable.valueCode_inj (by omega)
    have hs : ASame O P (lamNorm P w) (lamNorm P d) :=
      (arep_same hO hwn).trans (harep ▸ (arep_same hO hdn).symm)
    have hag : AgreesAt O P As (lamNorm P w) (lamNorm P d) :=
      (asame_agrees hO hwn hs).1 ⟨hwn.2.1, fun _ _ _ => Iff.rfl⟩
    refine ⟨(ptypes_lamNorm P d).symm.trans hag.1, fun xs hxs a => ?_⟩
    exact (apply_lamNorm hO P d xs a).trans ((hag.2 xs hxs a).symm.trans
      (apply_lamNorm hO P w xs a).symm)
  · exfalso
    have hcd : lamCode O P d = linkCode O P (lamNorm P d) := rfl
    unfold linkCode at hcd
    rw [ite_eq_right hd] at hcd
    split at hcd <;> (try simp only [vcode] at hcd) <;> omega

theorem ib_of_ibv : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → ∀ T ∈ As, intOrBool T = true
  | [], [], .nil, _, hT => by cases hT
  | T :: As, x :: xs, .cons h1 h2, U, hU => by
    rcases List.mem_cons.mp hU with rfl | hU
    · cases U <;> cases x <;> simp_all [IBV, intOrBool]
    · exact ib_of_ibv h2 U hU

/-- Integers and Booleans of integer and Boolean types are of these types for Inox. -/
theorem have_types_of_ibv (hO : O.Sound) (env : Env) : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → O.have_types P env xs As = true
  | [], [], .nil => by rw [hO.have_types _ _ _ _ (by wf_leaf)]
  | T :: As, x :: xs, .cons h1 h2 => by
    have hA : ∀ U ∈ T :: As, intOrBool U = true := ib_of_ibv (.cons h1 h2)
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env (intOrBool_base hA))]
    simp only [Bool.and_eq_true]
    refine ⟨?_, have_types_of_ibv hO env h2⟩
    rw [hO.has_type _ _ _ _ (by cases T <;> cases x <;> simp_all [IBV] <;> wf_leaf)]
    cases T <;> cases x <;> simp_all [IBV]

/-- In a program that compares functions by their values, a value of the code of a closure of
`ABase` whose results at integers and Booleans are of an integer or Boolean type has results of
that type, and eventually the results of the closure, and the other way around. -/
theorem ext_decode_ib (hO : O.Sound) (hE : IsExt P) {Ts : List Ty} {U : Ty} {w d : Value}
    (hw : ABase O P Ts w)
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n w xs = .Ok r → IBV U r)
    (h : lamCode O P d = lamCode O P w) :
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n d xs = .Ok r → IBV U r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n w xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m d xs = .Ok r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n d xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m w xs = .Ok r) := by
  obtain ⟨-, hag⟩ := ext_decode_agrees hO hE hw h
  have ev : ∀ {f : Value} {xs : List Value} {r : Value}, Inox.Bridge.Has O P f xs r →
      ∃ N, ∀ m, N ≤ m → apply O P true m f xs = .Ok r := fun ⟨N, hN⟩ =>
    ⟨N, fun m hm => (apply_mono_all hO hm _ _).ok hN⟩
  refine ⟨fun n xs r hxs hr => ?_, fun n xs r hxs hr => ?_, fun n xs r hxs hr => ?_⟩
  · obtain ⟨m, hm⟩ := (hag xs (have_types_of_ibv hO noEnv hxs) r).1 ⟨n, hr⟩
    exact hF m xs r hxs hm
  · exact ev ((hag xs (have_types_of_ibv hO noEnv hxs) r).2 ⟨n, hr⟩)
  · exact ev ((hag xs (have_types_of_ibv hO noEnv hxs) r).1 ⟨n, hr⟩)

end Inox.Joined
