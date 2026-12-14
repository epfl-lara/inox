import Inox.Joined.LamCongr
import Inox.Joined.PropCodes

/-!
# Codes of closures that capture functions, in programs that compare functions

In a program that compares functions by their values, `lamCode` codes closures of integer and
Boolean parameters with integer or Boolean values by their values (`arep`). A value of the code of
such a closure has its values (`ext_decode_agrees`), and the closures of a lambda of `ibTyS` that
capture function values of the same values have the same values (`apply_ib_congr`), so they have
the same code (`lamCode_ib_congr`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The closures of a lambda of `ibTyS` that capture environments of `IBRel` eventually have the
values of the first at integers and Booleans of the types of its parameters. -/
theorem apply_ib_congr (hO : O.Sound) {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {vs1 vs2 : List Binding}
    (hU : ibTyS (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U))
    (hE : IBEnv Γ vs1) (hF : IBFEnv O P Γ vs1) (hR : IBRel O P Γ vs1 vs2)
    (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) {xs : List Value}
    (hxs : List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts) {n : Int} {r : Value}
    (h : apply O P n (.ClosureV ps b (.Env [] vs1)) xs = .Ok r) :
    ∃ N, ∀ m, N ≤ m → apply O P m (.ClosureV ps b (.Env [] vs2)) xs = .Ok r := by
  have hl : xs.length = Ts.length := List.Forall₂.length_eq hxs
  rw [apply] at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i bs hbs
      obtain ⟨N, hN⟩ := ib_congr_s hO _ b (Nat.lt_succ_self _) _ _ hU [] _ _
        (ibEnv_bindV hE hxs hbs) (ibfEnv_bind hF hTs hl hbs) (ibRel_bind hR hTs hl hbs) _ r h
      refine ⟨max (N + 1) 1, fun m hm => ?_⟩
      rw [apply, dif_neg (by omega), hbs]
      exact hN (m - 1) (by omega)
    · cases h
    · cases h

/-- The values of a closure of a lambda of `ibTy` at integers and Booleans of the types of its
parameters are of the type of its body. -/
theorem lam_ib_result (hO : O.Sound) {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {vs : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U))
    (hE : IBEnv Γ vs) (hF : IBFEnv O P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    {xs : List Value} (hxs : O.have_types P noEnv xs (erase_all (param_types ps)) = true)
    {n : Int} {r : Value} (hr : apply O P n (.ClosureV ps b (.Env [] vs)) xs = .Ok r) :
    IBV (baseTy U) r := by
  have hA := ib_erase_all _ hpi
  have hib := ibv_of_have_types hO noEnv hA hxs
  rw [hpe] at hA hib
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    exact eval_primTy hU (ibEnv_bindV hE (ibv_baseTy hA hib) hbs)
      (ibfEnv_bind hF hTs (by rw [(List.Forall₂.length_eq hib).symm, eraseAll_length]) hbs) hr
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
    unfold lamCode linkCode; rw [if_pos ⟨hE, As, hwn⟩]
  by_cases hd : IsExt P ∧ ∃ As', ABase O P As' (lamNorm P d)
  · obtain ⟨-, As', hdn⟩ := hd
    have hcd : lamCode O P d = 2 * Inox.Countable.valueCode (arep O P (lamNorm P d)) + 1 := by
      unfold lamCode linkCode; rw [if_pos ⟨hE, As', hdn⟩]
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
    rw [if_neg hd] at hcd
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
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P n w xs = .Ok r → IBV U r)
    (h : lamCode O P d = lamCode O P w) :
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P n d xs = .Ok r → IBV U r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P n w xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P m d xs = .Ok r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P n d xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P m w xs = .Ok r) := by
  obtain ⟨-, hag⟩ := ext_decode_agrees hO hE hw h
  have ev : ∀ {f : Value} {xs : List Value} {r : Value}, Inox.Bridge.Has O P f xs r →
      ∃ N, ∀ m, N ≤ m → apply O P m f xs = .Ok r := fun ⟨N, hN⟩ =>
    ⟨N, fun m hm => (apply_mono_all hO hm _ _).ok hN⟩
  refine ⟨fun n xs r hxs hr => ?_, fun n xs r hxs hr => ?_, fun n xs r hxs hr => ?_⟩
  · obtain ⟨m, hm⟩ := (hag xs (have_types_of_ibv hO noEnv hxs) r).1 ⟨n, hr⟩
    exact hF m xs r hxs hm
  · exact ev ((hag xs (have_types_of_ibv hO noEnv hxs) r).2 ⟨n, hr⟩)
  · exact ev ((hag xs (have_types_of_ibv hO noEnv hxs) r).1 ⟨n, hr⟩)

/-- In a program that compares functions by their values, the closures of a lambda of `ibTyS`
of integer and Boolean parameters that capture environments of `IBRel` either way have the same
code. -/
theorem lamCode_ib_congr (hO : O.Sound) (hX : IsExt P) {Γ : List (Id × Ty)} {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {vs1 vs2 : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTyS (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U))
    (hE1 : IBEnv Γ vs1) (hF1 : IBFEnv O P Γ vs1) (hE2 : IBEnv Γ vs2) (hF2 : IBFEnv O P Γ vs2)
    (hR12 : IBRel O P Γ vs1 vs2) (hR21 : IBRel O P Γ vs2 vs1)
    (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) :
    lamCode O P (.ClosureV ps b (.Env [] vs1)) = lamCode O P (.ClosureV ps b (.Env [] vs2)) := by
  have hA := ib_erase_all _ hpi
  have hU' := ibTyS_ibTy hU
  have hab : ∀ vs, IBEnv Γ vs → IBFEnv O P Γ vs →
      ABase O P (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs)) := by
    intro vs hE hF
    refine ⟨hA, by simp [ptypes, env_types, resolve_all_empty hO], fun xs hxs a ⟨n, ha⟩ => ?_⟩
    have := lam_ib_result hO hpi hpe hU' hE hF hTs hxs ha
    generalize baseTy U = B at this
    cases B <;> cases a <;> simp_all [IBV, BaseV]
  have has : ∀ vs vs', IBEnv Γ vs → IBFEnv O P Γ vs → IBRel O P Γ vs vs' → ∀ xs,
      O.have_types P noEnv xs (erase_all (param_types ps)) = true → ∀ a,
      Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a →
      Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs')) xs a := by
    intro vs vs' hE hF hR xs hxs a ⟨n, ha⟩
    obtain ⟨N, hN⟩ := apply_ib_congr hO hU hE hF hR hTs (args_ib hO hpi hpe hxs) ha
    exact ⟨N, hN N le_rfl⟩
  have alike : ∀ vs vs', IBEnv Γ vs → IBFEnv O P Γ vs → IBEnv Γ vs' → IBFEnv O P Γ vs' →
      IBRel O P Γ vs vs' → IBRel O P Γ vs' vs →
      Alike O P noEnv (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs))
        (.ClosureV ps b (.Env [] vs')) := by
    intro vs vs' hE hF hE' hF' hR hR' xs hxs
    by_cases hx : ∃ a, Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a
    · obtain ⟨a, ha⟩ := hx
      exact .inr ⟨a, a, ha, has vs vs' hE hF hR xs hxs a ha,
        (value_eq_base' hO ((hab vs hE hF).2.2 xs hxs a ha) a).2 rfl⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩,
        fun a ha => hx ⟨a, has vs' vs hE' hF' hR' xs hxs a ha⟩⟩
  have h1 := hab vs1 hE1 hF1
  have h2 := hab vs2 hE2 hF2
  have hs : ASame O P (lamNorm P (.ClosureV ps b (.Env [] vs1)))
      (lamNorm P (.ClosureV ps b (.Env [] vs2))) :=
    .step ⟨_, lamNorm_abase hO h1, lamNorm_abase hO h2,
      alike_lamNorm hO (alike vs1 vs2 hE1 hF1 hE2 hF2 hR12 hR21),
      alike_lamNorm hO (alike vs2 vs1 hE2 hF2 hE1 hF1 hR21 hR12)⟩
  unfold lamCode linkCode
  rw [if_pos ⟨hX, _, lamNorm_abase hO h1⟩, if_pos ⟨hX, _, lamNorm_abase hO h2⟩, arep_eq hs]

end Inox.Joined
