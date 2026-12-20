import Inox.Joined.LamTREval
import Inox.Joined.LamFCongr

/-!
# Lambdas whose bodies type check have the code of the closure with decoded functions

The bridge of the typed check (`tcE`) to the codes of lambdas, as `lamCode_fc_congr` is for
`fcOk`: the closures of a lambda of integer and Boolean parameters whose body type checks at an
integer or Boolean type, in environments of `TEnv` either way, are related at their type
(`TR.clo`), so their applications to integers and Booleans eventually have the same values
(`tr_congr`), and they have the same code. The environments that a lambda captures from
bindings of `ExtCap` are of `TEnv` either way (`ext_env_tr`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

theorem tsubst_ib (σ : Id → Option Ty) {T : Ty} (h : intOrBool T = true) :
    Inox.Local.tsubst σ T = T := by
  cases T <;> simp_all [intOrBool, Inox.Local.tsubst]

theorem tsubsts_ib (σ : Id → Option Ty) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
    Ts.map (Inox.Local.tsubst σ) = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [List.map_cons, tsubst_ib σ (h T (.head _)), tsubsts_ib σ fun U hU => h U (.tail _ hU)]

theorem esubst_ib (σ : Id → Option Ty) {T : Ty} (h : intOrBool T = true) : esubst σ T = T := by
  cases T <;> simp_all [intOrBool, esubst, erase, Inox.Local.tsubst]

theorem esubsts_ib (σ : Id → Option Ty) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
    Ts.map (esubst σ) = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [List.map_cons, esubst_ib σ (h T (.head _)), esubsts_ib σ fun U hU => h U (.tail _ hU)]

theorem erase_all_ibs : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have hT := h T (.head _)
    rw [erase_all_cons, erase_all_ibs fun U hU => h U (.tail _ hU)]
    cases T <;> simp_all [intOrBool]

section
variable {O : Oracle} {P : Program}

theorem trl_of_ibv : ∀ {Ts : List Ty} {xs : List Value}, List.Forall₂ IBV Ts xs → TRL O P Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (.base (ibv_baseV h)) (trl_of_ibv t)

theorem ibv_of_baseV {T : Ty} (hT : intOrBool T = true) {v : Value} (h : baseV T v = true) :
    IBV T v := by
  cases T <;> cases v <;> simp_all [intOrBool, baseV, IBV]

theorem flip_ib : ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
    List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts → List.Forall₂ IBV Ts xs
  | _, _, _, .nil => .nil
  | T :: Ts, x :: xs, h, .cons hx t => by
    have hT := h T (.head _)
    have hb : baseTy T = T := by cases T <;> simp_all [intOrBool, baseTy]
    rw [hb] at hx
    exact .cons hx (flip_ib (fun U hU => h U (.tail _ hU)) t)

/-- The closures of a lambda of integer and Boolean parameters whose body type checks at an
integer or Boolean type, in environments of `TEnv`, have eventually the same values at integers
and Booleans. -/
theorem lam_tc_has (hO : O.Sound) {GT : List (Id × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {b : Expr}
    {vs1 vs2 : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true) (hU : intOrBool U = true)
    (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip (param_types ps) ++ Γ) b = some U)
    (h12 : TEnv O P Γ vs1 vs2) {xs : List Value} (hib : List.Forall₂ IBV (param_types ps) xs)
    {a : Value} (ha : Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs1)) xs a) :
    Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs2)) xs a := by
  obtain ⟨n, ha⟩ := ha
  have hb' : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip (erase_all ((param_types ps).map
      (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ) b = some U := by
    rw [esubsts_ib _ hpi, erase_all_ibs hpi]; exact hb
  have hcl := TR.clo (O := O) (tys := []) (vs1 := vs1) (vs2 := vs2) GT hGT [] Γ hb' h12.1 h12.2.1
    h12.2.2 tyAgree_nil
  have hUe : erase U = U := by cases U <;> simp_all [intOrBool, erase]
  rw [esubsts_ib _ hpi, erase_all_ibs hpi, hUe] at hcl
  obtain ⟨N, a', hTR, hN⟩ := tr_apply (fun _ => tr_congr hO.toSoundRest (callMono_of_sound hO) (n - 1)) hcl (trl_of_ibv hib) a ha
  obtain ⟨rfl, -⟩ := tr_scalar hTR (by cases U <;> simp_all [intOrBool])
  exact ⟨N, hN N le_rfl⟩

/-- In a program that compares functions by their values, the closures of a lambda of integer and
Boolean parameters whose body type checks at an integer or Boolean type, in environments of
`TEnv` either way, have the same code. -/
theorem lamCode_tc_congr (hO : O.Sound) (hX : IsExt P) {GT : List (Id × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {b : Expr}
    {vs1 vs2 : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true) (hU : intOrBool U = true)
    (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip (param_types ps) ++ Γ) b = some U)
    (h12 : TEnv O P Γ vs1 vs2) (h21 : TEnv O P Γ vs2 vs1) :
    lamCode O P (.ClosureV ps b (.Env [] vs1)) = lamCode O P (.ClosureV ps b (.Env [] vs2)) := by
  have hA := ib_erase_all _ hpi
  have hpe := erase_all_ibs hpi
  have hcl : ∀ vs vs', TEnv O P Γ vs vs' →
      TR O P (.FunctionType (param_types ps) U) (.ClosureV ps b (.Env [] vs))
        (.ClosureV ps b (.Env [] vs')) := by
    intro vs vs' h
    have hb' : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip (erase_all ((param_types ps).map
        (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ) b = some U := by
      rw [esubsts_ib _ hpi, erase_all_ibs hpi]; exact hb
    have := TR.clo (O := O) (tys := []) (vs1 := vs) (vs2 := vs') GT hGT [] Γ hb' h.1 h.2.1 h.2.2 tyAgree_nil
    have hUe : erase U = U := by cases U <;> simp_all [intOrBool, erase]
    rwa [esubsts_ib _ hpi, erase_all_ibs hpi, hUe] at this
  have key : ∀ vs vs', TEnv O P Γ vs vs' → ∀ xs,
      O.have_types P noEnv xs (erase_all (param_types ps)) = true → ∀ a,
      Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a →
      IBV U a ∧ Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs')) xs a := by
    intro vs vs' h xs hxs a ⟨n, ha⟩
    have hib : List.Forall₂ IBV (param_types ps) xs :=
      flip_ib hpi (args_ib (Ts := param_types ps) hO hpi rfl hxs)
    obtain ⟨N, a', hTR, hN⟩ := tr_apply (fun _ => tr_congr hO.toSoundRest (callMono_of_sound hO) (n - 1)) (hcl vs vs' h)
      (trl_of_ibv hib) a ha
    obtain ⟨rfl, hba⟩ := tr_scalar hTR (by cases U <;> simp_all [intOrBool])
    exact ⟨ibv_of_baseV hU hba, N, hN N le_rfl⟩
  have hab : ∀ vs vs', TEnv O P Γ vs vs' →
      ABase O P (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs)) := by
    intro vs vs' h
    refine ⟨hA, by simp [ptypes, env_types, resolve_all_empty hO], fun xs hxs a ha => ?_⟩
    have := (key vs vs' h xs hxs a ha).1
    cases U <;> cases a <;> simp_all [IBV, BaseV, intOrBool]
  have alike : ∀ vs vs', TEnv O P Γ vs vs' → TEnv O P Γ vs' vs →
      Alike O P noEnv (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs))
        (.ClosureV ps b (.Env [] vs')) := by
    intro vs vs' h h' xs hxs
    by_cases hx : ∃ a, Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a
    · obtain ⟨a, ha⟩ := hx
      exact .inr ⟨a, a, ha, (key vs vs' h xs hxs a ha).2,
        (value_eq_base' hO ((hab vs vs' h).2.2 xs hxs a ha) a).2 rfl⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩,
        fun a ha => hx ⟨a, (key vs' vs h' xs hxs a ha).2⟩⟩
  have h1 := hab vs1 vs2 h12
  have h2 := hab vs2 vs1 h21
  have hs : ASame O P (lamNorm P (.ClosureV ps b (.Env [] vs1)))
      (lamNorm P (.ClosureV ps b (.Env [] vs2))) :=
    .step ⟨_, lamNorm_abase hO h1, lamNorm_abase hO h2,
      alike_lamNorm hO (alike vs1 vs2 h12 h21),
      alike_lamNorm hO (alike vs2 vs1 h21 h12)⟩
  unfold lamCode linkCode
  rw [ite_eq_left ⟨hX, _, lamNorm_abase hO h1⟩, ite_eq_left ⟨hX, _, lamNorm_abase hO h2⟩, arep_eq hs]

/-- At integer and Boolean types, values related at a level are the same integers and Booleans. -/
theorem relL_ib {j : Nat} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
    RelL (TRk O P j) Ts xs ys → ys = xs ∧ List.Forall₂ IBV Ts xs
  | [], [], [], _, _ => ⟨rfl, .nil⟩
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | T :: Ts, x :: xs, y :: ys, hT, ⟨h, t⟩ => by
    have hT0 := hT T (.head _)
    obtain ⟨rfl, ht⟩ := relL_ib (fun U hU => hT U (.tail _ hU)) t
    rw [trk_def] at h
    cases h with
    | base hb => exact ⟨rfl, .cons (ibv_of_baseV hT0 hb) ht⟩
    | perm _ ha hb hc =>
      have hb' : baseV T y = true := by
        cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT0 <;> simpa only [valTy] using hb
      have hxy : x = y := by
        cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT0 <;>
          (cases x <;> simp [valTy, baseV] at ha) <;> (cases y <;> simp [valTy, baseV] at hb) <;>
          simp_all [canonP]
      subst hxy
      exact ⟨rfl, .cons (ibv_of_baseV hT0 hb') ht⟩
    | _ => simp_all [intOrBool]

open Classical in
/-- Closures that eventually give the same integers or Booleans at integer and Boolean arguments
are related at their function type. -/
theorem tr_fo_ib {Ts : List Ty} {U : Ty} {f g : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n f xs = .Ok r → IBV U r)
    (hag : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n f xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m g xs = .Ok r)
    (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
    TR O P (.FunctionType Ts U) f g :=
  .fo (fun d j hj xs ys hxy n r hr => by
      rw [rk_lt hj] at hxy ⊢
      obtain ⟨hyx, hib⟩ := relL_ib hTs hxy
      obtain ⟨N, hN⟩ := hag n xs r hib hr
      refine ⟨N, r, ?_, fun m hm => by rw [hyx]; exact hN m hm⟩
      rw [trk_def]; exact .base (ibv_baseV (hF n xs r hib hr)))
    (fun _ _ _ r => r)
    (fun n xs ys r => if h : (∀ j, RelL (TRk O P j) Ts xs ys) ∧ apply O P true n f xs = .Ok r then
      Classical.choose (hag n xs r (relL_ib hTs (h.1 0)).2 h.2) else 0)
    (fun n xs ys r hxy hr => .base (ibv_baseV (hF n xs r (relL_ib hTs (hxy 0)).2 hr)))
    (fun n xs ys r hxy hr m hm => by
      have h : (∀ j, RelL (TRk O P j) Ts xs ys) ∧ apply O P true n f xs = .Ok r := ⟨hxy, hr⟩
      simp only [dite_eq_left h] at hm
      rw [(relL_ib hTs (hxy 0)).1]
      exact Classical.choose_spec (hag n xs r (relL_ib hTs (h.1 0)).2 h.2) m hm)
    hf hg

/-- The environments that a term captures from bindings of `ExtCap` are of `TEnv` either way. -/
theorem clo_of_ptypes {v : Value} {As : List Ty} (h : ptypes O v = some As) :
    ∃ ps b env, v = .ClosureV ps b env := by
  cases v <;> simp [ptypes] at h
  exact ⟨_, _, _, rfl⟩

theorem ext_env_tr (_hO : O.Sound) {τ : Id → Ty} {as : List (Id × Id)} {e : Expr}
    {l1 l2 : List Binding}
    (hl : ∀ p ∈ as, ∃ u d, lookup_var l1 p.1 = .Ok u ∧ lookup_var l2 p.1 = .Ok d ∧
      ExtCap O P τ u d p.1)
    (hE1 : IBEnv (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l1))) :
    TEnv O P (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l1))
      (sort_bindings (trim_vars e [] l2)) ∧
    TEnv O P (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l2))
      (sort_bindings (trim_vars e [] l1)) := by
  have var : ∀ {x T}, ibVarTy (as.map fun p => (p.1, τ p.1)) x = some T →
      τ x = T ∧ ∃ u d, lookup_var l1 x = .Ok u ∧ lookup_var l2 x = .Ok d ∧ ExtCap O P τ u d x := by
    intro x T hx
    obtain ⟨p, hp, rfl, hT⟩ := ibVarTy_map (f := fun p => τ p.1) hx
    exact ⟨hT, hl p hp⟩
  -- the related values of a variable, either way
  have rel : ∀ {x T u d}, ibVarTy (as.map fun p => (p.1, τ p.1)) x = some T →
      lookup_var (sort_bindings (trim_vars e [] l1)) x = .Ok u → ExtCap O P τ u d x →
      TR O P (erase T) u d ∧ TR O P (erase T) d u := by
    intro x T u d hx hu hc
    obtain ⟨hT, -⟩ := var hx
    rcases hc with ⟨hi, rfl⟩ | ⟨Ts, U, hTf, hU, hA, hF, hc⟩
    · rw [hi] at hT; subst hT
      have hb := ibv_baseV (hE1 x .IntegerType hx rfl u hu)
      exact ⟨.base hb, .base hb⟩
    · rw [hTf] at hT; subst hT
      obtain ⟨hFd, hag, hga⟩ := agree_ib hF hc
      have hcu := clo_of_ptypes hA.2.1
      have hcd := hc.1
      have hUe : erase U = U := by cases U <;> simp_all [intOrBool, erase]
      simp only [erase, erase_all_ibs hA.1, hUe]
      exact ⟨tr_fo_ib hA.1 hF hag hcu hcd, tr_fo_ib hA.1 hFd hga hcd hcu⟩
  refine ⟨⟨fun x T a hx hw => ?_, fun x T a b hx hw hw' => ?_,
      fun x T hx hw => lookup_trim_stuck (fun hs => by
        obtain ⟨-, u, d, h1, h2, -⟩ := var hx; rw [h1] at hs; cases hs) hw⟩,
    ⟨fun x T a hx hw => ?_, fun x T a b hx hw hw' => ?_,
      fun x T hx hw => lookup_trim_stuck (fun hs => by
        obtain ⟨-, u, d, h1, h2, -⟩ := var hx; rw [h2] at hs; cases hs) hw⟩⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    obtain ⟨-, u, d, h1, h2, -⟩ := var hx
    rw [Inox.Canon.lookup_sort_trim hfr l2, h2]; exact fun h => by cases h
  · obtain ⟨hfr, hw1⟩ := lookup_trim_ok hw
    obtain ⟨-, u, d, h1, h2, hc⟩ := var hx
    rw [Inox.Canon.lookup_sort_trim hfr l2, h2] at hw'; cases hw'
    rw [h1] at hw1; cases hw1
    exact (rel hx hw hc).1
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    obtain ⟨-, u, d, h1, h2, -⟩ := var hx
    rw [Inox.Canon.lookup_sort_trim hfr l1, h1]; exact fun h => by cases h
  · obtain ⟨hfr, hw2⟩ := lookup_trim_ok hw
    obtain ⟨-, u, d, h1, h2, hc⟩ := var hx
    rw [Inox.Canon.lookup_sort_trim hfr l1, h1] at hw'; cases hw'
    rw [h2] at hw2; cases hw2
    have hu : lookup_var (sort_bindings (trim_vars e [] l1)) x = .Ok b := by
      rw [Inox.Canon.lookup_sort_trim hfr l1, h1]
    exact (rel hx hu hc).2

end

end Inox.Joined
