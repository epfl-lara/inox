import Inox.Joined.LamExtCodes

/-!
# Environments of closures that capture functions, decoded from their codes

A closure that captures integers and function values of integers and Booleans, and the closure
of the same lambda in the environment where each function value is replaced by a value of its
code: in a program that compares functions by their values, the second environment gives its
integer variables integers and its function variables values whose results at integers and
Booleans are of their types, as the first does (`ext_env_rel`), since the replaced function values
have the results of the captured ones (`ext_decode_ib`). `Joined/LamFCongr.lean` relates the two
environments (`ext_env_frel`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

theorem ibVarTy_map {f : Id × Id → Ty} : ∀ {as : List (Id × Id)} {x : Id} {T : Ty},
    ibVarTy (as.map fun p => (p.1, f p)) x = some T → ∃ p ∈ as, p.1 = x ∧ f p = T
  | [], _, _, h => by simp [ibVarTy] at h
  | q :: as, x, T, h => by
    simp only [List.map_cons, ibVarTy] at h
    split at h
    · next he => cases h; exact ⟨q, .head _, he.symm, rfl⟩
    · obtain ⟨p, hp, hpx, hT⟩ := ibVarTy_map h
      exact ⟨p, .tail _ hp, hpx, hT⟩

/-- A variable that a term captures has the value that the environment gives it. -/
theorem lookup_trim_ok {e : Expr} {l : List Binding} {x : Id} {w : Value}
    (h : lookup_var (sort_bindings (trim_vars e [] l)) x = .Ok w) :
    occurs_free x e = true ∧ lookup_var l x = .Ok w := by
  by_cases hx : occurs_free x e = true
  · exact ⟨hx, (Inox.Canon.lookup_sort_trim hx l).symm.trans h⟩
  · exfalso
    have : lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
      Inox.Canon.lookup_not_mem fun v hm =>
        hx ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    rw [this] at h; cases h

/-- A closure `d` with eventually the values of `u` on integers and Booleans of the types `Ts`,
and the other way around. -/
def IbAgree (O : Oracle) (P : Program) (Ts : List Ty) (u d : Value) : Prop :=
  (∃ ps b e, d = .ClosureV ps b e) ∧
  (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r →
    ∃ N, ∀ m, N ≤ m → apply O P true m d xs = .Ok r) ∧
  (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n d xs = .Ok r →
    ∃ N, ∀ m, N ≤ m → apply O P true m u xs = .Ok r)

/-- `IbAgree` of a function value of integer or Boolean results: the other has them too. -/
theorem agree_ib {Ts : List Ty} {U : Ty} {u d : Value}
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r → IBV U r)
    (hc : IbAgree O P Ts u d) :
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n d xs = .Ok r → IBV U r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m d xs = .Ok r) ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n d xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m u xs = .Ok r) :=
  ⟨fun n xs r hxs hr => by
    obtain ⟨N, hN⟩ := hc.2.2 n xs r hxs hr
    exact hF N xs r hxs (hN N le_rfl), hc.2.1, hc.2.2⟩

/-- The captured variables `as` of types `τ`: integers of the same value, or function values of
integers and Booleans to integers or Booleans, the first of `ABase` and the second with its
values (`IbAgree`). -/
def ExtCap (O : Oracle) (P : Program) (τ : Id → Ty) (u d : Value) (x : Id) : Prop :=
  (τ x = .IntegerType ∧ u = d) ∨ ∃ Ts U, τ x = .FunctionType Ts U ∧ intOrBool U = true ∧
    ABase O P Ts u ∧
    (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r → IBV U r) ∧
    IbAgree O P Ts u d

/-- The environment that a term captures from the second bindings of `ExtCap` of the variables
`as` is of `IBEnv` where the first is, and of `IBFEnv`. -/
theorem ext_env_rel (_hO : O.Sound) {τ : Id → Ty} {as : List (Id × Id)} {e : Expr}
    {l1 l2 : List Binding}
    (hl : ∀ p ∈ as, ∃ u d, lookup_var l1 p.1 = .Ok u ∧ lookup_var l2 p.1 = .Ok d ∧
      ExtCap O P τ u d p.1)
    (hE1 : IBEnv (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l1))) :
    IBEnv (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l2)) ∧
    IBFEnv O O.answer P (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l2)) := by
  have var : ∀ {x T}, ibVarTy (as.map fun p => (p.1, τ p.1)) x = some T →
      τ x = T ∧ ∃ u d, lookup_var l1 x = .Ok u ∧ lookup_var l2 x = .Ok d ∧ ExtCap O P τ u d x := by
    intro x T hx
    obtain ⟨p, hp, rfl, hT⟩ := ibVarTy_map (f := fun p => τ p.1) hx
    exact ⟨hT, hl p hp⟩
  have fnOf : ∀ {x Ts U u d}, τ x = .FunctionType Ts U → ExtCap O P τ u d x →
      ABase O P Ts u ∧
      (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r → IBV U r) ∧
      IbAgree O P Ts u d := by
    intro x Ts U u d hT hc
    rcases hc with ⟨hi, -⟩ | ⟨Ts', U', hT', -, hA, hF, hc⟩
    · rw [hT] at hi; cases hi
    · rw [hT] at hT'; cases hT'; exact ⟨hA, hF, hc⟩
  refine ⟨fun x T hx hib w hw => ?_, fun x Ts U hx hU w hw n xs r hxs hr => ?_⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    obtain ⟨hT, u, d, h1, h2, hc⟩ := var hx
    rw [h2] at hw; cases hw
    rcases hc with ⟨-, rfl⟩ | ⟨Ts, U, hTf, -⟩
    · exact hE1 x T hx hib u ((Inox.Canon.lookup_sort_trim hfr l1).trans h1)
    · rw [hTf] at hT; subst hT; simp [isIB] at hib
  · obtain ⟨-, hw⟩ := lookup_trim_ok hw
    obtain ⟨hT, u, d, h1, h2, hc⟩ := var hx
    rw [h2] at hw; cases hw
    obtain ⟨hA, hF, hc⟩ := fnOf hT hc
    exact (agree_ib hF hc).1 n xs r hxs (by rw [apply_with_answer'] at hr; exact hr)

end Inox.Joined
