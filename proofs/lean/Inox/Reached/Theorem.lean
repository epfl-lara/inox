/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Steps
import Inox.Rules.Enables
import Inox.PropQuery

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The theorem -/

/-- What the check of `Inox/Source.lean` gives for a function of the equations, with its body, in
a program that has the functions `extra` after them
and the refinements `R`. -/
theorem eqBody_of_checkR (R : List Refinement) {D : List Data} (hD : DataOk D) (hF : FoData D)
    {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation} (he : e ∈ eqs)
    (h : eqCheck D (sigsOf eqs ++ U) e = true) {G : Graph} (hG : G (sigOf e).name = none) :
    EqBody G (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) e := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
  have hpf := sigOf_prop_of_check h
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩, ?_,
    hp, ht, hpf⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

/-- The value that a binding of the values `vs` gives a variable, of what `Q` says of `vs`. -/
theorem bind_lookup_with {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw, hwT⟩ := bind_lookup_with ps vs bs' hbs' hvs x T hx'
      exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩

/-! ## The codes of the lambdas that are not variables of the query

The intended model gives the code of a lambda that is not a variable of the query the closure of
its body: nothing else constrains that constant. The model is built as that of the variables of
the query and of these codes (`varsModel`), at the values of a solution and the closures. -/

private theorem bind_all_app : ∀ {xs : List Id} {vs : List Value} {bs : List Binding}
    {ys : List Id} {ws : List Value} {cs : List Binding},
    bind_all xs vs = .Ok bs → bind_all ys ws = .Ok cs →
      bind_all (xs ++ ys) (vs ++ ws) = .Ok (bs ++ cs)
  | [], [], bs, _, _, _, h, h' => by
    simp [bind_all] at h
    subst h
    simpa using h'
  | [], _ :: _, _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, _, _, h, _ => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, ys, ws, cs, h, h' => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      simp only [List.cons_append, bind_all, bind_all_app hb h']
    · cases h
    · cases h

/-- The value of a binding. -/
def bval : Binding → Value
  | .Binding _ v => v

/-- The name of a binding. -/
def bname : Binding → Id
  | .Binding x _ => x

/-- The closures of the bodies of the lambdas of `codesOf`, in their environments. -/
def closOf (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) : List Value :=
  (codeBinds Γ env Lc).map bval

/-- The codes of `codesOf` are distinct variables of the fragment named after no function, and no
fresh symbol of the steps is one of them. -/
structure CodesFresh (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (Lc : List Equation) : Prop where
  nodup : ((codesOf Γ Lc).map Prod.fst).Nodup
  vars : VarsFresh D S (codesOf Γ Lc)
  apart : ∀ p ∈ codesOf Γ Lc, ∀ st ∈ r.fresh, ∀ s T, __eo_to_smt st.const = .UConst s T →
    ¬ (nm p.1 = s ∧ trT D p.2 = T)

/-- What the certificate decides of `CodesFresh`. -/
def codesB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (Lc : List Equation) : Bool :=
  decide ((codesOf Γ Lc).map Prod.fst).Nodup && varsCheck D S (codesOf Γ Lc) &&
    (codesOf Γ Lc).all fun p => r.fresh.all fun st =>
      match asConst (__eo_to_smt st.const) with
      | some (s, T) => !decide (nm p.1 = s ∧ trT D p.2 = T)
      | none => true

theorem codesFresh_of_check {D : List Data} (hF : FoData D) {S : List Sig}
    {Γ : List (Id × Ty)} {r : TermSteps} {Lc : List Equation} (h : codesB D S Γ r Lc = true) :
    CodesFresh D S Γ r Lc := by
  simp only [codesB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hv⟩, ha⟩ := h
  refine ⟨hnd, varsFresh_of_check hF hv, fun p hp st hst s T hc => ?_⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp ha p hp) st hst
  simp only [hc, asConst, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h

theorem codesFresh_nil {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} :
    CodesFresh D S Γ r [] :=
  ⟨by simp [codesOf], ⟨fun p hp => by simp [codesOf] at hp, fun p hp => by simp [codesOf] at hp⟩,
    fun p hp => by simp [codesOf] at hp⟩

theorem codeOf_some {Γ : List (Id × Ty)} {e : Equation} {p : Id × Ty} (h : codeOf Γ e = some p) :
    ∃ xs, (sigOf e).params = (p.1, p.2) :: xs ∧ Γ.lookup p.1 = none := by
  unfold codeOf at h
  split at h
  · next c C xs hps =>
    by_cases hn : (Γ.lookup c).isNone = true
    · rw [ite_eq_left hn] at h
      cases h
      exact ⟨xs, hps, Option.isNone_iff_eq_none.mp hn⟩
    · rw [ite_eq_right hn] at h
      cases h
  · cases h

theorem codesOf_cons (Γ : List (Id × Ty)) (e : Equation) (es : List Equation) :
    codesOf Γ (e :: es) = (codeOf Γ e).toList ++ codesOf Γ es := by
  cases h : codeOf Γ e <;> simp [codesOf, h]

theorem lookup_var_append_ok : ∀ {bs : List Binding} {x : Id} {w : Value} (cs : List Binding),
    lookup_var bs x = .Ok w → lookup_var (bs ++ cs) x = .Ok w
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y v :: bs, x, w, cs, h => by
    by_cases hxy : x = y
    · subst hxy
      rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)] at h
      rw [List.cons_append, lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]
      exact h
    · rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)] at h
      rw [List.cons_append, lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]
      exact lookup_var_append_ok cs h

/-- A variable that `bs` doesn't bind is looked up in what follows. -/
theorem lookup_var_append_stuck : ∀ {bs : List Binding} {x : Id} (cs : List Binding),
    lookup_var bs x = .Stuck → lookup_var (bs ++ cs) x = lookup_var cs x
  | [], _, _, _ => rfl
  | .Binding y v :: bs, x, cs, h => by
    by_cases hxy : x = y
    · subst hxy
      rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)] at h
      cases h
    · rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)] at h
      rw [List.cons_append, lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]
      exact lookup_var_append_stuck cs h

theorem lookup_var_one {x y : Id} {v : Value} :
    lookup_var [.Binding y v] x = if x = y then .Ok v else .Stuck := by
  by_cases hxy : x = y
  · subst hxy
    rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl), ite_eq_left rfl]
  · rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy), ite_eq_right hxy]
    rfl

theorem append_env_eq : ∀ (bs vars : List Binding), append_env bs vars = bs ++ vars
  | [], _ => by simp [append_env]
  | b :: bs, vars => by simp [append_env, append_env_eq bs vars]

theorem not_mem_of_lookup_none : ∀ {Γ : List (Id × Ty)} {x : Id}, Γ.lookup x = none →
    x ∉ Γ.map Prod.fst
  | [], _, _ => by simp
  | (y, T) :: Γ, x, h => by
    by_cases hxy : x = y
    · subst hxy
      simp [List.lookup] at h
    · have hb : (x == y) = false := beq_false_of_ne hxy
      simp only [List.lookup, hb] at h
      have := not_mem_of_lookup_none h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hxy, this⟩

theorem lookup_none_of_not_mem : ∀ {Γ : List (Id × Ty)} {x : Id}, x ∉ Γ.map Prod.fst →
    Γ.lookup x = none
  | [], _, _ => rfl
  | (y, T) :: Γ, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (x == y) = false := beq_false_of_ne h.1
    simp only [List.lookup, hb]
    exact lookup_none_of_not_mem h.2

theorem forall₂_app' {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {m1 : List β} {l2 : List α} {m2 : List β},
      List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 → List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab h1, h2 => .cons hab (forall₂_app' h1 h2)

theorem codeBindsFrom_prefix (Γ : List (Id × Ty)) (env : Env) :
    ∀ (acc : List Binding) (es : List Equation), ∃ rest, codeBindsFrom Γ env acc es = acc ++ rest
  | acc, [] => ⟨[], by simp [codeBindsFrom]⟩
  | acc, e :: es => by
    obtain ⟨rest, h⟩ := codeBindsFrom_prefix Γ env
      (acc ++ (codeOf Γ e).toList.map fun p => .Binding p.1 (closOf1 (envAfter env acc) e)) es
    refine ⟨((codeOf Γ e).toList.map fun p => .Binding p.1 (closOf1 (envAfter env acc) e)) ++ rest,
      ?_⟩
    simp only [codeBindsFrom]
    rw [h, List.append_assoc]

theorem codeBindsFrom_names (Γ : List (Id × Ty)) (env : Env) :
    ∀ (acc : List Binding) (es : List Equation),
      (codeBindsFrom Γ env acc es).map bname = acc.map bname ++ (codesOf Γ es).map Prod.fst
  | acc, [] => by simp [codeBindsFrom, codesOf]
  | acc, e :: es => by
    simp only [codeBindsFrom]
    rw [codeBindsFrom_names Γ env _ es, codesOf_cons]
    cases codeOf Γ e <;> simp [bname]

theorem bind_all_self : ∀ bs : List Binding, bind_all (bs.map bname) (bs.map bval) = .Ok bs
  | [] => rfl
  | .Binding x v :: bs => by
    simp only [List.map_cons, bname, bval, bind_all, bind_all_self bs]

/-- The codes are bound to the closures of `closOf`. -/
theorem bind_codes (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) :
    bind_all ((codesOf Γ Lc).map Prod.fst) (closOf Γ env Lc) = .Ok (codeBinds Γ env Lc) := by
  have h := codeBindsFrom_names Γ env [] Lc
  simp only [List.map_nil, List.nil_append] at h
  unfold closOf codeBinds
  rw [← h]
  exact bind_all_self _

/-- The structure of the contexts and environments of `lamEnvsFrom`, from the codes `Λ0` bound in
`acc0`. -/
theorem lamEnvsFrom_struct (Γ : List (Id × Ty)) (env : Env) :
    ∀ (Λ0 : List (Id × Ty)) (acc0 : List Binding) (es : List Equation),
      (∀ x T, Λ0.lookup x = some T → Γ.lookup x = none ∧ ∃ v, lookup_var acc0 x = .Ok v) →
      (∀ x, Λ0.lookup x = none → lookup_var acc0 x = .Stuck) →
      ((Λ0 ++ codesOf Γ es).map Prod.fst).Nodup →
      ∀ q ∈ lamEnvsFrom Γ env Λ0 acc0 es, ∃ Λ acc, q.2.1 = Γ ++ Λ ∧ q.2.2 = envAfter env acc ∧
        (∃ Λr, Λ ++ Λr = Λ0 ++ codesOf Γ es) ∧
        (∀ x T, Λ.lookup x = some T → Γ.lookup x = none ∧ ∃ v, lookup_var acc x = .Ok v) ∧
        (∀ x v, lookup_var acc x = .Ok v → lookup_var (codeBindsFrom Γ env acc0 es) x = .Ok v) ∧
        (∀ x, Λ.lookup x = none → lookup_var acc x = .Stuck) ∧
        (∀ c C, codeOf Γ q.1 = some (c, C) → (Λ0 ++ codesOf Γ es).lookup c = some C ∧
          lookup_var (codeBindsFrom Γ env acc0 es) c = .Ok (closOf1 q.2.2 q.1))
  | _, _, [], _, _, _, q, hq => by cases hq
  | Λ0, acc0, e :: es, h1, h2, hnd, q, hq => by
    have hpre : ∀ (acc : List Binding) (x : Id) (v : Value), lookup_var acc x = .Ok v →
        lookup_var (codeBindsFrom Γ env acc es) x = .Ok v := by
      intro acc x v hx
      obtain ⟨rest, hr⟩ := codeBindsFrom_prefix Γ env acc es
      rw [hr]
      exact lookup_var_append_ok rest hx
    rw [codesOf_cons] at hnd ⊢
    -- the next codes and bindings, and what they keep of `h1`, `h2` and `hnd`
    have hnext : ∃ Λ1 acc1, lamEnvsFrom Γ env Λ0 acc0 (e :: es) =
        (e, Γ ++ Λ0, envAfter env acc0) :: lamEnvsFrom Γ env Λ1 acc1 es ∧
        codeBindsFrom Γ env acc0 (e :: es) = codeBindsFrom Γ env acc1 es ∧
        Λ0 ++ ((codeOf Γ e).toList ++ codesOf Γ es) = Λ1 ++ codesOf Γ es ∧
        (∀ x T, Λ1.lookup x = some T → Γ.lookup x = none ∧ ∃ v, lookup_var acc1 x = .Ok v) ∧
        (∀ x, Λ1.lookup x = none → lookup_var acc1 x = .Stuck) ∧
        (∀ c C, codeOf Γ e = some (c, C) → (Λ0 ++ ((codeOf Γ e).toList ++ codesOf Γ es)).lookup c =
          some C ∧ lookup_var acc1 c = .Ok (closOf1 (envAfter env acc0) e)) := by
      refine ⟨Λ0 ++ (codeOf Γ e).toList,
        acc0 ++ (codeOf Γ e).toList.map fun p => .Binding p.1 (closOf1 (envAfter env acc0) e),
        rfl, rfl, by rw [List.append_assoc], ?_, ?_, ?_⟩
      · intro x T hx
        cases hcd : codeOf Γ e with
        | none =>
          simp only [hcd, Option.toList, List.append_nil, List.map_nil] at hx ⊢
          exact h1 x T hx
        | some p =>
          obtain ⟨c, C⟩ := p
          simp only [hcd, Option.toList, List.map_cons, List.map_nil] at hx ⊢
          cases h0 : Λ0.lookup x with
          | some T' =>
            rw [lookup_append_some h0] at hx
            cases hx
            obtain ⟨hΓ, v, hv⟩ := h1 x _ h0
            exact ⟨hΓ, v, lookup_var_append_ok _ hv⟩
          | none =>
            rw [lookup_append_none h0] at hx
            by_cases hxc : x = c
            · subst hxc
              obtain ⟨xs, -, hΓ⟩ := codeOf_some hcd
              refine ⟨hΓ, closOf1 (envAfter env acc0) e, ?_⟩
              rw [lookup_var_append_stuck _ (h2 x h0), lookup_var_one, ite_eq_left rfl]
            · have hb : (x == c) = false := beq_false_of_ne hxc
              simp [List.lookup, hb] at hx
      · intro x hx
        cases hcd : codeOf Γ e with
        | none =>
          simp only [hcd, Option.toList, List.append_nil, List.map_nil] at hx ⊢
          exact h2 x hx
        | some p =>
          obtain ⟨c, C⟩ := p
          simp only [hcd, Option.toList, List.map_cons, List.map_nil] at hx ⊢
          cases h0 : Λ0.lookup x with
          | some T' => rw [lookup_append_some h0] at hx; cases hx
          | none =>
            rw [lookup_append_none h0] at hx
            have hxc : x ≠ c := by
              intro hxc
              subst hxc
              simp [List.lookup] at hx
            rw [lookup_var_append_stuck _ (h2 x h0), lookup_var_one, ite_eq_right hxc]
      · intro c C hcd
        rw [hcd] at hnd ⊢
        simp only [Option.toList, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil] at hnd ⊢
        have hc0 : Λ0.lookup c = none := by
          apply lookup_none_of_not_mem
          intro hm
          rw [List.map_append, List.map_cons] at hnd
          exact (List.nodup_append.mp hnd).2.2 c hm c List.mem_cons_self rfl
        refine ⟨?_, ?_⟩
        · rw [lookup_append_none hc0]
          simp [List.lookup]
        · rw [lookup_var_append_stuck _ (h2 c hc0), lookup_var_one, ite_eq_left rfl]
    obtain ⟨Λ1, acc1, hl, hcb, hΛ, h1', h2', hown⟩ := hnext
    rw [hl] at hq
    rw [hcb, hΛ]
    rw [hΛ] at hnd hown
    rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨Λ0, acc0, rfl, rfl, ⟨_, hΛ⟩, h1, fun x v hx => ?_, h2, fun c C hcd => ?_⟩
      · rw [← hcb]
        simp only [codeBindsFrom]
        exact hpre _ x v (lookup_var_append_ok _ hx)
      · obtain ⟨ha, hb⟩ := hown c C hcd
        exact ⟨ha, hpre _ c _ hb⟩
    · exact lamEnvsFrom_struct Γ env Λ1 acc1 es h1' h2' hnd q hq

/-- The structure of the contexts and environments of `lamEnvs` where the variables of the query
are bound in `bs`: each context is the query and codes of `codesOf`, bound to their closures as in
`codeBinds`, and the code of each lambda that is not a variable of the query is bound to its
closure. -/
theorem lamEnvs_struct {Γ : List (Id × Ty)} {bs : List Binding} {Lc : List Equation}
    (hnd : ((codesOf Γ Lc).map Prod.fst).Nodup) :
    ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, ∃ Λ acc, q.2.1 = Γ ++ Λ ∧ q.2.2 = .Env [] (bs ++ acc) ∧
      (∀ x T, Λ.lookup x = some T → (codesOf Γ Lc).lookup x = some T ∧ Γ.lookup x = none ∧
        ∃ v, lookup_var acc x = .Ok v) ∧
      (∀ x v, lookup_var acc x = .Ok v → lookup_var (codeBinds Γ (.Env [] bs) Lc) x = .Ok v) ∧
      (∀ c C, codeOf Γ q.1 = some (c, C) → (codesOf Γ Lc).lookup c = some C ∧
        lookup_var (codeBinds Γ (.Env [] bs) Lc) c = .Ok (closOf1 q.2.2 q.1)) := by
  intro q hq
  obtain ⟨Λ, acc, h1, h2, ⟨Λr, hr⟩, h3, h4, -, h5⟩ := lamEnvsFrom_struct Γ (.Env [] bs) [] [] Lc
    (fun x T hx => by simp at hx) (fun _ _ => rfl) (by simpa using hnd) q hq
  simp only [List.nil_append] at hr h5
  refine ⟨Λ, acc, h1, h2, fun x T hx => ?_, h4, h5⟩
  obtain ⟨hΓ, hv⟩ := h3 x T hx
  exact ⟨by rw [← hr]; exact lookup_append_some hx, hΓ, hv⟩

/-- The variables of `Γ` agree in a model where those of `Γ` and of the codes `Λ` do. -/
theorem varsOk_left {D : List Data} {Γ Λ : List (Id × Ty)} {bs cs : List Binding}
    {M : SmtModel} (hV : VarsOk D (Γ ++ Λ) (Env.Env [] (bs ++ cs)) M) :
    VarsOk D Γ (Env.Env [] bs) M := fun x T hx w hw =>
  hV x T (lookup_append_some hx) w (by
    simp only [env_vars] at hw ⊢
    exact lookup_var_append_ok cs hw)

/-- A code of `codesOf` is no variable of `Γ`. -/
theorem codes_not_query {Γ : List (Id × Ty)} {Lc : List Equation} {x : Id} {T : Ty}
    (h : (codesOf Γ Lc).lookup x = some T) : Γ.lookup x = none := by
  obtain ⟨l₁, l₂, heq, -⟩ := List.lookup_eq_some_iff.mp h
  have hm : (x, T) ∈ codesOf Γ Lc := by rw [heq]; simp
  obtain ⟨e, -, he⟩ := List.mem_filterMap.mp hm
  obtain ⟨-, -, h⟩ := codeOf_some he
  exact h

/-- The codes of the lambdas that are not variables are the closures of their bodies in a model
where the variables of `Γ` and the codes agree with the bindings `bs` and `codeBinds`. -/
theorem lamCodes_of_vars {D : List Data} {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding} {Lc : List Equation} {M : SmtModel}
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    (hV : VarsOk D (Γ ++ codesOf Γ Lc) (Env.Env [] (bs ++ codeBinds Γ (.Env [] bs) Lc)) M) :
    LamCodes D Γ (Env.Env [] bs) Lc M := by
  intro x T hx w hw
  have hΓ := codes_not_query hx
  refine hV x T (by rw [lookup_append_none hΓ]; exact hx) w ?_
  simp only [env_vars] at hw ⊢
  have := lookup_bind_not (codeBinds Γ (.Env [] bs) Lc) hbs (not_mem_of_lookup_none hΓ)
  rw [append_env_eq] at this
  rw [this]
  exact hw

/-- The fresh symbols of the steps keep the codes of `LamCodes`, which are none of them. -/
theorem keeps_codes {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {Lc : List Equation} (h : CodesFresh D S Γ r Lc) :
    ∀ st ∈ r.fresh, KeepsConst (LamCodes D Γ env Lc) st.const := by
  intro st hst s T hc M v hk x X hx w hw
  have hmem : (x, X) ∈ codesOf Γ Lc := by
    obtain ⟨l₁, l₂, heq, -⟩ := List.lookup_eq_some_iff.mp hx
    rw [heq]; simp
  have hne : ¬ (nm x = s ∧ trT D X = T) := h.apart (x, X) hmem st hst s T hc
  have h1 := hk x X hx w hw
  rw [eval_uconst_setConst M v hne]
  exact h1

/-- The closure of each lambda of `lamEnvs` whose code is not a variable of the query is of the
type of its code, where `LamCore` holds of each. -/
theorem codes_cl {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {Lc : List Equation}
    (hcore : ∀ q ∈ lamEnvs Γ env Lc, LamCore D S q.2.1 q.2.2 q.1) :
    ∀ q ∈ lamEnvs Γ env Lc, ∀ c C, codeOf Γ q.1 = some (c, C) →
      HasV D (closOf1 q.2.2 q.1) C := by
  intro q hq c C hcd
  obtain ⟨xs, hps, -⟩ := codeOf_some hcd
  obtain ⟨c', C', xs', s, hps', -, -, -, -, -, -, -, -, -, -, -, hclo, -⟩ := hcore q hq
  rw [hps] at hps'
  simp only [List.cons.injEq, Prod.mk.injEq] at hps'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hps'
  subst h1 h2 h3
  simp only [closOf1, hps]
  exact hclo

/-- Each binding of `codeBinds` binds a code to a closure of its type. -/
theorem codeBinds_ty {D : List Data} {Γ : List (Id × Ty)} {bs : List Binding}
    {Lc : List Equation} (hnd : ((codesOf Γ Lc).map Prod.fst).Nodup)
    (hcl : ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, ∀ c C, codeOf Γ q.1 = some (c, C) →
      HasV D (closOf1 q.2.2 q.1) C) :
    ∀ x v, lookup_var (codeBinds Γ (.Env [] bs) Lc) x = .Ok v →
      ∀ T, (codesOf Γ Lc).lookup x = some T → HasV D v T := by
  intro x v hx T hT
  obtain ⟨l₁, l₂, heq, -⟩ := List.lookup_eq_some_iff.mp hT
  have hm : (x, T) ∈ codesOf Γ Lc := by rw [heq]; simp
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hm
  obtain ⟨Γe, enve, hq⟩ := mem_lamEnvs (Γ := Γ) (env := .Env [] bs) he
  obtain ⟨-, -, -, -, -, -, h5⟩ := lamEnvs_struct hnd _ hq
  obtain ⟨-, hl⟩ := h5 x T hce
  rw [hl] at hx
  cases hx
  exact hcl _ hq x T hce

/-- The closures of `closOf` are of the types of their codes. -/
theorem codes_hasV {D : List Data} {Γ : List (Id × Ty)} {bs : List Binding}
    {Lc : List Equation} (hnd : ((codesOf Γ Lc).map Prod.fst).Nodup)
    (hcl : ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, ∀ c C, codeOf Γ q.1 = some (c, C) →
      HasV D (closOf1 q.2.2 q.1) C) :
    List.Forall₂ (HasV D) (closOf Γ (.Env [] bs) Lc) ((codesOf Γ Lc).map Prod.snd) := by
  have hall := codeBinds_ty hnd hcl
  have hnames : (codeBinds Γ (.Env [] bs) Lc).map bname = (codesOf Γ Lc).map Prod.fst := by
    have h := codeBindsFrom_names Γ (.Env [] bs) [] Lc
    simpa [codeBinds] using h
  unfold closOf
  -- the bindings are those of distinct names, so each is found by its name
  have key : ∀ (cb : List Binding) (L : List (Id × Ty)), cb.map bname = L.map Prod.fst →
      (L.map Prod.fst).Nodup →
      (∀ x v, lookup_var cb x = .Ok v → ∀ T, L.lookup x = some T → HasV D v T) →
      List.Forall₂ (HasV D) (cb.map bval) (L.map Prod.snd) := by
    intro cb
    induction cb with
    | nil =>
      intro L hL _ _
      cases L with
      | nil => exact .nil
      | cons _ _ => simp at hL
    | cons b cb ih =>
      intro L hL hn hh
      cases L with
      | nil => simp at hL
      | cons p L =>
        obtain ⟨y, v⟩ := b
        obtain ⟨x, T⟩ := p
        simp only [List.map_cons, List.cons.injEq, bname, bval] at hL hn ⊢
        obtain ⟨hyx, hL⟩ := hL
        subst hyx
        refine .cons (hh y v (by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)])
          T (by simp [List.lookup])) (ih L hL (List.nodup_cons.mp hn).2 ?_)
        intro z w hz U hU
        have hzy : z ≠ y := by
          intro hzy
          subst hzy
          exact (List.nodup_cons.mp hn).1 (by
            obtain ⟨l₁, l₂, heq, -⟩ := List.lookup_eq_some_iff.mp hU
            rw [heq]; simp)
        refine hh z w (by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hzy)]; exact hz)
          U ?_
        have hb : (z == y) = false := beq_false_of_ne hzy
        simp only [List.lookup, hb]
        exact hU
  exact key _ _ hnames hnd hall

/-- What holds of the lambdas of `lamEnvs`, whatever the model, where the variables of the query
are bound to the values `vs` of their types, and `LamCore` holds of each. -/
theorem lamEnvOk_of {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {vs : List Value}
    {bs : List Binding} {Lc : List Equation} (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd))
    (hnd : ((codesOf Γ Lc).map Prod.fst).Nodup)
    (hcore : ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, LamCore D S q.2.1 q.2.2 q.1)
    (hcap : ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, LamCap q.2.2 q.1) :
    ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, LamEnvOk D S Γ (.Env [] bs) Lc q.2.1 q.2.2 q.1 := by
  intro q hq
  obtain ⟨Λ, acc, h1, h2, h3, h4, h5⟩ := lamEnvs_struct hnd q hq
  have hbnd : ∀ x, Γ.lookup x = none → lookup_var (bs ++ acc) x = lookup_var acc x := by
    intro x hΓ
    have := lookup_bind_not acc hbs (not_mem_of_lookup_none hΓ)
    rwa [append_env_eq] at this
  refine ⟨hcore q hq, ?_, ?_, ?_, ⟨[], bs, bs ++ acc, rfl, h2⟩, ?_, h5, hcap q hq⟩
  · intro x T hx w hw
    rw [h1] at hx
    rw [h2] at hw
    simp only [env_vars] at hw
    cases hΓ : Γ.lookup x with
    | some T' =>
      rw [lookup_append_some hΓ] at hx
      cases hx
      obtain ⟨v, hv, hvT⟩ := bind_lookup_with Γ vs bs hbs hvs x _ hΓ
      rw [lookup_var_append_ok acc hv] at hw
      cases hw
      exact hvT
    | none =>
      rw [lookup_append_none hΓ] at hx
      rw [hbnd x hΓ] at hw
      exact codeBinds_ty hnd (codes_cl hcore) x w (h4 x w hw) T (h3 x T hx).1
  · intro x T hx
    rw [h1]
    exact lookup_append_some hx
  · intro x T hx
    rw [h2]
    obtain ⟨v, hv, -⟩ := bind_lookup_with Γ vs bs hbs hvs x T hx
    simp only [env_vars]
    rw [lookup_var_append_ok acc hv, hv]
  · intro x T hx hΓ
    rw [h1, lookup_append_none hΓ] at hx
    refine ⟨(h3 x T hx).1, fun v hv => ?_⟩
    rw [h2] at hv
    simp only [env_vars] at hv
    rw [hbnd x hΓ] at hv
    exact h4 x v hv

/-- The facts that the check doesn't cover, `covered` being what it covers, hold, given the
facts before them, in every model that agrees with the evaluation of a solution of the query (its
calls and its variables) at the values `bs` of the variables, and in which the fresh symbols of
the steps are only what they define: a trusted assumption, which holds where the check covers
every fact (`trustedFacts_of_all`). -/
def TrustedFacts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (r : TermSteps) (covered : Term → Bool) : Prop :=
  ∀ bs, FactsHoldExcept (Inox.Rules.RulesGood G O P D S Γ (Env.Env [] bs) r) covered
    (extend r.base r.fresh) r.facts

theorem trustedFacts_of_all {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    (h : r.facts.all covered = true) : TrustedFacts G O P D S Γ r covered :=
  fun _ => factsHoldExcept_of_all h

omit [FunTyping] [FunCodes] in
/-- A flat type (`flatTy`) is never a function type. -/
theorem flatTy_ne_fun {A : Ty} (hA : flatTy A = true) :
    ∀ As B, A ≠ .FunctionType As B := by
  intro As B h
  subst h
  simp [flatTy] at hA

/-- Steps read without guard symbols have none to vouch for. -/
theorem guardsOk_steps {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {checked : Checked} {tups : List SmtEval.native_String} {fns : FnHints} {r : TermSteps}
    (hr : termSteps checked tups fns = .ok r) (env : Env) : GuardsOk G O P D S env r.guards := by
  rw [Inox.termSteps_guards hr]; exact guardsOk_nil

/-- Without guard symbols, there are none to take from any list. -/
theorem guards_sub_steps {checked : Checked} {tups : List SmtEval.native_String} {fns : FnHints}
    {r : TermSteps} (hr : termSteps checked tups fns = .ok r) (xs : List Id) :
    ∀ g ∈ r.guards, g ∈ xs := by
  rw [Inox.termSteps_guards hr]; intro _ h; cases h

/-- `no_solution_of_reachedTrAt`, also with the equations `Lc` of the applications of lambdas
that are the closures of their bodies at the values of the solution (`LamClos`), whose instances
at the applications that evaluation goes through the check then takes (`Paths.lamClos`). -/
theorem no_solutionQ_of_reachedTrAtL_nfX {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool} {X : List SmtTerm}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc)
    (hgs : ∀ env, GuardsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      env r.guards) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ M, Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
        ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit X))
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  have hPB := predBodies_of_check Rf hD hF (extra := extra) (fe := fe) hS' hE' hG
    (freeSigs_prop r)
  have hE : ∀ e ∈ funEqs r, EqBody G (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e := fun e he => by
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    exact eqBody_of_checkR Rf (U := freeSigs r) hD hF hS' he
      (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hG e he)
  have hΓ := varsFresh_of_check hF hΓ'
  have hpl : plainCheck r = false → ProgPlain (dataOf r)
      (programWithR (dataOf r) Rf r.equations extra fe) := fun h =>
    progPlain_programWithR_nil rfl (propsOk_spec hRf h)
  have hplS : (∃ s ∈ sigsR r, s.prop = true) → ProgPlain (dataOf r)
      (programWithR (dataOf r) Rf r.equations extra fe) := by
    rintro ⟨s, hs, hp⟩
    apply hpl
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      simp only [plainCheck, Bool.and_eq_false_iff, List.all_eq_false]
      exact .inl (.inl ⟨e, he, by simp [hp]⟩)
    · rw [freeSigs_prop r s hs] at hp; cases hp
  intro vs htv hRa hLs hFs hWs hLcs hWvs hXs htrustF ⟨hvs, bs, hbs, hsol⟩
  have hTy : typed = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A → ∃ w,
      lookup_var (env_vars (Env.Env [] bs)) x = .Ok w ∧
        O.DetC QEquiv.SQ (.has_type (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] bs) w A)
          true := by
    intro ht x A hA hx
    obtain ⟨w, hw, hwt⟩ := bind_lookup_with _ vs bs hbs (htv ht) x A hx
    exact ⟨w, hw, has_type_vars_det bs [] w hA (hwt (flatTy_ne_fun hA))⟩
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  -- an expression of the plain query holds in the reading `QH`
  have hqhP : ∀ q ∈ plainQuery r, ∃ n, QH G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) n (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol q hq0
    exact ⟨n, SolutionQ.qh (feval_of_truth_q hO hty hS hP hq' hEnv) hn⟩
  have hsolP : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q =
        .Ok (.BoolV true) := by
    intro q hq
    obtain ⟨hq, hf⟩ := mem_queryEv.mp hq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol q hq0
    rcases hn with hn | ⟨hf', _⟩
    · exact ⟨⟨q', hq'⟩, n, feval_of_truth_q hO hty hS hP hq' hEnv hn⟩
    · exact absurd hf' (by simp [fnEqOf] at hf; simp [hf])
  have hplainT : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n
        (Env.Env [] bs) q = .Ok (.BoolV true) := by
    intro t ht
    rcases mem_baseEv ht with ⟨ht, hne⟩ | hc
    swap
    · -- a conjunct of an expression with equalities of function values, which holds in `QH`
      obtain ⟨q, hq, e, he, hb, htr⟩ := mem_conjEv hc
      obtain ⟨n, hn⟩ := hqhP q hq
      refine ⟨e, ?_, htr, n, atomsQ_qh hn e he⟩
      simp only [boolTyB] at hb
      split at hb
      · next k hk =>
        have hk' := infer_sound hD hF _ _ e k hk
        rw [of_decide_eq_true hb] at hk'
        exact hk'
      · cases hb
    obtain ⟨-, ht'⟩ := List.mem_filter.mp ht
    obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF ht'
    have hqP : q ∈ plainQuery r := List.mem_filter.mpr ⟨hq, hqi⟩
    obtain ⟨-, q0, hq0⟩ := query_ty_of_check hD hF q hqP
    obtain ⟨n, hn⟩ := hsol q hq
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · rcases hn with hn | ⟨hf, _⟩
      · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n,
          eval_of_q hqq _ _ (feval_of_truth_q hO hty hS hP hq0 hEnv hn)⟩
      · exact absurd htr (hne q hq hf)
    · exact ⟨p, hpt, htr, n, eval_of_pHolds hpt
        (qh_conds hO (SolutionQ.qh (feval_of_truth_q hO hty hS hP hq0 hEnv) hn) p hp)⟩
  have hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n
        (Env.Env [] bs) q = .Ok v := fun t ht => by
    obtain ⟨q, hq, htr, n, hn⟩ := hplainT t ht
    exact ⟨q, hq, htr, n, _, hn⟩
  have hEP : ∀ e ∈ r.equations, (sigOf e).prop = true →
      PredEq G (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) e :=
    fun e he hp => by
      have hq := peqCheck_of_P (List.all_eq_true.mp hE' e he) hp
      simp only [peqCheck, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact ⟨List.mem_append_left _ (List.mem_map_of_mem he),
        hasBody_of_eq Rf hD hF hS' he (hG e he), hq.1.1.1, hq.1.1.2⟩
  have hpq : ∀ q ∈ propQuery r, PTy (dataOf r) (sigsR r) true
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n, ftruth G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q =
        .Ok true := by
    intro q hq
    obtain ⟨hq0, hni⟩ := List.mem_filter.mp hq
    refine ⟨?_, ?_⟩
    swap
    · obtain ⟨n, hn⟩ := hsol q hq0
      rcases hn with hn | ⟨_, hi, _⟩
      · exact ⟨n, hn⟩
      · simp [hi] at hni
    have hB := hB'
    simp only [baseCheck, Bool.and_eq_true, List.all_eq_true] at hB
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq0
    rcases Bool.or_eq_true_iff.mp (hB.1 s hs) with h' | h'
    · simp [h'] at hni
    · exact pinfer_sound hD hF _ true _ _ h'
  -- the model of the variables and of the codes of the lambdas that are not variables, which are
  -- the closures of their bodies
  have hcore := fun q hq => (hLcs bs hbs q hq).1
  have hcap := fun q hq => (hLcs bs hbs q hq).2
  have hcs := bind_codes (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc
  have hbs' : bind_all (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ++ codesOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc).map Prod.fst)
      (vs ++ closOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc) =
        .Ok (bs ++ codeBinds (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc) := by
    rw [List.map_append]
    exact bind_all_app hbs hcs
  have hvs' : List.Forall₂ (HasV (dataOf r)) (vs ++ closOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc)
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ++ codesOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc).map Prod.snd) := by
    rw [List.map_append]
    exact forall₂_app' hvs (codes_hasV hLk.nodup (codes_cl hcore))
  have hΓ2 : VarsFresh (dataOf r) (sigsR r) ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ++ codesOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc) :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hΓ.types p) (hLk.vars.types p),
      fun p hp => (List.mem_append.mp hp).elim (hΓ.fresh p) (hLk.vars.fresh p)⟩
  have hN := wf_varsModel hS.data hM0 hvs'
  have hw := wf_star (defs (dataOf r) (sigsR r)) (interpP G O
    (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) M0 cd hM0 hN rfl
  have hcalls := fun m => callsOk_starP hO hty hS hP cd hM0 hN rfl m
  have hpcalls := fun m => pcalls_starP hO hty hS hP hPB hplS cd hM0 hN rfl m
  have hvars2 := varsOk_starP (G := G) (O := O)
    (P := programWithR (dataOf r) Rf r.equations extra fe) hΓ2 M0 cd hbs' []
  have hvars := varsOk_left hvars2
  have hcodes := lamCodes_of_vars hbs hvars2
  have hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q =
        .Ok v := fun q hq => ⟨(hsolP q hq).1, (hsolP q hq).2.imp fun _ hn => ⟨_, hn⟩⟩
  refine Inox.Rules.no_agreeing_model_of_accept_rules sound hO hTW hty hS hP hEnv hAccept hr hcheck
    htrust hapart (keeps_codes (env := Env.Env [] bs) hLk) hbase
    (fun e he => ⟨sigOf e, (hE e he).1, (hE e he).prop, bodyOf e, (hE e he).2.1, (hE e he).2.2.1,
      (hE e he).2.2.2.1, (hE e he).2.2.2.2.1⟩)
    (allBodies_ok hO hS.data hP.data (hgs _) hqs)
    (fun _ h _ hsub => holds_reachedCovered hO hTW hty hS hP hNA rfl hEnv hbase rfl rfl hE rfl
        hqs (hgs _) hPB hEP hpq hRr hTy
        (hRa bs hbs) (hLs bs hbs) (hFs bs hbs) (hWs bs hbs)
        (lamEnvOk_of hbs hvs hLk.nodup hcore hcap) (hWvs bs hbs) hX (hXs bs hbs) h hsub)
    (htrustF bs hbs) _ ⟨hcalls, hvars, hpcalls⟩ hcodes ⟨hw, fun t ht => ?_⟩
  by_cases hpb : plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query t = true
  · obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF hpb
    obtain ⟨n, hn⟩ := hqhP q (List.mem_filter.mpr ⟨hq, hqi⟩)
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · rw [htr, tr_of_q hqq]
      exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars
        ((qh_of_q hqq).1 hn) (hasTy_of_q hqq)
    · rw [htr]
      exact bool_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars hpt
        (eval_of_pHolds hpt (qh_conds hO hn p hp))
  · rcases base_of_check hD hF hB' t ht with h | ⟨q, hq, hpt, htr⟩
    · exact absurd h hpb
    obtain ⟨n, hn⟩ := hsol q hq
    rcases hn with hn | ⟨-, hqi, hqh⟩
    · have hpl' := hpl (by
        simp only [plainCheck, Bool.and_eq_false_iff, List.all_eq_false]
        exact .inr ⟨t, ht, by simpa using hpb⟩)
      rw [htr]
      exact pev hO hty hS hP.data hpl' (fun m => call_ty' hO hty hS hP m) hpt n _ true hEnv hn _ hw
        hcalls (fun _ => hpcalls) hvars
    · obtain ⟨-, q', hq'⟩ := query_ty_of_check hD hF q (List.mem_filter.mpr ⟨hq, hqi⟩)
      rw [htr, tr_of_q hq']
      exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hw (hcalls n) hvars
        ((qh_of_q hq').1 hqh) (hasTy_of_q hq')

/-- `no_solutionQ_of_reachedTrAtL_nfX` without extra clauses. -/
theorem no_solutionQ_of_reachedTrAtL_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc)
    (hgs : ∀ env, GuardsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      env r.guards) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit))
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs hLcs hWvs htrustF =>
    no_solutionQ_of_reachedTrAtL_nfX (X := []) sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA hX hLk hgs vs htv hRa hLs hFs hWs hLcs hWvs (fun _ _ _ _ _ hc => by cases hc) htrustF

/-- `no_solution_of_reachedTrAt`, also with the equations `Lc` of the applications of lambdas
that are the closures of their bodies at the values of the solution (`LamClos`), whose instances
at the applications that evaluation goes through the check then takes (`Paths.lamClos`). -/
theorem no_solutionQ_of_reachedTrAtL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit))
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs hLcs hWvs htrustF =>
    no_solutionQ_of_reachedTrAtL_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA hX hLk (guardsOk_steps hr) vs (fun ht => (htv ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa hLs hFs hWs hLcs hWvs htrustF

/-- `no_solutionQ_of_reachedTrAtL_nf`, of the solutions where each expression of the query evaluates. -/
theorem no_solution_of_reachedTrAtL_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 h8 hsol =>
    no_solutionQ_of_reachedTrAtL_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX hLk (guardsOk_steps hr) vs h1 h2 h3 h4 h5 h6 h7 h8
      (solutionQ_of hsol)

/-- `no_solutionQ_of_reachedTrAtL`, of the solutions where each expression of the query evaluates. -/
theorem no_solution_of_reachedTrAtL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 h8 =>
    no_solution_of_reachedTrAtL_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA hX hLk vs (fun ht => (h1 ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) h2 h3 h4 h5 h6 h7 h8

/-- `no_solution_of_reachedTrAt`, requiring oracle typing only on non-function query variables. -/
theorem no_solution_of_reachedTrAt_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs htrustF =>
    no_solution_of_reachedTrAtL_nf (Lc := []) sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA (wit := false) (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil vs htv hRa hLs hFs hWs (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h)
      (fun _ _ h => by cases h) htrustF

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted at the
values of a solution. The query of an accepted certificate has no solution in the program of the
certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedTrAt {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs htrustF =>
    no_solution_of_reachedTrAt_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA vs (fun ht => (htv ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa hLs hFs hWs htrustF

/-- `no_solution_of_reachedTrAt`, requiring oracle typing only on non-function query variables,
of the solutions in the reading `QH`. -/
theorem no_solutionQ_of_reachedTrAt_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hgs : ∀ env, GuardsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      env r.guards) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls [] wit))
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs hWv htrustF =>
    no_solutionQ_of_reachedTrAtL_nf (Lc := []) sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA (wit := wit) (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil hgs vs htv hRa hLs hFs hWs (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h)
      hWv htrustF

/-- `no_solution_of_reachedTrAt`, of the solutions in the reading `QH`. -/
theorem no_solutionQ_of_reachedTrAt {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hgs : ∀ env, GuardsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      env r.guards) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls [] wit))
          (extend r.base r.fresh) r.facts) →
      ¬ SolutionQ G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs hWv htrustF =>
    no_solutionQ_of_reachedTrAt_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
      hRr hNA hgs vs (fun ht => (htv ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa hLs hFs hWs hWv htrustF

/-- The base clauses are true in the models that agree with a solution of the query. -/
theorem base_true_of_solution {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true))
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  intro t ht
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
  obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hplain.2 t ht)
  obtain ⟨n, hn⟩ := hsol q hq
  have ⟨p, hpt, htr, hp⟩ : ∃ p, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p ∧
      feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) p =
        .Ok (.BoolV true) := by
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), eval_of_q hqq _ _ hn⟩
    · exact ⟨p, hpt, htr, eval_of_pHolds hpt (cond_eval hO q hn p hp)⟩
  obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) hpt _ _ hEnv hp
  rw [htr, hM _ hwf (hA.1 n) hA.2]
  rfl


/-- `base_true_of_solution`, of the solutions in the reading `QH`. -/
theorem base_true_of_solutionQR {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
      hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
      QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, -⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU (freeSigs_prop r)
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
  intro t ht
  obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hplain.2 t ht)
  obtain ⟨n, hn⟩ := hsol q hq
  have hqh : QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    rcases hn with hn | ⟨_, hn⟩
    · exact .bool hn
    · exact hn
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · rw [htr, tr_of_q hqq]
    exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2
      ((qh_of_q hqq).1 hqh) (hasTy_of_q hqq)
  · rw [htr]
    exact bool_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2 hpt
      (eval_of_pHolds hpt (qh_conds hO hqh p hp))

/-- `no_solution_of_reachedTr`, requiring oracle typing only on non-function query variables. -/
theorem no_solution_of_reachedTr_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls))) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := fun vs htv hRa hLs hFs hWs =>
  no_solution_of_reachedTrAt_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA vs htv
    hRa hLs hFs hWs fun bs _ => htrustF bs

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted
(`TrustedFacts`). -/
theorem no_solution_of_reachedTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls))) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs =>
    no_solution_of_reachedTr_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr
      hNA htrustF vs (fun ht => (htv ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa hLs hFs hWs

/-- The query of an accepted certificate has no solution in the program of the certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedA {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed Ra Ls = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedTr sound hO hTW hty hAccept hr hcheck htrust hsrc hreached.1.1 hreached.1.2 hG hU
    hRr hNA (trustedFacts_of_all (Inox.Rules.all_coveredMix hreached.2))
/-- What `LamCore` asks of the equation `e` that the certificate decides: all of it but the value
of the code of the lambda, where it is a variable of the query, and the type of its closure. -/
def lamClosB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    (match Γ.lookup c with
      | some C' => tyEqB D C' C
      | none => true) &&
    (S.any fun s => s.app && decide (s.name = (sigOf e).name) &&
      tysEqB D (s.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      tyEqB D s.ret (sigOf e).ret) &&
    decide ((sigOf e).params.map Prod.fst).Nodup &&
    ((sigOf e).params.all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf e).ret).isSome &&
    decide (infer D S (xs ++ Γ) (bodyOf e) = kind D (sigOf e).ret) &&
    decide (e.params = ptys D (sigOf e).params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)))
  | [] => false

/-- The variables that are bound to values have values. -/
theorem bind_lookup_val : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var (env_vars (Env.Env [] bs)) x = .Ok v
  | [], _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, [], bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    cases h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      exact ⟨v, by simp only [env_vars]; rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw⟩ := bind_lookup_val ps vs bs' hbs' x T hx'
      exact ⟨w, by
        simp only [env_vars] at hw ⊢
        rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw⟩

/-- The closure in `env` of the body of the equation `e` is of the type of the code of its lambda,
its first parameter, and where the code has a value in `env`, as a variable of the query, that
value is the value of the lambda in `env`, the closure of its body over what it captures, and the
same value of Logos as the closure in `env`. -/
def LamVal (D : List Data) (env : Env) (e : Equation) : Prop :=
  match (sigOf e).params with
  | (c, C) :: xs => HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
      ∀ cv, lookup_var (env_vars env) c = .Ok cv →
        trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env) ∧
        cv = .ClosureV (lamParams xs) (bodyOf e) (capture env (.Lambda (lamParams xs) (bodyOf e)))
  | [] => True

theorem lamCap_of {D : List Data} {env : Env} {e : Equation} (h : LamVal D env e) :
    LamCap env e := by
  unfold LamVal at h
  unfold LamCap
  split
  · next c C xs hps =>
    rw [hps] at h
    exact fun cv hcv => (h.2 cv hcv).2
  · trivial

theorem lamCore_of_check (hD : DataOk D) (hF : FoData D) {Γ : List (Id × Ty)} {env : Env}
    {e : Equation} (h : lamClosB D S Γ e = true) (hv : LamVal D env e)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    LamCore D S Γ env e := by
  unfold lamClosB at h
  unfold LamVal at hv
  split at h
  · next c C xs hps =>
    rw [hps] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hΓ, s, hs, ⟨⟨happ, hn⟩, hp⟩, hr⟩, hnd⟩, hfr⟩, hk⟩, hi⟩, hpe⟩, hterm⟩ := h
    replace hp := tysEqB_eq hp
    replace hr := tyEqB_eq hr
    have hcΓ : ∀ C', Γ.lookup c = some C' → C' = C ∧ ∃ cv,
        lookup_var (env_vars env) c = .Ok cv ∧
          trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env) := by
      intro C' hC'
      have hΓ' := hΓ
      rw [hC'] at hΓ'
      dsimp only at hΓ'
      obtain ⟨cv, hcv⟩ := hvals c C' hC'
      exact ⟨tyEqB_eq hΓ', cv, hcv, (hv.2 cv hcv).1⟩
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    rw [hk] at hi
    have hty := infer_sound hD hF S (xs ++ Γ) _ k hi
    rw [← kind_spec hk] at hty
    exact ⟨c, C, xs, s, hps, hs, happ, hn, hp, hr, hps ▸ hnd, fun p hp' s' hs' =>
      hfr p (hps ▸ hp') s' hs', hty, hpe, hterm, hvals, hv.1, hcΓ⟩
  · cases h

/-- What the check asks of the equations `Lc` of lambdas: each is that of the closure of its body,
read in its context of `lamCtxs` (`lamClosB`), and their codes that are not variables of the query
are fresh (`codesB`). -/
def lamsCheck (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : Bool :=
  (lamCtxs Γ Lc).all (fun q => lamClosB D S q.2 q.1) && codesB D S Γ r Lc

/-- The equations of `es` that are those of closures of their bodies (`lamClosB`), each read in the
context of the query `Γ` and of the codes `Λ` of those kept before it. -/
def lamsKeep (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Id × Ty) → List Equation → List Equation
  | _, [] => []
  | Λ, e :: es =>
    if lamClosB D S (Γ ++ Λ) e then e :: lamsKeep D S Γ (Λ ++ (codeOf Γ e).toList) es
    else lamsKeep D S Γ Λ es

theorem lamsKeep_ok (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (Λ : List (Id × Ty)) (es : List Equation),
      (lamCtxsFrom Γ Λ (lamsKeep D S Γ Λ es)).all (fun q => lamClosB D S q.2 q.1) = true
  | _, [] => rfl
  | Λ, e :: es => by
    unfold lamsKeep
    split
    · next h =>
      simp only [lamCtxsFrom, List.all_cons, h, Bool.true_and]
      exact lamsKeep_ok D S Γ _ es
    · exact lamsKeep_ok D S Γ Λ es

theorem lamsKeep_sub (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (Λ : List (Id × Ty)) (es : List Equation) (e : Equation), e ∈ lamsKeep D S Γ Λ es → e ∈ es
  | _, [], _, h => by cases h
  | Λ, e0 :: es, e, h => by
    unfold lamsKeep at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lamsKeep_sub D S Γ _ es e h)
    · exact List.mem_cons_of_mem _ (lamsKeep_sub D S Γ Λ es e h)

/-- The equations of the applications of the lambdas of `r` that are those of closures of their
bodies, up to the values of their codes (`lamClosB`), where the bodies read the variables of the
query and the codes of the lambdas before them as variables: all of them where their codes that are
not variables of the query are fresh (`codesB`), and otherwise those whose codes are variables. -/
def lamsOf (r : TermSteps) : List Equation :=
  -- the bodies read the variables of the query and the codes of the lambdas as variables, and
  -- not as calls of functions of no parameters (`globalsOf`)
  let L0 := r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query ++
      codesOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.lambdas).map Prod.fst }
  let L := lamsKeep (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    [] L0
  if codesB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r L
  then L
  else lamsKeep (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) []
    (L0.filter fun e => (codeOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e).isNone)

theorem codesOf_nil_of {Γ : List (Id × Ty)} :
    ∀ L : List Equation, (∀ e ∈ L, codeOf Γ e = none) → codesOf Γ L = []
  | [], _ => rfl
  | e :: L, h => by
    rw [codesOf_cons, h e List.mem_cons_self, codesOf_nil_of L fun e' he' =>
      h e' (List.mem_cons_of_mem _ he')]
    rfl

theorem lamsOf_all (r : TermSteps) : lamsCheck r (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (lamsOf r) = true := by
  unfold lamsOf lamsCheck
  dsimp only
  split
  · next h =>
    rw [h, Bool.and_true]
    exact lamsKeep_ok _ _ _ [] _
  · rw [Bool.and_eq_true]
    refine ⟨lamsKeep_ok _ _ _ [] _, ?_⟩
    unfold codesB
    rw [codesOf_nil_of _ fun e he => Option.isNone_iff_eq_none.mp
      (List.mem_filter.mp (lamsKeep_sub _ _ _ [] _ e he)).2]
    simp [varsCheck]

/-- The pair of a lambda of `lamEnvs` and its context is one of `lamCtxs`. -/
theorem ctx_mem_of_env {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation}
    {q : Equation × List (Id × Ty) × Env} (h : q ∈ lamEnvs Γ env Lc) :
    (q.1, q.2.1) ∈ lamCtxs Γ Lc := by
  rw [← lamEnvs_ctx Γ env Lc]
  exact List.mem_map_of_mem h

/-- The variables of the context of each lambda of `lamEnvs` have values in its environment. -/
theorem lamEnvs_vals {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    {Lc : List Equation} (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    (hnd : ((codesOf Γ Lc).map Prod.fst).Nodup) :
    ∀ q ∈ lamEnvs Γ (.Env [] bs) Lc, ∀ x T, q.2.1.lookup x = some T →
      ∃ v, lookup_var (env_vars q.2.2) x = .Ok v := by
  intro q hq x T hx
  obtain ⟨Λ, acc, h1, h2, h3, -, -⟩ := lamEnvs_struct hnd q hq
  rw [h1] at hx
  rw [h2]
  simp only [env_vars]
  cases hΓ : Γ.lookup x with
  | some T' =>
    obtain ⟨v, hv⟩ := bind_lookup_val Γ vs bs hbs x T' hΓ
    simp only [env_vars] at hv
    exact ⟨v, lookup_var_append_ok acc hv⟩
  | none =>
    rw [lookup_append_none hΓ] at hx
    obtain ⟨-, -, v, hv⟩ := h3 x T hx
    have := lookup_bind_not acc hbs (not_mem_of_lookup_none hΓ)
    rw [append_env_eq] at this
    exact ⟨v, by rw [this]; exact hv⟩

/-- The query of an accepted certificate has no solution where its variables of the lambdas of
the equations `Lc` are the closures of their bodies, up to what the script tells apart
(`LamVal`, `lamClosB`): the check also takes the instances of these equations at the applications that
evaluation goes through. The facts that the check doesn't cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedLTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (Inox.Rules.coveredMix r (reachedCoveredT r Rf [] false [] [] Lc wit))) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hLv hWv => no_solution_of_reachedTrAtL sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU
    (Rr := []) (Ra := []) (Ls := []) (fun _ h _ => by cases h)
    (fun h => h.elim (fun h => absurd rfl h) (fun h => absurd rfl h)) hX
    (by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2)
    vs (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs q hq => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      simp only [lamsCheck, Bool.and_eq_true] at hLc
      exact ⟨lamCore_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc.1 _ (ctx_mem_of_env hq)) (hLv bs hbs q hq)
        (lamEnvs_vals hbs (codesFresh_of_check (foData_of_check hsrc'.1.1.1.1) hLc.2).nodup q hq),
        lamCap_of (hLv bs hbs q hq)⟩)
    hWv fun bs _ => htrustF bs

/-- `no_solution_of_reachedLTr` where the check covers every fact. -/
theorem no_solution_of_reachedL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf [] false [] [] Lc wit = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : lamsCheck r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc, LamVal (dataOf r) q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedLTr sound hO hTW hty hAccept hr hcheck htrust hsrc hreached.1.1 hreached.1.2 hG hU hLc hX
    (trustedFacts_of_all (Inox.Rules.all_coveredMix hreached.2))

/-- `no_solution_of_reachedA` without refinements of results at applied codes. -/
theorem no_solution_of_reachedU {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed [] = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv => no_solution_of_reachedA sound hO hTW hty hAccept hr hcheck htrust hsrc hreached hG hU hRr
    (fun h => h.elim hNA fun h => absurd rfl h)
    vs htv (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) fun _ _ h => absurd rfl h

/-- `no_solution_of_reachedU` where the variables of the query may not be of their types in the
program. -/
theorem no_solution_of_reachedX {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckX r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs => no_solution_of_reachedU (typed := false) sound hO hTW hty hAccept hr hcheck htrust hsrc hreached
    hG hU hRr hNA vs (fun h => by cases h)

/-- `no_solution_of_reachedU` where the variables of the query are of their types in the program:
the check takes the instances of the quantifiers that the query assumes at its variables. -/
theorem no_solution_of_reachedT {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckT r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type (programWithR (dataOf r) Rf r.equations extra fe)
        (Env.Env [] []) v T) true) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h => no_solution_of_reachedU (typed := true) sound hO hTW hty hAccept hr hcheck htrust hsrc
    hreached hG hU hRr hNA vs (fun _ => h)

/-- `no_solution_of_reachedX` where the results of the free functions have no refinements. -/
theorem no_solution_of_reachedR {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckR r Rf = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedX (Rr := []) sound hO hTW hty hAccept hr hcheck htrust hsrc hreached hG hU
    (fun _ he => by cases he) (fun h => absurd rfl h)

/-- `no_solution_of_reachedR` in the program without refinements. -/
theorem no_solution_of_reached {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simpa only [programWithR_nil] using no_solution_of_reachedR (Rf := []) (fe := .NoFunctionEquality) sound hO hTW hty hAccept hr
    hcheck htrust hsrc hreached hG (by simpa only [programWithR_nil] using hU)

/-- `no_solution_of_reached` for a certificate whose query and equations call only functions that
the equations define: the query has no solution in the program of the equations. -/
theorem no_solution_of_reached_closed {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) (hfree : freeSigs r = [])
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none) :
    ∀ vs, ¬ Solution G O (programOf (dataOf r) r.equations) (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsOf r.equations) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  have h := no_solution_of_reached (G := G) (O := O) sound hO hTW hty hAccept hr hcheck htrust hsrc hreached
    (extra := []) hG (by rw [hfree]; exact ⟨fun s hs => by simp at hs, fun s hs => by simp at hs, ordOk_of_none fun s hs => by simp at hs⟩)
  simpa [hfree, programWith_nil, sigsR] using h

end Inox.Bridge
