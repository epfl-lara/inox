/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop
import Inox.TypingClass

/-!
# Quantifiers over more parameters

The rules `merge` and `prenex` make a quantifier over the parameters `x :: xr` of a body `S` into
one over `x :: xr ++ zs` of a body `R`, where `S` holds as `R` does for the values of `zs`:
where `S` holds, `R` holds for all values of the types of `zs`, and where it fails, `R` fails for
some (`qext`). The parameters `xr` and `zs` are of simple types (`Merged.simplePs`), whose typing
doesn't depend on the environment and is well-founded, and `xr` have values (`Drop.inhab`), so
that the typing of `x` is well-founded where that of the outer quantifier is (`head_wf_inhab`).
The names of `zs` aren't those of `x :: xr`, so the bindings of an instance of the result are
those of the instances of the outer quantifier and of `zs`, in another order (`lookup_append_comm`),
and `R` holds or fails alike in both (`envInv`): truth reads only the values of the free variables,
since what closures and propositions capture is in the order of the names (`Local.Agree`).

A quantifier over `zs` of `b` is one over other names `zs'` of `b'`, `b` where `zs` are renamed
(`substs`), when neither reads the other's names (`inst_rename`).

`tav X e` says that `e` holds or fails alike where the variables outside `X` have the same values
(`tav_transfer`): no variable of `X` is free in `e` (`Drop.offX`), or `e` is of the fragment of
`Drop.avoids` or a quantifier over parameters of simple types of a body of that fragment.
-/

namespace Inox.Steps.Quant

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged

/-! ## Environments -/

theorem append_env_append : ∀ (bs cs vars : List Binding),
    append_env (bs ++ cs) vars = append_env bs (append_env cs vars)
  | [], _, _ => rfl
  | b :: bs, cs, vars => by
    simp only [List.cons_append, append_env, append_env_append bs cs vars]

theorem param_ids_append : ∀ (ps qs : List Param),
    param_ids (ps ++ qs) = param_ids ps ++ param_ids qs
  | [], _ => rfl
  | .Param _ _ :: ps, qs => by simp only [List.cons_append, param_ids, param_ids_append ps qs]

theorem bind_all_append : ∀ {xs : List Id} {vs : List Value} {bs : List Binding}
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
      simp only [List.cons_append, bind_all, bind_all_append hb h']
    · cases h
    · cases h

/-- A binding of another variable doesn't change the value of a variable. -/
theorem lookup_append_skip (y z : Id) (w : Value) (rest : List Binding) (hyz : y ≠ z) :
    ∀ cs : List Binding, lookup_var (append_env cs (.Binding z w :: rest)) y =
      lookup_var (append_env cs rest) y
  | [] => by simp [append_env, lookup_var, hyz]
  | .Binding _ _ :: cs => by
    simp only [append_env, lookup_var, lookup_append_skip y z w rest hyz cs]

/-- Bindings in front of environments whose variables outside `X` have the same values keep them
so. -/
theorem lookup_append_congr {X : List Id} {V V' : List Binding}
    (h : ∀ y, y ∉ X → lookup_var V y = lookup_var V' y) :
    ∀ (cs : List Binding) (y : Id), y ∉ X →
      lookup_var (append_env cs V) y = lookup_var (append_env cs V') y
  | [], y, hy => by simpa [append_env] using h y hy
  | .Binding _ _ :: cs, y, hy => by
    simp only [append_env, lookup_var, lookup_append_congr h cs y hy]

/-- Bindings of distinct variables in another order give variables the same values. -/
theorem lookup_append_comm (vars : List Binding) : ∀ (bs cs : List Binding),
    (∀ y ∈ Inox.Scoped.bkeys bs, y ∉ Inox.Scoped.bkeys cs) → ∀ y,
      lookup_var (append_env bs (append_env cs vars)) y =
        lookup_var (append_env cs (append_env bs vars)) y
  | [], cs, _, y => by simp [append_env]
  | .Binding z w :: bs, cs, h, y => by
    have hz : z ∉ Inox.Scoped.bkeys cs := h z (by simp [Inox.Scoped.bkeys])
    have ih := lookup_append_comm vars bs cs
      (fun y hy => h y (by simp [Inox.Scoped.bkeys, hy])) y
    by_cases hyz : y = z
    · subst hyz
      simp only [append_env]
      rw [lookup_append_out cs _ _ hz]
      simp [lookup_var]
    · simp only [append_env]
      rw [lookup_append_skip y z w _ hyz cs]
      simp [lookup_var, hyz, ih]

/-- The value of a variable that values of distinct variables bind. -/
theorem lookup_bind_mem (X : List Binding) : ∀ {ids : List Id} {ws : List Value}
    {cs : List Binding}, bind_all ids ws = .Ok cs → ids.Nodup → ∀ {z : Id} {w : Value},
      (z, w) ∈ ids.zip ws → lookup_var (append_env cs X) z = .Ok w
  | [], [], _, _, _, _, _, hm => by simp at hm
  | [], _ :: _, _, h, _, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _, _ => by simp [bind_all] at h
  | a :: ids, u :: ws, cs, h, hnd, z, w, hm => by
    simp only [bind_all] at h
    split at h
    · next cs' hc =>
      cases h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      simp only [append_env, lookup_var]
      rcases hm with ⟨rfl, rfl⟩ | hm
      · simp
      · have hza : z ≠ a := by
          intro hc'
          subst hc'
          exact (List.nodup_cons.mp hnd).1 (List.of_mem_zip hm).1
        simp [hza, lookup_bind_mem X hc (List.nodup_cons.mp hnd).2 hm]
    · cases h
    · cases h

theorem zip_pair : ∀ {ids ids' : List Id} {ws : List Value}, ids.length = ws.length →
    ids'.length = ws.length → ∀ {a a' : Id}, (a, a') ∈ ids.zip ids' →
      ∃ w, (a, w) ∈ ids.zip ws ∧ (a', w) ∈ ids'.zip ws
  | [], _, _, _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, _, _, hm => by simp at hm
  | _ :: _, _ :: _, [], h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, w :: _, h, h', _, _, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨w, by simp, by simp⟩
    · obtain ⟨u, h1, h2⟩ := zip_pair (by simpa using h) (by simpa using h') hm
      exact ⟨u, by simp [h1], by simp [h2]⟩

/-! ## Typing of parameters of simple types -/

mutual
/-- A simple type reads no variable. -/
theorem occurs_simpleTy (z : Id) : ∀ (t : Ty), simpleTy t = true → occurs_free_type z t = false
  | t, h => by
    cases t with
    | TupleType ts =>
      simp only [simpleTy] at h
      simp only [occurs_free_type]
      exact occurs_simpleTys z ts h
    | _ => simp_all [simpleTy, occurs_free_type]

/-- Simple types read no variable. -/
theorem occurs_simpleTys (z : Id) : ∀ (ts : List Ty), simpleTys ts = true →
    occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [simpleTys, Bool.and_eq_true] at h
    simp only [occurs_free_types, occurs_simpleTy z t h.1, occurs_simpleTys z ts h.2, Bool.or_self]
end

/-- Parameters of simple types read no variable. -/
theorem occurs_simplePs (z : Id) : ∀ (ps : List Param), simplePs ps = true →
    occurs_free_params z ps = false
  | [], _ => by simp [occurs_free_params]
  | .Param _ t :: ps, h => by
    simp only [simplePs, Bool.and_eq_true] at h
    simp [occurs_free_params, occurs_simpleTy z t h.1, occurs_simplePs z ps h.2]

theorem simplePs_append : ∀ (ps qs : List Param), simplePs ps = true → simplePs qs = true →
    simplePs (ps ++ qs) = true
  | [], _, _, h => h
  | .Param _ _ :: ps, qs, h, h' => by
    simp only [simplePs, Bool.and_eq_true] at h
    simp only [List.cons_append, simplePs, h.1, simplePs_append ps qs h.2 h', Bool.and_self]

/-- Parameters `ps` with the names `ids`. -/
def rn : List Param → List Id → List Param
  | .Param _ T :: ps, y :: ys => .Param y T :: rn ps ys
  | _, _ => []

theorem rn_ids : ∀ (ps : List Param) (ys : List Id), ys.length = ps.length →
    param_ids (rn ps ys) = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | .Param _ _ :: ps, y :: ys, h => by
    simp only [rn, param_ids, rn_ids ps ys (by simpa using h)]

theorem rn_simple : ∀ (ps : List Param) (ys : List Id), simplePs ps = true →
    simplePs (rn ps ys) = true
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param _ _ :: ps, _ :: ys, h => by
    simp only [simplePs, Bool.and_eq_true] at h
    simp only [rn, simplePs, h.1, rn_simple ps ys h.2, Bool.and_self]

section
variable {O : Oracle} {P : Program}

theorem pht_cons (hO : O.Sound) {env : Env} {v : Value} {vs : List Value} {x : Id} {T : Ty}
    {ps : List Param} (hw : O.WF (.params_have_types P env (v :: vs) (.Param x T :: ps))) :
    O.params_have_types P env (v :: vs) (.Param x T :: ps) =
      (O.has_type P env v T && O.params_have_types P (env_bind env x v) vs ps) := by
  rw [hO.params_have_types _ _ _ _ hw]

theorem pht_consC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {env : Env} {v : Value}
    {vs : List Value} {x : Id} {T : Ty} {ps : List Param}
    (hw : O.WFC (.params_have_types P env (v :: vs) (.Param x T :: ps))) :
    O.params_have_types P env (v :: vs) (.Param x T :: ps) =
      (O.has_type P env v T && O.params_have_types P (env_bind env x v) vs ps) := by
  rw [(hTW.so hO).params_have_types _ _ _ _ hw]

theorem pht_nil (hO : O.Sound) (env : Env) :
    O.params_have_types P env [] [] = true := by
  rw [hO.params_have_types _ _ _ _ (by wf_leaf)]

/-- The typing of values of parameters of simple types, then of others of simple types. -/
theorem pht_append (hO : O.Sound) : ∀ (ps qs : List Param), simplePs ps = true →
    simplePs qs = true → ∀ (env env' : Env) (vs ws : List Value), vs.length = ps.length →
      O.params_have_types P env (vs ++ ws) (ps ++ qs) =
        (O.params_have_types P env vs ps && O.params_have_types P env' ws qs)
  | [], qs, _, hq, env, env', [], ws, _ => by
    rw [pht_nil hO env]
    simpa using params_have_types_ext hO qs hq env env' ws
  | [], _, _, _, _, _, _ :: _, _, hl => by simp at hl
  | _ :: _, _, _, _, _, _, [], _, hl => by simp at hl
  | .Param x T :: ps, qs, hp, hq, env, env', v :: vs, ws, hl => by
    have hp' := hp
    simp only [simplePs, Bool.and_eq_true] at hp'
    have hpq : simplePs (.Param x T :: (ps ++ qs)) = true := simplePs_append _ _ hp hq
    simp only [List.cons_append]
    rw [pht_cons hO (simplePs_wf (O := O) (Q := P) _ hpq env (v :: (vs ++ ws))),
      pht_cons hO (simplePs_wf (O := O) (Q := P) _ hp env (v :: vs)),
      pht_append hO ps qs hp'.2 hq (env_bind env x v) env' vs ws (by simpa using hl), Bool.and_assoc]

/-- Renaming parameters of simple types doesn't change their typing. -/
theorem pht_rn (hO : O.Sound) : ∀ (ps : List Param) (ys : List Id), simplePs ps = true →
    ys.length = ps.length → ∀ env vs,
      O.params_have_types P env vs (rn ps ys) = O.params_have_types P env vs ps
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | .Param x T :: ps, y :: ys, h, hl, env, vs => by
    have h' := h
    simp only [simplePs, Bool.and_eq_true] at h'
    have hr : simplePs (.Param y T :: rn ps ys) = true := by
      simpa [rn] using rn_simple (.Param x T :: ps) (y :: ys) h
    cases vs with
    | nil =>
      simp only [rn]
      rw [hO.params_have_types _ _ _ _ (by wf_leaf), hO.params_have_types _ _ _ _ (by wf_leaf)]
    | cons v vs =>
      simp only [rn]
      rw [pht_cons hO (simplePs_wf (O := O) (Q := P) _ hr env (v :: vs)),
        pht_cons hO (simplePs_wf (O := O) (Q := P) _ h env (v :: vs)),
        pht_rn hO ps ys h'.2 (by simpa using hl) (env_bind env y v) vs,
        params_have_types_ext hO ps h'.2 (env_bind env y v) (env_bind env x v) vs]

/-- The typing of a value of the first parameter is well-founded where that of the parameters is,
when the others have values. -/
theorem head_wf_inhab (hO : O.Sound) {env : Env} {u : Value} {x : Id} {T : Ty}
    {xr : List Param} (hin : inhab xr = true)
    (hwo : ∀ vs, O.WF (.params_have_types P env vs (.Param x T :: xr))) :
    O.WF (.has_type P env u T) := by
  obtain ⟨vs0, hvs0⟩ := inhab_vals_det (P := P) hO xr hin (env_bind env x u)
  have hw := hwo (u :: vs0)
  have htail : O.params_have_types P (env_bind env x u) vs0 xr = true := hO.det hvs0
  have hq : O.params_have_types P env (u :: vs0) (.Param x T :: xr) = O.has_type P env u T := by
    rw [pht_cons hO hw, htail, Bool.and_true]
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, htail, hq])

/-! ## Truth -/

theorem tmono (hO : O.Sound) {n m : Int} (hle : n ≤ m) {E : Env} {e : Expr} {c : Bool}
    (h : ftruth noGraph O P n E e = .Ok c) : ftruth noGraph O P m E e = .Ok c :=
  (Inox.FMono.ftruth_mono_allA (G := noGraph) hO (Asm.Le.refl _) hle e E).ok h

/-- An expression of Boolean shape holds or fails as its Boolean value says. -/
theorem truth_bool {m : Int} {E : Env} {e : Expr} {c : Bool} (hs : boolShaped 1000 e = true) :
    ftruth noGraph O P m E e = .Ok c ↔ feval noGraph O P m E e = .Ok (.BoolV c) :=
  ⟨fun h => Inox.FMono.ftruth_bool h (fun _ hv => boolShaped_bool m E 1000 e hs hv),
   Inox.FMono.ftruth_of_bool⟩

theorem allA_rel {m m' : Int} {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun a a' => ∀ c, ftruth noGraph O P m E a = .Ok c →
      ftruth noGraph O P m' E' a' = .Ok c) es es' →
    ∀ {r : Bool}, ftruth_all noGraph O P m E es = .Ok r → ftruth_all noGraph O P m' E' es' = .Ok r
  | [], [], .nil, r, h => by
    rw [ftruth_allA] at h ⊢
    exact h
  | a :: es, a' :: es', .cons ha hes, r, h => by
    rw [ftruth_allA] at h ⊢
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
    | Ok b =>
      have hb' := ha b hv
      cases b with
      | true => simp [hv] at h; simp [hb']; exact allA_rel hes h
      | false => simp [hv] at h; simp [hb']; exact h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_rel {m m' : Int} {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun a a' => ∀ c, ftruth noGraph O P m E a = .Ok c →
      ftruth noGraph O P m' E' a' = .Ok c) es es' →
    ∀ {r : Bool}, ftruth_any noGraph O P m E es = .Ok r → ftruth_any noGraph O P m' E' es' = .Ok r
  | [], [], .nil, r, h => by
    rw [ftruth_anyA] at h ⊢
    exact h
  | a :: es, a' :: es', .cons ha hes, r, h => by
    rw [ftruth_anyA] at h ⊢
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E a with
    | Ok b =>
      have hb' := ha b hv
      cases b with
      | true => simp [hv] at h; simp [hb']; exact h
      | false => simp [hv] at h; simp [hb']; exact anyA_rel hes h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem allA_true_mem {m : Int} {E : Env} : ∀ {es : List Expr},
    ftruth_all noGraph O P m E es = .Ok true → ∀ a ∈ es, ftruth noGraph O P m E a = .Ok true
  | [], _, _, hm => by simp at hm
  | e :: es, h, a, hm => by
    rw [ftruth_allA] at h
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | true =>
        simp [hv] at h
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv
        · exact allA_true_mem h a hm
      | false => simp [hv] at h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_false_mem {m : Int} {E : Env} : ∀ {es : List Expr},
    ftruth_any noGraph O P m E es = .Ok false → ∀ a ∈ es, ftruth noGraph O P m E a = .Ok false
  | [], _, _, hm => by simp at hm
  | e :: es, h, a, hm => by
    rw [ftruth_anyA] at h
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | false =>
        simp [hv] at h
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv
        · exact anyA_false_mem h a hm
      | true => simp [hv] at h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

/-- A disjunction that holds holds by its operands before the last where the last doesn't hold. -/
theorem anyA_init {m : Int} {E : Env} : ∀ {pre : List Expr} {q : Expr},
    ftruth_any noGraph O P m E (pre ++ [q]) = .Ok true →
      ftruth noGraph O P m E q ≠ .Ok true → ftruth_any noGraph O P m E pre = .Ok true
  | [], q, h, hq => by
    rw [List.nil_append, ftruth_anyA] at h
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E q with
    | Ok b =>
      cases b with
      | true => exact absurd hv hq
      | false => simp [hv, ftruth_anyA] at h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h
  | e :: pre, q, h, hq => by
    rw [List.cons_append, ftruth_anyA] at h
    rw [ftruth_anyA]
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | true => simp
      | false => simp [hv] at h; simp; exact anyA_init h hq
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_append_true {m : Int} {E : Env} : ∀ {pre : List Expr} (post : List Expr),
    ftruth_any noGraph O P m E pre = .Ok true → ftruth_any noGraph O P m E (pre ++ post) = .Ok true
  | [], _, h => by rw [ftruth_anyA] at h; cases h
  | e :: pre, post, h => by
    rw [ftruth_anyA] at h
    rw [List.cons_append, ftruth_anyA]
    cases hv : ftruthA (asmC noGraph O P) noGraph O P m E e with
    | Ok b =>
      cases b with
      | true => simp
      | false => simp [hv] at h; simp; exact anyA_append_true post h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem forall2_self {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) →
    List.Forall₂ R l l
  | [], _ => .nil
  | a :: _, h =>
    .cons (h a List.mem_cons_self) (forall2_self fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) :
    ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem all_not_contains {xs ys : List Id} (h : xs.all (fun y => !ys.contains y) = true) :
    ∀ y ∈ xs, y ∉ ys := by
  intro y hy hy'
  have h1 : y ∉ ys := by simpa using List.all_eq_true.mp h y hy
  exact h1 hy'

theorem f2_mid {α : Type} {R : α → α → Prop} {q q' : α} : ∀ {pre post : List α},
    (∀ a ∈ pre ++ post, R a a) → R q q' → List.Forall₂ R (pre ++ q :: post) (pre ++ q' :: post)
  | [], _, hp, hq => .cons hq (forall2_self fun a ha => hp a (by simpa using ha))
  | a :: _, _, hp, hq =>
    .cons (hp a List.mem_cons_self) (f2_mid (fun b hb => hp b (List.mem_cons_of_mem _ hb)) hq)

/-! ## Expressions that hold or fail alike in environments -/

/-- `e` holds or fails alike where the variables outside `X` have the same values. -/
def tav (X : List Id) (e : Expr) : Bool :=
  offX X e || avoids X e || match e with
    | .Forall ps b => simplePs ps && avoids X b
    | _ => false

theorem tav_transfer (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ y, y ∉ X → lookup_var vs y = lookup_var vs' y) {e : Expr} (he : tav X e = true)
    {m : Int} {c : Bool} (ht : ftruth noGraph O P m (.Env tys vs) e = .Ok c) :
    ftruth noGraph O P m (.Env tys vs') e = .Ok c := by
  unfold tav at he
  rcases Bool.or_eq_true_iff.mp he with ha | hf
  rcases Bool.or_eq_true_iff.mp ha with ho | ha
  · rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) m tys _ _
      fun z hz => h z fun hzX => by
        have := List.all_eq_true.mp ho z hzX
        rw [hz] at this; cases this]
    exact ht
  · rw [← ftruth_avoids h ha]; exact ht
  · split at hf
    · next ps b =>
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hps, hb⟩ := hf
      rw [Inox.FMono.ftruth_forall] at ht ⊢
      have hw : ∀ us, O.WF (.params_have_types P
          (capture (.Env tys vs') (.Forall ps (.BooleanLiteral true))) us ps) :=
        fun us => simplePs_wf (O := O) (Q := P) ps hps _ us
      have hty : ∀ us, O.params_have_types P
          (capture (.Env tys vs') (.Forall ps (.BooleanLiteral true))) us ps =
          O.params_have_types P (capture (.Env tys vs) (.Forall ps (.BooleanLiteral true))) us ps :=
        fun us => params_have_types_ext hO ps hps _ _ us
      have hinst : ∀ us n d, O.params_have_types P
          (capture (.Env tys vs) (.Forall ps (.BooleanLiteral true))) us ps = true →
          ftinstance noGraph O P n (.Env tys vs) ps us b = .Ok d →
          ftinstance noGraph O P n (.Env tys vs') ps us b = .Ok d := by
        intro us n d hus hi
        obtain ⟨cs, hcs⟩ := bind_of_length (param_ids ps) us
          (by rw [param_ids_length]; exact params_length hO hus)
        simp only [ftinstanceA, hcs] at hi ⊢
        rw [← ftruth_avoids (lookup_append_congr h cs) hb]
        exact hi
      cases c with
      | false =>
        obtain ⟨us, -, hus, n, hn⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
        exact (Inox.FLocal.asmC_false_iff hO).2 ⟨us, hTW.wfc (hw us), by rw [hty]; exact hus, n, hinst us n _ hus hn⟩
      | true =>
        have hall := (Inox.FLocal.asmC_true_iff hO).1 ht
        refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus => ?_
        have hus := hus (hTW.wfc (hw us))
        rw [hty] at hus
        obtain ⟨n, hn⟩ := hall us fun _ => hus
        exact ⟨n, hinst us n _ hus hn⟩
    · simp at hf

/-! ## The quantifier over more parameters -/

/-- `R` holds or fails alike in environments whose variables have the same values. -/
def EnvInv (O : Oracle) (P : Program) (R : Expr) : Prop :=
  ∀ (m : Int) (tys : List TypeBinding) (vs vs' : List Binding) (c : Bool),
    (∀ y, lookup_var vs y = lookup_var vs' y) →
    ftruth noGraph O P m (.Env tys vs) R = .Ok c → ftruth noGraph O P m (.Env tys vs') R = .Ok c

/-- Truth reads only the values of the free variables, in whatever order the environment binds
them. -/
theorem envInv (R : Expr) : EnvInv O P R := fun m tys _ _ _ hl ht => by
  rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 R (Nat.lt_succ_self _) m tys _ _
    fun z _ => hl z]
  exact ht

/-- The quantifier over `x :: xr` of `S` is the quantifier over `x :: xr ++ zs` of `R`, where `S`
holds where `R` holds for all values of `zs`, and fails where `R` fails for some. -/
theorem qext (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {x : Id} {T : Ty} {xr zs : List Param} {S R : Expr}
    (hxr : simplePs xr = true) (_hin : inhab xr = true) (hzs : simplePs zs = true)
    (hd : ∀ y ∈ param_ids (.Param x T :: xr), y ∉ param_ids zs)
    (hR : EnvInv O P R)
    (hT : ∀ m E, ftruth noGraph O P m E S = .Ok true → ∀ ws,
      O.params_have_types P E ws zs = true → ∃ m', ftinstance noGraph O P m' E zs ws R = .Ok true)
    (hF : ∀ m E, ftruth noGraph O P m E S = .Ok false → ∃ ws,
      O.params_have_types P E ws zs = true ∧ ∃ m', ftinstance noGraph O P m' E zs ws R = .Ok false)
    {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth noGraph O P fuel env (.Forall (.Param x T :: xr) S) = .Ok r) :
    ∃ m, ftruth noGraph O P m env (.Forall (.Param x T :: (xr ++ zs)) R) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  have hxzs := simplePs_append xr zs hxr hzs
  -- The types of the parameters read the variables that the type of `x` reads.
  obtain ⟨E, hE⟩ : ∃ E, capture (.Env tys vars) (.Forall (.Param x T :: xr) (.BooleanLiteral true))
      = E := ⟨_, rfl⟩
  rw [hE] at hcase
  have heq : capture (.Env tys vars) (.Forall (.Param x T :: (xr ++ zs)) (.BooleanLiteral true))
      = E := by
    rw [← hE]
    simp only [capture, Inox.Local.trim_eq]
    congr 3
    funext z
    simp [occurs_free, occurs_free_params, occurs_simplePs z _ hxr, occurs_simplePs z _ hxzs]
  -- The typing of the parameters is well-founded where that of the first one is.
  have hwm : ∀ u us, O.WFC (.has_type P E u T) →
      O.WFC (.params_have_types P E (u :: us) (.Param x T :: (xr ++ zs))) :=
    fun u us hH => hTW.wfc_params_cons hH (hTW.wfc (simplePs_wf (O := O) (Q := P) _ hxzs _ _))
  have hty : ∀ u vs ws, vs.length = xr.length → ∀ E2,
      O.WFC (.params_have_types P E (u :: (vs ++ ws)) (.Param x T :: (xr ++ zs))) →
      O.WFC (.params_have_types P E (u :: vs) (.Param x T :: xr)) →
      O.params_have_types P E (u :: (vs ++ ws)) (.Param x T :: (xr ++ zs)) =
        (O.params_have_types P E (u :: vs) (.Param x T :: xr) &&
          O.params_have_types P E2 ws zs) := by
    intro u vs ws hl E2 hwn hws
    rw [pht_consC hO hTW hwn, pht_consC hO hTW hws, pht_append hO xr zs hxr hzs _ E2 vs ws hl,
      Bool.and_assoc]
  have hinst : ∀ u vs ws B m c, bind_all (param_ids (.Param x T :: xr)) (u :: vs) = .Ok B →
      ws.length = zs.length →
      ftinstance noGraph O P m (.Env tys (append_env B vars)) zs ws R = .Ok c →
      ftinstance noGraph O P m (.Env tys vars) (.Param x T :: (xr ++ zs)) (u :: (vs ++ ws)) R =
        .Ok c := by
    intro u vs ws B m c hB hl hi
    obtain ⟨cs, hcs⟩ := bind_of_length (param_ids zs) ws (by rw [param_ids_length]; exact hl)
    have hb : bind_all (param_ids (.Param x T :: (xr ++ zs))) (u :: (vs ++ ws)) = .Ok (B ++ cs) := by
      have h := bind_all_append hB hcs
      simpa [param_ids, param_ids_append] using h
    simp only [ftinstanceA, hcs] at hi
    simp only [ftinstanceA, hb]
    rw [append_env_append]
    refine hR m tys _ _ c (fun y => ?_) hi
    refine (lookup_append_comm vars B cs (fun y hy => ?_) y).symm
    rw [Inox.Scoped.bind_all_keys hB] at hy
    rw [Inox.Scoped.bind_all_keys hcs]
    exact hd y hy
  rcases hcase with ⟨rfl, us, hwus, hus, m, hm⟩ | ⟨rfl, hall⟩
  · have hl := params_length hO hus
    cases us with
    | nil => simp at hl
    | cons u vs =>
      have hl' : vs.length = xr.length := by simpa using hl
      obtain ⟨B, hB⟩ := bind_of_length (param_ids (.Param x T :: xr)) (u :: vs)
        (by rw [param_ids_length]; exact hl)
      simp only [ftinstanceA, hB] at hm
      obtain ⟨ws, hws, m', hm'⟩ := hF m _ hm
      have hlw := params_length hO hws
      have hwn := hwm u (vs ++ ws) (hTW.wfc_params_head hO hus)
      refine (Inox.FLocal.asmC_false_iff hO).2 ⟨u :: (vs ++ ws), by rw [heq]; exact hwn, ?_, m',
        hinst u vs ws B m' false hB hlw hm'⟩
      rw [heq, hty u vs ws hl' (.Env tys (append_env B vars)) hwn hwus, hus, hws, Bool.and_self]
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus => ?_
    rw [heq] at hus
    cases us with
    | nil =>
      have := params_length hO (hus (by wfc_leaf))
      simp at this
    | cons u rest =>
      -- The typing of the other parameters holds, or that of all of them is determined `false`.
      have hwt := simplePs_wf (O := O) (Q := P) _ hxzs (env_bind E x u) rest
      have hTN : O.params_have_types P (env_bind E x u) rest (xr ++ zs) = true := by
        cases hv : O.params_have_types P (env_bind E x u) rest (xr ++ zs)
        · have hd := hTW.detC_of_det (hO.det_answer hwt)
          simp only [Oracle.answer, hv] at hd
          have hnf := hTW.params_cons_false_tail (x := x) (t := T) (v := u) hd
          have := hus ⟨_, hnf⟩
          rw [show O.params_have_types P E (u :: rest) (.Param x T :: (xr ++ zs)) = false from
            hTW.detC _ _ hnf] at this
          cases this
        · rfl
      have hlr := params_length hO hTN
      simp only [List.length_append] at hlr
      rw [← List.take_append_drop xr.length rest] at hTN hus ⊢
      have hl1 : (rest.take xr.length).length = xr.length := by
        rw [List.length_take]; omega
      have hl2 : (rest.drop xr.length).length = zs.length := by
        rw [List.length_drop]; omega
      obtain ⟨B, hB⟩ := bind_of_length (param_ids (.Param x T :: xr)) (u :: rest.take xr.length)
        (by rw [param_ids_length]; simpa using hl1)
      rw [pht_append hO xr zs hxr hzs _ (.Env tys (append_env B vars)) _ _ hl1,
        Bool.and_eq_true] at hTN
      have hsrc : O.WFC (.params_have_types P E (u :: rest.take xr.length) (.Param x T :: xr)) →
          O.params_have_types P E (u :: rest.take xr.length) (.Param x T :: xr) = true := by
        intro hws
        by_cases hH : O.WFC (.has_type P E u T)
        · have hwn := hwm u (rest.take xr.length ++ rest.drop xr.length) hH
          have hn := hus hwn
          rw [hty u _ _ hl1 (.Env tys (append_env B vars)) hwn hws, Bool.and_eq_true] at hn
          exact hn.1
        · obtain ⟨β, hβ⟩ := hws
          cases β with
          | true => exact hTW.detC _ _ hβ
          | false =>
            rcases hTW.params_cons_false_inv hβ with hf | hf
            · exact absurd ⟨_, hf⟩ hH
            · have hd := hTW.detC_of_det (hO.det_answer (simplePs_wf (O := O) (Q := P) _ hxr
                (env_bind E x u) (rest.take xr.length)))
              simp only [Oracle.answer, hTN.1] at hd
              cases hTW.detC_functional hd hf
      obtain ⟨m, hm⟩ := hall _ hsrc
      simp only [ftinstanceA, hB] at hm
      obtain ⟨m', hm'⟩ := hT m _ hm _ hTN.2
      exact ⟨m', hinst u _ _ B m' true hB hl2 hm'⟩

/-! ## Renaming the parameters of a quantifier -/

/-- `e` with the variables `a` renamed `a'`, for each pair. -/
def substs : List (Id × Id) → Expr → Option Expr
  | [], e => some e
  | (a, a') :: prs, e => (subst a (.Variable a') 1000 e).bind (substs prs)

theorem substs_eval {fuel : Int} {env : Env} : ∀ (prs : List (Id × Id)),
    (∀ p ∈ prs, lookup_var (env_vars env) p.1 = lookup_var (env_vars env) p.2) →
    ∀ e e', substs prs e = some e' → feval noGraph O P fuel env e = feval noGraph O P fuel env e'
  | [], _, e, e', h => by simp [substs] at h; subst h; rfl
  | (a, a') :: prs, hp, e, e', h => by
    simp only [substs] at h
    cases hs : subst a (.Variable a') 1000 e with
    | none => simp [hs] at h
    | some e1 =>
      simp only [hs, Option.bind_some] at h
      rw [subst_eval_gen (x := a) (w := .Variable a') (env := env) (env' := env) rfl (fun y => by
          by_cases hy : y = a
          · subst hy
            have hya := hp (y, a') List.mem_cons_self
            split
            · simp only [fevalA]; exact hya
            · contradiction
          · simp [hy]) 1000 e e1 hs]
      exact substs_eval prs (fun p hpm => hp p (List.mem_cons_of_mem _ hpm)) e1 e' h

/-- The renaming of the parameters `zs` into `ys` of `b` into `b'`, where neither reads the other's
names. -/
def renames (zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
  ys.length == zs.length && (param_ids zs).Nodup && ys.Nodup &&
    ys.all (fun y => !(param_ids zs).contains y) &&
    (substs ((param_ids zs).zip ys) b).any (fun e => exprEq 1000 e b') &&
    avoids ys b && avoids (param_ids zs) b' && boolShaped 1000 b && boolShaped 1000 b'

theorem inst_rename {zs : List Param} {ys : List Id} {b b' : Expr}
    (hn : renames zs ys b b' = true) {E : Env} {ws : List Value} (hl : ws.length = zs.length)
    {m : Int} {c : Bool} (h : ftinstance noGraph O P m E zs ws b = .Ok c) :
    ftinstance noGraph O P m E (rn zs ys) ws b' = .Ok c := by
  unfold renames at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hly, hnd⟩, hnd'⟩, hdis⟩, hsb⟩, hav⟩, hav'⟩, hbs⟩, hbs'⟩ := hn
  have hly : ys.length = zs.length := by simpa using hly
  have hnd : (param_ids zs).Nodup := by simpa using hnd
  have hnd' : ys.Nodup := by simpa using hnd'
  have hdis := all_not_contains hdis
  cases hs : substs ((param_ids zs).zip ys) b with
  | none => simp [hs] at hsb
  | some e1 =>
  have he : exprEq 1000 e1 b' = true := by simpa [hs] using hsb
  rw [← exprEq_eq _ _ _ he] at hav' hbs' ⊢
  have hids : param_ids (rn zs ys) = ys := rn_ids zs ys hly
  cases E with
  | Env tys V =>
  obtain ⟨cs, hcs⟩ := bind_of_length (param_ids zs) ws (by rw [param_ids_length]; exact hl)
  obtain ⟨cs', hcs'⟩ := bind_of_length ys ws (by rw [hly]; exact hl)
  simp only [ftinstanceA, hcs] at h
  simp only [ftinstanceA, hids, hcs']
  have hb := (truth_bool hbs).1 h
  apply (truth_bool hbs').2
  rw [← hb]
  have hk : Inox.Scoped.bkeys cs = param_ids zs := Inox.Scoped.bind_all_keys hcs
  have hk' : Inox.Scoped.bkeys cs' = ys := Inox.Scoped.bind_all_keys hcs'
  -- `b` has its value in the environment that binds both the parameters and their new names
  have h1 : feval noGraph O P m (.Env tys (append_env cs V)) b =
      feval noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b :=
    feval_avoids (lookup_append_congr (X := ys) (fun y hy =>
      (lookup_append_out cs' V y (by rw [hk']; exact hy)).symm) cs) b hav
  have h2 : feval noGraph O P m (.Env tys (append_env cs (append_env cs' V))) b =
      feval noGraph O P m (.Env tys (append_env cs (append_env cs' V))) e1 := by
    refine substs_eval _ (fun p hp => ?_) b e1 hs
    obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [param_ids_length]; exact hl.symm)
      (by rw [hly]; exact hl.symm) hp
    have hp2 : p.2 ∉ param_ids zs := hdis p.2 (List.of_mem_zip hp).2
    simp only [env_vars]
    rw [lookup_bind_mem _ hcs hnd hw1, lookup_append_out cs _ _ (by rw [hk]; exact hp2),
      lookup_bind_mem _ hcs' hnd' hw2]
  have h3 : feval noGraph O P m (.Env tys (append_env cs (append_env cs' V))) e1 =
      feval noGraph O P m (.Env tys (append_env cs' V)) e1 :=
    feval_avoids (X := param_ids zs) (fun y hy => lookup_append_out cs _ y (by rw [hk]; exact hy))
      e1 hav'
  rw [h1, h2, h3]

theorem renames_len {zs : List Param} {ys : List Id} {b b' : Expr} (h : renames zs ys b b' = true) :
    ys.length = zs.length := by
  unfold renames at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1.1.1.1.1.1.1.1

/-- The environment of an instance of the renamed parameters, where the expressions that don't
read their names hold or fail as without them. -/
theorem inst_env (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {zs : List Param} {ys : List Id} (hly : ys.length = zs.length)
    (E : Env) {ws : List Value} (hl : ws.length = zs.length) :
    ∃ E'', (∀ n e, ftinstance noGraph O P n E (rn zs ys) ws e = ftruth noGraph O P n E'' e) ∧
      (∀ a n c, tav ys a = true → ftruth noGraph O P n E a = .Ok c →
        ftruth noGraph O P n E'' a = .Ok c) := by
  cases E with
  | Env tys V =>
  obtain ⟨cs, hcs⟩ := bind_of_length ys ws (by rw [hly]; exact hl)
  refine ⟨.Env tys (append_env cs V), fun n e => by simp only [ftinstanceA, rn_ids zs ys hly, hcs],
    fun a n c ha h => ?_⟩
  exact tav_transfer hO hTW (fun y hy => (lookup_append_out cs V y
    (by rw [Inox.Scoped.bind_all_keys hcs]; exact hy)).symm) ha h

end

end Inox.Steps.Quant
