/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Drop
public import Inox.TypingClass
public import Inox.LocalTyping
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Quantifiers over more parameters

The rules `merge` and `prenex` make a quantifier over the parameters `ps` of a body `S` into one
over `ps ++ zs` of a body `R`, where `S` holds as `R` does for the values of `zs`: where `S` holds,
`R` holds for all values of the types of `zs`, and where it fails, `R` fails for some (`qext`). The
parameters are of any types. Their typing goes through the answers that determination gives
(`Open`, `pht_false_mid`, `pht_true_mid`): the typing of `ps ++ zs` is that of `ps`, and that of
`zs` where the values of `ps` are bound one at a time, which is where an instance binds them where
the names of `ps` are distinct or the types of `zs` don't read them (`sep`). The names of `zs`
aren't those of `ps`, so the bindings of an instance of the result are those of the instances of
the outer quantifier and of `zs`, in another order (`lookup_append_comm`), and `R` holds or fails
alike in both (`envInv`): truth reads only the values of the free variables, since what closures
and propositions capture is in the order of the names (`Local.Agree`).

A quantifier over `zs` of `b` is one over other names `zs'` of `b'`, `b` where `zs` are renamed
(`substs`), when neither reads the other's names (`inst_rename`), and the typing of `zs'` is that
of `zs` where their types read neither their names nor the new ones (`pht_rnG`).

`tav X e` says that `e` holds or fails alike where the variables outside `X` have the same values
(`tav_transfer`): no variable of `X` is free in `e` (`Drop.offX`), or `e` is of the fragment of
`Drop.avoids` or a quantifier, over parameters whose types read no variable of `X`, of a body of
that fragment.
-/

namespace Inox.Steps.Quant

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged

variable {Gs : Graph}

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

/-! ## Parameters -/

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

end

/-! ## Typing of parameters of any types

The typing of parameters of any types goes through what determination gives: the values that it
doesn't determine `false` (`Open`), which are those of the instances of a quantifier that holds
(`open_iff`), and those whose typing the oracle answers `true`, which it determines. The typing of
`ps ++ qs` is that of `ps`, and of `qs` where the values of `ps` are bound one at a time
(`bindSeq`), as `params_have_types` binds them (`pht_false_mid`, `pht_true_mid`). An instance binds
them all at once (`append_env`), which gives the types of `qs` the same values where the names of
`ps` are distinct or the types of `qs` don't read them (`sep`, `sq_bindSeq`). -/

/-- The values `us` of the parameters `ps` bound one at a time in front of `V`, the last in
front. -/
def bindSeq (V : List Binding) : List Param → List Value → List Binding
  | [], _ => V
  | .Param _ _ :: _, [] => V
  | .Param x _ :: ps, u :: us => bindSeq (.Binding x u :: V) ps us

/-- The names of `ps` are distinct, or the types of `qs` don't read them. -/
def sep (ps qs : List Param) : Bool :=
  decide (param_ids ps).Nodup || (param_ids ps).all fun z => !occurs_free_params z qs

/-- The types of `ps` read none of the variables `X`. -/
def avoidsTys (X : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => X.all (fun z => !occurs_free_type z t) && avoidsTys X ps

theorem avoidsTys_params {X : List Id} : ∀ {ps : List Param}, avoidsTys X ps = true →
    ∀ z ∈ X, occurs_free_params z ps = false
  | [], _, _, _ => by simp [occurs_free_params]
  | .Param _ t :: ps, h, z, hz => by
    simp only [avoidsTys, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    simp [occurs_free_params, h.1 z hz, avoidsTys_params h.2 z hz]

theorem avoidsTys_mono {X Y : List Id} (hXY : ∀ z ∈ X, z ∈ Y) : ∀ {ps : List Param},
    avoidsTys Y ps = true → avoidsTys X ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [avoidsTys, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨fun z hz => h.1 z (hXY z hz), avoidsTys_mono hXY h.2⟩

/-- The values bound one at a time are those bound at once, where the names are distinct or the
variable isn't one of them. -/
theorem lookup_bindSeq : ∀ {ps : List Param} {us : List Value} {bs V : List Binding},
    bind_all (param_ids ps) us = .Ok bs → ∀ z, ((param_ids ps).Nodup ∨ z ∉ param_ids ps) →
      lookup_var (bindSeq V ps us) z = lookup_var (append_env bs V) z
  | [], [], bs, V, hb, _, _ => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at hb
    subst hb
    rfl
  | [], _ :: _, _, _, hb, _, _ => by simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, hb, _, _ => by simp [param_ids, bind_all] at hb
  | .Param x _ :: ps, u :: us, bs, V, hb, z, hz => by
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      simp only [bindSeq, append_env]
      have hk := Inox.Scoped.bind_all_keys hb'
      by_cases hzx : z = x
      · subst hzx
        have hn : (param_ids ps).Nodup ∧ z ∉ param_ids ps := by
          rcases hz with hz | hz
          · simp only [param_ids, List.nodup_cons] at hz
            exact ⟨hz.2, hz.1⟩
          · simp [param_ids] at hz
        rw [lookup_bindSeq hb' z (.inl hn.1), lookup_append_out bs' _ z (by rw [hk]; exact hn.2)]
        simp [lookup_var]
      · have hz' : (param_ids ps).Nodup ∨ z ∉ param_ids ps := by
          rcases hz with hz | hz
          · simp only [param_ids, List.nodup_cons] at hz
            exact .inl hz.2
          · simp only [param_ids, List.mem_cons, not_or] at hz
            exact .inr hz.2
        rw [lookup_bindSeq hb' z hz', lookup_append_skip z x u V hzx bs']
        simp [lookup_var, hzx]
    · cases hb
    · cases hb

section
variable {O : Oracle} {P : Program} {PW : Program}

/-- Values that the typing of the parameters doesn't rule out: it doesn't determine `false`. -/
def Open (O : Oracle) (P : Program) (E : Env) (vs : List Value) (ps : List Param) : Prop :=
  ¬O.DetC QEquiv.SQ (.params_have_types P E vs ps) false

/-- The typing of parameters in an instance where they are bound one at a time is that where they
are bound at once, where `sep` holds. -/
theorem sq_bindSeq {ps qs : List Param} {us ws : List Value} {bs V : List Binding}
    {tys : List TypeBinding} (hb : bind_all (param_ids ps) us = .Ok bs) (hs : sep ps qs = true) :
    QEquiv.SQ (.params_have_types P (.Env tys (bindSeq V ps us)) ws qs)
      (.params_have_types P (.Env tys (append_env bs V)) ws qs) := by
  refine Inox.Local.sq_pht_agree fun z hz => lookup_bindSeq hb z ?_
  simp only [sep, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at hs
  rcases hs with hs | hs
  · exact .inl hs
  · exact .inr fun hm => by rw [hs z hm] at hz; cases hz

/-- Values are open for parameters in what a quantifier over them captures of an environment where
they are in the environment. -/
theorem sq_pht_capture {tys : List TypeBinding} {vars : List Binding} {vs : List Value}
    {ps : List Param} :
    QEquiv.SQ (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps)
      (.params_have_types P (.Env tys vars) vs ps) := by
  have hc : capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc]
  exact Inox.Local.sq_pht_agree fun z hz =>
    Inox.Local.agree_capture _ tys vars z (by simp [occurs_free, hz])

/-- Values that the typing of parameters doesn't rule out: it isn't determined `false`. -/
theorem openVals_iff (hTW : O.TypingWF PW) {tys : List TypeBinding} {vars : List Binding}
    {vs : List Value} {ps : List Param} :
    (O.WFC (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) ↔
      ¬O.DetC QEquiv.SQ (.params_have_types P (.Env tys vars) vs ps) false := by
  constructor
  · intro h hf
    have hf := hf.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm sq_pht_capture)
    have h1 := h ⟨_, hf⟩
    have h2 := hTW.detC _ _ hf
    simp only [Oracle.answer] at h2
    rw [h1] at h2
    cases h2
  · rintro h ⟨β, hβ⟩
    cases β with
    | true => exact hTW.detC _ _ hβ
    | false => exact absurd (hβ.inv hTW.rhs_sq sq_pht_capture) h

/-- `openVals_iff` in any environment. -/
theorem open_iff (hTW : O.TypingWF PW) {E : Env} {vs : List Value} {ps : List Param} :
    (O.WFC (.params_have_types P (capture E (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture E (.Forall ps (.BooleanLiteral true))) vs ps = true) ↔
      Open O P E vs ps := by
  cases E
  exact openVals_iff hTW

theorem open_length (hTW : O.TypingWF PW) {E : Env} {vs : List Value} {ps : List Param}
    (h : Open O P E vs ps) : vs.length = ps.length :=
  hTW.length_of_open ((open_iff hTW).2 h)

/-- Typing questions that are equivalent are open alike. -/
theorem open_sq (hTW : O.TypingWF PW) {E E' : Env} {vs vs' : List Value} {ps ps' : List Param}
    (hq : QEquiv.SQ (.params_have_types P E vs ps) (.params_have_types P E' vs' ps'))
    (h : Open O P E vs ps) : Open O P E' vs' ps' :=
  fun hf => h (hf.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm hq))

/-- Typing questions that are equivalent are answered alike. -/
theorem answer_sq (hTW : O.TypingWF PW) {E E' : Env} {vs vs' : List Value} {ps ps' : List Param}
    (hq : QEquiv.SQ (.params_have_types P E vs ps) (.params_have_types P E' vs' ps')) :
    O.params_have_types P E vs ps = O.params_have_types P E' vs' ps' := by
  have := hTW.respecting _ _ hq
  simpa only [Oracle.answer] using this

/-- A value of the type of a parameter in what a quantifier over them captures is the type of it
in the environment. -/
theorem pht_capture (hO : O.Sound) (hTW : O.TypingWF PW) {E : Env} {vs : List Value}
    {ps : List Param} :
    O.params_have_types P (capture E (.Forall ps (.BooleanLiteral true))) vs ps =
      O.params_have_types P E vs ps := by
  cases h : O.params_have_types P E vs ps
  · cases h' : O.params_have_types P (capture E (.Forall ps (.BooleanLiteral true))) vs ps
    · rfl
    · rw [(Inox.Local.pht_capture_iff hO hTW).1 h'] at h; cases h
  · exact (Inox.Local.pht_capture_iff hO hTW).2 h

/-- The typing of values of parameters is the typing of the first value and of the others. -/
theorem pht_cons_true_iff (hO : O.Sound) (hTW : O.TypingWF PW) {E : Env} {v : Value}
    {vs : List Value} {x : Id} {T : Ty} {ps : List Param} :
    O.params_have_types P E (v :: vs) (.Param x T :: ps) = true ↔
      O.has_type P E v T = true ∧ O.params_have_types P (env_bind E x v) vs ps = true := by
  constructor
  · intro h
    rw [pht_consC hO hTW (hTW.wf (q := .params_have_types P E (v :: vs) (.Param x T :: ps)) h),
      Bool.and_eq_true] at h
    exact h
  · rintro ⟨h1, h2⟩
    rw [pht_consC hO hTW (hTW.wfc_params_cons (hTW.has_type h1)
      (hTW.wf (q := .params_have_types P _ _ _) h2)), h1, h2, Bool.and_self]

/-- The typing of values of parameters is determined `false` where that of the first value or
of the others is. -/
theorem pht_cons_false_iff (hTW : O.TypingWF PW) {E : Env} {v : Value} {vs : List Value} {x : Id}
    {T : Ty} {ps : List Param} :
    O.DetC QEquiv.SQ (.params_have_types P E (v :: vs) (.Param x T :: ps)) false ↔
      O.DetC QEquiv.SQ (.has_type P E v T) false ∨
        O.DetC QEquiv.SQ (.params_have_types P (env_bind E x v) vs ps) false := by
  refine ⟨hTW.params_cons_false_inv, ?_⟩
  rintro (h | h)
  · exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h, Bool.false_and]
  · exact hTW.params_cons_false_tail h

/-- The typing of values of parameters is determined `false` where that of the first ones is. -/
theorem pht_false_left (hO : O.Sound) (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param} :
    ∀ {ps : List Param} {us : List Value} {env : Env}, us.length = ps.length →
      O.DetC QEquiv.SQ (.params_have_types P env us ps) false →
      O.DetC QEquiv.SQ (.params_have_types P env (us ++ ws) (ps ++ qs)) false
  | [], [], env, _, h => by
    have h1 := hTW.detC _ _ h
    simp only [Oracle.answer, pht_nil hO env] at h1
    cases h1
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | .Param x T :: ps, u :: us, env, hl, h => by
    rcases hTW.params_cons_false_inv h with h | h
    · exact hTW.step fun qa hqa => by
        simp only [List.cons_append, Oracle.rhsWith, hqa.2 _ _ h, Bool.false_and]
    · exact hTW.params_cons_false_tail (pht_false_left hO hTW (by simpa using hl) h)

/-- The typing of values of parameters is determined `false` where that of the last ones is, where
the first ones are bound. -/
theorem pht_false_mid (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {V : List Binding}, us.length = ps.length →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys (bindSeq V ps us)) ws qs) false →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs)) false
  | [], [], _, _, h => h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | .Param x T :: ps, u :: us, V, hl, h =>
    hTW.params_cons_false_tail (x := x) (t := T) (v := u)
      (pht_false_mid hTW (V := .Binding x u :: V) (by simpa using hl) h)

/-- Where the typing of values of parameters is determined `false`, that of the first ones is, or
that of the last ones where the first ones are bound. -/
theorem pht_false_split (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {V : List Binding}, us.length = ps.length →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs)) false →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) us ps) false ∨
        O.DetC QEquiv.SQ (.params_have_types P (.Env tys (bindSeq V ps us)) ws qs) false
  | [], [], _, _, h => .inr h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | .Param x T :: ps, u :: us, V, hl, h => by
    rcases hTW.params_cons_false_inv h with h | h
    · exact .inl ((pht_cons_false_iff hTW).2 (.inl h))
    · rcases pht_false_split hTW (V := .Binding x u :: V) (by simpa using hl) h with h | h
      · exact .inl ((pht_cons_false_iff hTW).2 (.inr h))
      · exact .inr h

/-- Values of parameters are of them where the first ones are, and the last ones are where the
first ones are bound. -/
theorem pht_true_mid (hO : O.Sound) (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {V : List Binding},
      O.params_have_types P (.Env tys V) us ps = true →
      O.params_have_types P (.Env tys (bindSeq V ps us)) ws qs = true →
      O.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs) = true
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => by have := params_length hO h; simp at this
  | _ :: _, [], _, h, _ => by have := params_length hO h; simp at this
  | .Param x T :: ps, u :: us, V, h1, h2 => by
    rw [pht_cons_true_iff hO hTW] at h1
    exact (pht_cons_true_iff hO hTW).2 ⟨h1.1, pht_true_mid hO hTW (V := .Binding x u :: V) h1.2 h2⟩

/-- Where values are of parameters, the first ones are, and the last ones are where the first ones
are bound. -/
theorem pht_true_split (hO : O.Sound) (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {V : List Binding}, us.length = ps.length →
      O.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs) = true →
      O.params_have_types P (.Env tys V) us ps = true ∧
        O.params_have_types P (.Env tys (bindSeq V ps us)) ws qs = true
  | [], [], _, _, h => ⟨pht_nil hO _, h⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | .Param x T :: ps, u :: us, V, hl, h => by
    rw [List.cons_append, List.cons_append, pht_cons_true_iff hO hTW] at h
    obtain ⟨h1, h2⟩ := pht_true_split hO hTW (V := .Binding x u :: V) (by simpa using hl) h.2
    exact ⟨(pht_cons_true_iff hO hTW).2 ⟨h.1, h1⟩, h2⟩

/-- Renaming parameters whose types read neither their names nor the new ones doesn't change
their typing. -/
theorem pht_rnG (hO : O.Sound) (hTW : O.TypingWF PW) : ∀ (ps : List Param) (ys : List Id),
    avoidsTys (param_ids ps ++ ys) ps = true → ys.length = ps.length →
    ∀ (tys : List TypeBinding) (V : List Binding) (vs : List Value),
      (O.params_have_types P (.Env tys V) vs (rn ps ys) = O.params_have_types P (.Env tys V) vs ps) ∧
      (Open O P (.Env tys V) vs (rn ps ys) ↔ Open O P (.Env tys V) vs ps)
  | [], [], _, _, _, _, _ => ⟨rfl, Iff.rfl⟩
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | .Param x T :: ps, y :: ys, ha, hl, tys, V, vs => by
    have hl' : ys.length = ps.length := by simpa using hl
    simp only [avoidsTys, Bool.and_eq_true] at ha
    have hps : avoidsTys (param_ids ps ++ ys) ps = true :=
      avoidsTys_mono (fun z hz => by simp only [param_ids, List.mem_cons, List.mem_append] at hz ⊢; tauto) ha.2
    cases vs with
    | nil =>
      have hd : ∀ qs : List Param, qs ≠ [] →
          O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) [] qs) false := fun qs hq =>
        hTW.detC_of_det (Oracle.det_pht_false_of_length (by cases qs <;> simp_all))
      have h1 := hd (rn (.Param x T :: ps) (y :: ys)) (by simp [rn])
      have h2 := hd (.Param x T :: ps) (by simp)
      have e1 := hTW.detC _ _ h1
      have e2 := hTW.detC _ _ h2
      simp only [Oracle.answer] at e1 e2
      exact ⟨e1.trans e2.symm, ⟨fun h => absurd h1 h, fun h => absurd h2 h⟩⟩
    | cons v vs =>
      have ih := pht_rnG hO hTW ps ys hps hl' tys (.Binding y v :: V) vs
      have hag : QEquiv.SQ (.params_have_types P (.Env tys (.Binding y v :: V)) vs ps)
          (.params_have_types P (.Env tys (.Binding x v :: V)) vs ps) :=
        Inox.Local.sq_pht_agree fun z hz => by
          have hzx : z ≠ x := fun e => by
            subst e; rw [avoidsTys_params ha.2 z (by simp [param_ids])] at hz; cases hz
          have hzy : z ≠ y := fun e => by
            subst e; rw [avoidsTys_params ha.2 z (by simp [param_ids])] at hz; cases hz
          simp [lookup_var, hzx, hzy]
      simp only [rn]
      refine ⟨Bool.eq_iff_iff.2 ?_, ?_⟩
      · rw [pht_cons_true_iff hO hTW, pht_cons_true_iff hO hTW]
        simp only [env_bind]
        rw [ih.1, answer_sq hTW hag]
      · simp only [Open, pht_cons_false_iff hTW, not_or, env_bind]
        refine and_congr_right' (ih.2.trans ⟨fun h hf => h (hf.inv hTW.rhs_sq
          (QEquiv.sq_equivalence.symm hag)), fun h hf => h (hf.inv hTW.rhs_sq hag)⟩)

end

section
variable {O : Oracle} {P : Program}

/-! ## Truth -/

theorem tmono (hO : O.Sound) {n m : Int} (hle : n ≤ m) {E : Env} {e : Expr} {c : Bool}
    (h : ftruth Gs O P n E e = .Ok c) : ftruth Gs O P m E e = .Ok c :=
  (Inox.FMono.ftruth_mono_allA (G := Gs) hO (Asm.Le.refl _) hle e E).ok h

/-- An expression of Boolean shape holds or fails as its Boolean value says. -/
theorem truth_bool {m : Int} {E : Env} {e : Expr} {c : Bool} (hs : boolShaped 1000 e = true) :
    ftruth Gs O P m E e = .Ok c ↔ feval Gs O P m E e = .Ok (.BoolV c) :=
  ⟨fun h => Inox.FMono.ftruth_bool h (fun _ hv => boolShaped_bool m E 1000 e hs hv),
   Inox.FMono.ftruth_of_bool⟩

theorem boolShaped_leaf {e : Expr} (h : boolShaped 1000 e = true) : Inox.FMono.propForm e = false := by
  cases e <;> first | rfl | simp [boolShaped] at h

/-- Expressions of Boolean shape of the same values hold or fail alike, or do neither alike. -/
theorem truth_congr {m : Int} {E E' : Env} {e e' : Expr} (hs : boolShaped 1000 e = true)
    (hs' : boolShaped 1000 e' = true)
    (h : feval Gs O P m E e = feval Gs O P m E' e') :
    ftruth Gs O P m E e = ftruth Gs O P m E' e' := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (boolShaped_leaf hs),
    Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (boolShaped_leaf hs'), h]

theorem allA_rel {m m' : Int} {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun a a' => ∀ c, ftruth Gs O P m E a = .Ok c →
      ftruth Gs O P m' E' a' = .Ok c) es es' →
    ∀ {r : Bool}, ftruth_all Gs O P m E es = .Ok r → ftruth_all Gs O P m' E' es' = .Ok r
  | [], [], .nil, r, h => by
    rw [ftruth_allA] at h ⊢
    exact h
  | a :: es, a' :: es', .cons ha hes, r, h => by
    rw [ftruth_allA] at h ⊢
    cases hv : ftruthA (asmC Gs O P) Gs O P m E a with
    | Ok b =>
      have hb' := ha b hv
      cases b with
      | true => simp [hv] at h; simp [hb']; exact allA_rel hes h
      | false => simp [hv] at h; simp [hb']; exact h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_rel {m m' : Int} {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun a a' => ∀ c, ftruth Gs O P m E a = .Ok c →
      ftruth Gs O P m' E' a' = .Ok c) es es' →
    ∀ {r : Bool}, ftruth_any Gs O P m E es = .Ok r → ftruth_any Gs O P m' E' es' = .Ok r
  | [], [], .nil, r, h => by
    rw [ftruth_anyA] at h ⊢
    exact h
  | a :: es, a' :: es', .cons ha hes, r, h => by
    rw [ftruth_anyA] at h ⊢
    cases hv : ftruthA (asmC Gs O P) Gs O P m E a with
    | Ok b =>
      have hb' := ha b hv
      cases b with
      | true => simp [hv] at h; simp [hb']; exact h
      | false => simp [hv] at h; simp [hb']; exact anyA_rel hes h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem allA_true_mem {m : Int} {E : Env} : ∀ {es : List Expr},
    ftruth_all Gs O P m E es = .Ok true → ∀ a ∈ es, ftruth Gs O P m E a = .Ok true
  | [], _, _, hm => by simp at hm
  | e :: es, h, a, hm => by
    rw [ftruth_allA] at h
    cases hv : ftruthA (asmC Gs O P) Gs O P m E e with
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
    ftruth_any Gs O P m E es = .Ok false → ∀ a ∈ es, ftruth Gs O P m E a = .Ok false
  | [], _, _, hm => by simp at hm
  | e :: es, h, a, hm => by
    rw [ftruth_anyA] at h
    cases hv : ftruthA (asmC Gs O P) Gs O P m E e with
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
    ftruth_any Gs O P m E (pre ++ [q]) = .Ok true →
      ftruth Gs O P m E q ≠ .Ok true → ftruth_any Gs O P m E pre = .Ok true
  | [], q, h, hq => by
    rw [List.nil_append, ftruth_anyA] at h
    cases hv : ftruthA (asmC Gs O P) Gs O P m E q with
    | Ok b =>
      cases b with
      | true => exact absurd hv hq
      | false => simp [hv, ftruth_anyA] at h
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h
  | e :: pre, q, h, hq => by
    rw [List.cons_append, ftruth_anyA] at h
    rw [ftruth_anyA]
    cases hv : ftruthA (asmC Gs O P) Gs O P m E e with
    | Ok b =>
      cases b with
      | true => simp
      | false => simp [hv] at h; simp; exact anyA_init h hq
    | Stuck => simp [hv] at h
    | OutOfFuel => simp [hv] at h

theorem anyA_append_true {m : Int} {E : Env} : ∀ {pre : List Expr} (post : List Expr),
    ftruth_any Gs O P m E pre = .Ok true → ftruth_any Gs O P m E (pre ++ post) = .Ok true
  | [], _, h => by rw [ftruth_anyA] at h; cases h
  | e :: pre, post, h => by
    rw [ftruth_anyA] at h
    rw [List.cons_append, ftruth_anyA]
    cases hv : ftruthA (asmC Gs O P) Gs O P m E e with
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
    | .Forall ps b => X.all (fun z => !occurs_free_params z ps) && avoids X b
    | _ => false

theorem tav_transfer (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ y, y ∉ X → lookup_var vs y = lookup_var vs' y) {e : Expr} (he : tav X e = true)
    {m : Int} {c : Bool} (ht : ftruth Gs O P m (.Env tys vs) e = .Ok c) :
    ftruth Gs O P m (.Env tys vs') e = .Ok c := by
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
      -- the typing of the parameters doesn't read the variables of `X`
      have hsq : ∀ us, QEquiv.SQ (.params_have_types P (.Env tys vs) us ps)
          (.params_have_types P (.Env tys vs') us ps) := fun us =>
        Inox.Local.sq_pht_agree fun z hz => h z fun hzX => by
          have := List.all_eq_true.mp hps z hzX
          rw [hz] at this; cases this
      have hinst : ∀ us n d, us.length = ps.length →
          ftinstance Gs O P n (.Env tys vs) ps us b = .Ok d →
          ftinstance Gs O P n (.Env tys vs') ps us b = .Ok d := by
        intro us n d hus hi
        obtain ⟨cs, hcs⟩ := bind_of_length (param_ids ps) us
          (by rw [param_ids_length]; exact hus)
        simp only [ftinstanceA, hcs] at hi ⊢
        rw [← ftruth_avoids (lookup_append_congr h cs) hb]
        exact hi
      cases c with
      | false =>
        obtain ⟨us, -, hus, n, hn⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
        rw [pht_capture hO hTW, answer_sq hTW (hsq us), ← pht_capture hO hTW] at hus
        exact (Inox.FLocal.asmC_false_iff hO).2 ⟨us, hTW.wf (q := .params_have_types _ _ _ _) hus,
          hus, n, hinst us n _ (params_length hO hus) hn⟩
      | true =>
        have hall := (Inox.FLocal.asmC_true_iff hO).1 ht
        refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus hns => ?_
        have hl := hTW.length_of_open hus
        have hus := (open_iff hTW).2
          (open_sq hTW (QEquiv.sq_equivalence.symm (hsq us)) ((open_iff hTW).1 hus))
        obtain ⟨n, hn⟩ := hall us hus fun hp hbd ⟨k, hk⟩ => hns hp hbd ⟨k, by
          obtain ⟨cs, hcs⟩ := hbd
          simp only [finstanceA, hcs] at hk ⊢
          rw [← feval_avoids (lookup_append_congr h cs) _ hb]
          exact hk⟩
        exact ⟨n, hinst us n _ hl hn⟩
    · simp at hf

/-! ## The quantifier over more parameters -/

/-- `R` holds or fails alike in environments whose variables have the same values. -/
def EnvInv (Gs : Graph) (O : Oracle) (P : Program) (R : Expr) : Prop :=
  ∀ (m : Int) (tys : List TypeBinding) (vs vs' : List Binding) (c : Bool),
    (∀ y, lookup_var vs y = lookup_var vs' y) →
    ftruth Gs O P m (.Env tys vs) R = .Ok c → ftruth Gs O P m (.Env tys vs') R = .Ok c

/-- Truth reads only the values of the free variables, in whatever order the environment binds
them. -/
theorem envInv (R : Expr) : EnvInv Gs O P R := fun m tys _ _ _ hl ht => by
  rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 R (Nat.lt_succ_self _) m tys _ _
    fun z _ => hl z]
  exact ht

/-- The quantifier over `ps` of `S` is the quantifier over `ps ++ zs` of `R`, where `S` holds where
`R` holds for all values of `zs`, and fails where `R` fails for some, in the environments that `Q`
holds of: those that bind the parameters of the first quantifier. The types of `zs` read the values
of `ps` as an instance binds them where the names of `ps` are distinct or the types of `zs` don't
read them (`sep`). -/
theorem qextQ (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {ps zs : List Param}
    {S R : Expr} {Q : Env → Prop}
    (hsep : sep ps zs = true)
    (hd : ∀ y ∈ param_ids ps, y ∉ param_ids zs)
    (hR : EnvInv Gs O P R)
    (hT : ∀ m E, Q E → ftruth Gs O P m E S = .Ok true → ∀ ws, Open O P E ws zs →
      (partialFns P = true → ¬ ∃ k, finstance Gs O P k E zs ws R = .Stuck) →
      ∃ m', ftinstance Gs O P m' E zs ws R = .Ok true)
    (hSt : partialFns P = true → ∀ m E, Q E → feval Gs O P m E S = .Stuck → ∀ ws,
      Open O P E ws zs → ∃ k, finstance Gs O P k E zs ws R = .Stuck)
    (hF : ∀ m E, Q E → ftruth Gs O P m E S = .Ok false → ∃ ws,
      O.params_have_types P E ws zs = true ∧ ∃ m', ftinstance Gs O P m' E zs ws R = .Ok false)
    {fuel : Int} {env : Env} {r : Bool}
    (hQ : ∀ tys vars B, env = .Env tys vars → Inox.Scoped.bkeys B = param_ids ps →
      Q (.Env tys (append_env B vars)))
    (ht : ftruth Gs O P fuel env (.Forall ps S) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (ps ++ zs) R) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  have hQB := fun us (B : List Binding) (hB : bind_all (param_ids ps) us = .Ok B) =>
    hQ tys vars B rfl (Inox.Scoped.bind_all_keys hB)
  have hbinds : ∀ us ws B, bind_all (param_ids ps) us = .Ok B → ws.length = zs.length →
      ∃ cs, bind_all (param_ids zs) ws = .Ok cs ∧
        bind_all (param_ids (ps ++ zs)) (us ++ ws) = .Ok (B ++ cs) ∧
        ∀ y, lookup_var (append_env (B ++ cs) vars) y =
          lookup_var (append_env cs (append_env B vars)) y := by
    intro us ws B hB hl
    obtain ⟨cs, hcs⟩ := bind_of_length (param_ids zs) ws (by rw [param_ids_length]; exact hl)
    refine ⟨cs, hcs, by rw [param_ids_append]; exact bind_all_append hB hcs, fun y => ?_⟩
    rw [append_env_append]
    refine lookup_append_comm vars B cs (fun y hy => ?_) y
    rw [Inox.Scoped.bind_all_keys hB] at hy
    rw [Inox.Scoped.bind_all_keys hcs]
    exact hd y hy
  have hinst : ∀ us ws B m c, bind_all (param_ids ps) us = .Ok B → ws.length = zs.length →
      ftinstance Gs O P m (.Env tys (append_env B vars)) zs ws R = .Ok c →
      ftinstance Gs O P m (.Env tys vars) (ps ++ zs) (us ++ ws) R = .Ok c := by
    intro us ws B m c hB hl hi
    obtain ⟨cs, hcs, hb, hag⟩ := hbinds us ws B hB hl
    simp only [ftinstanceA, hcs] at hi
    simp only [ftinstanceA, hb]
    exact hR m tys _ _ c (fun y => (hag y).symm) hi
  have hinstF : ∀ us ws B m, bind_all (param_ids ps) us = .Ok B → ws.length = zs.length →
      finstance Gs O P m (.Env tys vars) (ps ++ zs) (us ++ ws) R =
        finstance Gs O P m (.Env tys (append_env B vars)) zs ws R ∧
      ∃ bs, bind_all (param_ids (ps ++ zs)) (us ++ ws) = .Ok bs := by
    intro us ws B m hB hl
    obtain ⟨cs, hcs, hb, hag⟩ := hbinds us ws B hB hl
    refine ⟨?_, _, hb⟩
    simp only [finstanceA, hcs, hb]
    exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 R (Nat.lt_succ_self _) m tys _ _
      (fun y _ => hag y)
  rcases hcase with ⟨rfl, us, -, hus, m, hm⟩ | ⟨rfl, hall⟩
  · rw [pht_capture hO hTW] at hus
    have hl := params_length hO hus
    obtain ⟨B, hB⟩ := bind_of_length (param_ids ps) us (by rw [param_ids_length]; exact hl)
    simp only [ftinstanceA, hB] at hm
    obtain ⟨ws, hws, m', hm'⟩ := hF m _ (hQB _ _ hB) hm
    have hlw := params_length hO hws
    have hws' := (answer_sq hTW (sq_bindSeq (V := vars) (tys := tys) (ws := ws) hB hsep)).trans hws
    have hall := pht_true_mid hO hTW hus hws'
    rw [← pht_capture hO hTW] at hall
    exact (Inox.FLocal.asmC_false_iff hO).2 ⟨us ++ ws,
      hTW.wf (q := .params_have_types _ _ _ _) hall, hall, m', hinst us ws B m' false hB hlw hm'⟩
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
    have hl := hTW.length_of_open hvs
    have hvs := (openVals_iff hTW).1 hvs
    rw [List.length_append] at hl
    obtain ⟨us, ws, rfl, hlu⟩ : ∃ us ws, vs = us ++ ws ∧ us.length = ps.length :=
      ⟨vs.take ps.length, vs.drop ps.length, (List.take_append_drop _ _).symm, by
        rw [List.length_take]; omega⟩
    have hlw : ws.length = zs.length := by rw [List.length_append] at hl; omega
    obtain ⟨B, hB⟩ := bind_of_length (param_ids ps) us (by rw [param_ids_length]; exact hlu)
    have h1 : Open O P (.Env tys vars) us ps := fun hf => hvs (pht_false_left hO hTW hlu hf)
    have h2 : Open O P (.Env tys (append_env B vars)) ws zs :=
      open_sq hTW (sq_bindSeq hB hsep) fun hf => hvs (pht_false_mid hTW hlu hf)
    have hF0 := fun k => hinstF us ws B k hB hlw
    obtain ⟨m, hm⟩ := hall us ((openVals_iff hTW).2 h1) fun hp _ ⟨k, hk⟩ => by
      simp only [finstanceA, hB] at hk
      obtain ⟨k', hk'⟩ := hSt hp k _ (hQB _ _ hB) hk ws h2
      exact hns hp (hF0 k').2 ⟨k', (hF0 k').1.trans hk'⟩
    simp only [ftinstanceA, hB] at hm
    obtain ⟨m', hm'⟩ := hT m _ (hQB _ _ hB) hm ws h2 fun hp ⟨k, hk⟩ =>
      hns hp (hF0 k).2 ⟨k, (hF0 k).1.trans hk⟩
    exact ⟨m', hinst us ws B m' true hB hlw hm'⟩

/-- `qextQ` in all environments. -/
theorem qext (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {ps zs : List Param}
    {S R : Expr} (hsep : sep ps zs = true)
    (hd : ∀ y ∈ param_ids ps, y ∉ param_ids zs)
    (hR : EnvInv Gs O P R)
    (hT : ∀ m E, ftruth Gs O P m E S = .Ok true → ∀ ws, Open O P E ws zs →
      (partialFns P = true → ¬ ∃ k, finstance Gs O P k E zs ws R = .Stuck) →
      ∃ m', ftinstance Gs O P m' E zs ws R = .Ok true)
    (hSt : partialFns P = true → ∀ m E, feval Gs O P m E S = .Stuck → ∀ ws,
      Open O P E ws zs → ∃ k, finstance Gs O P k E zs ws R = .Stuck)
    (hF : ∀ m E, ftruth Gs O P m E S = .Ok false → ∃ ws,
      O.params_have_types P E ws zs = true ∧ ∃ m', ftinstance Gs O P m' E zs ws R = .Ok false)
    {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall ps S) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (ps ++ zs) R) = .Ok r :=
  qextQ hO hTW (Q := fun _ => True) hsep hd hR (fun m E _ => hT m E)
    (fun hp m E _ => hSt hp m E) (fun m E _ => hF m E) (fun _ _ _ _ _ => trivial) ht

/-! ## Renaming the parameters of a quantifier -/

/-- `e` with the variables `a` renamed `a'`, for each pair. -/
def substs : List (Id × Id) → Expr → Option Expr
  | [], e => some e
  | (a, a') :: prs, e => (subst a (.Variable a') 1000 e).bind (substs prs)

theorem substs_eval {fuel : Int} {env : Env} : ∀ (prs : List (Id × Id)),
    (∀ p ∈ prs, lookup_var (env_vars env) p.1 = lookup_var (env_vars env) p.2) →
    ∀ e e', substs prs e = some e' → feval Gs O P fuel env e = feval Gs O P fuel env e'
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
    {m : Int} : ftinstance Gs O P m E zs ws b = ftinstance Gs O P m E (rn zs ys) ws b' := by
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
  simp only [ftinstanceA, hcs, hids, hcs']
  refine truth_congr hbs hbs' ?_
  have hk : Inox.Scoped.bkeys cs = param_ids zs := Inox.Scoped.bind_all_keys hcs
  have hk' : Inox.Scoped.bkeys cs' = ys := Inox.Scoped.bind_all_keys hcs'
  -- `b` has its value in the environment that binds both the parameters and their new names
  have h1 : feval Gs O P m (.Env tys (append_env cs V)) b =
      feval Gs O P m (.Env tys (append_env cs (append_env cs' V))) b :=
    feval_avoids (lookup_append_congr (X := ys) (fun y hy =>
      (lookup_append_out cs' V y (by rw [hk']; exact hy)).symm) cs) b hav
  have h2 : feval Gs O P m (.Env tys (append_env cs (append_env cs' V))) b =
      feval Gs O P m (.Env tys (append_env cs (append_env cs' V))) e1 := by
    refine substs_eval _ (fun p hp => ?_) b e1 hs
    obtain ⟨w, hw1, hw2⟩ := zip_pair (by rw [param_ids_length]; exact hl.symm)
      (by rw [hly]; exact hl.symm) hp
    have hp2 : p.2 ∉ param_ids zs := hdis p.2 (List.of_mem_zip hp).2
    simp only [env_vars]
    rw [lookup_bind_mem _ hcs hnd hw1, lookup_append_out cs _ _ (by rw [hk]; exact hp2),
      lookup_bind_mem _ hcs' hnd' hw2]
  have h3 : feval Gs O P m (.Env tys (append_env cs (append_env cs' V))) e1 =
      feval Gs O P m (.Env tys (append_env cs' V)) e1 :=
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
    ∃ E'', (∀ n e, ftinstance Gs O P n E (rn zs ys) ws e = ftruth Gs O P n E'' e) ∧
      (∀ a n c, tav ys a = true → ftruth Gs O P n E a = .Ok c →
        ftruth Gs O P n E'' a = .Ok c) := by
  cases E with
  | Env tys V =>
  obtain ⟨cs, hcs⟩ := bind_of_length ys ws (by rw [hly]; exact hl)
  refine ⟨.Env tys (append_env cs V), fun n e => by simp only [ftinstanceA, rn_ids zs ys hly, hcs],
    fun a n c ha h => ?_⟩
  exact tav_transfer hO hTW (fun y hy => (lookup_append_out cs V y
    (by rw [Inox.Scoped.bind_all_keys hcs]; exact hy)).symm) ha h

end

end Inox.Steps.Quant
