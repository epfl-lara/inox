/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.NoStuck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The calls of the functions, and the intended model

The calls of the functions of `S` give values of their types, and those of the functions that are
marked so don't get stuck (`call_ty'`). The intended model has them as the interpretation of the
functions, and a valid implication of terms holds of them.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The bodies of the functions of `S` are typed, so their calls give values of their types, with
any fuel. -/
theorem call_ty [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) :
    ∀ (k : Nat) (n : Int), n.toNat = k → CallTy G O P D S n
  | 0, n, hn => by
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he =>
      (hP.app hs happ).2.2.2.2.2 T f g c hT hf hg he, fun s _ _ tenv vs _ h => by
      rw [fcall_zero (by omega)] at h
      cases h⟩
    · intro s _ _ tenv vs v _ hc
      rw [fcall_zero (by omega)] at hc
      cases hc
    · exact (hP.app hs happ).2.2.2.1 n f vs v hvs hc
  | k + 1, n, hn => by
    have ih := call_ty hO hty hS hP k (n - 1) (by omega)
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he =>
      (hP.app hs happ).2.2.2.2.2 T f g c hT hf hg he, fun s hs hsafe tenv vs hvs hst => ?_⟩
    rotate_left
    · exact (hP.app hs happ).2.2.2.1 n f vs v hvs hc
    · rcases hP.safes s hs hsafe with ⟨body, hb, hbty, hsb⟩ | ⟨g, hg, hns⟩
      swap
      · rw [fcall_graph hg (by omega)] at hst
        exact hns vs hvs hst
      rw [fcall_body hb (by omega)] at hst
      split at hst
      · rename_i bs hbs
        have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
          intro x T hx w hw
          obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
          rw [lookup_var_det hw hu]; exact huT
        exact noStuck hO hty hS hP.data ih hbty hsb _ hE
          (fun x T hx => (bind_lookup s.params vs bs hbs hvs x T hx).imp fun _ h => h.1) hst
      · refine bind_all_ns _ _ ?_ ‹_›
        rw [List.length_map, hvs.length_eq, List.length_map]
      · cases hst
    intro s hs hp tenv vs v hvs hc
    have hn : ¬n ≤ 0 := by omega
    rcases hP.np hs hp with ⟨-, ⟨ws, body, hbody, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · exact absurd hc (ha.no_call _ _ _ _)
    · rw [fcall_bodyW hbody hn] at hc
      ok_split hc
      rename_i bs hbs
      replace hc := feval_wrapRefs_ok ws hc
      have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
        intro x T hx w hw
        obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
        rw [lookup_var_det hw hu]; exact huT
      exact (ev hO hty hS hP.data ih hbty _ _ hE hc).1
    · rw [fcall_graph hg hn] at hc
      exact (hgT vs v hvs hc).1

theorem call_ty' [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (n : Int) :
    CallTy G O P D S n :=
  call_ty hO hty hS hP _ n rfl

end Agree

/-! ## The intended model, with the calls as the functions

The model `star (defs D S) (interpOf G O P D S) M0 cd N` of `Inox/Model.lean`, where a function of
`S` applied to values is the value of its call, when a call with some fuel gives one. -/

section Star

theorem take_drop_cons {α : Type} : ∀ {l : List α} {k : Nat} {p : α} {rest : List α},
    l.drop k = p :: rest → l.take (k + 1) = l.take k ++ [p] ∧ l.drop (k + 1) = rest
  | [], k, _, _, h => by cases k <;> simp at h
  | a :: l, 0, _, _, h => by simp only [List.drop_zero, List.cons.injEq] at h; simp [h.1, h.2]
  | a :: l, k + 1, _, _, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq,
      true_and]
    exact take_drop_cons h

theorem drop_cons_of_lt {α : Type} {l : List α} {k : Nat} (h : k < l.length) :
    ∃ p rest, l.drop k = p :: rest := by
  cases hd : l.drop k with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons p rest => exact ⟨p, rest, rfl⟩

theorem funVal_eq (cd : Codes) {d : Def} {vs : List SmtValue} {p : native_String × SmtType}
    {rest : List (native_String × SmtType)} (h : d.params.drop vs.length = p :: rest) :
    funVal cd d vs = .Fun (cd.code d.name d.ty vs) p.2 (arrow rest d.ret) := by
  unfold funVal; rw [h]

theorem eval_apply_fun (M : SmtModel) {v : SmtValue} (hv : v ≠ .NotValue) (e : ModelId)
    (A B : SmtType) :
    __smtx_model_eval_apply M (.Fun e A B) v = native_eval_fun_apply M e A B v := by
  cases v <;> first | rfl | exact absurd rfl hv

theorem sig_eq_of_name :
    ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s s' : Sig}, s ∈ S →
    s' ∈ S → s.name = s'.name → s = s'
  | [], _, _, _, h, _, _ => by simp at h
  | a :: S, hnd, s, s', h1, h2, hn => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨s', h2', hn.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨s, h1', hn⟩) hnd.1
    · exact sig_eq_of_name hnd.2 h1' h2' hn

/-- The functions of `S`, as functions of the model. -/
def defs (D : List Data) (S : List Sig) : List Def := S.map (Sig.toDef D)

theorem lookup_toDef : ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s : Sig}, s ∈ S →
    lookup (defs D S) (s.toDef D).name (s.toDef D).ty = some (s.toDef D)
  | [], _, _, h => by simp at h
  | a :: S, hnd, s, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [lookup, defs]
    · have hne : (a.toDef D).name ≠ (s.toDef D).name := fun h =>
        hnd.1 (List.mem_map.mpr ⟨s, hs, (nm_inj h).symm⟩)
      have ih := lookup_toDef (D := D) hnd.2 hs
      simp only [lookup, defs] at ih
      simp [lookup, defs, hne, ih]

theorem toDef_params_ne {S : List Sig} (hS : SigOk D S) {s : Sig} (hs : s ∈ S) :
    ∀ q ∈ (s.toDef D).params, q.2 ≠ .None := by
  intro q hq
  simp only [Sig.toDef, ptys, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact trT_ne hS.data (hS.params s hs p hp)

/-- A result of the function `s` on the values `vs` with `n` fuel: that of its call, or that of
the application of the first value to the others, where the applications of function values call
`s`. -/
def SRes (G : Graph) (O : Oracle) (P : Program) (n : Int) (s : Sig) (vs : List Value)
    (v : Value) : Prop :=
  (s.prop = false ∧ fcall G O P n s.name [] [] vs = .Ok v) ∨
    (s.app = true ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v)

theorem SRes.mono {G : Graph} {O : Oracle} {P : Program} {n m : Int} {s : Sig}
    {vs : List Value} {v : Value} (hO : O.Sound) (h : SRes G O P n s vs v) (hnm : n ≤ m) :
    SRes G O P m s vs v := by
  rcases h with ⟨hp, h⟩ | ⟨ha, f, xs, rfl, h⟩
  · exact .inl ⟨hp, (fcall_mono_all hO hnm _ _ _ _).ok h⟩
  · exact .inr ⟨ha, f, xs, rfl, (fapply_mono_all hO hnm _ _).ok h⟩

/-- A result of a function is that of its call, or that of an application where the
applications of function values call it. -/
theorem sres_cases {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) :
    (s.app = false ∧ s.prop = false ∧ fcall G O P n s.name [] [] vs = .Ok v) ∨
      (AppSig G O P D s ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v) := by
  rcases h with ⟨hp, h⟩ | ⟨happ, h⟩
  · rcases hP.np hs hp with ⟨hf, -⟩ | ha
    · exact .inl ⟨hf, hp, h⟩
    · exact absurd h (ha.no_call _ _ _ _)
  · exact .inr ⟨hP.app hs happ, h⟩

/-- A result of a function that is no dispatcher is that of its call. -/
theorem SRes.call_of {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hf : s.app = false) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases h with ⟨-, h⟩ | ⟨happ, -⟩
  · exact h
  · rw [hf] at happ; cases happ

/-- A function that is no dispatcher and has a result is no predicate. -/
theorem SRes.prop_of {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hf : s.app = false) :
    s.prop = false := by
  rcases h with ⟨hp, -⟩ | ⟨happ, -⟩
  · exact hp
  · rw [hf] at happ; cases happ

/-- A result of a function that has a body is that of its call. -/
theorem SRes.call {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {s : Sig} {vs : List Value} {v : Value} (h : SRes G O P n s vs v)
    (hP : ProgTy G O D S P) (hs : s ∈ S) {ws : List (Id × Expr)} {body : Expr}
    {a : Bool} (hb : BodyOk G O P D a s ws body) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases sres_cases hP hs h with ⟨-, -, h⟩ | ⟨ha, -⟩
  · exact h
  · obtain ⟨-, hg, hp, -⟩ := ha
    rcases hb with hb | ⟨-, hb⟩
    · cases P with
      | Program fs _ _ _ _ _ => exact absurd hb.2 (hp _)
    · exact absurd hg hb.1

/-- No function of `S` is a dispatcher. -/
def NoApp (S : List Sig) : Prop := ∀ s ∈ S, s.app = false

/-- A function that says where the applications of function values fail has no result. -/
theorem SRes.not_fail {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) : s.fail = false := by
  cases hf : s.fail
  · rfl
  have hF := hP.fails s hs hf
  rcases h with ⟨-, h⟩ | ⟨happ, -⟩
  · exact absurd h (hF.no_call _ _ _ _)
  · rw [hF.2.2.2.1] at happ; cases happ

theorem SRes.not_callFails {G : Graph} {O : Oracle} {P : Program} {D : List Data} {s s' : Sig} {n : Int}
    {vs : List Value} {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : SRes G O P n s vs v) : ¬ CallFails G O P D s s' := fun hf => by
  rcases h with ⟨-, h⟩ | ⟨ha, -⟩
  · exact hf.2.2.2.2.2.2 _ _ _ _ hvs h
  · rw [hf.2.2.2.1] at ha; cases ha

open Classical in
/-- The interpretation of the functions of `S` that say where the calls of others have no value
(`CallFails`): whether these have none at arguments whose SMT values are `ws` (`NoCall`). Otherwise, `I`. -/
noncomputable def callFailInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, ∃ s' ∈ S, CallFails G O P D s s' ∧ s.toDef D = d then
    .Boolean (decide (∃ s ∈ S, ∃ s' ∈ S, CallFails G O P D s s' ∧ s.toDef D = d ∧
      ∃ vs, ws = vs.map (trV D) ∧ NoCall G O P D s' vs))
  else I

theorem callFailInterp_fail {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s s' : Sig} (hs : s ∈ S) (hs' : s' ∈ S) (hf : CallFails G O P D s s') (vs : List Value) (I : SmtValue) :
    callFailInterp G O P D S (s.toDef D) (vs.map (trV D)) I = .Boolean (decide (NoCall G O P D s' vs)) := by
  rw [callFailInterp, ite_eq_left ⟨s, hs, s', hs', hf, rfl⟩, Smtm.SmtValue.Boolean.injEq]
  refine decide_eq_decide.mpr ⟨?_, fun h => ⟨s, hs, s', hs', hf, rfl, vs, rfl, h⟩⟩
  rintro ⟨t, ht, t', ht', hf', hd, us, hus, h⟩
  have := sig_eq_of_name hS.nodup ht hs (nm_inj (congrArg Def.name hd))
  subst this
  have := sig_eq_of_name hS.nodup ht' hs' (Option.some.inj (hf'.1.symm.trans hf.1))
  subst this
  exact fun ws n tenv v hws hm => h ws n tenv v hws (hus.symm.trans hm)

theorem callFailInterp_other {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hf : ∀ s', ¬ CallFails G O P D s s') (ws : List SmtValue) (I : SmtValue) :
    callFailInterp G O P D S (s.toDef D) ws I = I := by
  rw [callFailInterp, ite_eq_right]
  rintro ⟨t, ht, t', -, hf', hd⟩
  have := sig_eq_of_name hS.nodup ht hs (nm_inj (congrArg Def.name hd))
  subst this
  exact hf _ hf'

open Classical in
/-- The interpretation of the functions of `S` that say where the applications of function values
fail: whether the application of a function value to arguments whose SMT values are `ws` has no
value (`Fails`). The coding makes it the same for the function values and arguments of the same
SMT values (`FailSig`). That of those that say where calls have no value is `callFailInterp`.
Otherwise, `I`. -/
noncomputable def failInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, s.fail = true ∧ s.toDef D = d then
    .Boolean (decide ¬ ∃ s ∈ S, ∃ f vs, s.toDef D = d ∧
      List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) ∧ ws = (f :: vs).map (trV D) ∧
      ¬ Fails G O P f vs)
  else callFailInterp G O P D S d ws I

theorem failInterp_fail {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = true) (hF : FailSig G O P D s) {f : Value}
    {vs : List Value} (hvs : List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd))
    (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ((f :: vs).map (trV D)) I =
      .Boolean (decide (Fails G O P f vs)) := by
  have h1 : ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := ⟨s, hs, hfl, rfl⟩
  rw [failInterp, ite_eq_left h1, Smtm.SmtValue.Boolean.injEq]
  refine decide_eq_decide.mpr ⟨fun hn => Classical.byContradiction fun hnf => hn
    ⟨s, hs, f, vs, rfl, hvs, rfl, hnf⟩, fun hfa ⟨s', hs', f', vs', hd, hvs', hm, hnf⟩ => ?_⟩
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact hF.2.2.2.2 f' vs' f vs hvs' hvs hm.symm hnf hfa

theorem failInterp_noFail {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = false) (ws : List SmtValue) (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ws I = callFailInterp G O P D S (s.toDef D) ws I := by
  have h1 : ¬ ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := by
    rintro ⟨s', hs', hf', hd⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    rw [hfl] at hf'; cases hf'
  simp only [failInterp, h1, ↓reduceIte]

theorem failInterp_other {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = false) (hf : ∀ s', ¬ CallFails G O P D s s') (ws : List SmtValue)
    (I : SmtValue) : failInterp G O P D S (s.toDef D) ws I = I :=
  (failInterp_noFail hS hs hfl ws I).trans (callFailInterp_other hS hs hf ws I)

open Classical in
/-- The interpretation of the functions of `S` by their calls: the value of a call with some fuel
to values of Inox whose SMT values are `ws`, if one gives a value, and otherwise no value. Two
lists of values of Inox are the same SMT values when they differ by the order of the elements of
their sets only, and the calls to them give the same SMT value (`call_congr`). The functions that
say where the applications fail are interpreted by `failInterp`. -/
noncomputable def interpOf (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ n vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

open Classical in
/-- The interpretation of the functions of `S` by their calls with `n` fuel. -/
noncomputable def interpAt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (n : Int) (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

/-- The calls with `n` fuel to values that are the same SMT values give the same SMT value. -/
def CallCongr (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int) :
    Prop :=
  ∀ s ∈ S, ∀ vs vs' v v', List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) → vs.map (trV D) = vs'.map (trV D) →
    SRes G O P n s vs v → SRes G O P n s vs' v' →
    trV D v = trV D v'

theorem interpAt_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S) {n : Int}
    (hP : ProgTy G O D S P)
    (hcg : CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpAt G O P D S n (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpAt, failInterp_other hS hs (hc.not_fail hP hs) fun _ => hc.not_callFails hvs]
  have h : ∃ v, ∃ s' ∈ S, ∃ vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact (hcg s' hs' vs vs' v _ hvs hvs' hm hc hc').symm

theorem interpOf_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hO : O.Sound)
    (hS : SigOk D S)
    (hP : ProgTy G O D S P)
    (hcg : ∀ n, CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value}
    {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpOf G O P D S (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpOf, failInterp_other hS hs (hc.not_fail hP hs) fun _ => hc.not_callFails hvs]
  have h : ∃ v, ∃ s' ∈ S, ∃ n vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, n, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', n', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rcases Int.le_total n n' with hnn | hnn
  · exact (hcg n' s' hs' vs vs' v _ hvs hvs' hm (hc.mono hO hnn) hc').symm
  · exact (hcg n s' hs' vs vs' v _ hvs hvs' hm hc (hc'.mono hO hnn)).symm

theorem typed_map {D : List Data} (hD : DataOk D) (M : SmtModel) :
    ∀ {ps : List (Id × Ty)} {vs : List Value}, List.Forall₂ (HasV D) vs (ps.map Prod.snd) →
      List.Forall₂ (Typed M) (ptys D ps) (vs.map (trV D))
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (typed_trV hD M _ h) (typed_map hD M hs)

/-- The values of the sorts of the types of the bridge are those of the values of the types, when
no real is among them: a real of a model need not be a fraction. -/
theorem typed_inv {D : List Data} (hD : DataOk D) (hR : RealFree D) {M : SmtModel}
    {ps : List (Id × Ty)} (hf : ∀ p ∈ ps, FragTy D p.2) (hne : ∀ p ∈ ps, NoReal p.2) :
    ∀ {ws : List SmtValue}, List.Forall₂ (Typed M) (ptys D ps) ws →
      ∃ vs, List.Forall₂ (HasV D) vs (ps.map Prod.snd) ∧ ws = vs.map (trV D) := by
  induction ps with
  | nil => intro ws h; simp only [ptys, List.map_nil] at h; cases h; exact ⟨[], .nil, rfl⟩
  | cons p ps ih =>
    intro ws h
    simp only [ptys, List.map_cons] at h
    cases h with
    | cons hw hws =>
      obtain ⟨vs, hvs, rfl⟩ := ih (fun q hq => hf q (.tail _ hq)) (fun q hq => hne q (.tail _ hq))
        hws
      obtain ⟨v, hv, rfl⟩ := typed_inv1 hD hR (hf p (.head _)) (hne p (.head _)) hw.1 hw.2
      exact ⟨v :: vs, .cons hv hvs, rfl⟩

/-- Applying the function value of `d` applied to `ws` to the remaining values `rest` applies `d`
to all of them, when that gives a value of its sort. -/
theorem applyAll_funVal {Q : List Def} {I : Def → List SmtValue → SmtValue} {M0 N : SmtModel}
    {cd : Codes} {d : Def} (hd : lookup Q d.name d.ty = some d)
    (hp : ∀ q ∈ d.params, q.2 ≠ .None) :
    ∀ (rest ws : List SmtValue), ws.length < d.params.length →
      ws.length + rest.length = d.params.length →
      List.Forall₂ (Typed M0) (d.params.drop ws.length) rest →
      Typed M0 (d.name, d.ret) (I d (ws ++ rest)) →
      applyAll (Model.star Q I M0 cd N) (funVal cd d ws) rest = I d (ws ++ rest)
  | [], ws, hlt, hlen, _, _ => by simp at hlen; omega
  | x :: rest, ws, hlt, hlen, hty, hI => by
    obtain ⟨p, r, hdrop⟩ := drop_cons_of_lt hlt
    rw [hdrop] at hty
    cases hty with
    | cons hx hty =>
    have hxne : x ≠ .NotValue := by
      intro h; subst h
      exact hp p (List.mem_of_mem_drop (by rw [hdrop]; exact .head _)) (by rw [← hx.1]; rfl)
    obtain ⟨_, hdrop1⟩ := take_drop_cons hdrop
    simp only [applyAll]
    rw [funVal_eq cd hdrop, eval_apply_fun _ hxne]
    simp only [native_eval_fun_apply, native_default_fun_id, cd.ne, ↓reduceIte, model_fun_lookup,
      Model.star, fns, cd.decode_code, hd]
    by_cases hlen' : ws.length + 1 < d.params.length
    · have hap : applied I cd d ws x = funVal cd d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      obtain ⟨p', r', hdrop'⟩ :=
        drop_cons_of_lt (l := d.params) (k := (ws ++ [x]).length) (by simp; omega)
      have hfv := funVal_eq cd hdrop'
      have hr : r = p' :: r' := by
        rw [← hdrop1, ← hdrop']; simp
      rw [hap, typedOr_of M0 (by rw [hfv, hr]; exact ⟨rfl, rfl⟩)]
      have := applyAll_funVal (N := N) (cd := cd) hd hp rest (ws ++ [x]) (by simp; omega)
        (by simp at hlen ⊢; omega)
        (by rw [show (ws ++ [x]).length = ws.length + 1 by simp, hdrop1]; exact hty)
        (by simpa using hI)
      rw [List.append_assoc, List.singleton_append] at this
      exact this
    · have hlast : ws.length + 1 = d.params.length := by omega
      have hrest : rest = [] := by
        have : rest.length = 0 := by simp at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hrest
      have hr : r = [] := by rw [← hdrop1, hlast]; simp
      have hap : applied I cd d ws x = I d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      rw [hap, typedOr_of M0 (by rw [hr]; exact hI)]
      rfl

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem call_tenv (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (n : Int)
    (tenv : List TypeBinding) (vs : List Value) :
    fcall G O P n s.name [] tenv vs = fcall G O P n s.name [] [] vs := by
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn, fcall_zero hn]
  rcases hP.cases hs with ⟨-, ⟨-, ⟨ws, body, hbody, _⟩ | ⟨g, hg, _⟩ | ⟨-, hg, hp, -⟩⟩ |
      ⟨-, hg, hp, -⟩⟩ | ⟨-, -, -, -, body, hbody⟩
  · rw [fcall_bodyW hbody hn, fcall_bodyW hbody hn]; simp only [bind_types]
  · rw [fcall_graph hg hn, fcall_graph hg hn]
  rotate_left 2
  · rw [fcall_body hbody hn, fcall_body hbody hn]; simp only [bind_types]
  all_goals
    cases P with
    | Program fs _ _ _ _ _ =>
    dsimp only at hp
    rw [fcallA, fcallA, dite_eq_right_of_eq_false (eq_false hn),
      dite_eq_right_of_eq_false (eq_false hn), hg]
    dsimp only
    cases hl : lookup_fun fs s.name with
    | Ok fd => exact absurd hl (hp fd)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The calls with `n` fuel agree with the functions of a model that interprets them by an
interpretation that agrees with these calls. -/
theorem star_apply (hS : SigOk D S) (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel)
    (cd : Codes) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) (hv : HasV D v s.ret)
    (hI : I (s.toDef D) (vs.map (trV D)) = trV D v) :
    applyAll (Model.star (defs D S) I M0 cd N)
      (__smtx_model_eval (Model.star (defs D S) I M0 cd N)
        (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) = trV D v := by
  have hlook := lookup_toDef (D := D) hS.nodup hs
  have hlen : vs.length = s.params.length := by simpa using hvs.length_eq
  simp only [__smtx_model_eval, native_model_lookup]
  by_cases hnil : s.params = []
  · have hdp : (s.toDef D).params = [] := by simp [Sig.toDef, ptys, hnil]
    have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnil]; rfl)
    subst hvs0
    have hdv : defVal I cd (s.toDef D) = trV D v := by
      simp only [defVal, hdp, ↓reduceIte]; exact hI
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv]
        simp only [model_key, Sig.toDef, ptys, hnil, List.map_nil, arrow]
        exact typed_trV hS.data M0 (nm s.name) hv)]
    rw [hdv]; rfl
  · have hpos : 0 < (s.toDef D).params.length := by
      simp only [Sig.toDef, ptys, List.length_map]
      exact List.length_pos_iff.mpr hnil
    have hdp : (s.toDef D).params ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨p, rest, hdrop0⟩ := drop_cons_of_lt (k := 0) hpos
    have hfv := funVal_eq cd (vs := []) hdrop0
    have hpar : (s.toDef D).params = p :: rest := by simpa using hdrop0
    have hdv : defVal I cd (s.toDef D) = funVal cd (s.toDef D) [] := by
      simp only [defVal, hdp, ↓reduceIte]
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv, hfv]
        show __smtx_typeof_value _ = arrow (s.toDef D).params (s.toDef D).ret ∧ _
        rw [hpar]; exact ⟨rfl, rfl⟩)]
    rw [hdv]
    have := applyAll_funVal (Q := defs D S) (I := I) (M0 := M0) (N := N) (cd := cd)
      hlook (toDef_params_ne hS hs) (vs.map (trV D)) [] (by simpa using hpos)
      (by simp only [List.length_nil, List.length_map, Nat.zero_add, hlen]
          simp [Sig.toDef, ptys])
      (by rw [List.length_nil, List.drop_zero]; exact typed_map hS.data M0 hvs)
      (by rw [List.nil_append, hI]; exact typed_trV hS.data M0 _ hv)
    rw [this, List.nil_append]; exact hI

/-- The calls and the applications with `n` fuel agree with the functions of a model that
interprets them by an interpretation that agrees with their results. -/
theorem callsOk_of [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel) (cd : Codes) (n : Int)
    (hIn : ∀ s ∈ S, ∀ vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      SRes G O P n s vs v → I (s.toDef D) (vs.map (trV D)) = trV D v)
    (hIf : ∀ s ∈ S, s.fail = true → ∀ f vs, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
      I (s.toDef D) ((f :: vs).map (trV D)) = .Boolean (decide (Fails G O P f vs)))
    (hIc : ∀ s ∈ S, ∀ s' ∈ S, CallFails G O P D s s' → ∀ vs,
      I (s.toDef D) (vs.map (trV D)) = .Boolean (decide (NoCall G O P D s' vs))) :
    CallsOk G O P D S n (Model.star (defs D S) I M0 cd N) := by
  refine ⟨fun s hs hp tenv vs v hvs hc => ?_, fun s hs happ f vs v hvs hc => ?_,
    fun s hs hfl f vs hvs => ?_, fun s hs s' hs' hf vs hvs => ?_⟩
  rotate_left 3
  · have hv : HasV D (.BoolV (decide (NoCall G O P D s' vs))) s.ret := by
      rw [hf.2.1]; trivial
    exact star_apply hS I M0 N cd hs hvs hv (hIc s hs s' hs' hf vs)
  rotate_left 2
  · have hv : HasV D (.BoolV (decide (Fails G O P f vs))) s.ret := by
      rw [(hP.fails s hs hfl).1]; trivial
    exact star_apply hS I M0 N cd hs hvs hv (hIf s hs hfl f vs hvs)
  · rw [call_tenv hP hs] at hc
    exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).1 s hs hp [] vs v hvs hc)
      (hIn s hs vs v hvs (.inl ⟨hp, hc⟩))
  · exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).2.1 s hs happ f vs v hvs hc)
      (hIn s hs _ v hvs (.inr ⟨happ, f, vs, rfl, hc⟩))

end Star

/-! ## The defining equations hold in the intended model -/

section Equations

theorem eval_eq_term (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (.eq x y) =
      __smtx_model_eval_eq (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval]

theorem eval_eq_bool (a b : SmtValue) : ∃ c, __smtx_model_eval_eq a b = .Boolean c := by
  unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩

theorem eval_eq_self {D : List Data} (hD : DataOk D) {v : Value} {T : Ty} (h : HasV D v T) :
    __smtx_model_eval_eq (trV D v) (trV D v) = .Boolean true := by
  rw [eval_eq_trV hD h]; simp [trV]

theorem typed_bindValues {M : SmtModel} : ∀ {qs : List (native_String × SmtType)}
    {ws : List SmtValue}, List.Forall₂ (Typed M) qs ws → ∀ e ∈ bindValues qs ws,
      __smtx_typeof_value e.2.2 = e.2.1 ∧ __smtx_value_canonical M.usortDom e.2.2 = true
  | [], [], .nil, e, h => by simp [bindValues] at h
  | _ :: _, _ :: _, .cons hw hws, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hw
    · exact typed_bindValues hws e h

theorem mem_bindValues : ∀ {qs : List (native_String × SmtType)} {ws : List SmtValue}
    {e : native_String × SmtType × SmtValue}, e ∈ bindValues qs ws → (e.1, e.2.1) ∈ qs
  | [], _, _, h => by simp [bindValues] at h
  | _ :: _, [], _, h => by simp [bindValues] at h
  | _ :: _, _ :: _, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindValues h)

/-- The constants of distinct names `qs`, bound to `ws` after bindings of other names, have the
values `ws`. -/
theorem eval_consts (M : SmtModel) : ∀ (qs : List (native_String × SmtType)) (ws : List SmtValue)
    (pre : List (native_String × SmtType × SmtValue)),
    (qs.map Prod.fst).Nodup → ws.length = qs.length →
    (∀ e ∈ pre, e.1 ∉ qs.map Prod.fst) →
    (qs.map fun q => SmtTerm.UConst q.1 q.2).map
      (__smtx_model_eval (setConsts M (pre ++ bindValues qs ws))) = ws
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | q :: qs, w :: ws, pre, hnd, hlen, hpre => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · have hnone : pre.find? (fun e => e.1 == q.1 && e.2.1 == q.2) = none := by
        apply List.find?_eq_none.mpr
        intro e he h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hpre e he (by rw [h.1]; simp)
      have hb : bindingOf (pre ++ bindValues (q :: qs) (w :: ws)) q.1 q.2 = some (q.1, q.2, w) := by
        unfold bindingOf; rw [List.find?_append, hnone]; simp [bindValues]
      show native_model_lookup _ q.1 q.2 = w
      rw [lookup_setConsts, hb]
    · have := eval_consts M qs ws (pre ++ [(q.1, q.2, w)]) hnd.2 (by simpa using hlen) (by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact fun h => hpre e he (by simp [h])
        · simp only [List.mem_singleton] at he; subst he; exact hnd.1)
      rw [List.append_assoc, List.singleton_append] at this
      exact this

/-- The constant of a variable bound by a call is bound to its value. -/
theorem bindingOf_var : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → ∀ x T, ps.lookup x = some T → ∀ w,
      lookup_var bs x = .Ok w →
      bindingOf (bindValues (ptys D ps) (vs.map (trV D))) (nm x) (trT D T) = some (nm x, trT D T,
          trV D w)
  | [], _, _, _, x, T, hx, _, _ => by simp at hx
  | _ :: _, [], _, h, _, _, _, _, _ => by simp [bind_all] at h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx, w, hw => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)] at hw
      cases hw
      simp [bindingOf, bindValues, ptys]
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)] at hw
      have ih := bindingOf_var (D := D) ps vs bs' hbs' x T hx' w hw
      have hne : nm y ≠ nm x := fun h => hxy (nm_inj h).symm
      simp only [bindingOf, bindValues, ptys] at ih ⊢
      simp only [List.zipWith_map] at ih
      simp [hne, ih]

/-- `e` is the defining equation of the function `s` of `P`: its parameters are the constants of
those of `s`, and its term equates the constant of `s` applied to them with the translation of
the body of `s`, whose calls are unfolded, or, where `e` is marked `answered`, answered with values
of the body (`BodyOk`). -/
def EqFor (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (s : Sig)
    (e : Equation) : Prop :=
  s.prop = false ∧
  ∃ ws body, BodyOk G O P D e.answered s ws body ∧ HasTy D S s.params body s.ret ∧
    e.params = ptys D s.params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty) ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params body)

/-- The arguments `ws` of a defining equation are accepted when the calls of its function to them
give a value with some fuel. -/
def okCall (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G O P D S s e → ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ws = vs.map (trV D) → ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- The arguments `ws` of a defining equation are accepted when they are values of Inox to which
the call of its function gives a value with some fuel. Unlike `okCall`, it refuses the arguments
that are not values of Inox: the reals that are not fractions. -/
def okCallV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G O P D S s e → ∃ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧
    ws = vs.map (trV D) ∧ ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- No real is among the parameters of the functions and the fields of the datatypes: then every
value of a model at their sorts is a value of Inox. -/
structure Discrete (D : List Data) (S : List Sig) : Prop where
  data : RealFree D
  params : ∀ s ∈ S, ∀ p ∈ s.params, NoReal p.2

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A model where the calls agree, with the constants of the parameters of a function set to
values of their types: it is well-formed, the calls agree in it, and the variables of the function
have the values. -/
theorem bound_model' (hS : SigOk D S) {s : Sig} (hfr : ∀ p ∈ s.params, ∀ s' ∈ S, p.1 ≠ s'.name)
    {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) := by
  have hσ : ∀ s' ∈ S, bindingOf (bindValues (ptys D s.params) (vs.map (trV D))) (nm s'.name)
      (s'.toDef D).ty = none := by
    intro s' hs'
    unfold bindingOf
    apply List.find?_eq_none.mpr
    intro e he h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm := mem_bindValues he
    simp only [ptys, List.mem_map] at hm
    obtain ⟨p, hp, hpe⟩ := hm
    have h1 : nm p.1 = e.1 := congrArg Prod.fst hpe
    exact hfr p hp s' hs' (nm_inj (h1.trans h.1))
  refine ⟨wf_setConsts hw (typed_bindValues (typed_map hS.data _ hvs)), ?_, ?_⟩
  · intro m hcalls
    refine ⟨fun s' hs' tenv us u hus hu => ?_, fun s' hs' happ f us u hus hu => ?_,
      fun s' hs' hfl f us hus => ?_, fun s' hs' t ht hf us hus => ?_⟩
    · have := hcalls.1 s' hs' tenv us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.1 s' hs' happ f us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.2.1 s' hs' hfl f us hus
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.2.2 s' hs' t ht hf us hus
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
  · intro bs hbs x T hx w hw
    show native_model_lookup _ (nm x) (trT D T) = trV D w
    rw [lookup_setConsts, bindingOf_var s.params vs bs hbs x T hx w hw]


theorem bound_model (hS : SigOk D S) {s : Sig} (hs : s ∈ S) {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) :=
  bound_model' hS (hS.fresh s hs) hw hvs

/-- The type of the function of the model of a signature is that of its types. -/
theorem toDef_ty_eq {s s' : Sig} (hp : s.params.map Prod.snd = s'.params.map Prod.snd)
    (hr : s.ret = s'.ret) : (s.toDef D).ty = (s'.toDef D).ty := by
  simp only [Sig.toDef, hr]
  generalize s.params = ps at hp
  generalize s'.params = qs at hp
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons _ _ => simp at hp
  | cons p ps ih => cases qs with
    | nil => simp at hp
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at hp
      simp only [ptys, List.map_cons, arrow, hp.1]
      exact congrArg _ (ih qs hp.2)

/-- The value of a call is that of the term of the body of the function, in a well-formed model
where the calls with less fuel agree and where the constants of the parameters are set to the
arguments. -/
theorem call_eval [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) {ws : List (Id × Expr)} {body : Expr} (hbody : HasBodyW G P s ws body)
    (hbty : HasTy D S s.params body s.ret) {M : SmtModel} (hw : model_wf M) {n : Int}
    (hcalls0 : CallsOk G O P D S (n - 1) M) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    HasV D v s.ret ∧
      __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (tr D S s.params body) = trV D v := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hcalls := hcallsT (n - 1) hcalls0
  generalize setConsts M (bindValues (ptys D s.params) (vs.map (trV D))) = M' at hwf' hcalls hVgen
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  rw [fcall_bodyW hbody hn] at hc
  ok_split hc
  rename_i bs hbs
  replace hc := feval_wrapRefs_ok ws hc
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  have hV := hVgen bs hbs
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (n - 1)) hbty _ _ hE hc
  exact ⟨hvT, hvM _ hwf' hcalls hV⟩

/-- The calls to values that are the same SMT values give the same SMT value: the value of a
call is that of a term in a model that depends on the SMT values of the arguments only. -/
theorem call_congr [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : ∀ (k : Nat) (n : Int), n.toNat = k → CallCongr G O P D S n
  | 0, n, hn => fun s hs vs vs' v v' hvs hvs' hm hc hc' => by
    rcases sres_cases hP hs hc with ⟨-, -, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    · rw [fcall_zero (by omega)] at hc
      cases hc
    · rcases sres_cases hP hs hc' with ⟨hf, -, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hO hca' hw]
        exact he
  | k + 1, n, hn => by
    have ih := call_congr hO hty hS hP cd hM0 hN hu k (n - 1) (by omega)
    intro s hs vs vs' v v' hvs hvs' hm hc hc'
    rcases sres_cases hP hs hc with ⟨hf, hp, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    rotate_left
    · rcases sres_cases hP hs hc' with ⟨hf, -, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hO hca' hw]
        exact he
    rcases sres_cases hP hs hc' with ⟨-, -, hc'⟩ | ⟨ha, -⟩
    rotate_left
    · rw [ha.1] at hf; cases hf
    have hw : model_wf (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      wf_star (defs D S) _ M0 cd hM0 hN hu
    have hcalls : CallsOk G O P D S (n - 1)
        (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      callsOk_of hO hty hS hP _ M0 N cd (n - 1) (fun s hs vs v hvs hc => interpAt_eq hS hP ih hs hvs hc)
        (fun s hs hfl f vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _)
        fun s hs s' hs' hf vs => (failInterp_noFail hS hs hf.2.2.2.2.1 _ _).trans
          (callFailInterp_fail hS hs hs' hf vs _)
    rcases hP.np hs hp with ⟨-, ⟨ws, body, hlook, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · rw [ha.1] at hf; cases hf
    · have h1 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs hc).2
      have h2 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs' hc').2
      rw [hm] at h1
      exact h1.symm.trans h2
    · rw [fcall_graph hg (by omega)] at hc hc'
      exact (hgT vs v hvs hc).2 vs' v' hvs' hm hc'

/-- The calls agree with the functions of the intended model. -/
theorem callsOk_star [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) (n : Int) :
    CallsOk G O P D S n (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  callsOk_of hO hty hS hP _ M0 N cd n (fun _ hs _ _ hvs hc =>
    interpOf_eq hO hS hP (fun m => call_congr hO hty hS hP cd hM0 hN hu _ m rfl) hs hvs hc)
    (fun s hs hfl _f _vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _)
    fun _ hs _ hs' hf vs => (failInterp_noFail hS hs hf.2.2.2.2.1 _ _).trans
      (callFailInterp_fail hS hs hs' hf vs _)

omit [FunTyping] [FunCodes] in
/-- As many values as names are bound to them. -/
theorem bind_all_exists : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    ∃ bs, bind_all xs vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | x :: xs, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_exists (xs := xs) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩

/-- The body of a function that satisfies `BodyOk`, whose call to values of the types of its
parameters has a value, has one in the environment of these, with some fuel, which is the same SMT
value. -/
theorem BodyOk.run {a : Bool} {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    (h : BodyOk G O P D a s ws body)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int}
    {v : Value} (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    ∃ bs m w, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      EnvTy D s.params (Env.Env (bind_types [] [] []) bs) ∧
      feval G O P m (Env.Env (bind_types [] [] []) bs) body = .Ok w ∧ trV D w = trV D v := by
  obtain ⟨bs, hbs⟩ := bind_all_exists (xs := s.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  obtain ⟨m, w, hm, hw⟩ := h.unfold vs hvs n v hc bs hbs
  refine ⟨bs, m, w, hbs, fun x T hx u hu => ?_, feval_wrapRefs_ok ws hm, hw⟩
  obtain ⟨u', hu', huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
  rw [lookup_var_det hu hu']; exact huT

/-- `call_eval`, of a function that satisfies `BodyOk`, in a model where the calls agree with any
fuel. -/
theorem call_eval_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) (hp : s.prop = false) {a : Bool} {ws : List (Id × Expr)} {body : Expr}
    (hbody : BodyOk G O P D a s ws body)
    (hbty : HasTy D S s.params body s.ret) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {vs : List Value} {n : Int} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    HasV D v s.ret ∧
      __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (tr D S s.params body) = trV D v := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, m, w, hbs, hE, hv, hwv⟩ := hbody.run hvs hc
  obtain ⟨-, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hE hv
  exact ⟨(call_ty' hO hty hS hP n).1 s hs hp [] vs v hvs hc,
    (hvM _ hwf' (hcallsT m (hcalls m)) (hVgen bs hbs)).trans hwv⟩

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the values of Inox where the calls give values. -/
theorem goodOn_callsV [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G O P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) :
    GoodOn (okCallV G O P D S) eqs M := by
  intro e he ws hws
  obtain ⟨s, hs, hfor⟩ := hE e he
  obtain ⟨hp, wsb, body, hbody, hbty, hpe, hterm⟩ := hfor
  rw [hterm, eval_eq_term]
  refine ⟨eval_eq_bool _ _, fun hok => ?_⟩
  rw [hpe] at hws ⊢
  obtain ⟨vs, hvs, rfl, n, v, hc⟩ := hok s hs ⟨hp, wsb, body, hbody, hbty, hpe, hterm⟩
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hnd : ((ptys D s.params).map Prod.fst).Nodup := by
    have : (ptys D s.params).map Prod.fst = (s.params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact (hS.pnodup s hs).map (fun _ _ h => nm_inj h)
  have hlen : (vs.map (trV D)).length = (ptys D s.params).length := by
    simpa [ptys] using hvs.length_eq
  have hl := eval_consts M (ptys D s.params) (vs.map (trV D)) [] hnd hlen (by simp)
  rw [List.nil_append] at hl
  rw [eval_spine _ _ _ rfl, hl, (hcallsT n (hcalls0 n)).1 s hs hp [] vs v hvs hc]
  obtain ⟨hvT, hvM⟩ := call_eval_ok hO hty hS hP hs hp hbody hbty hw hcalls0 hvs hc
  rw [hvM]
  exact eval_eq_self hS.data hvT

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the arguments where the calls give values, when no real is among the parameters. -/
theorem goodOn_calls [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hdis : Discrete D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G O P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) : GoodOn (okCall G O P D S) eqs M := by
  intro e he ws hws
  have hg := goodOn_callsV hO hty hS hP hE hw hcalls0 e he ws hws
  refine ⟨hg.1, fun hok => hg.2 fun s hs hfor => ?_⟩
  have hfor' := hfor
  obtain ⟨_, _, _, _, _, hpe, _⟩ := hfor'
  rw [hpe] at hws
  obtain ⟨vs, hvs, rfl⟩ := typed_inv hS.data hdis.data (hS.params s hs) (hdis.params s hs) hws
  exact ⟨vs, hvs, rfl, hok s hs hfor vs hvs rfl⟩

/-- The intended model satisfies the defining equations of the program on the arguments where
the calls give values. -/
theorem goodOn_star [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G O P D S s e)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    GoodOn (okCall G O P D S) eqs (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  goodOn_calls hO hty hS hP hdis hE (wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu)
    fun m => callsOk_star hO hty hS hP cd hM0 hN hu m

/-- When the calls of the functions of `S` to values of their types give values, every guard is
fine: `GuardOk` holds for every clause. -/
theorem guardOk_total
    (htot : ∀ s ∈ S, ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      ∃ n v, fcall G O P n s.name [] [] vs = .Ok v)
    (eqs : List Equation) (assums : List Term) (c : Term) :
    GuardOk (okCall G O P D S) eqs assums c :=
  fun _ _ _ _ _ _ _ _ _ _ _ s hs _ vs hvs _ => htot s hs vs hvs

/-- What an accepted certificate says of the intended model: if the checker accepts a certificate
whose defining equations are those of the functions of `S` in `P`, then the intended model, whose
functions are the calls of `P`, does not satisfy the base clauses of the query, given that the
facts hold in the models where the equations hold on the arguments where the calls give values
(except the unfoldings whose guards imply that the calls give values). The hypothesis on the
facts stays: only the guarded unfoldings are discharged. -/
theorem no_star_model [G.Reads] (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G O P D S s e)
    (hfacts : FactsHoldBy (GoodOn (okCall G O P D S) r.equations)
      (GuardedUnfold (okCall G O P D S) r.equations) (extend r.base r.fresh) r.facts)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    ¬ Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd N) r.base := by
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
  exact no_good_model_of_unfold_on sound hty (okCall G O P D S) hAccept hr hcheck htrust hkeeps hfacts _
    (goodOn_star hO hty hS hP hdis hE cd hM0 hN hu)

end Equations

end Inox.Bridge
