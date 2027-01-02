/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
public import Inox.Rules.ValAt
import all Inox.FEval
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
# The values of the calls that have none

The intended model gives a call without a value (one that diverges or fails) a value of the model `M0`
that it is built over (`Model.star`). Any model does, so that this value may be chosen: over
`withDefaults g M0`, it is the value that `g` gives for the function (`star_default`). The solver says
of the results of the functions that they are of their types whether or not the calls have values, which
holds of such models where `g` gives values of these types (`DefaultsOk`). The model also interprets the
function symbols that tell the values of Inox from the others of a sort (`Inox.Rules.valAt`), for given types.
-/

namespace Inox.Model

open Eo SmtEval Smtm

/-- The model `M0`, except that the calls of the functions of `Q` have the values `g`. -/
noncomputable def withDefaults (Q : List Def) (g : Def → SmtValue) (M0 : SmtModel) (cd : Codes) : SmtModel :=
  star Q (fun d _ => g d) M0 cd M0

theorem wf_withDefaults (Q : List Def) (g : Def → SmtValue) {M0 : SmtModel} (cd : Codes)
    (h : model_wf M0) : model_wf (withDefaults Q g M0 cd) :=
  wf_star Q _ M0 cd h h rfl

end Inox.Model

namespace Inox.Bridge

open Eo SmtEval Smtm
open Inox.Fresh Inox.Model Inox.Semantics Inox.Extend

section Defaults
variable [FunTyping] [FunCodes]

/-- `applyAll_funVal` where the interpretation gives no value: the application has the default one. -/
theorem applyAll_default {Q : List Def} {I : Def → List SmtValue → SmtValue} {g : Def → SmtValue}
    {M0 N : SmtModel} {cd : Codes} {d : Def} (hd : lookup Q d.name d.ty = some d)
    (hp : ∀ q ∈ d.params, q.2 ≠ .None) (hr : d.ret ≠ .None) (hg : Typed M0 (d.name, d.ret) (g d)) :
    ∀ (rest ws : List SmtValue), ws.length < d.params.length →
      ws.length + rest.length = d.params.length →
      List.Forall₂ (Typed M0) (d.params.drop ws.length) rest → I d (ws ++ rest) = .NotValue →
      applyAll (Model.star Q I (withDefaults Q g M0 cd) cd N) (funVal cd d ws) rest = g d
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
      have hr' : r = p' :: r' := by
        rw [← hdrop1, ← hdrop']; simp
      rw [hap, typedOr_of _ (by rw [hfv, hr']; exact ⟨rfl, rfl⟩)]
      have := applyAll_default (I := I) (N := N) (cd := cd) hd hp hr hg rest (ws ++ [x]) (by simp; omega)
        (by simp at hlen ⊢; omega)
        (by rw [show (ws ++ [x]).length = ws.length + 1 by simp, hdrop1]; exact hty)
        (by simpa using hI)
      exact this
    · have hlast : ws.length + 1 = d.params.length := by omega
      have hrest : rest = [] := by
        have : rest.length = 0 := by simp at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hrest
      have hr' : r = [] := by rw [← hdrop1, hlast]; simp
      subst hr'
      have hap : ∀ J : Def → List SmtValue → SmtValue, applied J cd d ws x = J d (ws ++ [x]) := by
        intro J; simp only [applied, hlen', ↓reduceIte]
      rw [hap, hI]
      simp only [applyAll, arrow]
      have h1 : ∀ fb, typedOr (withDefaults Q g M0 cd) d.ret .NotValue fb = fb := by
        intro fb
        unfold typedOr
        rw [ite_eq_right]
        intro h
        exact hr (h.1.symm.trans rfl)
      rw [h1]
      simp only [withDefaults, Model.star, fns, cd.decode_code, hd]
      rw [hap, typedOr_of M0 hg]

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A call of a function without a value has the default one, in the intended models over
`withDefaults`. -/
theorem star_default (hS : SigOk D S) (I : Def → List SmtValue → SmtValue) (g : Def → SmtValue)
    (M0 N : SmtModel) (cd : Codes) {s : Sig} (hs : s ∈ S) (hne : s.params ≠ []) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) (hv : HasV D v s.ret)
    (hg : g (s.toDef D) = trV D v) (hI : I (s.toDef D) (vs.map (trV D)) = .NotValue) :
    applyAll (Model.star (defs D S) I (withDefaults (defs D S) g M0 cd) cd N)
      (__smtx_model_eval (Model.star (defs D S) I (withDefaults (defs D S) g M0 cd) cd N)
        (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) = trV D v := by
  have hlook := lookup_toDef (D := D) hS.nodup hs
  have hlen : vs.length = s.params.length := by simpa using hvs.length_eq
  simp only [__smtx_model_eval, native_model_lookup]
  have hpos : 0 < (s.toDef D).params.length := by
    simp only [Sig.toDef, ptys, List.length_map]
    exact List.length_pos_iff.mpr hne
  have hdp : (s.toDef D).params ≠ [] := List.ne_nil_of_length_pos hpos
  obtain ⟨p, rest, hdrop0⟩ := drop_cons_of_lt (k := 0) hpos
  have hfv := funVal_eq cd (vs := []) hdrop0
  have hpar : (s.toDef D).params = p :: rest := by simpa using hdrop0
  have hdv : defVal I cd (s.toDef D) = funVal cd (s.toDef D) [] := by
    simp only [defVal, hdp, ↓reduceIte]
  rw [star_def (defs D S) I (withDefaults (defs D S) g M0 cd) cd N
      (k := model_key (nm s.name) (s.toDef D).ty) rfl
    hlook (by
      rw [hdv, hfv]
      show __smtx_typeof_value _ = arrow (s.toDef D).params (s.toDef D).ret ∧ _
      rw [hpar]; exact ⟨rfl, rfl⟩)]
  rw [hdv, ← hg]
  have hty := typed_trV hS.data M0 (s.toDef D).name hv
  rw [← hg] at hty
  exact applyAll_default (Q := defs D S) (I := I) (g := g) (M0 := M0) (N := N) (cd := cd)
    hlook (toDef_params_ne hS hs)
    (trT_ne hS.data (hS.ret s hs))
    hty (vs.map (trV D)) [] (by simpa using hpos)
    (by simpa [Sig.toDef, ptys] using hlen)
    (by simpa [Sig.toDef] using typed_map hS.data M0 hvs)
    (by simpa using hI)

/-- The function `s` has no value at the arguments `ws`, nor at others with the same SMT values. -/
def NoVal (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) (ws : List Value) : Prop :=
  ∀ ws' n v, List.Forall₂ (HasV D) ws' (s.params.map Prod.snd) →
    ws.map (trV D) = ws'.map (trV D) → ¬ SRes G O P n s ws' v

theorem interpP_noVal (hS : SigOk D S) {s : Sig} (hs : s ∈ S) (hp : s.prop = false) (hf : s.fail = false)
    (hc : s.noVal = none) {ws : List Value} (h : NoVal G O P D s ws) :
    interpP G O P D S (s.toDef D) (ws.map (trV D)) = .NotValue := by
  rw [interpP, predInterp_other hS hs hp, interpOf, failInterp_other hS hs hf fun _ h => by rw [h.1] at hc; cases hc]
  split
  · next hv =>
    obtain ⟨v, s', hs', n, ws', hd, hws', he, hr⟩ := hv
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    exact absurd hr (h ws' n v hws' he)
  · rfl

/-- What the model `M` has where the program says nothing: the calls of the functions of `S` without values have
the values `g`, where these are of the types of their results, and the symbols of `Inox.Rules.valAt` have the
values of the types `Ts`. -/
structure DefaultsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (g : Id → Option Value)
    (Ts : List Ty) (M : SmtModel) : Prop where
  calls : ∀ s ∈ S, s.prop = false → s.fail = false → s.noVal = none → s.params ≠ [] → ∀ v, g s.name = some v → HasV D v s.ret →
    ∀ ws, List.Forall₂ (HasV D) ws (s.params.map Prod.snd) → NoVal G O P D s ws →
      applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (ws.map (trV D)) = trV D v
  vals : ∀ T ∈ Inox.Rules.valTys D Ts, FragTy D T → Inox.Rules.ValsAt O P D T M

open Classical in
/-- The default values `g` of the functions, of the constants that these are. -/
noncomputable def defaultOf (D : List Data) (S : List Sig) (g : Id → Option Value) (d : Def) : SmtValue :=
  if h : ∃ v, ∃ s ∈ S, s.toDef D = d ∧ g s.name = some v then trV D h.choose else .NotValue

theorem defaultOf_eq (hS : SigOk D S) {g : Id → Option Value} {s : Sig} (hs : s ∈ S) {v : Value}
    (hv : g s.name = some v) : defaultOf D S g (s.toDef D) = trV D v := by
  have h : ∃ v, ∃ s' ∈ S, s'.toDef D = s.toDef D ∧ g s'.name = some v := ⟨v, s, hs, rfl, hv⟩
  simp only [defaultOf, h, ↓reduceDIte]
  obtain ⟨s', hs', hd, hv'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rw [hv] at hv'
  rw [Option.some.inj hv']

/-- The intended models over `withDefaults` and `withVals` have these defaults. -/
theorem defaultsOk_star (hS : SigOk D S) (g : Id → Option Value) (Ts : List Ty) (Mb : SmtModel) (cd : Codes) :
    let M0 := withDefaults (defs D S) (defaultOf D S g) (Inox.Rules.withVals O P D (Inox.Rules.valTys D Ts) cd Mb) cd
    ∀ N : SmtModel, (∀ s A, N.values ⟨true, s, A⟩ = M0.values ⟨true, s, A⟩) →
      DefaultsOk G O P D S g Ts (Model.star (defs D S) (interpP G O P D S) M0 cd N) := by
  intro M0 N hN
  obtain ⟨h1, h2⟩ := Inox.Rules.valsAt_star (O := O) (P := P) hS (fun d _ => defaultOf D S g d) (Ts := Ts) (cd := cd)
    (M := Mb) (fun _ _ => rfl) (M0 := Inox.Rules.withVals O P D (Inox.Rules.valTys D Ts) cd Mb) fun _ => rfl
  obtain ⟨h3, h4⟩ := Inox.Rules.valsAt_star (O := O) (P := P) hS (interpP G O P D S) (Ts := Ts) (cd := cd) (M := Mb)
    (N := N) (fun s A => (hN s A).trans (h1 s A)) (M0 := M0) h2
  exact ⟨fun _ hs hp hf hc hne _ hg hv _ hws hn =>
    star_default hS _ _ _ N cd hs hne hws hv (defaultOf_eq hS hs hg) (interpP_noVal hS hs hp hf hc hn),
    fun T hT hF => Inox.Rules.valsAt_of hS.data (fun A => h3 _ _) h4 hT hF⟩

/-- Reinterpreting a constant that is no function of `S` keeps the defaults. -/
theorem defaults_keeps (g : Id → Option Value) (Ts : List Ty) {s : native_String} {T : SmtType}
    (h : ∀ s' ∈ S, ¬(nm s'.name = s ∧ (s'.toDef D).ty = T)) : Keeps (DefaultsOk G O P D S g Ts) s T := by
  refine fun M v hM => ⟨fun s' hs' hp hf hc hne w hg hw ws hws hn => ?_, fun T hT hF =>
    (hM.vals T hT hF).of_same (fun _ => setConst_var M v _ _) rfl⟩
  rw [applyAll_setConst, eval_uconst_setConst M v (h s' hs')]
  exact hM.calls s' hs' hp hf hc hne w hg hw ws hws hn

/-- Reinterpreting a fresh symbol keeps the defaults, when the fresh symbols are apart from the functions. -/
theorem keeps_defaults {Γ : List (Id × Ty)} {r : TermSteps} (g : Id → Option Value) (Ts : List Ty)
    (h : apart D S Γ r = true) :
    ∀ st ∈ r.fresh, KeepsConst (DefaultsOk G O P D S g Ts) st.const := by
  intro st hst s T hc
  have h := List.all_eq_true.mp h st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact defaults_keeps g Ts h.1

omit [FunTyping] in
/-- The values of the variables of a query are those of constants: `varsModel` keeps those of bound variables. -/
theorem varsModel_var {D : List Data} {M0 : SmtModel} {Γ : List (Id × Ty)} {vs : List Value} {s : native_String}
    {A : SmtType} : (varsModel D M0 Γ vs).values ⟨true, s, A⟩ = M0.values ⟨true, s, A⟩ := rfl

end Defaults

end Inox.Bridge
