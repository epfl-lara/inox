/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerType
public import Inox.Joined.CollDistinct
public import Inox.Joined.NoAsmEval
public import Inox.Joined.FcSorts
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The types of closures without assumptions are determined

An oracle that admits exactly the closures without reachable assumptions (`noAsmV` of the safe
names of the program, `safeAll`) determines the questions of the types of the closures that it
admits (`typesDet_noAsm`), in every program.

The typing of a value at a type of `knTy` is determined (`knOk`), and where it is determined to
hold, the value is of type-checked closures without assumptions: at first-order types by their
shapes (`foOk`), and at function types because the value is admitted. The questions that the type
of an admitted closure asks then only consult such typings, and evaluations of the closure on
arguments of its types, which read no answers (`apply_with_noAsm_le`), and compare its results, of
type-checked closures without assumptions, which consults only such typings too (`sameOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.AnswerMono Inox.TypeSubst

variable {O : Oracle} {P : Program}

/-! ## Determination by the answers of determination -/

theorem det_of_wf {r : Question} {β : Bool} (h : O.WF r) (e : O.detAnswer r = β) : O.Det r β := by
  obtain ⟨γ, hγ⟩ := h
  rw [Oracle.detAnswer_eq hγ] at e
  exact e ▸ hγ

theorem rhs_of_det {q : Question} {β : Bool} (h : O.Det q β) : O.rhsWith O.detAnswer q = β :=
  h.rhs Oracle.consistent_detAnswer

theorem not_det_true_of_false {q : Question} (h : O.Det q false) : ¬O.Det q true :=
  fun h' => absurd (Oracle.Det.functional _ _ _ h h') (by simp)

/-- A question whose definition gives `false` whatever the answers. -/
theorem wf_false {q : Question} (h : ∀ qa, O.rhsWith qa q = false) :
    O.WF q ∧ ¬O.Det q true :=
  have hd : O.Det q false := Oracle.Det.leaf fun qa _ => h qa
  ⟨hd.wf, not_det_true_of_false hd⟩

/-! ## Lists of typings -/

section Lists
variable {Q : Ty → Value → Prop}

theorem have_types_ok (env : Env) : ∀ (xs : List Value) (Ts : List Ty),
    (∀ x ∈ xs, ∀ T ∈ Ts, O.WF (.has_type P env x T) ∧
      (O.Det (.has_type P env x T) true → Q T x)) →
    O.WF (.have_types P env xs Ts) ∧
      (O.Det (.have_types P env xs Ts) true → List.Forall₂ (fun x T => Q T x) xs Ts)
  | [], [], _ => ⟨Oracle.Det.have_types_nil.wf, fun _ => .nil⟩
  | [], _ :: _, _ => by
    obtain ⟨h1, h2⟩ := wf_false (O := O) (q := .have_types P env [] (_ :: _)) fun _ => rfl
    exact ⟨h1, fun h => absurd h h2⟩
  | _ :: _, [], _ => by
    obtain ⟨h1, h2⟩ := wf_false (O := O) (q := .have_types P env (_ :: _) []) fun _ => rfl
    exact ⟨h1, fun h => absurd h h2⟩
  | x :: xs, T :: Ts, h => by
    obtain ⟨w1, i1⟩ := h x (.head _) T (.head _)
    obtain ⟨w2, i2⟩ := have_types_ok env xs Ts fun y hy U hU => h y (.tail _ hy) U (.tail _ hU)
    refine ⟨?_, fun hd => ?_⟩
    · obtain ⟨β, d1⟩ := w1
      exact wf_have_types_cons d1 fun _ => w2
    · have := rhs_of_det hd
      simp only [Oracle.rhsWith, Bool.and_eq_true] at this
      exact .cons (i1 (det_of_wf w1 this.1)) (i2 (det_of_wf w2 this.2))

theorem params_ok : ∀ (xs : List Value) (ps : List Param) (env : Env),
    (∀ env' : Env, env_types env' = env_types env → ∀ x ∈ xs, ∀ T ∈ param_types ps,
      O.WF (.has_type P env' x T) ∧ (O.Det (.has_type P env' x T) true → Q T x)) →
    O.WF (.params_have_types P env xs ps) ∧
      (O.Det (.params_have_types P env xs ps) true →
        List.Forall₂ (fun x T => Q T x) xs (param_types ps))
  | [], [], _, _ => ⟨Oracle.Det.params_nil.wf, fun _ => .nil⟩
  | [], _ :: _, env, _ => by
    obtain ⟨h1, h2⟩ := wf_false (O := O) (q := .params_have_types P env [] (_ :: _)) fun _ => rfl
    exact ⟨h1, fun h => absurd h h2⟩
  | _ :: _, [], env, _ => by
    obtain ⟨h1, h2⟩ := wf_false (O := O) (q := .params_have_types P env (_ :: _) []) fun _ => rfl
    exact ⟨h1, fun h => absurd h h2⟩
  | x :: xs, .Param y T :: ps, env, h => by
    obtain ⟨w1, i1⟩ := h env rfl x (.head _) T (.head _)
    have hb : env_types (env_bind env y x) = env_types env := by cases env; rfl
    obtain ⟨w2, i2⟩ := params_ok xs ps (env_bind env y x) fun env' he z hz U hU =>
      h env' (he.trans hb) z (.tail _ hz) U (.tail _ hU)
    refine ⟨?_, fun hd => ?_⟩
    · obtain ⟨β, d1⟩ := w1
      exact wf_params_cons d1 fun _ => w2
    · have := rhs_of_det hd
      simp only [Oracle.rhsWith, Bool.and_eq_true] at this
      exact .cons (i1 (det_of_wf w1 this.1)) (i2 (det_of_wf w2 this.2))

theorem all_ok (env : Env) (T : Ty) : ∀ (xs : List Value),
    (∀ x ∈ xs, O.WF (.has_type P env x T) ∧ (O.Det (.has_type P env x T) true → Q T x)) →
    O.WF (.all_have_type P env xs T) ∧
      (O.Det (.all_have_type P env xs T) true → ∀ x ∈ xs, Q T x)
  | [], _ => ⟨(Oracle.Det.leaf (O := O) (q := .all_have_type P env [] T) (β := true)
      fun _ _ => rfl).wf, fun _ x hx => by cases hx⟩
  | x :: xs, h => by
    obtain ⟨w1, i1⟩ := h x (.head _)
    obtain ⟨w2, i2⟩ := all_ok env T xs fun y hy => h y (.tail _ hy)
    refine ⟨?_, fun hd => ?_⟩
    · exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        rw [w1.agree hqa Oracle.consistent_detAnswer, w2.agree hqa Oracle.consistent_detAnswer]
    · have := rhs_of_det hd
      simp only [Oracle.rhsWith, Bool.and_eq_true] at this
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact i1 (det_of_wf w1 this.1)
      · exact i2 (det_of_wf w2 this.2) y hy

theorem map_ok (env : Env) (K V : Ty) : ∀ (xs : List MapEntry),
    (∀ k w, MapEntry.MapEntry k w ∈ xs →
      (O.WF (.has_type P env k K) ∧ (O.Det (.has_type P env k K) true → Q K k)) ∧
      (O.WF (.has_type P env w V) ∧ (O.Det (.has_type P env w V) true → Q V w))) →
    O.WF (.map_has_type P env xs K V) ∧
      (O.Det (.map_has_type P env xs K V) true →
        ∀ k w, MapEntry.MapEntry k w ∈ xs → Q K k ∧ Q V w)
  | [], _ => ⟨(Oracle.Det.leaf (O := O) (q := .map_has_type P env [] K V) (β := true)
      fun _ _ => rfl).wf, fun _ _ _ hx => by cases hx⟩
  | .MapEntry k w :: xs, h => by
    obtain ⟨⟨w1, i1⟩, ⟨w2, i2⟩⟩ := h k w (.head _)
    obtain ⟨w3, i3⟩ := map_ok env K V xs fun a b hm => h a b (.tail _ hm)
    refine ⟨?_, fun hd => ?_⟩
    · exact Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        rw [w1.agree hqa Oracle.consistent_detAnswer, w2.agree hqa Oracle.consistent_detAnswer,
          w3.agree hqa Oracle.consistent_detAnswer]
    · have := rhs_of_det hd
      simp only [Oracle.rhsWith, Bool.and_eq_true] at this
      intro a b hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨i1 (det_of_wf w1 this.1.1), i2 (det_of_wf w2 this.1.2)⟩
      · exact i3 (det_of_wf w3 this.2) a b hm

end Lists

/-! ## Environments of type parameters bound to types of `fcTy` -/

/-- Types of `fcTy` in the program, given the type parameters `bd`. -/
abbrev FcB (P : Program) (bd : Id → Bool) (T : Ty) : Prop :=
  fcTy (pSs P) (fcSorts (pCs P) (pSs P)) bd T = true

/-- Types of `fcTy` over the sorts `L` of the program, given the type parameters `bd`. -/
abbrev FcL (P : Program) (L : List Id) (bd : Id → Bool) (T : Ty) : Prop := fcTy (pSs P) L bd T = true

/-- The types of keys are of `FcB`. -/
theorem fcB_key {T : Ty} (h : keyTy T = true) : FcB P (fun _ => true) T := by
  cases T <;> simp_all [keyTy, FcB, fcTy, shPrim]

/-- `σ` gives each type parameter of `bd` that `tenv` binds its type, with the type parameters of
the environment of that type replaced in turn (to depth `k`), which is of `fcTy`, and leaves the
others of `bd` alone. -/
def SEn (P : Program) (L : List Id) : Nat → (Id → Option Ty) → List TypeBinding → (Id → Bool) → Prop
  | 0, _, _, _ => False
  | k + 1, σ, tenv, bd => (∀ x, bd x = true → lookup_type tenv x = none → σ x = none) ∧
      ∀ x a t uenv, bd x = true → lookup_type tenv x = some (.TypeBinding a t uenv) →
        ∃ σ' bd', SEn P L k σ' uenv bd' ∧ σ x = some (dsubst σ' t) ∧ FcL P L bd' t

variable {L : List Id}

theorem sen_nil (bd : Id → Bool) : SEn P L 1 noS [] bd :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ h => by simp [lookup_type] at h⟩

/-- No type parameter of the environment is read. -/
theorem sen_none (σ : Id → Option Ty) (tenv : List TypeBinding) : SEn P L 1 σ tenv (fun _ => false) :=
  ⟨fun _ h _ => by simp at h, fun _ _ _ _ h _ => by simp at h⟩

/-- Types of `fcTy` keep to it where their type parameters are replaced by such types. -/
theorem fc_dsubst_any {bd : Id → Bool} {σ : Id → Option Ty}
    (hσ : ∀ x, bd x = true → ∀ U, σ x = some U → FcL P L (fun _ => true) U) {T : Ty}
    (h : FcL P L bd T) : FcL P L (fun _ => true) (dsubst σ T) := by
  refine fcTy_rec (motive := fun T => FcL P L (fun _ => true) (dsubst σ T))
    ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, dsubst, fcTy, FcL]
  · intro x hb
    cases hx : σ x with
    | none => simp [dsubst, hx, fcTy, FcL]
    | some U => simpa only [dsubst, hx] using hσ x hb U hx
  · intro Ts h
    simp only [FcL, dsubst, fcTy, fcTys_iff]
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT
  · intro T h; simpa only [FcL, dsubst, fcTy] using h
  · intro K V hK hV
    simp only [FcL] at hK hV
    simp only [FcL, dsubst, fcTy, hK, hV, Bool.and_true]
  · intro s Ts hs ha h
    simp only [FcL, dsubst, fcTy, dsubsts_length, ha, Bool.and_true, Bool.and_eq_true,
      fcTys_iff, List.contains_iff_mem]
    refine ⟨hs, fun U hU => ?_⟩
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT

theorem sen_fc : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (bd : Id → Bool),
    SEn P L k σ tenv bd → ∀ x, bd x = true → ∀ U, σ x = some U → FcL P L (fun _ => true) U
  | 0, _, _, _, h => h.elim
  | k + 1, σ, tenv, _, ⟨h0, h1⟩ => fun x hb U hx => by
    cases hl : lookup_type tenv x with
    | none => rw [h0 x hb hl] at hx; cases hx
    | some b =>
      obtain ⟨a, t, uenv⟩ := b
      obtain ⟨σ', bd', hs, he, ht⟩ := h1 x a t uenv hb hl
      rw [he] at hx; cases hx
      exact fc_dsubst_any (sen_fc k σ' uenv bd' hs) ht

theorem sen_bind {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {bd : Id → Bool}
    (hk : SEn P L k σ tenv bd) (ids : List Id) {Us : List Ty} (hU : ∀ U ∈ Us, FcL P L bd U)
    (bd' : Id → Bool) :
    SEn P L (k + 1) (bindS σ (bind_types ids Us tenv)) (bind_types ids Us tenv) bd' := by
  refine ⟨fun x _ hx => by simp [bindS, hx], fun x a t uenv _ hl => ?_⟩
  obtain ⟨rfl, ht⟩ := lookup_bind_types ids Us hl
  exact ⟨σ, bd, hk, by simp [bindS, hl], hU t ht⟩

/-- The substitution of the type parameters bound to types of an environment of `SEn` is that of
the type parameters bound to the substituted types. -/
theorem bindS_bind_types_dsubst (σ : Id → Option Ty) : ∀ (ids : List Id) (Us : List Ty)
    (tenv : List TypeBinding) (x : Id),
    bindS σ (bind_types ids Us tenv) x = bindS noS (bind_types ids (dsubsts σ Us) []) x
  | [], _, _, _ => by simp [bind_types, bindS, lookup_type]
  | _ :: _, [], _, _ => by simp [bind_types, bindS, lookup_type, dsubsts]
  | y :: ids, U :: Us, tenv, x => by
    have ih := bindS_bind_types_dsubst σ ids Us tenv x
    simp only [bindS, bind_types, lookup_type, dsubsts] at ih ⊢
    by_cases hxy : x = y
    · simp [hxy, dsubst_noS]
    · simp only [hxy, dite_false]; exact ih

theorem dsubsts_eq_map (σ : Id → Option Ty) : ∀ Ts : List Ty, dsubsts σ Ts = Ts.map (dsubst σ)
  | [] => rfl
  | T :: Ts => by simp [dsubsts, dsubsts_eq_map σ Ts]

section Resolve
variable (hO : O.Sound)
include hO

theorem resolve_all_of {tenv : List TypeBinding} {σ : Id → Option Ty} : ∀ {Ts : List Ty},
    (∀ T ∈ Ts, O.resolve tenv T = dsubst σ T) → O.resolve_all tenv Ts = dsubsts σ Ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | T :: Ts, h => by
    rw [Inox.Bridge.resolve_cons hO, h T (.head _),
      resolve_all_of fun U hU => h U (.tail _ hU)]
    rfl

/-- Resolving a type of `fcTy` in an environment of `SEn` substitutes its type parameters. -/
theorem resolve_sen : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (bd : Id → Bool),
    SEn P L k σ tenv bd → ∀ T : Ty, FcL P L bd T → O.resolve tenv T = dsubst σ T
  | 0, _, _, _, h => h.elim
  | k + 1, σ, tenv, bd, ⟨h0, h1⟩ => fun T hT => by
    refine fcTy_rec (motive := fun T => O.resolve tenv T = dsubst σ T)
      ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) hT
    · intro T h
      cases T <;> simp only [shPrim, Bool.false_eq_true] at h <;> rw [hO.resolve] <;> rfl
    · intro x hb
      rw [hO.resolve]
      cases hl : lookup_type tenv x with
      | none => simp only [dsubst, h0 x hb hl, hl]
      | some b =>
        obtain ⟨a, t, uenv⟩ := b
        obtain ⟨σ', bd', hs, he, ht⟩ := h1 x a t uenv hb hl
        simp only [dsubst, he, hl]
        exact resolve_sen k σ' uenv bd' hs t ht
    · intro Ts h
      rw [hO.resolve]
      simp only [dsubst, resolve_all_of hO h]
    · intro T h
      rw [hO.resolve]
      simp only [dsubst, h]
    · intro K V hK hV
      rw [hO.resolve]
      simp only [dsubst, hK, hV]
    · intro s Ts _ _ h
      rw [hO.resolve]
      simp only [dsubst, resolve_all_of hO h]

end Resolve

/-! ## First-order types -/

theorem ok_false {q : Question} {G : Prop} (h : ∀ qa, O.rhsWith qa q = false) :
    O.WF q ∧ (O.Det q true → G) :=
  ⟨(wf_false h).1, fun d => absurd d (wf_false h).2⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons h t => fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, .head _, h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem_left t a ha
      exact ⟨b, .tail _ hb, hr⟩

theorem rhs_prim {T : Ty} (hT : shPrim T = true) (qa : Question → Bool) (env : Env) (v : Value) :
    O.rhsWith qa (.has_type P env v T) = prim_has_type v T := by
  cases T <;> simp only [shPrim, Bool.false_eq_true] at hT <;> rfl

theorem prim_ok (S : Safe) {T : Ty} (hT : shPrim T = true) (env : Env) (v : Value) :
    O.WF (.has_type P env v T) ∧
      (O.Det (.has_type P env v T) true → TCV O P T v ∧ noAsmV S v = true) := by
  refine ⟨Oracle.WF.leaf fun qa qa' => by rw [rhs_prim hT, rhs_prim hT], fun h => ?_⟩
  have := rhs_of_det h
  rw [rhs_prim hT, prim_has_type_eq hT] at this
  refine ⟨.base this, ?_⟩
  cases v <;> first | (simp only [noAsmV]; done) | (cases T <;> simp [baseV] at this)

/-- The safe names of the program. -/
noncomputable abbrev Sf (P : Program) : Safe := safeAll P

/-- Whether an invariant that comes to no assumption and gives a Boolean holds of a value without assumptions is determined. -/
theorem inv_ok (hO : O.Sound) {f : Id} (hf : InvPlain P f) {v : Value} (hv : noAsmV (Sf P) v = true) (args : List Ty)
    (tenv : List TypeBinding) : O.WF (.invariant_holds P f args tenv v) := by
  refine Oracle.WF.leaf fun qa qa' => ?_
  have hx : noAsmVs (Sf P) [v] = true := by simp [noAsmVs, hv]
  have hc : ∀ (qa qa' : Question → Bool) (n : Int), call_with O qa P true n f args tenv [v] =
      call_with O qa' P true n f args tenv [v] := fun qa qa' n => by
    have h1 := call_with_noAsm_le (qa := qa) (qa' := qa') (g := true) hO (safeIn_safeAll P) (Int.le_refl n) f hf.1 args tenv hx
    have h2 := call_with_noAsm_le (qa := qa') (qa' := qa) (g := true) hO (safeIn_safeAll P) (Int.le_refl n) f hf.1 args tenv hx
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [h1, h2]
      · exact h2
    · exact h1.symm
  have hb : ∀ n r, call_with O qa' P true n f args tenv [v] = .Ok r → ∃ b, r = .BoolV b := fun n r h => by
    have h2 := hf.2
    simp only [boolInv, boolExpr, boolRes, Bool.and_eq_true] at h2
    rw [hc _ O.answer, call_with_answer_eq] at h
    cases P with
    | Program fs cs ss is eqs ft =>
      exact call_boolRes hO h2.2 n.toNat n (Nat.le_refl _) f h2.1 _ _ _ _ h
  simp only [Oracle.rhsWith, decide_eq_decide]
  refine exists_congr fun n => exists_congr fun r => ?_
  rw [hc qa qa' n, Bool.and_eq_true, Bool.and_eq_true]
  refine and_congr_right fun h => ?_
  obtain ⟨b, rfl⟩ := hb n r (by simpa using h)
  simp only [value_holds_with]

/-- The typing of a value at a type of `fcTy`, in an environment of `SEn`, is determined, and where
it holds the value is of the type with its type parameters replaced, and holds no closure. -/
theorem sortsTy_ok (hO : O.Sound) (hL : SortsOk P L) : ∀ (n : Nat) (v : Value), sizeOf v < n →
    ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (w : List Binding)
      (bd : Id → Bool) (T : Ty), SEn P L k σ tenv bd → FcL P L bd T →
      O.WF (.has_type P (.Env tenv w) v T) ∧
        (O.Det (.has_type P (.Env tenv w) v T) true →
          TCV O P (dsubst σ T) v ∧ noAsmV (Sf P) v = true) := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv k
  induction k with
  | zero => intro σ tenv w bd T hS; exact hS.elim
  | succ k ihk =>
  intro σ tenv w bd T hS hT
  revert σ tenv w hS
  refine fcTy_rec (motive := fun T => FcL P L bd T → ∀ σ tenv w, SEn P L (k + 1) σ tenv bd →
      O.WF (.has_type P (.Env tenv w) v T) ∧
        (O.Det (.has_type P (.Env tenv w) v T) true →
          TCV O P (dsubst σ T) v ∧ noAsmV (Sf P) v = true))
    ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) hT hT
  · -- primitive types
    intro T hp _hT σ tenv w _hS
    have he : dsubst σ T = T := by
      clear ihn ihk; cases T <;> simp_all only [shPrim, dsubst, Bool.false_eq_true]
    rw [he]
    exact prim_ok (Sf P) hp _ v
  · -- type parameters
    intro x hx _hT σ tenv w hS
    obtain ⟨h0, h1⟩ := hS
    cases hl : lookup_type tenv x with
    | none =>
      have hl' : lookup_type (env_types (.Env tenv w)) x = none := hl
      refine ⟨Oracle.WF.leaf fun qa qa' => by
        rw [Oracle.rhsWith_tparam_none qa hl', Oracle.rhsWith_tparam_none qa' hl'], fun h => ?_⟩
      have := rhs_of_det h
      rw [Oracle.rhsWith_tparam_none _ hl'] at this
      simp only [dsubst, h0 x hx hl]
      cases v <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at this
      subst this
      exact ⟨.base (by simp [baseV]), by simp [noAsmV]⟩
    | some b =>
      obtain ⟨a, t, uenv⟩ := b
      obtain ⟨σ', bd', hs', he, ht⟩ := h1 x a t uenv hx hl
      have hl' : lookup_type (env_types (.Env tenv w)) x = some (.TypeBinding a t uenv) := hl
      obtain ⟨w', i'⟩ := ihk σ' uenv [] bd' t hs' ht
      refine ⟨?_, fun h => ?_⟩
      · obtain ⟨β, d⟩ := w'
        exact ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa hl'⟩
      · simp only [dsubst, he]
        exact i' (h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl').symm)
  · -- tuples
    intro Ts _ih hT σ tenv w hS
    simp only [FcL, fcTy, fcTys_iff] at hT
    cases v
    case TupleV xs =>
      simp only [Value.TupleV.sizeOf_spec] at hv
      obtain ⟨wl, il⟩ := have_types_ok (O := O) (P := P)
        (Q := fun T x => TCV O P (dsubst σ T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) xs Ts
        fun x hx T hm => ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 1) σ tenv w bd T
          hS (hT T hm)
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [wl.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith] at this
      have hl := il (det_of_wf wl this)
      refine ⟨?_, ?_⟩
      · simp only [dsubst, dsubsts_eq_map]
        exact .tuple (tcvl_iff_forall₂.2 (List.forall₂_map_right_iff.2 (hl.imp fun _ _ h => h.1)))
      · simp only [noAsmV]
        exact noAsmVs_iff.2 fun x hx =>
          let ⟨_, _, h⟩ := forall₂_mem_left hl x hx; h.2
    all_goals exact ok_false fun _ => rfl
  · -- sets
    intro u _ih hT σ tenv w hS
    have hu : FcL P L bd u := by simpa only [FcL, fcTy] using hT
    cases v
    case SetV base xs =>
      simp only [Value.SetV.sizeOf_spec] at hv
      obtain ⟨wa, ia⟩ := all_ok (O := O) (P := P)
        (Q := fun T x => TCV O P (dsubst σ T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) u xs
        fun x hx => ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 1) σ tenv w bd u hS hu
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [wa.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨hb, ha, m, hd⟩ := this
      have hx := ia (det_of_wf wa ha)
      rw [env_types, resolve_sen hO (k + 1) σ tenv bd hS u hu] at hb
      simp only [dsubst]
      have : Asked (Ask.admitted O P (.SetType (dsubst σ u)) (.SetV base xs)) := ⟨_, hd⟩
      refine ⟨.set (tcve_iff.2 fun x h => (hx x h).1) ?_, ?_⟩
      · simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hb, prims_distinct_of_values hO.toSoundRest hd⟩
      · simp only [noAsmV]
        exact noAsmVs_iff.2 fun x h => (hx x h).2
    all_goals exact ok_false fun _ => rfl
  · -- maps
    intro K V _ihK _ihV hT σ tenv w hS
    simp only [FcL, fcTy, Bool.and_eq_true] at hT
    cases v
    case MapV kt vt xs d =>
      simp only [Value.MapV.sizeOf_spec] at hv
      have hsz : ∀ a b, MapEntry.MapEntry a b ∈ xs → sizeOf a < n ∧ sizeOf b < n := by
        intro a b hm
        have := List.sizeOf_lt_of_mem hm
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      obtain ⟨wd, id⟩ := ihn d (by omega) (k + 1) σ tenv w bd V hS hT.2
      obtain ⟨wm, im⟩ := map_ok (O := O) (P := P)
        (Q := fun T x => TCV O P (dsubst σ T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) K V xs
        fun a b hm => ⟨ihn a (hsz a b hm).1 (k + 1) σ tenv w bd K hS hT.1,
          ihn b (hsz a b hm).2 (k + 1) σ tenv w bd V hS hT.2⟩
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]
        rw [wd.agree hqa Oracle.consistent_detAnswer, wm.agree hqa Oracle.consistent_detAnswer],
        fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨⟨hk, ht⟩, hd, hm, m, hn⟩ := this
      have hdd := id (det_of_wf wd hd)
      have hx := im (det_of_wf wm hm)
      rw [env_types, resolve_sen hO (k + 1) σ tenv bd hS K hT.1] at hk
      rw [env_types, resolve_sen hO (k + 1) σ tenv bd hS V hT.2] at ht
      simp only [dsubst]
      have : Asked (Ask.admitted O P (.MapType (dsubst σ K) (dsubst σ V)) (.MapV kt vt xs d)) := ⟨_, hn⟩
      refine ⟨.map (tcvm_iff.2 fun a b h => ⟨(hx a b h).1.1, (hx a b h).2.1⟩) hdd.1 ⟨?_, ht⟩, ?_⟩
      · simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk, prims_distinct_of_values hO.toSoundRest hn⟩
      · simp only [noAsmV, Bool.and_eq_true]
        exact ⟨noAsmMap_iff.2 fun a b h => ⟨(hx a b h).1.2, (hx a b h).2.2⟩, hdd.2⟩
    all_goals exact ok_false fun _ => rfl
  · -- datatypes
    intro s Ts _hs _har _ih hT σ tenv w hS
    have hTs : ∀ U ∈ Ts, FcL P L bd U := by
      simp only [FcL, fcTy, Bool.and_eq_true, fcTys_iff] at hT; exact hT.2
    have hT' : FcL P L (fun _ => true) (dsubst σ (.ADTType s Ts)) :=
      fc_dsubst_any (sen_fc _ _ _ _ hS) hT
    have hE : erase_all (dsubsts σ Ts) = dsubsts σ Ts := by
      have := fc_erase hT'
      simpa only [dsubst, erase, Ty.ADTType.injEq, true_and] using this
    have hR : erase_all (O.resolve_all tenv Ts) = dsubsts σ Ts := by
      rw [resolve_all_of hO fun U hU => resolve_sen hO (k + 1) σ tenv bd hS U (hTs U hU), hE]
    cases v
    case ADTV c tps vs =>
      simp only [Value.ADTV.sizeOf_spec] at hv
      obtain ⟨fs0, cs, ss, is, eq, ft⟩ := P
      cases hc : lookup_ctor cs c with
      | Ok ctor =>
        obtain ⟨c1, s2, fields⟩ := ctor
        by_cases hss : s = s2
        · subst hss
          obtain ⟨s0, tparams, inv, hl, hinv, hF, -⟩ := sorts_ctor hL hT hc
          change lookup_sort ss s = _ at hl
          have hSN := sen_bind hS tparams (Us := Ts) (fun U hU => hTs U hU) (tparams.contains ·)
          obtain ⟨wp, ip⟩ := params_ok (O := O) (P := .Program fs0 cs ss is eq ft)
            (Q := fun T x => TCV O (.Program fs0 cs ss is eq ft)
              (dsubst (bindS σ (bind_types tparams Ts tenv)) T) x ∧ noAsmV (Sf (.Program fs0 cs ss is eq ft)) x = true) vs fields
            (.Env (bind_types tparams Ts tenv) []) fun env' he x hx F hm => by
              obtain ⟨tys', w'⟩ := env'
              simp only [env_types] at he
              subst he
              exact ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 1 + 1) _ _ w' _ F
                hSN (hF F hm)
          have key : tps = erase_all (O.resolve_all tenv Ts) →
              O.detAnswer (.params_have_types (.Program fs0 cs ss is eq ft) (.Env (bind_types tparams Ts tenv) []) vs fields) = true →
              TCV O (.Program fs0 cs ss is eq ft) (dsubst σ (.ADTType s Ts)) (.ADTV c tps vs) ∧
                noAsmV (Sf (.Program fs0 cs ss is eq ft)) (.ADTV c tps vs) = true := by
            intro htps hp
            obtain ⟨s0', tparams', inv', hl', -, -, Fs, hcF, hFs, -⟩ := sorts_ctor hL hT' hc
            change lookup_sort ss s = _ at hl'
            rw [hl] at hl'
            cases hl'
            have hpl := ip (det_of_wf wp hp)
            refine ⟨?_, ?_⟩
            · simp only [dsubst]
              refine .adt hcF ?_ (fun he => by simp [sortEq, pSs, hl] at he) (htps.trans hR)
              rw [hFs]
              refine tcvl_iff_forall₂.2 (List.forall₂_map_right_iff.2 (hpl.imp fun x F h => ?_))
              have : dsubst (bindS noS (bind_types tparams (dsubsts σ Ts) [])) F =
                  dsubst (bindS σ (bind_types tparams Ts tenv)) F := by
                congr 1; funext z; exact (bindS_bind_types_dsubst σ tparams Ts tenv z).symm
              rw [this]; exact h.1
            · simp only [noAsmV]
              exact noAsmVs_iff.2 fun x hx =>
                let ⟨_, _, h⟩ := forall₂_mem_left hpl x hx; h.2
          refine ⟨Oracle.WF.intro fun qa hqa => ?_, fun h => ?_⟩
          · simp only [Oracle.rhsWith, hc, hl, env_types]
            rw [wp.agree hqa Oracle.consistent_detAnswer]
            cases inv with
            | none => rfl
            | some f =>
              dsimp only
              rw [Bool.eq_iff_iff]
              simp only [Bool.and_eq_true]
              refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
              have h1 : tps = erase_all (O.resolve_all tenv Ts) := (@decide_eq_true_iff _ (_)).1 h1.2
              rw [(inv_ok hO (hinv f rfl) (key h1 h2).2 Ts tenv).agree hqa Oracle.consistent_detAnswer]
          · have := rhs_of_det h
            simp only [Oracle.rhsWith, hc, hl, env_types, Bool.and_eq_true] at this
            exact key ((@decide_eq_true_iff _ (_)).1 this.1.2) this.2.1
        · exact ok_false fun qa => by
            simp only [Oracle.rhsWith, hc]
            split <;> simp [hss]
      | Stuck => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]
      | OutOfFuel => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]
    all_goals exact ok_false fun _ => rfl

/-- `sortsTy_ok`, of the types of `FcB`. -/
theorem foOk (hO : O.Sound) : ∀ (n : Nat) (v : Value), sizeOf v < n →
    ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (w : List Binding)
      (bd : Id → Bool) (T : Ty), SEn P (fcSorts (pCs P) (pSs P)) k σ tenv bd → FcB P bd T →
      O.WF (.has_type P (.Env tenv w) v T) ∧
        (O.Det (.has_type P (.Env tenv w) v T) true →
          TCV O P (dsubst σ T) v ∧ noAsmV (Sf P) v = true) :=
  sortsTy_ok hO (sortsOk_fc P)

/-! ## Comparisons with other answers -/

set_option smartUnfolding false in
theorem same_upto_with_withAnswers (qa : Question → Bool) :
    same_upto_with (O.withAnswers qa) = same_upto_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem all_same_upto_with_withAnswers (qa : Question → Bool) :
    all_same_upto_with (O.withAnswers qa) = all_same_upto_with O := by
  with_unfolding_all rfl

theorem all_same_upto_with_eq (qa : Question → Bool) :
    all_same_upto_with O qa = all_same_upto (O.withAnswers qa) := by
  rw [← all_same_upto_with_withAnswers qa, ← (same_with_answer_eqs (O := O.withAnswers qa)).2,
    Oracle.answer_withAnswers]

theorem same_upto_with_eq (qa : Question → Bool) :
    same_upto_with O qa = same_upto (O.withAnswers qa) := by
  rw [← same_upto_with_withAnswers qa, ← (same_with_answer_eqs (O := O.withAnswers qa)).1,
    Oracle.answer_withAnswers]

/-! ## Types of `knTy` -/

/-- The typing of values at `T` is determined, and where it holds the value is of type-checked
closures without assumptions. -/
def KnOk (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ E v, O.WF (.has_type P (.Env [] E) v T) ∧
    (O.Det (.has_type P (.Env [] E) v T) true → TCV O P T v ∧ noAsmV (Sf P) v = true)

/-- Values of type-checked closures without assumptions at `T` are the same alike with any answers
that agree with determination. -/
def SameOk (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ qa qa', O.Consistent qa → O.Consistent qa' → ∀ n a b, TCV O P T a → TCV O P T b →
    noAsmV (Sf P) a = true → noAsmV (Sf P) b = true →
    sameR (O.withAnswers qa) P n a b → sameR (O.withAnswers qa') P n a b

/-- `KnOk` in one environment. -/
def KnOkAt (O : Oracle) (P : Program) (env : Env) (T : Ty) : Prop :=
  ∀ v, O.WF (.has_type P env v T) ∧
    (O.Det (.has_type P env v T) true → TCV O P T v ∧ noAsmV (Sf P) v = true)

theorem knOk_listAt {env : Env} {Ts : List Ty} (h : ∀ T ∈ Ts, KnOkAt O P env T) (vs : List Value) :
    O.WF (.have_types P env vs Ts) ∧
      (O.Det (.have_types P env vs Ts) true →
        TCVL O P Ts vs ∧ noAsmVs (Sf P) vs = true) := by
  obtain ⟨w, i⟩ := have_types_ok (O := O) (P := P)
    (Q := fun T x => TCV O P T x ∧ noAsmV (Sf P) x = true) env vs Ts
    fun x _ T hT => h T hT x
  refine ⟨w, fun hd => ?_⟩
  have hl := i hd
  exact ⟨tcvl_iff_forall₂.2 (hl.imp fun _ _ h => h.1),
    noAsmVs_iff.2 fun x hx => let ⟨_, _, h⟩ := forall₂_mem_left hl x hx; h.2⟩

theorem knOk_list {Ts : List Ty} (h : ∀ T ∈ Ts, KnOk O P T) (E : List Binding) (vs : List Value) :
    O.WF (.have_types P (.Env [] E) vs Ts) ∧
      (O.Det (.have_types P (.Env [] E) vs Ts) true →
        TCVL O P Ts vs ∧ noAsmVs (Sf P) vs = true) :=
  knOk_listAt (fun T hT v => h T hT E v) vs

/-- Answers that agree with determination answer a determined question alike. -/
theorem det_of_consistent {r : Question} (h : O.WF r) {qa : Question → Bool} (hqa : O.Consistent qa)
    (e : qa r = true) : O.Det r true := by
  obtain ⟨β, d⟩ := h
  rw [hqa _ _ d] at e
  exact e ▸ d

section
variable (hO : O.Sound)
include hO

/-- A closure without assumptions, applied to values without them, has the same result with any
answers. -/
theorem apply_eq {f : Value} (hf : noAsmV (Sf P) f = true) {xs : List Value}
    (hx : noAsmVs (Sf P) xs = true) (qa qa' : Question → Bool) (g : Bool) (n : Int) :
    apply_with O qa P g n f xs = apply_with O qa' P g n f xs := by
  have h1 := apply_with_noAsm_le (qa := qa) (qa' := qa') (g := g) hO (safeIn_safeAll P)
    (Int.le_refl n) hf hx
  have h2 := apply_with_noAsm_le (qa := qa') (qa' := qa) (g := g) hO (safeIn_safeAll P)
    (Int.le_refl n) hf hx
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact h2
  · exact h1.symm

theorem admitted_ok [KeepsAdmitted O P] (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) {T : Ty} (hE : erase T = T)
    {f : Value} (h : admitted O P T f = true) : TCV O P T f ∧ noAsmV (Sf P) f = true := by
  have ha := h
  simp only [admitted, Bool.and_eq_true] at ha
  refine ⟨hE ▸ AdmitsCaptured.tcv hO.toSoundRest h, ?_⟩
  obtain ⟨-, h2⟩ := ha
  cases f
  case ClosureV ps b e =>
    obtain ⟨tys, bs⟩ := e
    simp only [Bool.or_eq_true, hA] at h2
    rcases h2 with hi | hn
    · simp [noAsmV, hi]
    · exact hn
  all_goals simp at h2

end

section
variable [KeepsAdmitted O P] (hO : O.Sound)
include hO

omit hO in
omit [KeepsAdmitted O P] in
theorem sames_transfer {Ts : List Ty} (hs : ∀ T ∈ Ts, SameOk O P T) {qa qa' : Question → Bool}
    (hqa : O.Consistent qa) (hqa' : O.Consistent qa') {n : Int} :
    ∀ {xs ys : List Value}, TCVL O P Ts xs → TCVL O P Ts ys → noAsmVs (Sf P) xs = true →
      noAsmVs (Sf P) ys = true → List.Forall₂ (sameR (O.withAnswers qa) P n) xs ys →
      List.Forall₂ (sameR (O.withAnswers qa') P n) xs ys
  | _, _, .nil, .nil, _, _, _ => .nil
  | _, _, .cons h t, .cons h' t', hx, hy, .cons r rs => by
    simp only [noAsmVs, Bool.and_eq_true] at hx hy
    exact .cons (hs _ (.head _) qa qa' hqa hqa' n _ _ h h' hx.1 hy.1 r)
      (sames_transfer (fun T hT => hs T (.tail _ hT)) hqa hqa' t t' hx.2 hy.2 rs)

/-- `fnOk` in any environment where the types resolve to themselves. -/
theorem fnOkAt {Ts : List Ty} {U : Ty} (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U)
    {tenv : List TypeBinding} {E : List Binding}
    (hTs : ∀ T ∈ Ts, KnOk O P T) (hU : KnOk O P U)
    (hTsE : ∀ T ∈ Ts, KnOkAt O P (.Env tenv E) T) (hUE : KnOkAt O P (.Env tenv E) U) (hR : O.resolve_all tenv Ts = Ts) (hRU : O.resolve tenv U = U)
    (hsTs : ∀ T ∈ Ts, SameOk O P T)
    (hsU : SameOk O P U) {f : Value} (hft : TCV O P (.FunctionType Ts U) f)
    (hfn : noAsmV (Sf P) f = true) :
    O.WF (.function_has_type P (.Env tenv E) f Ts U) ∧
      O.WF (.function_terminates P (.Env tenv E) f Ts) ∧ O.WF (.congruent P f) := by
  have hE := hEr
  simp only [erase, Ty.FunctionType.injEq] at hE
  refine ⟨?_, ?_, ?_⟩
  · refine Oracle.WF.intro fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [decide_eq_decide]
    simp only [env_types, env_vars, hR, hRU, hE.1, hE.2]
    refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r => ?_
    obtain ⟨wh, ih⟩ := knOk_list hTs E vs
    obtain ⟨whE, ihE⟩ := knOk_listAt hTsE vs
    rw [wh.agree hqa Oracle.consistent_detAnswer, (hU E r).1.agree hqa Oracle.consistent_detAnswer,
      whE.agree hqa Oracle.consistent_detAnswer, (hUE r).1.agree hqa Oracle.consistent_detAnswer]
    cases hd : O.detAnswer (.have_types P (.Env [] E) vs Ts) with
    | true => rw [apply_eq hO hfn (ih (det_of_wf wh hd)).2 qa O.detAnswer]
    | false =>
      cases hdE : O.detAnswer (.have_types P (.Env tenv E) vs Ts) with
      | true => rw [apply_eq hO hfn (ihE (det_of_wf whE hdE)).2 qa O.detAnswer]
      | false => simp
  · refine Oracle.WF.intro fun qa hqa => ?_
    obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
    cases ft
    · rfl
    · simp only [Oracle.rhsWith]
      rw [decide_eq_decide]
      refine forall_congr' fun vs => ?_
      obtain ⟨wh, ih⟩ := knOk_listAt hTsE vs
      rw [wh.agree hqa Oracle.consistent_detAnswer]
      cases hd : O.detAnswer (.have_types (.Program fs cs ss is eq .TotalFunctions) (.Env tenv E) vs Ts) with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq,
          apply_eq hO hfn (ih (det_of_wf wh hd)).2 qa O.detAnswer]
  · obtain ⟨ps, b, e, rfl⟩ := tcv_closure hft
    have hps := tcv_params hO.toSoundRest hft
    refine Oracle.WF.intro fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [decide_eq_decide]
    simp only [hps]
    refine forall_congr' fun vs => forall_congr' fun ws => ?_
    obtain ⟨wv, iv⟩ := knOk_list hTs [] vs
    obtain ⟨ww, iw⟩ := knOk_list hTs [] ws
    rw [wv.agree hqa Oracle.consistent_detAnswer, ww.agree hqa Oracle.consistent_detAnswer]
    cases hdv : O.detAnswer (.have_types P (.Env [] []) vs Ts) with
    | false => simp
    | true =>
    cases hdw : O.detAnswer (.have_types P (.Env [] []) ws Ts) with
    | false => simp
    | true =>
    obtain ⟨tv, nv⟩ := iv (det_of_wf wv hdv)
    obtain ⟨tw, nw⟩ := iw (det_of_wf ww hdw)
    have hav := fun m => apply_eq hO hfn nv qa O.detAnswer true m
    have haw := fun m => apply_eq hO hfn nw qa O.detAnswer true m
    have hall : (∀ n, all_same_upto_with O qa P n vs ws = true) ↔
        (∀ n, all_same_upto_with O O.detAnswer P n vs ws = true) := by
      simp only [all_same_upto_with_eq, all_same_iff]
      exact ⟨fun h n => sames_transfer hsTs hqa Oracle.consistent_detAnswer tv tw nv nw (h n),
        fun h n => sames_transfer hsTs Oracle.consistent_detAnswer hqa tv tw nv nw (h n)⟩
    have hsame : ∀ m x y, apply_with O O.detAnswer P true m (.ClosureV ps b e) vs = .Ok x →
        apply_with O O.detAnswer P true m (.ClosureV ps b e) ws = .Ok y →
        ((∀ n, same_upto_with O qa P n x y = true) ↔
          (∀ n, same_upto_with O O.detAnswer P n x y = true)) := by
      intro m x y hx hy
      have := collsOk_admitted (P := P) hO (Oracle.soundRest_withAnswers hO.toSoundRest O.detAnswer)
      have tx := apply_with_tcv hO _ hft tv hx
      have ty := apply_with_tcv hO _ hft tw hy
      have nx := apply_with_noAsmV hO.toSoundRest (safeIn_safeAll P) hfn nv hx
      have ny := apply_with_noAsmV hO.toSoundRest (safeIn_safeAll P) hfn nw hy
      simp only [same_upto_with_eq]
      exact ⟨fun h n => hsU qa _ hqa Oracle.consistent_detAnswer n x y tx ty nx ny (h n),
        fun h n => hsU _ qa Oracle.consistent_detAnswer hqa n x y tx ty nx ny (h n)⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.true_and, Bool.and_true]
    simp only [hav, haw, hall]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨m, x, y, ⟨hx, hy⟩, h⟩ => ⟨m, x, y, ⟨hx, hy⟩,
      (hsame m x y hx hy).1 h⟩, fun ⟨m, x, y, ⟨hx, hy⟩, h⟩ => ⟨m, x, y, ⟨hx, hy⟩,
      (hsame m x y hx hy).2 h⟩⟩)

/-- The questions of the type of a type-checked closure without assumptions are determined, at a
type whose parameters and result have determined typings. -/
theorem fnOk {Ts : List Ty} {U : Ty} (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hTs : ∀ T ∈ Ts, KnOk O P T) (hU : KnOk O P U) (hsTs : ∀ T ∈ Ts, SameOk O P T)
    (hsU : SameOk O P U) {f : Value} (hft : TCV O P (.FunctionType Ts U) f)
    (hfn : noAsmV (Sf P) f = true) (E : List Binding) :
    O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
      O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f) :=
  fnOkAt hO hEr hTs hU (fun T hT v => hTs T hT E v) (fun v => hU E v) (resolve_all_empty hO Ts)
    (resolve_empty hO U) hsTs hsU hft hfn

omit [KeepsAdmitted O P] in
theorem knOk_fo {T : Ty} (hT : FcB P (fun _ => true) T) : KnOk O P T := by
  intro E v
  obtain ⟨w, i⟩ := foOk hO _ v (Nat.lt_succ_self _) 1 noS [] E _ T (sen_nil _) hT
  exact ⟨w, fun h => by have := i h; rwa [dsubst_noS] at this⟩

omit hO in
omit [KeepsAdmitted O P] in
theorem knOk_tuple {Ts : List Ty} (hTs : ∀ T ∈ Ts, KnOk O P T) : KnOk O P (.TupleType Ts) := by
  intro E v
  cases v
  case TupleV xs =>
    obtain ⟨w, i⟩ := knOk_list hTs E xs
    refine ⟨Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]; rw [w.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
    have := rhs_of_det h
    simp only [Oracle.rhsWith] at this
    obtain ⟨t, n⟩ := i (det_of_wf w this)
    exact ⟨.tuple t, by simpa only [noAsmV] using n⟩
  all_goals exact ok_false fun _ => rfl

theorem knOk_fnAt (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) {Ts : List Ty} {U : Ty}
    (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U) {tenv : List TypeBinding}
    {E : List Binding} (hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T)
    (hU : KnOk O P U ∧ SameOk O P U) (hTsE : ∀ T ∈ Ts, KnOkAt O P (.Env tenv E) T)
    (hUE : KnOkAt O P (.Env tenv E) U) (hR : O.resolve_all tenv Ts = Ts)
    (hRU : O.resolve tenv U = U)
    (hRF : O.resolve tenv (.FunctionType Ts U) = .FunctionType Ts U) :
    KnOkAt O P (.Env tenv E) (.FunctionType Ts U) := by
  intro v
  cases v
  case ClosureV ps b e =>
    by_cases hadm : admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true
    · obtain ⟨ht, hn⟩ := admitted_ok hO hA hEr hadm
      obtain ⟨w1, w2, w3⟩ := fnOkAt hO hEr (fun T h => (hTs T h).1) hU.1 hTsE hUE hR hRU
        (fun T h => (hTs T h).2) hU.2 ht hn
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith, env_types, hRF]
        rw [w1.agree hqa Oracle.consistent_detAnswer, w2.agree hqa Oracle.consistent_detAnswer,
          w3.agree hqa Oracle.consistent_detAnswer], fun _ => ⟨ht, hn⟩⟩
    · exact ok_false fun qa => by
        simp only [Oracle.rhsWith, env_types, hRF]
        simp [hadm]
  all_goals exact ok_false fun _ => rfl

theorem knOk_fn (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) {Ts : List Ty} {U : Ty}
    (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T)
    (hU : KnOk O P U ∧ SameOk O P U) : KnOk O P (.FunctionType Ts U) := fun E =>
  knOk_fnAt hO hA hEr hTs hU (fun T h v => (hTs T h).1 E v) (fun v => hU.1 E v)
    (resolve_all_empty hO Ts) (resolve_empty hO U) (resolve_empty hO _)

omit [KeepsAdmitted O P] in
theorem sameOk_fo {T : Ty} (hT : FcB P (fun _ => true) T) (hTk : FoKeys P T) : SameOk O P T := by
  intro qa qa' _ _ n a b ha hb _ _ h
  by_cases hn : 0 < n
  · have hF : FoTy P T := fc_fo hT
    have h1 := same_fo (O := O.withAnswers qa) (P := P)
      (Oracle.soundRest_withAnswers hO.toSoundRest qa) hn hF hTk (tcv_valTy ha) (tcv_valTy hb)
    have h2 := same_fo (O := O.withAnswers qa') (P := P)
      (Oracle.soundRest_withAnswers hO.toSoundRest qa') hn hF hTk (tcv_valTy ha) (tcv_valTy hb)
    exact h2.2 (h1.1 h)
  · exact same_zero (by omega) _ _

omit hO in
omit [KeepsAdmitted O P] in
theorem sameOk_tuple {Ts : List Ty} (hs : ∀ T ∈ Ts, SameOk O P T) : SameOk O P (.TupleType Ts) := by
  intro qa qa' hqa hqa' n a b ha hb na nb h
  by_cases hn : 0 < n
  · cases ha with
    | base h0 => simp [baseV] at h0
    | tuple hl =>
      cases hb with
      | base h0 => simp [baseV] at h0
      | tuple hl' =>
        rw [same_tuple hn] at h ⊢
        simp only [noAsmV] at na nb
        exact sames_transfer hs hqa hqa' hl hl' na nb h
  · exact same_zero (by omega) _ _

theorem sameOk_fn {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, KnOk O P T) (hU : SameOk O P U) :
    SameOk O P (.FunctionType Ts U) := by
  intro qa qa' hqa hqa' n a b ha hb na nb h
  by_cases hn : 0 < n
  · obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    obtain ⟨ps', bd', e', rfl⟩ := tcv_closure hb
    have hps := tcv_params hO.toSoundRest ha
    rw [same_clo hn] at h ⊢
    refine ⟨⟨_, _, _, rfl⟩, fun vs hv => ?_⟩
    change qa' (.have_types P (.Env [] [])  vs
      (erase_all (O.resolve_all (env_types e) (param_types ps)))) = true at hv
    rw [hps] at hv
    obtain ⟨wv, iv⟩ := knOk_list hTs [] vs
    have hd := det_of_consistent wv hqa' hv
    obtain ⟨tv, nv⟩ := iv hd
    have hv1 : (O.withAnswers qa).have_types P (.Env [] []) vs
        (erase_all ((O.withAnswers qa).resolve_all (env_types e) (param_types ps))) = true := by
      change qa (.have_types P (.Env [] []) vs
        (erase_all (O.resolve_all (env_types e) (param_types ps)))) = true
      rw [hps]; exact hqa _ _ hd
    have e1 : ∀ m g, noAsmV (Sf P) g = true →
        apply (O.withAnswers qa) P true m g vs = apply (O.withAnswers qa') P true m g vs := by
      intro m g hg
      rw [← Inox.QEquiv.apply_with_eq, ← Inox.QEquiv.apply_with_eq]
      exact apply_eq hO hg nv qa qa' true m
    have := collsOk_admitted (P := P) hO (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    rcases h.2 vs hv1 with hdiv | ⟨m, x, y, hx, hy, hs⟩
    · left; intro m x; rw [← e1 m _ na, ← e1 m _ nb]; exact hdiv m x
    · right
      refine ⟨m, x, y, by rw [← e1 m _ na]; exact hx, by rw [← e1 m _ nb]; exact hy, ?_⟩
      rw [← Inox.QEquiv.apply_with_eq] at hx hy
      exact hU qa qa' hqa hqa' (n - 1) x y (apply_with_tcv hO qa ha tv hx)
        (apply_with_tcv hO qa hb tv hy)
        (apply_with_noAsmV hO.toSoundRest (safeIn_safeAll P) na nv hx)
        (apply_with_noAsmV hO.toSoundRest (safeIn_safeAll P) nb nv hy) hs
  · exact same_zero (by omega) _ _

/-- The typing of values at a type of `knTy` is determined, and values of type-checked closures
without assumptions of the type are the same alike with any answers that agree with
determination. -/
theorem knOk_sameOk (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) :
    ∀ T, Kn P T → KnOk O P T ∧ SameOk O P T
  | .FunctionType Ts U, hk => by
    have hk' := hk
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at hk'
    have hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knOk_sameOk hA T (hk'.1 T hT)
    have hU := knOk_sameOk hA U hk'.2
    exact ⟨knOk_fn hO hA (knTy_erase _ hk) hTs hU, sameOk_fn hO (fun T h => (hTs T h).1) hU.2⟩
  | .TupleType Ts, hk => by
    have hk' := hk
    simp only [Kn, knTy, knTys_iff] at hk'
    have hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knOk_sameOk hA T (hk' T hT)
    exact ⟨knOk_tuple (fun T h => (hTs T h).1), sameOk_tuple (fun T h => (hTs T h).2)⟩
  | .IntegerType, hk | .BooleanType, hk | .UnitType, hk | .CharType, hk | .RealType, hk
  | .StringType, hk | .BVType _ _, hk | .FPType _ _, hk | .RoundingModeType, hk
  | .TypeParameter _, hk | .SetType _, hk | .BagType _, hk | .MapType _ _, hk | .ADTType _ _, hk
  | .PropType, hk | .PiType _ _, hk | .SigmaType _ _, hk | .RefinementType _ _ _, hk => by
    simp only [Kn, knTy, Bool.and_eq_true] at hk
    exact ⟨knOk_fo hO hk.1.1, sameOk_fo hO hk.1.1 (FoKeys.of_foKeys hk.2)⟩

end

/-- An oracle that admits exactly the closures without reachable assumptions determines the
questions of the types of the closures that it admits, in every program. -/
theorem typesDet_noAsm [KeepsAdmitted O P] (hO : O.Sound)
    (hA : ∀ t v, O.admits P t v = noAsmV (safeAll P) v) : TypesDet O P where
  fn {Ts U f E} hk hf := by
    have hk' := hk
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at hk'
    have hTs := fun T (hT : T ∈ Ts) => knOk_sameOk hO hA T (hk'.1 T hT)
    have hU := knOk_sameOk hO hA U hk'.2
    have hEr := knTy_erase _ hk
    obtain ⟨ht, hn⟩ := admitted_ok hO hA hEr hf
    exact fnOk hO hEr (fun T h => (hTs T h).1) hU.1 (fun T h => (hTs T h).2) hU.2 ht hn E

end Inox.Joined
