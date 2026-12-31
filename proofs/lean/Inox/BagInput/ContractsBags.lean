/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.ContractsEnc
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The contracts of encoded functions whose types have bags
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.AsmConverse

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A function `f'` that relates to a function `f` of the input whose results at the arguments `PT`
are of `T`, and that has some where the input's functions are total, has results of `T'` at the
arguments `PT'`, where each of these is equivalent to arguments that relate to some of `PT`, and `T`
gives `T'` of the results that relate up to equivalence. -/
theorem contract_of_relE (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hR : O.Respects)
    (hTW : O.Answered) {ks : List Kind} {k : Kind}
    {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f') {tot : Prop}
    {PT PT' : List Value → Prop} {T T' : List Value → Value → Prop}
    (hargs : ∀ vs', PT' vs' → ∃ vs ws', PT vs ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧
      equiv_values ws' vs' = true)
    (hC : ∀ vs, PT vs → (∀ n r, apply O Ps true n f vs = .Ok r → T vs r) ∧
      (tot → ∃ n r, apply O Ps true n f vs = .Ok r))
    (hres : ∀ vs ws' vs' r r', PT vs → PT' vs' → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') →
      equiv_values ws' vs' = true → RelE O P N R E T0 S k r r' → T vs r →
      (∃ n, apply O P true n f' vs' = .Ok r') → T' vs' r') :
    ∀ vs', PT' vs' → (∀ n r', apply O P true n f' vs' = .Ok r' → T' vs' r') ∧
      (tot → ∃ n r', apply O P true n f' vs' = .Ok r') := by
  have hqa := hTW.consistentC
  intro vs' hp'
  obtain ⟨vs, ws', hp, hRv, hE⟩ := hargs vs' hp'
  have fwd : ∀ n r, apply O Ps true n f vs = .Ok r → ∃ r' m, Rel O P N R E T0 S k r r' ∧
      ∀ l, m ≤ l → apply O P true l f' ws' = .Ok r' := fun n r h => by
    have := apply_fwd hB hSo hF ht hf hRv O.answer O.answer (n := n) (v := r) (by simpa using h)
    simpa using this
  have mv : ∀ {a b : List Value}, equiv_values a b = true → ∀ n r, apply O P true n f' a = .Ok r →
      ∃ r2, apply O P true n f' b = .Ok r2 ∧ equiv_value r r2 = true := fun hab n r h => by
    have := (Inox.QEquiv.apply_rr' hR hqa.1 (P := P) (gd := true)
      (Inox.Equivalent.eqv_refl f') hab n).ok (by simpa using h)
    simpa using this
  refine ⟨fun n r' h' => ?_, fun htot => ?_⟩
  · obtain ⟨r2, e2, hr2⟩ := mv (Inox.Equivalent.values_symm' hE) n r' h'
    obtain ⟨r, m, hr, hRr⟩ := apply_back hB hSo hF ht hf hRv O.answer O.answer (n := n) (v' := r2)
      (by simpa using e2)
    simp only [apply_with_answer'] at hr
    exact hres vs ws' vs' r r' hp hp' hRv hE ⟨r2, hRr, Inox.Equivalent.eqv_symm hr2⟩ ((hC vs hp).1 m r hr)
      ⟨n, h'⟩
  · obtain ⟨n, r, hr⟩ := (hC vs hp).2 htot
    obtain ⟨r', m, -, e⟩ := fwd n r hr
    obtain ⟨r2, e2, -⟩ := mv hE m r' (e m (Int.le_refl m))
    exact ⟨m, r2, e2⟩


/-! ## Typing and truth in environments of equivalent values -/

/-- Variables that have equivalent values in two lists of bindings, or none in both. -/
def VarsEV (vars vars' : List Binding) : Prop := ∀ x, equiv_lookup x vars x vars' = true

theorem varsEV_refl (vars : List Binding) : VarsEV vars vars := fun x =>
  Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v

theorem has_type_varsEV (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : VarsEV vars vars') {v w : Value} (hv : equiv_value v w = true) (Q : Program) (t : Ty) :
    O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env tys vars') w t := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil t
  exact hT.respecting _ _ (.inr (.step (.has_type hv ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd h⟩)))

theorem holds_varsEV (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : VarsEV vars vars') (Q : Program) (p : Expr) :
    O.holds Q (.Env tys vars) p = O.holds Q (.Env tys vars') p := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil p
  exact hT.respecting _ _ (.inr (.step (.holds ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd h⟩)))

theorem varsEV_cons {vars vars' : List Binding} (h : VarsEV vars vars') (x : Id) {v w : Value}
    (hv : equiv_value v w = true) : VarsEV (.Binding x v :: vars) (.Binding x w :: vars') := by
  intro z
  rw [Inox.Equivalent.lookup_eq]
  have := h z
  rw [Inox.Equivalent.lookup_eq] at this
  by_cases e : z = x
  · subst e
    simpa [lookup_var, Inox.Equivalent.lk] using hv
  · simpa [lookup_var, e] using this


/-! ## Types whose refinements encode -/

/-- A type `U` of the input and a type `U'` of the encoded program whose refinements encode, at the
context `Γ` and with their value of the kind `k`, around bases of `Bs`. -/
inductive RefsEnc (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (Bs : Ty → Ty → Kind → Prop)
    (Γ : Id → Option Kind) (k : Kind) (u : Bool) : Ty → Ty → Prop where
  | base {T T' : Ty} (h : Bs T T' k) : RefsEnc N S Te Bs Γ k u T T'
  | ref {y : Id} {T T' : Ty} {q q' : Expr} (h : RefsEnc N S Te Bs Γ k u T T')
      (hq : Encodes N S Te true (fun z => if z = y then some k else Γ z) q q' .bool u) :
      RefsEnc N S Te Bs Γ k u (.RefinementType y T q) (.RefinementType y T' q')

theorem lookup_bind_rel {Γ : Id → Option Kind} {vars vars' : List Binding} {y : Id} {k : Kind}
    {v v' : Value}
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v') (hr : Rel O P N R E T0 S k v v') :
    ∀ z kz, (fun z => if z = y then some k else Γ z) z = some kz → ∃ w w',
      lookup_var (.Binding y v :: vars) z = .Ok w ∧ lookup_var (.Binding y v' :: vars') z = .Ok w' ∧
        Rel O P N R E T0 S kz w w' := fun z kz hz => by
  by_cases e : z = y
  · subst e
    simp only [ite_true, Option.some.injEq] at hz
    subst hz
    exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hr⟩
  · simp only [e, ite_false] at hz
    obtain ⟨w, w', h1, h2, h3⟩ := hΓ z kz hz
    exact ⟨w, w', by simp [lookup_var, e, h1], by simp [lookup_var, e, h2], h3⟩

/-- **A value of the encoded type has one of the input's type that relates to an equivalent one**,
where the bases do, in environments that relate. -/
theorem refsEnc_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {Bs : Ty → Ty → Kind → Prop} {Γ : Id → Option Kind} {k : Kind} {u : Bool}
    {tys tys' : List TypeBinding} {vars vars' : List Binding} (hT : TysAt O N S.quant Te T0 tys tys')
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    (hBk : ∀ T T', Bs T T' k → ∀ v', O.has_type P (.Env tys' vars') v' T' = true →
      ∃ v w', O.has_type Ps (.Env tys vars) v T = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true) :
    ∀ {U U'}, RefsEnc N S Te Bs Γ k u U U' → ∀ v', O.has_type P (.Env tys' vars') v' U' = true →
      ∃ v w', O.has_type Ps (.Env tys vars) v U = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true
  | _, _, .base h, v', hv => hBk _ _ h v' hv
  | _, _, .ref (y := y) (q := q) (q' := q') h hq, v', hv => by
    have hO := hB.sound
    rw [has_type_ref_iff hO hTW] at hv
    obtain ⟨v, w', h1, hr, he⟩ := refsEnc_back hB hSo hF ht hTW hT hΓ hBk h v' hv.1
    refine ⟨v, w', (has_type_ref_iff hO hTW).2 ⟨h1, ?_⟩, hr, he⟩
    have h2 : O.holds P (.Env tys' (.Binding y w' :: vars')) q' = true := by
      rw [holds_varsEV hTW (varsEV_cons (varsEV_refl vars') y he)]
      simpa [env_bind] using hv.2
    have := (holds_enc_iff hB hSo hF ht hTW hq (env := .Env tys (.Binding y v :: vars))
      (env' := .Env tys' (.Binding y w' :: vars')) (by simpa [env_types] using hT)
      (by simpa [env_vars] using lookup_bind_rel hΓ hr)).2 h2
    simpa [env_bind] using this

/-- **A value that relates to one of the input's type is of the encoded type**, where this holds of
the bases, in environments that relate. -/
theorem refsEnc_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {Bs : Ty → Ty → Kind → Prop} {Γ : Id → Option Kind} {k : Kind} {u : Bool}
    {tys tys' : List TypeBinding} {vars vars' : List Binding} (hT : TysAt O N S.quant Te T0 tys tys')
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v') {v v' : Value}
    (hr : Rel O P N R E T0 S k v v') {Q : Ty → Prop} (hQ : ∀ y T q, Q (.RefinementType y T q) → Q T)
    (hBp : ∀ T T', Bs T T' k → Q T' → O.has_type Ps (.Env tys vars) v T = true →
      O.has_type P (.Env tys' vars') v' T' = true) :
    ∀ {U U'}, RefsEnc N S Te Bs Γ k u U U' → Q U' → O.has_type Ps (.Env tys vars) v U = true →
      O.has_type P (.Env tys' vars') v' U' = true
  | _, _, .base h, hq, hv => hBp _ _ h hq hv
  | _, _, .ref (y := y) (q := q) (q' := q') h hq, hq', hv => by
    have hO := hB.sound
    rw [has_type_ref_iff hO hTW] at hv
    refine (has_type_ref_iff hO hTW).2 ⟨refsEnc_pair hB hSo hF ht hTW hT hΓ hr hQ hBp h (hQ _ _ _ hq') hv.1, ?_⟩
    have := (holds_enc_iff hB hSo hF ht hTW hq (env := .Env tys (.Binding y v :: vars))
      (env' := .Env tys' (.Binding y v' :: vars')) (by simpa [env_types] using hT)
      (by simpa [env_vars] using lookup_bind_rel hΓ hr)).1 (by simpa [env_bind] using hv.2)
    simpa [env_bind] using this


theorem paramsTyped_varsEV (hT : O.Answered) {Q : Program} {tys : List TypeBinding} :
    ∀ {vars vars' : List Binding} {vs : List Value} {ps : List Param}, VarsEV vars vars' →
      Inox.Lowered.ParamsTyped O Q (.Env tys vars) vs ps → Inox.Lowered.ParamsTyped O Q (.Env tys vars') vs ps
  | _, _, [], [], _, _ => trivial
  | vars, vars', v :: vs, .Param x t :: ps, h, hp => by
    simp only [Inox.Lowered.ParamsTyped, env_bind] at hp ⊢
    refine ⟨?_, paramsTyped_varsEV hT (varsEV_cons h x (Inox.Equivalent.eqv_refl v)) hp.2⟩
    rw [← has_type_varsEV hT h (Inox.Equivalent.eqv_refl v)]
    exact hp.1
  | _, _, [], _ :: _, _, hp | _, _, _ :: _, [], _, hp => by simp [Inox.Lowered.ParamsTyped] at hp

/-- Parameters `ps` of the input and `ps'` of the encoded program of types of `RefsEnc` at the kinds
`ks`, each in the context of the ones before it. -/
inductive ParamsEnc (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (Bs : Ty → Ty → Kind → Prop) (u : Bool) :
    (Id → Option Kind) → List Param → List Param → List Kind → Prop where
  | nil {Γ : Id → Option Kind} : ParamsEnc N S Te Bs u Γ [] [] []
  | cons {Γ : Id → Option Kind} {x : Id} {t t' : Ty} {ps ps' : List Param} {k : Kind} {ks : List Kind}
      (h : RefsEnc N S Te Bs Γ k u t t')
      (hr : ParamsEnc N S Te Bs u (fun z => if z = x then some k else Γ z) ps ps' ks) :
      ParamsEnc N S Te Bs u Γ (.Param x t :: ps) (.Param x t' :: ps') (k :: ks)

/-- **Arguments of the encoded parameters are equivalent to some that relate to arguments of the
parameters of the input**, where the bases have values that relate so, in environments that relate. -/
theorem paramsEnc_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {Bs : Ty → Ty → Kind → Prop} {u : Bool}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (hBk : ∀ T T' k vars vars', Bs T T' k → ∀ v', O.has_type P (.Env tys' vars') v' T' = true →
      ∃ v w', O.has_type Ps (.Env tys vars) v T = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true) :
    ∀ {Γ : Id → Option Kind} {ps ps' : List Param} {ks : List Kind}, ParamsEnc N S Te Bs u Γ ps ps' ks →
      ∀ {vars vars' : List Binding}, (∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
        lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ vs', Inox.Lowered.ParamsTyped O P (.Env tys' vars') vs' ps' →
        ∃ vs ws', Inox.Lowered.ParamsTyped O Ps (.Env tys vars) vs ps ∧
          Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧ equiv_values ws' vs' = true
  | _, _, _, _, .nil, _, _, _, [], _ => ⟨[], [], trivial, .tupleNil, by simp⟩
  | _, _, _, _, .nil, _, _, _, _ :: _, hp => by simp [Inox.Lowered.ParamsTyped] at hp
  | _, _, _, _, .cons (x := x) h hr, _, _, _, [], hp => by simp [Inox.Lowered.ParamsTyped] at hp
  | _, _, _, _, .cons (x := x) h hr, vars, vars', hΓ, v' :: vs', hp => by
    simp only [Inox.Lowered.ParamsTyped, env_bind] at hp
    obtain ⟨v, w', h1, hrel, he⟩ := refsEnc_back hB hSo hF ht hTW hT hΓ
      (fun T T' hb => hBk T T' _ vars vars' hb) h v' hp.1
    have hp2 := paramsTyped_varsEV hTW (varsEV_cons (varsEV_refl vars') x (Inox.Equivalent.eqv_symm he)) hp.2
    obtain ⟨vs, ws', h2, hrs, hes⟩ := paramsEnc_back hB hSo hF ht hTW hT hBk hr
      (lookup_bind_rel hΓ hrel) vs' hp2
    refine ⟨v :: vs, w' :: ws', ?_, .tupleCons hrel hrs, by simp [he, hes]⟩
    simp only [Inox.Lowered.ParamsTyped, env_bind]
    exact ⟨h1, h2⟩


/-- The encoding of a body with the checks of the refinements of its result is that of the body, where
the refinements of the result types encode. -/
theorem postBody_encs {Bs : Ty → Ty → Kind → Prop} {Te Te' : Nat → Ty → Prop} {Γ0 : Id → Option Kind}
    {k0 : Kind} {u0 : Bool} (hnr : ∀ T T' k, Bs T T' k → ∀ b, postBody T b = b ∧ postBody T' b = b)
    {cl : Bool} {Γ : Id → Option Kind} {b b' : Expr} {k : Kind} {u : Bool} :
    ∀ {U U'}, RefsEnc N S Te Bs Γ0 k0 u0 U U' →
      Encodes N S Te' cl Γ (postBody U b) (postBody U' b') k u → Encodes N S Te' cl Γ b b' k u
  | _, _, .base h, he => by rw [(hnr _ _ _ h b).1, (hnr _ _ _ h b').2] at he; exact he
  | _, _, .ref h _, he => by
    simp only [postBody] at he
    cases he with
    | let_ _ ha hb =>
      split at hb <;> split at hb
      all_goals first
        | (cases hb with
            | propAssume _ _ _ hv =>
              cases hv with
              | var _ _ hx =>
                simp only [ite_true, Option.some.injEq] at hx
                subst hx
                exact postBody_encs hnr h ha
              | primOp hp _ _ => cases hp
            | primOp hp _ _ => cases hp)
        | (cases hb with
            | assume _ hv =>
              cases hv with
              | var _ _ hx =>
                simp only [ite_true, Option.some.injEq] at hx
                subst hx
                exact postBody_encs hnr h ha
              | primOp hp _ _ => cases hp
            | primOp hp _ _ => cases hp)
        | (cases hb with
            | primOp hp _ _ => cases hp)
    | primOp hp _ _ => cases hp


theorem bind_varsEV : ∀ {ids : List Id} {ws vs : List Value} {bs bs' : List Binding},
    equiv_values ws vs = true → bind_all ids ws = .Ok bs → bind_all ids vs = .Ok bs' → VarsEV bs bs'
  | [], [], [], _, _, _, h1, h2 => by
    simp only [bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact varsEV_refl []
  | x :: ids, w :: ws, v :: vs, bs, bs', he, h1, h2 => by
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at he
    simp only [bind_all] at h1 h2
    cases e1 : bind_all ids ws with
    | Ok cs =>
      cases e2 : bind_all ids vs with
      | Ok ds =>
        rw [e1] at h1
        rw [e2] at h2
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact varsEV_cons (bind_varsEV he.2 e1 e2) x he.1
      | Stuck => rw [e2] at h2; cases h2
      | OutOfFuel => rw [e2] at h2; cases h2
    | Stuck => rw [e1] at h1; cases h1
    | OutOfFuel => rw [e1] at h1; cases h1
  | [], _ :: _, _, _, _, _, h1, _ | [], [], _ :: _, _, _, he, _, _ => by
    first | simp [bind_all] at h1 | simp at he
  | _ :: _, [], _, _, _, _, h1, _ | _ :: _, _ :: _, [], _, _, he, _, _ => by
    first | simp [bind_all] at h1 | simp at he

/-- **The contract of a function of the encoded program without type parameters whose parameters and
result encode those of a function of the input** (`ParamsEnc`, `RefsEnc`): it holds where that of the
input does, where the bases of the types of the parameters have values of the input that relate to
equivalent ones of their values (`hBk`), and those of the result have values that relate to values of
theirs that are equivalent to results of the encoded function, of which `A` holds (`hAd`, `hBp`). -/
theorem contract_enc_core (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hR : O.Respects)
    (hTW : O.Answered) {c c' : Contract} {ks : List Kind} {k : Kind} {u0 u1 : Bool}
    (hc0 : c.tparams = []) (hc0' : c'.tparams = []) (hfun : S.funs c.f [] = some (ks, k))
    (htf : S.total c.f [] = true) (hfl : S.flatFns = false) (hcmp : S.cmpArgs ks = false)
    (hlS : FunIn c.f [] (param_ids c.ps) (postBody c.U c.body) Ps)
    (hlP : FunIn c.f [] (param_ids c.ps) (postBody c'.U c'.body) P)
    (hids : param_ids c'.ps = param_ids c.ps) (hnb : noBagPs N c.ps = true)
    {Te0 : Nat → Ty → Prop} (hTe0 : ∀ i T, ¬ Te0 i T) {Bs Bu : Ty → Ty → Kind → Prop}
    (hnr : ∀ T T' k, Bu T T' k → ∀ b, postBody T b = b ∧ postBody T' b = b)
    (hpe : ParamsEnc N S Te0 Bs u0 (fun _ => none) c.ps c'.ps ks)
    (hue : RefsEnc N S Te0 Bu (fun x => ((param_ids c.ps).zip ks).lookup x) k u1 c.U c'.U)
    (hBk : ∀ T T' k vars vars', Bs T T' k → ∀ v', O.has_type P (.Env [] vars') v' T' = true →
      ∃ v w', O.has_type Ps (.Env [] vars) v T = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true)
    {A : Ty → Value → Prop} (hA : ∀ y T q w, A (.RefinementType y T q) w → A T w)
    (hAd : ∀ vs' n r', Inox.Lowered.ParamsTyped O P (.Env [] []) vs' c'.ps →
      apply O P true n (.ClosureV (encParams N c.ps) c'.body (.Env [] [])) vs' = .Ok r' → A c'.U r')
    (hBp : ∀ T T' k vars vars' v v' w, Bu T T' k → Rel O P N R E T0 S k v v' → equiv_value v' w = true →
      A T' w → O.has_type Ps (.Env [] vars) v T = true → O.has_type P (.Env [] vars') v' T' = true)
    {totS totP : Bool} (htot : totP = true → totS = true) (hR0 : ContractAt O Ps totS c []) :
    ContractAt O P totP c' [] := by
  have hO := hB.sound
  obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hfun
  obtain ⟨rfl, rfl, rfl⟩ := funIn_unique hFS hlS
  obtain ⟨-, -, rfl⟩ := funIn_unique hFP hlP
  rw [htf] at hEnc
  have hbody := postBody_encs hnr hue hEnc
  have hTf0 := hTf [] [] (by rw [hO.resolve_all]; exact .nil)
  have hT : TysAt O N S.quant Tf T0 [] [] :=
    .of hO (fun i T h => by simpa [bind_types] using hTf0.1 i T h)
      (fun i T h hq => by simpa [bind_types] using hTf0.2 i T h hq) (TysRel.nil N)
  have hT0 : TysAt O N S.quant Te0 T0 [] [] :=
    .of hO (fun i T h => (hTe0 i T h).elim) (fun i T h => (hTe0 i T h).elim) (TysRel.nil N)
  have hf : Rel O P N R E T0 S (.fn ks k) (.ClosureV c.ps c.body (.Env [] []))
      (.ClosureV (encParams N c.ps) c'.body (.Env [] [])) :=
    .closure (by simp [hfl]) (fun _ => rfl) [] (param_ids_encParams N c.ps).symm hT (by simpa using hbody)
      .tupleNil rfl rfl rfl hnb (by simp [hcmp])
  have hbe : ∀ vs, bind_all (param_ids (encParams N c.ps)) vs = bind_all (param_ids c'.ps) vs := by
    intro vs; rw [param_ids_encParams, hids]
  have main := contract_of_relE (tot := totP = true) hB hSo hF ht hR hTW hf
    (PT := fun vs => Inox.Lowered.ParamsTyped O Ps (.Env [] []) vs c.ps)
    (PT' := fun vs => Inox.Lowered.ParamsTyped O P (.Env [] []) vs c'.ps)
    (T := fun vs r => ∀ bs, bind_all (param_ids c.ps) vs = .Ok bs →
      O.has_type Ps (.Env [] bs) r c.U = true)
    (T' := fun vs r => ∀ bs, bind_all (param_ids c.ps) vs = .Ok bs →
      O.has_type P (.Env [] bs) r c'.U = true)
    (fun vs' h => paramsEnc_back hB hSo hF ht hTW hT0 hBk hpe (vars := []) (vars' := [])
      (fun _ _ h => by cases h) vs' h)
    (fun vs h => by
      simp only [hc0, ContractAt, bind_types] at hR0
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids c.ps) vs (paramsTyped_len h)
      refine ⟨fun n r hr bs' hbs' => ?_, fun htp => ?_⟩
      · obtain ⟨bs'', hbs'', e⟩ := apply_closure_ok hr
        rw [hbs'] at hbs''
        cases hbs''
        exact (hR0 vs bs' h hbs').1 _ _ e
      · obtain ⟨n, r, e⟩ := (hR0 vs bs h hbs).2 (htot htp)
        have e' := (Inox.Bridge.eval_mono_all hO (show n ≤ max n 0 by omega) c.body _).ok e
        exact ⟨max n 0 + 1, r, by rw [apply_closure_eq hbs _ (by omega)]; exact e'⟩)
    (fun vs ws' vs' r r' hp hp' hRv hE hrE hT1 ⟨n, hap⟩ bs' hbs' => by
      obtain ⟨r'', hrr, hEr⟩ := hrE
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids c.ps) vs (paramsTyped_len hp)
      obtain ⟨bs'', hbs'', hl⟩ := rel_bind hRv hbs
      have := refsEnc_pair hB hSo hF ht hTW hT0 (vars := bs) (vars' := bs'') hl hrr
        (Q := fun T => A T r') (fun y T q h => hA y T q r' h)
        (fun T T' hb hq hv => hBp T T' _ bs bs'' r r'' r' hb hrr hEr hq hv) hue (hAd vs' n r' hp' hap)
        (hT1 bs hbs)
      rw [has_type_varsEV hTW (bind_varsEV hE hbs'' hbs') hEr] at this
      exact this)
  intro vs bs hvs hbs
  simp only [hc0', bind_types] at hvs ⊢
  have m := main vs hvs
  have hbs1 : bind_all (param_ids (encParams N c.ps)) vs = .Ok bs := by rw [hbe]; exact hbs
  have hbs2 : bind_all (param_ids c.ps) vs = .Ok bs := by rw [← hids]; exact hbs
  refine ⟨fun n r hr => ?_, fun htp => ?_⟩
  · have e := (Inox.Bridge.eval_mono_all hO (show n ≤ max n 0 by omega) c'.body _).ok hr
    exact m.1 (max n 0 + 1) r (by rw [apply_closure_eq hbs1 _ (by omega)]; exact e) bs hbs2
  · obtain ⟨n, r, hr⟩ := m.2 htp
    obtain ⟨bs', hbs', e⟩ := apply_closure_ok hr
    rw [hbs1] at hbs'
    cases hbs'
    exact ⟨n - 1, r, e⟩

/-- `contract_enc_core` where the bases of the types of the result have values that relate to values of
theirs (`hBp`). -/
theorem contract_enc_bags (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hR : O.Respects)
    (hTW : O.Answered) {c c' : Contract} {ks : List Kind} {k : Kind} {u0 u1 : Bool}
    (hc0 : c.tparams = []) (hc0' : c'.tparams = []) (hfun : S.funs c.f [] = some (ks, k))
    (htf : S.total c.f [] = true) (hfl : S.flatFns = false) (hcmp : S.cmpArgs ks = false)
    (hlS : FunIn c.f [] (param_ids c.ps) (postBody c.U c.body) Ps)
    (hlP : FunIn c.f [] (param_ids c.ps) (postBody c'.U c'.body) P)
    (hids : param_ids c'.ps = param_ids c.ps) (hnb : noBagPs N c.ps = true)
    {Te0 : Nat → Ty → Prop} (hTe0 : ∀ i T, ¬ Te0 i T) {Bs Bu : Ty → Ty → Kind → Prop}
    (hnr : ∀ T T' k, Bu T T' k → ∀ b, postBody T b = b ∧ postBody T' b = b)
    (hpe : ParamsEnc N S Te0 Bs u0 (fun _ => none) c.ps c'.ps ks)
    (hue : RefsEnc N S Te0 Bu (fun x => ((param_ids c.ps).zip ks).lookup x) k u1 c.U c'.U)
    (hBk : ∀ T T' k vars vars', Bs T T' k → ∀ v', O.has_type P (.Env [] vars') v' T' = true →
      ∃ v w', O.has_type Ps (.Env [] vars) v T = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true)
    (hBp : ∀ T T' k vars vars' v v', Bu T T' k → Rel O P N R E T0 S k v v' →
      O.has_type Ps (.Env [] vars) v T = true → O.has_type P (.Env [] vars') v' T' = true)
    {totS totP : Bool} (htot : totP = true → totS = true) (hR0 : ContractAt O Ps totS c []) :
    ContractAt O P totP c' [] :=
  contract_enc_core hB hSo hF ht hR hTW hc0 hc0' hfun htf hfl hcmp hlS hlP hids hnb hTe0 hnr hpe hue hBk
    (A := fun _ _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun T T' k vars vars' v v' _ hb hr _ _ hv => hBp T T' k vars vars' v v' hb hr hv) htot hR0


/-! ## Bases of types of compared arguments and of pure types -/

/-- The bases of the types of parameters: types of compared arguments (`ArgTy`) without refinements,
and their encodings. -/
def ArgBase (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (T T' : Ty) (k : Kind) : Prop :=
  ArgTy S N Te T k ∧ erase T = T ∧ T' = encTy N T

/-- The bases of the types of results: pure types other than refinements, the same in both
programs. -/
def PureBase (S : Sig) (T T' : Ty) (k : Kind) : Prop :=
  PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T ∧ k = pureKind S.paramKind T ∧ T' = T ∧
    isRefTy T = false

theorem argBase_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) {Te : Nat → Ty → Prop} (hTe : TysAt O N S.quant Te T0 [] []) :
    ∀ T T' k vars vars', ArgBase S N Te T T' k → ∀ v', O.has_type P (.Env [] vars') v' T' = true →
      ∃ v w', O.has_type Ps (.Env [] vars) v T = true ∧ Rel O P N R E T0 S k v w' ∧
        equiv_value w' v' = true := by
  rintro T T' k vars vars' ⟨h, he, rfl⟩ v' hv
  have hO := hB.sound
  have a := arg_alike hB hSo hF.2.2.2 hTe h
  rw [Inox.Bridge.resolve_empty hO, Inox.Bridge.resolve_empty hO, he, erase_enc, he] at a
  obtain ⟨v, h1, hr⟩ := a.back vars vars' v' hv
  exact ⟨v, v', h1, hr, Inox.Equivalent.eqv_refl v'⟩

theorem pureBase_pair (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) :
    ∀ T T' k vars vars' v v', PureBase S T T' k → Rel O P N R E T0 S k v v' →
      O.has_type Ps (.Env [] vars) v T = true → O.has_type P (.Env [] vars') v' T' = true := by
  rintro T T' k vars vars' v v' ⟨hp, rfl, rfl, -⟩ hr hv
  have hO := hB.sound
  have hC := hF.2.2.2
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  have e := has_type_same hO hB.sortsS hB.sortsP hSo.1 pS pP
    (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
    (Nat.le_refl _) 0 (tenv := []) (tenv' := []) vars vars' hp (by simp [Cond])
  rw [has_type_ev hB.typing (rel_pure_eq hO hSo hB.sortsS pS (sizeOf v) v (Nat.le_refl _) 0 vars hp (by simp [Cond]) hv v' hr), ← e]
  exact hv

theorem pureBase_post {S : Sig} : ∀ T T' k, PureBase S T T' k → ∀ b, postBody T b = b ∧ postBody T' b = b := by
  rintro T T' k ⟨-, -, rfl, hr⟩ b
  cases T' <;> first | exact ⟨rfl, rfl⟩ | simp [isRefTy] at hr


/-! ## The soundness of the checks -/

theorem refsEncCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er)
    {bc : Ty → Ty → Kind → Bool} {Bs : Ty → Ty → Kind → Prop} (hbc : ∀ T T' k, bc T T' k = true → Bs T T' k)
    {Γ : List (Id × Kind)} {k : Kind} :
    ∀ (n : Nat) (T T' : Ty), sizeOf T < n → refsEncCheck C bc Γ k T T' = true →
      RefsEnc C.names (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf []) Bs (fun x => Γ.lookup x) k false T T'
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, T, T', hn, h => by
    rw [refsEncCheck.eq_def] at h
    split at h
    · next y A q y' A' q' =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, h1⟩, h2⟩ | h
      · refine .ref (refsEncCheck_sound hX hbc n A A' (by simp at hn; omega) h1) ?_
        have := (encodesCheck_sound h2).move hX
        rwa [lookup_cons_fun] at this
      · exact .base (hbc _ _ _ h)
    · exact .base (hbc _ _ _ h)

theorem argBaseCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er) :
    ∀ T T' k, argBaseCheck C T T' k = true → ArgBase (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) C.names (TeOf C.elems) T T' k := by
  intro T T' k h
  simp only [argBaseCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨(argTyCheck_sound _ (Nat.lt_succ_self _) h1).move hX, tyEq_eq h2, tyEq_eq h3⟩

theorem pureBaseCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)}
    {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool} :
    ∀ T T' k, pureBaseCheck C T T' k = true → PureBase (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) T T' k := by
  intro T T' k h
  simp only [pureBaseCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨pureCheck_sound h1, kindEq_eq h2, tyEq_eq h3, h4⟩

theorem paramsEncCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot fe un lt et ky er) :
    ∀ (Γ : List (Id × Kind)) ps ps' ks, paramsEncCheck C Γ ps ps' ks = true →
      ParamsEnc C.names (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) (TeOf []) (ArgBase (C.sig.sig.withElems ek fa ta qt fu fl tot fe un lt et ky er) C.names (TeOf C.elems)) false
        (fun x => Γ.lookup x) ps ps' ks
  | _, [], [], [], _ => .nil
  | Γ, .Param x t :: ps, .Param x' t' :: ps', k :: ks, h => by
    simp only [paramsEncCheck, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    refine .cons (refsEncCheck_sound hX (argBaseCheck_sound hX) _ t t' (Nat.lt_succ_self _) h1) ?_
    have := paramsEncCheck_sound hX ((x, k) :: Γ) ps ps' ks h2
    rwa [lookup_cons_fun] at this
  | _, [], [], _ :: _, h | _, [], _ :: _, _, h | _, _ :: _, [], _, h
  | _, .Param _ _ :: _, .Param _ _ :: _, [], h => by simp [paramsEncCheck] at h

end

end Inox.BagInput
