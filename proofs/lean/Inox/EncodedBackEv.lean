/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The converse of `encodes_both`, with some fuel

`encodes_back` shows that where the encoded term evaluates at some fuel, the term of the input
evaluates at the same fuel, which needs the equality of the input to have its result with any
fuel: it doesn't where sorts have equalities (quotients), which call functions. This module shows
the same with some fuel: where the encoded term evaluates, or has a truth, at some fuel, the term
of the input does at some fuel (`encodes_back_ev`). It compares values with `rel_value_eq_ev`,
by which the input has the equality of the encoded program from some fuel on, and computes the
operations of bags with the `Ends` lemmas of `Inox.Bags`.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section BackEv
variable {w : Bool} {A A' A2 : Asm} {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A term that evaluates at some fuel has the same value with more. -/
theorem evm (hO : O.Sound) {A : Asm} {Q : Program} {m m' : Int} {env : Env} {e : Expr} {v : Value}
    (h : fevalA A noGraph O Q m env e = .Ok v) (hm : m ≤ m') :
    fevalA A noGraph O Q m' env e = .Ok v :=
  (Inox.FMono.feval_mono_all hO hm e env).ok h

/-- A proposition that has a truth at some fuel has the same with more. -/
theorem trm (hO : O.Sound) {A : Asm} {Q : Program} {m m' : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruthA A noGraph O Q m env e = .Ok r) (hm : m ≤ m') :
    ftruthA A noGraph O Q m' env e = .Ok r :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hm e env).ok h

/-- `construct_back` with some fuel: where the encoded program constructs a value, the program of
the input constructs one from some fuel on, given that where an encoded term evaluates at less
fuel, the term of the input does at some fuel (`hlt`). -/
theorem construct_back_ev {w : Bool} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S) (hle : A'.Le A2) {n : Nat}
    (hlt : ∀ m < n, ∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
      {u : Bool}, Encodes N S Te cl Γ e e' k u → Conv S w u cl → ∀ (env env' : Env),
        TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ fuel : Int, fuel ≤ m → ∀ v', fevalA A' noGraph O P fuel env' e' = .Ok v' →
          ∃ m' v, fevalA A noGraph O Ps m' env e = .Ok v)
    {Te : Nat → Ty → Prop} {cl u : Bool} (hu : Conv S w u cl) {c s : Id} {fs : List (Id × Kind)}
    {F F' : Id → Option Id} (hc : CtorIn S.invs c s fs Ps F) (hc' : CtorIn S.invs c s fs P F')
    {tps : List Ty} {k : Kind}
    (hi : ∀ g, S.invs s = some g → InvCall S Te cl u g tps k) (hnb : noBags N tps = true) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env')) {vs vs' : List Value}
    (hR : Rel O P N R E T0 S k (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)
      (.ADTV c (erase_all (O.resolve_all (env_types env') (encTys N tps))) vs')) {fuel : Int} (hfn : fuel ≤ n)
    {v' : Value} (hv : fconstructA A' noGraph O P fuel env' c (encTys N tps) vs' = .Ok v') :
    ∃ m, ∀ m', m ≤ m' → ∃ v, fconstructA A noGraph O Ps m' env c tps vs = .Ok v := by
  cases hI : S.invs s with
  | none =>
    exact ⟨0, fun _ _ => ⟨_, (construct_iff hc).2 ⟨rfl, fun g hg => by rw [hI] at hg; cases hg⟩⟩⟩
  | some g =>
  obtain ⟨r', hr, hrt⟩ := ((construct_iff hc').1 hv).2 g hI
  obtain ⟨tps0, hat, Tf, tparams, params, body, body', kb, clb, ub, hkb, hFS, hFP, hEnc, hub, hcl, hTb⟩ :=
    inv_body hB hF (hi g hI) hnb hT
  obtain ⟨r0', hr0, hev0⟩ := (hat.callsEnc hB A' fuel _ _).1.ok hr
  replace hrt := inv_shape_ev hev0 (hrt.imp_right fun ⟨t, e, h, _⟩ => ⟨t, e, h⟩)
  obtain ⟨hpos, bs', hbs', hbody⟩ := call_inv hFP hr0
  obtain ⟨bs, hbs, hl⟩ := rel_bind_back (.tupleCons hR .tupleNil) hbs'
  have hu' : Conv S w ub clb := ⟨hu.1.imp hub hcl, fun h => hcl (hu.2 h)⟩
  obtain ⟨m0, r, er⟩ := hlt (fuel - 1).toNat (by omega) hEnc hu' (Env.Env _ bs) (Env.Env _ bs') hTb hl
    (fuel - 1) (Int.self_le_toNat _) r0' hbody
  have hRr := fwd_rel hB hSo hF hA hle hEnc hu' (env := Env.Env _ bs) (env' := Env.Env _ bs') hTb hl er hbody
  refine ⟨max m0 0 + 1, fun m' hm' => ⟨_, (construct_iff hc).2 ⟨rfl, fun g' hg' => ?_⟩⟩⟩
  rw [hI] at hg'
  cases hg'
  obtain ⟨r1, e1, hev⟩ := (hat.calls hB A (.inl rfl) m' _ _).2.ok
    (by rw [call_fun hFS (by omega) _ _ hbs]; exact evm hB.sound er (by omega))
  refine ⟨r1, e1, ?_⟩
  subst hkb
  rcases hrt with rfl | ⟨_, _, rfl⟩ <;> cases hRr
  exact .inl (ev_scalar hev rfl)

/-- `operand_back` with some fuel. -/
theorem operand_back_ev (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2) {Te : Nat → Ty → Prop} {cl : Bool}
    {Γ : Id → Option Kind} {a a' : Expr} {ka : Kind} {u : Bool}
    (hE : Encodes N S Te cl Γ a a' ka u) (hw : w = false) (hu : Conv S w u cl)
    (hka : TruthKind ka a u cl) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel : Int}
    (h1 : ∀ v', fevalA A' noGraph O P fuel env' a' = .Ok v' →
      ∃ m v, fevalA A noGraph O Ps m env a = .Ok v)
    (h2 : Inox.FMono.propForm a = true → ∀ r, ftruthA A' noGraph O P fuel env' a' = .Ok r →
      ∃ m r', ftruthA A noGraph O Ps m env a = .Ok r')
    {r : Bool} (hr : ftruthA A' noGraph O P fuel env' a' = .Ok r) :
    ∃ m, ftruthA A noGraph O Ps m env a = .Ok r := by
  have hka := hka.strict hu.1
  by_cases hf : Inox.FMono.propForm a = true
  · obtain ⟨m, r', h⟩ := h2 hf r hr
    cases fwd_truth hB hSo hF hA hle hE hw hu hka hT hΓ h hr
    exact ⟨m, h⟩
  · have hf' : Inox.FMono.propForm a = false := by simpa using hf
    rcases hka with rfl | hka
    · have hr0 := hr
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rw [encodes_propForm hE]; exact hf')] at hr
      cases hv' : fevalA A' noGraph O P fuel env' a' with
      | Ok v' =>
        obtain ⟨m, v, ev⟩ := h1 v' hv'
        cases fwd_rel hB hSo hF hA hle hE hu hT hΓ ev hv'
        rw [Inox.FMono.ftruth_of_bool hv'] at hr0
        cases hr0
        exact ⟨m, Inox.FMono.ftruth_of_bool ev⟩
      | Stuck => rw [hv'] at hr; cases hr
      | OutOfFuel => rw [hv'] at hr; cases hr
    · exact absurd hka hf

/-- The converse of `encodes_both` with some fuel, for the encodings without operations of bags:
where the encoded term evaluates, or has a truth, at some fuel, the term of the input does at
some fuel, given that where an encoded quantifier has a truth, the quantifier of the input has
one (`hA'`). Unlike `encodes_back`, it holds where sorts have equalities. -/
theorem encodes_back_ev (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd w A A2 O Ps P N R E T0 S)
    (hle : A'.Le A2)
    (hA' : AsmBack w A A' O P N R E T0 S) :
    ∀ (n : Nat) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te cl Γ e e' k u → Conv S w u cl →
      (∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          fevalA A' noGraph O P fuel env' e' = .Ok v' →
          ∃ m v, fevalA A noGraph O Ps m env e = .Ok v) ∧
      (w = false ∧ u = true → Inox.FMono.propForm e = true → ∀ (env env' : Env),
        TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (r : Bool), ftruthA A' noGraph O P fuel env' e' = .Ok r →
          ∃ m r', ftruthA A noGraph O Ps m env e = .Ok r') := by
  have hO := hB.sound
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Te cl Γ e e' k u h
  induction h with
  | var x k hx =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w, w', h1, h2, hR⟩ := hΓ x k hx
    exact ⟨0, w, by simp only [fevalA, h1]⟩
  | int n =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, .IntV n, by simp only [fevalA]⟩
  | bool b =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, .BoolV b, by simp only [fevalA]⟩
  | plus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | minus ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | lt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | gt ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | le ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | ge ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | times ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | idiv ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | irem ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | imod ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | uminus ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨ma, _, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | not ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      exact ⟨ma, _, by simp only [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | andNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, _, by simp only [fevalA]; rw [feval_andA]⟩
  | andCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_andA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨mr, w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mr ≤ M := ⟨max ma mr, by omega, by omega⟩
        have ew := evm hO ew h2
        refine ⟨M, w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_andA]
        simp only [bool_of_eval (evm hO ea h1), dite_true, ew]
      | false =>
        exact ⟨ma, _, by simp only [fevalA]; rw [feval_andA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | orNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, _, by simp only [fevalA]; rw [feval_orA]⟩
  | orCons ha hr iha ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    rw [feval_orA] at hv'
    split at hv'
    · next b hb =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok hb)
      cases b with
      | false =>
        simp at hv'
        obtain ⟨mr, w, ew⟩ := (ihr hu).1 env env' hT hΓ fuel hfn v' (by simp only [fevalA]; exact hv')
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mr ≤ M := ⟨max ma mr, by omega, by omega⟩
        have ew := evm hO ew h2
        refine ⟨M, w, ?_⟩
        simp only [fevalA] at ew ⊢
        rw [feval_orA]
        simp [bool_of_eval (evm hO ea h1), ew]
      | true =>
        exact ⟨ma, _, by simp only [fevalA]; rw [feval_orA]; simp [bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | implies ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next a ha' =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok ha')
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (eval_bool_ok ha')
      cases a with
      | true =>
        simp only [dite_true] at hv'
        split at hv'
        · next b hb' =>
          obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hb')
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eval_bool_ok hb')
          obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
          exact ⟨M, _, by
            simp [fevalA, bool_of_eval (evm hO ea h1), bool_of_eval (evm hO eb h2)]; rfl⟩
        · cases hv'
        · cases hv'
      | false =>
        exact ⟨ma, _, by simp [fevalA, bool_of_eval ea]; rfl⟩
    · cases hv'
    · cases hv'
  | ite hc ha hb ihc iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨mc, vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨mw, w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn v' hv'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mc ≤ M ∧ mw ≤ M := ⟨max mc mw, by omega, by omega⟩
        exact ⟨M, w, by simp [fevalA, bool_of_eval (evm hO ec h1), evm hO ew h2]⟩
      | false =>
        simp at hv'
        obtain ⟨mw, w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mc ≤ M ∧ mw ≤ M := ⟨max mc mw, by omega, by omega⟩
        exact ⟨M, w, by simp [fevalA, bool_of_eval (evm hO ec h1), evm hO ew h2]⟩
    · cases hv'
    · cases hv'
  | let_ x ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨mw, w, ew⟩ := (iha hu).1 env env' hT hΓ fuel hfn w' hw'
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ ew hw'
      obtain ⟨mv, v, ev⟩ := (ihb hu).1 (env_bind env x w) (env_bind env' x w')
        (by cases env; cases env'; exact hT)
        (fun y k hy => by
          by_cases hyx : y = x
          · subst hyx
            simp only [ite_true, Option.some.injEq] at hy
            subst hy
            cases env; cases env'
            exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
              by simp [env_bind, env_vars, lookup_var], hR⟩
          · simp only [hyx, ite_false] at hy
            obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k hy
            cases env; cases env'
            exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
              by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩)
        fuel hfn v' hv'
      obtain ⟨M, h1, h2⟩ : ∃ M : Int, mw ≤ M ∧ mv ≤ M := ⟨max mw mv, by omega, by omega⟩
      exact ⟨M, v, by simp only [fevalA, evm hO ew h1]; exact evm hO ev h2⟩
    · cases hv'
    · cases hv'
  | assume hp hb ihp ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next c hc' =>
      obtain ⟨mc, vc, ec⟩ := (ihp hu).1 env env' hT hΓ fuel hfn _ (eval_bool_ok hc')
      cases fwd_rel hB hSo hF hA hle hp hu hT hΓ ec (eval_bool_ok hc')
      cases c with
      | true =>
        simp only [dite_true] at hv'
        obtain ⟨mw, w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mc ≤ M ∧ mw ≤ M := ⟨max mc mw, by omega, by omega⟩
        exact ⟨M, w, by simp [fevalA, bool_of_eval (evm hO ec h1), evm hO ew h2]⟩
      | false => simp at hv'
    · cases hv'
    · cases hv'
  | empty i hi hbase hA =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, _, by simp only [fevalA, feval_bag_entriesA]; rfl⟩
  | single i hi hbase hA0 n hn hek he ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    exact ⟨me, _, by
      simp only [fevalA, feval_bag_entriesA, feval_intA, ee,
        bag_set_nil (E := E i)]
      rfl⟩
  | singleZero i hi hbase hA0 n hn hek he ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    exact ⟨me, _, by
      simp only [fevalA, feval_bag_entriesA, feval_intA, ee, bag_set, bag_remove,
        dite_eq_right (show ¬ 0 < n by omega)]
      rfl⟩
  | @singleIf cl Γ i T hi e e' m m' m'' k base A0 hbase hA0 hek he hm hm2 ihe ihm ihm2 =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve :=
      ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    obtain ⟨_, h3⟩ := adt_arg h2 _ (.tail _ (.head _))
    simp only [fevalA, feval_boolA] at h3
    split at h3
    · next b hb =>
      split at hb
      · next bv hbv =>
        split at hbv
        · next vm' hm' =>
          obtain ⟨mm, vm, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn _ hm'
          cases fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm' with
          | int mv =>
          obtain ⟨M, h1, h2⟩ : ∃ M : Int, me ≤ M ∧ mm ≤ M := ⟨max me mm, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, feval_bag_entriesA, feval_intA, evm hO ee h1, evm hO em h2,
              bag_set_nil (E := E i)]
            rfl⟩
        · cases hbv
        · cases hbv
      · cases hb
      · cases hb
    · cases h3
    · cases h3
  | @singleLet cl Γ i T hi e e' m m' m'' k base A0 hbase hA0 hek he x hm hm2 ihe ihm ihm2 =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    rw [fevalA] at hv'
    split at hv'
    · next ve' he' =>
      obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
      have hk : Dom (R i) ve :=
        ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
      -- the multiplicity is evaluated where the element is bound, which it doesn't read
      have hTx : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind env' x ve')) := by
        cases env'; exact hT
      have hΓx : ∀ y k, (if y = x then none else Γ y) = some k → ∃ v v',
          lookup_var (env_vars env) y = .Ok v ∧
          lookup_var (env_vars (env_bind env' x ve')) y = .Ok v' ∧
            Rel O P N R E T0 S k v v' := fun y k hy => by
        have hyx : y ≠ x := fun h => by subst h; simp at hy
        obtain ⟨u, u', h1, h2, hRu⟩ := hΓ y k (by simpa [hyx] using hy)
        cases env'
        exact ⟨u, u', h1, by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩
      obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
      obtain ⟨_, h2⟩ := adt_arg (ite_false_inv h1) _ (.tail _ (.tail _ (.head _)))
      simp only [fevalA, feval_boolA] at h2
      split at h2
      · next b hb =>
        split at hb
        · next bv hbv =>
          split at hbv
          · next vm' hm' =>
            obtain ⟨mm, vm, em⟩ := (ihm hu).1 env _ hTx hΓx fuel hfn _ hm'
            cases fwd_rel hB hSo hF hA hle hm hu hTx hΓx em hm' with
            | int mv =>
            obtain ⟨M, h1, h2⟩ : ∃ M : Int, me ≤ M ∧ mm ≤ M := ⟨max me mm, by omega, by omega⟩
            by_cases hpos : 0 < mv
            · exact ⟨M, _, by
                simp only [fevalA, feval_bag_entriesA, feval_intA, evm hO ee h1, evm hO em h2,
                  bag_set_nil (E := E i)]
                rfl⟩
            · exact ⟨M, _, by
                simp only [fevalA, feval_bag_entriesA, feval_intA, evm hO ee h1, evm hO em h2,
                  bag_set, bag_remove, dite_eq_right hpos]
                rfl⟩
          · cases hbv
          · cases hbv
        · cases hb
        · cases hb
      · cases h2
      · cases h2
    · cases hv'
    · cases hv'
  | @snoc cl Γ i T hi ps e e' m m' b' k base A0 hA0 hek b x y hxb hyb hyx hb he hm ihb ihe ihm =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    rw [fevalA] at hv'
    split at hv'
    · next vb' hb' =>
      obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
      have hT1 : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind env' b vb')) := by
        rw [bind_tys]; exact hT
      rw [fevalA] at hv'
      split at hv'
      · next ve' he' =>
        obtain ⟨me, ve, ee⟩ := (ihe hu).1 env _ hT1 (bind_none hΓ) fuel hfn _ he'
        have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek
          (fwd_rel hB hSo hF hA hle he hu hT1 (bind_none hΓ) ee he')⟩
        have hT2 : TysAt O N S.quant Te T0 (env_types env) (env_types (env_bind (env_bind env' b vb') x ve')) := by
          rw [bind_tys, bind_tys]; exact hT
        rw [fevalA] at hv'
        split at hv'
        · next vm' hm' =>
          obtain ⟨mm, vm, em⟩ := (ihm hu).1 env _ hT2 (bind_none (bind_none hΓ)) fuel hfn _ hm'
          cases fwd_rel hB hSo hF hA hle hm hu hT2 (bind_none (bind_none hΓ)) em hm' with
          | int mv =>
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
          | bag _ t xs c args hxs henc hc =>
          obtain ⟨N0, hN0⟩ := (bag_set_ends (hB.keyS i hfo) hxs hk mv).ev
          obtain ⟨M, h1, h2, h3, h4⟩ : ∃ M : Int, mb ≤ M ∧ me ≤ M ∧ mm ≤ M ∧ N0 ≤ M :=
            ⟨max (max mb me) (max mm N0), by omega, by omega, by omega, by omega⟩
          have hs : bag_set O Ps M xs ve mv = .Ok (set (E i) xs ve mv) := hN0 M h4
          have eb := evm hO eb h1
          rw [fevalA] at eb
          split at eb
          · next acc hacc =>
            cases eb
            exact ⟨M, _, by
              simp only [fevalA, bag_entries_append, hacc, feval_bag_entriesA, evm hO ee h2,
                feval_intA, evm hO em h3, hs]
              rfl⟩
          · cases eb
          · cases eb
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | add i hi hek hb ob he ihb ihe =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, h2⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨ve', he'⟩ := adt_arg h2 _ (.head _)
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
    have hk : Dom (R i) ve := ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ t xs c args hxs henc hc =>
    obtain ⟨N1, hN1⟩ := (bag_get_ends hO (hB.keyS i hfo) hxs hk).ev
    obtain ⟨N2, hN2⟩ := (bag_set_ends (hB.keyS i hfo) hxs hk (mult (E i) xs ve + 1)).ev
    obtain ⟨M, h1, h2, h3, h4⟩ : ∃ M : Int, mb ≤ M ∧ me ≤ M ∧ N1 ≤ M ∧ N2 ≤ M :=
      ⟨max (max mb me) (max N1 N2), by omega, by omega, by omega, by omega⟩
    have g1 : O.bag_get Ps M xs ve = .Ok (mult (E i) xs ve) := hN1 M h3
    have g2 : bag_set O Ps M xs ve (mult (E i) xs ve + 1) =
        .Ok (set (E i) xs ve (mult (E i) xs ve + 1)) := hN2 M h4
    exact ⟨M, _, by
      simp only [fevalA, bag_of_eval (evm hO eb h1), evm hO ee h2, bag_entries, g1, g2, bag_with]
      rfl⟩
  | union i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    obtain ⟨N1, hN1⟩ := (bag_add_all_ends hO (hB.keyS i hfo) hxs hys).ev
    obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M ∧ N1 ≤ M :=
      ⟨max (max ma mb) N1, by omega, by omega, by omega⟩
    have g1 : bag_add_all O Ps M xs ys = .Ok (addAll (E i) xs ys) := hN1 M h3
    exact ⟨M, _, by
      simp only [fevalA, bag_of_eval (evm hO ea h1), bag_of_eval (evm hO eb h2), bag_entries, g1,
        bag_with]
      rfl⟩
  | difference i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    obtain ⟨N1, hN1⟩ :=
      (bag_merge_ends hO (hB.keyS i hfo) .DifferenceOp hys (acc := []) trivial hxs).ev
    obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M ∧ N1 ≤ M :=
      ⟨max (max ma mb) N1, by omega, by omega, by omega⟩
    have g1 : bag_merge O Ps M .DifferenceOp [] xs ys =
        .Ok (merge (E i) .DifferenceOp [] xs ys) := hN1 M h3
    exact ⟨M, _, by
      simp only [fevalA, bag_of_eval (evm hO ea h1), bag_of_eval (evm hO eb h2), bag_entries, g1,
        bag_with]
      rfl⟩
  | intersection i hi ha oa hb ob iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, h1⟩ := adt_arg hv' _ (.head _)
    obtain ⟨_, ha'⟩ := adt_arg h1 _ (.tail _ (.head _))
    obtain ⟨_, hb'⟩ := adt_arg h1 _ (.tail _ (.tail _ (.head _)))
    obtain ⟨va', ha'⟩ := operand_inv hB.wrap oa ha'
    obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
    obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha'
    obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
    cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha' with
    | bag _ t xs c args hxs hea hc _ _ hfo =>
    cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
    | bag _ u ys c2 args2 hys heb hc2 =>
    obtain ⟨N1, hN1⟩ :=
      (bag_merge_ends hO (hB.keyS i hfo) .IntersectionOp hys (acc := []) trivial hxs).ev
    obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M ∧ N1 ≤ M :=
      ⟨max (max ma mb) N1, by omega, by omega, by omega⟩
    have g1 : bag_merge O Ps M .IntersectionOp [] xs ys =
        .Ok (merge (E i) .IntersectionOp [] xs ys) := hN1 M h3
    exact ⟨M, _, by
      simp only [fevalA, bag_of_eval (evm hO ea h1), bag_of_eval (evm hO eb h2), bag_entries, g1,
        bag_with]
      rfl⟩
  | mult i hi hek he hb ob ihe ihb =>
    have hfo := hek.2
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨ve', he'⟩ := adt_arg.list_arg hvs' _ (.head _)
      obtain ⟨_, hb'⟩ := adt_arg.list_arg hvs' _ (.tail _ (.head _))
      obtain ⟨vb', hb'⟩ := operand_inv hB.wrap ob hb'
      obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb'
      obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
      have hk : Dom (R i) ve :=
        ⟨_, rel_bagKind hB.toBaseCore hek (fwd_rel hB hSo hF hA hle he hu hT hΓ ee he')⟩
      cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb' with
      | bag _ t xs c args hxs henc hc =>
      obtain ⟨N1, hN1⟩ := (bag_get_ends hO (hB.keyS i hfo) hxs hk).ev
      obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mb ≤ M ∧ me ≤ M ∧ N1 ≤ M :=
        ⟨max (max mb me) N1, by omega, by omega, by omega⟩
      have g1 : O.bag_get Ps M xs ve = .Ok (mult (E i) xs ve) := hN1 M h3
      exact ⟨M, _, by
        simp only [fevalA, bag_of_eval (evm hO eb h1), evm hO ee h2, bag_entries, g1]
        rfl⟩
    · cases hv'
    · cases hv'
  | @drop cl Γ d i T e e' hS _ ht hpf _ ih =>
    intro hu
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    cases h1 : fevalA A' noGraph O P fuel env' e' with
    | Ok w' => exact (ih hu).1 env env' hT hΓ fuel hfn w' h1
    | _ => simp [fevalA, feval_listA, h1] at hv'
  | @rebuild cl Γ d ks Ts e e' es' hS _ hne hpf _ _ hes ih =>
    intro hu
    have hes' : rebuildComps d e' 1 Ts = es' := Expr.Tuple.inj hes
    subst hes'
    refine ⟨?_, fun _ hp => by rw [hpf] at hp; cases hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨T, Ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    cases h1 : fevalA A' noGraph O P fuel env' e' with
    | Ok w' => exact (ih hu).1 env env' hT hΓ fuel hfn w' h1
    | _ => cases T <;> simp [rebuildComps, fevalA, feval_listA, h1] at hv'
  | @callAt cl Γ f tps ks k es es' hf ha hnb hcl iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.2.2.1 _ _ _ _ hf
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
      obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
      cases h1
      obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
      cases n with
      | zero => omega
      | succ m =>
      obtain ⟨m0, v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc
        ⟨.inr (hcl (hu.1.resolve_left (by decide))), fun h => hcl (hu.2 h)⟩).1
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types tparams (encTys N tps) (env_types env')) bs')
        (.ofAnd hO (hTf _) (hT.2.2.1.bind tparams hnb))
        (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
      obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mt ≤ M ∧ m0 ≤ M - 1 ∧ 0 < M :=
        ⟨max mt (max m0 0 + 1), by omega, by omega, by omega⟩
      refine ⟨M, v, ?_⟩
      simp only [fevalA, eval_tuple_inv (evm hO et h1)]
      rw [call_fun hFS h3 _ _ hbs]
      exact evm hO ev h2
    · cases hv'
    · cases hv'
  | @mapMerge cl Γ f g kk kv tps m m' a a' b b' hS hl ht hm ha hb ihm iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨A0, B0, x, y, z, q0, q1, q2, hAB, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
      hB.toBaseCore.merge f g hS
    have hI := hI _ (ht O hO T0 _ _ hT.weak)
    have hr : ∀ bs, erase_all (O.resolve_all (env_types (Env.Env (bind_types [A0, B0] tps
        (env_types env')) bs)) [.TypeParameter A0, .TypeParameter B0]) =
        erase_all (O.resolve_all (env_types env') tps) := fun _ => by
      simp only [env_types, resolve_merge_tys hO hAB hl]
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      simp only [feval_listA] at hvs'
      split at hvs'
      · next sv' hm' =>
        split at hvs'
        · next ws' hws' =>
          split at hws'
          · next mv1' ha' =>
            split at hws'
            · next mv2s hmv2s =>
              split at hmv2s
              · next mv2' hb' =>
                cases hmv2s
                cases hws'
                cases hvs'
                obtain ⟨m1, sv, esv⟩ := (ihm hu).1 env env' hT hΓ fuel hfn sv' hm'
                obtain ⟨m2, mv1, ema⟩ := (iha hu).1 env env' hT hΓ fuel hfn mv1' ha'
                obtain ⟨m3, mv2, emb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn mv2' hb'
                obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ :=
                  rel_set_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ esv hm')
                obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
                  rel_map_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ema ha')
                obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                  rel_map_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ emb hb')
                have hpos := (call_inv hFP hv').1
                rw [call_fun hFP hpos _ _ rfl] at hv'
                have hargs : feval_listA A' noGraph O P (fuel - 1)
                    (Env.Env (bind_types [A0, B0] tps (env_types env'))
                      [.Binding x (.SetV t1' ks'), .Binding y (.MapV kt1' vt1' xs' d1'),
                        .Binding z (.MapV kt' vt' ys' d2')])
                    [.Variable x, .Variable y, .Variable z] =
                    .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2'] := by
                  simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
                    dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
                obtain ⟨_, _, hpos2, _⟩ := uninterp_inv hI (hr _) hv'
                rw [uninterp_fun hI (hr _) hargs hpos2 rfl] at hv'
                simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
                  dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems] at hv'
                split at hv'
                · next rest' hrest' =>
                  split at hv'
                  · next zs' hzs' =>
                    have he := rel_value_eq_ev (T0 := T0) (fuel := fuel - 1 - 1) (k := kk) hB.eqs
                    obtain ⟨rest, hr, m4, _, e4⟩ := map_without_up
                      (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hks.symm
                      (hys.symm.imp fun _ _ h => h.symm) hrest'
                    obtain ⟨zs, _, m5, _, e5⟩ := map_take_up
                      (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hd1
                      (hxs.symm.imp fun _ _ h => h.symm) hks.symm hr hzs'
                    obtain ⟨M, h1, h2, h3, h4, h5⟩ : ∃ M : Int, m1 ≤ M ∧ m2 ≤ M ∧ m3 ≤ M ∧
                        m4 ≤ M ∧ m5 ≤ M :=
                      ⟨max (max (max m1 m2) m3) (max m4 m5), by omega, by omega, by omega,
                        by omega, by omega⟩
                    exact ⟨M, _, by
                      simp only [fevalA, feval_setA, evm hO esv h1, evm hO ema h2, evm hO emb h3,
                        set_elems, e4 M h4, e5 M h5]; rfl⟩
                  · cases hv'
                  · cases hv'
                · cases hv'
                · cases hv'
              · cases hmv2s
              · cases hmv2s
            · cases hws'
            · cases hws'
          · cases hws'
          · cases hws'
        · cases hvs'
        · cases hvs'
      · cases hvs'
      · cases hvs'
    · cases hv'
    · cases hv'
  | @mapMergeOp cl Γ kk kv m m' a a' b b' hm ha hb ihm iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sv0' hsv' =>
      simp only [feval_setA] at hsv'
      split at hsv'
      · next sv' hm' =>
        split at hsv'
        · next t0 ks0 =>
          cases hsv'
          split at hv'
          · next mv1' ha' =>
            split at hv'
            · next mv2' hb' =>
              obtain ⟨m1, sv, esv⟩ := (ihm hu).1 env env' hT hΓ fuel hfn _ hm'
              obtain ⟨m2, mv1, ema⟩ := (iha hu).1 env env' hT hΓ fuel hfn mv1' ha'
              obtain ⟨m3, mv2, emb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn mv2' hb'
              obtain ⟨t1, t1', ks, ks', rfl, hs1, hks, _⟩ :=
                rel_set_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ esv hm')
              cases hs1
              obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
                rel_map_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ema ha')
              obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                rel_map_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ emb hb')
              simp only [set_elems] at hv'
              split at hv'
              · next rest' hrest' =>
                split at hv'
                · next zs' hzs' =>
                  have he := rel_value_eq_ev (T0 := T0) (fuel := fuel) (k := kk) hB.eqs
                  obtain ⟨rest, hr, m4, _, e4⟩ := map_without_up
                    (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hks.symm
                    (hys.symm.imp fun _ _ h => h.symm) hrest'
                  obtain ⟨zs, _, m5, _, e5⟩ := map_take_up
                    (R' := fun v' v => Rel O P N R E T0 S kv v v') hO he hd1
                    (hxs.symm.imp fun _ _ h => h.symm) hks.symm hr hzs'
                  obtain ⟨M, h1, h2, h3, h4, h5⟩ : ∃ M : Int, m1 ≤ M ∧ m2 ≤ M ∧ m3 ≤ M ∧
                      m4 ≤ M ∧ m5 ≤ M :=
                    ⟨max (max (max m1 m2) m3) (max m4 m5), by omega, by omega, by omega,
                      by omega, by omega⟩
                  exact ⟨M, _, by
                    simp only [fevalA, feval_setA, evm hO esv h1, evm hO ema h2, evm hO emb h3,
                      set_elems, e4 M h4, e5 M h5]; rfl⟩
                · cases hv'
                · cases hv'
              · cases hv'
              · cases hv'
            · cases hv'
            · cases hv'
          · cases hv'
          · cases hv'
        · cases hsv'
      · cases hsv'
      · cases hsv'
    · cases hv'
    · cases hv'
  | tupleNil =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, _, by simp only [fevalA, feval_listA]; rfl⟩
  | tupleCons he hr ihe ihr =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨vs', hvs', rfl⟩ := list_of_tuple hv'
    rw [feval_listA] at hvs'
    split at hvs'
    · next w' hw' =>
      split at hvs'
      · next ws' hws' =>
        cases hvs'
        obtain ⟨mw, w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
        obtain ⟨mt, t, et⟩ := (ihr hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mw ≤ M ∧ mt ≤ M := ⟨max mw mt, by omega, by omega⟩
        obtain ⟨ts, hts, rfl⟩ := list_of_tuple (evm hO et h2)
        exact ⟨M, .TupleV (w :: ts), by
          simp only [fevalA]; rw [feval_listA]; simp only [evm hO ew h1, hts]⟩
      · cases hvs'
      · cases hvs'
    · cases hvs'
    · cases hvs'
  | tupleSelect i ht hk iht =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next tv' htv' =>
      obtain ⟨mt, tv, etv⟩ := (iht hu).1 env env' hT hΓ fuel hfn tv' htv'
      have hR := fwd_rel hB hSo hF hA hle ht hu hT hΓ etv htv'
      obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv hR rfl
      obtain ⟨v, hv⟩ := nth_back (rel_tuple_len hR) hv'
      exact ⟨mt, v, by simp only [fevalA, etv]; exact hv⟩
    · cases hv'
    · cases hv'
  | eq hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        have hRa := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        have hRb := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        split at hv'
        · next same hsame =>
          obtain ⟨m3, _, e3⟩ := rel_value_eq_ev hB.eqs _ _ _ _ _ hRa hRb hsame
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M ∧ m3 ≤ M :=
            ⟨max (max ma mb) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2, e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | adt tps tps' hc htps hnb hi ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, _, rfl⟩ := list_of_tuple et
      subst htps
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨mc, hmc⟩ := construct_back_ev hB hSo hF hA hle
        (fun m hm _ _ _ _ _ _ _ h hu => (ihn m hm h hu).1) hu
        (hB.ctorS _ _ _ hc) (hB.ctor _ _ _ hc) hi hnb hT
        (Rel.adt hc hR (.inr (tps_enc hB.sound N hT.2.2.1 hnb))) hfn hv'
      obtain ⟨M, h1, h2⟩ : ∃ M : Int, mt ≤ M ∧ mc ≤ M := ⟨max mt mc, by omega, by omega⟩
      obtain ⟨v, ev⟩ := hmc M h2
      exact ⟨M, v, by simp only [fevalA, eval_tuple_inv (evm hO et h1)]; exact ev⟩
    · cases hv'
    · cases hv'
  | adtApp tps tps' hc ha htps hnb hi iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
      obtain ⟨ts, _, rfl⟩ := list_of_tuple et
      subst htps
      have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
      obtain ⟨mc, hmc⟩ := construct_back_ev hB hSo hF hA hle
        (fun m hm _ _ _ _ _ _ _ h hu => (ihn m hm h hu).1) hu
        (hB.pctorS _ _ _ hc) (hB.pctor _ _ _ hc) hi hnb hT
        (Rel.app hc hR (tps_enc hB.sound N hT.2.2.1 hnb).1 (tps_enc hB.sound N hT.2.2.1 hnb).2) hfn hv'
      obtain ⟨M, h1, h2⟩ : ∃ M : Int, mt ≤ M ∧ mc ≤ M := ⟨max mt mc, by omega, by omega⟩
      obtain ⟨v, ev⟩ := hmc M h2
      exact ⟨M, v, by simp only [fevalA, eval_tuple_inv (evm hO et h1)]; exact ev⟩
    · cases hv'
    · cases hv'
  | sel sel he hk ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨mw, w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @adt c _ fs tps _ vs vs' hc hr _ =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.ctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.ctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨mw, v, by rw [hsel]; exact hv⟩
  | selApp sel he hk ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨w', hw'⟩ := sel_inv hv'
    obtain ⟨mw, w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
    cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
    | @app c _ fs _ tps tps' vs vs' hc hr =>
    obtain ⟨hps', hsel'⟩ := sel_eval (hB.pctor _ _ _ hc) hw' sel
    rw [hsel'] at hv'
    obtain ⟨hps, hsel⟩ := sel_eval (hB.pctorS _ _ _ hc) ew sel
    obtain ⟨v, hv⟩ := select_back (hps.trans hps'.symm) (rel_tuple_len hr) hv'
    exact ⟨mw, v, by rw [hsel]; exact hv⟩
  | isCtor c he ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨mw, w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | adt hc hr => exact ⟨mw, _, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | isCtorApp c he ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next w' hw' =>
      obtain ⟨mw, w, ew⟩ := (ihe hu).1 env env' hT hΓ fuel hfn w' hw'
      cases fwd_rel hB hSo hF hA hle he hu hT hΓ ew hw' with
      | app hc hr => exact ⟨mw, _, by simp only [fevalA, ew]; rfl⟩
    · cases hv'
    · cases hv'
  | @callPoly cl Γ u f is tps ks k es es' hf hts hnb hu0 hcl ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hf
    have key : ∀ tps : List Ty, ElemTys Te is tps → noBags N tps = true →
        ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ (fuel : Int), fuel ≤ n → ∀ (v' : Value),
          fevalA A' noGraph O P fuel env' (.FunctionInvocation f (encTys N tps) es') = .Ok v' →
          ∃ m v, fevalA A noGraph O Ps m env (.FunctionInvocation f tps es) = .Ok v := by
      intro tps hts hnb env env' hT hΓ fuel hfn v' hv'
      have hr1 := (poly_tys hB.toBaseCore hT hts).1
      simp only [fevalA] at hv'
      split at hv'
      · next vs' hvs' =>
        obtain ⟨hpos, bs', hbs', hbody'⟩ := call_inv hFP hv'
        obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
        cases n with
        | zero => omega
        | succ m =>
        obtain ⟨m0, v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc ⟨hu.1.imp hu0 hcl, fun h => hcl (hu.2 h)⟩).1
          (Env.Env (bind_types tparams tps (env_types env)) bs)
          (Env.Env (bind_types tparams (encTys N tps) (env_types env'))
            bs')
          (.ofAnd hO (hTf _ _ hr1) (hT.2.2.1.bind tparams hnb))
          (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
        obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mt ≤ M ∧ m0 ≤ M - 1 ∧ 0 < M :=
          ⟨max mt (max m0 0 + 1), by omega, by omega, by omega⟩
        refine ⟨M, v, ?_⟩
        simp only [fevalA, eval_tuple_inv (evm hO et h1)]
        rw [call_fun hFS h3 _ _ hbs]
        exact evm hO ev h2
      · cases hv'
      · cases hv'
    rcases hts with hts | ⟨he, hts, -⟩
    · exact key tps hts hnb
    -- At type arguments whose erasures are of elements, the calls give equivalent values.
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨-, -, -, hC⟩ := hB.erasedFns f he
    obtain ⟨w', hw', -⟩ := ((hC A').2.eval fuel env' (encTys N tps) es').1.ok hv'
    rw [erase_all_enc] at hw'
    obtain ⟨m, v, hv⟩ := key (erase_all tps) hts (noBags_erase N tps hnb) env env' hT hΓ fuel hfn w' hw'
    obtain ⟨v1, hv1, -⟩ := ((hC A).1.eval m env tps es).2.ok hv
    exact ⟨m, v1, hv1⟩
  | lambda =>
    intro _
    exact ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩,
      fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
  | app hff hcl hf ha ihf iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next fv' hfv' =>
      split at hv'
      · next vs' hvs' =>
        obtain ⟨mf, fv, efv⟩ := (ihf hu).1 env env' hT hΓ fuel hfn fv' hfv'
        obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
        cases h1
        cases fwd_rel hB hSo hF hA hle hf hu hT hΓ efv hfv' with
        | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
            hv1 hv2 =>
          rw [fapplyA_closure] at hv'
          by_cases hf0 : fuel ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'
            cases hv'
          · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv'
            split at hv'
            · next bs' hbs' =>
              obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
                (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
              obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
              rw [hp, hbs'] at hbs''
              cases hbs''
              cases n with
              | zero => omega
              | succ m =>
              obtain ⟨m0, v, ev⟩ := (ihn m (Nat.lt_succ_self m) hb ⟨hu.1.imp (fun h => hub (hff h)) (fun h => hcb (hcl h)), fun h => hcb (hcl (hu.2 h))⟩).1
                (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
                (by simpa [env_types] using hTc)
                (fun x kx hx => by
                  simp only [List.lookup_append] at hx
                  simp only [env_vars]
                  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
                  · exact hl x _ hz
                  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv1 hv2 x kx hx
                    obtain ⟨g1, g2⟩ := hn x hz
                    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩)
                (fuel - 1) (by omega) v' hv'
              obtain ⟨M, h1, h2, h3, h4⟩ : ∃ M : Int, mf ≤ M ∧ mt ≤ M ∧ m0 ≤ M - 1 ∧ ¬ M ≤ 0 :=
                ⟨max (max mf mt) (max m0 0 + 1), by omega, by omega, by omega, by omega⟩
              refine ⟨M, v, ?_⟩
              simp only [fevalA, evm hO efv h1, eval_tuple_inv (evm hO et h2)]
              rw [fapplyA_closure, dite_eq_right_of_eq_false (eq_false h4)]
              simp only [hbs]
              exact evm hO ev h3
            · cases hv'
            · cases hv'
        | const hb _ hp _ _ =>
          obtain ⟨_, bs', hbs', hw⟩ := const_apply hb hv'
          obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids _) (vs := vs)
            (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mf ≤ M ∧ mt ≤ M ∧ ¬ M ≤ 0 :=
            ⟨max (max mf mt) 1, by omega, by omega, by omega⟩
          refine ⟨M, v', ?_⟩
          simp only [fevalA, evm hO efv h1, eval_tuple_inv (evm hO et h2)]
          exact hw ▸ const_eval hb h3 hbs
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | @uninterp cl Γ u is f tps ks k es es' hf hts _ hu0 hcl ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨_, hrS, hrP⟩ := poly_tys hB.toBaseCore hT hts
    rw [erase_resolve_erase_all hB.sound] at hrS
    rw [← erase_all_enc, erase_resolve_erase_all hB.sound] at hrP
    obtain ⟨Tu, params, body, body', hIS, hIP, hEnc, hTu⟩ | ⟨-, hNP⟩ := hF.2.1 _ _ _ _ hf
    case inr => exact (uninterp_none_ok hNP hrP hv').elim
    obtain ⟨vs', hvs', hpos, bs', hbs', hbody'⟩ := uninterp_inv hIP hrP hv'
    obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
    obtain ⟨vs, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    obtain ⟨bs, hbs, hl⟩ := rel_bind_back hR hbs'
    cases n with
    | zero => omega
    | succ m =>
    obtain ⟨m0, v, ev⟩ := (ihn m (Nat.lt_succ_self m) hEnc ⟨hu.1.imp hu0 hcl, fun h => hcl (hu.2 h)⟩).1
      (Env.Env [] bs) (Env.Env [] bs') (.of hO hTu.1 hTu.2 (TysRel.nil N))
      (fun x k hx => hl x k hx) (fuel - 1) (by omega) v' hbody'
    obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mt ≤ M ∧ m0 ≤ M - 1 ∧ 0 < M :=
      ⟨max mt (max m0 0 + 1), by omega, by omega, by omega⟩
    refine ⟨M, v, ?_⟩
    rw [uninterp_fun hIS hrS (eval_tuple_inv (evm hO et h1)) h3 hbs]
    exact evm hO ev h2
  | error k =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    cases hv'
  | frac n d =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨fuel, v', by simp only [fevalA] at hv' ⊢; exact hv'⟩
  | bvLit sg w x =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, .BVV sg w x, by simp only [fevalA]⟩
  | strLit cs =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, .StringV cs, by simp only [fevalA]⟩
  | div ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn vb' hb'
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hb'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, evm hO ea h1, evm hO eb h2]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | toSigned ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨ma, _, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | toUnsigned ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn va' ha'
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea ha'
      exact ⟨ma, _, by simp only [fevalA, ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | strConcat ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next y hy =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (estr_of hy)
        cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
        cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (estr_of hy)
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, v', by
          simp only [fevalA, str_of_eval (evm hO ea h1), str_of_eval (evm hO eb h2)]; exact hv'⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | strLen ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
      cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
      exact ⟨ma, v', by simp only [fevalA, str_of_eval ea]; exact hv'⟩
    · cases hv'
    · cases hv'
  | substr ha hb hc iha ihb ihc =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next x hx =>
      split at hv'
      · next i hi =>
        split at hv'
        · next j hj =>
          obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (estr_of hx)
          obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ (eint_of hi)
          obtain ⟨mc, vc, ec⟩ := (ihc hu).1 env env' hT hΓ fuel hfn _ (eint_of hj)
          cases fwd_rel hB hSo hF hA hle ha hu hT hΓ ea (estr_of hx)
          cases fwd_rel hB hSo hF hA hle hb hu hT hΓ eb (eint_of hi)
          cases fwd_rel hB hSo hF hA hle hc hu hT hΓ ec (eint_of hj)
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M ∧ mc ≤ M :=
            ⟨max (max ma mb) mc, by omega, by omega, by omega⟩
          exact ⟨M, v', by
            simp only [fevalA, str_of_eval (evm hO ea h1), int_of_eval (evm hO eb h2),
              int_of_eval (evm hO ec h3)]; exact hv'⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | primOp hp ha hk iha =>
    intro hu
    subst hk
    refine ⟨?_, fun _ h => by simp [primOp_propForm hp] at h⟩
    intro env env' hT hΓ fuel hfn v' hv'
    obtain ⟨ws', hws'⟩ := Inox.Prim.primOp_args (primOp_symm hp) hv'
    obtain ⟨mt, t, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hws')
    have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hws')
    obtain ⟨ws, _, rfl, h1⟩ := rel_tuple_inv hR rfl
    cases h1
    cases (rel_primKinds hR).1
    exact ⟨mt, v', Inox.Prim.primOp_cong (primOp_symm hp) hws' (eval_tuple_inv et) hv'⟩
  | mapEmpty hkt hvt hd _ ihd =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA, feval_map_entriesA] at hv'
    split at hv'
    · next dv' hd' =>
      obtain ⟨md, dv, ed⟩ := (ihd hu).1 env env' hT hΓ fuel hfn dv' hd'
      exact ⟨md, _, by simp only [fevalA, feval_map_entriesA, ed]; rfl⟩
    · cases hv'
    · cases hv'
  | @mapLit cl Γ u kk kv ks ks' vs vs' d d' kt vt hn hkt hvt hks hvs hd _ ihks ihvs ihd =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next xs' hxs' =>
      split at hv'
      · next dv' hd' =>
        have hl : ks'.length = vs'.length := by
          rw [(tuple_len hks).2, (tuple_len hvs).2]; simp
        obtain ⟨kvs', ws', h1, h2, h3⟩ := map_entries_split hl hxs'
        obtain ⟨mk, tk, ek⟩ := (ihks hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list h1)
        obtain ⟨kvs, _, rfl⟩ := list_of_tuple ek
        have hR1 := fwd_rel hB hSo hF hA hle hks hu hT hΓ ek (tuple_of_list h1)
        obtain ⟨mw, tw, ew⟩ := (ihvs hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list h2)
        obtain ⟨ws, _, rfl⟩ := list_of_tuple ew
        have hR2 := fwd_rel hB hSo hF hA hle hvs hu hT hΓ ew (tuple_of_list h2)
        obtain ⟨md, dv, ed⟩ := (ihd hu).1 env env' hT hΓ fuel hfn _ hd'
        obtain ⟨ys, _, m4, _, e4⟩ := Inox.SetOps.putAll_up (rel_value_eq_ev (fuel := fuel) hB.eqs)
          (R' := fun v' v => Rel O P N R E T0 S _ v v') (rel_rep hR1).symm (rel_rep hR2).symm
          .nil h3
        obtain ⟨M, g1, g2, g3, g4⟩ : ∃ M : Int, mk ≤ M ∧ mw ≤ M ∧ md ≤ M ∧ m4 ≤ M :=
          ⟨max (max mk mw) (max md m4), by omega, by omega, by omega, by omega⟩
        exact ⟨M, _, by
          simp only [fevalA, map_entries_join (eval_tuple_inv (evm hO ek g1))
            (eval_tuple_inv (evm hO ew g2)) (e4 M g4), evm hO ed g3]; rfl⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapApply hn hm hk ihm ihk =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        obtain ⟨mm, mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
        obtain ⟨mk, kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
        have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
        obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, hs1, hxs, hd, hkt, hvt⟩ := rel_map_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm')
        cases hs1
        simp only [] at hv'
        obtain ⟨w, _, m3, _, e3⟩ := map_get_up hO (rel_value_eq_ev hB.eqs)
          (R' := fun v' v => Rel O P N R E T0 S _ v v') hR2 hd
          (hxs.symm.imp fun _ _ h => h.symm) hv'
        obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mm ≤ M ∧ mk ≤ M ∧ m3 ≤ M :=
          ⟨max (max mm mk) m3, by omega, by omega, by omega⟩
        exact ⟨M, w, by simp only [fevalA, evm hO em h1, evm hO ek h2]; exact e3 M h3⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | mapUpdated hn hm hk hw ihm ihk ihw =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next mv' hm' =>
      split at hv'
      · next kv' hk' =>
        split at hv'
        · next wv' hw' =>
          obtain ⟨mm, mv, em⟩ := (ihm hu).1 env env' hT hΓ fuel hfn mv' hm'
          obtain ⟨mk, kv, ek⟩ := (ihk hu).1 env env' hT hΓ fuel hfn kv' hk'
          obtain ⟨mw, wv, ew⟩ := (ihw hu).1 env env' hT hΓ fuel hfn wv' hw'
          have hR2 := fwd_rel hB hSo hF hA hle hk hu hT hΓ ek hk'
          have hR3 := fwd_rel hB hSo hF hA hle hw hu hT hΓ ew hw'
          obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, hs1, hxs, hd, hkt, hvt⟩ := rel_map_inv (fwd_rel hB hSo hF hA hle hm hu hT hΓ em hm')
          cases hs1
          simp only [] at hv'
          split at hv'
          · next ys hys =>
            obtain ⟨ys', _, m4, _, e4⟩ := map_put_up (rel_value_eq_ev (fuel := fuel) hB.eqs)
              (R' := fun v' v => Rel O P N R E T0 S _ v v') hR2 hR3
              (hxs.symm.imp fun _ _ h => h.symm) hys
            obtain ⟨M, h1, h2, h3, h4⟩ : ∃ M : Int, mm ≤ M ∧ mk ≤ M ∧ mw ≤ M ∧ m4 ≤ M :=
              ⟨max (max mm mk) (max mw m4), by omega, by omega, by omega, by omega⟩
            exact ⟨M, _, by
              simp only [fevalA, evm hO em h1, evm hO ek h2, evm hO ew h3, e4 M h4]; rfl⟩
          · cases hv'
          · cases hv'
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setEmpty ht =>
    intro _
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    exact ⟨0, _, by simp only [fevalA, feval_listA, set_insert_all]; rfl⟩
  | @setLit cl Γ u k es es' t hn ht ha iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next vs' hvs' =>
      split at hv'
      · next xs' hxs' =>
        obtain ⟨mt, tv, et⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ (tuple_of_list hvs')
        obtain ⟨vs, _, rfl⟩ := list_of_tuple et
        have hR := fwd_rel hB hSo hF hA hle ha hu hT hΓ et (tuple_of_list hvs')
        obtain ⟨zs, _, m3, _, e3⟩ := insert_all_up hO (rel_value_eq_ev hB.eqs) (rel_closure_back hB _)
          (rel_rep hR).symm .nil hxs'
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mt ≤ M ∧ m3 ≤ M := ⟨max mt m3, by omega, by omega⟩
        exact ⟨M, _, by simp only [fevalA, eval_tuple_inv (evm hO et h1), e3 M h2]; rfl⟩
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setAdd hn ha he iha ihe =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next sa' ha' =>
      split at hv'
      · next ve' he' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        simp only [set_elems, set_with] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', _, m3, _, e3⟩ := insert_up hO (rel_value_eq_ev hB.eqs) (rel_closure_back hB _) hR2 hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ me ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx me) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), evm hO ee h2, set_elems, set_with,
              e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | member hn he ha ihe iha =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next ve' he' =>
      split at hv'
      · next sa' ha' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨me, ve, ee⟩ := (ihe hu).1 env env' hT hΓ fuel hfn _ he'
        have hR2 := fwd_rel hB hSo hF hA hle he hu hT hΓ ee he'
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        simp only [set_elems] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨m3, _, e3⟩ := contains_up hO (rel_value_eq_ev hB.eqs) hR2 hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ me ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx me) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), evm hO ee h2, set_elems, e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | subset hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨my, y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [set_elems] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨m3, _, e3⟩ := subset_up hO (rel_value_eq_ev hB.eqs) hys.symm hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ my ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx my) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), set_of_eval (evm hO ey h2), set_elems,
              e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setUnion hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨my, y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [set_elems, set_with] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', _, m3, _, e3⟩ := insert_all_up hO (rel_value_eq_ev hB.eqs) (rel_closure_back hB _) hys.symm hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ my ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx my) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), set_of_eval (evm hO ey h2), set_elems, set_with,
              e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setInter hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨my, y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [set_elems, set_with] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', _, m3, _, e3⟩ := filter_up hO (rel_value_eq_ev hB.eqs) hys.symm true hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ my ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx my) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), set_of_eval (evm hO ey h2), set_elems, set_with,
              e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | setDiff hn ha hb iha ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next va' ha' =>
      split at hv'
      · next vb' hb' =>
        obtain ⟨ha1, t, xs, rfl⟩ := eval_set_ok ha'
        obtain ⟨hb1, t2, ys, rfl⟩ := eval_set_ok hb'
        obtain ⟨mx, x, ex⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ ha1
        obtain ⟨my, y, ey⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hb1
        obtain ⟨t0, t0', xs0, xs0', rfl, hs1, hxs, ht⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle ha hu hT hΓ ex ha1)
        cases hs1
        obtain ⟨u0, u0', ys0, ys0', rfl, hs2, hys, _⟩ := rel_set_inv (fwd_rel hB hSo hF hA hle hb hu hT hΓ ey hb1)
        cases hs2
        simp only [set_elems, set_with] at hv'
        split at hv'
        · next zs hzs =>
          obtain ⟨zs', _, m3, _, e3⟩ := filter_up hO (rel_value_eq_ev hB.eqs) hys.symm false hxs.symm hzs
          obtain ⟨M, h1, h2, h3⟩ : ∃ M : Int, mx ≤ M ∧ my ≤ M ∧ m3 ≤ M :=
            ⟨max (max mx my) m3, by omega, by omega, by omega⟩
          exact ⟨M, _, by
            simp only [fevalA, set_of_eval (evm hO ex h1), set_of_eval (evm hO ey h2), set_elems, set_with,
              e3 M h3]; rfl⟩
        · cases hv'
        · cases hv'
      · cases hv'
      · cases hv'
    · cases hv'
    · cases hv'
  | forall_ hub hcb h2 hk hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forall_ (u := true) (fun _ => hub hut.2) hcb (fun _ => h2 (.inl hut.2)) hk hkb hb) rfl env env' hT hΓ c hq
      exact ⟨0, r', by rw [ftruthA, hr']⟩
  | forallUnused hub hcb hps hkb hb ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    cases hq : A' env' _ _ with
    | none => rw [hq] at hr; cases hr
    | some c =>
      obtain ⟨r', hr'⟩ := hA'.1 (.forallUnused (u := true) (fun _ => hub hut.2) hcb hps hkb hb) rfl env env' hT hΓ c hq
      exact ⟨0, r', by rw [ftruthA, hr']⟩
  | propNot hka ha iha =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      exact ⟨ma, _, by rw [ftruthA, ea]⟩
    · cases hr
    · cases hr
  | propImplies hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr
      · next hct =>
        subst hct
        obtain ⟨mb, eb⟩ := operand_back_ev hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hr
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, r, by rw [ftruthA, trm hO ea h1]; exact trm hO eb h2⟩
      · next hct =>
        exact ⟨ma, true, by rw [ftruthA, ea]; simp [hct]⟩
    · cases hr
    · cases hr
  | propEquals hka ha hkb hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      split at hr
      · next d hd =>
        obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
        obtain ⟨mb, eb⟩ := operand_back_ev hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hd
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by rw [ftruthA, trm hO ea h1, trm hO eb h2]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | propIf hkc hc hka ha hkb hb ihc iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    rw [ftruthA] at hr
    split at hr
    · next t ht =>
      obtain ⟨mc, ec⟩ := operand_back_ev hB hSo hF hA hle hc hut.1 hu hkc hT hΓ ((ihc hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihc hu).2 hut hp env env' hT hΓ fuel hfn) ht
      split at hr
      · next htt =>
        subst htt
        obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hr
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mc ≤ M ∧ ma ≤ M := ⟨max mc ma, by omega, by omega⟩
        exact ⟨M, r, by rw [ftruthA, trm hO ec h1]; exact trm hO ea h2⟩
      · next htt =>
        obtain ⟨mb, eb⟩ := operand_back_ev hB hSo hF hA hle hb hut.1 hu hkb hT hΓ ((ihb hu).1 env env' hT hΓ fuel hfn) (fun hp => (ihb hu).2 hut hp env env' hT hΓ fuel hfn) hr
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, mc ≤ M ∧ mb ≤ M := ⟨max mc mb, by omega, by omega⟩
        exact ⟨M, r, by rw [ftruthA, trm hO ec h1]; simp only [htt]; exact trm hO eb h2⟩
    · cases hr
    · cases hr
  | propAndNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨0, true, by rw [ftruthA, ftruth_allA]⟩
  | propAndCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_allA] at hr'
    split at hr'
    · next c hc =>
      obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        subst hct
        obtain ⟨m2, r2, er⟩ := (ihr hu).2 hut rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ m2 ≤ M := ⟨max ma m2, by omega, by omega⟩
        have er := trm hO er h2
        rw [ftruthA] at er
        exact ⟨M, r2, by rw [ftruthA, ftruth_allA, trm hO ea h1]; exact er⟩
      · next hct =>
        exact ⟨ma, false, by rw [ftruthA, ftruth_allA, ea]; simp [hct]⟩
    · cases hr'
    · cases hr'
  | propOrNil =>
    intro _
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    exact ⟨0, false, by rw [ftruthA, ftruth_anyA]⟩
  | propOrCons hka ha hr iha ihr =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr'
    rw [ftruthA, ftruth_anyA] at hr'
    split at hr'
    · next c hc =>
      obtain ⟨ma, ea⟩ := operand_back_ev hB hSo hF hA hle ha hut.1 hu hka hT hΓ ((iha hu).1 env env' hT hΓ fuel hfn) (fun hp => (iha hu).2 hut hp env env' hT hΓ fuel hfn) hc
      split at hr'
      · next hct =>
        exact ⟨ma, true, by rw [ftruthA, ftruth_anyA, ea]; simp [hct]⟩
      · next hct =>
        obtain ⟨m2, r2, er⟩ := (ihr hu).2 hut rfl env env' hT hΓ fuel hfn r (by rw [ftruthA]; exact hr')
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ m2 ≤ M := ⟨max ma m2, by omega, by omega⟩
        have er := trm hO er h2
        rw [ftruthA] at er
        exact ⟨M, r2, by rw [ftruthA, ftruth_anyA, trm hO ea h1]; simp only [hct]; exact er⟩
    · cases hr'
    · cases hr'
  | extEquals hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next va' hva =>
      split at hr
      · next vb' hvb =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by
          rw [ftruthA, evm hO ea h1, evm hO eb h2]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true (.inl (hO.det_answer (hX hc hR1 hR2).wfS)))]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | extMember hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next va' hva =>
      split at hr
      · next t2 ys' hvb =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        obtain ⟨_, _, xs, _, rfl, hs, hE, _⟩ := rel_set_inv hR2
        cases hs
        have h := SameExt.member hO (SameExt.each_symm hE) fun x x' hx => (hX hc hR1 hx).symm
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by
          rw [ftruthA, evm hO ea h1, evm hO eb h2]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true h.1)]⟩
      · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | extSubset hc ha hb iha ihb =>
    intro hu
    refine ⟨fun env env' hT hΓ fuel hfn v' hv' => ⟨0, _, by rw [fevalA]⟩, fun hut _ => ?_⟩
    intro env env' hT hΓ fuel hfn r hr
    have hX : ExtAlike O Ps P N R E T0 S := hA.2.2.1 hut.1
    rw [ftruthA] at hr
    split at hr
    · next t1 xs' hva =>
      split at hr
      · next t2 ys' hvb =>
        obtain ⟨ma, va, ea⟩ := (iha hu).1 env env' hT hΓ fuel hfn _ hva
        obtain ⟨mb, vb, eb⟩ := (ihb hu).1 env env' hT hΓ fuel hfn _ hvb
        have hR1 := fwd_rel hB hSo hF hA hle ha hu hT hΓ ea hva
        have hR2 := fwd_rel hB hSo hF hA hle hb hu hT hΓ eb hvb
        obtain ⟨_, _, xs, _, rfl, hs, hE1, _⟩ := rel_set_inv hR1
        cases hs
        obtain ⟨_, _, ys, _, rfl, hs, hE2, _⟩ := rel_set_inv hR2
        cases hs
        have h := SameExt.subset hO (SameExt.each_symm hE2)
          (fun x x' y y' hx hy => (hX hc hx hy).symm) (SameExt.each_symm hE1)
        obtain ⟨M, h1, h2⟩ : ∃ M : Int, ma ≤ M ∧ mb ≤ M := ⟨max ma mb, by omega, by omega⟩
        exact ⟨M, _, by
          rw [ftruthA, evm hO ea h1, evm hO eb h2]
          simp only []
          rw [dite_eq_left_of_eq_true (eq_true h.1)]⟩
      · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr
    · cases hr
  | propAssume hcl hkp hp hb _ ihb =>
    intro hu
    refine ⟨?_, fun _ hp => by simp [Inox.FMono.propForm] at hp⟩
    intro env env' hT hΓ fuel hfn v' hv'
    simp only [fevalA] at hv'
    split at hv'
    · next hc =>
      have hw : w = false ∨ S.asms = true := by
        cases w
        · exact .inl rfl
        · exact .inr (hcl (hu.2 (.inl rfl)))
      have hut := hu.1.imp_right hcl
      obtain ⟨r', hr'⟩ := hA'.2 hw hp hut (fun h => hu.2 (.inr h)) hkp env env' hT hΓ true hc
      have h1 := hA.2.1 hw hp (fun h => hu.2 (.inr h)) hkp env env' hT hΓ r' hr'
      have h2 := hle.2 env' _ true hc
      rw [h2] at h1; cases h1
      obtain ⟨mw, w, ew⟩ := (ihb hu).1 env env' hT hΓ fuel hfn v' hv'
      exact ⟨mw, w, by simp only [fevalA, hr', ew]⟩
    · cases hv'
    · cases hv'

end BackEv

end Inox.Encoded
