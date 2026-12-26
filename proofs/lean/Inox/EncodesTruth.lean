/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EndsFwdMain
import all Inox.Semantics

@[expose] public section


/-!
# Encoded propositions are true where those of the input are

`encodes_asm` proves the hypothesis of `encodes_both` on quantifiers, by induction on the depth at
which their truth is read, and `encodes_truth` that an encoded proposition holds where the
proposition does, and fails where it does.

Where functions may be partial, a quantifier holds where its instances that don't get stuck hold.
Then an instance of the encoded quantifier that doesn't get stuck has to come from one of the input
that doesn't, which is `stuck_fwd` (`Inox/EndsFwdMain.lean`) for the assumptions at that depth. It
takes encodings with the converse, which the bodies of quantifiers have at `Sig.skips`.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags Inox.AsmConverse

section Evaluation
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool}
  {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Assignments that agree where the first says something of an assumption stop alike. -/
theorem stops_of_agree {A A' : Asm}
    (h : ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        ∀ r, A.as env p = some r → A'.as env' p' = some r) :
    AsmPairs O P N R E T0 S Stops A A' := fun hp hk env env' hE =>
  ⟨fun ht => by rw [h hp hk env env' hE _ ht]; simp, fun hf => h hp hk env env' hE _ hf⟩

/-- A proposition and its encoding in a position where the input only reads its truth, such as a
constraint: a quantifier there need not be encoded with the converse, only the parts of it that are read
otherwise, so its parameters may be of types of `S.oneWay` where bodies may assume propositions. The
propositions of the connectives and of the quantifiers in such positions are read from the truths of their
parts; the other expressions are encoded with the converse where bodies may assume propositions. A quantifier
whose body is in such a position too has it encoded with the converse where quantifiers skip the instances
that get stuck (`hs`), as such an instance of the encoded quantifier has to come from one of the input. -/
inductive TruthEnc (N : Names) (S : Sig) (Te : Nat → Ty → Prop) :
    (Id → Option Kind) → Expr → Expr → Prop where
  | enc {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
      (h : Encodes N S Te cl Γ e e' k u) (hcl : S.asms = true → cl = true) (hk : TruthKind k e u cl) :
      TruthEnc N S Te Γ e e'
  | forall_ {Γ : Id → Option Kind} {b : Bool} {ps ps' : List Param} {body body' : Expr} {ks : List Kind}
      (hk : ParamsOk S N Te b Γ ps ps' ks)
      (hb : TruthEnc N S Te (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body')
      (hs : S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body' kb ub) :
      TruthEnc N S Te Γ (.Forall ps body) (.Forall ps' body')
  | forallUnused {Γ : Id → Option Kind} {ps : List Param} {body body' : Expr}
      (hps : ∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p))
      (hb : TruthEnc N S Te (fun x => if x ∈ param_ids ps then none else Γ x) body body')
      (hs : S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => if x ∈ param_ids ps then none else Γ x) body body' kb ub) :
      TruthEnc N S Te Γ (.Forall ps body) (.Forall ps body')
  | not {Γ : Id → Option Kind} {a a' : Expr} (ha : TruthEnc N S Te Γ a a') :
      TruthEnc N S Te Γ (.PropNot a) (.PropNot a')
  | implies {Γ : Id → Option Kind} {a a' b b' : Expr} (ha : TruthEnc N S Te Γ a a')
      (hb : TruthEnc N S Te Γ b b') : TruthEnc N S Te Γ (.PropImplies a b) (.PropImplies a' b')
  | equals {Γ : Id → Option Kind} {a a' b b' : Expr} (ha : TruthEnc N S Te Γ a a')
      (hb : TruthEnc N S Te Γ b b') : TruthEnc N S Te Γ (.PropEquals a b) (.PropEquals a' b')
  | ite {Γ : Id → Option Kind} {c c' a a' b b' : Expr} (hc : TruthEnc N S Te Γ c c')
      (ha : TruthEnc N S Te Γ a a') (hb : TruthEnc N S Te Γ b b') :
      TruthEnc N S Te Γ (.PropIf c a b) (.PropIf c' a' b')
  | andNil {Γ : Id → Option Kind} : TruthEnc N S Te Γ (.PropAnd []) (.PropAnd [])
  | andCons {Γ : Id → Option Kind} {a a' : Expr} {es es' : List Expr} (ha : TruthEnc N S Te Γ a a')
      (hr : TruthEnc N S Te Γ (.PropAnd es) (.PropAnd es')) :
      TruthEnc N S Te Γ (.PropAnd (a :: es)) (.PropAnd (a' :: es'))
  | orNil {Γ : Id → Option Kind} : TruthEnc N S Te Γ (.PropOr []) (.PropOr [])
  | orCons {Γ : Id → Option Kind} {a a' : Expr} {es es' : List Expr} (ha : TruthEnc N S Te Γ a a')
      (hr : TruthEnc N S Te Γ (.PropOr es) (.PropOr es')) :
      TruthEnc N S Te Γ (.PropOr (a :: es)) (.PropOr (a' :: es'))

/-- The truth of a proposition in a position where its truth is read (`TruthEnc`), with assignments of the
truths of quantifiers `A` and `A'` that agree on the quantifiers in such positions (`hQ`), where the encodings
with the converse have truths alike (`hE`). -/
theorem truthEnc_truth {A A' : Asm} {Te : Nat → Ty → Prop}
    (hQ : ∀ {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr},
      TruthEnc N S Te Γ (.Forall ps body) (.Forall ps' body') → ∀ (env env' : Env),
      TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ r, A env ps body = some r → A' env' ps' body' = some r)
    (hE : ∀ {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool},
      Encodes N S Te cl Γ e e' k u → (S.asms = true → cl = true) → TruthKind k e u cl → ∀ (env env' : Env),
      TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ (fuel : Int) (r : Bool), ftruthA A noGraph O Ps fuel env e = .Ok r →
        ∃ m : Int, ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' e' = .Ok r)
    {Γ : Id → Option Kind} {e e' : Expr} (h : TruthEnc N S Te Γ e e') :
    ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ (fuel : Int) (r : Bool), ftruthA A noGraph O Ps fuel env e = .Ok r →
        ∃ m : Int, ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' e' = .Ok r := by
  have quant : ∀ {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr},
      TruthEnc N S Te Γ (.Forall ps body) (.Forall ps' body') → ∀ (env env' : Env),
      TysAt O N S.quant Te T0 (env_types env) (env_types env') →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
        lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
      ∀ (fuel : Int) (r : Bool), ftruthA A noGraph O Ps fuel env (.Forall ps body) = .Ok r →
        ∃ m : Int, ∀ f : Int, m ≤ f → ftruthA A' noGraph O P f env' (.Forall ps' body') = .Ok r := by
    intro Γ ps ps' body body' hq env env' hT hΓ fuel r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      cases hr
      exact ⟨0, fun f _ => by rw [ftruthA, hQ hq env env' hT hΓ _ hc]⟩
    · cases hr
  induction h with
  | enc h hcl hk => exact hE h hcl hk
  | forall_ hk hb hs _ => exact quant (.forall_ hk hb hs)
  | forallUnused hps hb hs _ => exact quant (.forallUnused hps hb hs)
  | not _ iha =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      cases hr
      obtain ⟨m, em⟩ := iha env env' hT hΓ fuel c hc
      exact ⟨m, fun f hf => by rw [ftruthA, em f hf]⟩
    · cases hr
    · cases hr
  | implies _ _ iha ihb =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      obtain ⟨m1, e1⟩ := iha env env' hT hΓ fuel c hc
      split at hr
      · next hct =>
        subst hct
        obtain ⟨m2, e2⟩ := ihb env env' hT hΓ fuel r hr
        exact ⟨max m1 m2, fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
      · next hct =>
        cases hr
        exact ⟨m1, fun f hf => by rw [ftruthA, e1 f hf]; simp [hct]⟩
    · cases hr
    · cases hr
  | equals _ _ iha ihb =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA] at hr
    split at hr
    · next c hc =>
      split at hr
      · next d hd =>
        cases hr
        obtain ⟨m1, e1⟩ := iha env env' hT hΓ fuel c hc
        obtain ⟨m2, e2⟩ := ihb env env' hT hΓ fuel d hd
        exact ⟨max m1 m2, fun f hf => by rw [ftruthA, e1 f (by omega), e2 f (by omega)]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  | ite _ _ _ ihc iha ihb =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA] at hr
    split at hr
    · next t ht =>
      obtain ⟨m1, e1⟩ := ihc env env' hT hΓ fuel t ht
      split at hr
      · next htt =>
        subst htt
        obtain ⟨m2, e2⟩ := iha env env' hT hΓ fuel r hr
        exact ⟨max m1 m2, fun f hf => by rw [ftruthA, e1 f (by omega)]; exact e2 f (by omega)⟩
      · next htt =>
        obtain ⟨m2, e2⟩ := ihb env env' hT hΓ fuel r hr
        exact ⟨max m1 m2, fun f hf => by rw [ftruthA, e1 f (by omega)]; simp only [htt]; exact e2 f (by omega)⟩
    · cases hr
    · cases hr
  | andNil =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA, ftruth_allA] at hr
    cases hr
    exact ⟨0, fun f _ => by rw [ftruthA, ftruth_allA]⟩
  | andCons _ _ iha ihr =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA, ftruth_allA] at hr
    split at hr
    · next c hc =>
      obtain ⟨m1, e1⟩ := iha env env' hT hΓ fuel c hc
      split at hr
      · next hct =>
        subst hct
        obtain ⟨m2, e2⟩ := ihr env env' hT hΓ fuel r (by rw [ftruthA]; exact hr)
        exact ⟨max m1 m2, fun f hf => by
          have e2' := e2 f (by omega)
          rw [ftruthA] at e2'
          rw [ftruthA, ftruth_allA, e1 f (by omega)]
          exact e2'⟩
      · next hct =>
        cases hr
        exact ⟨m1, fun f hf => by rw [ftruthA, ftruth_allA, e1 f hf]; simp [hct]⟩
    · cases hr
    · cases hr
  | orNil =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA, ftruth_anyA] at hr
    cases hr
    exact ⟨0, fun f _ => by rw [ftruthA, ftruth_anyA]⟩
  | orCons _ _ iha ihr =>
    intro env env' hT hΓ fuel r hr
    rw [ftruthA, ftruth_anyA] at hr
    split at hr
    · next c hc =>
      obtain ⟨m1, e1⟩ := iha env env' hT hΓ fuel c hc
      split at hr
      · next hct =>
        cases hr
        exact ⟨m1, fun f hf => by rw [ftruthA, ftruth_anyA, e1 f hf]; simp [hct]⟩
      · next hct =>
        obtain ⟨m2, e2⟩ := ihr env env' hT hΓ fuel r (by rw [ftruthA]; exact hr)
        exact ⟨max m1 m2, fun f hf => by
          have e2' := e2 f (by omega)
          rw [ftruthA] at e2'
          rw [ftruthA, ftruth_anyA, e1 f (by omega)]
          simp only [hct]
          exact e2'⟩
    · cases hr
    · cases hr

/-- A quantifier encoded with the converse where bodies may assume propositions is in a position where its
truth is read, with its body. -/
theorem TruthEnc.forallOf {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind}
    {ps ps' : List Param} {body body' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ (.Forall ps body) (.Forall ps' body') k u) (hcl : S.asms = true → cl = true) :
    (∃ b ks, ParamsOk S N Te b Γ ps ps' ks ∧
      TruthEnc N S Te (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body' ∧
      (S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body' kb ub)) ∨
    (ps = ps' ∧ (∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p)) ∧
      TruthEnc N S Te (fun x => if x ∈ param_ids ps then none else Γ x) body body' ∧
      (S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => if x ∈ param_ids ps then none else Γ x) body body' kb ub)) := by
  cases h with
  | forall_ _ hcb _ hk hkb hb =>
    refine .inl ⟨_, _, hk, .enc hb (fun h => hcb (.inl (hcl h))) hkb, fun h => ?_⟩
    obtain rfl := hcb (.inr h)
    exact ⟨_, _, hkb, hb⟩
  | forallUnused _ hcb hps hkb hb =>
    refine .inr ⟨rfl, hps, .enc hb (fun h => hcb (.inl (hcl h))) hkb, fun h => ?_⟩
    obtain rfl := hcb (.inr h)
    exact ⟨_, _, hkb, hb⟩
  | primOp hp _ _ => cases hp

/-- The parts of a quantifier in a position where its truth is read. -/
theorem TruthEnc.forall_inv {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
    {ps ps' : List Param} {body body' : Expr} (h : TruthEnc N S Te Γ (.Forall ps body) (.Forall ps' body')) :
    (∃ b ks, ParamsOk S N Te b Γ ps ps' ks ∧
      TruthEnc N S Te (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body' ∧
      (S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => (((param_ids ps).zip ks).lookup x).or (Γ x)) body body' kb ub)) ∨
    (ps = ps' ∧ (∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p)) ∧
      TruthEnc N S Te (fun x => if x ∈ param_ids ps then none else Γ x) body body' ∧
      (S.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
        Encodes N S Te true (fun x => if x ∈ param_ids ps then none else Γ x) body body' kb ub)) := by
  cases h with
  | enc h hcl _ => exact TruthEnc.forallOf h hcl
  | forall_ hk hb hs => exact .inl ⟨_, _, hk, hb, hs⟩
  | forallUnused hps hb hs => exact .inr ⟨rfl, hps, hb, hs⟩

/-- A quantifier is a proposition by its form. -/
theorem truthKind_forall {k : Kind} {ps : List Param} {body : Expr} {u cl : Bool} :
    TruthKind k (.Forall ps body) u cl := .inr (.inl rfl)

/-- The truth of the quantifiers of the input at a depth is that of the encoded ones: the
hypothesis of `encodes_both`, by induction on the depth, with `encodes_both` for the instances,
which are read at the depths below. -/
theorem encodes_asm (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hW : OneWay O Ps P N R E T0 S) (hX : ExtAlike O Ps P N R E T0 S)
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → S.skips = true) :
    ∀ (d : Depth), (∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr},
      TruthEnc N S Te Γ (.Forall ps body) (.Forall ps' body') →
      ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ r, asmD noGraph O Ps d env ps body = some r →
          asmC noGraph O P env' ps' body' = some r) ∧
    (∀ {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
      Encodes N S Te cl Γ p p' kp u → (S.asms = true → cl = true) → TruthKind kp p u cl →
      ∀ (env env' : Env), TysAt O N S.quant Te T0 (env_types env) (env_types env') →
        (∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
          lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') →
        ∀ r, (asmD noGraph O Ps d).as env p = some r → (asmC noGraph O P).as env' p' = some r) := by
  have hO := hB.sound
  intro d
  induction d using Depth.le_induction with
  | zero =>
    exact ⟨fun _ _ _ _ _ r hr => by simp [asmD] at hr,
      fun _ _ _ _ _ _ _ r hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine ⟨?fa, ?as⟩
    case as =>
      intro Te cl Γ p p' kp u henc hcl hkp env env' hT hΓ r hr
      obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hr
      rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
      have alike := encodes_both (w := false) (A := asmD noGraph O Ps (g (capture env p) [] p []))
        hB hSo hF (fun he hc => (ih _ _ _ [] _ (.refl _)).1 (.enc he hc truthKind_forall))
        (fun _ => ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩) (fun _ => hX)
        (fun _ _ _ _ _ _ _ _ he hc => (ih _ _ _ [] _ (.refl _)).2 he hc)
      have both := alike m.toNat henc (fun h => hcl (h.resolve_left (by simp)))
      obtain ⟨m', _, em⟩ := kind_truth henc hkp ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩
        (fun k _ _ _ _ _ _ _ _ h hc => (alike k h fun h' => hc (h'.resolve_left (by simp))).2 rfl) (both.1 env env' hT hΓ)
        (fun hp => both.2 rfl hp env env' hT hΓ) m (Int.self_le_toNat m) r hm
      exact (Inox.FMono.asmC_as_iff hO).2 ⟨m', em m' (Int.le_refl _)⟩
    intro Te Γ ps ps' body body' henc env env' hT hΓ r hr
    have hc := Inox.FMono.asmD_node_inv hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    rcases henc.forall_inv with ⟨b, ks, hk, hb, hsb⟩ | ⟨rfl, hps, hb, hsb⟩
    ·
      have alike := params_fwd hB hSo hF.2.2.2 hW (tys := tys) (tys' := tys') hT hk
      -- the variables free in the types of the parameters have values that relate in what the quantifiers
      -- capture
      have hcap : RelAt O P N R E T0 S (freeKinds Γ ps ps')
          (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))
          (sort_bindings (trim_vars (.Forall ps' (.BooleanLiteral true)) [] vars')) := by
        intro y ky hy
        simp only [freeKinds] at hy
        split at hy
        · next hf =>
          simp only [Bool.and_eq_true] at hf
          obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ y ky hy
          refine ⟨u1, u1', ?_, ?_, h3⟩
          · rw [Inox.Canon.lookup_sort_trim (by simp [occurs_free, hf.1])]; exact h1
          · rw [Inox.Canon.lookup_sort_trim (by simp [occurs_free, hf.2])]; exact h2
        · cases hy
      have inst : ∀ (d : Depth) vs0, d.Le (g (capture (.Env tys vars) (.Forall ps body)) ps body vs0) →
          ∀ vs vs', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O Ps d) noGraph O Ps m (.Env tys vars) ps vs body = .Ok c →
            ∃ m', ftinstance noGraph O P m' (.Env tys' vars') ps' vs' body' = .Ok c := by
        intro d vs0 hd vs vs' hg c m hm
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs hbs =>
          obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hg hbs
          have all := encodes_both (w := false) (A := asmD noGraph O Ps d)
            hB hSo hF (fun he hc => (ih _ _ _ vs0 d hd).1 (.enc he hc truthKind_forall))
            (fun _ => ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩) (fun _ => hX)
            (fun _ _ _ _ _ _ _ _ he hc => (ih _ _ _ vs0 d hd).2 he hc)
          have hΓ' : ∀ x k, (((param_ids ps).zip ks).lookup x).or (Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N R E T0 S k v v' := by
            intro x kx hx
            simp only [env_vars]
            rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
            · exact hl x _ hz
            · obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              obtain ⟨g1, g2⟩ := hn x hz
              exact ⟨u1, u1', by rw [g1]; exact h1, by rw [g2]; exact h2, h3⟩
          obtain ⟨m', em⟩ := truthEnc_truth (A' := asmC noGraph O P)
            (fun hq env env' hT hΓ r hr => (ih _ _ _ vs0 d hd).1 hq env env' hT hΓ r hr)
            (fun he hcl hk env env' hT hΓ fuel r hr => by
              have both := all fuel.toNat he (fun h => hcl (h.resolve_left (by simp)))
              obtain ⟨m', _, em⟩ := kind_truth he hk ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩
                (fun k _ _ _ _ _ _ _ _ h hc => (all k h fun h' => hc (h'.resolve_left (by simp))).2 rfl)
                (both.1 env env' hT hΓ) (fun hp => both.2 rfl hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
              exact ⟨m', em⟩)
            hb (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
              (by simpa [env_types] using hT) hΓ' m c hm
          exact ⟨m', by rw [alike.ids, hbs']; exact em m' (Int.le_refl _)⟩
        · cases hm
        · cases hm
      -- where functions may be partial, an instance that gets stuck in the input gets stuck
      have stk : partialFns P = true → ∀ vs0 vs vs', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
          (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ∀ m,
          finstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs0))
            noGraph O Ps m (.Env tys vars) ps vs body = .Stuck →
          (∃ bs, bind_all (param_ids ps') vs' = .Ok bs) ∧
            ∃ m', finstance noGraph O P m' (.Env tys' vars') ps' vs' body' = .Stuck := by
        intro hp vs0 vs vs' hg ⟨bs, hbs⟩ m hm
        obtain ⟨kb, ub, -, hb⟩ := hsb (hsk hp)
        obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hg hbs
        simp only [finstanceA, hbs] at hm
        have hst := (stuck_fwd (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs0))
          (A' := asmC noGraph O P) hB hSo hF
          (stops_of_agree fun hp hk env env' hE => (ih _ _ _ vs0 _ (.refl _)).2 hp (fun _ => rfl) hk
            env env' hE.1 hE.2) m.toNat hb rfl).1
          (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
          ⟨by simpa [env_types] using hT, by
            intro x kx hx
            simp only [env_vars]
            rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
            · exact hl x _ hz
            · obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              obtain ⟨g1, g2⟩ := hn x hz
              exact ⟨u1, u1', by rw [g1]; exact h1, by rw [g2]; exact h2, h3⟩⟩
          m (Int.self_le_toNat m) hm
        obtain ⟨m', -, hm'⟩ := hst
        have hb' : bind_all (param_ids ps') vs' = .Ok bs' := by rw [alike.ids]; exact hbs'
        exact ⟨⟨bs', hb'⟩, m', by simp only [finstanceA, hb']; exact hm' m' (Int.le_refl _)⟩
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        simp only [capture] at hvs
        obtain ⟨ws, vs', hE, hw, hvs', hr⟩ := alike.fwd _ _ hcap vs hvs
        obtain ⟨m', hm'⟩ : ∃ m', ftinstance noGraph O P m' (.Env tys' vars') ps' vs' body' = .Ok false := by
          rcases hw with rfl | hw
          · exact inst _ ws (.refl _) ws vs' hr _ _ hm
          · exact inst _ vs (Depth.shift_le noGraph O Ps _) ws vs' hr _ _
              (Inox.FEquivalent.ftinstanceA_evs hw.oracle hw.graph hw.ext
                (Inox.FEquivalent.asmD_shift hw.sound hw.oracle hw.graph hw.ext hw.types _) hE hm)
        refine (Inox.FMono.asmC_false_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vs', alike.wfP _ vs', hvs', m', hm'⟩
      · refine (Inox.FMono.asmC_true_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local,
          Inox.FLocal.finstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs' hvs hns => ?_
        obtain ⟨vs, ws', hvs', hr, hE, hw⟩ := alike.back _ _ hcap vs' (hvs (alike.wfP _ vs'))
        obtain ⟨m, hm⟩ := hall vs (fun _ => by simpa only [capture] using hvs') fun hp hbs ⟨m, hs⟩ => by
          have hp' : partialFns P = true := hpe.trans hp
          rw [Inox.FLocal.finstance_capture (Inox.FLocal.asmD_local _)] at hs
          obtain ⟨hb1, m1, h1⟩ := stk hp' _ vs ws' hr hbs m hs
          rcases hw with rfl | hw
          · exact hns hp' hb1 ⟨m1, h1⟩
          · obtain ⟨hb2, h2⟩ := Inox.FEquivalent.finstance_evs_stuck hw hE hb1 h1
            exact hns hp' hb2 ⟨m1, h2⟩
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        obtain ⟨m', hm'⟩ := inst _ vs (.refl _) vs ws' hr _ _ hm
        rcases hw with rfl | hw
        · exact ⟨m', hm'⟩
        · exact ⟨m', Inox.FEquivalent.ftinstance_evs hw hE hm'⟩
    ·
      have hS := hB.elemsS (tys := tys) (tys' := tys') hT
      have hP := hB.elemsP (tys := tys) (tys' := tys') hT
      obtain ⟨vsS, hvsS⟩ := params_inhab hO hS ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))
      obtain ⟨vsP, hvsP⟩ := params_inhab hO hP ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars'))
      have hwP := fun vs => params_inhab_wf hO hP ps hps
        (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')) vs
      have inst : ∀ vs vs', O.params_have_types P (.Env tys' (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')))
          vs' ps = true →
          ∀ (c : Bool) (m : Int),
            ftinstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs)) noGraph O Ps m
              (.Env tys vars) ps vs body = .Ok c →
            ∃ m', ftinstance noGraph O P m' (.Env tys' vars') ps vs' body' = .Ok c := by
        intro vs vs' hg c m hm
        obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs'
          (by rw [param_ids_length, pht_len hO P _ vs' ps hg])
        simp only [ftinstanceA] at hm ⊢
        split at hm
        · next bs hbs =>
          have all := encodes_both (w := false) (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs))
            hB hSo hF (fun he hc => (ih _ _ _ vs _ (.refl _)).1 (.enc he hc truthKind_forall))
            (fun _ => ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩) (fun _ => hX)
            (fun _ _ _ _ _ _ _ _ he hc => (ih _ _ _ vs _ (.refl _)).2 he hc)
          have hΓ' : ∀ x k, (if x ∈ param_ids ps then none else Γ x) = some k →
              ∃ v v', lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v ∧
                lookup_var (env_vars (.Env tys' (append_env bs' vars'))) x = .Ok v' ∧
                Rel O P N R E T0 S k v v' := by
            intro x kx hx
            simp only [env_vars]
            split at hx
            · cases hx
            · next hxn =>
              obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              exact ⟨u1, u1', by rw [lookup_other hbs vars x hxn]; exact h1,
                by rw [lookup_other hbs' vars' x hxn]; exact h2, h3⟩
          obtain ⟨m', em⟩ := truthEnc_truth (A' := asmC noGraph O P)
            (fun hq env env' hT hΓ r hr => (ih _ _ _ vs _ (.refl _)).1 hq env env' hT hΓ r hr)
            (fun he hcl hk env env' hT hΓ fuel r hr => by
              have both := all fuel.toNat he (fun h => hcl (h.resolve_left (by simp)))
              obtain ⟨m', _, em⟩ := kind_truth he hk ⟨Inox.FLocal.asmD_local _, Inox.FLocal.asmC_local⟩
                (fun k _ _ _ _ _ _ _ _ h hc => (all k h fun h' => hc (h'.resolve_left (by simp))).2 rfl)
                (both.1 env env' hT hΓ) (fun hp => both.2 rfl hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
              exact ⟨m', em⟩)
            hb (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
              (by simpa [env_types] using hT) hΓ' m c hm
          exact ⟨m', by rw [hbs']; exact em m' (Int.le_refl _)⟩
        · cases hm
        · cases hm
      have stk : partialFns P = true → ∀ vs vs', O.params_have_types P (.Env tys' (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars')))
          vs' ps = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ∀ m,
          finstanceA (asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs))
            noGraph O Ps m (.Env tys vars) ps vs body = .Stuck →
          (∃ bs, bind_all (param_ids ps) vs' = .Ok bs) ∧
            ∃ m', finstance noGraph O P m' (.Env tys' vars') ps vs' body' = .Stuck := by
        intro hp vs vs' hg ⟨bs, hbs⟩ m hm
        obtain ⟨kb, ub, -, hb⟩ := hsb (hsk hp)
        obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs'
          (by rw [param_ids_length, pht_len hO P _ vs' ps hg])
        simp only [finstanceA, hbs] at hm
        have hst := (stuck_fwd (A := asmD noGraph O Ps (g (capture (.Env tys vars) (.Forall ps body)) ps body vs))
          (A' := asmC noGraph O P) hB hSo hF
          (stops_of_agree fun hp hk env env' hE => (ih _ _ _ vs _ (.refl _)).2 hp (fun _ => rfl) hk
            env env' hE.1 hE.2) m.toNat hb rfl).1
          (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars'))
          ⟨by simpa [env_types] using hT, by
            intro x kx hx
            simp only [env_vars]
            dsimp only at hx
            split at hx
            · cases hx
            · next hxn =>
              obtain ⟨u1, u1', h1, h2, h3⟩ := hΓ x kx hx
              exact ⟨u1, u1', by rw [lookup_other hbs vars x hxn]; exact h1,
                by rw [lookup_other hbs' vars' x hxn]; exact h2, h3⟩⟩
          m (Int.self_le_toNat m) hm
        obtain ⟨m', -, hm'⟩ := hst
        exact ⟨⟨bs', hbs'⟩, m', by simp only [finstanceA, hbs']; exact hm' m' (Int.le_refl _)⟩
      rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
      · rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        obtain ⟨m', hm'⟩ := inst vs vsP hvsP _ _ hm
        refine (Inox.FMono.asmC_false_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        exact ⟨vsP, hB.typing.wfc (hwP vsP), hvsP, m', hm'⟩
      · refine (Inox.FMono.asmC_true_iff hO).2 ?_
        simp only [Inox.FLocal.ftinstance_capture Inox.FLocal.asmC_local,
          Inox.FLocal.finstance_capture Inox.FLocal.asmC_local]
        simp only [capture]
        refine fun vs hvs hns => ?_
        obtain ⟨m, hm⟩ := hall vsS (fun _ => by simpa only [capture] using hvsS) fun hp hbs ⟨m, hs⟩ => by
          have hp' : partialFns P = true := hpe.trans hp
          rw [Inox.FLocal.finstance_capture (Inox.FLocal.asmD_local _)] at hs
          obtain ⟨hb1, m1, h1⟩ := stk hp' vsS vs (hvs (hB.typing.wfc (hwP vs))) hbs m hs
          exact hns hp' hb1 ⟨m1, h1⟩
        rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
        exact inst vsS vs (hvs (hB.typing.wfc (hwP vs))) _ _ hm

/-- An encoded proposition holds where the proposition does, and fails where it does. -/
theorem encodes_truth (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hW : OneWay O Ps P N R E T0 S) (hX : ExtAlike O Ps P N R E T0 S)
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → S.skips = true) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes N S Te cl Γ e e' k u) (hcl : S.asms = true → cl = true)
    (hk : TruthKind k e u cl) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel : Int} {r : Bool} (hr : ftruth noGraph O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth noGraph O P f env' e' = .Ok r := by
  have all := encodes_both (w := false) (A := asmC noGraph O Ps) hB hSo hF
    (fun he hc => (encodes_asm hB hSo hF hW hX hpe hsk (dstar noGraph O Ps)).1 (.enc he hc truthKind_forall))
    (fun _ => ⟨Inox.FLocal.asmC_local, Inox.FLocal.asmC_local⟩) (fun _ => hX) (fun _ _ _ _ _ _ _ _ he hc => (encodes_asm hB hSo hF hW hX hpe hsk (dstar noGraph O Ps)).2 he hc)
  have both := all fuel.toNat h (fun h => hcl (h.resolve_left (by simp)))
  obtain ⟨m, _, em⟩ := kind_truth h hk ⟨Inox.FLocal.asmC_local, Inox.FLocal.asmC_local⟩
    (fun k _ _ _ _ _ _ _ _ h hc => (all k h fun h' => hc (h'.resolve_left (by simp))).2 rfl) (both.1 env env' hT hΓ)
    (fun hp => both.2 rfl hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
  exact ⟨m, em⟩

/-- An encoded proposition holds where the proposition does, and fails where it does, in a position where its
truth is read (`TruthEnc`): there, quantifiers need not be encoded with the converse, and their parameters may be
of types of `S.oneWay` where bodies may assume propositions. -/
theorem encodes_truth_at (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hW : OneWay O Ps P N R E T0 S) (hX : ExtAlike O Ps P N R E T0 S)
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → S.skips = true) {Te : Nat → Ty → Prop}
    {Γ : Id → Option Kind} {e e' : Expr} (h : TruthEnc N S Te Γ e e') {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {fuel : Int} {r : Bool} (hr : ftruth noGraph O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth noGraph O P f env' e' = .Ok r := by
  have hA := fun {Te Γ ps ps' body body'} => @(encodes_asm hB hSo hF hW hX hpe hsk (dstar noGraph O Ps)).1 Te Γ ps ps' body body'
  have all := encodes_both (w := false) (A := asmC noGraph O Ps) hB hSo hF
    (fun he hc => hA (.enc he hc truthKind_forall))
    (fun _ => ⟨Inox.FLocal.asmC_local, Inox.FLocal.asmC_local⟩) (fun _ => hX)
    (fun _ _ _ _ _ _ _ _ he hc => (encodes_asm hB hSo hF hW hX hpe hsk (dstar noGraph O Ps)).2 he hc)
  exact truthEnc_truth (A := asmC noGraph O Ps) (A' := asmC noGraph O P)
    (fun hq env env' hT hΓ r hr => hA hq env env' hT hΓ r hr)
    (fun he hcl hk env env' hT hΓ fuel r hr => by
      have both := all fuel.toNat he (fun h => hcl (h.resolve_left (by simp)))
      obtain ⟨m, _, em⟩ := kind_truth he hk ⟨Inox.FLocal.asmC_local, Inox.FLocal.asmC_local⟩
        (fun k _ _ _ _ _ _ _ _ h hc => (all k h fun h' => hc (h'.resolve_left (by simp))).2 rfl)
        (both.1 env env' hT hΓ) (fun hp => both.2 rfl hp env env' hT hΓ) fuel (Int.self_le_toNat fuel) r hr
      exact ⟨m, em⟩)
    h env env' hT hΓ fuel r hr

end Evaluation

end Inox.Encoded
