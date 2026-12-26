/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Compare
import all Inox.Semantics

@[expose] public section


/-!
# The predicates of refined types on values that hold bags

The type of a parameter of a quantifier may be refined by a predicate on a value that holds bags, as in
`{ b: Bag[A] | multiplicity(x, b) > 0 }`. The encoder changes the predicate, so that its truth in the
encoded program has to be that of the predicate in the input. `encodes_both` and `encodes_back` give
each from the other where the predicate has a value in the input where its encoding does (`cl` of
`Encodes`), whatever answers the evaluations read (`pred_alike`). So the truth of both is well-founded.

These theorems assume `Base`, which has the claim for the predicates of the signature
(`Base.refined`). A predicate is therefore an encoding for a signature with other functions and
predicates (`Sig.under`), such as none, for which `Base.under` gives `Base`.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S S' : Sig}
  {inv bi eq b1 b2 : Id}

/-! ## The truth of a predicate and of its encoding -/

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hs : S.asms = false) {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {k : Kind} {u : Bool}
  (h : Encodes N S Te true Γ p p' k u) {env env' : Env}
  (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
  (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
    lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
include hB hSo hF hs h hT hΓ

/-- The encoding of a term of the input that assumes no proposition has a value that relates to
that of the term, whatever answers both evaluations read. -/
theorem eval_fwd (qa qa' : Question → Bool) {n : Int} {v : Value}
    (e : eval_with O qa Ps true n env p = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧ eval_with O qa' P true m env' p' = .Ok v' := by
  rw [← Inox.FMono.feval_with] at e
  obtain ⟨v', m, _, hR, e'⟩ := (encodes_both (w := true) (A := Inox.FMono.asmW qa Ps)
    (A' := Inox.FMono.asmW qa' P) hB hSo hF (fun _ _ _ _ _ _ _ h => by cases h)
    nofun nofun (by simp [hs]) n.toNat h fun _ => rfl).1 env env' hT hΓ n (Int.self_le_toNat _) v e
  exact ⟨v', m, hR, by rw [← Inox.FMono.feval_with]; exact e' m (Int.le_refl _)⟩

/-- Its converse, where the term has a value, at some fuel, where its encoding does. -/
theorem eval_back (qa qa' : Question → Bool) {n : Int} {v' : Value}
    (e : eval_with O qa' P true n env' p' = .Ok v') :
    ∃ v m, eval_with O qa Ps true m env p = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  rw [← Inox.FMono.feval_with] at e
  have hA : AsmFwd true (Inox.FMono.asmW qa Ps) (Inox.FMono.asmW qa' P) O Ps P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [hs], nofun, nofun⟩
  obtain ⟨m, v, e'⟩ := (encodes_back_ev (w := true) (A := Inox.FMono.asmW qa Ps)
    (A' := Inox.FMono.asmW qa' P) (A2 := Inox.FMono.asmW qa' P) hB hSo hF hA (.refl _)
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [hs]⟩ n.toNat h ⟨.inr rfl, fun _ => rfl⟩).1
    env env' hT hΓ n (Int.self_le_toNat _) v' e
  exact ⟨v, m, by rw [← Inox.FMono.feval_with]; exact e',
    fwd_rel hB hSo hF hA (.refl _) h ⟨.inr rfl, fun _ => rfl⟩ hT hΓ e' e⟩

end

open Classical in
/-- A predicate of the input and what the encoder makes of it have the same truth, which is
well-founded. -/
theorem pred_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hs : S.asms = false) {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {u : Bool}
    (h : Encodes N S Te true Γ p p' .bool u) {env env' : Env}
    (hT : TysAt O N S.quant Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') :
    O.WF (.holds Ps env p) ∧ O.WF (.holds P env' p') ∧ O.holds Ps env p = O.holds P env' p' := by
  have hO := hB.sound
  -- the answers don't matter
  have eP : ∀ qa qa', (∃ n, eval_with O qa Ps true n env p = .Ok (.BoolV true)) ↔
      ∃ n, eval_with O qa' P true n env' p' = .Ok (.BoolV true) := fun qa qa' => by
    constructor
    · rintro ⟨n, e⟩
      obtain ⟨v', m, hR, e'⟩ := eval_fwd hB hSo hF hs h hT hΓ qa qa' e
      cases hR
      exact ⟨m, e'⟩
    · rintro ⟨n, e⟩
      obtain ⟨v, m, e', hR⟩ := eval_back hB hSo hF hs h hT hΓ qa qa' e
      cases hR
      exact ⟨m, e'⟩
  have vS : ∀ qa n v, eval_with O qa Ps true n env p = .Ok v → ∃ b, v = .BoolV b := fun qa n v e => by
    obtain ⟨_, _, hR, _⟩ := eval_fwd hB hSo hF hs h hT hΓ qa qa e
    cases hR
    exact ⟨_, rfl⟩
  have vP : ∀ qa n v, eval_with O qa P true n env' p' = .Ok v → ∃ b, v = .BoolV b := fun qa n v e => by
    obtain ⟨_, _, _, hR⟩ := eval_back hB hSo hF hs h hT hΓ qa qa e
    cases hR
    exact ⟨_, rfl⟩
  have rhs : ∀ (Q : Program) (env : Env) (p : Expr) (qa : Question → Bool),
      (∀ n v, eval_with O qa Q true n env p = .Ok v → ∃ b, v = .BoolV b) →
      O.rhsWith qa (.holds Q env p) =
        decide (∃ n, eval_with O qa Q true n env p = .Ok (.BoolV true)) := fun Q env p qa hv => by
    simp only [Oracle.rhsWith, decide_eq_decide]
    refine exists_congr fun n => ⟨fun ⟨w, hw⟩ => ?_, fun e => ⟨.BoolV true, by simp [e, value_holds_with]⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨b, rfl⟩ := hv n w hw.1
    have : b = true := by simpa [value_holds_with] using hw.2
    exact this ▸ hw.1
  have dS : ∀ qa, O.rhsWith qa (.holds Ps env p) =
      decide (∃ n, eval_with O O.answer P true n env' p' = .Ok (.BoolV true)) := fun qa => by
    rw [rhs _ _ _ _ (vS qa), decide_eq_decide]
    exact eP qa _
  have dP : ∀ qa, O.rhsWith qa (.holds P env' p') =
      decide (∃ n, eval_with O O.answer P true n env' p' = .Ok (.BoolV true)) := fun qa => by
    rw [rhs _ _ _ _ (vP qa), decide_eq_decide]
    exact (eP O.answer qa).symm.trans (eP O.answer O.answer)
  have hS := Oracle.Det.step fun qa (_ : O.Consistent qa) => dS qa
  have hP := Oracle.Det.step fun qa (_ : O.Consistent qa) => dP qa
  exact ⟨⟨_, hS⟩, ⟨_, hP⟩, (hO.det hS).trans (hO.det hP).symm⟩

/-! ## Signatures with other functions -/

/-- The signature with the functions, and the predicates of refined types, of another. -/
def Sig.under (S S' : Sig) : Sig :=
  { S with
    funs := S'.funs, unint := S'.unint, funsAt := S'.funsAt, flat := S'.flat
    flatFns := S'.flatFns, totalFns := S'.totalFns, asms := S'.asms, skips := S'.skips, total := S'.total, totalAt := S'.totalAt
    refine := S'.refine, oneWay := S'.oneWay }

/-- Values without functions relate alike in signatures with the same constructors. -/
theorem rel_ctors (h1 : S'.ctors = S.ctors) (h2 : S'.pctors = S.pctors) (h3 : S'.foElem = S.foElem)
    (h4 : S'.keyTy = S.keyTy) {A : Id → Bool} (hA : S.fo A)
    {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S k v v') :
    foKind A k = true → Rel O P N R E T0 S' k v v' := by
  induction h with
  | elem i v v' h => exact fun _ => .elem i v v' h
  | int n => exact fun _ => .int n
  | bool b => exact fun _ => .bool b
  | bag i t xs c args hxs henc hc ht hto hfo => exact fun _ => .bag i t xs c args hxs henc hc ht hto (h3 ▸ hfo)
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [foKind, foKinds, Bool.and_eq_true] at hk ihr
    exact .tupleCons (ih hk.1) (ihr hk.2)
  | adt h _ htps ih => exact fun hk => .adt (h1 ▸ h) (ih (hA.1 _ _ _ h hk).1) htps
  | closure | const => intro hk; simp [foKind] at hk
  | prim c v h => exact fun _ => .prim c v h
  | other a n => exact fun _ => .other a n
  | app h _ htps hnb ih =>
    intro hk
    simp only [foKind, Bool.and_eq_true] at hk
    refine .app (h2 ▸ h) (ih ?_) htps hnb
    simp only [foKind, substFields_snd]
    exact foKinds_subst hk.2 _ (hA.2 _ _ _ h hk.1).1
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hkk ihk ihw ihd =>
    intro hk
    simp only [foKind, Bool.and_eq_true] at hk
    exact .map kt kt' vt vt' xs xs' d d' hl (fun k w k' w' hm => ihk k w k' w' hm hk.1)
      (fun k w k' w' hm => ihw k w k' w' hm hk.2) (ihd hk.2) hkt hvt (h4 ▸ hkk)
  | set t t' xs xs' hl _ ht ih =>
    exact fun hk => .set t t' xs xs' hl (fun x x' hm => ih x x' hm hk) ht
  | prop => intro hk; simp [foKind] at hk

/-- Variables of values without functions relate alike in signatures with the same constructors. -/
theorem relEnv_ctors (h1 : S'.ctors = S.ctors) (h2 : S'.pctors = S.pctors) (h3 : S'.foElem = S.foElem)
    (h4 : S'.keyTy = S.keyTy) {Γ : List (Id × Kind)}
    (hΓ : ∀ y ky, Γ.lookup y = some ky → Fo S ky) {vars vars' : List Binding}
    (h : RelEnv O P N R E T0 S Γ vars vars') : RelEnv O P N R E T0 S' Γ vars vars' := fun y ky hy =>
  let ⟨w, w', e1, e2, hr⟩ := h y ky hy
  let ⟨_, hA, hk, _⟩ := hΓ y ky hy
  ⟨w, w', e1, e2, rel_ctors h1 h2 h3 h4 hA hr hk⟩

/-- Values without functions relate alike whatever the functions of the signature. -/
theorem rel_under_iff {A : Id → Bool} (hA : S.fo A) {k : Kind} (hk : foKind A k = true) {v v' : Value} :
    Rel O P N R E T0 S k v v' ↔ Rel O P N R E T0 (S.under S') k v v' :=
  ⟨fun h => rel_ctors (S := S) (S' := S.under S') rfl rfl rfl rfl hA h hk,
    fun h => rel_ctors (S := S.under S') (S' := S) rfl rfl rfl rfl hA h hk⟩

/-- What the theorems assume of the programs doesn't depend on the functions of the signature, where the
elements of bags have no functions, but for the predicates of refined types. -/
theorem Base.under (hB : Base O Ps P N R E T0 S inv bi eq b1 b2)
    (hE : ∀ i, S.foElem i = true → Fo S (S.elemKind i))
    (hr : ∀ Te Γ k x p p', S'.refine Te Γ k x p p' → ∀ tys tys', TysAt O N S.quant Te T0 tys tys' →
      ∀ vars vars', RelEnv O P N R E T0 (S.under S') Γ vars vars' → ∀ v v', Rel O P N R E T0 (S.under S') k v v' →
        O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
        O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
        O.holds Ps (.Env tys (.Binding x v :: vars)) p =
          O.holds P (.Env tys' (.Binding x v' :: vars')) p') :
    Base O Ps P N R E T0 (S.under S') inv bi eq b1 b2 :=
  { hB with
    kindR := fun i hi v v' h => let ⟨_, hA, hk, _⟩ := hE i hi; hB.kindR i hi v v' ((rel_under_iff hA hk).2 h)
    relK := fun i hi v v' h => let ⟨_, hA, hk, _⟩ := hE i hi; (rel_under_iff hA hk).1 (hB.relK i hi v v' h)
    keyK := fun k ⟨A, hA, hk, hF⟩ => by
      obtain ⟨E', h⟩ := hB.keyK k ⟨A, hA, hk, hF⟩
      refine ⟨E', ?_⟩
      have e : Dom (Rel O P N R E T0 (S.under S') k) = Dom (Rel O P N R E T0 S k) := by
        funext v
        exact propext (exists_congr fun v' => (rel_under_iff (S := S) hA hk).symm)
      rw [e]
      exact h
    quot := (hB.quot.mono fun s hs _ _ h =>
      let ⟨_, hA, hk, _⟩ := hB.quotFo s hs; (rel_under_iff hA hk).2 h).sig (fun _ => rfl) fun _ h => h
    keyMaps := hB.keyMaps.mono (fun _ h => h) (fun _ _ h => h) fun _ ⟨_, hA, hk, _⟩ _ ⟨v', h⟩ =>
      ⟨v', (rel_under_iff (S := S) hA hk).2 h⟩
    refined := hr }

/-- The predicate `p` on `x`, a value of the kind `k` without functions, and what the encoder makes of
it, `p'`, for a signature `S` whose functions are defined in the programs (`Funs`). -/
def PredEnc (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (k : Kind) (x : Id) (p p' : Expr) : Prop :=
  Fo S k ∧ ∃ u, Encodes N S Te true (fun y => if y = x then some k else none) p p' .bool u

/-- The predicate `p` on `x`, a value of the kind `k` without functions, which may mention the variables of
`Γ`, of kinds without functions too, and what the encoder makes of it, `p'`, for a signature `S` whose functions
are defined in the programs (`Funs`). -/
def PredEncIn (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (Γ : List (Id × Kind)) (k : Kind) (x : Id)
    (p p' : Expr) : Prop :=
  Fo S k ∧ (∀ y ky, Γ.lookup y = some ky → Fo S ky) ∧
    ∃ u, Encodes N S Te true (fun y => ((x, k) :: Γ).lookup y) p p' .bool u

/-- The predicates of refined types of a signature that may mention the variables before their own are as
`Base` assumes them where they are encodings for the signature with other functions, those of `S'`. -/
theorem refinedIn_of (hB : Base O Ps P N R E T0 (S.under S') inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 (S.under S')) (hs : S'.asms = false) {Te : Nat → Ty → Prop} {Γ : List (Id × Kind)}
    {k : Kind} {x : Id} {p p' : Expr} (h : PredEncIn N (S.under S') Te Γ k x p p')
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') (vars vars' : List Binding)
    (hΓ : RelEnv O P N R E T0 S Γ vars vars') {v v' : Value} (hv : Rel O P N R E T0 S k v v') :
    O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p' := by
  obtain ⟨⟨A, hA, hk, -⟩, hΓk, u, h⟩ := h
  have hΓ' := (relEnv_ctors (S := S) (S' := S.under S') rfl rfl rfl rfl hΓk hΓ).cons (x := x)
    ((rel_under_iff (S := S) hA hk).1 hv)
  exact pred_alike hB hSo hF hs h
    (by simpa [env_types] using (show TysAt O N (S.under S').quant Te T0 tys tys' from hT)) hΓ'

/-- The predicates of refined types of a signature are as `Base` assumes them where they are encodings
for the signature with other functions, those of `S'`. -/
theorem refined_of (hB : Base O Ps P N R E T0 (S.under S') inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 (S.under S')) (hs : S'.asms = false) {Te : Nat → Ty → Prop} {k : Kind} {x : Id} {p p' : Expr}
    (h : PredEnc N (S.under S') Te k x p p') {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') (vars vars' : List Binding) {v v' : Value}
    (hv : Rel O P N R E T0 S k v v') :
    O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
      O.holds Ps (.Env tys (.Binding x v :: vars)) p =
        O.holds P (.Env tys' (.Binding x v' :: vars')) p' := by
  obtain ⟨⟨A, hA, hk, -⟩, u, h⟩ := h
  refine pred_alike hB hSo hF hs h (by simpa [env_types] using (show TysAt O N (S.under S').quant Te T0 tys tys' from hT)) fun y ky hy => ?_
  split at hy
  · next e =>
    cases hy
    exact ⟨v, v', by simp [env_vars, lookup_var, e], by simp [env_vars, lookup_var, e],
      (rel_under_iff (S := S) hA hk).1 hv⟩
  · cases hy

/-! ## The invariants of sorts -/

/-- The signature with the functions of another, without quantifiers over the types of elements and without
predicates of refined types. -/
def Sig.bare (S S' : Sig) : Sig :=
  { S.under S' with
    quant := fun _ => false
    refine := fun _ _ _ _ _ _ => False
    drop := none
    dropTys := fun _ => false
    erased := fun _ => false }

/-- What the theorems assume of the programs for a signature without quantifiers over the types of
elements asks nothing of the typing of the values of these types. -/
theorem BaseCore.bare (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
    (hE : ∀ i, S.foElem i = true → Fo S (S.elemKind i)) :
    Base O Ps P N R E T0 (S.bare S') inv bi eq b1 b2 :=
  have iff : ∀ {k v v'}, Fo S k → (Rel O P N R E T0 S k v v' ↔ Rel O P N R E T0 (S.bare S') k v v') :=
    fun ⟨_, hA, hk, _⟩ => ⟨fun h => rel_ctors (S := S) (S' := S.bare S') rfl rfl rfl rfl hA h hk,
      fun h => rel_ctors (S := S.bare S') (S' := S) rfl rfl rfl rfl hA h hk⟩
  { hB with
    keyMaps := hB.keyMaps.mono (fun _ h => h) (fun _ _ h => h) fun _ hk _ ⟨v', h⟩ => ⟨v', (iff hk).2 h⟩
    drop := fun _ h => nomatch h
    erasedFns := fun _ h => nomatch h
    dropKey := fun _ h => nomatch h
    kindR := fun i hi v v' h => hB.kindR i hi v v' ((iff (hE i hi)).2 h)
    relK := fun i hi v v' h => (iff (hE i hi)).1 (hB.relK i hi v v' h)
    keyK := fun k hk => by
      obtain ⟨E', h⟩ := hB.keyK k hk
      refine ⟨E', ?_⟩
      have e : Dom (Rel O P N R E T0 (S.bare S') k) = Dom (Rel O P N R E T0 S k) := by
        funext v
        exact propext (exists_congr fun v' => (iff hk).symm)
      rw [e]
      exact h
    quot := (hB.quot.mono fun s hs _ _ h => (iff (hB.quotFo s hs)).2 h).sig (fun _ => rfl) fun _ h => h
    typed := fun _ h => by cases h
    inhab := fun _ h => by cases h
    quantFo := fun _ h => by cases h
    refined := fun _ _ _ _ _ _ h => h.elim }

/-- A predicate on values without functions and what the encoder makes of it have the same truth on values that
relate, which is well-founded. -/
theorem ref_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
    (hE : ∀ i, S.foElem i = true → Fo S (S.elemKind i)) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 (S.bare S')) (hs : (S.bare S').asms = false) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N S.quant Te T0 tys tys') {k : Kind} {x : Id} {p p' : Expr}
    (h : PredEnc N (S.bare S') Te k x p p') (vars vars' : List Binding)
    {v v' : Value} (hv : Rel O P N R E T0 S k v v') :
    O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
        O.holds Ps (.Env tys (.Binding x v :: vars)) p = O.holds P (.Env tys' (.Binding x v' :: vars')) p' := by
  obtain ⟨⟨A, hA, hk, -⟩, u, h⟩ := h
  exact pred_alike (env := .Env tys (.Binding x v :: vars)) (env' := .Env tys' (.Binding x v' :: vars'))
    (hB.bare (S' := S') hE) hSo hF hs h hT.weak fun y ky hy => by
      split at hy
      · next e =>
        cases hy
        exact ⟨v, v', by simp [env_vars, lookup_var, e], by simp [env_vars, lookup_var, e],
          rel_ctors (S := S) (S' := S.bare S') rfl rfl rfl rfl hA hv hk⟩
      · cases hy

/-- The call of the invariant `g` on the value of `x`, at the type arguments `tps`. -/
def invCall (g : Id) (tps : List Ty) (x : Id) : Expr := .FunctionInvocation g tps [.Variable x]

/-- An invariant holds of a value where its call on it does. -/
theorem rhs_inv (Q : Program) (g : Id) (tps : List Ty) (tenv : List TypeBinding) (v : Value) (x : Id)
    (qa : Question → Bool) : O.rhsWith qa (.invariant_holds Q g tps tenv v) =
      O.rhsWith qa (.holds Q (.Env tenv [.Binding x v]) (invCall g tps x)) := by
  have e : ∀ n, eval_with O qa Q true n (.Env tenv [.Binding x v]) (invCall g tps x) =
      call_with O qa Q true n g tps tenv [v] := fun n => by
    simp only [invCall, eval_with, eval_list_with, env_vars, env_types, lookup_var, dite_true]
  simp only [Oracle.rhsWith, decide_eq_decide]
  exact exists_congr fun n => by rw [e n]

/-- The invariant of a sort of the input, which is a function of a signature, and what the encoder makes of it
have the same truth on values that relate, which is well-founded. -/
theorem inv_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
    (hE : ∀ i, S.foElem i = true → Fo S (S.elemKind i)) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 (S.bare S')) (hs : (S.bare S').asms = false) {Te : Nat → Ty → Prop} (hTe : ∀ i T, Te i T → O.resolve [] T = T0 i)
    {k : Kind} {x g : Id} {tps : List Ty}
    (h : PredEnc N (S.bare S') Te k x (invCall g tps x) (invCall g (encTys N tps) x)) {v v' : Value}
    (hv : Rel O P N R E T0 S k v v') :
    O.WF (.invariant_holds Ps g tps [] v) ∧ O.WF (.invariant_holds P g (encTys N tps) [] v') ∧
      O.invariant_holds Ps g tps [] v = O.invariant_holds P g (encTys N tps) [] v' := by
  obtain ⟨⟨β, w⟩, ⟨γ, w'⟩, e⟩ := ref_alike hB hE hSo hF hs (.exact hB.sound hB.erased hTe (TysRel.nil N)) h [] [] hv
  have d := w.of_rhs (rhs_inv Ps g tps [] v x)
  have d' := w'.of_rhs (rhs_inv P g (encTys N tps) [] v' x)
  exact ⟨⟨β, d⟩, ⟨γ, d'⟩, ((hB.sound.det d).trans (hB.sound.det w).symm).trans
    (e.trans ((hB.sound.det w').trans (hB.sound.det d').symm))⟩

end Inox.Encoded
