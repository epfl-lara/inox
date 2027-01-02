/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.AcceptsProps
public import Inox.Lowered.Conjuncts
import all Inox.Semantics

@[expose] public section

/-!
# The lowering of the constraints is total on the typed ones

`lowerC` gives the conjunct of the query that the constraints of an input are lowered to: the first
constraint (`lowerProp`) under the assumptions of the typings and of the other constraints
(`lowerAsms`). `lowerC_accepts` says that it gives one, whatever the reading of the query that it is
given (`rf`, `rc`), where the assumptions are typed Booleans (`WT`) and the first constraint is a
typed Boolean, a quantifier of a well-formed proposition (`WP`) over names that `bn` gives and that
are new, or a conjunction of these (`HC`).

Like `lower_accepts`, it gives the fuel from which on the lowering gives the conjunct: the checks
lower at the fuel 1000, which the theorems on the link take as the premise `gapFuel`.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The head of the constraint `e` is one that `lowerHolds` lowers as a Boolean (`lowerBool`): no
quantifier, negation of a proposition, conjunction of propositions, assumption, or call of a
function that the lowering inlines whose body is a quantifier. -/
def plainHead (S : LSig) : Expr → Bool
  | .Forall _ _ | .PropNot _ | .PropAnd _ | .Assume _ _ | .PropAssume _ _ => false
  | .FunctionInvocation f _ _ => match S.inl f, S.inlT f with
    | some (_, .Forall _ _), some _ => false
    | _, _ => true
  | _ => true

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {M : List (Id × List Ty × Id)}
  {rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
  {rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr}
  {bn : Expr → Option (List Id)} {bl : Expr → Bool}
  {wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK)}

theorem lowerHolds_plain {n : Nat} {Γ : Id → Option (Expr × LK)} {e : Expr} (h : plainHead S e = true) :
    lowerHolds S lc M rf rc bn bl wx n Γ e = lowerBool S lc bl n Γ e := by
  cases e with
  | FunctionInvocation f tps es =>
    simp only [plainHead] at h
    simp only [lowerHolds]
    split <;> simp_all
  | _ => first | rfl | simp [plainHead] at h

theorem lowerProp_plain {n : Nat} {Γ : Id → Option (Expr × LK)} {e : Expr} (h : plainHead S e = true) :
    lowerProp S lc M rf rc bn bl wx n Γ e = lowerBool S lc bl n Γ e := by
  have : lowerProp S lc M rf rc bn bl wx n Γ e = lowerHolds S lc M rf rc bn bl wx n Γ e := by
    cases e <;> first | rfl | simp [plainHead] at h
  rw [this, lowerHolds_plain h]

/-- A Boolean of the kind `.bool` lowers at any kind. -/
theorem atK_bool_any (e : Expr) : atK (some (e, .bool)) .any = some e := by
  simp [atK, Sub]

/-- The kind of the Booleans. -/
theorem kindAt_bool : S.kindAt .BooleanType = some .bool := by
  simp [LSig.kindAt, instTy, kindOfTy]

/-- A typed Boolean lowers at any kind, with enough fuel. -/
theorem lowers_boolAny {Δ : Id → Option Ty} {e : Expr} (h : WT S lc Δ e .BooleanType) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ n, N ≤ n → ∃ e', atK (lower S lc n Γ e) .any = some e' := by
  obtain ⟨N, hN⟩ := (lower_accepts (L := lower S lc) h _ kindAt_bool).1
  refine ⟨N, fun Γ hΓ n hn => ?_⟩
  obtain ⟨e', he⟩ := hN Γ hΓ n hn
  exact ⟨e', by rw [he]; exact atK_bool_any e'⟩

/-- **The assumptions lower**: those of typed Booleans. -/
theorem lowerAsms_accepts {Δ : Id → Option Ty} :
    ∀ {ps : List Expr}, (∀ p ∈ ps, WT S lc Δ p .BooleanType) →
      ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ n, N ≤ n → ∃ ps', lowerAsms S lc n Γ ps = some ps'
  | [], _ => ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | p :: ps, h => by
    obtain ⟨N, hN⟩ := lowers_boolAny (h p (by simp))
    obtain ⟨M, hM⟩ := lowerAsms_accepts (ps := ps) fun q hq => h q (by simp [hq])
    refine ⟨N + M, fun Γ hΓ n hn => ?_⟩
    obtain ⟨p', hp⟩ := hN Γ hΓ n (by omega)
    obtain ⟨ps', hps⟩ := hM Γ hΓ n (by omega)
    exact ⟨(asmOf p').toList ++ ps', by simp [lowerAsms, hp, hps]⟩

/-- A typed Boolean that `bl` accepts lowers as a Boolean. -/
theorem lowerBool_accepts {Δ : Id → Option Ty} {e : Expr} (hb : bl e = true) (h : WT S lc Δ e .BooleanType) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ n, N ≤ n → ∃ e', lowerBool S lc bl n Γ e = some e' := by
  obtain ⟨N, hN⟩ := lowers_boolAny h
  exact ⟨N, fun Γ hΓ n hn => by simpa [lowerBool, hb] using hN Γ hΓ n hn⟩

/-- `(param_ids ps).length = ps.length`. -/
theorem param_ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

/-- The constraint `e` is one that `lowerHolds` lowers, under quantifiers over the parameters `B` whose
names are of `Q`: a typed Boolean that `bl` accepts, or a quantifier over types that Logos has, whose
parameters the names that `bn` gives it stand for, and whose body is a well-formed proposition. -/
inductive HC (S : LSig) (lc : List Param → Expr → Option Id) (bn : Expr → Option (List Id))
    (bl : Expr → Bool) (Q : Id → Prop) : (Id → Option Ty) → List Id → Expr → Prop
  | bool {Δ B e} (hd : plainHead S e = true) (hb : bl e = true) (h : WT S lc Δ e .BooleanType) :
      HC S lc bn bl Q Δ B e
  | all {Δ B ps b xs ks gs} (hx : bn (.Forall ps b) = some xs) (gapL : S.loose = false)
      (gapTy : quantKs S ps (S.quantParams ps xs) = some (ks, gs)) (sigK : ParamKinds S ps ks)
      (hl : (param_ids (S.quantParams ps xs)).length = ps.length)
      (hn : (param_ids (S.quantParams ps xs)).Nodup)
      (hq : ∀ x ∈ param_ids (S.quantParams ps xs), Q x ∧ x ∉ B)
      (hb : WP S lc Q (bindPs Δ ps) (param_ids (S.quantParams ps xs) ++ B) b) :
      HC S lc bn bl Q Δ B (.Forall ps b)

/-- What `lowerHolds` lowers, with enough fuel. -/
def HoldsLw (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool)
    (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (Q : Id → Prop) (Δ : Id → Option Ty) (B : List Id) (e : Expr) : Prop :=
  ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ n, N ≤ n →
    ∃ e', lowerHolds S lc M rf rc bn bl wx n Γ e = some e'

/-- **The constraints of `HC` lower**, whatever `rf` reads off the query. -/
theorem lowerHolds_accepts {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id} {e : Expr}
    (h : HC S lc bn bl Q Δ B e) : HoldsLw S lc M rf rc bn bl wx Q Δ B e := by
  cases h with
  | bool hd hb h =>
    obtain ⟨N, hN⟩ := lowerBool_accepts hb h
    exact ⟨N, fun Γ hΓ _ n hn => by rw [lowerHolds_plain hd]; exact hN Γ hΓ n hn⟩
  | @all ps b xs ks gs hx hL hks hK hl hn hq hb =>
    obtain ⟨N, hN⟩ := lower_accepts_prop hb
    refine ⟨N, fun Γ hΓ hf n hn' => ?_⟩
    obtain ⟨h1, h2⟩ := freshOut_foralls hl hK hΓ hn hq hf
    obtain ⟨b', hb'⟩ := hN _ h1 h2 n hn'
    have hfa : lowerForall S lc n Γ ps b xs = some (.Forall (S.quantParams ps xs)
        (quantBody (Inox.FMono.propForm b) (guardsE (param_ids (S.quantParams ps xs)) gs) b')) := by
      simp only [lowerForall, hL, Bool.false_eq_true, ite_false, hks, hb', Option.map_some]
    cases hr : rf Γ ps b xs with
    | some q => exact ⟨assumeQ q, by simp [lowerHolds, hx, hr]⟩
    | none => exact ⟨assumeQ (.Forall (S.quantParams ps xs)
        (quantBody (Inox.FMono.propForm b) (guardsE (param_ids (S.quantParams ps xs)) gs) b')),
        by simp [lowerHolds, hx, hr, hfa]⟩

/-- The lowerings of the operands of a conjunction of constraints of `HC`. -/
theorem lowerPropHoldsList_accepts {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id} :
    ∀ {es : List Expr}, (∀ e ∈ es, HC S lc bn bl Q Δ B e) →
      ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ n, N ≤ n →
        ∃ es', lowerPropHoldsList S lc M rf rc bn bl wx n Γ es = some es'
  | [], _ => ⟨0, fun _ _ _ _ _ => ⟨[], rfl⟩⟩
  | e :: es, h => by
    obtain ⟨N, hN⟩ := (lowerHolds_accepts (h e (by simp)) : HoldsLw S lc M rf rc bn bl wx Q Δ B e)
    obtain ⟨K, hK⟩ := lowerPropHoldsList_accepts (es := es) fun q hq => h q (by simp [hq])
    refine ⟨N + K, fun Γ hΓ hf n hn => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ hf n (by omega)
    obtain ⟨es', hes⟩ := hK Γ hΓ hf n (by omega)
    exact ⟨flatPropAnd e e' ++ es', by simp [lowerPropHoldsList, he, hes]⟩

/-- The first constraint is one of `HC`, or a conjunction of such. -/
inductive HCP (S : LSig) (lc : List Param → Expr → Option Id) (bn : Expr → Option (List Id))
    (bl : Expr → Bool) (Q : Id → Prop) (Δ : Id → Option Ty) (B : List Id) : Expr → Prop
  | one {e} (h : HC S lc bn bl Q Δ B e) : HCP S lc bn bl Q Δ B e
  | and {es} (h : ∀ e ∈ es, HC S lc bn bl Q Δ B e) : HCP S lc bn bl Q Δ B (.PropAnd es)

/-- A constraint of `HC` is no conjunction of propositions. -/
theorem HC.not_and {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id} {es : List Expr}
    (h : HC S lc bn bl Q Δ B (.PropAnd es)) : False := by
  cases h with
  | bool hd => simp [plainHead] at hd

/-- **The first constraint lowers** (`lowerProp`). -/
theorem lowerProp_accepts {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id} {e : Expr}
    (h : HCP S lc bn bl Q Δ B e) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ n, N ≤ n →
      ∃ e', lowerProp S lc M rf rc bn bl wx n Γ e = some e' := by
  cases h with
  | and h =>
    obtain ⟨N, hN⟩ := lowerPropHoldsList_accepts (M := M) (rf := rf) (rc := rc) (wx := wx) h
    refine ⟨N, fun Γ hΓ hf n hn => ?_⟩
    obtain ⟨es', hes⟩ := hN Γ hΓ hf n hn
    exact ⟨.And es', by simp [lowerProp, hes]⟩
  | one h =>
    obtain ⟨N, hN⟩ := (lowerHolds_accepts h : HoldsLw S lc M rf rc bn bl wx Q Δ B e)
    refine ⟨N, fun Γ hΓ hf n hn => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ hf n hn
    refine ⟨e', ?_⟩
    have : lowerProp S lc M rf rc bn bl wx n Γ e = lowerHolds S lc M rf rc bn bl wx n Γ e := by
      cases e
      case PropAnd es => exact (h.not_and).elim
      all_goals rfl
    rw [this, he]

/-- **The constraints of an input lower to a conjunct of the query** (`lowerC`): where the first is
of `HCP` and the typings and the other constraints are typed Booleans, `lowerC` gives a conjunct from
some fuel on, whatever it reads off the query. -/
theorem lowerC_accepts {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id} {c : Expr}
    {guards cs : List Expr} (hc : HCP S lc bn bl Q Δ B c)
    (hg : ∀ p ∈ guards ++ cs, WT S lc Δ p .BooleanType) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ n, N ≤ n →
      ∃ c', lowerC S lc M rf rc bn bl wx n Γ guards (c :: cs) = some c' := by
  obtain ⟨N, hN⟩ := lowerProp_accepts (M := M) (rf := rf) (rc := rc) (wx := wx) hc
  obtain ⟨K, hK⟩ := lowerAsms_accepts hg
  refine ⟨N + K, fun Γ hΓ hf n hn => ?_⟩
  obtain ⟨c', hc'⟩ := hN Γ hΓ hf n (by omega)
  obtain ⟨as, has⟩ := hK Γ hΓ n (by omega)
  exact ⟨as.foldr .Assume c', by simp [lowerC, hc', has]⟩

end

end Inox.Lowered
