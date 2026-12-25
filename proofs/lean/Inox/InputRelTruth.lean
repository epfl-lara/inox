/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelQuant
public import Inox.InputNormEval
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputRel
import all Inox.InputNormEval
import all Inox.InputEval

@[expose] public section

/-!
# The truth of propositions up to the relation of values

The steps of `InputNormTruth` for `TSimR`: a leaf holds as its value does, which is a related
Boolean or a related proposition (`TBodiesR`, with one unit of fuel less); quantifiers hold as
the assignments say (`AsmR`); the connectives hold as their operands do; and the extensional
comparisons hold as the Boolean ones of related values, where `value_eq` agrees with extensional
equality on the source's side and the oracle answers related values alike (`RespR`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval

section
variable (R : Expr → Expr → Prop) (As As' : Asm) (O : Oracle) (P P' : Program)

/-- At the fuel `fuel`, the propositions that related values hold have the same truth. -/
def TBodiesR (fuel : Int) : Prop :=
  ∀ t t', R t t' → Inox.FMono.propForm t = true →
    Inox.FMono.propForm t' = true ∧ TSimR R As As' O P P' fuel t t'

/-- Where the source's assumptions give a quantifier a truth in an environment, the target's
give its translation the same truth in each related one. -/
def FaR (ps : List Param) (b b' : Expr) : Prop :=
  ∀ env env' r, REnv R env env' → As env ps b = some r → As' env' ps b' = some r

end

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program} {fuel : Int}

theorem rtsim_leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
    (hs : SimR R As As' O P P' fuel a a') (hT : 0 < fuel → TBodiesR R As As' O P P' (fuel - 1)) :
    TSimR R As As' O P P' fuel a a' := by
  intro env env' b he h
  rw [ftruth_leaf a ha] at h
  rw [ftruth_leaf a' ha']
  unfold leafTruth at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨w', e, hw⟩ := hs env env' w he hv
  rw [e]
  cases w with
  | BoolV x => rw [hw.bool]; exact h
  | PropV t penv =>
    cases hw with
    | scalar hsc => cases hsc
    | prop ht hpe =>
      by_cases hf : fuel ≤ 0
      · simp only [hf, ↓reduceDIte] at h; cases h
      simp only [hf, ↓reduceDIte] at h ⊢
      by_cases hp : Inox.FMono.propForm t = true
      · obtain ⟨hp', hts⟩ := hT (by omega) _ _ ht hp
        simp only [hp, ↓reduceIte] at h
        simp only [hp', ↓reduceIte]
        exact hts _ _ b hpe h
      · simp only [hp] at h; cases h
  | _ => cases h

theorem rtsim_Forall {ps : List Param} {b b' : Expr} (h : FaR R As As' ps b b') :
    TSimR R As As' O P P' fuel (.Forall ps b) (.Forall ps b') := by
  intro env env' r he hr
  rw [ftruthA] at hr ⊢
  rcases e : As env ps b with _ | x <;> simp only [e] at hr
  · cases hr
  · cases hr; rw [h env env' _ he e]

theorem rtsim_all {env env' : Env} (he : REnv R env env') : ∀ {es es' : List Expr},
    Trs (TSimR R As As' O P P' fuel) es es' → ∀ {b : Bool},
      ftruth_allA As noGraph O P fuel env es = .Ok b →
        ftruth_allA As' noGraph O P' fuel env' es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_allA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_allA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env env' b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact rtsim_all he hs hv
      · simp only [e] at hv ⊢
        exact hv
    · cases hv
    · cases hv

theorem rtsim_any {env env' : Env} (he : REnv R env env') : ∀ {es es' : List Expr},
    Trs (TSimR R As As' O P P' fuel) es es' → ∀ {b : Bool},
      ftruth_anyA As noGraph O P fuel env es = .Ok b →
        ftruth_anyA As' noGraph O P' fuel env' es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_anyA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_anyA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env env' b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [e] at hv ⊢
        exact rtsim_any he hs hv
    · cases hv
    · cases hv

theorem rtsim_PropAnd {es es' : List Expr} (h : Trs (TSimR R As As' O P P' fuel) es es') :
    TSimR R As As' O P P' fuel (.PropAnd es) (.PropAnd es') := by
  intro env env' b he hb
  rw [ftruthA] at hb ⊢
  exact rtsim_all he h hb

theorem rtsim_PropOr {es es' : List Expr} (h : Trs (TSimR R As As' O P P' fuel) es es') :
    TSimR R As As' O P P' fuel (.PropOr es) (.PropOr es') := by
  intro env env' b he hb
  rw [ftruthA] at hb ⊢
  exact rtsim_any he h hb

theorem rtsim_PropNot {a a' : Expr} (h : TSimR R As As' O P P' fuel a a') :
    TSimR R As As' O P P' fuel (.PropNot a) (.PropNot a') := by
  intro env env' b he hb
  rw [ftruthA] at hb ⊢
  split at hb
  · next x hx => rw [h env env' x he hx]; exact hb
  · cases hb
  · cases hb

theorem rtsim_PropImplies {a a' b b' : Expr} (h1 : TSimR R As As' O P P' fuel a a')
    (h2 : TSimR R As As' O P P' fuel b b') :
    TSimR R As As' O P P' fuel (.PropImplies a b) (.PropImplies a' b') := by
  intro env env' r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env env' x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h2 env env' r he hr
    · simp only [e] at hr ⊢
      exact hr
  · cases hr
  · cases hr

theorem rtsim_PropEquals {a a' b b' : Expr} (h1 : TSimR R As As' O P P' fuel a a')
    (h2 : TSimR R As As' O P P' fuel b b') :
    TSimR R As As' O P P' fuel (.PropEquals a b) (.PropEquals a' b') := by
  intro env env' r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env env' x he hx]
    split at hr
    · next y hy => simp only [h2 env env' y he hy]; exact hr
    · cases hr
    · cases hr
  · cases hr
  · cases hr

theorem rtsim_PropIf {i i' a a' b b' : Expr} (h0 : TSimR R As As' O P P' fuel i i')
    (h1 : TSimR R As As' O P P' fuel a a') (h2 : TSimR R As As' O P P' fuel b b') :
    TSimR R As As' O P P' fuel (.PropIf i a b) (.PropIf i' a' b') := by
  intro env env' r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h0 env env' x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h1 env env' r he hr
    · simp only [e] at hr ⊢
      exact h2 env env' r he hr
  · cases hr
  · cases hr

/-- An extensional equality is simulated by the Boolean equality of related operands where
`value_eq` agrees with extensional equality on the source's values. -/
theorem rtsim_ExtEquals (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b')
    (hag : ExtAgree As O P a b) :
    TSimR R As As' O P P' fuel (.ExtEquals a b) (.Equals a' b') := by
  intro env env' r he hr
  rw [ftruthA] at hr
  rcases hva : fevalA As noGraph O P fuel env a with va | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  rcases hvb : fevalA As noGraph O P fuel env b with vb | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    obtain ⟨va', ea, ra⟩ := ha env env' va he hva
    obtain ⟨vb', eb, rb⟩ := hb env env' vb he hvb
    rw [fevalA, ea, eb]
    simp only [hN.value_eq _ _ _ _ _ _ ra rb (hag fuel env va vb hva hvb)]
  · cases hr

theorem rtsim_ExtElementOfSet (hN : RespR R O P P') {e e' t t' : Expr}
    (he : SimR R As As' O P P' fuel e e') (ht : SimR R As As' O P P' fuel t t')
    (hag : ExtMemAgree As O P e t) :
    TSimR R As As' O P P' fuel (.ExtElementOfSet e t) (.ElementOfSet e' t') := by
  intro env env' r hE hr
  rw [ftruthA] at hr
  rcases hv : fevalA As noGraph O P fuel env e with v | _ | _ <;> simp only [hv] at hr <;>
    try cases hr
  rcases hs : fevalA As noGraph O P fuel env t with u | _ | _ <;> simp only [hs] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  rename_i k xs
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    obtain ⟨v', ev, rv⟩ := he env env' v hE hv
    obtain ⟨u', eu, ru⟩ := ht env env' _ hE hs
    cases ru with
    | scalar hsc => cases hsc
    | set rxs =>
      rw [fevalA, ev, feval_setA, eu]
      simp only [set_elems, hN.set_contains _ _ _ _ _ _ rxs rv (hag fuel env v k xs hv hs)]
  · cases hr

theorem rtsim_ExtSubsetOf (hN : RespR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b')
    (hag : ExtSubAgree As O P a b) :
    TSimR R As As' O P P' fuel (.ExtSubsetOf a b) (.SubsetOf a' b') := by
  intro env env' r hE hr
  rw [ftruthA] at hr
  rcases hva : fevalA As noGraph O P fuel env a with u | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  rename_i k1 xs
  rcases hvb : fevalA As noGraph O P fuel env b with w | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  cases w <;> simp only at hr <;> try cases hr
  rename_i k2 ys
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    obtain ⟨u', eu, ru⟩ := ha env env' _ hE hva
    obtain ⟨w', ew, rw'⟩ := hb env env' _ hE hvb
    cases ru with
    | scalar hsc => cases hsc
    | set rxs =>
    cases rw' with
    | scalar hsc => cases hsc
    | set rys =>
      rw [fevalA, feval_setA, eu, feval_setA, ew]
      simp only [set_elems, hN.subset _ _ _ _ _ _ rxs rys (hag fuel env k1 xs k2 ys hva hvb)]
  · cases hr

end
/-- The oracle decides the extensional comparisons of related values in `P'` as those of the
values in `P`, where it decides the latter. -/
structure ExtR (R : Expr → Expr → Prop) (O : Oracle) (P P' : Program) : Prop where
  ext_equal : ∀ a a' b b', RV R a a' → RV R b b' →
    (O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b)) →
    (O.Det (.ext_equal P' a' b') (O.ext_equal P' a' b') ∨ O.WFC (.ext_equal P' a' b')) ∧
      O.ext_equal P' a' b' = O.ext_equal P a b
  member : ∀ xs xs' a a', RVs R xs xs' → RV R a a' → ExtMemDet O P xs a →
    ExtMemDet O P' xs' a' ∧ ext_member O P' xs' a' = ext_member O P xs a
  subset : ∀ xs xs' ys ys', RVs R xs xs' → RVs R ys ys' → ExtSubDet O P xs ys →
    ExtSubDet O P' xs' ys' ∧ ext_subset O P' xs' ys' = ext_subset O P xs ys

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program} {fuel : Int}

theorem rtsim_ExtEquals_self (hX : ExtR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    TSimR R As As' O P P' fuel (.ExtEquals a b) (.ExtEquals a' b') := by
  intro env env' r he hr
  rw [ftruthA] at hr ⊢
  rcases hva : fevalA As noGraph O P fuel env a with va | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  rcases hvb : fevalA As noGraph O P fuel env b with vb | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  obtain ⟨va', ea, ra⟩ := ha env env' va he hva
  obtain ⟨vb', eb, rb⟩ := hb env env' vb he hvb
  rw [ea, eb]
  split at hr
  · next hd =>
    cases hr
    obtain ⟨hd', e⟩ := hX.ext_equal _ _ _ _ ra rb hd
    simp only [hd', ↓reduceDIte]; rw [e]
  · cases hr

theorem rtsim_ExtElementOfSet_self (hX : ExtR R O P P') {e e' t t' : Expr}
    (he : SimR R As As' O P P' fuel e e') (ht : SimR R As As' O P P' fuel t t') :
    TSimR R As As' O P P' fuel (.ExtElementOfSet e t) (.ExtElementOfSet e' t') := by
  intro env env' r hE hr
  rw [ftruthA] at hr ⊢
  rcases hv : fevalA As noGraph O P fuel env e with v | _ | _ <;> simp only [hv] at hr <;>
    try cases hr
  rcases hs : fevalA As noGraph O P fuel env t with u | _ | _ <;> simp only [hs] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  obtain ⟨v', ev, rv⟩ := he env env' v hE hv
  obtain ⟨u', eu, ru⟩ := ht env env' _ hE hs
  rw [ev, eu]
  cases ru with
  | scalar hsc => cases hsc
  | set rxs =>
    split at hr
    · next hd =>
      cases hr
      obtain ⟨hd', e⟩ := hX.member _ _ _ _ rxs rv hd
      simp only [hd', ↓reduceDIte]; rw [e]
    · cases hr

theorem rtsim_ExtSubsetOf_self (hX : ExtR R O P P') {a a' b b' : Expr}
    (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    TSimR R As As' O P P' fuel (.ExtSubsetOf a b) (.ExtSubsetOf a' b') := by
  intro env env' r hE hr
  rw [ftruthA] at hr ⊢
  rcases hva : fevalA As noGraph O P fuel env a with u | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  rcases hvb : fevalA As noGraph O P fuel env b with w | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  cases w <;> simp only at hr <;> try cases hr
  obtain ⟨u', eu, ru⟩ := ha env env' _ hE hva
  obtain ⟨w', ew, rw'⟩ := hb env env' _ hE hvb
  rw [eu, ew]
  cases ru with
  | scalar hsc => cases hsc
  | set rxs =>
  cases rw' with
  | scalar hsc => cases hsc
  | set rys =>
    split at hr
    · next hd =>
      cases hr
      obtain ⟨hd', e⟩ := hX.subset _ _ _ _ rxs rys hd
      simp only [hd', ↓reduceDIte]; rw [e]
    · cases hr

end
end Inox.InputNorm
