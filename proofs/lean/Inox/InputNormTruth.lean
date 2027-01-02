/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormEval
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormTr
import all Inox.InputNormEval
import all Inox.InputEval

@[expose] public section

/-!
# The truth of a translation of a proposition

`TSimAt` is the simulation of truth: where the source proposition holds or fails in a good
environment, its translation does the same in the rewritten environment and program. A
proposition's truth reads quantifiers through the assumptions (`FaHolds`), and the truth of a
leaf, an expression that isn't a proposition of its own, that of its value: a Boolean, or a
proposition that a value holds, whose truth is read with one unit of fuel less. `TTr` relates
propositions by steps whose truth is simulated, and `ttr_sim` gives the simulation at every fuel
by induction on the fuel.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval Inox.InputPrint

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

/-- At the fuel `fuel`, wherever `a` holds or fails in a good environment, `a'` does the same in the
rewritten environment and program. -/
def TSimAt (fuel : Int) (a a' : Expr) : Prop :=
  ∀ env b, WFEnv Good env → ftruthA As noGraph O P fuel env a = .Ok b →
    ftruthA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok b

/-- At the fuel `fuel`, the good propositions that values hold have truths simulated by those of
their rewritings, which are propositions too. -/
def TBodiesAt (fuel : Int) : Prop :=
  ∀ t, Good t → Inox.FMono.propForm t = true →
    Inox.FMono.propForm (f t) = true ∧ TSimAt f Good As As' O P fuel t (f t)

/-- Where the source's assumptions give a quantifier a truth in a good environment, the target's
give its translation the same truth in the rewritten one. -/
def FaHolds (ps : List Param) (b b' : Expr) : Prop :=
  ∀ env r, WFEnv Good env → As env ps b = some r → As' (normEnv f env) ps b' = some r

end

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}
  {fuel : Int}

theorem tsim_leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
    (hs : SimAt f Good As As' O P fuel a a') (hT : 0 < fuel → TBodiesAt f Good As As' O P (fuel - 1)) :
    TSimAt f Good As As' O P fuel a a' := by
  intro env b he h
  rw [ftruth_leaf a ha] at h
  rw [ftruth_leaf a' ha']
  unfold leafTruth at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨hw, e⟩ := hs env w he hv
  rw [e]
  cases w with
  | BoolV x => exact h
  | PropV t penv =>
    obtain ⟨gt, gp⟩ := hw
    simp only [normV]
    by_cases hf : fuel ≤ 0
    · simp only [hf, ↓reduceDIte] at h; cases h
    simp only [hf, ↓reduceDIte] at h ⊢
    by_cases hp : Inox.FMono.propForm t = true
    · obtain ⟨hp', hts⟩ := hT (by omega) t gt hp
      simp only [hp, ↓reduceIte] at h
      simp only [hp', ↓reduceIte]
      exact hts penv b gp h
    · simp only [hp] at h; cases h
  | _ => cases h

theorem tsim_Forall {ps : List Param} {b b' : Expr} (h : FaHolds f Good As As' ps b b') :
    TSimAt f Good As As' O P fuel (.Forall ps b) (.Forall ps b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  rcases e : As env ps b with _ | x <;> simp only [e] at hr
  · cases hr
  · cases hr; rw [h env _ he e]

theorem tsim_all {env : Env} (he : WFEnv Good env) : ∀ {es es' : List Expr},
    Trs (TSimAt f Good As As' O P fuel) es es' → ∀ {b : Bool},
      ftruth_allA As noGraph O P fuel env es = .Ok b →
        ftruth_allA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_allA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_allA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact tsim_all he hs hv
      · simp only [e] at hv ⊢
        exact hv
    · cases hv
    · cases hv

theorem tsim_any {env : Env} (he : WFEnv Good env) : ∀ {es es' : List Expr},
    Trs (TSimAt f Good As As' O P fuel) es es' → ∀ {b : Bool},
      ftruth_anyA As noGraph O P fuel env es = .Ok b →
        ftruth_anyA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_anyA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_anyA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [e] at hv ⊢
        exact tsim_any he hs hv
    · cases hv
    · cases hv

theorem tsim_PropAnd {es es' : List Expr} (h : Trs (TSimAt f Good As As' O P fuel) es es') :
    TSimAt f Good As As' O P fuel (.PropAnd es) (.PropAnd es') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  exact tsim_all he h hb

theorem tsim_PropOr {es es' : List Expr} (h : Trs (TSimAt f Good As As' O P fuel) es es') :
    TSimAt f Good As As' O P fuel (.PropOr es) (.PropOr es') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  exact tsim_any he h hb

theorem tsim_PropNot {a a' : Expr} (h : TSimAt f Good As As' O P fuel a a') :
    TSimAt f Good As As' O P fuel (.PropNot a) (.PropNot a') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  split at hb
  · next x hx => rw [h env x he hx]; exact hb
  · cases hb
  · cases hb

theorem tsim_PropImplies {a a' b b' : Expr} (h1 : TSimAt f Good As As' O P fuel a a')
    (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropImplies a b) (.PropImplies a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h2 env r he hr
    · simp only [e] at hr ⊢
      exact hr
  · cases hr
  · cases hr

theorem tsim_PropEquals {a a' b b' : Expr} (h1 : TSimAt f Good As As' O P fuel a a')
    (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropEquals a b) (.PropEquals a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env x he hx]
    split at hr
    · next y hy => simp only [h2 env y he hy]; exact hr
    · cases hr
    · cases hr
  · cases hr
  · cases hr

theorem tsim_PropIf {i i' a a' b b' : Expr} (h0 : TSimAt f Good As As' O P fuel i i')
    (h1 : TSimAt f Good As As' O P fuel a a') (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropIf i a b) (.PropIf i' a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h0 env x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h1 env r he hr
    · simp only [e] at hr ⊢
      exact h2 env r he hr
  · cases hr
  · cases hr

/-- An extensional equality is simulated by the Boolean equality of the translations of its
operands where `value_eq` agrees with extensional equality on the operands' values. -/
theorem tsim_ExtEquals (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') (hag : ExtAgree As O P a b) :
    TSimAt f Good As As' O P fuel (.ExtEquals a b) (.Equals a' b') := by
  intro env r he hr
  rw [ftruthA] at hr
  rcases hva : fevalA As noGraph O P fuel env a with va | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  rcases hvb : fevalA As noGraph O P fuel env b with vb | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    rw [fevalA, (ha env va he hva).2, (hb env vb he hvb).2]
    simp only [hN.value_eq _ _ _ _ (hag fuel env va vb hva hvb)]
  · cases hr

theorem tsim_ExtElementOfSet (hN : NormResp f O P) {e e' t t' : Expr}
    (he : SimAt f Good As As' O P fuel e e') (ht : SimAt f Good As As' O P fuel t t')
    (hag : ExtMemAgree As O P e t) :
    TSimAt f Good As As' O P fuel (.ExtElementOfSet e t) (.ElementOfSet e' t') := by
  intro env r hE hr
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
    rw [fevalA, (he env v hE hv).2, feval_setA, (ht env _ hE hs).2]
    simp only [normV, set_elems, hN.set_contains _ _ _ _ (hag fuel env v k xs hv hs)]
  · cases hr

theorem tsim_ExtSubsetOf (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b')
    (hag : ExtSubAgree As O P a b) :
    TSimAt f Good As As' O P fuel (.ExtSubsetOf a b) (.SubsetOf a' b') := by
  intro env r hE hr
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
    rw [fevalA, feval_setA, (ha env _ hE hva).2, feval_setA, (hb env _ hE hvb).2]
    simp only [normV, set_elems, hN.subset _ _ _ _ (hag fuel env k1 xs k2 ys hva hvb)]
  · cases hr

end

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

/-- A translation of propositions, built of steps whose truth is simulated. -/
inductive TTr : Expr → Expr → Prop where
  /-- An expression that isn't a proposition of its own, translated as a value. -/
  | leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
      (h : Tr f Good As As' O P a a') : TTr a a'
  | forall_ {ps : List Param} {b b' : Expr} (h : FaHolds f Good As As' ps b b') :
      TTr (.Forall ps b) (.Forall ps b')
  | and_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTr p.1 p.2) :
      TTr (.PropAnd es) (.PropAnd es')
  | or_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTr p.1 p.2) :
      TTr (.PropOr es) (.PropOr es')
  | not_ {a a' : Expr} (h : TTr a a') : TTr (.PropNot a) (.PropNot a')
  | implies {a a' b b' : Expr} (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropImplies a b) (.PropImplies a' b')
  | equals {a a' b b' : Expr} (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropEquals a b) (.PropEquals a' b')
  | if_ {i i' a a' b b' : Expr} (h0 : TTr i i') (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropIf i a b) (.PropIf i' a' b')
  | extEquals (hN : NormResp f O P) {a a' b b' : Expr} (ha : Tr f Good As As' O P a a')
      (hb : Tr f Good As As' O P b b') (hag : ExtAgree As O P a b) :
      TTr (.ExtEquals a b) (.Equals a' b')
  | extMember (hN : NormResp f O P) {e e' t t' : Expr} (he : Tr f Good As As' O P e e')
      (ht : Tr f Good As As' O P t t') (hag : ExtMemAgree As O P e t) :
      TTr (.ExtElementOfSet e t) (.ElementOfSet e' t')
  | extSubset (hN : NormResp f O P) {a a' b b' : Expr} (ha : Tr f Good As As' O P a a')
      (hb : Tr f Good As As' O P b b') (hag : ExtSubAgree As O P a b) :
      TTr (.ExtSubsetOf a b) (.SubsetOf a' b')
  /-- A refinement of the truth of the translation, in the rewritten program. -/
  | ref {a a' a'' : Expr} (h : TTr a a') (hr : TRef As' O (normP f P) a' a'') : TTr a a''

end

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}

theorem trs_of_zip {R S : Expr → Expr → Prop} :
    ∀ {es es' : List Expr}, es.length = es'.length → (∀ p ∈ es.zip es', R p.1 p.2) →
      (∀ p ∈ es.zip es', R p.1 p.2 → S p.1 p.2) → Trs S es es'
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, a' :: as', h, hr, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    refine .cons (hs (a, a') List.mem_cons_self (hr _ List.mem_cons_self)) ?_
    exact trs_of_zip h (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      (fun p hp => hs p (List.mem_cons_of_mem _ hp))

theorem ttr_sim_at {n : Int} (hP : GoodP Good P) (hI : InvsBoolP P) (hG : ∀ b, Good b → Tr f Good As As' O P b (f b))
    (hT : 0 < n → TBodiesAt f Good As As' O P (n - 1)) {a a' : Expr}
    (h : TTr f Good As As' O P a a') : TSimAt f Good As As' O P n a a' := by
  induction h with
  | leaf ha ha' h => exact tsim_leaf ha ha' (tr_sim hP hI hG h n) hT
  | forall_ h => exact tsim_Forall h
  | and_ hs _ ih => exact tsim_PropAnd (trs_of_zip hs ih (fun _ _ h => h))
  | or_ hs _ ih => exact tsim_PropOr (trs_of_zip hs ih (fun _ _ h => h))
  | not_ _ ih => exact tsim_PropNot ih
  | implies _ _ ih1 ih2 => exact tsim_PropImplies ih1 ih2
  | equals _ _ ih1 ih2 => exact tsim_PropEquals ih1 ih2
  | if_ _ _ _ ih0 ih1 ih2 => exact tsim_PropIf ih0 ih1 ih2
  | extEquals hN ha hb hag => exact tsim_ExtEquals hN (tr_sim hP hI hG ha n) (tr_sim hP hI hG hb n) hag
  | extMember hN he ht hag =>
    exact tsim_ExtElementOfSet hN (tr_sim hP hI hG he n) (tr_sim hP hI hG ht n) hag
  | extSubset hN ha hb hag =>
    exact tsim_ExtSubsetOf hN (tr_sim hP hI hG ha n) (tr_sim hP hI hG hb n) hag
  | ref _ hr ih => exact fun env b he hb => hr _ _ _ (ih env b he hb)

/-- Where every good body is translated into its rewriting and every good proposition that a value
holds is translated as a proposition into its rewriting, every translation of propositions is
simulated at every fuel. -/
theorem ttr_sim (hP : GoodP Good P) (hI : InvsBoolP P) (hG : ∀ b, Good b → Tr f Good As As' O P b (f b))
    (hGT : ∀ t, Good t → Inox.FMono.propForm t = true →
      Inox.FMono.propForm (f t) = true ∧ TTr f Good As As' O P t (f t))
    {a a' : Expr} (h : TTr f Good As As' O P a a') (n : Int) : TSimAt f Good As As' O P n a a' := by
  have hB : ∀ k : Nat, ∀ n : Int, n.toNat = k → TBodiesAt f Good As As' O P n := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hn t gt hp
      obtain ⟨hp', ht⟩ := hGT t gt hp
      exact ⟨hp', ttr_sim_at hP hI hG (fun _ => ih _ (by omega) _ rfl) ht⟩
  exact ttr_sim_at hP hI hG (fun _ => hB _ _ rfl) h

end

/-! ## The truth of the read-back form of a proposition -/

/-- The translation of a proposition into its read-back form, whose good bodies are those that
meet the conditions. -/
abbrev TTR (N : Names) (c : Inox.Input.Ctx) (As As' : Asm) (O : Oracle) (P : Program) :
    Expr → Expr → Prop :=
  TTr (readBack N c) (EvalOk3 As As' O P N c) As As' O P

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}

theorem ttcong_PropAnd {es es' : List Expr} (h : Trs (TTr f Good As As' O P) es es') :
    TTr f Good As As' O P (.PropAnd es) (.PropAnd es') :=
  TTr.and_ (trs_length h) (trs_zip h)

theorem ttcong_PropOr {es es' : List Expr} (h : Trs (TTr f Good As As' O P) es es') :
    TTr f Good As As' O P (.PropOr es) (.PropOr es') :=
  TTr.or_ (trs_length h) (trs_zip h)

end

section
variable {As As' : Asm} {O : Oracle} {P : Program}
open Inox.InputPrint

/-- The conditions of the truth of an expression that isn't a proposition of its own are those of
its value. -/
theorem truthOk3_eval {N : Names} {c : Inox.Input.Ctx} {e : Expr} (h : TruthOk3 As As' O P N c e)
    (he : truthForm e = false) : EvalOk3 As As' O P N c e := by
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he <;> exact h

theorem notTruth3_readBack (N : Names) (c : Inox.Input.Ctx) (e : Expr) (h : EvalOk3 As As' O P N c e)
    (he : truthForm e = false) : truthForm (readBack N c e) = false := by
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he
  all_goals try first
    | (simp only [EvalOk3] at h; simp only [readBack, h.1]; rfl)
    | (simp only [readBack]; rfl)
    | (simp only [readBack]; split <;> rfl)
  case IfExpr i a b =>
    simp only [EvalOk3] at h
    have e : readBack N c (.IfExpr i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    rfl
  case BagUnion a b =>
    simp only [EvalOk3] at h
    have e : readBack N c (.BagUnion a b) = .BagUnion (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e]
    rfl
  case Plus a b =>
    simp only [readBack]
    split
    · exact plusNest_truth (spine_ne plusSpine_ne_nil _ _) (spine_ne plusSpine_ne_nil _ _)
    · rfl
  case Times a b =>
    simp only [readBack]
    split
    · exact timesNest_truth (spine_ne timesSpine_ne_nil _ _) (spine_ne timesSpine_ne_nil _ _)
    · rfl
  case FiniteSet es t => simp only [readBack]; exact foldl_setAdd_truth _ _ rfl
  case FiniteMap ps d k v => simp only [readBack]; exact foldl_mapUpdated_truth _ _ rfl

mutual
/-- A proposition that meets the conditions is translated, as a proposition, into its read-back
form. -/
theorem ttr_readBack (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) :
    ∀ (e : Expr), TruthOk3 As As' O P N c e → TTR N c As As' O P e (readBack N c e)
  | .Forall ps b, h => by
    simp only [TruthOk3] at h
    simp only [readBack]
    exact TTr.forall_ (fun env r _ e => h env r e)
  | .PropAnd es, h => by
    simp only [TruthOk3] at h
    simp only [readBack, h.1]
    exact ttcong_PropAnd (ttrs_readBacks N c hN hM es h.2)
  | .PropOr es, h => by
    simp only [TruthOk3] at h
    simp only [readBack, h.1]
    exact ttcong_PropOr (ttrs_readBacks N c hN hM es h.2)
  | .PropImplies a b, h => by
    simp only [TruthOk3] at h
    simp only [readBack, h.1]
    exact TTr.implies (ttr_readBack N c hN hM a h.2.1) (ttr_readBack N c hN hM b h.2.2)
  | .PropNot a, h => by
    simp only [TruthOk3] at h
    simp only [readBack, h.1]
    exact TTr.not_ (ttr_readBack N c hN hM a h.2)
  | .PropEquals a b, h => by
    simp only [TruthOk3] at h
    simp only [readBack, h.1]
    exact TTr.equals (ttr_readBack N c hN hM a h.2.1) (ttr_readBack N c hN hM b h.2.2)
  | .PropIf i a b, h => by
    simp only [TruthOk3] at h
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    exact TTr.if_ (ttr_readBack N c hN hM i h.2.2.1) (ttr_readBack N c hN hM a h.2.2.2.1)
      (ttr_readBack N c hN hM b h.2.2.2.2)
  | .ExtEquals a b, h => by
    simp only [TruthOk3] at h
    obtain ⟨hm, ha, hb, hag⟩ := h
    simp only [readBack, hm]
    exact TTr.extEquals hN (tr_readBack N c hN hM a ha) (tr_readBack N c hN hM b hb) hag
  | .ExtElementOfSet e t, h => by
    simp only [TruthOk3] at h
    obtain ⟨he, ht, hag⟩ := h
    simp only [readBack]
    exact TTr.extMember hN (tr_readBack N c hN hM e he) (tr_readBack N c hN hM t ht) hag
  | .ExtSubsetOf a b, h => by
    simp only [TruthOk3] at h
    obtain ⟨ha, hb, hag⟩ := h
    simp only [readBack]
    exact TTr.extSubset hN (tr_readBack N c hN hM a ha) (tr_readBack N c hN hM b hb) hag
  | .Assume _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Variable _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Let _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Application _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Lambda _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .UninterpretedCall _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Error , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FunctionInvocation _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .IfExpr _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .CharLiteral _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVLiteral _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .IntegerLiteral _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FractionLiteral _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPLiteral _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BooleanLiteral _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .StringLiteral _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .UnitLiteral , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .RoundNearestTiesToEven , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .RoundNearestTiesToAway , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .RoundTowardPositive , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .RoundTowardNegative , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .RoundTowardZero , h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .ADT _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .IsConstructor _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .ADTSelector _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Equals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .And _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Or _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Implies _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Not _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .StringConcat _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SubString _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .StringLength _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Plus _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Minus _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .UMinus _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Times _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Division _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Remainder _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Modulo _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .LessThan _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .GreaterThan _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .LessEquals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .GreaterEquals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVNot _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVAnd _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVOr _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVXor _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVShiftLeft _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVAShiftRight _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVLShiftRight _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVNarrowingCast _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVWideningCast _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVUnsignedToSigned _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVSignedToUnsigned _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BVToInt _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .IntToBV _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPEquals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPAdd _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPSub _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPUMinus _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPFMA _ _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPMul _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPDiv _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPAbs _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPMax _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPMin _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPRound _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Sqrt _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPCast _ _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPFromBinary _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPToBV _ _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPToReal _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPLessThan _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPGreaterThan _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPLessEquals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPGreaterEquals _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsZero _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsInfinite _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsNaN _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsNegative _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsPositive _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsNormal _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FPIsSubnormal _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .Tuple _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .TupleSelect _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FiniteSet _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SetAdd _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .ElementOfSet _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SubsetOf _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SetIntersection _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SetUnion _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .SetDifference _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FiniteBag _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BagAdd _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .MultiplicityInBag _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BagIntersection _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BagUnion _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .BagDifference _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .FiniteMap _ _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .MapApply _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .MapUpdated _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .MapMerge _ _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))
  | .PropAssume _ _, h => TTr.leaf rfl (notTruth3_readBack N c _ (truthOk3_eval h rfl) rfl)
      (tr_readBack N c hN hM _ (truthOk3_eval h rfl))

theorem ttrs_readBacks (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) :
    ∀ (es : List Expr), TruthOks3 As As' O P N c es → Trs (TTR N c As As' O P) es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [TruthOks3] at h
    simp only [readBacks]
    exact .cons (ttr_readBack N c hN hM e h.1) (ttrs_readBacks N c hN hM es h.2)
end


/-- A proposition that a value holds and that meets the conditions reads back as a proposition,
into which it is translated. -/
theorem good_prop (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) (t : Expr) (h : EvalOk3 As As' O P N c t)
    (hp : Inox.FMono.propForm t = true) :
    Inox.FMono.propForm (readBack N c t) = true ∧ TTR N c As As' O P t (readBack N c t) := by
  cases t <;> simp only [Inox.FMono.propForm, Bool.false_eq_true] at hp
  case Forall ps b =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropAnd es =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropOr es =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropImplies a b =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropNot a =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropEquals a b =>
    simp only [EvalOk3] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact h.2)⟩
  case PropIf i a b =>
    simp only [EvalOk3] at h
    have hn : NoChain N (.PropIf i a b) := by
      have h1 := h.1
      simp only [BagTysOk] at h1
      exact h1.1
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ hn
    exact ⟨by simp only [e, h.2.1, Inox.FMono.propForm],
      ttr_readBack N c hN hM _ (by simp only [TruthOk3]; exact ⟨hn, h.2⟩)⟩
  all_goals simp only [EvalOk3] at h

/-- **A proposition reads back with its truth.** Where a proposition meets the conditions, the
bodies of the program meet them, and the oracle answers about read-back values in the read-back
program as about the values (`NormResp`), wherever the proposition holds or fails in an
environment whose values hold expressions that meet the conditions, its read-back form does the
same in the read-back environment and program, with the same fuel. -/
theorem readBack_truth_sim (N : Names) (c : Inox.Input.Ctx) (hN : NormResp (readBack N c) O P)
    (hM : MapGetIn O) (hP : GoodP (EvalOk3 As As' O P N c) P) (hI : InvsBoolP P) {e : Expr}
    (h : TruthOk3 As As' O P N c e) {fuel : Int} {env : Env} {b : Bool}
    (he : WFEnv (EvalOk3 As As' O P N c) env) (hb : ftruthA As noGraph O P fuel env e = .Ok b) :
    ftruthA As' noGraph O (normP (readBack N c) P) fuel (normEnv (readBack N c) env)
      (readBack N c e) = .Ok b :=
  ttr_sim hP hI (fun b hb => tr_readBack N c hN hM b hb) (good_prop N c hN hM)
    (ttr_readBack N c hN hM e h) fuel env b he hb

end

end Inox.InputNorm
