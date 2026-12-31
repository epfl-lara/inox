/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Lower
public import Inox.Lowered.Relation
import all Inox.Semantics

@[expose] public section


/-!
# The lowering function is a lowering

What `lower` gives an expression is what the expression is lowered to (`lower_lowers`): it is
related to it by `Lowers`, at the kind that `lower` gives, so that `lowers_eval` applies to it.
Each case of `lower` is one constructor of `Lowers`.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {S : LSig} {lc : List Param → Expr → Option Id}

theorem atK_lowers {Γ : Id → Option (Expr × LK)} {rec : Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hrec : ∀ e'' k', rec = some (e'', k') → Lowers S Γ e e'' k') (h : atK rec k = some e') :
    Lowers S Γ e e' k := by
  match rec, hrec, h with
  | some (e'', k'), hrec, h =>
    simp only [atK] at h
    split at h
    · cases h; exact .weaken (hrec _ _ rfl) (by assumption)
    · split at h
      · next w _ =>
        split at h
        · cases h; exact .weaken (.ofSbv (hrec _ _ rfl)) (by assumption)
        · cases h
      · next w w' _ =>
        split at h
        · next hw =>
          simp only [beq_iff_eq] at hw
          subst hw
          split at h
          · cases h; exact .sbvOf (hrec _ _ rfl)
          · cases h
        · cases h
      · cases h
  | none, _, h => cases h

theorem bvBitsOk_spec {w x : Int} (h : bvBitsOk w x = true) : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  simpa [bvBitsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem bvWidthE_eq : ∀ e, bvWidthE e = widthE e
  | .BVLiteral _ _ _ => rfl
  | .BVWideningCast _ _ => rfl
  | .BVNarrowingCast _ _ => rfl
  | .BVSignedToUnsigned a => by simp [bvWidthE, widthE, bvWidthE_eq a]
  | .BVUnsignedToSigned a => by simp [bvWidthE, widthE, bvWidthE_eq a]
  | .Variable _ | .Let _ _ _ | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _
  | .CharLiteral _ | .StringLiteral _ | .UnitLiteral | .Error | .FPLiteral _ _ _
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero | .StringConcat _ _ | .StringLength _
  | .SubString _ _ _ | .Plus _ _ | .Minus _ _ | .UMinus _ | .Times _ _ | .Division _ _
  | .Remainder _ _ | .Modulo _ _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _
  | .IfExpr _ _ _ | .Assume _ _ | .FunctionInvocation _ _ _ | .ADT _ _ _
  | .IsConstructor _ _ | .ADTSelector _ _ | .Tuple _ | .TupleSelect _ _
  | .Application _ _ | .UninterpretedCall _ _ _ | .Lambda _ _ | .Forall _ _
  | .BVNot _ | .BVAnd _ _ | .BVOr _ _ | .BVXor _ _ | .BVShiftLeft _ _
  | .BVAShiftRight _ _ | .BVLShiftRight _ _ | .BVToInt _ | .IntToBV _ _ _
  | .FiniteSet _ _ | .SetAdd _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .SetUnion _ _
  | .SetIntersection _ _ | .SetDifference _ _ | .FiniteBag _ _ | .BagAdd _ _
  | .MultiplicityInBag _ _ | .BagIntersection _ _ | .BagUnion _ _ | .BagDifference _ _
  | .FiniteMap _ _ _ _ | .MapApply _ _ | .MapUpdated _ _ _ | .MapMerge _ _ _
  | .FPEquals _ _ | .FPLessThan _ _ | .FPGreaterThan _ _ | .FPLessEquals _ _
  | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _ | .FPIsNaN _ | .FPIsNegative _
  | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ | .FPUMinus _ | .FPAbs _
  | .FPMin _ _ | .FPMax _ _ | .Sqrt _ _ | .FPRound _ _ | .FPAdd _ _ _ | .FPSub _ _ _
  | .FPMul _ _ _ | .FPDiv _ _ _ | .FPFMA _ _ _ _ | .FPCast _ _ _ _ | .FPFromBinary _ _ _
  | .FPToReal _ | .FPToBV _ _ _ _ | .PropAssume _ _ | .PropNot _ | .PropImplies _ _
  | .PropEquals _ _ | .PropIf _ _ _ | .PropAnd _ | .PropOr _ | .ExtEquals _ _
  | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => rfl

theorem asSbv_lowers {Γ : Id → Option (Expr × LK)} {e : Expr} {p : Expr × LK} {a' : Expr} {w : Int}
    (hp : Lowers S Γ e p.1 p.2) (h : asSbv p = some (a', w)) :
    Lowers S Γ e a' (.sbv w) := by
  rcases p with ⟨e', k'⟩
  dsimp only at hp
  cases k'
  case sbv w' =>
    simp only [asSbv, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hp
  case bv s w' =>
    cases s
    · simp only [asSbv] at h; cases h
    · cases e' <;> simp only [asSbv] at h <;> cases h
      exact .sbvOf hp
  all_goals simp only [asSbv] at h; cases h

theorem sbvProm_lowers {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) :
    let p := match k with | .sbv w => (Expr.BVUnsignedToSigned e', LK.bv true w) | _ => (e', k)
    Lowers S Γ e p.1 p.2 := by
  cases k <;> simp only
  · exact h
  all_goals first | exact h | exact .ofSbv h

theorem signedPrim_lowers {Γ : Id → Option (Expr × LK)} {r : Option (Expr × LK)} {e a' : Expr}
    (hr : ∀ e'' k', r = some (e'', k') → Lowers S Γ e e'' k') (h : signedPrim r = some a') :
    Lowers S Γ e (.BVUnsignedToSigned a') .prim := by
  unfold signedPrim at h
  split at h
  · next a0 ha => cases h; exact atK_lowers hr ha
  · cases h

theorem argsAt_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {ks : List LK} {es' : List Expr}, argsAt rec es ks = some es' →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)
  | [], [], es', h => by cases h; exact .tupleNil
  | e :: es, k :: ks, es', h => by
    simp only [argsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .tupleCons (atK_lowers (hrec e) he) (argsAt_lowers hrec hes)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem anyAll_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, anyAll rec es = some es' →
      Lowers S Γ (.And es) (.And es') .prim ∧ Lowers S Γ (.Or es) (.Or es') .prim
  | [], es', h => by cases h; exact ⟨.andNil, .orNil⟩
  | e :: es, es', h => by
    simp only [anyAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have ha := atK_lowers (hrec e) he
    have hr := anyAll_lowers hrec hes
    exact ⟨.andCons ha hr.1, .orCons ha hr.2⟩

theorem propAll_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, propAll rec es = some es' →
      Lowers S Γ (.PropAnd es) (.PropAnd es') .any ∧ Lowers S Γ (.PropOr es) (.PropOr es') .any
  | [], es', h => by cases h; exact ⟨.propAndNil, .propOrNil⟩
  | e :: es, es', h => by
    simp only [propAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have ha := atK_lowers (hrec e) he
    have hr := propAll_lowers hrec hes
    exact ⟨.propAndCons ha hr.1, .propOrCons ha hr.2⟩

theorem negAll_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, negAll rec es = some es' →
      Lowers S Γ (.Not (.And es)) (.Or es') .prim
  | [], es', h => by cases h; exact .notAndNil
  | e :: es, es', h => by
    simp only [negAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .notAndCons (atK_lowers (hrec _) he) (negAll_lowers hrec hes)

theorem bin2_spec {ra rb : Option (Expr × LK)} {ka kb k0 k : LK} {mk : Expr → Expr → Expr}
    {e' : Expr} (h : bin2 ra rb ka kb mk k0 = some (e', k)) :
    ∃ a' b', atK ra ka = some a' ∧ atK rb kb = some b' ∧ e' = mk a' b' ∧ k = k0 := by
  simp only [bin2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, b', hb, rfl, rfl⟩ := h
  exact ⟨a', b', ha, hb, rfl, rfl⟩

theorem un1_spec {ra : Option (Expr × LK)} {ka k0 k : LK} {mk : Expr → Expr} {e' : Expr}
    (h : un1 ra ka mk k0 = some (e', k)) : ∃ a', atK ra ka = some a' ∧ e' = mk a' ∧ k = k0 := by
  simp only [un1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, rfl, rfl⟩ := h
  exact ⟨a', ha, rfl, rfl⟩

theorem errorAt_spec (k : LK) (b' : Expr) :
    ∃ x, errorAt k b' = .Assume (.BooleanLiteral false) x := by
  unfold errorAt; split <;> exact ⟨_, rfl⟩

/-- What `opBvK` gives an operation of `bvOf` is a lowering of it, where the lowerings of its operand
and of it are. -/
theorem opBvK_lowers {Γ : Id → Option (Expr × LK)} {ra r : Option (Expr × LK)} {o : Option Bool × Option Int}
    {e a e' : Expr} {k : LK} (ho : bvOf e = some (a, o))
    (ha : ∀ e'' k', ra = some (e'', k') → Lowers S Γ a e'' k')
    (hr : ∀ e'' k', r = some (e'', k') → Lowers S Γ e e'' k')
    (h : opBvK ra o r = some (e', k)) : Lowers S Γ e e' k := by
  unfold opBvK at h
  split at h
  · split at h
    · cases h; exact .opBv (hr _ _ rfl) ho (ha _ _ rfl)
    · cases h; exact .opBv (hr _ _ rfl) ho (.ofSbv (ha _ _ rfl))
    · cases h; exact hr _ _ rfl
  · exact hr _ _ h

theorem lowerBvBin_lowers {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)}
    {a b e' : Expr} {k : LK} (o : BvBin) {flatten : Bool} {unit? : Option (Int → Int)}
    (hu : ∀ w, match unit? with | some u => o.unit w = some (u w) | none => True)
    (hra : ∀ e'' k', ra = some (e'', k') → Lowers S Γ a e'' k')
    (hrb : ∀ e'' k', rb = some (e'', k') → Lowers S Γ b e'' k')
    (h : lowerBvBin ra rb o.e flatten unit? (opK S) = some (e', k)) :
    Lowers S Γ (o.e a b) e' k := by
  have hrest : ∀ (u? : Option (Int → Int)),
      (∀ w, match u? with | some u => o.unit w = some (u w) | none => True) →
      (match ra.bind asSbv, rb.bind asSbv with
      | some (a0, w), some (b0, w') =>
        if w == w' then
          let b'' := if flatten then b0 else match u? with
            | some u => o.e b0 (.BVLiteral false w (u w))
            | none => b0
          some (o.e a0 b'', .sbv w)
        else none
      | _, _ => match signedPrim ra, signedPrim rb with
        | some a0, some b0 => some (.BVUnsignedToSigned (o.e a0 b0), .prim)
        | _, _ => bin2 ra rb (opK S) (opK S) o.e .prim) = some (e', k) →
      Lowers S Γ (o.e a b) e' k := by
    intro u? hu' hr
    split at hr
    · next a0 w b0 w' ha hb =>
      obtain ⟨pa, hpa, ha0⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨pb, hpb, hb0⟩ := Option.bind_eq_some_iff.mp hb
      have hla := asSbv_lowers (hra _ _ hpa) ha0
      have hlb := asSbv_lowers (hrb _ _ hpb) hb0
      by_cases hw : w = w'
      · subst hw
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨he', hk'⟩ := hr
        rw [← he', ← hk']
        cases flatten
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hunit : u? with
          | none => exact .sbvOf (.binSignedW o (.ofSbv hla) (.ofSbv hlb))
          | some u =>
            have huw := hu' w
            rw [hunit] at huw
            exact .sbvOf (.binSignedW o (.ofSbv hla) (.neutralSigned o huw (.ofSbv hlb)))
        · simp only [↓reduceIte]
          exact .sbvOf (.binSignedW o (.ofSbv hla) (.ofSbv hlb))
      · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr
        cases hr
    · split at hr
      · next a0 b0 ha hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨he', hk'⟩ := hr
        rw [← he', ← hk']
        exact .binSigned o (signedPrim_lowers hra ha) (signedPrim_lowers hrb hb)
      · obtain ⟨_, _, ha, hb, he', hk'⟩ := bin2_spec hr
        rw [he', hk']
        exact .bin o (atK_lowers hra ha) (atK_lowers hrb hb)
  unfold lowerBvBin at h
  split at h
  · next a' w b' w' =>
    have hla := hra _ _ rfl
    have hlb := hrb _ _ rfl
    by_cases hw : w = w'
    · subst hw
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨he', hk'⟩ := h
      rw [← he', ← hk']
      cases flatten
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hunit : unit? with
        | none => exact .binW o hla hlb
        | some u =>
          have huw := hu w
          rw [hunit] at huw
          exact .binW o hla (.neutral o huw hlb)
      · simp only [↓reduceIte]
        exact .binW o hla hlb
    · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · exact hrest unit? hu h

/-- What `lowerOrd` gives a comparison, or its negation, is a lowering of it. -/
theorem lowerOrd_lowers {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)}
    {o o' : Expr → Expr → Expr} {e a b e' : Expr} {k : LK} (ho : CmpE o o') (he : e = o a b)
    (ha : ∀ e'' k', ra = some (e'', k') → Lowers S Γ a e'' k')
    (hb : ∀ e'' k', rb = some (e'', k') → Lowers S Γ b e'' k')
    (hn : ∀ {a' b'}, Lowers S Γ a a' (opK S) → Lowers S Γ b b' (opK S) → Lowers S Γ e (o' a' b') .prim)
    (h : lowerOrd ra rb (opK S) o' = some (e', k)) : Lowers S Γ e e' k := by
  unfold lowerOrd at h
  split at h
  · cases h; exact .cmpChar ho he (ha _ _ rfl) (hb _ _ rfl)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h
    exact hn (atK_lowers ha hx) (atK_lowers hb hy)

theorem lowerNot_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {a e' : Expr} {k : LK}
    (h : lowerNot rec (opK S) a = some (e', k)) : Lowers S Γ (.Not a) e' k := by
  have hk : ∀ {e e' k}, atK (rec e) k = some e' → Lowers S Γ e e' k :=
    fun h => atK_lowers (hrec _) h
  unfold lowerNot at h
  split at h
  · exact lowerOrd_lowers .notLt rfl (hrec _) (hrec _) (fun ha hb => .notLt ha hb) h
  · exact lowerOrd_lowers .notGt rfl (hrec _) (hrec _) (fun ha hb => .notGt ha hb) h
  · exact lowerOrd_lowers .notLe rfl (hrec _) (hrec _) (fun ha hb => .notLe ha hb) h
  · exact lowerOrd_lowers .notGe rfl (hrec _) (hrec _) (fun ha hb => .notGe ha hb) h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, hes, rfl, rfl⟩ := h
    exact negAll_lowers hrec hes
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notImpl (hk hx) (hk hy)
  · obtain ⟨_, hx, rfl, rfl⟩ := un1_spec h; exact .not (hk hx)

theorem lowerIte_lowers {Γ : Id → Option (Expr × LK)} {c : Expr}
    {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {c' a b e' : Expr} {k : LK}
    (hc : Lowers S Γ c c' .any) (h : lowerIte rec c' a b = some (e', k)) :
    Lowers S Γ (.IfExpr c a b) e' k := by
  unfold lowerIte at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨b', kb, hb, rfl, rfl⟩ := h
    exact .ite hc (.error _ _ fun _ => errorAt_spec _ _) (hrec _ _ _ hb)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a', ka, ha, rfl, rfl⟩ := h
    exact .ite hc (hrec _ _ _ ha) (.error _ _ fun _ => errorAt_spec _ _)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', ka⟩, ha, h⟩ := h
    obtain ⟨⟨b', kb⟩, hb, h⟩ := h
    dsimp only at h
    simp only [Option.pure_def] at h
    have hla := hrec _ _ _ ha
    have hlb := hrec _ _ _ hb
    have hjoin : ∀ {a1 b1 : Expr} {ka1 kb1 : LK}, Lowers S Γ a a1 ka1 → Lowers S Γ b b1 kb1 →
        (match joinK ka1 kb1 with
        | some k0 => some (Expr.IfExpr c' a1 b1, k0)
        | none => none) = some (e', k) →
        Lowers S Γ (.IfExpr c a b) e' k := by
      intro a1 b1 ka1 kb1 ha1 hb1 hm
      split at hm
      · next k0 hk0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨h1, h2⟩ := joinK_spec hk0
        exact .ite hc (.weaken ha1 h1) (.weaken hb1 h2)
      · cases hm
    have hprom : ∀ {ka0 kb0 : LK},
        Lowers S Γ a a' ka0 → Lowers S Γ b b' kb0 →
        (match joinK ka0 kb0 with
        | some k0 => some (Expr.IfExpr c' a' b', k0)
        | none =>
          let (a1, ka1) : Expr × LK := match ka0 with
            | .sbv w => (.BVUnsignedToSigned a', .bv true w)
            | _ => (a', ka0)
          let (b1, kb1) : Expr × LK := match kb0 with
            | .sbv w => (.BVUnsignedToSigned b', .bv true w)
            | _ => (b', kb0)
          match joinK ka1 kb1 with
          | some k0 => some (Expr.IfExpr c' a1 b1, k0)
          | none => none) = some (e', k) →
        Lowers S Γ (.IfExpr c a b) e' k := by
      intro ka0 kb0 ha0 hb0 hm
      split at hm
      · next k0 hk0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨h1, h2⟩ := joinK_spec hk0
        exact .ite hc (.weaken ha0 h1) (.weaken hb0 h2)
      · have ha1 := sbvProm_lowers ha0
        have hb1 := sbvProm_lowers hb0
        cases ka0 <;> cases kb0 <;> simp only at hm ha1 hb1 <;> exact hjoin ha1 hb1 hm
    split at h
    · next a0 w b0 w' has hbs =>
      by_cases hw : w = w'
      · subst hw
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .ite hc (asSbv_lowers hla has) (asSbv_lowers hlb hbs)
      · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        exact hjoin hla hlb h
    · exact hprom hla hlb h

theorem lowerTuple_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es es' : List Expr} {ks : List LK}, lowerTuple rec es = some (es', ks) →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)
  | [], _, _, h => by cases h; exact .tupleNil
  | e :: es, es', ks, h => by
    simp only [lowerTuple, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨e', k, he, es'', ks', hes, rfl, rfl⟩ := h
    exact .tupleCons (hrec _ _ _ he) (lowerTuple_lowers hrec hes)

theorem setBinOp_lowers {ok : LK → Bool} {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)}
    {a b e' : Expr} {k : LK} {mk : Expr → Expr → Expr}
    (hmk : ∀ {A B : Option Ty} {e : LK} {a' b' : Expr}, ok e = true →
      Lowers S Γ a a' (.mset A e) → Lowers S Γ b b' (.mset B e) →
        Lowers S Γ (mk a b) (mk a' b') (.mset A e))
    (hra : ∀ e'' k', ra = some (e'', k') → Lowers S Γ a e'' k')
    (hrb : ∀ e'' k', rb = some (e'', k') → Lowers S Γ b e'' k')
    (h : setBinOp ok ra rb mk = some (e', k)) :
    Lowers S Γ (mk a b) e' k := by
  unfold setBinOp at h
  split at h
  · dsimp only at h
    generalize (if LK.eqB _ _ = true then _ else _) = e0 at h
    split at h
    · next hok =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
      exact hmk hok (atK_lowers hra ha) (atK_lowers hrb hb)
    · cases h
  · cases h

theorem orElse_some {α : Type} {o : Option α} {f : Unit → Option α} {x : α}
    (h : o.orElse f = some x) : o = some x ∨ f () = some x := by
  cases o with
  | none => exact .inr h
  | some _ => exact .inl h

theorem lowerEq_lowers {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)} {a b e' : Expr}
    {k : LK} (hra : ∀ e'' k', ra = some (e'', k') → Lowers S Γ a e'' k')
    (hrb : ∀ e'' k', rb = some (e'', k') → Lowers S Γ b e'' k')
    (h : lowerEq S ra rb = some (e', k)) : Lowers S Γ (.Equals a b) e' k := by
  have hat : ∀ {k0 : LK}, (if S.eqOk k0 then bin2 ra rb k0 k0 .Equals .prim else none) =
      some (e', k) → Lowers S Γ (.Equals a b) e' k := by
    intro k0 h
    split at h
    · next hk =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
      exact .eqKept hk (atK_lowers hra ha) (atK_lowers hrb hb)
    · cases h
  unfold lowerEq at h
  split at h
  · rcases orElse_some h with h | h
    · rcases orElse_some h with h | h <;> exact hat h
    · exact hat h
  · cases h

theorem fpLookup_spec {o : FpFn} {g : Id} (h : fpLookup S o = some g) : S.fps g = some o := by
  unfold fpLookup at h
  split at h
  · next g' hg =>
    split at h
    · next o' ho =>
      split at h
      · next he => cases h; rw [fpFnEqB_eq he]; exact ho
      · cases h
    · cases h
  · cases h

theorem fpToBvDirect_lowers {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool}
    {r r' a a' e' : Expr} {k : LK}
    (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s))
    (h : fpToBvDirect S w sg e s r' a' = some (e', k)) :
    Lowers S Γ (.FPToBV w sg r a) e' k := by
  unfold fpToBvDirect at h
  split at h
  · next hes =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hes
    split at h
    · next g hg =>
      have hfp := fpLookup_spec hg
      cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact .fpToBvU hfp hes hr ha
      · exact .sbvOf (.fpToBvS hfp hes hr ha)
    · cases h
  · cases h

theorem lowerFpToBvEnc_lowers {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool}
    {r r' a a' e' : Expr} {k : LK}
    (hr : Lowers S Γ r r' .rm) (ha : Lowers S Γ a a' (.fp e s))
    (hrl : S.isPartial = true → ∃ m, r = rmExpr m)
    (h : lowerFpToBvEnc S w sg e s r' a' = some (e', k)) :
    Lowers S Γ (.FPToBV w sg r a) e' k := by
  unfold lowerFpToBvEnc at h
  dsimp only at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond
    obtain ⟨he1, hs2, hsb, hw1, hb0, hbhm, hblm, hbh, hbl⟩ := hcond
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gNan, hNan, gRti, hRti, gGe, hGe, gLt, hLt, gOfBv, hOfBv, ⟨conv, k0⟩, hConv, rfl, rfl⟩ := h
    refine .fpToBvEnc ⟨he1, hs2, hsb, hw1⟩ ha ?_ hrl
    unfold fpToBvEnc
    have hNanL : Lowers S Γ (.FPIsNaN a) (.FunctionInvocation gNan [] [a']) .any :=
      .weaken (.fpCls (c := .NaNClass) (fpLookup_spec hNan) ha) (by simp [Sub])
    have hRtiL : Lowers S Γ (.FPRound r a) (.FunctionInvocation gRti [] [r', a']) (.fp e s) :=
      .fpRUn (u := .rti) (fpLookup_spec hRti) ⟨he1, hs2⟩ hr ha
    have hHiBv : Lowers S Γ
        (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))
        (.BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvHi sg w % pow2 (w + 2))))
        (.bv true (w + 2)) := .bvSignedLitW (bvBitsOk_spec hbh)
    have hLoBv : Lowers S Γ
        (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))
        (.BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvLo sg w % pow2 (w + 2))))
        (.bv true (w + 2)) := .bvSignedLitW (bvBitsOk_spec hbl)
    have hHiFp := LowersAt.fpOfBv (S := S.at []) (Θ := S.tenv) (tps := []) (fpLookup_spec hOfBv) ⟨he1, hs2⟩ (.rmLit .RTP) hHiBv
    have hLoFp := LowersAt.fpOfBv (S := S.at []) (Θ := S.tenv) (tps := []) (fpLookup_spec hOfBv) ⟨he1, hs2⟩ (.rmLit .RTN) hLoBv
    have hGeL : Lowers S Γ
        (.FPGreaterEquals (.FPRound r a)
          (.FPCast e s (rmExpr .RTP) (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))))
        (.FunctionInvocation gGe [] [.FunctionInvocation gRti [] [r', a'],
          .FunctionInvocation gOfBv [] [.BVLiteral false 3 (rmCode .RTP),
            .BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvHi sg w % pow2 (w + 2)))]]) .any :=
      .weaken (.fpCmp (c := .ge) (fpLookup_spec hGe) hRtiL hHiFp) (by simp [Sub])
    have hLtL : Lowers S Γ
        (.FPLessThan (.FPRound r a)
          (.FPCast e s (rmExpr .RTN) (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))))
        (.FunctionInvocation gLt [] [.FunctionInvocation gRti [] [r', a'],
          .FunctionInvocation gOfBv [] [.BVLiteral false 3 (rmCode .RTN),
            .BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvLo sg w % pow2 (w + 2)))]]) .any :=
      .weaken (.fpCmp (c := .lt) (fpLookup_spec hLt) hRtiL hLoFp) (by simp [Sub])
    have hConvL := fpToBvDirect_lowers hr ha hConv
    have hZero : Lowers S Γ (.BVLiteral sg w 0) (.BVLiteral false w 0)
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hb0)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hb0))
    have hHiM : Lowers S Γ (.BVLiteral sg w ((fpToBvHi sg w - 1) % pow2 w))
        (.BVLiteral false w ((fpToBvHi sg w - 1) % pow2 w))
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hbhm)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hbhm))
    have hLoM : Lowers S Γ (.BVLiteral sg w (fpToBvLo sg w % pow2 w))
        (.BVLiteral false w (fpToBvLo sg w % pow2 w))
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hblm)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hblm))
    have hkEq : k0 = if sg then .sbv w else .bv false w := by
      unfold fpToBvDirect at hConv
      split at hConv
      · split at hConv
        · cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hConv <;> exact hConv.2.symm
        · cases hConv
      · cases hConv
    subst hkEq
    exact .ite hNanL hZero (.ite hGeL hHiM (.ite hLtL hLoM hConvL))
  · cases h

theorem capArgs_spec {S : LSig} {c : Id} {Γ : Id → Option (Expr × LK)} :
    ∀ {args : List (Id × Id)} {as : List Expr}, capArgs S c Γ args = some as →
    List.Forall₂ (CapArg S c Γ) args as
  | [], as, h => by simp [capArgs] at h; subst h; exact .nil
  | p :: args, as, h => by
    simp only [capArgs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    refine .cons ?_ (capArgs_spec has)
    split at ha
    · next a' k hΓ => exact ⟨a', k, hΓ, ha⟩
    · cases ha

theorem lowerApp_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {f f' e' : Expr} {k k' : LK}
    {es : List Expr} (hf : Lowers S Γ f f' k) (h : lowerApp S rec f' k es = some (e', k')) :
    Lowers S Γ (.Application f es) e' k' := by
  unfold lowerApp at h
  split at h
  · split at h
    · rename_i g ks k0 hg
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, hes, rfl, rfl⟩ := h
      exact .app hf hg (argsAt_lowers hrec hes)
    · cases h
  · split at h
    · rename_i hh m ks k0 hg
      split at h
      · rename_i hn
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, hes, rfl, rfl⟩ := h
        exact .appFn hf hg hn (argsAt_lowers hrec hes)
      · cases h
    · cases h
  · cases h

theorem lowerUnint_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {f : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr} {k : LK} (h : lowerUnint S rec f tps es = some (e', k)) :
    Lowers S Γ (.UninterpretedCall f tps es) e' k := by
  have hunT : ∀ {tps : List Ty}, (match S.unintAt f tps with
      | some (c, g) => match S.apps g with
        | some (ks, k0) => (argsAt rec es ks).map fun es' =>
          (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k0)
        | none => none
      | none => none) = some (e', k) →
      Lowers S Γ (.UninterpretedCall f tps es) e' k := by
    intro tps h
    rcases hu : S.unintAt f tps with _ | ⟨c, g⟩ <;> rw [hu] at h
    · cases h
    · obtain ⟨θ, hu, ht, hte⟩ := unintAt_spec hu
      simp only at h
      rcases hg : S.apps g with _ | ⟨ks, k0⟩ <;> rw [hg] at h
      · cases h
      · simp only at h
        obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .unintT hu ht hte hg (argsAt_lowers hrec hes)
  cases tps with
  | nil =>
    simp only [lowerUnint] at h
    rcases hu : S.unints f with _ | ⟨c, g⟩ <;> rw [hu] at h
    · exact hunT h
    · simp only at h
      rcases hg : S.apps g with _ | ⟨ks, k0⟩ <;> rw [hg] at h
      · cases h
      · simp only at h
        obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .unint hu hg (argsAt_lowers hrec hes)
  | cons _ _ =>
    simp only [lowerUnint] at h
    exact hunT h

theorem lowerMapPairs_lowers {Γ : Id → Option (Expr × LK)} {r : Expr → Option (Expr × LK)}
    {d : Expr} {K V : Ty} {A B : Option Ty} {kk w : LK}
    (ihk : ∀ {e e' : Expr} {k : LK}, atK (r e) k = some e' → Lowers S Γ e e' k)
    (hok : elK S.eqSorts kk = true) (hd : S.isPartial = true → DefTotal S Γ d) :
    ∀ {ps1 ps2 : List ExprPair} {acc m' : Expr},
      Lowers S Γ (.FiniteMap ps1 d K V) acc (.mmap A B kk w) →
      lowerMapPairs S r kk w acc ps2 = some m' →
      Lowers S Γ (.FiniteMap (ps1 ++ ps2) d K V) m' (.mmap A B kk w)
  | ps1, [], acc, m', hm, h => by
    simp only [lowerMapPairs, pure, Option.some.injEq] at h
    subst h
    simpa using hm
  | ps1, .ExprPair x y :: ps2, acc, m', hm, h => by
    simp only [lowerMapPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x', hx, y', hy, hr⟩ := h
    have hstep : Lowers S Γ (.FiniteMap (ps1 ++ [.ExprPair x y]) d K V)
        (.MapUpdated acc x' y') (.mmap A B kk w) :=
      .finiteMapCons hok hm (ihk hx) (ihk hy) hd
    simpa [List.append_assoc] using lowerMapPairs_lowers ihk hok hd hstep hr

theorem varsRec_lowers {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : varsRec Γ e = some (e', k)) : Lowers S Γ e e' k := by
  unfold varsRec at h
  split at h
  · exact .var h
  · cases h

/-- The lowered keys of a finite map among those of its keys, values and default. -/
theorem argsAt_pairs {rec : Expr → Option (Expr × LK)} {kk w : LK} {d : Expr} :
    ∀ {ps : List ExprPair} {es' : List Expr},
      argsAt rec (pairArgs ps ++ [d]) (pairKs kk w ps ++ [w]) = some es' →
      ∀ x y, ExprPair.ExprPair x y ∈ ps → ∃ x', atK (rec x) kk = some x'
  | .ExprPair a b :: ps, es', h, x, y, hm => by
    simp only [pairArgs, pairKs, List.cons_append, argsAt, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨a', ha, es1, ⟨b', -, es2, h, -⟩, -⟩ := h
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨a', ha⟩
    · exact argsAt_pairs h x y hm

theorem argsAt_length {rec : Expr → Option (Expr × LK)} : ∀ {es : List Expr} {ks : List LK}
    {es' : List Expr}, argsAt rec es ks = some es' → es'.length = ks.length
  | [], [], _, h => by cases h; rfl
  | e :: es, k :: ks, es', h => by
    simp only [argsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, es1, h, rfl⟩ := h
    simp [argsAt_length h]
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem lowerMapLet_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {ps : List ExprPair} {d e' : Expr}
    {K V : Ty} {A B : Option Ty} {kk w : LK} {g : Id} (hok : elK S.eqSorts kk = true)
    (hg : S.consts g = true) (hK : storedAtB S.tenv A K = true) (hV : storedAtB S.tenv B V = true)
    (hk : (S.constKey g).any (S.keyTyB A) = true) (h : lowerMapLet S rec kk w g ps d = some e') :
    Lowers S Γ (.FiniteMap ps d K V) e' (.mmap A B kk w) := by
  simp only [lowerMapLet, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨es', hes, h⟩ := h
  have hl := argsAt_length hes
  simp only [List.length_append, pairKs_length, List.length_singleton] at hl
  split at h
  · next z ws hz =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨m', hm, rfl⟩ := h
    have hlen := offVars_length es' (2 * ps.length + 1)
    have hnd := offVars_nodup es' (2 * ps.length + 1)
    rw [hz] at hlen hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hzc : varsCtx (ws ++ [z]) (pairKs kk w ps ++ [w]) z = some (.Variable z, w) := by
      have hn : (ws.zip (pairKs kk w ps)).lookup z = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
        have hne : z ≠ p.1 := fun e => (List.nodup_cons.mp hnd).1 (e ▸ this)
        simpa using hne
      have hl : ws.length = (pairKs kk w ps).length := by rw [hlen, pairKs_length]
      simp [varsCtx, List.zip_append hl, List.lookup_append, hn]
    refine .finiteMapLet hok (kf := fun x => (atK (rec x) kk).getD x) (fun x y hx => ?_)
      ((List.perm_append_singleton z ws).nodup_iff.mpr hnd) (by simp [hlen, hl])
      (by simp [hlen, pairKs_length]) hlen (fun x hx => ?_) (argsAt_lowers hrec hes)
      (lowerMapPairs_lowers (ps1 := []) (fun h => atK_lowers (fun _ _ hr => varsRec_lowers hr) h)
        hok (fun _ => .inl ⟨_, .var hzc⟩)
        (.constMap hg hK hV hk (.var hzc)) hm)
    · obtain ⟨x', hx'⟩ := argsAt_pairs hes x y hx
      simp only [hx', Option.getD_some]
      exact atK_lowers (fun _ _ hr => hrec _ _ _ hr) hx'
    · exact offVars_free (n := 2 * ps.length + 1) (by
        rw [hz]; simpa [or_comm] using hx)
  · cases h

theorem lowerInv_lowers {Γ : Id → Option (Expr × LK)}
    {rec : (Id → Option (Expr × LK)) → Expr → Option (Expr × LK)}
    (hrec : ∀ Γ e e' k, rec Γ e = some (e', k) → Lowers S Γ e e' k) {c c' : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr} {k : LK} (hc : S.CtorAt c tps c')
    (h : lowerInv S rec Γ c c' tps es = some (e', k)) : Lowers S Γ (.ADT c tps es) e' k := by
  unfold lowerInv at h
  split at h
  · next s ks p fields B hk hv =>
    split at h
    case isFalse => cases h
    next hq =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨es', hes, I, hI, J, hJ, rfl, rfl⟩ := h
    obtain ⟨hcl, hk⟩ := kindsAt_spec hk
    exact .adtInvLet hc hv hq (offVars_nodup _ _) (by rw [offVars_length, argsAt_length hes])
      (offVars_length _ _) (fun _ hx => offVars_free hx) hI
      (atK_lowers (fun _ _ hr => hrec _ _ _ _ hr) hJ) (argsAt_lowers (hrec Γ) hes)
      (.inr ⟨s, rfl, hk, hcl⟩)
  · cases h

theorem selectAt_lowers {Γ : Id → Option (Expr × LK)} {a : Expr} {ra : Option (Expr × LK)}
    {i : Int} {e' : Expr} {k : LK} (hrec : ∀ e' k, ra = some (e', k) → Lowers S Γ a e' k)
    (h : selectAt S ra i = some (e', k)) : Lowers S Γ (.TupleSelect a i) e' k := by
  unfold selectAt at h
  split at h
  · split at h
    · next k0 hk0 => cases h; exact .tupSelK (hrec _ _ rfl) hk0
    · cases h
  · split at h
    · next fs k0 hc hk0 =>
      obtain ⟨f', hf, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact .tdSel (hrec _ _ rfl) hc hf hk0
    · cases h
  · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .tupSel (atK_lowers hrec ha)

/-- What `lowerIn` gives an expression is what it is lowered to, at the kind it gives. -/
theorem lowerIn_lowers : ∀ (n : Nat) {S : LSig} {X : List Id} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}, lowerIn S lc n X Γ e = some (e', k) → Lowers S Γ e e' k
  | 0, _, _, _, _, _, _, h => by simp [lowerIn] at h
  | n + 1, S, X, Γ, e, e', k, h => by
    have ihS := fun {S X Γ e e' k} => lowerIn_lowers n (S := S) (X := X) (Γ := Γ) (e := e) (e' := e')
      (k := k)
    have ih : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
        lowerIn S lc n X Γ e = some (e', k) → Lowers S Γ e e' k := ihS
    have ihr : ∀ (e e' : Expr) (k : LK), lowerIn S lc n X Γ e = some (e', k) → Lowers S Γ e e' k :=
      fun _ _ _ h => ih h
    have ihk : ∀ {e e' : Expr} {k : LK}, atK (lowerIn S lc n X Γ e) k = some e' →
        Lowers S Γ e e' k := fun h => atK_lowers (fun _ _ hr => ih hr) h
    have ihp : ∀ {e a' : Expr}, signedPrim (lowerIn S lc n X Γ e) = some a' →
        Lowers S Γ e (.BVUnsignedToSigned a') .prim :=
      fun h => signedPrim_lowers (fun _ _ hr => ih hr) h
    suffices key : ∀ {e' : Expr} {k : LK}, lowerStep S lc (lowerIn S lc n X) Γ e = some (e', k) →
        Lowers S Γ e e' k by
      have keyS : ∀ {e' : Expr} {k : LK}, shaped Γ e (lowerStep S lc (lowerIn S lc n X) Γ e) =
          some (e', k) → Lowers S Γ e e' k := by
        intro e' k h
        rcases shaped_inv h with h | ⟨h, hs⟩
        · exact key h
        · exact .shape (key h) hs
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
        · rcases bitsOf_inv h with h2 | ⟨w, rfl, h2⟩
          · exact keyS h2
          · exact .sbvOf (keyS h2)
        · obtain ⟨e2, hk, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hp, rfl⟩ := known?_spec hk
          exact .known hp (ih h)
      · obtain ⟨⟨f, Θ, Γ', b⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
        unfold inlCall at hc
        split at hc
        · next _ f0 tps es _ =>
          split at hc
          · cases hc
          · split at hc
            · next ps b hi =>
              split at hc
              · next hl =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hl
                cases hc
                refine .inlineArgs (st := false) (b0 := .Error) hi hl.1
                  (A := fun p => ((ps.zip es).lookup p).getD .Error) ?_ ?_ (ihS h) nofun
                  fun hp a ha => .inl (totalB_sound (n := 1000) (by
                    have h1 := hl.2; rw [show S.strict = true from hp] at h1
                    exact List.all_eq_true.mp h1 a ha))
                · intro p a' ka hp
                  obtain ⟨a, ha, -⟩ := inlArgs_spec hp
                  rw [ha]; rfl
                · intro p a' ka hp
                  obtain ⟨a, ha, hc⟩ := inlArgs_spec hp
                  rw [ha]; exact ih hc
              · cases hc
            · cases hc
        · cases hc
    clear h k e'
    intro e' k h
    cases e <;> simp only [lowerStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, reduceCtorEq] at h
    case Variable => exact .var h
    case Let x a b =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      split at h
      · next r hr =>
        cases h
        split at hr
        · cases hr
        · next hT =>
          simp only [Option.bind_eq_some_iff, Prod.exists] at hr
          obtain ⟨a', ka, ha, hb⟩ := hr
          exact .letIn (ih ha) (ih hb) fun (hp : S.strict = true) =>
            totalB_sound (n := 1000) (by simpa [hp] using hT)
      · split at h
        · split at h
          · cases h
          obtain ⟨b', hs, hb⟩ := Option.bind_eq_some_iff.mp h
          exact .letSubst hs (ih hb) fun _ => .inl (.lambda _ _)
        · split at h
          · simp only [Option.bind_eq_some_iff, Prod.exists, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨a', ka, ha, e', k, hb, rfl, rfl⟩ := h
            exact .letSeq (offVar_free _) (ih ha) (ih hb)
          · cases h
    case IntegerLiteral => obtain ⟨rfl, rfl⟩ := h; exact .int _
    case BooleanLiteral => obtain ⟨rfl, rfl⟩ := h; exact .bool _
    case FractionLiteral => obtain ⟨rfl, rfl⟩ := h; exact .frac _ _
    case UnitLiteral => obtain ⟨rfl, rfl⟩ := h; exact .unitLit
    case CharLiteral c =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := h
        exact .charLit hc
      · cases h
    case StringLiteral =>
      obtain ⟨rfl, rfl⟩ := h
      split
      · next hb =>
        exact .strLitS (by
          simpa only [List.all_eq_true, decide_eq_true_eq] using hb)
      · exact .strLit _
    case StringConcat =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        have ha := ihk ha
        have hb := ihk hb
        exact .strConcatS (.concatNil (.weaken ha rfl) (.weaken hb rfl)) ha hb
      · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
        exact .concatNil (ihk ha) (ihk hb)
    case StringLength => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .strLen (ihk ha)
    case SubString =>
      split at h
      · next h1 =>
        cases h
        simp only [substrAt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at h1
        obtain ⟨a', ha, b', hb, c', hc, rfl, rfl⟩ := h1
        have ha := ihk ha
        exact .substrS (.substr (.weaken ha rfl) (ihk hb) (ihk hc)) ha
      · simp only [substrAt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨a', ha, b', hb, c', hc, rfl, rfl⟩ := h
        exact .substr (ihk ha) (ihk hb) (ihk hc)
    case BVLiteral s w x =>
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
      · split at h
        · next hb =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvLitW (bvBitsOk_spec hb)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvLit false w x
      · split at h
        · next hb =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hb))
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvSignedLit w x
    case BVSignedToUnsigned a =>
      refine opBvK_lowers rfl (fun _ _ => ih) (fun e' k h => ?_) h
      split at h
      · next a0 ha =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .toUnsigned (ihk ha)
      · cases h
    case BVUnsignedToSigned =>
      split at h
      · next a' w ha =>
        cases h
        exact .opBv (.toSigned w (.weaken (ih ha) (by unfold sK; split <;> simp [Sub]))) rfl (ih ha)
      · split at h
        · next hp =>
          split at h
          · next w hw =>
            obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
            exact .toSigned w (by
              rw [show sK (S.at []) w = sK S w from rfl]
              unfold sK; rw [ite_eq_left hp]; exact .bvTyped (ihk ha) hw)
          · cases h
        · next hp =>
          obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
          exact .toSigned 0 (by
            rw [show sK (S.at []) 0 = sK S 0 from rfl]
            unfold sK; simp only [Bool.not_eq_true] at hp; simp only [hp]; exact ihk ha)
    case BVToInt a =>
      split at h
      · next a' w ha =>
        cases h
        exact .bv2intSigned (.ofSbv (ih ha))
      · next a' w ha =>
        cases h
        exact .bv2intSigned (ih ha)
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
        exact .bv2int (ihk ha)
    case IntToBV w s a =>
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
        exact .int2bv w false (ihk ha)
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
        exact .int2bvSigned w (ihk ha)
    case BVNot a =>
      have hrest : (match signedPrim (lowerIn S lc n X Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.BVNot a0), .prim)
          | none => un1 (lowerIn S lc n X Γ a) (opK S) .BVNot .prim) = some (e', k) →
          Lowers S Γ (.BVNot a) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .unSigned .not rfl (ihp ha)
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un .not (ihk ha)
      split at h
      · next a' u ha =>
        cases h; exact .unW (o := .not) (u := u) rfl (ih ha)
      · next a' u ha =>
        cases h; exact .sbvOf (.unSignedW (o := .not) rfl (.ofSbv (ih ha)))
      · next a0 u ha =>
        cases h; exact .sbvOf (.unSignedW (o := .not) rfl (ih ha))
      · exact hrest h
    case BVAnd => exact lowerBvBin_lowers .and (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVOr => exact lowerBvBin_lowers .or (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVXor => exact lowerBvBin_lowers .xor (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVShiftLeft =>
      exact lowerBvBin_lowers .shl (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVAShiftRight =>
      exact lowerBvBin_lowers .ashr (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVLShiftRight =>
      exact lowerBvBin_lowers .lshr (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVWideningCast a v =>
      have hrest : ∀ e' k, (match signedPrim (lowerIn S lc n X Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.BVSignedToUnsigned
              (.BVWideningCast (.BVUnsignedToSigned a0) v)), .prim)
          | none => un1 (lowerIn S lc n X Γ a) (opK S) (fun a' => .BVWideningCast a' v) .prim) =
          some (e', k) → Lowers S Γ (.BVWideningCast a v) e' k := by
        intro e' k hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .resign (.un (.wide v) (.weaken (ihp ha) (prim_sub_opK S))) rfl
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un (.wide v) (ihk ha)
      split at h
      · next a' u ha =>
        split at h
        · next hv =>
          cases h
          exact .unW (.wide v) (by simp [BvUn.width, hv]) (ih ha)
        · cases h
      · split at h
        · next hv => exact opBvK_lowers (ite_eq_left hv) (fun _ _ => ih) hrest h
        · exact hrest _ _ h
    case BVNarrowingCast a v =>
      have hrest : (match signedPrim (lowerIn S lc n X Γ a) with
          | some a0 => match bvWidthE a0 with
            | some u => if v ≤ u then some (.BVUnsignedToSigned (.BVNarrowingCast a0 v), .prim) else none
            | none => none
          | none => un1 (lowerIn S lc n X Γ a) (opK S) (fun a' => .BVNarrowingCast a' v) .prim) =
          some (e', k) → Lowers S Γ (.BVNarrowingCast a v) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          split at hr
          · next u hw =>
            split at hr
            · next hvu =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact .narrowSigned (ihp ha) (bvWidthE_eq _ ▸ hw) hvu
            · cases hr
          · cases hr
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un (.narrow v) (ihk ha)
      split at h
      · next a' u ha =>
        split at h
        · next hv =>
          cases h
          exact .unW (.narrow v) (by simp [BvUn.width, hv]) (ih ha)
        · cases h
      · next a' u ha =>
        split at h
        · next hvu =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvu
          cases h
          exact .sbvOf (.narrowSignedW (.ofSbv (ih ha)) hvu.1 hvu.2)
        · cases h
      · next a0 u ha =>
        split at h
        · next hvu =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvu
          cases h
          exact .sbvOf (.narrowSignedW (ih ha) hvu.1 hvu.2)
        · cases h
      · exact hrest h
    case Plus a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        unfold plusE; split
        · exact .plusInt (ihk ha) (ihk hb)
        · exact .plusZero (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          unfold plusRealE; split
          · exact .ratBin (.plus (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
          · exact .plusZeroReal (by omega) ha' hb'
        · split at h
          · exact lowerBvBin_lowers .plus (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Times a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        unfold timesE; split
        · exact .timesInt (ihk ha) (ihk hb)
        · exact .timesOne (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          unfold timesRealE; split
          · exact .ratBin (.times (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
          · exact .timesOneReal (by omega) ha' hb'
        · split at h
          · exact lowerBvBin_lowers .times (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Minus a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .minusInt (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          exact .ratBin (.minus (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
        · split at h
          · exact lowerBvBin_lowers .minus (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Division a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .divInt (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          exact .ratBin (.div (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
        · split at h
          · refine opBvK_lowers rfl (fun _ _ => ih) (fun e' k h => ?_) h
            split at h
            · next a0 ha =>
              obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .resign (.div (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
            · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
              exact .div (ihk ha) (ihk hb)
          · cases h
    case Modulo a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .modInt (ihk ha) (ihk hb)
      · split at h
        · refine opBvK_lowers rfl (fun _ _ => ih) (fun e' k h => ?_) h
          split at h
          · next a0 ha =>
            obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .resign (.mod (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
          · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
            exact .mod (ihk ha) (ihk hb)
        · cases h
    case Remainder a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .remInt (ihk ha) (ihk hb)
      · split at h
        · refine opBvK_lowers rfl (fun _ _ => ih) (fun e' k h => ?_) h
          split at h
          · next a0 ha =>
            obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .resign (.rem (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
          · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
            exact .rem (ihk ha) (ihk hb)
        · cases h
    case UMinus a =>
      have hrest : (match signedPrim (lowerIn S lc n X Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.UMinus a0), .prim)
          | none => un1 (lowerIn S lc n X Γ a) (opK S) .UMinus .prim) = some (e', k) →
          Lowers S Γ (.UMinus a) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .unSigned .neg rfl (ihp ha)
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .uminus (ihk ha)
      split at h
      · next a' ha => cases h; exact .uminusInt (ih ha)
      · next a' ha => cases h; exact .ratNeg (ih ha)
      · next a' w ha => cases h; exact .unW (o := .neg) (u := w) rfl (ih ha)
      · next a' w ha => cases h; exact .sbvOf (.unSignedW (o := .neg) rfl (.ofSbv (ih ha)))
      · next a0 w ha => cases h; exact .sbvOf (.unSignedW (o := .neg) rfl (ih ha))
      · exact hrest h
    case LessThan => exact lowerOrd_lowers .lt rfl (ihr _) (ihr _) (fun ha hb => .lt ha hb) h
    case GreaterThan => exact lowerOrd_lowers .gt rfl (ihr _) (ihr _) (fun ha hb => .gt ha hb) h
    case LessEquals => exact lowerOrd_lowers .le rfl (ihr _) (ihr _) (fun ha hb => .le ha hb) h
    case GreaterEquals => exact lowerOrd_lowers .ge rfl (ihr _) (ihr _) (fun ha hb => .ge ha hb) h
    case Equals a b =>
      split at h
      · next a0 b0 ha hb =>
        cases h; exact .eqSigned (ihp ha) (ihp hb)
      · exact lowerEq_lowers (fun _ _ => ih) (fun _ _ => ih) h
    case Not => exact lowerNot_lowers (fun _ _ _ h => ih h) h
    case And => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers (fun _ _ _ h => ih h) hes).1
    case Or => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers (fun _ _ _ h => ih h) hes).2
    case Implies => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .implies (ihk ha) (atK_lowers (fun _ _ hr => ih hr) hb)
    case IfExpr => obtain ⟨_, hc, h⟩ := h; exact lowerIte_lowers (fun _ _ _ h => ih h) (ihk hc) h
    case Assume => obtain ⟨_, hp, _, _, ha, rfl, rfl⟩ := h; exact .assume (ihk hp) (ih ha)
    case FunctionInvocation f tps es =>
      split at h
      · rename_i g ks k0 hf
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hes, rfl, rfl⟩ := h
        obtain ⟨o, ho, hi⟩ := funAt_spec hf
        exact .call ho hi (argsAt_lowers ihr hes)
      · split at h
        · rename_i g ks k0 hf
          split at h
          · rename_i hk
            simp only [Bool.and_eq_true] at hk
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, hes, rfl, rfl⟩ := h
            exact .callG hf hk.1 hk.2 (argsAt_lowers ihr hes)
          · cases h
        · split at h
          · obtain ⟨s, -, h⟩ := List.exists_of_findSome?_eq_some h
            split at h
            · next hr => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .read hr (ihk ha)
            · cases h
          · cases h
    case ADT c tps es =>
      split at h
      · next hq =>
        obtain ⟨hcl, hq⟩ := absAt_spec hq
        split at h
        · cases h
        next hpi =>
        split at h
        · split at h
          · next hc =>
            obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
            exact .quot hq hcl hc (ihk ha) fun (hp : S.isPartial = true) => by
              cases hi : S.invs c
              · have hi' : (S.at []).invs c = none := hi
                simp [LSig.invTrue, hi']
              · simp [hp, hi] at hpi
          · cases h
        · cases h
      split at h
      · rename_i c' hc
        split at h
        · exact lowerInv_lowers (fun _ _ _ _ h => ih h) (ctorAt_spec hc) h
        rename_i hpi
        have hni : S.isPartial = true → S.invTrue c es = true := fun hp => by
          cases hi : S.invs c
          · simp [LSig.invTrue, hi]
          · simp [hp, hi] at hpi
        have hany : (argsAt (lowerIn S lc n X Γ) es (es.map fun _ => .any)).map
            (fun es' => (Expr.ADT c' [] es', LK.any)) = some (e', k) →
            Lowers S Γ (.ADT c tps es) e' k := by
          intro h
          obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .adt (ctorAt_spec hc) (argsAt_lowers ihr hes) (subAny_map es) hni
        split at h
        · next s ks hk =>
          obtain ⟨hcl, hk⟩ := kindsAt_spec hk
          split at h
          · next es' hes =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .adtData (ctorAt_spec hc) hk hcl (argsAt_lowers ihr hes) hni
          · exact hany h
        · exact hany h
      · cases h
    case IsConstructor =>
      split at h
      · next hr =>
        cases h
        obtain ⟨s, -, h⟩ := List.exists_of_findSome?_eq_some hr
        split at h
        · next hc => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .isCtorData hc (ihk ha)
        · cases h
      · split at h
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .isCtor (by assumption) (ihk ha)
        · cases h
    case ADTSelector a f =>
      split at h
      · obtain ⟨s, -, h⟩ := List.exists_of_findSome?_eq_some h
        split at h
        · next hr => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .selRead hr (ihk ha)
        · cases h
      next hqf =>
      replace hqf : S.quotf f = false := by simpa using hqf
      split at h
      · next hr =>
        cases h
        obtain ⟨s, -, h⟩ := List.exists_of_findSome?_eq_some hr
        split at h
        · next hf hk =>
          obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .selData hf hk hqf (ihk ha)
        · cases h
      · split at h
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .sel (by assumption) hqf (ihk ha)
        · cases h
    case Tuple es =>
      obtain ⟨es', ks, h1, rfl, rfl⟩ := h
      exact lowerTuple_lowers ihr h1
    case TupleSelect a i =>
      cases a with
      | Tuple es =>
        simp only at h
        split at h
        · next ei hi =>
          split at h
          · exact selectAt_lowers (fun _ _ h => ih h) h
          · next hT =>
            refine .tupleSel hi (ih h) fun (hp : S.strict = true) a ha => ?_
            simp [hp] at hT
            cases h1 : exprEq 1000 a ei
            · exact .inr (totalB_sound (hT a ha h1))
            · exact .inl (exprEq_eq _ _ _ h1)
        · cases h
      | _ => exact selectAt_lowers (fun _ _ h => ih h) h
    case FiniteSet es T =>
      have hmk : ∀ {ek : LK},
          (if S.insOk ek then do
            let es' ← argsAt (lowerIn S lc n X Γ) es (es.map fun _ => ek)
            pure (.FiniteSet es' (lowSetTy S (instTy S.tenv T)), .mset (S.storedTy T) ek)
          else none) = some (e', k) →
          Lowers S Γ (.FiniteSet es T) e' k := by
        intro ek hr
        split at hr
        · next hok =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨es', hes, rfl, rfl⟩ := hr
          exact .foldSet hok rfl rfl (storedTy_ok S T) (argsAt_lowers ihr hes) rfl
            (fun _ h => h) (fun _ h => h) fun _ => .inr ⟨rfl, _, rfl⟩
        · cases hr
      split at h
      · exact hmk h
      · split at h
        · split at h
          · exact hmk h
          · cases h
        · cases h
    case SetAdd t a =>
      obtain ⟨t', kt, ht, h⟩ := h
      split at h
      · next A ek =>
        split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨a', ha, h⟩ := h
          split at h
          · next T =>
            split at h
            · next hT =>
              simp only [Bool.and_eq_true] at hT
              cases h
              exact .foldSet (es := [a]) (es1' := [a']) hok rfl rfl hT.2
                (.tupleCons (ihk ha) .tupleNil) rfl (fun _ h => h) (fun _ h => h)
                fun _ => .inr ⟨rfl, _, rfl⟩
            · cases h
              exact .setAdd hok (ih ht) (ihk ha)
          · cases h
            exact .setAdd hok (ih ht) (ihk ha)
        · cases h
      · cases h
    case ElementOfSet a t =>
      obtain ⟨t', kt, ht, h⟩ := h
      split at h
      · split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨a', ha, rfl, rfl⟩ := h
          exact .member hok (ihk ha) (ih ht)
        · cases h
      · cases h
    case SubsetOf a b =>
      obtain ⟨_, ka, ha, h⟩ := h
      split at h
      · split at h
        · next hok =>
          obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
          exact .subset hok (ihk ha') (ihk hb')
        · cases h
      · cases h
    case SetUnion => exact setBinOp_lowers .setUnion (fun _ _ => ih) (fun _ _ => ih) h
    case SetIntersection => exact setBinOp_lowers .setInter (fun _ _ => ih) (fun _ _ => ih) h
    case SetDifference => exact setBinOp_lowers .setDiff (fun _ _ => ih) (fun _ _ => ih) h
    case FiniteMap ps d K V =>
      split at h
      · split at h
        · next hg =>
          rw [Bool.and_eq_true] at hg
          cases ps with
          | nil =>
            simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨d', hd, rfl, rfl⟩ := h
            exact .constMap hg.1 (storedTy_ok S K) (storedTy_ok S V) hg.2 (ihk hd)
          | cons p ps' =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨d', hd, hrest⟩ := h
            split at hrest
            · next hok =>
              split at hrest <;>
                simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hrest
              · next hdt =>
                obtain ⟨m', hm, rfl, rfl⟩ := hrest
                exact lowerMapPairs_lowers ihk hok (chk_def hdt)
                  (.constMap hg.1 (storedTy_ok S K) (storedTy_ok S V) hg.2 (ihk hd)) hm
              · obtain ⟨m', hm, rfl, rfl⟩ := hrest
                exact lowerMapLet_lowers ihr hok hg.1 (storedTy_ok S K) (storedTy_ok S V) hg.2 hm
            · cases hrest
        · cases h
      · cases h
    case MapApply m x =>
      obtain ⟨m', km, hm, h⟩ := h
      split at h
      · split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, rfl, rfl⟩ := h
          exact .mapApply hok (ih hm) (ihk hx)
        · cases h
      · cases h
    case MapUpdated m x y =>
      obtain ⟨m', km, hm, h⟩ := h
      split at h
      · split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, y', hy, rfl, rfl⟩ := h
          exact .mapUpdated hok (ih hm) (ihk hx) (ihk hy)
        · cases h
      · cases h
    case MapMerge t a b =>
      obtain ⟨b', kb, hb, h⟩ := h
      split at h
      · split at h
        · next hw =>
          simp only [Bool.and_eq_true] at hw
          split at h
          · split at h
            · next hg =>
              simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨t', ht, a', ha, rfl, rfl⟩ := h
              exact .mapMerge hg hw.1.1 hw.1.2 (by simpa using hw.2) rfl (ihk ht) (ihk ha) (ih hb)
            · cases h
          · cases h
        · cases h
      · cases h
    case FPLiteral e s x =>
      split at h
      · next hb => cases h; exact .fpLit (bvBitsOk_spec hb)
      · cases h
    case RoundNearestTiesToEven => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RNE
    case RoundNearestTiesToAway => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RNA
    case RoundTowardPositive => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTP
    case RoundTowardNegative => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTN
    case RoundTowardZero => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTZ
    case FPEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .eq) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPLessThan a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .lt) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPGreaterThan a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .gt) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPLessEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .le) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPGreaterEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .ge) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPIsZero a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .ZeroClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsInfinite a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .InfiniteClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNaN a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NaNClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNegative a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NegativeClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsPositive a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .PositiveClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNormal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NormalClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsSubnormal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .SubnormalClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPUMinus a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpUn (u := .neg) (fpLookup_spec hg) hes (ih ha)
        · cases h
      · cases h
    case FPAbs a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpUn (u := .abs) (fpLookup_spec hg) hes (ih ha)
        · cases h
      · cases h
    case FPMin a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpBin (o := .min) (fpLookup_spec hg) hes (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPMax a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpBin (o := .max) (fpLookup_spec hg) hes (ih ha) (ihk hb)
        · cases h
      · cases h
    case Sqrt r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpRUn (u := .sqrt) (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPRound r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpRUn (u := .rti) (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPAdd r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .add) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPSub r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .sub) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPMul r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .mul) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPDiv r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .div) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPFMA r a b c =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, c', hc, g, hg, rfl, rfl⟩ := h
          exact .fpFma (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb) (ihk hc)
        · cases h
      · cases h
    case FPCast es ss r a =>
      split at h
      · next hes =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨r', hr, a', ka, ha, h⟩ := h
        split at h
        · next e2 s2 =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpCast (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · next sg w =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfBv (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · next w =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfBv (fpLookup_spec hg) hes (ihk hr) (.ofSbv (ih ha))
        · simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfReal (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPFromBinary es ss a =>
      split at h
      · next hes =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨a', ka, ha, h⟩ := h
        split at h
        · next sg w =>
          split at h
          · next hw =>
            simp only [beq_iff_eq] at hw
            subst hw
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨g, hg, rfl, rfl⟩ := h
            exact .fpFromBits (fpLookup_spec hg) hes (ih ha)
          · cases h
        · next w =>
          split at h
          · next hw =>
            simp only [beq_iff_eq] at hw
            subst hw
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨g, hg, rfl, rfl⟩ := h
            exact .fpFromBits (fpLookup_spec hg) hes (.ofSbv (ih ha))
          · cases h
        · cases h
      · cases h
    case FPToReal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpToReal (fpLookup_spec hg) (ih ha)
      · cases h
    case FPToBV w sg r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next res hres =>
          split at hres
          · next hc =>
            exact lowerFpToBvEnc_lowers (ihk hr) (ih ha) (chk_rm hc) (by rw [← h]; exact hres)
          · cases hres
        · exact fpToBvDirect_lowers (ihk hr) (ih ha) h
      · cases h
    case Application f es =>
      obtain ⟨f', kf, hf, h⟩ := h
      exact lowerApp_lowers ihr (ih hf) h
    case UninterpretedCall f tps es => exact lowerUnint_lowers ihr h
    case Lambda ps b =>
      split at h
      · split at h
        · rename_i k hl
          split at h
          · rename_i hc
            obtain ⟨as, has, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            exact .lam (S := S.at []) (LSig.lamOf_spec hl) (capArgs_spec (S := S) has)
              (List.all_eq_true.mp hc)
          · cases h
        · cases h
      · cases h
    case Forall ps b =>
      split at h
      · next ks gs hks =>
        obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.mp h
        cases h
        split at hks
        · cases hks
        next hl =>
        exact .forallQ (Bool.eq_false_iff.mpr hl) (quantKs_spec hks).1 (quantKs_spec hks).2.1
          (quantKs_spec hks).2.2 (atK_lowers (fun _ _ hr => ih hr) hb')
      · cases h
    case PropAssume =>
      by_cases hpa : S.propAsm = true
      · simp only [hpa, ite_true, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
          Prod.exists] at h
        obtain ⟨_, hp, _, _, ha, rfl, rfl⟩ := h
        exact .propAssume hpa (ihk hp) (ih ha)
      · simp [hpa] at h
    case PropNot => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .propNot (ihk ha)
    case PropImplies =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .propImplies (ihk ha) (ihk hb)
    case PropEquals =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .propEquals (ihk ha) (ihk hb)
    case PropIf =>
      obtain ⟨_, hc, _, ha, _, hb, rfl, rfl⟩ := h; exact .propIf (ihk hc) (ihk ha) (ihk hb)
    case PropAnd =>
      obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact (propAll_lowers ihr hes).1
    case PropOr =>
      obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact (propAll_lowers ihr hes).2

/-- What `lower` gives an expression is what it is lowered to, at the kind it gives. -/
theorem lower_lowers (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : lower S lc n Γ e = some (e', k)) : Lowers S Γ e e' k :=
  lowerIn_lowers n h

end Inox.Lowered
