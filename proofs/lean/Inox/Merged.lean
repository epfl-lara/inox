/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.MonoAll
import Mathlib.Tactic.CasesM

/-!
# A first-order closure in a larger program

A program `P'` that has the functions, the constructors and the sorts of `P`, and more, evaluates
a first-order expression (`fo`) as `P` does, where `P` evaluates it to a value
(`eval_ext`). An expression is first-order where it makes no closure and applies none, makes no
set, bag or map, and quantifies over simple types only (`simpleTy`). The programs have no function
equality and no equality of their own for their sorts, so values are compared in the same way in
both (`value_eq_ext`), and simple types have the same values in both. So a ground closure of a
first-order body that `P` applies to values has the same result in `P'` (`apply_ext`).
-/

namespace Inox.Merged

open Inox.Semantics Inox.Bridge

mutual
/-- A simple type: its values have no closures, and its typing calls no function. -/
def simpleTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => simpleTys ts
  | _ => false

/-- Simple types. -/
def simpleTys : List Ty → Bool
  | [] => true
  | t :: ts => simpleTy t && simpleTys ts
end

/-- Parameters of simple types. -/
def simplePs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => simpleTy t && simplePs ps

mutual
/-- The expression is first-order: it makes no closure and applies none, makes no set, bag or
map, makes no proposition, and its Boolean quantifiers are over simple types (`simpleTy`). -/
def fo : Expr → Bool
  | .Assume x0 x1 => fo x0 && fo x1
  | .Variable _ => true
  | .Let _ x1 x2 => fo x1 && fo x2
  | .Application _ _ => false
  | .Lambda _ _ => false
  | .Forall _ _ => false
  | .BoolForall x0 x1 => simplePs x0 && fo x1
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ => false
  | .PropAssume x0 x1 => fo x0 && fo x1
  | .UninterpretedCall _ _ x2 => foL x2
  | .Error => true
  | .FunctionInvocation _ _ x2 => foL x2
  | .IfExpr x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ _ x2 => foL x2
  | .IsConstructor x0 _ => fo x0
  | .ADTSelector x0 _ => fo x0
  | .Equals x0 x1 => fo x0 && fo x1
  | .And x0 => foL x0
  | .Or x0 => foL x0
  | .Implies x0 x1 => fo x0 && fo x1
  | .Not x0 => fo x0
  | .StringConcat x0 x1 => fo x0 && fo x1
  | .SubString x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .StringLength x0 => fo x0
  | .Plus x0 x1 => fo x0 && fo x1
  | .Minus x0 x1 => fo x0 && fo x1
  | .UMinus x0 => fo x0
  | .Times x0 x1 => fo x0 && fo x1
  | .Division x0 x1 => fo x0 && fo x1
  | .Remainder x0 x1 => fo x0 && fo x1
  | .Modulo x0 x1 => fo x0 && fo x1
  | .LessThan x0 x1 => fo x0 && fo x1
  | .GreaterThan x0 x1 => fo x0 && fo x1
  | .LessEquals x0 x1 => fo x0 && fo x1
  | .GreaterEquals x0 x1 => fo x0 && fo x1
  | .BVNot x0 => fo x0
  | .BVAnd x0 x1 => fo x0 && fo x1
  | .BVOr x0 x1 => fo x0 && fo x1
  | .BVXor x0 x1 => fo x0 && fo x1
  | .BVShiftLeft x0 x1 => fo x0 && fo x1
  | .BVAShiftRight x0 x1 => fo x0 && fo x1
  | .BVLShiftRight x0 x1 => fo x0 && fo x1
  | .BVNarrowingCast x0 _ => fo x0
  | .BVWideningCast x0 _ => fo x0
  | .BVUnsignedToSigned x0 => fo x0
  | .BVSignedToUnsigned x0 => fo x0
  | .BVToInt x0 => fo x0
  | .IntToBV _ _ x2 => fo x2
  | .FPEquals x0 x1 => fo x0 && fo x1
  | .FPAdd x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .FPSub x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .FPUMinus x0 => fo x0
  | .FPFMA x0 x1 x2 x3 => fo x0 && fo x1 && fo x2 && fo x3
  | .FPMul x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .FPDiv x0 x1 x2 => fo x0 && fo x1 && fo x2
  | .FPAbs x0 => fo x0
  | .FPMax x0 x1 => fo x0 && fo x1
  | .FPMin x0 x1 => fo x0 && fo x1
  | .FPRound x0 x1 => fo x0 && fo x1
  | .Sqrt x0 x1 => fo x0 && fo x1
  | .FPCast _ _ x2 x3 => fo x2 && fo x3
  | .FPFromBinary _ _ x2 => fo x2
  | .FPToBV _ _ x2 x3 => fo x2 && fo x3
  | .FPToReal x0 => fo x0
  | .FPLessThan x0 x1 => fo x0 && fo x1
  | .FPGreaterThan x0 x1 => fo x0 && fo x1
  | .FPLessEquals x0 x1 => fo x0 && fo x1
  | .FPGreaterEquals x0 x1 => fo x0 && fo x1
  | .FPIsZero x0 => fo x0
  | .FPIsInfinite x0 => fo x0
  | .FPIsNaN x0 => fo x0
  | .FPIsNegative x0 => fo x0
  | .FPIsPositive x0 => fo x0
  | .FPIsNormal x0 => fo x0
  | .FPIsSubnormal x0 => fo x0
  | .Tuple x0 => foL x0
  | .TupleSelect x0 _ => fo x0
  | .FiniteSet _ _ => false
  | .SetAdd _ _ => false
  | .ElementOfSet _ _ => false
  | .SubsetOf _ _ => false
  | .SetIntersection _ _ => false
  | .SetUnion _ _ => false
  | .SetDifference _ _ => false
  | .FiniteBag _ _ => false
  | .BagAdd _ _ => false
  | .MultiplicityInBag _ _ => false
  | .BagIntersection _ _ => false
  | .BagUnion _ _ => false
  | .BagDifference _ _ => false
  | .FiniteMap _ _ _ _ => false
  | .MapApply _ _ => false
  | .MapUpdated _ _ _ => false
  | .MapMerge _ _ _ => false
/-- The expressions are first-order. -/
def foL : List Expr → Bool
  | [] => true
  | e :: es => fo e && foL es
/-- The pairs of expressions are first-order. -/
def foP : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => fo a && fo b && foP es
end

theorem foL_mem : ∀ {es : List Expr} {a : Expr}, foL es = true → a ∈ es → fo a = true
  | e :: es, a, h, hm => by
    simp only [foL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact foL_mem h.2 hm

section
variable {O : Oracle} {P P' : Program} {fuel : Int}

/-- `r'` is `r` where `r` is a value. -/
def Sim {α : Type} (r r' : Result α) : Prop := ∀ v, r = .Ok v → r' = .Ok v

theorem Sim.refl {α : Type} (r : Result α) : Sim r r := fun _ h => h

theorem Sim.of_eq {α : Type} {r r' : Result α} (h : r = r') : Sim r r' := h ▸ Sim.refl r

/-! ## Comparisons -/

/-- `x` and `y` are compared in the same way in `P` and in `P'`. -/
def VE (O : Oracle) (P P' : Program) (x y : Value) : Prop :=
  ∀ fuel, O.value_eq P fuel x y = O.value_eq P' fuel x y

theorem values_eq_ext (hO : O.Sound) :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, VE O P P' x y) →
      O.values_eq P fuel xs ys = O.values_eq P' fuel xs ys
  | [], ys, _ => by rw [hO.values_eq, hO.values_eq]
  | x :: xr, [], _ => by rw [hO.values_eq, hO.values_eq]
  | x :: xr, y :: yr, h => by
    rw [hO.values_eq, hO.values_eq]
    dsimp only
    rw [h x List.mem_cons_self y List.mem_cons_self,
      values_eq_ext hO fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

theorem set_contains_ext (hO : O.Sound) {v : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, VE O P P' x v) →
      O.set_contains P fuel xs v = O.set_contains P' fuel xs v
  | [], _ => by rw [hO.set_contains, hO.set_contains]
  | x :: rest, h => by
    rw [hO.set_contains, hO.set_contains]
    dsimp only
    rw [h x List.mem_cons_self, set_contains_ext hO fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem subset_ext (hO : O.Sound) {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, VE O P P' y x) →
      O.subset P fuel xs ys = O.subset P' fuel xs ys
  | [], _ => by rw [hO.subset, hO.subset]
  | x :: rest, h => by
    rw [hO.subset, hO.subset]
    dsimp only
    rw [set_contains_ext hO fun y hy => h x List.mem_cons_self y hy,
      subset_ext hO fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem bag_get_ext (hO : O.Sound) {v : Value} :
    ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → VE O P P' x v) →
      O.bag_get P fuel xs v = O.bag_get P' fuel xs v
  | [], _ => by rw [hO.bag_get, hO.bag_get]
  | .BagEntry x n :: rest, h => by
    rw [hO.bag_get, hO.bag_get]
    dsimp only
    rw [h x n List.mem_cons_self,
      bag_get_ext hO fun a k ha => h a k (List.mem_cons_of_mem _ ha)]

theorem sub_bag_ext (hO : O.Sound) {ys : List BagEntry} :
    ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs →
      ∀ y m, BagEntry.BagEntry y m ∈ ys → VE O P P' y x) →
      O.sub_bag P fuel xs ys = O.sub_bag P' fuel xs ys
  | [], _ => by rw [hO.sub_bag, hO.sub_bag]
  | .BagEntry x n :: rest, h => by
    rw [hO.sub_bag, hO.sub_bag]
    dsimp only
    rw [bag_get_ext hO fun y m hy => h x n List.mem_cons_self y m hy,
      sub_bag_ext hO fun a k ha => h a k (List.mem_cons_of_mem _ ha)]

theorem map_get_ext (hO : O.Sound) {k d : Value} :
    ∀ {xs : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → VE O P P' x k) →
      O.map_get P fuel xs k d = O.map_get P' fuel xs k d
  | [], _ => by rw [hO.map_get, hO.map_get]
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get, hO.map_get]
    dsimp only
    rw [h x v List.mem_cons_self,
      map_get_ext hO fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem map_get_mem (hO : O.Sound) {k d r : Value} :
    ∀ {xs : List MapEntry}, O.map_get P fuel xs k d = .Ok r → r = d ∨ ∃ x, MapEntry.MapEntry x r ∈ xs
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases map_get_mem hO h with h | ⟨y, hy⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy⟩
    · cases h
    · cases h

theorem same_entries_ext (hO : O.Sound) {ks0 xs ys : List MapEntry} {d e : Value}
    (hx : ∀ k u, MapEntry.MapEntry k u ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs → VE O P P' x k)
    (hy : ∀ k u, MapEntry.MapEntry k u ∈ ks0 → ∀ y v, MapEntry.MapEntry y v ∈ ys → VE O P P' y k)
    (hv : ∀ a, (a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs) → ∀ b,
      (b = e ∨ ∃ y, MapEntry.MapEntry y b ∈ ys) → VE O P P' a b) :
    ∀ {ks : List MapEntry}, (∀ k u, MapEntry.MapEntry k u ∈ ks → MapEntry.MapEntry k u ∈ ks0) →
      O.same_entries P fuel ks xs d ys e = O.same_entries P' fuel ks xs d ys e
  | [], _ => by rw [hO.same_entries, hO.same_entries]
  | .MapEntry k u :: rest, hk => by
    rw [hO.same_entries, hO.same_entries]
    dsimp only
    have hk0 := hk k u List.mem_cons_self
    rw [← map_get_ext hO (hx k u hk0), ← map_get_ext hO (hy k u hk0)]
    split
    · rename_i a ha
      split
      · rename_i b hb
        rw [← hv a (map_get_mem hO ha) b (map_get_mem hO hb),
          same_entries_ext hO hx hy hv fun k u h => hk k u (List.mem_cons_of_mem _ h)]
      · rfl
      · rfl
    · rfl
    · rfl

theorem lt_of_mem_entry {x : Value} {n : Int} {xs : List BagEntry}
    (h : BagEntry.BagEntry x n ∈ xs) : sizeOf x < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  simp only [BagEntry.BagEntry.sizeOf_spec] at this
  omega

theorem lt_of_mem_key {x v : Value} {xs : List MapEntry}
    (h : MapEntry.MapEntry x v ∈ xs) : sizeOf x < sizeOf xs ∧ sizeOf v < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  simp only [MapEntry.MapEntry.sizeOf_spec] at this
  omega

/-- Without function equality and without equalities of their sorts, two programs compare
values in the same way. -/
theorem value_eq_ext (hO : O.Sound) {fs cs ss is fs' cs' ss' is'}
    (hs : ∀ c, sort_equality (.Program fs cs ss is .NoFunctionEquality ft) c = none)
    (hs' : ∀ c, sort_equality (.Program fs' cs' ss' is' .NoFunctionEquality ft) c = none) :
    ∀ (M : Nat) (a b : Value), max (sizeOf a) (sizeOf b) < M →
      VE O (.Program fs cs ss is .NoFunctionEquality ft)
        (.Program fs' cs' ss' is' .NoFunctionEquality ft) a b
  | 0, _, _, h => by omega
  | M + 1, a, b, h => by
    have ih := value_eq_ext hO hs hs' M
    intro fuel
    rw [hO.value_eq, hO.value_eq]
    cases a with
    | TupleV xs =>
      cases b <;> try rfl
      rename_i ys
      simp only [Value.TupleV.sizeOf_spec] at h
      exact values_eq_ext hO fun x hx y hy => ih x y (by
        have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
    | SetV _ xs =>
      cases b <;> try rfl
      rename_i ys
      simp only [Value.SetV.sizeOf_spec] at h
      dsimp only
      rw [subset_ext hO fun x hx y hy => ih y x (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega),
        subset_ext (xs := ys) hO fun x hx y hy => ih y x (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)]
    | BagV _ xs =>
      cases b <;> try rfl
      rename_i ys
      simp only [Value.BagV.sizeOf_spec] at h
      dsimp only
      rw [sub_bag_ext hO fun x n hx y m hy => ih y x (by
          have := lt_of_mem_entry hx; have := lt_of_mem_entry hy; omega),
        sub_bag_ext (xs := ys) hO fun x n hx y m hy => ih y x (by
          have := lt_of_mem_entry hx; have := lt_of_mem_entry hy; omega)]
    | MapV _ _ xs d =>
      cases b <;> try rfl
      rename_i ys e
      simp only [Value.MapV.sizeOf_spec] at h
      dsimp only
      have hv : ∀ a, (a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs) → ∀ b,
          (b = e ∨ ∃ y, MapEntry.MapEntry y b ∈ ys) →
          VE O (.Program fs cs ss is .NoFunctionEquality ft)
          (.Program fs' cs' ss' is' .NoFunctionEquality ft) a b := by
        intro a ha b hb
        refine ih a b ?_
        rcases ha with rfl | ⟨x, hx⟩ <;> rcases hb with rfl | ⟨y, hy⟩
        · omega
        · have := (lt_of_mem_key hy).2; omega
        · have := (lt_of_mem_key hx).2; omega
        · have := (lt_of_mem_key hx).2; have := (lt_of_mem_key hy).2; omega
      rw [← hv d (.inl rfl) e (.inl rfl)]
      split
      · rename_i same _
        split
        · rw [same_entries_ext (ks0 := xs) hO
            (fun k u hk x v hx => ih x k (by
              have := (lt_of_mem_key hk).1; have := (lt_of_mem_key hx).1; omega))
            (fun k u hk y v hy => ih y k (by
              have := (lt_of_mem_key hk).1; have := (lt_of_mem_key hy).1; omega))
            hv fun _ _ h => h]
          split
          · rename_i l _
            split
            · exact same_entries_ext (ks0 := ys) hO
                (fun k u hk x v hx => ih x k (by
                  have := (lt_of_mem_key hk).1; have := (lt_of_mem_key hx).1; omega))
                (fun k u hk y v hy => ih y k (by
                  have := (lt_of_mem_key hk).1; have := (lt_of_mem_key hy).1; omega))
                hv fun _ _ h => h
            · rfl
          · rfl
          · rfl
        · rfl
      · rfl
      · rfl
    | ADTV c tps xs =>
      cases b <;> try rfl
      rename_i d _ ys
      simp only [Value.ADTV.sizeOf_spec] at h
      dsimp only
      rw [hs c, hs' c]
      dsimp only
      split
      · exact values_eq_ext hO fun x hx y hy => ih x y (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
      · rfl
    | _ => rfl

mutual
/-- The typing of values of simple types is well-founded. -/
theorem simple_wf {Q : Program} :
    ∀ (T : Ty), simpleTy T = true → ∀ env v, O.WF (.has_type Q env v T)
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _
  | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _ => by wf_leaf
  | .TupleType ts, h, env, v => by
    cases v
    case TupleV vs =>
      have w := simples_wf (Q := Q) ts (by simpa [simpleTy] using h) env vs
      wf_of [w]
    all_goals wf_leaf
  | .TypeParameter _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .ADTType _ _, h, _, _
  | .RefinementType _ _ _, h, _, _ | .PropType, h, _, _ | .PiType _ _, h, _, _
  | .SigmaType _ _, h, _, _ => by simp [simpleTy] at h

theorem simples_wf {Q : Program} :
    ∀ (ts : List Ty), simpleTys ts = true → ∀ env vs, O.WF (.have_types Q env vs ts)
  | [], _, env, vs => by cases vs <;> wf_leaf
  | t :: ts, h, env, vs => by
    simp only [simpleTys, Bool.and_eq_true] at h
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      have w1 := simple_wf (Q := Q) t h.1 env v
      have w2 := simples_wf (Q := Q) ts h.2 env rest
      wf_of [w1, w2]
end

theorem simplePs_wf {Q : Program} :
    ∀ (ps : List Param), simplePs ps = true → ∀ env vs, O.WF (.params_have_types Q env vs ps)
  | [], _, env, vs => by cases vs <;> wf_leaf
  | .Param x t :: ps, h, env, vs => by
    simp only [simplePs, Bool.and_eq_true] at h
    cases vs with
    | nil => wf_leaf
    | cons v rest =>
      have w1 := simple_wf (O := O) (Q := Q) t h.1 env v
      have w2 := simplePs_wf (Q := Q) ps h.2 (env_bind env x v) rest
      wf_of [w1, w2]

/-- Discharges the well-foundedness of a question of the typing of simple types. -/
macro "swf" : tactic => `(tactic| first | wf_leaf | assumption | exact simple_wf _ (by assumption) _ _ | exact simple_wf _ (by simpa [simpleTy, simpleTys] using ‹_›) _ _ | exact simples_wf _ (by simpa [simpleTys] using ‹_›) _ _ | exact simplePs_wf _ (by simpa [simplePs] using ‹_›) _ _)

mutual
/-- A simple type has the same values in any two programs, in any environments. -/
theorem has_type_ext (hO : O.Sound) :
    ∀ (T : Ty), simpleTy T = true → ∀ env env' v, O.has_type P env v T = O.has_type P' env' v T
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _
  | .CharType, _, _, _, _ | .RealType, _, _, _, _ | .StringType, _, _, _, _
  | .BVType _ _, _, _, _, _ | .FPType _ _, _, _, _, _ | .RoundingModeType, _, _, _, _ => by
    (rw [hO.has_type, hO.has_type] <;> try swf)
  | .TupleType ts, h, env, env', v => by
    (rw [hO.has_type, hO.has_type] <;> try swf)
    cases v <;> try rfl
    exact have_types_ext hO ts (by simpa [simpleTy] using h) env env' _

theorem have_types_ext (hO : O.Sound) :
    ∀ (ts : List Ty), simpleTys ts = true → ∀ env env' vs,
      O.have_types P env vs ts = O.have_types P' env' vs ts
  | [], _, env, env', vs => by
    (rw [hO.have_types, hO.have_types] <;> try swf)
  | t :: ts, h, env, env', vs => by
    simp only [simpleTys, Bool.and_eq_true] at h
    (rw [hO.have_types, hO.have_types] <;> try swf)
    cases vs with
    | nil => rfl
    | cons v rest =>
      dsimp only
      rw [has_type_ext hO t h.1 env env' v, have_types_ext hO ts h.2 env env' rest]
end

theorem params_have_types_ext (hO : O.Sound) :
    ∀ (ps : List Param), simplePs ps = true → ∀ env env' vs,
      O.params_have_types P env vs ps = O.params_have_types P' env' vs ps
  | [], _, env, env', vs => by
    (rw [hO.params_have_types, hO.params_have_types] <;> try swf)
  | .Param x t :: ps, h, env, env', vs => by
    simp only [simplePs, Bool.and_eq_true] at h
    (rw [hO.params_have_types, hO.params_have_types] <;> try swf)
    cases vs with
    | nil => rfl
    | cons v rest =>
      dsimp only
      rw [has_type_ext hO t h.1 env env' v, params_have_types_ext hO ps h.2 _ _ rest]

/-! ## Evaluation -/

macro "sim_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | (intro _ hc; cases hc; done)
  | (rw [$h _ heq]; dsimp only)))

theorem lk_cons {vs vs' : List Binding} (h : ∀ x, Sim (lookup_var vs x) (lookup_var vs' x))
    (y : Id) (v : Value) :
    ∀ x, Sim (lookup_var (.Binding y v :: vs) x) (lookup_var (.Binding y v :: vs') x) := by
  intro x
  simp only [lookup_var]
  split
  · exact Sim.refl _
  · exact h x

theorem lk_append {vs vs' : List Binding} (h : ∀ x, Sim (lookup_var vs x) (lookup_var vs' x)) :
    ∀ bs : List Binding, ∀ x,
      Sim (lookup_var (append_env bs vs) x) (lookup_var (append_env bs vs') x)
  | [] => by simpa [append_env] using h
  | .Binding y v :: bs => by
    simp only [append_env]
    exact lk_cons (lk_append h bs) y v

section
variable {O : Oracle} {P P' : Program} {n : Int}

theorem sim_bool {env env' : Env} {e : Expr} (h : Sim (eval O P n env e) (eval O P' n env' e)) :
    Sim (eval_bool O P n env e) (eval_bool O P' n env' e) := by
  rw [eval_bool, eval_bool]; sim_step h; exact Sim.refl _

theorem sim_int {env env' : Env} {e : Expr} (h : Sim (eval O P n env e) (eval O P' n env' e)) :
    Sim (eval_int O P n env e) (eval_int O P' n env' e) := by
  rw [eval_int, eval_int]; sim_step h; exact Sim.refl _

theorem sim_rm {env env' : Env} {e : Expr} (h : Sim (eval O P n env e) (eval O P' n env' e)) :
    Sim (eval_rm O P n env e) (eval_rm O P' n env' e) := by
  rw [eval_rm, eval_rm]; sim_step h; exact Sim.refl _

theorem sim_string {env env' : Env} {e : Expr}
    (h : Sim (eval O P n env e) (eval O P' n env' e)) :
    Sim (eval_string O P n env e) (eval_string O P' n env' e) := by
  rw [eval_string, eval_string]; sim_step h; exact Sim.refl _

theorem sim_list {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (eval O P n env a) (eval O P' n env' a)) →
      Sim (eval_list O P n env es) (eval_list O P' n env' es)
  | [], _ => by rw [eval_list, eval_list]; exact Sim.refl _
  | e :: rest, h => by
    rw [eval_list, eval_list]
    sim_step (h e List.mem_cons_self)
    sim_step (sim_list fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sim.refl _

theorem sim_and {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (eval O P n env a) (eval O P' n env' a)) →
      Sim (eval_and O P n env es) (eval_and O P' n env' es)
  | [], _ => by rw [eval_and, eval_and]; exact Sim.refl _
  | e :: rest, h => by
    rw [eval_and, eval_and]
    sim_step (sim_bool (h e List.mem_cons_self))
    split
    · exact sim_and fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sim.refl _

theorem sim_or {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (eval O P n env a) (eval O P' n env' a)) →
      Sim (eval_or O P n env es) (eval_or O P' n env' es)
  | [], _ => by rw [eval_or, eval_or]; exact Sim.refl _
  | e :: rest, h => by
    rw [eval_or, eval_or]
    sim_step (sim_bool (h e List.mem_cons_self))
    split
    · exact Sim.refl _
    · exact sim_or fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem and_then_ok (a b : Bool) : and_then (.Ok a) (.Ok b) = .Ok (a && b) := by
  cases a <;> rfl

mutual
/-- Values of simple types are typed with fuel as without. -/
theorem typed_at_simple (hO : O.Sound) {Q : Program} {fuel : Int} :
    ∀ (t : Ty), simpleTy t = true → ∀ env v, O.typed_at Q fuel env v t = .Ok (O.has_type Q env v t)
  | .TupleType ts, h, env, v => by
    simp only [simpleTy] at h
    (rw [hO.typed_at, hO.has_type] <;> try swf)
    cases v <;> simp only [have_types_at_simple hO ts h]
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ => by rw [hO.typed_at, hO.has_type _ _ _ _ (by wf_leaf)]
  | .TypeParameter _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .ADTType _ _, h, _, _
  | .RefinementType _ _ _, h, _, _ | .PropType, h, _, _ | .PiType _ _, h, _, _
  | .SigmaType _ _, h, _, _ => by simp [simpleTy] at h

theorem have_types_at_simple (hO : O.Sound) {Q : Program} {fuel : Int} :
    ∀ (ts : List Ty), simpleTys ts = true → ∀ env vs,
      O.have_types_at Q fuel env vs ts = .Ok (O.have_types Q env vs ts)
  | [], _, env, vs => by
    (rw [hO.have_types_at, hO.have_types] <;> try swf); cases vs <;> rfl
  | t :: ts, h, env, vs => by
    simp only [simpleTys, Bool.and_eq_true] at h
    (rw [hO.have_types_at, hO.have_types] <;> try swf)
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only [typed_at_simple hO t h.1, have_types_at_simple hO ts h.2, and_then_ok]
end

theorem params_typed_at_simple (hO : O.Sound) {Q : Program} {fuel : Int} :
    ∀ (ps : List Param), simplePs ps = true → ∀ env vs,
      O.params_typed_at Q fuel env vs ps = .Ok (O.params_have_types Q env vs ps)
  | [], _, env, vs => by
    (rw [hO.params_typed_at, hO.params_have_types] <;> try swf); cases vs <;> rfl
  | .Param x t :: ps, h, env, vs => by
    simp only [simplePs, Bool.and_eq_true] at h
    (rw [hO.params_typed_at, hO.params_have_types] <;> try swf)
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only [typed_at_simple hO t h.1, params_typed_at_simple hO ps h.2, and_then_ok]

open Classical in
/-- A Boolean quantifier over simple types has the result in `P'` that it has in `P`, where its
instances do. -/
theorem sim_forall (hO : O.Sound) {tys : List TypeBinding} {vs vs' : List Binding}
    {ps : List Param} {body : Expr} (hps : simplePs ps = true)
    (h : ∀ bs, Sim (eval O P n (.Env tys (append_env bs vs)) body)
      (eval O P' n (.Env tys (append_env bs vs')) body)) :
    Sim (O.bool_forall_result P n (.Env tys vs) ps body)
      (O.bool_forall_result P' n (.Env tys vs') ps body) := by
  have hi : ∀ xs, Sim (instance_ O P n (.Env tys vs) ps xs body)
      (instance_ O P' n (.Env tys vs') ps xs body) := by
    intro xs
    simp only [instance_]
    split
    · exact h _
    · exact Sim.refl _
    · exact Sim.refl _
  have hti : ∀ xs, Sim (typed_instance O P n (.Env tys vs) ps xs body)
      (typed_instance O P' n (.Env tys vs') ps xs body) := by
    intro xs
    simp only [typed_instance, params_typed_at_simple hO ps hps,
      params_have_types_ext (P := P) (P' := P') hO ps hps (.Env tys vs) (.Env tys vs') xs]
    split <;> first | exact hi xs | exact Sim.refl _
  intro v hv
  rw [hO.bool_forall_result] at hv
  rw [hO.bool_forall_result]
  by_cases h0 : n ≤ 0
  · rw [dif_pos h0] at hv; cases hv
  rw [dif_neg h0] at hv ⊢
  split at hv
  · next hA =>
    cases hv
    simp only [decide_eq_true_eq] at hA
    obtain ⟨xs, hx⟩ := hA
    rw [dif_pos (show decide (∃ xs, decide (typed_instance O P' n (.Env tys vs') ps xs body =
      .Ok (.BoolV false)) = true) = true by simpa using ⟨xs, hti xs _ hx⟩)]
  · split at hv
    · cases hv
    split at hv
    · next hC =>
      cases hv
      simp only [decide_eq_true_eq] at hC
      have hall : ∀ xs, typed_instance O P' n (.Env tys vs') ps xs body = .Ok (.BoolV true) :=
        fun xs => hti xs _ (hC xs)
      rw [dif_neg (show ¬ decide (∃ xs, decide (typed_instance O P' n (.Env tys vs') ps xs body =
          .Ok (.BoolV false)) = true) = true by simp [hall]),
        dif_neg (show ¬ decide (∃ xs, decide (typed_instance O P' n (.Env tys vs') ps xs body =
          .OutOfFuel) = true) = true by simp [hall]),
        dif_pos (show decide (∀ xs, decide (typed_instance O P' n (.Env tys vs') ps xs body =
          .Ok (.BoolV true)) = true) = true by simp [hall])]
    · cases hv

end

/-- The program of `fs`, `cs`, `ss` and `is`, without function equality. -/
abbrev prog (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is : List Interpretation) : Program :=
  .Program fs cs ss is .NoFunctionEquality .PartialFunctions

/-- The program of `fs'`, `cs'` and `ss'` has the functions, the constructors and the sorts of that
of `fs`, `cs` and `ss`, with the same interpretations; no sort of either has an equality of its
own, and the bodies of the functions and of the interpretations of the first are first-order. -/
structure Ext (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is : List Interpretation) (fs' : List FunDef) (cs' : List Constructor)
    (ss' : List ADTSort) : Prop where
  funs : ∀ f, Sim (lookup_fun fs f) (lookup_fun fs' f)
  ctors : ∀ c, Sim (lookup_ctor cs c) (lookup_ctor cs' c)
  sorts : ∀ s, Sim (lookup_sort ss s) (lookup_sort ss' s)
  noEq : ∀ c, sort_equality (prog fs cs ss is) c = none
  noEq' : ∀ c, sort_equality (prog fs' cs' ss' is) c = none
  bodies : ∀ f g tps ps b, lookup_fun fs f = .Ok (.FunDef g tps ps b) → fo b = true
  interps : ∀ f tps g us ps b, lookup_interpretation is f tps = .Ok (.Interpretation g us ps b) →
    fo b = true

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {n : Int}

/-- What `P` evaluates first-order expressions to at fuel `m`, `P'` does too. -/
def SimAt (O : Oracle) (P P' : Program) (m : Int) : Prop :=
  ∀ e, fo e = true → ∀ tys vs vs', (∀ x, Sim (lookup_var vs x) (lookup_var vs' x)) →
    Sim (eval O P m (.Env tys vs) e) (eval O P' m (.Env tys vs') e)

theorem sim_call (hX : Ext fs cs ss is fs' cs' ss')
    (hpred : 0 < n → SimAt O (prog fs cs ss is) (prog fs' cs' ss' is) (n - 1))
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    Sim (call O (prog fs cs ss is) n f tps tenv vs)
      (call O (prog fs' cs' ss' is) n f tps tenv vs) := by
  unfold call
  by_cases h0 : n ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]; intro _ h; cases h
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
  dsimp only
  sim_step (hX.funs f)
  rename_i fd hfd
  obtain ⟨g, tparams, params, body⟩ := fd
  dsimp only
  split
  · exact hpred (by omega) body (hX.bodies f g tparams params body hfd) _ _ _ fun _ => Sim.refl _
  · exact Sim.refl _
  · exact Sim.refl _

theorem sim_construct (hX : Ext fs cs ss is fs' cs' ss')
    (hcall : ∀ f tps tenv vs, Sim (call O (prog fs cs ss is) n f tps tenv vs)
      (call O (prog fs' cs' ss' is) n f tps tenv vs))
    (tys : List TypeBinding) (vs vs' : List Binding) (c : Id) (tps : List Ty) (xs : List Value) :
    Sim (construct O (prog fs cs ss is) n (.Env tys vs) c tps xs)
      (construct O (prog fs' cs' ss' is) n (.Env tys vs') c tps xs) := by
  unfold construct
  simp only [env_types]
  sim_step (hX.ctors c)
  rename_i k _
  obtain ⟨_, s, _⟩ := k
  dsimp only
  sim_step (hX.sorts s)
  rename_i srt _
  obtain ⟨_, _, inv, _⟩ := srt
  cases inv with
  | none => exact Sim.refl _
  | some inv =>
    dsimp only
    sim_step (hcall _ _ _ _)
    exact Sim.refl _

theorem veq (hO : O.Sound) (hX : Ext fs cs ss is fs' cs' ss') (a b : Value) :
    O.value_eq (prog fs' cs' ss' is) fuel a b = O.value_eq (prog fs cs ss is) fuel a b :=
  (value_eq_ext hO hX.noEq hX.noEq' _ a b (Nat.lt_succ_self _) fuel).symm

set_option hygiene false in
/-- One step of the proof of `eval_ext_step`. -/
macro "sim_auto" : tactic => `(tactic| repeat' (first
  | exact Sim.refl _
  | (intro _ hc; cases hc; done)
  | sim_step (ih _ (by omega) (by assumption) _ _ _ (by first | exact hv | exact lk_cons hv _ _))
  | sim_step (sim_bool (ih _ (by omega) (by assumption) _ _ _ hv))
  | sim_step (sim_int (ih _ (by omega) (by assumption) _ _ _ hv))
  | sim_step (sim_rm (ih _ (by omega) (by assumption) _ _ _ hv))
  | sim_step (sim_string (ih _ (by omega) (by assumption) _ _ _ hv))
  | sim_step (sim_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (foL_mem (by assumption) ha) _ _ _ hv)
  | sim_step (hX.ctors _)
  | exact ih _ (by omega) (by assumption) _ _ _ (by first | exact hv | exact lk_cons hv _ _)
  | exact sim_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (foL_mem (by assumption) ha) _ _ _ hv
  | exact sim_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (foL_mem (by assumption) ha) _ _ _ hv
  | exact sim_forall hO (by assumption) fun bs => ih _ (by omega) (by assumption) _ _ _
      (lk_append hv bs)
  | exact hcall _ _ _ _
  | exact sim_construct hX hcall _ _ _ _ _ _
  | exact hpred (by omega) _ (hX.interps _ _ _ _ _ _ (by assumption)) _ _ _ fun _ => Sim.refl _
  | exact hv _
  | rw [veq hO hX]
  | split
  | contradiction
  | (exfalso; omega)))

/-- `P'` evaluates a first-order expression at fuel `n` as `P` does, where `P` evaluates it to a
value, given that it does so at `n - 1`. -/
theorem eval_ext_step (hO : O.Sound) (hX : Ext fs cs ss is fs' cs' ss')
    (hpred : 0 < n → SimAt O (prog fs cs ss is) (prog fs' cs' ss' is) (n - 1)) :
    SimAt O (prog fs cs ss is) (prog fs' cs' ss' is) n := by
  have hcall := sim_call (O := O) hX hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → fo e = true → ∀ tys vs vs',
      (∀ x, Sim (lookup_var vs x) (lookup_var vs' x)) →
      Sim (eval O (prog fs cs ss is) n (.Env tys vs) e)
        (eval O (prog fs' cs' ss' is) n (.Env tys vs') e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs hfo tys vs vs' hv
    cases e <;> (try simp at hs) <;>
      (try simp only [fo, Bool.and_eq_true, Bool.false_eq_true] at hfo) <;>
      (try (casesm* _ ∧ _)) <;> rw [eval, eval] <;>
      (try simp only [env_types, env_vars, env_bind]) <;> sim_auto

end

theorem eval_ext_k (hO : O.Sound) (hX : Ext fs cs ss is fs' cs' ss') :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → SimAt O (prog fs cs ss is) (prog fs' cs' ss' is) n
  | 0 => fun _ hn => eval_ext_step hO hX fun h => absurd h (by omega)
  | k + 1 => fun _ hn => eval_ext_step hO hX fun _ => eval_ext_k hO hX k _ (by omega)

/-- `P'` evaluates a first-order expression as `P` does, where `P` evaluates it to a value, in
environments where the variables of the first have the same values in the second. -/
theorem eval_ext (hO : O.Sound) (hX : Ext fs cs ss is fs' cs' ss') (n : Int) :
    SimAt O (prog fs cs ss is) (prog fs' cs' ss' is) n :=
  eval_ext_k hO hX _ n (Nat.le_refl _)

/-- A ground closure of a first-order body has the result in `P'` that it has in `P`. -/
theorem apply_ext (hO : O.Sound) (hX : Ext fs cs ss is fs' cs' ss') {ps : List Param}
    {body : Expr} {tys : List TypeBinding} (hb : fo body = true) (n : Int) (vs : List Value) :
    Sim (apply O (prog fs cs ss is) n (.ClosureV ps body (.Env tys [])) vs)
      (apply O (prog fs' cs' ss' is) n (.ClosureV ps body (.Env tys [])) vs) := by
  unfold apply
  split
  · exact Sim.refl _
  · split
    · exact eval_ext hO hX _ body hb _ _ _ fun _ => Sim.refl _
    · exact Sim.refl _
    · exact Sim.refl _

end

end Inox.Merged
