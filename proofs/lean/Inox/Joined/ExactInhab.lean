/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StepInhab
public import Inox.Joined.AdmitsLams
import all Inox.Semantics

@[expose] public section

/-!
# The quantifier steps over parameters of function types, where closures may be opaque

`truthCheckA` knows the values of function types to be constant closures, which an oracle admits
where it has no opaque closures. An oracle with opaque closures, as that of an encoded input where
quantifiers range over functions (`Inox.Encoded.encOracle`), admits only some closures at some
types. So `truthCheckX` knows the values of function types only for functions from and to scalar
types (`constArgTy`) whose constant closures the oracle admits (`Oracle.AdmitsConstsAt`, at the types that
`ok` passes). An oracle without opaque closures admits all of them (`Oracle.AdmitsConsts.at`), and one that
admits the closures of lambdas admits those of the constant lambdas among them (`admitsConstsAt_lams`), so
that the checker passes the types whose constant lambdas the input says the oracle admits
(`constOk`, of `InputRead.admLams`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.InhabGen

/-- The scalar types: their values hold no functions, bags, sets or maps. -/
def constArgTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .StringType | .RealType => true
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

/-- The oracle admits in `P` the constant functions that are admissible, of values of their result types
that assume nothing, at the types of functions that `ok` passes. -/
structure _root_.Inox.Semantics.Oracle.AdmitsConstsAt (O : Oracle) (P : Program) (ok : List Ty → Ty → Bool) :
    Prop where
  const : ∀ Ts U v, ok Ts U = true → InhabR O P true U v →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (constV Ts v) = true →
    admitted O P (.FunctionType Ts U) (constV Ts v) = true

/-- An oracle that admits all constant functions admits those at any types. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsConsts.at {O : Oracle} {P : Program} (h : O.AdmitsConsts P)
    (ok : List Ty → Ty → Bool) : O.AdmitsConstsAt P ok :=
  ⟨fun Ts U v _ hv ha => h.const Ts U v hv.2.2 ha⟩

/-- The entry of the lambda of the constant functions of the parameter types `Ts` and result type `U`. -/
def constEntry (Ts : List Ty) (U : Ty) : List Param × Expr × List Param :=
  (constParams Ts, .Variable constVar, [.Param constVar U])

/-- The parameters are those of the constant functions of the types `Ts`. -/
def psConst : List Ty → List Param → Bool
  | [], [] => true
  | T :: Ts, .Param x T' :: ps => x == "$x" && Inox.tyBeq T' T && psConst Ts ps
  | _, _ => false

theorem psConst_eq : ∀ {Ts : List Ty} {ps : List Param}, psConst Ts ps = true → ps = constParams Ts
  | [], [], _ => rfl
  | T :: Ts, .Param x T' :: ps, h => by
    simp only [psConst, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [Inox.tyBeq_eq _ _ h1, psConst_eq h2]; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [psConst] at h

/-- The entry is that of the constant functions of the types `Ts` and `U`. -/
def isConstEntry (Ts : List Ty) (U : Ty) : List Param × Expr × List Param → Bool
  | (ps, .Variable y, [.Param z U']) => y == constVar && z == constVar && Inox.tyBeq U' U && psConst Ts ps
  | _ => false

theorem isConstEntry_eq {Ts : List Ty} {U : Ty} {e : List Param × Expr × List Param}
    (h : isConstEntry Ts U e = true) : e = constEntry Ts U := by
  obtain ⟨ps, b, ctx⟩ := e
  cases b <;> try (simp [isConstEntry] at h; done)
  case Variable y =>
    match ctx, h with
    | [.Param z U'], h =>
      simp only [isConstEntry, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      rw [Inox.tyBeq_eq _ _ h1, psConst_eq h2]; rfl
    | [], h => simp [isConstEntry] at h
    | _ :: _ :: _, h => simp [isConstEntry] at h

/-- The types of functions from and to scalar types whose constant lambdas are among `lams`. -/
def constOk (lams : List (List Param × Expr × List Param)) (Ts : List Ty) (U : Ty) : Bool :=
  Ts.all constArgTy && constArgTy U && lams.any (isConstEntry Ts U)

theorem erase_constArg {T : Ty} (h : constArgTy T = true) : erase T = T := by
  cases T <;> simp_all [constArgTy, erase]

theorem erase_all_constArg : ∀ {Ts : List Ty}, Ts.all constArgTy = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, erase_constArg h.1, erase_all_constArg h.2]

theorem occurs_free_type_constArg {x : Id} {T : Ty} (h : constArgTy T = true) : occurs_free_type x T = false := by
  cases T <;> simp_all [constArgTy, occurs_free_type]

theorem occurs_free_params_const {x : Id} : ∀ {Ts : List Ty}, Ts.all constArgTy = true →
    occurs_free_params x (constParams Ts) = false
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [constParams, List.map_cons, occurs_free_params, occurs_free_type_constArg h.1, Bool.false_or,
      Bool.and_eq_false_imp, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact fun _ => occurs_free_params_const h.2

section
variable {O : Oracle} {P : Program}

open Classical in
/-- `inhabR_constV`, where the oracle admits the constant functions of the type. -/
theorem inhabR_constV_at (hO : O.Sound) (hTW : O.Answered) {r : Bool} (Ts : List Ty) {U : Ty}
    {v : Value} (hc : admissible O P (O.lambdas P) (.FunctionType Ts U) (constV Ts v) = true →
      admitted O P (.FunctionType Ts U) (constV Ts v) = true)
    (hU : erase U = U) (hd : declared_type (pSs P) U = true) (hv : InhabR O P true U v) :
    InhabR O P r (.FunctionType Ts U) (constV Ts v) := by
  obtain ⟨⟨h1, h2⟩, hs, ha⟩ := hv
  obtain ⟨hcg, hss⟩ := constV_congruent hO hTW Ts (hs rfl)
  have hcg := hTW.true_detC (.congruent P (constV Ts v)) (by simp [Question.IsExt]) hcg
  have hR : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  have ht : TCV O P (.FunctionType (erase_all Ts) (erase U)) (constV Ts v) :=
    tcad_captured hO hR (fun Γ h => by simp only [tcE]; rw [h]; rfl) (by simp [pure_expr])
      (fun x hx => by simpa only [occurs_free, decide_eq_true_eq] using hx) (fun h => .inl (hc h))
      (by rw [hU]; exact hd) h1
  have hac : noAsmV (safeAll P) (constV Ts v) = true := noAsmV_constV ha
  refine ⟨⟨ht, fun E => ?_⟩, fun _ => hss, hac⟩
  have hf : O.DetC QEquiv.SQ (.function_has_type P (.Env [] E) (constV Ts v) Ts U) true :=
    hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r
      by_cases ha : apply_with O qa P true fuel (constV Ts v) vs = .Ok r
      · obtain rfl := apply_constV ha
        simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hU, hqa.2 _ _ (h2 E),
          Bool.or_true, Bool.and_self]
      · simp [ha]
  have hadm : admitted O P (.FunctionType Ts U) (constV Ts v) = true :=
    hc (admissible_of_tcv (by simp only [erase]) ht)
  exact hTW.step fun qa hqa => by
    have h3 := hqa.2 _ _ hf
    have h4 := hqa.2 _ _ (hTW.detC_of_det (constV_terminates (O := O) (P := P) Ts v (.Env [] E)))
    have h5 := hqa.2 _ _ hcg
    simp only [constV] at h3 h4 h5 hadm ⊢
    simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, hadm,
      param_types_const, h3, h4, h5, decide_true, Bool.and_self]

end

/-- The types that the checks of the quantifier steps know to have values where closures may be
opaque, at a depth of at most `n`: those of `inhabTyP`, those of `inhabitedR` without functions,
tuples of these, and the functions of the types that `ok` passes, whose values are constant. -/
def ihX (ok : List Ty → Ty → Bool) (cs : List Constructor) (ss : List ADTSort) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => Inox.Steps.InhabProg.inhabTyP cs ss [] (n + 1) T ||
    inhabitedR false false cs ss noQe (n + 1) [] false T || match T with
    | .TupleType Ts => Ts.all (ihX ok cs ss n)
    | .FunctionType Ts U => ok Ts U && Inox.Lowered.tyEq 0 (erase U) U &&
      declared_type ss U && inhabitedR false false cs ss noQe n [] true U
    | _ => false

section
variable {O : Oracle} {P : Program}

theorem ihX_typed (hO : O.Sound) (hA : O.Answered) {ok : List Ty → Ty → Bool} (hC : O.AdmitsConstsAt P ok) :
    ∀ (n : Nat) (T : Ty), ihX ok (pCs P) (pSs P) n T = true → ∀ E,
      ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true
  | 0, _, h, _ => by simp [ihX] at h
  | n + 1, T, h, E => by
    have ih := ihX_typed hO hA hC n
    unfold ihX at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨v, hv⟩ := Inox.Steps.InhabProg.inhabTyP_det (P := P) hO (by cases P; rfl) (by cases P; rfl)
        (n + 1) T h (.Env [] E)
      exact ⟨v, hA.detC_of_det hv⟩
    · obtain ⟨v, hv⟩ := inhabitedR_typed hO hA (fun h => by cases h) (pt := false) (fun h => by cases h) noQe_ok
        (n + 1) [] false T h
      exact ⟨v, hv.1.2 E⟩
    cases T
    case TupleType Ts =>
      dsimp only at h
      obtain ⟨vs, hv⟩ := ihVals_list hA ih Ts h E
      exact ⟨.TupleV vs, hA.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hv]⟩
    case FunctionType Ts U =>
      dsimp only at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := h
      obtain ⟨v, hv⟩ := inhabitedR_typed hO hA (fun h => by cases h) (pt := false) (fun h => by cases h) noQe_ok
        n [] true U h5
      exact ⟨_, (inhabR_constV_at hO hA (r := false) Ts (hC.const Ts U v h1 hv)
        (Inox.Lowered.tyEq_eq _ _ _ h3) h4 hv).1.2 E⟩
    all_goals simp at h

end

/-- The drop and prenex checks over `ihX`. -/
def truthCheckX (ok : List Ty → Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (n : Nat) (tot : Bool)
    (rule : String) (Fs : List Simplified.Fact) (t t' : Expr) : Bool :=
  truthCheckG (ihX ok cs ss n) tot rule Fs t t'

section
variable {O : Oracle} {P : Program}

/-- `truthCheckX` refines in the environments that bind no types, where the oracle admits the
constant functions of the types that `ok` passes. -/
theorem truthCheckX_refines (hO : O.Sound) (hA : O.Answered) {ok : List Ty → Ty → Bool}
    (hC : O.AdmitsConstsAt P ok) {n : Nat}
    {tot : Bool} (htot : tot = true → partialFns P = false) {rule : String}
    {Fs : List Simplified.Fact} {t t' : Expr}
    (h : truthCheckX ok (pCs P) (pSs P) n tot rule Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = [] →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r :=
  truthCheckG_refines hO (ihVals_of_typed hA (ihX_typed hO hA hC n)) htot hA h

/-- An oracle that admits the closures of lambdas admits those of the constant lambdas among them, of
functions from and to scalar types. -/
theorem admitsConstsAt_lams (hO : O.Sound) (hA : O.Answered) {lams : List (List Param × Expr × List Param)}
    (hL : O.AdmitsLams P lams) : O.AdmitsConstsAt P (constOk lams) := by
  refine ⟨fun Ts U v hok hv ha => ?_⟩
  simp only [constOk, Bool.and_eq_true, List.any_eq_true] at hok
  obtain ⟨⟨hTs, hU⟩, e, he, hc⟩ := hok
  rw [isConstEntry_eq hc] at he
  have hUe := erase_constArg hU
  have hTe := erase_all_constArg hTs
  obtain ⟨⟨h1, h2⟩, hs, hna⟩ := hv
  refine hL _ _ _ he [.Binding constVar v] Ts U (fun x hx => ?_) (by rw [param_types_const]) ?_ ha
    (fun E => ?_) (fun E => ?_) (constV_congruent hO hA Ts (hs rfl)).1
  · simp only [occurs_free, occurs_free_params_const hTs, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hx
    obtain ⟨-, rfl⟩ := hx
    refine ⟨U, v, by simp [ctx_type], by simp [lookup_var], fun E => ?_⟩
    rw [hUe]; exact hA.detC _ _ (h2 E)
  · refine ⟨[], gtOk_nil, ?_⟩
    have hz : ∀ (ids : List Id) (Us : List Ty), mem_id constVar ids = false →
        ibVarTy (ids.zip Us ++ [(constVar, U)]) constVar = some U := by
      intro ids
      induction ids with
      | nil => intro Us _; simp [ibVarTy]
      | cons y ids ih =>
        intro Us hm
        simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
        cases Us with
        | nil => simp [ibVarTy]
        | cons V Us =>
          simp only [List.zip_cons_cons, List.cons_append, ibVarTy]
          rw [ite_eq_right hm.1]; exact ih Us hm.2
    simp only [tcE, lamCtx, ctxL, List.map_cons, List.map_nil]
    rw [hz _ _ (const_id_free Ts)]; simp [hUe]
  · rw [hTe, hUe]
    have hf : O.DetC QEquiv.SQ (.function_has_type P (.Env [] E) (constV Ts v) Ts U) true :=
      hA.step fun qa hqa => by
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs fuel r
        by_cases hap : apply_with O qa P true fuel (constV Ts v) vs = .Ok r
        · obtain rfl := apply_constV hap
          simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hUe, hqa.2 _ _ (h2 E),
            Bool.or_true, Bool.and_self]
        · simp [hap]
    exact hA.detC _ _ hf
  · rw [hTe]
    exact hA.detC _ _ (hA.detC_of_det (constV_terminates (O := O) (P := P) Ts v (.Env [] E)))

/-- The constant functions whose lambdas are among `lams` that the oracle admits: all of them where it has
no opaque closures, and otherwise where it admits the closures of these lambdas. -/
theorem admitsConstsAt_of (hO : O.Sound) (hTW : O.TypingWF P) {lams : List (List Param × Expr × List Param)}
    (hL : ¬ O.NoOpaque P → O.AdmitsLams P lams) : O.AdmitsConstsAt P (constOk lams) := by
  by_cases hN : O.NoOpaque P
  · exact (hTW.admitsConsts hN).at _
  · exact admitsConstsAt_lams hO hTW.toAnswered (hL hN)

end

/-! ## The constant lambdas that the quantifier steps need -/

/-- The types of the parameters of the quantifiers of `e`, within `n` levels. -/
def constQuantTys : Nat → Expr → List Ty
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => ps.map (fun | .Param _ T => T) ++ constQuantTys n b
    | .PropAnd es | .PropOr es | .And es | .Or es => es.flatMap (constQuantTys n)
    | .PropNot a | .Not a => constQuantTys n a
    | .PropImplies a b | .Implies a b | .PropAssume a b | .Assume a b | .PropEquals a b =>
      constQuantTys n a ++ constQuantTys n b
    | .PropIf c a b | .IfExpr c a b => constQuantTys n c ++ constQuantTys n a ++ constQuantTys n b
    | _ => []

/-- The entries of the lambdas of the constant functions from and to scalar types that the quantifiers of the
constraints `qs` range over (`constEntry`), whose closures `truthCheckX` takes as values of these types. -/
def constEntriesOf (qs : List Expr) : List (List Param × Expr × List Param) :=
  (qs.flatMap (constQuantTys 1000)).filterMap fun
    | .FunctionType Ts U => if Ts.all constArgTy && constArgTy U then some (constEntry Ts U) else none
    | _ => none

/-- The lambdas of `constEntriesOf`. -/
def constLamsOf (qs : List Expr) : List LambdaEntry :=
  (constEntriesOf qs).map fun (ps, b, ctx) => .LambdaEntry ps b ctx

/-! ## What the checks accept -/

/-- `ihX` passes `Int => String` where its constant lambda is admitted. -/
example : ihX (constOk [constEntry [.IntegerType] .StringType]) [] [] 2
    (.FunctionType [.IntegerType] .StringType) = true := by
  simp [ihX, constOk, constEntry, isConstEntry, psConst, constParams, constVar, constArgTy, inhabitedR, erase,
    declared_type, Inox.Lowered.tyEq, Inox.tyBeq_refl]

end Inox.Joined
