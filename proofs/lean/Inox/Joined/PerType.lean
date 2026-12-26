/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerClass
public import Inox.Joined.KnownTy
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The types of functions that Inox gives, as a relation of results

Where the questions about the types of the admitted closures are determined (`TypesDet`), as they
are in an admissible program (see `semantics.md`), Inox gives a type of `knTy` exactly to the values
that `PerT` relates to themselves (`has_type_iff_per`), and two values of the type are the same at
every depth exactly where `PerT` relates them (`same_iff_per`), at types of functions of any order,
partial or total.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- The questions that the type of an admitted closure asks are determined. -/
structure TypesDet (O : Oracle) (P : Program) : Prop where
  fn : ∀ {Ts : List Ty} {U : Ty} {f : Value} {E : List Binding}, Kn P (.FunctionType Ts U) →
    admitted O P (.FunctionType Ts U) f = true →
    O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
      O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f)

mutual
/-- The types that Inox gives by the values of their parts are types that `PerT` tells the values of. -/
theorem perTy_of_kn : ∀ (T : Ty), Kn P T → perTy P T = true
  | .FunctionType Ts U, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    simp only [perTy, Bool.and_eq_true]
    exact ⟨perTys_of_kn Ts h.1, perTy_of_kn U h.2⟩
  | .TupleType Ts, h => by
    simp only [Kn, knTy] at h
    simp only [perTy]
    exact perTys_of_kn Ts h
  | .ADTType _ _, h | .MapType _ _, h | .SetType _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    simp only [perTy, perFo, fc_fo h.1.1, h.2, Bool.and_self, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    simp only [perTy, perFo, Bool.and_eq_true]
    exact ⟨fc_fo h.1.1, h.2⟩
theorem perTys_of_kn : ∀ (Ts : List Ty), knTys (pCs P) (pSs P) (fcSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) Ts = true →
    perTys P Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knTys, Bool.and_eq_true] at h
    simp only [perTys, Bool.and_eq_true]
    exact ⟨perTy_of_kn T h.1, perTys_of_kn Ts h.2⟩
end

/-- An admitted value of an erased type is one that `fnSpecT` admits. -/
theorem adm_of_admitted [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} {v : Value} (hE : erase T = T)
    (hT : perTy P T = true) (h : admitted O P T v = true) : (fnSpecT O P).adm T v := by
  have ha := h
  simp only [admitted, Bool.and_eq_true] at ha
  exact ⟨hE, hT, hE ▸ AdmitsCaptured.tcv hO.toSoundRest h⟩

theorem fnHasType_iff (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value} {E : List Binding}
    (hTs : erase_all Ts = Ts) (hU : erase U = U)
    (h : O.WF (.function_has_type P (.Env [] E) f Ts U)) :
    O.function_has_type P (.Env [] E) f Ts U = true ↔ ∀ vs n r,
      O.have_types P (.Env [] E) vs Ts = true → apply O P true n f vs = .Ok r →
        O.has_type P (.Env [] E) r U = true := by
  rw [hO.function_has_type _ _ _ _ _ h]
  refine (@decide_eq_true_iff _ (_)).trans ?_
  refine forall_congr' fun vs => forall_congr' fun n => forall_congr' fun r => ?_
  simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, hTs, hU]
  by_cases h1 : apply O P true n f vs = .Ok r <;>
    by_cases h2 : O.have_types P (.Env [] E) vs Ts = true <;> simp [h1, h2]

theorem fnTerm_iff (hO : O.Sound) {Ts : List Ty} {f : Value} {E : List Binding}
    (h : O.WF (.function_terminates P (.Env [] E) f Ts)) :
    O.function_terminates P (.Env [] E) f Ts = true ↔ (TotalFns P → ∀ vs,
      O.have_types P (.Env [] E) vs Ts = true → ∃ n r, apply O P true n f vs = .Ok r) := by
  rw [hO.function_terminates _ _ _ _ h]
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases ft
  · simp [TotalFns]
  · simp only [TotalFns, decide_eq_true_eq, true_implies, Bool.or_eq_true, Bool.not_eq_true']
    refine forall_congr' fun vs => ?_
    cases O.have_types _ (.Env [] E) vs Ts <;> simp

theorem congr_iff (hO : O.Sound) {ps : List Param} {b : Expr} {e : Env}
    (h : O.WF (.congruent P (.ClosureV ps b e))) :
    O.congruent P (.ClosureV ps b e) = true ↔ TakesSame O P ps b e := by
  rw [hO.congruent _ _ h]
  simp only [decide_eq_true_eq]
  refine forall_congr' fun vs => forall_congr' fun ws => ?_
  have hs : (∀ n, all_same_upto O P n vs ws = true) ↔
      ∀ n, 0 < n → List.Forall₂ (sameR O P n) vs ws := by
    refine ⟨fun h n _ => all_same_iff.1 (h n), fun h n => all_same_iff.2 ?_⟩
    by_cases hn : 0 < n
    · exact h n hn
    · exact (h 1 (by omega)).imp fun a b _ => same_zero (by omega) a b
  rw [← hs]
  by_cases hv : O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true <;>
  by_cases hw : O.have_types P (.Env [] []) ws
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true <;>
  by_cases ha : ∀ n, all_same_upto O P n vs ws = true <;>
  simp [hv, hw, ha, sameR, and_assoc]

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hD : TypesDet O P) (hA : ApplyMono O P)

/-- What `has_type_iff_per` and `same_iff_per` say of the type `T`, whose values that are the same at a
depth are the same at the smaller ones. -/
structure PerOk (O : Oracle) (P : Program) (T : Ty) : Prop where
  self : ∀ E v, O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpecT O P) T v v
  same : ∀ a b, O.has_type P (.Env [] []) a T = true → O.has_type P (.Env [] []) b T = true →
    ((∀ n, sameR O P n a b) ↔ PerT (fnSpecT O P) T a b)
  down : ∀ a b, O.has_type P (.Env [] []) a T = true → O.has_type P (.Env [] []) b T = true →
    ∀ m n, m ≤ n → sameR O P n a b → sameR O P m a b

include hO

include hTW in
theorem perL_self_iff {Ts : List Ty} (h : ∀ T ∈ Ts, PerOk O P T) (E : List Binding)
    (vs : List Value) :
    O.have_types P (.Env [] E) vs Ts = true ↔ PerL (fnSpecT O P) Ts vs vs := by
  rw [Inox.Lowered.have_types_iff hO hTW]
  induction vs generalizing Ts with
  | nil => cases Ts <;> simp [PerL]
  | cons v vs ih =>
    cases Ts with
    | nil => simp [PerL]
    | cons T Ts =>
      simp only [List.forall₂_cons, PerL, (h T (.head _)).1 E v,
        ih fun U hU => h U (.tail _ hU)]

omit hO in
theorem perL_same_iff {Ts : List Ty} (h : ∀ T ∈ Ts, PerOk O P T) :
    ∀ vs ws, PerL (fnSpecT O P) Ts vs vs → PerL (fnSpecT O P) Ts ws ws →
      ((∀ n, 0 < n → List.Forall₂ (sameR O P n) vs ws) ↔ PerL (fnSpecT O P) Ts vs ws) := by
  induction Ts with
  | nil => intro vs ws h1 h2; cases vs <;> cases ws <;> simp_all [PerL]
  | cons T Ts ih =>
    intro vs ws h1 h2
    cases vs <;> cases ws <;> simp only [PerL] at h1 h2 ⊢
    simp only [List.forall₂_cons]
    have hT := h T (.head _)
    rw [← ih (fun U hU => h U (.tail _ hU)) _ _ h1.2 h2.2,
      ← hT.2 _ _ ((hT.1 [] _).2 h1.1) ((hT.1 [] _).2 h2.1)]
    refine ⟨fun hs => ⟨fun n => ?_, fun n hn => (hs n hn).2⟩, fun hs n hn => ⟨hs.1 n, hs.2 n hn⟩⟩
    by_cases hn : 0 < n
    · exact (hs n hn).1
    · exact same_zero (by omega) _ _

omit hO in
theorem perL_down {m n : Int} (hmn : m ≤ n) {Ts : List Ty} (h : ∀ T ∈ Ts, PerOk O P T) :
    ∀ vs ws, PerL (fnSpecT O P) Ts vs vs → PerL (fnSpecT O P) Ts ws ws →
      List.Forall₂ (sameR O P n) vs ws → List.Forall₂ (sameR O P m) vs ws := by
  induction Ts with
  | nil => intro vs ws h1 h2 _; cases vs <;> cases ws <;> simp_all [PerL]
  | cons T Ts ih =>
    intro vs ws h1 h2 hs
    cases hs with
    | nil => exact .nil
    | cons hv hs =>
      simp only [PerL] at h1 h2
      have hT := h T (.head _)
      exact .cons (hT.down _ _ ((hT.self [] _).2 h1.1) ((hT.self [] _).2 h2.1) m n hmn hv)
        (ih (fun U hU => h U (.tail _ hU)) _ _ h1.2 h2.2 hs)

include hTW hA in
/-- `PerOk` of a type of functions between types of `PerOk` without refinements, whose questions
about the types of the admitted closures are determined. -/
theorem perOk_fn [KeepsAdmitted O P] {Ts : List Ty} {U : Ty} (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hTp : perTy P (.FunctionType Ts U) = true)
    (hDf : ∀ {f : Value} {E : List Binding}, admitted O P (.FunctionType Ts U) f = true →
      O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
        O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f))
    (h : ∀ T ∈ Ts, PerOk O P T) (hU : PerOk O P U) : PerOk O P (.FunctionType Ts U) := by
  have hE := hEr
  simp only [erase, Ty.FunctionType.injEq] at hE
  -- what the type says of a function
  have typed : ∀ E v, O.has_type P (.Env [] E) v (.FunctionType Ts U) = true ↔
      ((fnSpecT O P).adm (.FunctionType Ts U) v ∧
        (∀ vs n r, PerL (fnSpecT O P) Ts vs vs → apply O P true n v vs = .Ok r →
          PerT (fnSpecT O P) U r r) ∧
        (TotalFns P → ∀ vs, PerL (fnSpecT O P) Ts vs vs →
          ∃ n r, apply O P true n v vs = .Ok r) ∧ O.congruent P v = true) := by
    intro E v
    rw [Inox.Lowered.has_type_fn hO hTW]
    constructor
    · rintro ⟨ps, b, e, rfl, h1, h2, h3, h4, h5⟩
      rw [env_types, resolve_empty hO] at h5
      obtain ⟨w1, w2, -⟩ := hDf (E := E) h5
      rw [fnHasType_iff hO hE.1 hE.2 w1] at h2
      rw [fnTerm_iff hO w2] at h3
      exact ⟨adm_of_admitted hO hEr hTp h5, fun vs n r hv ha =>
          (hU.1 E r).1 (h2 vs n r ((perL_self_iff hO hTW h E vs).2 hv) ha),
        fun ht vs hv => h3 ht vs ((perL_self_iff hO hTW h E vs).2 hv), h4⟩
    · rintro ⟨⟨-, -, ht⟩, h2, h3, h4⟩
      have h5 := CloAsk.admitted (noOpaque_of_typingWF hTW) (tcva_fn_cloAsk ht)
      obtain ⟨ps, b, e, rfl⟩ := tcv_closure ht
      obtain ⟨w1, w2, -⟩ := hDf (E := E) h5
      refine ⟨ps, b, e, rfl, ?_, ?_, ?_, h4, by rw [env_types, resolve_empty hO]; exact h5⟩
      · rw [tcv_params hO.toSoundRest ht, env_types, resolve_all_empty hO, hE.1]
      · rw [fnHasType_iff hO hE.1 hE.2 w1]
        exact fun vs n r hv ha => (hU.1 E r).2 (h2 vs n r ((perL_self_iff hO hTW h E vs).1 hv) ha)
      · rw [fnTerm_iff hO w2]
        exact fun ht vs hv => h3 ht vs ((perL_self_iff hO hTW h E vs).1 hv)
  -- what `congruent` says of an admitted function
  have cong : ∀ v, (fnSpecT O P).adm (.FunctionType Ts U) v →
      ∃ ps b e, v = .ClosureV ps b e ∧ (O.congruent P v = true ↔ ∀ vs ws,
        PerL (fnSpecT O P) Ts vs ws →
        (∀ m x, apply O P true m v vs ≠ .Ok x ∧ apply O P true m v ws ≠ .Ok x) ∨
        ∃ m x y, apply O P true m v vs = .Ok x ∧ apply O P true m v ws = .Ok y ∧
          ∀ n, sameR O P n x y) := by
    intro v hv
    have ht := (fnSpecT O P).tcv hv
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure ht
    refine ⟨ps, b, e, rfl, ?_⟩
    rw [congr_iff hO (hDf (E := []) (CloAsk.admitted (noOpaque_of_typingWF hTW) (tcva_fn_cloAsk hv.2.2))).2.2, TakesSame, tcv_params hO.toSoundRest ht]
    refine forall_congr' fun vs => forall_congr' fun ws => ?_
    constructor
    · intro hc hp
      have h1 := perL_trans hp (perL_symm hp)
      have h2 := perL_trans (perL_symm hp) hp
      exact hc ((perL_self_iff hO hTW h [] vs).2 h1) ((perL_self_iff hO hTW h [] ws).2 h2) ((perL_same_iff h vs ws h1 h2).2 hp)
    · intro hc h1 h2 hs
      rw [perL_self_iff hO hTW h] at h1 h2
      exact hc ((perL_same_iff h vs ws h1 h2).1 hs)
  have self : ∀ E v, O.has_type P (.Env [] E) v (.FunctionType Ts U) = true ↔
      PerT (fnSpecT O P) (.FunctionType Ts U) v v := by
    intro E v
    rw [typed, perT_fn_iff hTp]
    constructor
    · rintro ⟨ha, hr, ht, hc⟩
      obtain ⟨ps, b, e, rfl, hc'⟩ := cong v ha
      have hc := hc'.1 hc
      refine ⟨ha, ha, fun xs ys hp => ?_⟩
      have hx := perL_trans hp (perL_symm hp)
      have hy := perL_trans (perL_symm hp) hp
      have rel : ∀ {m k r s}, apply O P true m (.ClosureV ps b e) xs = .Ok r →
          apply O P true k (.ClosureV ps b e) ys = .Ok s → PerT (fnSpecT O P) U r s := by
        intro m k r s h1 h2
        rcases hc xs ys hp with hn | ⟨m', x, y, hx', hy', hs⟩
        · exact absurd h1 (hn m r).1
        · cases hA.unique h1 hx'
          cases hA.unique h2 hy'
          exact (hU.2 _ _ ((hU.1 [] _).2 (hr xs _ _ hx h1)) ((hU.1 [] _).2 (hr ys _ _ hy h2))).1 hs
      refine ⟨fun t => ht t.1 xs hx, fun n r h1 => ?_, fun m s h2 => ?_⟩
      · rcases hc xs ys hp with hn | ⟨m', x, y, -, hy', -⟩
        · exact absurd h1 (hn n r).1
        · exact ⟨m', y, hy', rel h1 hy'⟩
      · rcases hc xs ys hp with hn | ⟨m', x, y, hx', -, -⟩
        · exact absurd h2 (hn m s).2
        · exact ⟨m', x, hx', rel hx' h2⟩
    · rintro ⟨ha, -, hp⟩
      obtain ⟨ps, b, e, rfl, hc'⟩ := cong v ha
      have rs : ∀ vs n r, PerL (fnSpecT O P) Ts vs vs →
          apply O P true n (.ClosureV ps b e) vs = .Ok r → PerT (fnSpecT O P) U r r := by
        intro vs n r hv h1
        obtain ⟨m, s, h2, h3⟩ := (hp vs vs hv).2.1 n r h1
        exact perT_trans U _ _ _ h3 (perT_symm U _ _ h3)
      refine ⟨ha, rs, fun t vs hv => (hp vs vs hv).1 ⟨t, rfl⟩, hc'.2 fun vs ws hv => ?_⟩
      by_cases hx : ∃ n r, apply O P true n (.ClosureV ps b e) vs = .Ok r
      · obtain ⟨n, r, h1⟩ := hx
        obtain ⟨m, s, h2, h3⟩ := (hp vs ws hv).2.1 n r h1
        refine .inr ⟨max n m, r, s, hA _ _ (le_max_left _ _) _ _ _ h1,
          hA _ _ (le_max_right _ _) _ _ _ h2, ?_⟩
        exact (hU.2 _ _ ((hU.1 [] _).2 (perT_trans U _ _ _ h3 (perT_symm U _ _ h3)))
          ((hU.1 [] _).2 (perT_trans U _ _ _ (perT_symm U _ _ h3) h3))).2 h3
      · refine .inl fun m x => ⟨fun h1 => hx ⟨m, x, h1⟩, fun h2 => ?_⟩
        obtain ⟨n, r, h1, -⟩ := (hp vs ws hv).2.2 m x h2
        exact hx ⟨n, r, h1⟩
  have down : ∀ f g, O.has_type P (.Env [] []) f (.FunctionType Ts U) = true →
      O.has_type P (.Env [] []) g (.FunctionType Ts U) = true → ∀ m n, m ≤ n →
        sameR O P n f g → sameR O P m f g := by
    intro f g hf hg m n hmn hs
    by_cases hm : 0 < m
    · have tf := (typed [] f).1 hf
      have tg := (typed [] g).1 hg
      have tc := (fnSpecT O P).tcv tf.1
      obtain ⟨ps, b, e, rfl⟩ := tcv_closure tc
      obtain ⟨hg', hs⟩ := (same_clo (by omega)).1 hs
      refine (same_clo hm).2 ⟨hg', fun vs hv => (hs vs hv).imp id ?_⟩
      rintro ⟨k, x, y, hx, hy, hs⟩
      rw [tcv_params hO.toSoundRest tc] at hv
      have hv := (perL_self_iff hO hTW h [] vs).1 hv
      exact ⟨k, x, y, hx, hy, hU.down _ _ ((hU.self [] _).2 (tf.2.1 _ _ _ hv hx))
        ((hU.self [] _).2 (tg.2.1 _ _ _ hv hy)) _ _ (by omega) hs⟩
    · exact same_zero (by omega) _ _
  refine ⟨self, fun f g hf hg => ?_, down⟩
  have pf := (self [] f).1 hf
  have pg := (self [] g).1 hg
  have hf' := perT_fn pf
  have hg' := perT_fn pg
  have tf := (fnSpecT O P).tcv hf'.1
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure tf
  obtain ⟨qs, c, e', rfl⟩ := tcv_closure ((fnSpecT O P).tcv hg'.1)
  constructor
  · intro hs
    -- at one list of arguments
    have pt : PerT (fnSpecT O P) (.FunctionType Ts U) (.ClosureV ps b e)
        (.ClosureV qs c e') := by
      refine perT_fn_intro hTp hf'.1 hg'.1 fun xs ys hp => ?_
      have hx := perL_trans hp (perL_symm hp)
      have h1 := fun n (hn : 0 < n) => ((same_clo hn).1 (hs n)).2 xs
        (by rw [tcv_params hO.toSoundRest tf]; exact (perL_self_iff hO hTW h [] xs).2 hx)
      refine Results.trans (perT_trans U) (ys := xs) ⟨(hf'.2.2 xs xs hx).1, ?_, ?_⟩
        (hg'.2.2 xs ys hp)
      · intro n r hr
        rcases h1 1 (by omega) with h2 | ⟨m, x, y, -, hy, -⟩
        · exact absurd hr (h2 n r).1
        · refine ⟨m, y, hy, ?_⟩
          have tr := (((typed [] _).1 hf).2.1 xs _ _ hx hr)
          have ty := (((typed [] _).1 hg).2.1 xs _ _ hx hy)
          refine (hU.2 _ _ ((hU.1 [] _).2 tr) ((hU.1 [] _).2 ty)).1 fun k => ?_
          by_cases hk : 0 < k
          · rcases h1 (k + 1) (by omega) with h2 | ⟨m', x', y', hx', hy', hs'⟩
            · exact absurd hr (h2 n r).1
            · cases hA.unique hr hx'
              cases hA.unique hy hy'
              simpa using hs'
          · exact same_zero (by omega) _ _
      · intro m s hsm
        rcases h1 1 (by omega) with h2 | ⟨m', x, y, hx', hy, -⟩
        · exact absurd hsm (h2 m s).2
        · cases hA.unique hsm hy
          refine ⟨m', x, hx', ?_⟩
          have tr := (((typed [] _).1 hf).2.1 xs _ _ hx hx')
          have ty := (((typed [] _).1 hg).2.1 xs _ _ hx hy)
          refine (hU.2 _ _ ((hU.1 [] _).2 tr) ((hU.1 [] _).2 ty)).1 fun k => ?_
          by_cases hk : 0 < k
          · rcases h1 (k + 1) (by omega) with h2 | ⟨m2, x', y', hx2, hy', hs'⟩
            · exact absurd hx' (h2 _ _).1
            · cases hA.unique hx' hx2
              cases hA.unique hy hy'
              simpa using hs'
          · exact same_zero (by omega) _ _
    exact pt
  · intro hp n
    have hp := perT_fn hp
    by_cases hn : 0 < n
    · refine (same_clo hn).2 ⟨⟨_, _, _, rfl⟩, fun vs hv => ?_⟩
      rw [tcv_params hO.toSoundRest tf] at hv
      have hv := (perL_self_iff hO hTW h [] vs).1 hv
      by_cases hx : ∃ n r, apply O P true n (.ClosureV ps b e) vs = .Ok r
      · obtain ⟨k, r, h1⟩ := hx
        obtain ⟨m, s, h2, h3⟩ := (hp.2.2 vs vs hv).2.1 k r h1
        refine .inr ⟨max k m, r, s, hA _ _ (le_max_left _ _) _ _ _ h1,
          hA _ _ (le_max_right _ _) _ _ _ h2, ?_⟩
        exact (hU.2 _ _ ((hU.1 [] _).2 (perT_trans U _ _ _ h3 (perT_symm U _ _ h3)))
          ((hU.1 [] _).2 (perT_trans U _ _ _ (perT_symm U _ _ h3) h3))).2 h3 _
      · refine .inl fun m x => ⟨fun h1 => hx ⟨m, x, h1⟩, fun h2 => ?_⟩
        obtain ⟨k, r, h1, -⟩ := (hp.2.2 vs vs hv).2.2 m x h2
        exact hx ⟨k, r, h1⟩
    · exact same_zero (by omega) _ _

include hTW in
theorem perOk_tuple {Ts : List Ty} (h : ∀ T ∈ Ts, PerOk O P T) : PerOk O P (.TupleType Ts) := by
  have self : ∀ E v, O.has_type P (.Env [] E) v (.TupleType Ts) = true ↔
      PerT (fnSpecT O P) (.TupleType Ts) v v := by
    intro E v
    rw [Inox.Lowered.has_type_tuple hO hTW, perT_tuple]
    simp only [← Inox.Lowered.have_types_iff hO hTW, perL_self_iff hO hTW h]
    constructor
    · rintro ⟨vs, rfl, hv⟩; exact ⟨vs, vs, rfl, rfl, hv⟩
    · rintro ⟨vs, ws, rfl, e, hv⟩
      cases e
      exact ⟨vs, rfl, hv⟩
  refine ⟨self, fun a b ha hb => ?_, fun a b ha hb m n hmn hs => ?_⟩
  all_goals
    rw [self, perT_tuple] at ha hb
    obtain ⟨vs, _, rfl, e, ha⟩ := ha
    cases e
    obtain ⟨ws, _, rfl, e, hb⟩ := hb
    cases e
  rotate_left
  · by_cases hm : 0 < m
    · exact (same_tuple hm).2 (perL_down hmn h vs ws ha hb ((same_tuple (by omega)).1 hs))
    · exact same_zero (by omega) _ _
  rw [perT_tuple]
  simp only [Value.TupleV.injEq, exists_and_left, exists_eq_left', ← perL_same_iff h vs ws ha hb]
  refine ⟨fun hs n hn => (same_tuple hn).1 (hs n), fun hs n => ?_⟩
  by_cases hn : 0 < n
  · exact (same_tuple hn).2 (hs n hn)
  · exact same_zero (by omega) _ _

include hTW in
theorem perOk_fc {T : Ty} (h : Fc P T) (hk : FoKeys P T)
    (hT : ∀ a b, PerT (fnSpecT O P) T a b ↔ TcvB O P T a b ∧ canonD a = canonD b) : PerOk O P T := by
  have hv := fun E v => has_type_fc hO hTW _ T v E (Nat.lt_succ_self _) h
  refine ⟨fun E v => by rw [hv, hT]; exact ⟨fun h => ⟨⟨h, h⟩, rfl⟩, fun h => h.1.1⟩, fun a b ha hb => ?_,
    fun a b ha hb m n hmn hs => ?_⟩
  all_goals
    rw [hv] at ha hb
    have va := tcv_valTy ha
    have vb := tcv_valTy hb
  rotate_left
  · by_cases hm : 0 < m
    · exact (same_fo hO.toSoundRest hm (fc_fo h) hk va vb).2
        ((same_fo hO.toSoundRest (by omega) (fc_fo h) hk va vb).1 hs)
    · exact same_zero (by omega) _ _
  rw [hT]
  refine ⟨fun hs => ⟨⟨ha, hb⟩, (same_fo hO.toSoundRest Int.one_pos (fc_fo h) hk va vb).1 (hs 1)⟩, fun hc n => ?_⟩
  by_cases hn : 0 < n
  · exact (same_fo hO.toSoundRest hn (fc_fo h) hk va vb).2 hc.2
  · exact same_zero (by omega) _ _

include hTW hD hA in
theorem perOk [KeepsAdmitted O P] : ∀ (T : Ty), Kn P T → PerOk O P T
  | .FunctionType Ts U, h => by
    have h' := h
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h'
    exact perOk_fn hO hTW hA (knTy_erase _ h) (perTy_of_kn _ h) (fun h5 => hD.fn h h5)
      (fun T hT => have := List.sizeOf_lt_of_mem hT; perOk T (h'.1 T hT)) (perOk U h'.2)
  | .TupleType Ts, h => by
    simp only [Kn, knTy, knTys_iff] at h
    exact perOk_tuple hO hTW fun T hT => have := List.sizeOf_lt_of_mem hT; perOk T (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact perOk_fc hO hTW h.1.1 (FoKeys.of_foKeys h.2) fun a b =>
      perT_fo_iff (perFo_iff.2 ⟨fc_fo h.1.1, h.2⟩) (fun _ h => by cases h)
termination_by T => sizeOf T

include hTW hD hA in
/-- Inox gives a type of `knTy` exactly to the values that are the same as themselves as functions:
admitted closures that keep the type, that are total where functions are, and that take the same
arguments to the same results. -/
theorem has_type_iff_per [KeepsAdmitted O P] {T : Ty} (hT : Kn P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpecT O P) T v v :=
  (perOk hO hTW hD hA T hT).1 E v

include hTW hD hA in
/-- Two values of a type of `knTy` are the same at every depth exactly where they are the same as
functions. -/
theorem same_iff_per [KeepsAdmitted O P] {T : Ty} (hT : Kn P T) {a b : Value}
    (ha : O.has_type P (.Env [] []) a T = true) (hb : O.has_type P (.Env [] []) b T = true) :
    (∀ n, sameR O P n a b) ↔ PerT (fnSpecT O P) T a b :=
  (perOk hO hTW hD hA T hT).2 a b ha hb

end

end Inox.Joined
