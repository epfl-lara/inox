/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEquivalent
public import Inox.FLocal
public import Inox.Quotient.RespRep
import all Inox.Semantics

@[expose] public section

/-!
# The truth of quantifiers, for equivalent code

Quantifiers that are the same up to the names of their variables, in environments that give
equivalent values to those that they capture, have the same truth (`ask_class`). This is
`asmC_respects` of `Inox/FEquivalent.lean`, with less asked of the oracle (`CodeOk`).

The proofs about the truth of quantifiers are by induction on its depth, and the truth at a depth
isn't that of the equivalent quantifiers. `classA A` gives a quantifier the truth that `A` gives an
equivalent one. Where `A` is the truth at a depth, the instances of a quantifier have, by `classA`
of the truth at smaller depths, the truth that the quantifier says they have, at values of the
same classes too (`classA_node`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Equivalent Inox.FMono Inox.FEquivalent Inox.Classes

/-- What evaluation needs to give equivalent results to equivalent code. -/
structure CodeOk (Gr : Graph) (O : Oracle) (P : Program) : Prop where
  sound : O.Sound
  oracle : O.Respects
  graph : GraphRespects Gr
  ext : ExtRespects O P
  types : ∀ {e e' : Env} {ps qs : List Param} (vs : List Value),
    EV (.PropV (.Forall ps (.BooleanLiteral true)) e) (.PropV (.Forall qs (.BooleanLiteral true)) e') →
      O.params_have_types P e vs ps = O.params_have_types P e' vs qs

theorem CodeOk.of {Gr : Graph} {O : Oracle} {P : Program} (h : FRespects Gr O P) : CodeOk Gr O P :=
  ⟨h.sound, h.oracle, h.graph, h.ext, fun vs he => (h.types _ _ _ _ vs he).2⟩

/-- Equivalent code has equivalent results in the program, and equivalent values are
representations alike. -/
structure Coded (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) : Prop where
  code : CodeOk noGraph O P
  rep : RespRep P Rep

section
variable {Gr : Graph} {O : Oracle} {P : Program}

theorem respects_le {A1 A2 A3 : Asm} (h : AsmRespects A1 A2) (hl : A2.Le A3) :
    AsmRespects A1 A3 :=
  ⟨fun rho v1 v2 ta tb ps qs b c r hm hr => hl.1 _ _ _ _ (h.1 rho v1 v2 ta tb ps qs b c r hm hr),
    fun rho v1 v2 ta tb p q r hm hr => hl.2 _ _ _ (h.2 rho v1 v2 ta tb p q r hm hr)⟩

/-- Equivalent propositions match. -/
theorem prop_match {t u : Expr} {tys tys' : List TypeBinding} {v1 v2 : List Binding}
    (h : EV (.PropV t (.Env tys v1)) (.PropV u (.Env tys' v2))) :
    G [] v1 v2 (pair_expr tys tys' [] t u) := by
  obtain ⟨pairs, hj, hc⟩ := prop_inv h
  exact ⟨pairs, hj, Rel.of_captures hc⟩

/-- The instances of matching quantifiers at equivalent values have the same truth. -/
theorem instance_ev {A1 A2 : Asm} (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hA : AsmRespects A1 A2) {v1 v2 : List Binding}
    {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    (hm : G [] v1 v2 (pair_expr ta tb [] (.Forall ps b) (.Forall qs c)))
    {xs ys : List Value} (hv : EVs xs ys) {m : Int} {r : Bool}
    (hi : ftinstanceA A1 Gr O P m (.Env ta v1) ps xs b = .Ok r) :
    ftinstanceA A2 Gr O P m (.Env tb v2) qs ys c = .Ok r := by
  obtain ⟨zs, hj, hrel⟩ := hm
  simp only [pair_expr] at hj
  obtain ⟨xs', ys', hxs, hys, rfl⟩ := join_some hj
  have hlen := params_length hxs
  have hlv := values_length hv
  unfold ftinstanceA at hi ⊢
  rcases bind_cases (param_ids ps) xs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩
  · rcases bind_cases (param_ids qs) ys with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hb] at hi
      rw [hb']
      dsimp only at hi ⊢
      have hrel := (hrel.binds ps qs xs ys bs bs' hb hb' hv).right
      obtain ⟨r'', hs, rfl⟩ := (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) b c _ _ _ ta tb
        ⟨ys', hys, hrel⟩).2.ok hi
      exact hs
    · omega
  · rw [hb] at hi; cases hi

/-- An instance of a quantifier that gets stuck does so for the quantifiers that match it. -/
theorem instance_stuck {A1 A2 : Asm} (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hA : AsmRespects A1 A2) {v1 v2 : List Binding}
    {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    (hm : G [] v1 v2 (pair_expr ta tb [] (.Forall ps b) (.Forall qs c))) {xs : List Value}
    (hb : ∃ bs, bind_all (param_ids ps) xs = .Ok bs) : (∃ bs, bind_all (param_ids qs) xs = .Ok bs) ∧
      ∀ m, finstanceA A1 Gr O P m (.Env ta v1) ps xs b = .Stuck →
        finstanceA A2 Gr O P m (.Env tb v2) qs xs c = .Stuck := by
  obtain ⟨zs, hj, hrel⟩ := hm
  simp only [pair_expr] at hj
  obtain ⟨xs', ys', hxs, hys, rfl⟩ := join_some hj
  have hlen := params_length hxs
  obtain ⟨bs, hb⟩ := hb
  rcases bind_cases (param_ids qs) xs with ⟨bs', hq, hl'⟩ | ⟨hq, hl'⟩
  · refine ⟨⟨bs', hq⟩, fun m hi => ?_⟩
    unfold finstanceA at hi ⊢
    rw [hb] at hi
    rw [hq]
    dsimp only at hi ⊢
    have hrel := (hrel.binds ps qs xs xs bs bs' hb hq (values_refl' xs)).right
    exact (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) b c _ _ _ ta tb
      ⟨ys', hys, hrel⟩).1.stuck hi
  · rcases bind_cases (param_ids ps) xs with ⟨_, _, hl⟩ | ⟨hb', _⟩
    · omega
    · rw [hb] at hb'; cases hb'

/-- Matching propositions match in the environments that they capture. -/
theorem prop_capture {t u : Expr} {e e' : Env} (h : EV (.PropV t e) (.PropV u e')) :
    EV (.PropV t (capture e t)) (.PropV u (capture e' u)) := by
  obtain ⟨tys, v1⟩ := e
  obtain ⟨tys', v2⟩ := e'
  exact prop_ev (prop_match h)

/-- That the instances of a quantifier have the truth `r`, where `A` gives the truth of the
quantifiers in each. Those that get stuck don't count where functions are partial. -/
def Insts (Gr : Graph) (O : Oracle) (P : Program) (A : List Value → Asm) (env : Env)
    (ps : List Param) (b : Expr) (r : Bool) : Prop :=
  (r = false ∧ ∃ vs,
    O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ∃ m, ftinstanceA (A vs) Gr O P m (capture env (.Forall ps b)) ps vs b = .Ok false) ∨
  (r = true ∧ ∀ vs,
    (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
    (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) →
      ¬ ∃ m, finstanceA (A vs) Gr O P m (capture env (.Forall ps b)) ps vs b = .Stuck) →
      ∃ m, ftinstanceA (A vs) Gr O P m (capture env (.Forall ps b)) ps vs b = .Ok true)

theorem insts_capture {A : List Value → Asm} {env : Env} {ps : List Param} {b : Expr} {r : Bool} :
    Insts Gr O P A (capture env (.Forall ps b)) ps b r ↔ Insts Gr O P A env ps b r := by
  unfold Insts
  rw [capture_idem, capture_params]

theorem insts_node (hO : O.Sound) {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {ps : List Param} {b : Expr} {r : Bool} : asmD Gr O P (.node g) env ps b = some r ↔
      Insts Gr O P (fun vs => asmD Gr O P (g (capture env (.Forall ps b)) ps b vs)) env ps b r :=
  ⟨asmD_node_inv, fun h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact asmD_node_false h
    · exact asmD_node_true hO h⟩

theorem insts_le (hO : O.Sound) {A A' : List Value → Asm} (hA : ∀ vs, (A vs).Le (A' vs))
    {env : Env} {ps : List Param} {b : Expr} {r : Bool} (h : Insts Gr O P A env ps b r) :
    Insts Gr O P A' env ps b r := by
  rcases h with ⟨rfl, vs, h1, h2, m, h3⟩ | ⟨rfl, h⟩
  · exact .inl ⟨rfl, vs, h1, h2, m, ftinstance_le hO (hA vs) h3⟩
  · exact .inr ⟨rfl, fun vs hv hs =>
      let ⟨m, h⟩ := h vs hv fun hp hb ⟨m, hm⟩ =>
        hs hp hb ⟨m, (finstance_mono hO (hA vs) (Int.le_refl m) _ _ _ _).stuck hm⟩
      ⟨m, ftinstance_le hO (hA vs) h⟩⟩

/-- The instances of matching quantifiers have the same truth. -/
theorem insts_ev (h : CodeOk Gr O P) {A1 A2 : List Value → Asm}
    (hA : ∀ vs, AsmRespects (A1 vs) (A2 vs)) {e e' : Env} {ps qs : List Param} {b c : Expr}
    (hEv : EV (.PropV (.Forall ps b) e) (.PropV (.Forall qs c) e')) {r : Bool}
    (hr : Insts Gr O P A1 e ps b r) : Insts Gr O P A2 e' qs c r := by
  obtain ⟨ta, v1⟩ := e
  obtain ⟨tb, v2⟩ := e'
  have hPv := params_ev (prop_match hEv)
  have hEM : Inox.QEquiv.EnvM (fun ta tb rho => pair_params ta tb rho ps qs)
      (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true)))
      (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) := by
    have h := Inox.QEquiv.forall_true_env hPv
    rwa [capture_idem, capture_idem] at h
  have hSQ : ∀ vs, Inox.QEquiv.SQ
      (.params_have_types P (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps)
      (.params_have_types P (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) vs qs) :=
    fun vs => .inr (.step (.params_have_types (values_refl' vs) hEM))
  have hW : ∀ vs, O.WFC (.params_have_types P
      (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.WFC (.params_have_types P (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) vs qs) :=
    fun vs ⟨β, hdet⟩ =>
      ⟨β, hdet.inv (Inox.QEquiv.rhs_sq h.sound.toSoundRest h.oracle) (hSQ vs)⟩
  have hm := prop_match (prop_capture hEv)
  have hT := fun vs => h.types vs hPv
  rcases hr with ⟨rfl, vs, hwf, hpt, m, hi⟩ | ⟨rfl, ht⟩
  · exact .inl ⟨rfl, vs, hW vs hwf, (hT vs).symm.trans hpt, m,
      instance_ev h.oracle h.graph h.ext (hA vs) hm (values_refl' vs) hi⟩
  · refine .inr ⟨rfl, fun vs hpt hs => ?_⟩
    obtain ⟨m, hi⟩ := ht vs (fun hw => (hT vs).trans (hpt (hW vs hw))) fun hp hb ⟨m, hm'⟩ =>
      let ⟨hq, hst⟩ := instance_stuck h.oracle h.graph h.ext (hA vs) hm hb
      hs hp hq ⟨m, hst m hm'⟩
    exact ⟨m, instance_ev h.oracle h.graph h.ext (hA vs) hm (values_refl' vs) hi⟩

/-- What the truth of quantifiers at a depth says of one, their truth at no depth in particular
says of the quantifiers that match it. -/
theorem asmD_code (h : CodeOk Gr O P) :
    ∀ d : Depth, AsmRespects (asmD Gr O P d) (asmC Gr O P)
  | .zero => ⟨fun rho v1 v2 ta tb ps qs b c r _ hr => by simp [asmD] at hr,
      fun rho v1 v2 ta tb p q r _ hr => by simp [asmD] at hr⟩
  | .node g => by
    have ih := fun env ps b vs => asmD_code h (g env ps b vs)
    refine respects_le (A2 := asmD Gr O P (.node fun _ _ _ _ => dstar Gr O P)) ⟨?_, ?_⟩
      (asmD_le_asmC h.sound _)
    · intro rho v1 v2 ta tb ps qs b c r hm hr
      rw [← asmD_capture] at hr ⊢
      exact (insts_node h.sound).2 (insts_ev h (fun vs => ih _ ps b vs) (prop_ev hm)
        ((insts_node h.sound).1 hr))
    · intro rho v1 v2 ta tb p q r hm hr
      obtain ⟨m, hm'⟩ := asmD_node_as_inv hr
      obtain ⟨r'', hs, rfl⟩ := (feval_respects_k h.oracle h.graph (ih _ [] p []) h.ext _ m
        (Nat.le_refl _) p q _ _ _ ta tb (prop_match (prop_ev hm))).2.ok hm'
      exact asmD_node_as h.sound hs

/-! ## The truth of a class -/

/-- The truth that `A` gives a value that is a quantifier. -/
def askFa (A : Asm) : Value → Option Bool
  | .PropV (.Forall ps b) env => A env ps b
  | _ => none

/-- The truth that `A` gives a value that is an assumption. -/
def askAs (A : Asm) : Value → Option Bool
  | .PropV p env => A.as env p
  | _ => none

/-- Values equivalent to a proposition are propositions. -/
theorem ev_prop_inv {p : Expr} {e : Env} {w : Value} (h : EV (.PropV p e) w) :
    ∃ q e', w = .PropV q e' := by
  obtain ⟨tys, vars⟩ := e
  have := (eqv_iff _ _).1 h
  simp only [Equivalent.Inv] at this
  obtain ⟨u, t2, v2, pairs, he, -⟩ := this
  exact ⟨_, _, he⟩

/-- Propositions that match a quantifier are quantifiers. -/
theorem ev_forall_inv {ps : List Param} {b : Expr} {e : Env} {w : Value}
    (h : EV (.PropV (.Forall ps b) e) w) : ∃ qs c e', w = .PropV (.Forall qs c) e' := by
  obtain ⟨q, e', rfl⟩ := ev_prop_inv h
  obtain ⟨tys, vars⟩ := e
  obtain ⟨tys', vars'⟩ := e'
  obtain ⟨pairs, hj, -⟩ := prop_inv h
  unfold pair_expr at hj
  split at hj <;> first | exact ⟨_, _, _, rfl⟩ | cases hj

theorem ask_ev {A1 A2 : Asm} (hA : AsmRespects A1 A2) {v w : Value} (h : EV v w) {r : Bool} :
    (askFa A1 v = some r → askFa A2 w = some r) ∧ (askAs A1 v = some r → askAs A2 w = some r) := by
  constructor
  · intro hr
    unfold askFa at hr
    split at hr
    · next ps b e =>
      obtain ⟨qs, c, e', rfl⟩ := ev_forall_inv h
      obtain ⟨tys, vars⟩ := e
      obtain ⟨tys', vars'⟩ := e'
      exact hA.1 _ _ _ _ _ _ _ _ _ _ (prop_match h) hr
    · cases hr
  · intro hr
    unfold askAs at hr
    split at hr
    · next p e =>
      obtain ⟨q, e', rfl⟩ := ev_prop_inv h
      obtain ⟨tys, vars⟩ := e
      obtain ⟨tys', vars'⟩ := e'
      exact hA.2 _ _ _ _ _ _ _ _ (prop_match h) hr
    · cases hr

/-- Quantifiers of one class have the same truth. -/
theorem ask_class {A : Asm} (hA : AsmRespects A A) {v w : Value} (h : Same v w) :
    askFa A v = askFa A w ∧ askAs A v = askAs A w := by
  induction h with
  | step h =>
    have h' := eqv_symm h
    exact ⟨Option.ext fun r => ⟨(ask_ev hA h).1, (ask_ev hA h').1⟩,
      Option.ext fun r => ⟨(ask_ev hA h).2, (ask_ev hA h').2⟩⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ i1 i2 => exact ⟨i1.1.trans i2.1, i1.2.trans i2.2⟩

/-- `f` gives the truth `r` to a value of the class of `v`. -/
def ClassAsk (f : Value → Option Bool) (v : Value) (r : Bool) : Prop :=
  ∃ w, Same v w ∧ f w = some r

open Classical in
/-- The truth that `f` gives a value of the class of `v`, if it gives one. -/
noncomputable def classAsk (f : Value → Option Bool) (v : Value) : Option Bool :=
  if h : ∃ r, ClassAsk f v r then some h.choose else none

theorem classAsk_same {f : Value → Option Bool} {v w : Value} (h : Same v w) :
    classAsk f v = classAsk f w := by
  have e : ClassAsk f v = ClassAsk f w :=
    funext fun r => propext ⟨fun ⟨u, a, b⟩ => ⟨u, h.symm.trans a, b⟩, fun ⟨u, a, b⟩ => ⟨u, h.trans a, b⟩⟩
  unfold classAsk
  rw [e]

theorem classAsk_some {f : Value → Option Bool} {v : Value} {r : Bool} (h : classAsk f v = some r) :
    ∃ w, Same v w ∧ f w = some r := by
  unfold classAsk at h
  split at h
  · next hx => cases h; exact hx.choose_spec
  · cases h

/-- The truth that `A` gives to a quantifier or an assumption of the same class. -/
noncomputable def classA (A : Asm) : Asm where
  fa env ps b := classAsk (askFa A) (.PropV (.Forall ps b) (capture env (.Forall ps b)))
  as env p := classAsk (askAs A) (.PropV p (capture env p))

theorem classA_respects (A : Asm) : AsmRespects (classA A) (classA A) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hm hr => (classAsk_same (.step (prop_ev hm))).symm.trans hr,
    fun _ _ _ _ _ _ _ _ hm hr => (classAsk_same (.step (prop_ev hm))).symm.trans hr⟩

theorem classA_local (A : Asm) : FLocal.ALocal (classA A) :=
  ⟨fun tys v1 v2 ps b hag => by simp only [classA, hag.capture_eq tys],
    fun tys v1 v2 p hag => by simp only [classA, hag.capture_eq tys]⟩

theorem classA_le_asmC (h : CodeOk Gr O P) (d : Depth) :
    (classA (asmD Gr O P d)).Le (asmC Gr O P) := by
  have hC : AsmRespects (asmC Gr O P) (asmC Gr O P) := asmD_code h (dstar Gr O P)
  refine ⟨fun env ps b r hr => ?_, fun env p r hr => ?_⟩
  · obtain ⟨w, hs, hw⟩ := classAsk_some hr
    have h1 := (ask_ev (asmD_code h d) (eqv_refl w)).1 hw
    rw [← (ask_class hC hs).1] at h1
    exact (congrArg (· = some r) (asmD_capture (dstar Gr O P) env ps b)).mp h1
  · obtain ⟨w, hs, hw⟩ := classAsk_some hr
    have h1 := (ask_ev (asmD_code h d) (eqv_refl w)).2 hw
    rw [← (ask_class hC hs).2] at h1
    exact (congrArg (· = some r) (asmD_as_capture (dstar Gr O P) env p)).mp h1

theorem le_classA (h : CodeOk Gr O P) (d : Depth) :
    (asmD Gr O P d).Le (classA (asmD Gr O P d)) := by
  have hd := asmD_le_asmC (G := Gr) (P := P) h.sound d
  have hc := classA_le_asmC h d
  refine ⟨fun env ps b r hr => ?_, fun env p r hr => ?_⟩
  · have hex : ∃ r, ClassAsk (askFa (asmD Gr O P d))
        (.PropV (.Forall ps b) (capture env (.Forall ps b))) r := ⟨r, _, .refl _, by rw [askFa, asmD_capture]; exact hr⟩
    have hv : (classA (asmD Gr O P d)) env ps b = some hex.choose := dite_eq_left hex
    rw [hv, ← Option.some.inj ((hc.1 _ _ _ _ hv).symm.trans (hd.1 _ _ _ _ hr))]
  · have hex : ∃ r, ClassAsk (askAs (asmD Gr O P d)) (.PropV p (capture env p)) r := ⟨r, _, .refl _, by rw [askAs, asmD_as_capture]; exact hr⟩
    have hv : (classA (asmD Gr O P d)).as env p = some hex.choose := dite_eq_left hex
    rw [hv, ← Option.some.inj ((hc.2 _ _ _ hv).symm.trans (hd.2 _ _ _ hr))]

/-- The instances of the quantifiers of one class have the same truth. -/
theorem insts_class (h : CodeOk Gr O P) {A : List Value → Asm}
    (hA : ∀ vs, AsmRespects (A vs) (A vs)) {e e' : Env} {ps qs : List Param} {b c : Expr}
    (hs : Same (.PropV (.Forall ps b) e) (.PropV (.Forall qs c) e')) {r : Bool}
    (hr : Insts Gr O P A e ps b r) : Insts Gr O P A e' qs c r := by
  let C : Value → Prop := fun v => ∃ ps b e, v = .PropV (.Forall ps b) e ∧ Insts Gr O P A e ps b r
  have step : ∀ {v w}, EV v w → C v → C w := by
    rintro v w he ⟨ps, b, e, rfl, hi⟩
    obtain ⟨qs, c, e', rfl⟩ := ev_forall_inv he
    exact ⟨qs, c, e', rfl, insts_ev h hA he hi⟩
  have key : ∀ {v w}, Same v w → (C v ↔ C w) := fun hs => by
    induction hs with
    | step he => exact ⟨step he, step (eqv_symm he)⟩
    | symm _ ih => exact ih.symm
    | trans _ _ i1 i2 => exact i1.trans i2
  obtain ⟨_, _, _, e, hi⟩ := (key hs).1 ⟨_, _, _, rfl, hr⟩
  cases e
  exact hi

/-- What the class of a quantifier says at a depth of its instances: that they have the truth that
their classes have at depths that are smaller. -/
theorem classA_node (h : CodeOk Gr O P) {g : Env → List Param → Expr → List Value → Depth}
    {env : Env} {ps : List Param} {b : Expr} {r : Bool}
    (hr : classA (asmD Gr O P (.node g)) env ps b = some r) :
    ∃ e' qs c, Insts Gr O P (fun vs => classA (asmD Gr O P (g e' qs c vs))) env ps b r := by
  obtain ⟨w, hs, hw⟩ := classAsk_some hr
  unfold askFa at hw
  split at hw
  case h_2 => cases hw
  next qs c e =>
  refine ⟨capture e (.Forall qs c), qs, c, ?_⟩
  have h0 := insts_le h.sound (fun vs => le_classA h _) ((insts_node h.sound).1 hw)
  exact insts_capture.1 (insts_class h (fun _ => classA_respects _) hs.symm h0)

theorem classA_zero {env : Env} {ps : List Param} {b : Expr} :
    classA (asmD Gr O P .zero) env ps b = none :=
  Option.eq_none_iff_forall_ne_some.2 fun r hr => by
    obtain ⟨w, -, hw⟩ := classAsk_some hr
    unfold askFa at hw
    split at hw <;> simp [asmD] at hw

theorem classA_zero_as {env : Env} {p : Expr} : (classA (asmD Gr O P .zero)).as env p = none :=
  Option.eq_none_iff_forall_ne_some.2 fun r hr => by
    obtain ⟨w, -, hw⟩ := classAsk_some hr
    unfold askAs at hw
    split at hw <;> simp [asmD] at hw

/-- The instances of a quantifier at values of the same classes have the same truth. -/
theorem instance_class (h : CodeOk Gr O P) {A : Asm} (hA : AsmRespects A A) {xs ys : List Value}
    (hs : Sames xs ys) {e : Env} {ps : List Param} {b : Expr} {m : Int} {r : Bool} :
    ftinstanceA A Gr O P m e ps xs b = .Ok r ↔ ftinstanceA A Gr O P m e ps ys b = .Ok r := by
  obtain ⟨tys, vars⟩ := e
  induction hs with
  | step hv =>
    exact ⟨instance_ev h.oracle h.graph h.ext hA (prop_match (eqv_refl _)) hv,
      instance_ev h.oracle h.graph h.ext hA (prop_match (eqv_refl _)) (values_symm' hv)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2

/-- Assumptions of one class have the same truth, by `ftruthA`. -/
theorem truth_class (h : CodeOk Gr O P) {A : Asm} (hA : AsmRespects A A) {e e' : Env} {p q : Expr}
    (hs : Same (.PropV p e) (.PropV q e')) {m : Int} {r : Bool}
    (hr : ftruthA A Gr O P m e p = .Ok r) : ftruthA A Gr O P m e' q = .Ok r := by
  let C : Value → Prop := fun v => ∃ p e, v = .PropV p e ∧ ftruthA A Gr O P m e p = .Ok r
  have step : ∀ {v w}, EV v w → C v → C w := by
    rintro v w he ⟨p, e, rfl, hi⟩
    obtain ⟨q, e', rfl⟩ := ev_prop_inv he
    obtain ⟨tys, vars⟩ := e
    obtain ⟨tys', vars'⟩ := e'
    obtain ⟨r', h1, rfl⟩ := (feval_respects_k h.oracle h.graph hA h.ext _ m (Nat.le_refl _) p q _ _ _
      tys tys' (prop_match he)).2.ok hi
    exact ⟨q, _, rfl, h1⟩
  have key : ∀ {v w}, Same v w → (C v ↔ C w) := fun hs => by
    induction hs with
    | step he => exact ⟨step he, step (eqv_symm he)⟩
    | symm _ ih => exact ih.symm
    | trans _ _ i1 i2 => exact i1.trans i2
  obtain ⟨_, _, e, hi⟩ := (key hs).1 ⟨_, _, rfl, hr⟩
  cases e
  exact hi

/-- What the class of an assumption says at a depth of it: that it has this truth with that which
the classes have at a smaller depth. -/
theorem classA_node_as (h : CodeOk Gr O P) {g : Env → List Param → Expr → List Value → Depth}
    {env : Env} {p : Expr} {r : Bool} (hr : (classA (asmD Gr O P (.node g))).as env p = some r) :
    ∃ e' q m, ftruthA (classA (asmD Gr O P (g e' [] q []))) Gr O P m (capture env p) p = .Ok r := by
  obtain ⟨w, hs, hw⟩ := classAsk_some hr
  unfold askAs at hw
  split at hw
  case h_2 => cases hw
  next q e =>
  obtain ⟨m, hm⟩ := asmD_node_as_inv hw
  refine ⟨capture e q, q, m, ?_⟩
  -- the member of the class, in the environment that it captures
  have hc : Same (.PropV p (capture env p)) (.PropV q (capture e q)) := by
    let cap : Value → Value := fun | .PropV p e => .PropV p (capture e p) | v => v
    have hcap : ∀ v w, EV v w → EV (cap v) (cap w) := by
      intro v w he
      by_cases hv : ∃ p e, v = .PropV p e
      · obtain ⟨p, e, rfl⟩ := hv
        obtain ⟨q, e', rfl⟩ := ev_prop_inv he
        exact prop_capture he
      · have hw : ¬ ∃ p e, w = .PropV p e := fun ⟨p, e, hw⟩ => hv (ev_prop_inv (hw ▸ eqv_symm he))
        have e1 : ∀ v : Value, (¬ ∃ p e, v = .PropV p e) → cap v = v := fun v hv => by
          cases v <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hv
        rwa [e1 v hv, e1 w hw]
    have := Gen.map cap hcap hs
    simpa only [cap, capture_idem] using this
  exact truth_class h (classA_respects _) hc.symm (ftruth_le h.sound (le_classA h _) hm)

/-- That code has results of the same classes, and the same truth, where the variables `ids` have
the values `xs` and where they have the values `ys`. -/
def BindSame (Gr : Graph) (O : Oracle) (P : Program) (tys : List TypeBinding) (ids : List Id)
    (xs ys : List Value) : Prop :=
  ∀ bs, bind_all ids xs = .Ok bs → ∃ bs', bind_all ids ys = .Ok bs' ∧ ∀ m e,
    (∀ v, feval Gr O P m (.Env tys bs) e = .Ok v →
      ∃ w, feval Gr O P m (.Env tys bs') e = .Ok w ∧ Same v w) ∧
    ∀ r, ftruth Gr O P m (.Env tys bs) e = .Ok r → ftruth Gr O P m (.Env tys bs') e = .Ok r

theorem bindSame_ev (h : CodeOk Gr O P) (tys : List TypeBinding) (ids : List Id)
    {xs ys : List Value} (hv : EVs xs ys) : BindSame Gr O P tys ids xs ys := by
  intro bs hb
  have hid : ∀ ids : List Id, param_ids (ids.map fun x => .Param x .IntegerType) = ids := by
    intro ids; induction ids with
    | nil => rfl
    | cons x ids ih => simp only [List.map_cons, param_ids, ih]
  generalize hp : ids.map (fun x => Param.Param x .IntegerType) = ps
  have hid := hp ▸ hid ids
  have hlv := values_length hv
  rcases bind_cases (param_ids ps) xs with ⟨bs1, hb1, hl⟩ | ⟨hb1, hl⟩
  · rcases bind_cases (param_ids ps) ys with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hid] at hb1 hb'
      rw [hb] at hb1; cases hb1
      refine ⟨bs', hb', fun m e => ?_⟩
      obtain ⟨zs, hj, hrel⟩ := prop_match (eqv_refl (.PropV (.Forall ps e) (.Env tys [])))
      simp only [pair_expr] at hj
      obtain ⟨xs', ys', hxs, hys, rfl⟩ := join_some hj
      have hrel := (hrel.binds ps ps xs ys bs bs' (by rw [hid]; exact hb) (by rw [hid]; exact hb')
        hv).right
      simp only [FLocal.append_env_eq, List.append_nil] at hrel
      have hC : AsmRespects (asmC Gr O P) (asmC Gr O P) := asmD_code h (dstar Gr O P)
      have := feval_respects_k h.oracle h.graph hC h.ext _ m (Nat.le_refl _) e e _ _ _
        tys tys ⟨ys', hys, hrel⟩
      exact ⟨fun v hv => let ⟨w, h1, h2⟩ := this.1.ok hv; ⟨w, h1, .step h2⟩,
        fun r hr => by obtain ⟨r', h1, rfl⟩ := this.2.ok hr; exact h1⟩
    · omega
  · rw [hid] at hb1; rw [hb] at hb1; cases hb1

theorem BindSame.trans {tys : List TypeBinding} {ids : List Id} {xs ys zs : List Value}
    (h1 : BindSame Gr O P tys ids xs ys) (h2 : BindSame Gr O P tys ids ys zs) :
    BindSame Gr O P tys ids xs zs := by
  intro bs hb
  obtain ⟨bs1, hb1, e1⟩ := h1 bs hb
  obtain ⟨bs2, hb2, e2⟩ := h2 bs1 hb1
  refine ⟨bs2, hb2, fun m e => ⟨fun v hv => ?_, fun r hr => (e2 m e).2 r ((e1 m e).2 r hr)⟩⟩
  obtain ⟨w, hw, s1⟩ := (e1 m e).1 v hv
  obtain ⟨u, hu, s2⟩ := (e2 m e).1 w hw
  exact ⟨u, hu, s1.trans s2⟩

/-- Code has results of the same classes, and the same truth, where its variables have values of
the same classes. -/
theorem bindSame_class (h : CodeOk Gr O P) (tys : List TypeBinding) (ids : List Id)
    {xs ys : List Value} (hs : Sames xs ys) :
    BindSame Gr O P tys ids xs ys ∧ BindSame Gr O P tys ids ys xs := by
  induction hs with
  | step hv => exact ⟨bindSame_ev h tys ids hv, bindSame_ev h tys ids (values_symm' hv)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact ⟨i1.1.trans i2.1, i2.2.trans i1.2⟩

end

end Inox.Quotient
