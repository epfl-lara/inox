/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotUnints
public import Inox.Joined.QuotPred
public import Inox.Joined.QuotLink
public import Inox.Joined.Applications.Refined
public import Inox.Joined.TypedOfTy
import all Inox.Semantics

@[expose] public section

/-!
# Refined results of uninterpreted functions next to quotients

The query assumes of each call of an uninterpreted function whose result has a refinement that the predicate
of the refinement holds of its result. In the semantics it does, as the interpretation of the function is of
its type (`uref_typed`). The solver reads the predicate with the chosen members of the classes of quotients,
which gives the same where the predicate reads no representation (`refHolds_graph`), and is what the solver
assumes of the quotients, as it does of the constraints and of the invariants, where it does (`RefsRead`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.Quotient (classGraph)

/-- The predicate `p` of a refinement reads no representation of a quotient (`heldE`, `heldTP`). -/
def refHeldB (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (p : Expr) : Bool :=
  if Inox.FMono.propForm p then heldTP (heldIds fs cs ss) (heldSet fs cs ss) p
  else heldE (heldIds fs cs ss) (heldSet fs cs ss) p

/-- **A held predicate of a refinement that holds in the semantics holds on any graph** that answers no held
function. -/
theorem refHolds_graph {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound)
    (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {p : Expr} (hp : refHeldB fs cs ss p = true) {env : Env}
    (hr : Inox.Lowered.RefHolds noGraph O (.Program fs cs ss is eqs ft) env p) : Inox.Lowered.RefHolds Gs O (.Program fs cs ss is eqs ft) env p := by
  obtain ⟨n, h1, h2⟩ := hr
  unfold refHeldB at hp
  refine ⟨n, fun hf => ?_, fun ht => ?_⟩
  · rw [hf] at hp
    exact held_graph h heldIds_ctors (fun _ _ => rfl) hG.1 (fun s hs => ⟨rfl, hG.2 s hs⟩) (by simpa using hp) (h1 hf)
  · rw [ht] at hp
    exact ftruth_graphs hO h heldIds_ctors p (by simpa using hp) (fun _ _ => rfl) hG.1 (fun s hs => ⟨rfl, hG.2 s hs⟩)
      _ _ _ (h2 ht)

/-- The predicates of the refinements of the results of uninterpreted functions that read representations of
quotients can't tell the members of a class apart: where such a predicate holds of the result of a call on
arguments of the types of the parameters, it holds of it on the graph `Gs`, which reads the chosen members. This
says nothing of the predicates that read no representation (`refHeldB`). -/
def RefsRead (Gs : Graph) (O : Oracle) (R : InputRead) : Prop :=
  ∀ f ps y B pred, (f, [], .PiType ps (.RefinementType y B pred)) ∈ R.unintTys →
    refHeldB R.funs R.ctors R.sorts pred = false → ∀ fuel vs v bs, List.Forall₂ (ArgOf O R) vs (param_types ps) →
      unintEvalAt noGraph O R.program fuel f [] vs = .Ok v → bind_all (param_ids ps) vs = .Ok bs →
        Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred →
          Inox.Lowered.RefHolds Gs O R.program (.Env [] (.Binding y v :: bs)) pred

/-- The predicates of all these refinements read no representation. -/
def refsHeldB (R : InputRead) : Bool :=
  R.unintTys.all fun
    | (_, _, .PiType _ (.RefinementType _ _ pred)) => refHeldB R.funs R.ctors R.sorts pred
    | _ => true

theorem refsRead_of_held {Gs : Graph} {O : Oracle} {R : InputRead} (h : refsHeldB R = true) : RefsRead Gs O R :=
  fun _ _ _ _ _ hm hp => by
    have := List.all_eq_true.mp h _ hm
    simp only [hp] at this
    cases this

/-- The type `T` of a parameter is one of data, without refinements. -/
def dataPar (T : Ty) : Bool := tysEqB [erase T] [T] && Inox.Quotient.dataT T

/-- The refinements of results that the lowering of a link next to quotients assumes (`Link.ur`) are those of the
declared types of the functions, by Boolean expressions or propositions, of functions whose results are refined at
all arguments (`InputRead.refinedAt`) or whose parameters are of types of data without refinements. Those that read
representations are of functions without type parameters. -/
def urefsQuotCheck (R : InputRead) (L : Link) : Bool :=
  L.ur.all fun (n, xs, y, pred) => (match L.unintTyOf R n with
    | some (.PiType ps (.RefinementType y' _ pred')) => xs == param_ids ps && y == y' && exprEq 1000 pred pred' &&
        (R.refinedAt (L.fn n) || (param_types ps).all dataPar)
    | _ => false) &&
    (boolExpr R.funs pred || Inox.FMono.propForm pred) &&
    (refHeldB R.funs R.ctors R.sorts pred || (L.unintTargs n).isEmpty)

/-- What `urefsQuotCheck` checks of a refinement. -/
theorem urefsQuotCheck_spec {R : InputRead} {L : Link} (h : urefsQuotCheck R L = true) {n : Id} {xs : List Id} {y : Id}
    {pred : Expr} (hm : (n, xs, y, pred) ∈ L.ur) :
    (∃ ps B, L.unintTyOf R n = some (.PiType ps (.RefinementType y B pred)) ∧ xs = param_ids ps ∧
      (R.refinedAt (L.fn n) = true ∨ ∀ T ∈ param_types ps, erase T = T ∧ Inox.Quotient.dataT T = true)) ∧
    (boolExpr R.funs pred = true ∨ Inox.FMono.propForm pred = true) ∧
    (refHeldB R.funs R.ctors R.sorts pred = true ∨ L.unintTargs n = []) := by
  have h := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  split at h1
  · next ps y' B pred' hT =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, he⟩, h1⟩ := h1
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
    refine ⟨ps, B, hT, rfl, h1.imp id fun h1 T hT => ?_⟩
    have := h1 T hT
    simp only [dataPar, Bool.and_eq_true] at this
    exact ⟨(List.cons.inj (tysEqB_eq this.1)).1, this.2⟩
  · cases h1

variable {O : Oracle} {R : InputRead} {L : Link}

/-- Values of the erasures of types are arguments of these types (`ArgOf`). -/
theorem argOfs_of_tcvl : ∀ {Ts : List Ty} {vs : List Value}, TCVL O R.program (erase_all Ts) vs →
    List.Forall₂ (ArgOf O R) vs Ts
  | [], _, h => by simp only [erase_all] at h; cases h; exact .nil
  | T :: Ts, _, h => by
    simp only [erase_all] at h
    cases h with
    | cons h hs => exact .cons ⟨ofTy_of_tcv h, h⟩ (argOfs_of_tcvl hs)

theorem erase_all_of_each : ∀ {Ts : List Ty}, (∀ T ∈ Ts, erase T = T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by rw [erase_all, h T (.head _), erase_all_of_each fun T hT => h T (.tail _ hT)]

theorem forall₂_of_zip {α β : Type _} {Q : α → β → Prop} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    (∀ p ∈ xs.zip ys, Q p.1 p.2) → List.Forall₂ Q xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h => .cons (h _ (.head _)) (forall₂_of_zip (Nat.succ.inj hl) fun p hp => h p (.tail _ hp))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by cases hl

/-- Arguments of data types without refinements that are typed are of the types of the parameters. -/
theorem params_typed_data (hO : O.Sound) (hTW : O.TypingWF R.program) : ∀ {ps : List Param} {vs : List Value} {E : List Binding},
    (∀ T ∈ param_types ps, erase T = T) →
    List.Forall₂ (fun v T => O.has_type R.program (.Env [] []) v T = true) vs (param_types ps) →
      O.params_have_types R.program (.Env [] E) vs ps = true
  | [], _, _, _, h => by
    simp only [param_types] at h; cases h
    exact (params_have_types_iff hO hTW).mpr trivial
  | .Param x T :: ps, _, E, he, h => by
    simp only [param_types] at h he
    cases h with
    | cons h hs =>
      exact (params_have_types_iff hO hTW).mpr ⟨typed_env hO hTW (he T (.head _)) [] E h,
        (params_have_types_iff hO hTW).mp (params_typed_data hO hTW (fun T hT => he T (.tail _ hT)) hs)⟩

/-- **The predicate of the refinement of the result of an uninterpreted function holds of the results of its calls**
in the semantics, on arguments of the types of its parameters, or on any where its results are refined at all. -/
theorem uref_typed [ByResults] (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {n : Id}
    {ps : List Param} {y : Id} {B : Ty} {pred : Expr} (hT : L.unintTyOf R n = some (.PiType ps (.RefinementType y B pred)))
    (hbe : boolExpr R.funs pred = true ∨ Inox.FMono.propForm pred = true) {vs : List Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hty : R.refinedAt (L.fn n) = true ∨ (∀ T ∈ param_types ps, erase T = T) ∧
      List.Forall₂ (fun v T => O.has_type R.program (.Env [] []) v T = true) vs (param_types ps)) {fuel : Int} {v : Value}
    (hv : unintEvalAt noGraph O R.program fuel (L.fn n) (L.unintTargs n) vs = .Ok v) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧ Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred := by
  obtain ⟨bs, hbs, ht⟩ := unint_typed hO hTW hit hT hargs (hty.imp id fun h => params_typed_data hO hTW h.1 h.2) hv
  exact ⟨bs, hbs, ref_held hO hR hTW hbe ht⟩

/-- What the graph of the input answers for a call of an uninterpreted function whose interpretation it answers
by its results is a result of the call in the semantics. -/
theorem unintEvalAt_noGraph {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop} {f : Id} {θ : List Ty}
    {i : Interpretation} (hO : O.Sound) (hi : lookup_interpretation R.interps f θ = .Ok i) (hF : F (interpClo i)) {n : Int}
    {vs : List Value} {v : Value} (hv : unintEvalAt (classGraph O R.program ch A F) O R.program n f θ vs = .Ok v) :
    ∃ m, unintEvalAt noGraph O R.program m f θ vs = .Ok v := by
  cases i with
  | Interpretation f' θ' ps pts r b =>
  have hu : (classGraph O R.program ch A F).unint f θ =
      Inox.Quotient.resultApps O R.program F (interpClo (.Interpretation f' θ' ps pts r b)) := by
    simp only [classGraph, Inox.Quotient.resultUnints, InputRead.program, Inox.Quotient.interps, hi]
  have hap : fapply (classGraph O R.program ch A F) O R.program n (interpClo (.Interpretation f' θ' ps pts r b)) vs = .Ok v := by
    rw [Inox.Quotient.resultApps_some hF] at hu
    rw [unintEvalAt, hu] at hv
    rw [Inox.Quotient.fapplyA_app (Inox.Quotient.resultApps_some hF)]
    exact hv
  obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hF).1 hap
  refine ⟨m, ?_⟩
  rw [unintEvalAt_unfolds]
  simp only [InputRead.program, hi]
  simp only [interpClo, InputRead.program] at hm
  rw [fapplyA_closure] at hm
  simp only [param_ids_interpParams, append_env_nil, dite_eq_ite] at hm
  exact hm

/-- **The refinements of the results of uninterpreted functions hold as the solver reads them.** -/
theorem uref_holds [ByResults] {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop} (hO : O.Sound) (hR : O.Respects)
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (hh : heldOk R.funs R.ctors R.sorts = true)
    (hG : HeldOn (classGraph O R.program ch A F) R.funs R.ctors R.sorts)
    (hRR : RefsRead (classGraph O R.program ch A F) O R) (hc : urefsQuotCheck R L = true) {m n : Id} {xs : List Id} {y : Id}
    {pred : Expr} (hm : (m, xs, y, pred) ∈ L.ur) (hfn : L.fn m = L.fn n) (hθ : L.unintTargs m = L.unintTargs n)
    {vs : List Value} (hargs : ∀ {ps : List Param} {U : Ty}, L.unintTyOf R n = some (.PiType ps U) →
      List.Forall₂ (ArgOf O R) vs (param_types ps) ∧ ((∀ T ∈ param_types ps, erase T = T ∧ Inox.Quotient.dataT T = true) →
        List.Forall₂ (fun v T => O.has_type R.program (.Env [] []) v T = true) vs (param_types ps)))
    (hF : ∀ i, lookup_interpretation R.interps (L.fn n) (L.unintTargs n) = .Ok i → F (interpClo i)) {fuel : Int} {v : Value}
    (hv : unintEvalAt (classGraph O R.program ch A F) O R.program fuel (L.fn n) (L.unintTargs n) vs = .Ok v) :
    ∃ bs, bind_all xs vs = .Ok bs ∧
      Inox.Lowered.RefHolds (classGraph O R.program ch A F) O R.program (.Env [] (.Binding y v :: bs)) pred := by
  obtain ⟨⟨ps, B, hT, rfl, hpar⟩, hbe, hread⟩ := urefsQuotCheck_spec hc hm
  have hT' : L.unintTyOf R n = some (.PiType ps (.RefinementType y B pred)) := by
    rw [← hT, Link.unintTyOf, Link.unintTyOf, hfn, hθ]
  obtain ⟨h1, h2⟩ := hargs hT'
  obtain ⟨i, hi⟩ := unintEvalAt_class_ok hv
  obtain ⟨k, hk⟩ := unintEvalAt_noGraph hO hi (hF i hi) hv
  obtain ⟨bs, hbs, hr⟩ := uref_typed hO hR hTW hit hT' hbe h1
    (hpar.imp (fun h => hfn ▸ h) fun h => ⟨fun T hT => (h T hT).1, h2 h⟩) hk
  refine ⟨bs, hbs, ?_⟩
  cases hp : refHeldB R.funs R.ctors R.sorts pred with
  | true => exact refHolds_graph hO hh hG hp hr
  | false =>
    have h0 : L.unintTargs n = [] := by rw [← hθ]; exact hread.resolve_left (by rw [hp]; exact Bool.false_ne_true)
    obtain ⟨tps, T0, hmem, -, hl, he⟩ := unintTyOf_spec hT'
    rw [h0] at hl he hk
    obtain rfl := List.length_eq_zero_iff.mp hl
    rw [show (([] : List Id).zip ([] : List Ty)) = [] from rfl, tyAt_nil] at he
    exact hRR _ _ _ _ _ (he ▸ hmem) hp _ _ _ _ h1 hk hbs hr

/-- A link without typing symbols has none of results. -/
theorem rtypSym_nil (h : L.tys = []) (f : Id) : L.rtypSym R f = none := by
  cases hr : L.rtypSym R f with
  | none => rfl
  | some t =>
    rcases rtypSym_some hr with h' | ⟨-, h'⟩
    · unfold Link.rtypOf at h'
      simp only [h, List.findSome?_nil, ite_self] at h'
      split at h'
      · split at h' <;> cases h'
      · cases h'
    · rw [Link.restypOf_nil h] at h'; cases h'

end Inox.Joined
