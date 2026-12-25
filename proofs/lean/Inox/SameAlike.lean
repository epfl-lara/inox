/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApply
public import Inox.AsmApply
public import Inox.SameFo
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of the functions of the input are congruent

The values of a type of `FnsTy` that relate are the same in the input, with its answers, where their
encodings are the same in the encoded program, with any answers consistent with determination
(`SameTy`): values without functions by `fo_sameUp`, tuples by their components, and functions by their
values at the arguments of the types of their parameters, which relate in both directions
(`EncAlike`), and whose values relate (`apply_fwd`, `apply_back`) and are the same where those of the
input are (`fn_sameTy`).

A function of the input that type checks is congruent: it has results that are the same, at every
depth, at arguments that are the same at every depth. Its encoding is then congruent too
(`congr_fwd`): arguments of the encoded program that are the same at every depth have arguments of the
input that relate to them and are the same at every depth, at which the function of the input has
results that are the same, and so are those of the encoding, which relate to them.

Values of the input are those of the answers of the oracle, which say of assumptions that they hold
only where determination does, so the encodings have the values that relate to them with any answers
consistent with determination (`apply_fwdE`). Back from the encoded program, a function of the input
has a value where its encoding does where bodies have no assumptions (`apply_back`), and otherwise
where the input has total functions, as functions of the types of functions terminate
(`terminates_at`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- The values of the type `t` of the input that relate at the kind `k` are the same in the input
where their encodings are. -/
def SameTy (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty)
    (k : Kind) : Prop :=
  ∀ a a' b b', Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    SameUp O Ps P a a' b b'

/-- `SameUp` at the depth `d`. -/
def SameUpAt (O : Oracle) (Ps P : Program) (d : Int) (a a' b b' : Value) : Prop :=
  ∀ qa, O.ConsistentC qa → same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b'

/-- `SameTy` at the depth `d`. -/
def SameTyAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty)
    (k : Kind) : Prop :=
  ∀ a a' b b', Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    SameUpAt O Ps P d a a' b b'

theorem SameTy.at {t : Ty} {k : Kind} (h : SameTy O Ps P N R E T0 S t k) (d : Int) :
    SameTyAt O Ps P N R E T0 S d t k := fun _ _ _ _ h1 h2 t1 t2 qa hqa => h _ _ _ _ h1 h2 t1 t2 qa hqa d

theorem SameTy.of_at {t : Ty} {k : Kind} (h : ∀ d, SameTyAt O Ps P N R E T0 S d t k) :
    SameTy O Ps P N R E T0 S t k := fun _ _ _ _ h1 h2 t1 t2 qa hqa d => h d _ _ _ _ h1 h2 t1 t2 qa hqa

/-- Sameness in the encoded program reads values up to equivalence. -/
theorem SameUpAt.ev (hO : O.Sound) (hR : O.Respects) {d : Int} {a a' b b' a2 b2 : Value}
    (h : SameUpAt O Ps P d a a' b b') (ha : equiv_value a' a2 = true) (hb : equiv_value b' b2 = true) :
    SameUpAt O Ps P d a a2 b b2 := fun qa hqa => by
  rw [h qa hqa, Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest d ha hb]

/-- `SameUpAt.ev`, at all depths. -/
theorem SameUp.ev (hO : O.Sound) (hR : O.Respects) {a a' b b' a2 b2 : Value}
    (h : SameUp O Ps P a a' b b') (ha : equiv_value a' a2 = true) (hb : equiv_value b' b2 = true) :
    SameUp O Ps P a a2 b b2 := fun qa hqa d => by
  rw [h qa hqa d, Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest d ha hb]

/-- Values of the kinds without functions are the same in the input where their encodings are. -/
theorem fo_sameUp (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A : Id → Bool}
    (hA : S.fo A) {k : Kind} (hk : FK S A k) {a a' b b' : Value}
    (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b') :
    SameUp O Ps P a a' b b' :=
  fo_sameUp_size hB.eqs hB.same hB.sameS hA (sizeOf a + sizeOf b + 1) hk (by omega)
    (by omega) ha hb

/-- Tuples are the same where their components are. -/
theorem tuple_sameTy (hO : O.Sound) (hT : O.Answered) {t : Ty} {ts : List Ty} {k : Kind}
    {ks : List Kind} (h1 : SameTy O Ps P N R E T0 S t k)
    (h2 : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) :
    SameTy O Ps P N R E T0 S (.TupleType (t :: ts)) (.tuple (k :: ks)) := by
  intro a a' b b' ha hb ta tb
  cases ha with
  | tupleCons r1 r2 =>
  cases hb with
  | tupleCons r3 r4 =>
  obtain ⟨v, vs, e1, hv, hvs⟩ := (tuple_cons_iff hO hT).1 ta
  obtain ⟨w, ws, e2, hw, hws⟩ := (tuple_cons_iff hO hT).1 tb
  cases e1
  cases e2
  refine SameUp.nonpos fun qa hqa d hd => ?_
  have c1 := h1 _ _ _ _ r1 r3 hv hw qa hqa d
  have c2 := h2 _ _ _ _ r2 r4 hvs hws qa hqa d
  rw [same_upto_tuple hd, same_upto_tuple hd] at c2
  rw [same_upto_tuple hd, same_upto_tuple hd]
  simp only [all_same_upto_with]
  rw [c1, c2]

/-! ## Applications up to equivalence -/

section Apply
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true) (hR : O.Respects)
  (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
  (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps) {ks : List Kind} {k : Kind}
  {f g' f' : Value} {vs ws' vs' : List Value} (hf : Rel O P N R E T0 S (.fn ks k) f g')
  (hfe : equiv_value g' f' = true)
  (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws'))
  (hve : equiv_values ws' vs' = true) {qa' : Question → Bool}
  (hqa' : O.ConsistentC qa')
include hB hSo hF ht hR hf hfe hv hve hqa'

include h0 hFt in
/-- `apply_fwd_asm`, for a function and arguments equivalent to those that relate: the answers of the
oracle say of assumptions that they hold only where they are determined to, so answers consistent
with determination say so of their encodings. -/
theorem apply_fwdE {n : Int} {x : Value} (h : apply_with O O.answer Ps true n f vs = .Ok x) :
    ∃ m x' x2, Rel O P N R E T0 S k x x' ∧ equiv_value x' x2 = true ∧
      ∀ l, m ≤ l → apply_with O qa' P true l f' vs' = .Ok x2 := by
  obtain ⟨x', m, r, e⟩ := apply_fwd_asm hB hSo hF ht hf hv (qa := O.answer) (qa' := qa')
    (fun ha _ _ _ _ _ _ hp hkp _ _ hE h => hqa'.2 _ _ (Inox.AsmConverse.asm_encoded
      (detEnc_base hB h0 hSo hF hR hFt ha) hp hkp hE (hB.typing.true_detC _ (fun h => h) h))) h
  obtain ⟨x2, e2, h2⟩ := (Inox.QEquiv.apply_rr' hR hqa'.1 (P := P) (gd := true) hfe hve m).ok e
  exact ⟨m, x', x2, r, h2, fun l hl => (Inox.BridgeWith.apply_mono_all hB.sound hl _ _).ok e2⟩

/-- A function of the input has a value where its encoding does, at arguments equivalent to those
that relate: by `apply_back` where bodies have no assumptions, and otherwise where it terminates. -/
theorem apply_backE (hA : S.asms = false ∨ ∃ m x, apply_with O O.answer Ps true m f vs = .Ok x)
    {n : Int} {x2 : Value} (h : apply_with O qa' P true n f' vs' = .Ok x2) :
    ∃ m x, apply_with O O.answer Ps true m f vs = .Ok x := by
  rcases hA with hA | hA
  · obtain ⟨x', e, -⟩ := (Inox.QEquiv.apply_rr' hR hqa'.1 (P := P) (gd := true)
      (Inox.Equivalent.eqv_symm hfe) (Inox.Equivalent.values_symm' hve) n).ok h
    obtain ⟨x, m, ex, -⟩ := apply_back hB hSo hF ⟨ht, hA⟩ hf hv O.answer qa' e
    exact ⟨m, x, ex⟩
  · exact hA

end Apply

/-! ## Functions -/

/-- Two functions have values that are the same at the depth `d`, at the arguments `vs`, or neither
has a value. -/
def SameApp (O : Oracle) (qa : Question → Bool) (Q : Program) (f g : Value) (vs : List Value)
    (d : Int) : Prop :=
  (∀ (n : Int) (x : Value), ¬apply_with O qa Q true n f vs = .Ok x ∧
    ¬apply_with O qa Q true n g vs = .Ok x) ∨
  ∃ (n : Int) (x y : Value), apply_with O qa Q true n f vs = .Ok x ∧
    apply_with O qa Q true n g vs = .Ok y ∧ same_upto_with O qa Q d x y = true

open Classical in
theorem same_upto_closure {qa : Question → Bool} {Q : Program} {d : Int} (hd : 0 < d)
    (ps : List Param) (b : Expr) (tys : List TypeBinding) (vars : List Binding) (g : Value)
    (hg : ∃ qs c e, g = .ClosureV qs c e) :
    same_upto_with O qa Q d (.ClosureV ps b (.Env tys vars)) g =
      decide (∀ vs, qa (.have_types Q (.Env [] []) vs
        (erase_all (O.resolve_all tys (param_types ps)))) = true →
        SameApp O qa Q (.ClosureV ps b (.Env tys vars)) g vs (d - 1)) := by
  obtain ⟨qs, c, e, rfl⟩ := hg
  rw [same_upto_with.eq_def]
  simp only [show ¬ d ≤ 0 by omega, dite_false]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [env_types]
  refine forall_congr' fun vs => ?_
  cases qa (.have_types Q (.Env [] []) vs (erase_all (O.resolve_all tys (param_types ps)))) <;>
    simp [SameApp, and_assoc]

/-- Functions have values that are the same at arguments where they do at equivalent ones. -/
theorem sameApp_ev (hO : O.Sound) (hR : O.Respects) {qa : Question → Bool}
    (hqa : Respecting QEquiv.SQ qa) {Q : Program} {f g : Value} {vs ws : List Value} {d : Int}
    (h : equiv_values vs ws = true) (hs : SameApp O qa Q f g ws d) : SameApp O qa Q f g vs d := by
  have rr := fun (f : Value) n => Inox.QEquiv.apply_rr' hR hqa (P := Q) (gd := true)
    (Inox.Equivalent.eqv_refl f) h n
  have rr' := fun (f : Value) n => Inox.QEquiv.apply_rr' hR hqa (P := Q) (gd := true)
    (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' h) n
  rcases hs with hn | ⟨n, x, y, e1, e2, hs⟩
  · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨x2, e2, -⟩ := (rr f n).ok e
      exact (hn n x2).1 e2
    · obtain ⟨x2, e2, -⟩ := (rr g n).ok e
      exact (hn n x2).2 e2
  · obtain ⟨x1, e1', hx⟩ := (rr' f n).ok e1
    obtain ⟨y1, e2', hy⟩ := (rr' g n).ok e2
    refine .inr ⟨n, x1, y1, e1', e2', ?_⟩
    rw [← Inox.QEquiv.same_upto_ev hR hqa hO.toSoundRest d hx hy]
    exact hs

/-- A tuple has a type of tuples where its components have the types. -/
theorem tupleV_iff (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {vs : List Value}
    {ts : List Ty} :
    O.has_type Q env (.TupleV vs) (.TupleType ts) = true ↔ O.have_types Q env vs ts = true := by
  constructor
  · intro h
    rwa [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  · intro h
    exact hT.has_type_up hO (by simpa only [Oracle.rhsWith, Oracle.answer] using h)

/-- Answers consistent with determination give the answer of the oracle to a question that it
determines. -/
theorem wfc_answer (hT : O.Answered) {qa : Question → Bool} (hqa : O.ConsistentC qa) {q : Question}
    (h : O.WFC q) : qa q = O.answer q :=
  let ⟨β, d⟩ := h
  (hqa.2 q β d).trans (hT.detC q β d).symm

/-- The parts of the typing of a closure at a type of functions. -/
theorem typed_closure (hO : O.Sound) (hT : O.Answered) {ps : List Param} {b : Expr}
    {tys : List TypeBinding} {vars : List Binding} {ts : List Ty} {u : Ty}
    (h : O.has_type Ps (.Env [] []) (.ClosureV ps b (.Env tys vars)) (.FunctionType ts u) = true) :
    erase_all (O.resolve_all tys (param_types ps)) = erase_all ts ∧
      O.function_has_type Ps (.Env [] []) (.ClosureV ps b (.Env tys vars)) ts u = true ∧
      O.congruent Ps (.ClosureV ps b (.Env tys vars)) = true ∧
      O.function_terminates Ps (.Env [] []) (.ClosureV ps b (.Env tys vars)) ts = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.2, h.2.1.2, h.2.1.1⟩
  have e := h.1.1
  simp only [env_types, Inox.Bridge.resolve_all_empty hO] at e
  exact e

/-- A function that terminates, of a program with total functions, has a value at the arguments of
the types of its parameters. -/
theorem terminates_at (hO : O.Sound) (hT : O.Answered)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {vars : List Binding} {f : Value} {ts : List Ty} {vs : List Value}
    (h : O.function_terminates Ps (.Env [] vars) f ts = true)
    (tv : O.has_type Ps (.Env [] vars) (.TupleV vs) (.TupleType ts) = true) :
    ∃ n x, apply_with O O.answer Ps true n f vs = .Ok x := by
  have c := (hT.det hO (q := .function_terminates Ps (.Env [] vars) f ts) h).rhs hT.consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  have av : O.answer (.have_types _ (.Env [] vars) vs ts) = true := (tupleV_iff hO hT).1 tv
  rw [av] at c
  simpa using c

/-- The arguments of the encoded program that relate to a tuple. -/
theorem tuple_of_relE {ks : List Kind} {v : Value} {vs' : List Value}
    (h : RelE O P N R E T0 S (.tuple ks) v (.TupleV vs')) :
    ∃ vs ws', v = .TupleV vs ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧
      equiv_values ws' vs' = true := by
  obtain ⟨w', hr, he⟩ := h
  obtain ⟨vs, ws', rfl, rfl⟩ := rel_tuple_inv hr rfl
  obtain ⟨ys, e, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
  cases e
  exact ⟨vs, ws', rfl, hr, h⟩

/-- The tuple of the encoded program that relates to one of the input. -/
theorem relE_of_tuple {ks : List Kind} {vs : List Value} {v' : Value}
    (h : RelE O P N R E T0 S (.tuple ks) (.TupleV vs) v') :
    ∃ ws' vs', v' = .TupleV vs' ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧
      equiv_values ws' vs' = true := by
  obtain ⟨w', hr, he⟩ := h
  obtain ⟨_, ws', e0, rfl⟩ := rel_tuple_inv hr rfl
  obtain ⟨ys, rfl, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
  exact ⟨ws', ys, rfl, hr, h⟩

/-- What the sameness of functions needs of the function `f` of the program `Q`, for the types `ts` of its parameters
and the type `u` of its values: this is weaker than that `f` is of the type of functions, which a function of a type with
refined parameters may not be without these refinements. -/
structure FnOk (O : Oracle) (Q : Program) (S : Sig) (ts : List Ty) (u : Ty) (f : Value) : Prop where
  params : FnTyping.ParamsAre O (.Env [] []) ts f
  typed : O.function_has_type Q (.Env [] []) f ts u = true
  values : S.asms = false ∨
    Inox.AsmConverse.ftOf Q = .TotalFunctions ∧ O.function_terminates Q (.Env [] []) f ts = true

/-- Functions of a type of functions are as `FnOk` says. -/
theorem fnOk_of_typed (hO : O.Sound) (hT : O.Answered)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ts : List Ty} {u : Ty} {f : Value}
    (h : O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true) : FnOk O Ps S ts u f := by
  cases f with
  | ClosureV ps b e =>
    cases e with
    | Env tys vars =>
    obtain ⟨h1, h2, -, h4⟩ := typed_closure hO hT h
    exact ⟨by simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] using h1, h2,
      hA.imp id fun h => ⟨h, h4⟩⟩
  | _ =>
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    simp at h

/-- Functions of the input are the same at a depth where their encodings are, where they relate at arguments
that relate in both directions and their values are the same at the depth below where those of their
encodings are. -/
theorem fn_sameUpAt (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hR : O.Respects)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    {d : Int} (hd : 0 < d) (hres : SameTyAt O Ps P N R E T0 S (d - 1) u k) {g g' h h' : Value}
    (hg : Rel O P N R E T0 S (.fn ks k) g g') (hh : Rel O P N R E T0 S (.fn ks k) h h')
    (okg : FnOk O Ps S ts u g) (okh : FnOk O Ps S ts u h) : SameUpAt O Ps P d g g' h h' := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
  obtain ⟨qs, c, uys, wars, qs', c', uys', wars', rfl, rfl, -, -⟩ := rel_fn_inv hO hh
  obtain ⟨pg, fg, mg⟩ := okg
  obtain ⟨-, fh, mh⟩ := okh
  simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] at pg
  rw [hets] at pg
  rw [pg] at het
  have al := hargs [] []
  rw [encTy] at al
  -- the values of the functions of the input at typed arguments are typed
  have res : ∀ {f : Value}, O.function_has_type Ps (.Env [] []) f ts u = true → ∀ {vs n x},
      O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x u = true :=
    fun hf _ _ _ tv e => (Inox.Joined.fht_with hO hT hf hT.consistentC e).2 ((tupleV_iff hO hT).1 tv)
  intro qa hqa
  -- the values of both functions at arguments that relate up to equivalence
  have same : ∀ {vs ws' vs'}, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') → equiv_values ws' vs' = true →
      (SameApp O O.answer Ps (.ClosureV ps body (.Env tys vars)) (.ClosureV qs c (.Env uys wars))
        vs (d - 1) ↔
      SameApp O qa P (.ClosureV ps' body' (.Env tys' vars')) (.ClosureV qs' c' (.Env uys' wars'))
        vs' (d - 1)) := by
    intro vs ws' vs' tv hv hve
    have fwd := fun {f f'} (hf : Rel O P N R E T0 S (.fn ks k) f f') {n x}
      (e : apply_with O O.answer Ps true n f vs = .Ok x) =>
      apply_fwdE hB hSo hF ht hR (eqs_of_notBoth hA) hFt hf (Inox.Equivalent.eqv_refl _) hv hve hqa e
    have back := fun {f f'} (hf : Rel O P N R E T0 S (.fn ks k) f f')
      (hA' : S.asms = false ∨ ∃ m x, apply_with O O.answer Ps true m f vs = .Ok x) {n x2}
      (e : apply_with O qa P true n f' vs' = .Ok x2) =>
      apply_backE hB hSo hF ht hR hf (Inox.Equivalent.eqv_refl _) hv hve hqa hA' e
    have hAg := mg.imp id fun h => terminates_at hO hT h.1 h.2 tv
    have hAh := mh.imp id fun h => terminates_at hO hT h.1 h.2 tv
    -- a value of an encoding is one that relates to the value of the function of the input
    have rel : ∀ {f f' : Value} {n : Int} {x2 : Value}, Rel O P N R E T0 S (.fn ks k) f f' →
        (S.asms = false ∨ ∃ m x, apply_with O O.answer Ps true m f vs = .Ok x) →
        apply_with O qa P true n f' vs' = .Ok x2 → ∃ n0 x x',
          apply_with O O.answer Ps true n0 f vs = .Ok x ∧
          Rel O P N R E T0 S k x x' ∧ equiv_value x' x2 = true := by
      intro f f' n x2 hf hA' e
      obtain ⟨n0, x, ex⟩ := back hf hA' e
      obtain ⟨m, x', x3, r, hE, e3⟩ := fwd hf ex
      have e4 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m) _ vs').ok e
      rw [e3 _ (Int.le_max_right ..)] at e4
      cases e4
      exact ⟨n0, x, x', ex, r, hE⟩
    constructor
    · rintro (hn | ⟨n, x, y, e1, e2, hs⟩)
      · refine .inl fun n x2 => ⟨fun e => ?_, fun e => ?_⟩
        · obtain ⟨m, x, ex⟩ := back hg hAg e
          exact (hn m x).1 ex
        · obtain ⟨m, x, ex⟩ := back hh hAh e
          exact (hn m x).2 ex
      · obtain ⟨m1, x', x2, r1, hE1, ex⟩ := fwd hg e1
        obtain ⟨m2, y', y2, r2, hE2, ey⟩ := fwd hh e2
        have su := (hres _ _ _ _ r1 r2 (res fg tv e1) (res fh tv e2)).ev hO hR hE1 hE2
        refine .inr ⟨max m1 m2, x2, y2, ex _ (Int.le_max_left ..), ey _ (Int.le_max_right ..), ?_⟩
        rw [← su qa hqa]
        exact hs
    · rintro (hn | ⟨n, x2, y2, e1, e2, hs⟩)
      · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
        · obtain ⟨m, _, x2, -, -, ex⟩ := fwd hg e
          exact (hn m x2).1 (ex m (Int.le_refl m))
        · obtain ⟨m, _, x2, -, -, ex⟩ := fwd hh e
          exact (hn m x2).2 (ex m (Int.le_refl m))
      · obtain ⟨n1, x, x', ex, r1, hE1⟩ := rel hg hAg e1
        obtain ⟨n2, y, y', ey, r2, hE2⟩ := rel hh hAh e2
        have su := (hres _ _ _ _ r1 r2 (res fg tv ex) (res fh tv ey)).ev hO hR hE1 hE2
        refine .inr ⟨max n1 n2, x, y,
          (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n1 n2) _ vs).ok ex,
          (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right n1 n2) _ vs).ok ey, ?_⟩
        rw [su qa hqa]
        exact hs
  -- the arguments of the encoded program at which both programs compare the functions
  have wP : ∀ vs', qa (.have_types P (.Env [] []) vs' (encTys N ts)) =
      O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts)) := fun vs' => by
    have w := hT.wfc_asked (r := .have_types P (.Env [] []) vs' (encTys N ts))
      (fun qa => by simp only [Oracle.rhsWith]) (al.wf (.TupleV vs'))
    rw [wfc_answer hT hqa w]
    cases e : O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts))
    · cases e' : O.answer (.have_types P (.Env [] []) vs' (encTys N ts))
      · rfl
      · rw [(tupleV_iff hO hT).2 e'] at e
        cases e
    · exact (tupleV_iff hO hT).1 e
  rw [same_upto_closure hd _ _ _ _ _ ⟨_, _, _, rfl⟩, same_upto_closure hd _ _ _ _ _ ⟨_, _, _, rfl⟩,
    pg, het]
  refine Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro H vs' hv
    rw [wP] at hv
    obtain ⟨v, tv, ⟨hr, -⟩, -⟩ := al.back _ hv
    obtain ⟨vs, ws', rfl, hr, hve⟩ := tuple_of_relE hr
    exact (same tv hr hve).1 (H vs ((tupleV_iff hO hT).1 tv))
  · intro H vs hv
    have tv := (tupleV_iff hO hT).2 hv
    obtain ⟨w, v', hvw, hr⟩ := al.fwd _ tv
    obtain ⟨ws, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    have tw : O.has_type Ps (.Env [] []) (.TupleV ws) (.TupleType ts) = true := by
      rw [← has_type_ev hT hvw]; exact tv
    have tv' := al.pair _ _ hr tw
    obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1.1
    exact sameApp_ev hO hR hT.respecting hvs ((same tw hr' hve).2 (H vs' (by rw [wP]; exact tv')))

/-- `fn_sameUpAt` for the functions of a type of functions. -/
theorem fn_sameTyAt (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hR : O.Respects)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ts : List Ty} {u : Ty} {ks : List Kind}
    {k : Kind} (hets : erase_all ts = ts) (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    {d : Int} (hd : 0 < d) (hres : SameTyAt O Ps P N R E T0 S (d - 1) u k) :
    SameTyAt O Ps P N R E T0 S d (.FunctionType ts u) (.fn ks k) := fun _ _ _ _ hg hh tg th =>
  fn_sameUpAt hB hSo hF ht hR hFt hA hets hargs hd hres hg hh (fnOk_of_typed hB.sound hB.typing hA tg)
    (fnOk_of_typed hB.sound hB.typing hA th)

/-- Functions of the input are the same where their encodings are, where they relate at arguments
that relate in both directions and their values are the same where those of their encodings are. -/
theorem fn_sameTy (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hR : O.Respects)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) :
    SameTy O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := fun _ _ _ _ h1 h2 t1 t2 =>
  SameUp.nonpos fun qa hqa d hd =>
    fn_sameTyAt hB hSo hF ht hR hFt hA hets hargs hd (hres.at (d - 1)) _ _ _ _ h1 h2 t1 t2 qa hqa

/-! ## Congruence -/

theorem all_same_length {qa : Question → Bool} {Q : Program} {d : Int} :
    ∀ {vs ws : List Value}, all_same_upto_with O qa Q d vs ws = true → vs.length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [all_same_upto_with] at h
  | _ :: _, _ :: _, h => by
    simp only [all_same_upto_with, Bool.and_eq_true] at h
    simp [all_same_length h.2]

theorem all_same_nonpos {qa : Question → Bool} {Q : Program} {d : Int} (hd : d ≤ 0) :
    ∀ {vs ws : List Value}, vs.length = ws.length → all_same_upto_with O qa Q d vs ws = true
  | [], [], _ => by simp only [all_same_upto_with]
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [all_same_upto_with, same_upto_nonpos hd, all_same_nonpos hd h, Bool.and_self]

open Classical in
/-- The encoding of a function of the input is congruent, where the function relates to it at arguments that
relate in both directions, and its values and arguments are the same where those of the encoding are. Where
bodies may have assumptions, the function has a value at each argument of its type. -/
theorem congr_fwd_of (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hR : O.Respects)
    (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f) (cg : O.congruent Ps f = true)
    (res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x u = true)
    (hA : S.asms = false ∨ ∀ vs, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      ∃ n x, apply_with O O.answer Ps true n f vs = .Ok x) :
    O.DetC QEquiv.SQ (.congruent P f') true := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨g', hg, hE⟩ := hf
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
  have pg : erase_all (O.resolve_all tys (param_types ps)) = ts := by
    simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] using hp
  rw [pg] at het
  have al := hargs [] []
  rw [encTy] at al
  have cS := (hT.det hO (q := .congruent Ps (.ClosureV ps body (.Env tys vars))) cg).rhs hT.consistentC
  refine hT.step fun qa hqa => ?_
  rw [← Inox.QEquiv.rhs_congruent hR hqa.1 hO.toSoundRest hE]
  simp only [Oracle.rhsWith] at cS ⊢
  rw [decide_eq_true_iff] at cS ⊢
  simp only [env_types, pg, het] at cS ⊢
  intro vs' ws'
  -- the arguments of the encoded program at which it compares the encoding
  have wP : ∀ vs', qa (.have_types P (.Env [] []) vs' (encTys N ts)) =
      O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts)) := fun vs' => by
    have w := hT.wfc_asked (r := .have_types P (.Env [] []) vs' (encTys N ts))
      (fun qa => by simp only [Oracle.rhsWith]) (al.wf (.TupleV vs'))
    rw [wfc_answer hT hqa w]
    cases e : O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts))
    · cases e' : O.answer (.have_types P (.Env [] []) vs' (encTys N ts))
      · rfl
      · rw [(tupleV_iff hO hT).2 e'] at e
        cases e
    · exact (tupleV_iff hO hT).1 e
  rw [wP, wP]
  cases h1 : O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts)) <;>
    cases h2 : O.has_type P (.Env [] []) (.TupleV ws') (.TupleType (encTys N ts)) <;>
    simp only [Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_or, Bool.true_and]
  by_cases h3 : ∀ n, all_same_upto_with O qa P n vs' ws' = true
  · simp only [h3, implies_true, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      decide_eq_true_eq]
    -- the arguments of the input that relate to them
    obtain ⟨v, tv, ⟨hr, -⟩, -⟩ := al.back _ h1
    obtain ⟨vs, xs', rfl, hv, hve⟩ := tuple_of_relE hr
    obtain ⟨w, tw, ⟨hr, -⟩, -⟩ := al.back _ h2
    obtain ⟨ws, ys', rfl, hw, hwe⟩ := tuple_of_relE hr
    have sa := (hsa _ _ _ _ hv hw tv tw).ev hO hR ((Inox.Equivalent.eqv_iff _ _).2 ⟨_, rfl, hve⟩)
      ((Inox.Equivalent.eqv_iff _ _).2 ⟨_, rfl, hwe⟩)
    have hsame : ∀ n, all_same_upto_with O O.answer Ps n vs ws = true := by
      have pos : ∀ n, 0 < n → all_same_upto_with O O.answer Ps n vs ws = true := fun n hn => by
        have e := sa qa hqa n
        rw [same_upto_tuple hn, same_upto_tuple hn] at e
        rw [e]
        exact h3 n
      intro n
      by_cases hn : 0 < n
      · exact pos n hn
      · exact all_same_nonpos (by omega) (all_same_length (pos 1 (by omega)))
    have c := cS vs ws
    have av : O.answer (.have_types Ps (.Env [] []) vs ts) = true := (tupleV_iff hO hT).1 tv
    have aw : O.answer (.have_types Ps (.Env [] []) ws ts) = true := (tupleV_iff hO hT).1 tw
    rw [av, aw] at c
    simp only [hsame, implies_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at c
    have fwdV := fun {n x} (e : apply_with O O.answer Ps true n (.ClosureV ps body (.Env tys vars)) vs =
      .Ok x) => apply_fwdE hB hSo hF ht hR h0 hFt hg (Inox.Equivalent.eqv_refl _) hv hve hqa e
    have fwdW := fun {n x} (e : apply_with O O.answer Ps true n (.ClosureV ps body (.Env tys vars)) ws =
      .Ok x) => apply_fwdE hB hSo hF ht hR h0 hFt hg (Inox.Equivalent.eqv_refl _) hw hwe hqa e
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rcases c with hn | ⟨n, x, y, ⟨e1, e2⟩, hs⟩
    · refine .inl fun n x2 => ⟨fun e => ?_, fun e => ?_⟩
      · obtain ⟨m, x, ex⟩ := apply_backE hB hSo hF ht hR hg (Inox.Equivalent.eqv_refl _) hv hve hqa
          (hA.imp id fun h => h _ tv) e
        exact absurd ex (hn m x).1
      · obtain ⟨m, x, ex⟩ := apply_backE hB hSo hF ht hR hg (Inox.Equivalent.eqv_refl _) hw hwe hqa
          (hA.imp id fun h => h _ tw) e
        exact absurd ex (hn m x).2
    · obtain ⟨m1, x', x2, r1, hE1, ex⟩ := fwdV e1
      obtain ⟨m2, y', y2, r2, hE2, ey⟩ := fwdW e2
      have su := (hres _ _ _ _ r1 r2 (res _ _ _ tv e1) (res _ _ _ tw e2)).ev hO hR hE1 hE2
      refine .inr ⟨max m1 m2, x2, y2, ⟨ex _ (Int.le_max_left ..), ey _ (Int.le_max_right ..)⟩,
        fun m => ?_⟩
      rw [← su qa hqa m]
      exact hs m
  · simp [h3]

/-- The encodings of the functions of the input are congruent, where the functions of the input relate
at arguments that relate in both directions, and their values and arguments are the same where those
of their encodings are. -/
theorem congr_fwd (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hR : O.Respects)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) :
    CongrFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := by
  rintro f f' ⟨hf, -⟩ tf
  have hO := hB.sound
  have hT := hB.typing
  have hf0 := hf
  obtain ⟨g', hg, -⟩ := hf0
  obtain ⟨ps, body, tys, vars, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hg
  obtain ⟨pg, fg, cg, mg⟩ := typed_closure hO hT tf
  exact congr_fwd_of hB hSo hF ht hR (eqs_of_notBoth hA) hFt hets hargs hsa hres hf
    (by simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] using pg) cg
    (fun _ _ _ tv e => (Inox.Joined.fht_with hO hT fg hT.consistentC e).2 ((tupleV_iff hO hT).1 tv))
    (hA.imp id fun hft _ tv => terminates_at hO hT hft mg tv)

/-! ## Kinds without functions -/

theorem foKinds_append {A : Id → Bool} : ∀ {xs ys : List Kind},
    foKinds A (xs ++ ys) = (foKinds A xs && foKinds A ys)
  | [], _ => by simp only [List.nil_append, foKinds, Bool.true_and]
  | k :: xs, ys => by simp only [List.cons_append, foKinds, foKinds_append, Bool.and_assoc]

mutual
/-- Whether the kinds that a kind of `FnsTy` holds outside of the types of functions and of sorts at type
arguments, and the kinds of the parameters and results of these functions, have no functions, given the sorts
`A` that have none. The sorts are those of `FnsTy.sort`, which say themselves what they hold, or of `Sig.ParamFo`. -/
def argFo (A : Id → Bool) : Kind → Bool
  | .fn ks k => argFos A ks && argFo A k
  | .tuple ks => argFos A ks
  | .adt _ | .app _ _ => true
  | k => foKind A k
def argFos (A : Id → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => argFo A k && argFos A ks
end

theorem argFos_append {A : Id → Bool} : ∀ {xs ys : List Kind},
    argFos A (xs ++ ys) = (argFos A xs && argFos A ys)
  | [], _ => by simp only [List.nil_append, argFos, Bool.true_and]
  | k :: xs, ys => by simp only [List.cons_append, argFos, argFos_append, Bool.and_assoc]

/-- The kinds of the type parameters of sorts and of the sorts at type arguments that quantifiers may range over have
no functions, given the sorts `A` that have none. -/
def Sig.ParamFo (S : Sig) (A : Id → Bool) : Prop :=
  foKind A S.paramKind = true ∧ ∀ s d, S.sorts s = some d → A s = true

/-- The kinds of pure types have no functions, where those of their sorts and type parameters have none. -/
theorem pureKind_fo {S : Sig} {A : Id → Bool} (h : S.ParamFo A) {R : Id → Expr → Prop} {B : List Id} {t : Ty}
    (ht : Inox.Typing.PureTy S.sorts S.ok R B t) : foKind A (pureKind S.paramKind t) = true := by
  have all : ∀ ts : List Ty, (∀ t ∈ ts, foKind A (pureKind S.paramKind t) = true) →
      foKinds A (pureKinds S.paramKind ts) = true := by
    intro ts ih
    induction ts with
    | nil => rfl
    | cons t ts iht =>
      simp only [pureKinds, foKinds, ih t (.head _), iht fun t h => ih t (.tail _ h), Bool.and_self]
  induction ht with
  | int | bool => rfl
  | prim hp => cases hp <;> rfl
  | tuple _ ih => simp only [pureKind, foKind]; exact all _ ih
  | set _ _ ih => simp only [pureKind, foKind]; exact ih
  | tparam _ => simpa only [pureKind] using h.1
  | adt hs _ _ _ _ => simp only [pureKind, foKind]; exact h.2 _ _ hs
  | refine _ _ _ ih => simp only [pureKind]; exact ih
  | @sigma ps u _ _ _ ih ihu =>
    rw [pureKind_baseTy] at ihu
    have : ∀ ps : List Param, (∀ p ∈ ps, foKind A (pureKind S.paramKind (Inox.Typing.baseTy (Inox.Typing.paramTy p))) = true) →
        foKinds A (pureKindsP S.paramKind ps) = true := by
      intro ps ih
      induction ps with
      | nil => rfl
      | cons p ps iht =>
        obtain ⟨x, t⟩ := p
        have := ih _ (.head _)
        rw [pureKind_baseTy] at this
        simp only [Inox.Typing.paramTy] at this
        simp only [pureKindsP, foKinds, this, iht fun p h => ih p (.tail _ h), Bool.and_self]
    simp only [pureKind, foKind, foKinds_append, this _ ih, foKinds, ihu, Bool.and_self]
  | map _ _ _ _ _ ih ihv => simp only [pureKind, foKind, ih, ihv, Bool.and_self]

/-- The kinds of `InstKind` have no functions, where those of the sorts, of their type parameters and of
`G` have none. -/
theorem inst_fo {S : Sig} {A : Id → Bool} (hp : S.ParamFo A) {G : List (Id × Kind)} {t : Ty} {k : Kind}
    (hG : ∀ a k, G.lookup a = some k → foKind A k = true) (h : S.inst G t k) : foKind A k = true := by
  induction h with
  | pure h => exact pureKind_fo hp h
  | tparam h => exact hG _ _ h
  | tupleNil => rfl
  | tupleCons _ _ ih ihr =>
    simp only [foKind, foKinds] at ihr ⊢
    simp only [ih, ihr, Bool.and_self]
  | app hs _ _ _ ih =>
    simp only [foKind] at ih ⊢
    simp only [hp.2 _ _ hs, ih, Bool.and_self]

/-- The kinds of the types of `ArgTy` have no functions where those of the elements that quantifiers range over, of
the type parameters of sorts and of the sorts have none. -/
theorem argTy_fo {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {A : Id → Bool}
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
    (hp : S.ParamFo A) {t : Ty} {k : Kind} (h : ArgTy S N Te t k) : foKind A k = true := by
  induction h with
  | elem _ hq' hk =>
    rcases hk with ⟨rfl | rfl, _⟩
    · rfl
    · exact hq _ hq'
  | refine _ ih => exact ih
  | pure h _ _ => exact pureKind_fo hp h
  | inst h _ _ _ _ => exact inst_fo hp (by simp) h
  | bag _ _ _ _ => rfl
  | set _ _ _ ih => simp only [foKind]; exact ih
  | map _ _ _ _ _ _ ih ihv => simp only [foKind, ih, ihv, Bool.and_self]
  | tupleNil => rfl
  | tupleCons _ _ ih ihr =>
    simp only [foKind, foKinds] at ihr ⊢
    simp only [ih, ihr, Bool.and_self]

theorem elemsFos_append {F : Nat → Bool} : ∀ {xs ys : List Kind},
    elemsFos F (xs ++ ys) = (elemsFos F xs && elemsFos F ys)
  | [], _ => by simp only [List.nil_append, elemsFos, Bool.true_and]
  | k :: xs, ys => by simp only [List.cons_append, elemsFos, elemsFos_append, Bool.and_assoc]

mutual
/-- The elements of the kinds of pure types are those of the kind of their type parameters. -/
theorem pureKind_elemsFo {F : Nat → Bool} {κ : Kind} (h : elemsFo F κ = true) :
    ∀ t : Ty, elemsFo F (pureKind κ t) = true
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .ADTType _ _ => by
    simp only [pureKind, elemsFo]
  | .TypeParameter _ | .BagType _ | .FunctionType _ _ | .PropType | .PiType _ _ => by
    simpa only [pureKind] using h
  | .RefinementType _ t _ => by simp only [pureKind]; exact pureKind_elemsFo h t
  | .MapType k v => by
    simp only [pureKind, elemsFo, Bool.and_eq_true]; exact ⟨pureKind_elemsFo h k, pureKind_elemsFo h v⟩
  | .SetType t => by simp only [pureKind, elemsFo]; exact pureKind_elemsFo h t
  | .TupleType ts => by simp only [pureKind, elemsFo]; exact pureKinds_elemsFo h ts
  | .SigmaType ps u => by
    simp only [pureKind, elemsFo, elemsFos_append, elemsFos, Bool.and_true, Bool.and_eq_true]
    exact ⟨pureKindsP_elemsFo h ps, pureKind_elemsFo h u⟩
theorem pureKinds_elemsFo {F : Nat → Bool} {κ : Kind} (h : elemsFo F κ = true) :
    ∀ ts : List Ty, elemsFos F (pureKinds κ ts) = true
  | [] => rfl
  | t :: ts => by
    simp only [pureKinds, elemsFos, Bool.and_eq_true]; exact ⟨pureKind_elemsFo h t, pureKinds_elemsFo h ts⟩
theorem pureKindsP_elemsFo {F : Nat → Bool} {κ : Kind} (h : elemsFo F κ = true) :
    ∀ ps : List Param, elemsFos F (pureKindsP κ ps) = true
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [pureKindsP, elemsFos, Bool.and_eq_true]; exact ⟨pureKind_elemsFo h t, pureKindsP_elemsFo h ps⟩
end

/-- The elements in the kinds of `InstKind` are first-order, where those of the type parameters of sorts
and of `G` are. -/
theorem inst_elemsFo {S : Sig} {F : Nat → Bool} (hp : elemsFo F S.paramKind = true)
    {G : List (Id × Kind)} {t : Ty} {k : Kind}
    (hG : ∀ a k, G.lookup a = some k → elemsFo F k = true) (h : S.inst G t k) : elemsFo F k = true := by
  induction h with
  | pure _ => exact pureKind_elemsFo hp _
  | tparam h => exact hG _ _ h
  | tupleNil => rfl
  | tupleCons _ _ ih ihr =>
    simp only [elemsFo, elemsFos, Bool.and_eq_true] at ihr ⊢; exact ⟨ih, ihr⟩
  | app _ _ _ _ ih => simpa only [elemsFo] using ih

/-- The elements in the kinds of the arguments of compared functions are first-order. -/
theorem argTy_elemsFo {S : Sig} {N : Names} {Te : Nat → Ty → Prop}
    (hq : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hp : elemsFo S.foElem S.paramKind = true) {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    elemsFo S.foElem k = true := by
  induction h with
  | elem _ hq' hk =>
    rcases hk with ⟨rfl | rfl, _⟩
    · simpa only [elemsFo] using (hq _ hq').1
    · exact (hq _ hq').2
  | refine _ ih => exact ih
  | pure _ _ _ => exact pureKind_elemsFo hp _
  | inst h _ _ _ _ => exact inst_elemsFo hp (by simp) h
  | bag _ hk _ _ => simpa only [elemsFo] using hk.2
  | set _ _ _ ih => simpa only [elemsFo] using ih
  | map _ _ _ _ _ _ ih ihv => simp only [elemsFo, Bool.and_eq_true]; exact ⟨ih, ihv⟩
  | tupleNil => rfl
  | tupleCons _ _ ih ihr =>
    simp only [elemsFo, elemsFos, Bool.and_eq_true] at ihr ⊢; exact ⟨ih, ihr⟩

/-! ## Types of functions -/

/-- Where functions have the types `G`, bodies don't assume propositions, or the input has total functions. -/
def AsmsFns (S : Sig) (Ps : Program) (G : Ty → Kind → Prop) : Prop :=
  (∃ ts u k, G (.FunctionType ts u) k) → S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions

theorem AsmsFns.mono {S : Sig} {Ps : Program} {G G' : Ty → Kind → Prop} (h : AsmsFns S Ps G)
    (hG : ∀ t k, G' t k → G t k) : AsmsFns S Ps G' :=
  fun ⟨ts, u, k, hg⟩ => h ⟨ts, u, k, hG _ _ hg⟩

/-- The values of the sorts `D` at type arguments and those of their encodings correspond, as `D` tells: as the arguments
of functions do, or in any position; and they are the same where their encodings are. -/
def SortsAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (D : Bool → Id → List Ty → Kind → Prop) : Prop :=
  ∀ b s args k, D b s args k → (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    (b = true → EncAlike O Ps P N R E T0 S (.ADTType s args) k) ∧ ArgAlike O Ps P N R E T0 S (.ADTType s args) k ∧
      SameTy O Ps P N R E T0 S (.ADTType s args) k

/-- The values of a type of `FnsTyAt` without refinements and those of what the encoder makes of it
correspond (`EncAlike`, where `b`, and `ArgAlike`), where the encoded program admits the encodings of the functions of the types that it
holds, and no others, and where those of its sorts do; and the values of the input are the same where their encodings are. The
encodings of the functions of the input are then congruent (`congr_fwd`), where the kinds of the
elements that quantifiers range over and of the type parameters of sorts have no functions. -/
theorem fnTyAt_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    {G : Ty → Kind → Prop} (hA : AsmsFns S Ps G) {A : Id → Bool} (hfo : S.fo A)
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
    (hpk : S.ParamFo A)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f') {D : Bool → Id → List Ty → Kind → Prop}
    (hD : SortsAlike O Ps P N R E T0 S D)
    {b : Bool} {t : Ty} {k : Kind}
    (h : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D b t k)
    (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
      plain (encTy N (O.resolve tys t)))
    (hadm : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D
        (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (ht : erase t = t) (hkf : argFo A k = true) :
    erase (O.resolve tys t) = O.resolve tys t ∧
      (b = true → EncAlike O Ps P N R E T0 S (O.resolve tys t) k) ∧
        ArgAlike O Ps P N R E T0 S (O.resolve tys t) k ∧
          SameTy O Ps P N R E T0 S (O.resolve tys t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  have base : ∀ {b : Bool} {t : Ty} {k : Kind}, ArgTy S N Te t k →
      (b = true → PartsOf (PartsC O Ps P N R T0 S Te) t) → erase t = t → argFo A k = true →
      erase (O.resolve tys t) = O.resolve tys t ∧
        (b = true → EncAlike O Ps P N R E T0 S (O.resolve tys t) k) ∧
          ArgAlike O Ps P N R E T0 S (O.resolve tys t) k ∧
            SameTy O Ps P N R E T0 S (O.resolve tys t) k := by
    intro b t k h ho ht hkf
    have sa : SameTy O Ps P N R E T0 S (O.resolve tys t) k := fun _ _ _ _ ha hb _ _ =>
      fo_sameUp hB.toBaseCore hfo ⟨argTy_fo hq hpk h, argTy_elemsFo hB.quantFo hB.paramFo h⟩ ha hb
    have a := arg_alike hB hSo hC hT h
    have e := argTy_resolve hB.toBaseCore hT h ht
    have e' : erase (O.resolve tys' (encTy N t)) = encTy N (O.resolve tys t) := by
      rw [hT.2.2.1.1, resolve_enc hO, erase_enc, e]
    have p := fun hb => arg_pairC hB hSo hC hT h (ho hb)
    rw [e, e'] at a p
    have c := hK.typed _ (by rw [erase_enc, e]) (hp _ _ (.base h (fun h => by cases h)) ht)
    refine ⟨e, fun hb vars vars' => ⟨fun v' => hTP.wfc (a.wfP vars' v'), ?_, fun v hv => ?_,
      fun v' hv => ?_⟩, fun vars vars' => ⟨fun v' => hTP.wfc (a.wfP vars' v'), fun _ _ hr _ => hr.2,
        fun v hv => ?_, fun v' hv => ?_⟩, sa⟩
    · rintro v v' ⟨⟨w', hr, hE⟩, hc⟩ hv
      rw [← has_type_ev hTP hE]
      rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
      obtain ⟨gt, hc⟩ := admissible_checks hc
      refine p hb gt vars vars' v w' hr hv ?_
      rwa [Inox.Bridge.resolve_empty hO]
    · obtain ⟨v', h1, hr⟩ := a.fwd vars vars' v hv
      exact ⟨v, v', Inox.Equivalent.eqv_refl _, hr.toE, c _ _ h1⟩
    · obtain ⟨v, h1, hr⟩ := a.back vars vars' v' hv
      exact ⟨v, h1, hr.toE, c _ _ hv⟩
    · obtain ⟨v', h1, hr⟩ := a.fwd vars vars' v hv
      exact ⟨v, v', Inox.Equivalent.eqv_refl _, ⟨hr.toE, c _ _ h1⟩, h1⟩
    · obtain ⟨v, h1, hr⟩ := a.back vars vars' v' hv
      exact ⟨v, h1, ⟨hr.toE, c _ _ hv⟩, hv⟩
  induction h with
  | base h ho => exact base h ho ht hkf
  | sort h hb =>
    obtain ⟨c, e, a, sm⟩ := hD _ _ _ _ h
    rw [c]
    exact ⟨ht, fun h => e (hb h), a, sm⟩
  | @fn b ts u ks k hg hc hts hu iht ihu =>
    have ad := hadm _ _ _ _ (.fn hg hc hts hu) hg hc ht
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hkf
    have ht1 := iht (by simp only [erase, ht.1]) (by simp only [argFo]; exact hkf.1)
    have hu1 := ihu ht.2 hkf.2
    rw [hO.resolve] at ht1 ad ⊢
    simp only [erase, Ty.TupleType.injEq] at ht1
    have al := fn_enc_alike hB.toBaseCore hR hK hs ha ht1.1 hu1.1 ht1.2.2.1 (hu1.2.1 rfl)
      (congr_fwd hB hSo hF htot hR hFt (hA ⟨_, _, _, hg⟩) ht1.1 ht1.2.2.1 ht1.2.2.2 hu1.2.2.2) ad
    exact ⟨by simp only [erase, ht1.1, hu1.1], fun _ => al, al.arg hTP,
      fn_sameTy hB hSo hF htot hR hFt (hA ⟨_, _, _, hg⟩) ht1.1 ht1.2.2.1 hu1.2.2.2⟩
  | @tupleCons b t ts k ks hk hr ih ihr =>
    have pl := hp _ _ (.tupleCons hk.arg hr.arg) ht
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hkf
    have h1 := ih ht.1 hkf.1
    have h2 := ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hkf.2)
    have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
      rw [hO.resolve]
    rw [e] at h2 pl ⊢
    simp only [erase, Ty.TupleType.injEq] at h2
    rw [hO.resolve_all] at pl ⊢
    have ee : erase (.TupleType (O.resolve tys t :: O.resolve_all tys ts)) =
        .TupleType (O.resolve tys t :: O.resolve_all tys ts) := by
      simp only [erase, erase_all, h1.1, h2.1]
    exact ⟨ee, fun hb => tuple_enc_alike hB.toBaseCore hK ee pl (h1.2.1 hb) (h2.2.1 hb),
      tuple_arg_alike hB.toBaseCore hK ee pl h1.2.2.1 h2.2.2.1, tuple_sameTy hO hTP h1.2.2.2 h2.2.2.2⟩

/-- `fnTyAt_alike` for the types of parameters and of results. -/
theorem fnTy_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    {G : Ty → Kind → Prop} (hA : AsmsFns S Ps G) {A : Id → Bool} (hfo : S.fo A)
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
    (hpk : S.ParamFo A)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f') {D : Bool → Id → List Ty → Kind → Prop}
    (hD : SortsAlike O Ps P N R E T0 S D)
    {t : Ty} {k : Kind}
    (h : FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D t k)
    (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
      plain (encTy N (O.resolve tys t)))
    (hadm : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D
        (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (ht : erase t = t) (hkf : argFo A k = true) :
    erase (O.resolve tys t) = O.resolve tys t ∧
      EncAlike O Ps P N R E T0 S (O.resolve tys t) k ∧
        SameTy O Ps P N R E T0 S (O.resolve tys t) k := by
  obtain ⟨h1, h2, -, h4⟩ := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD h hp hadm ht hkf
  exact ⟨h1, h2 rfl, h4⟩

end

end Inox.Encoded
