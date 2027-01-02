/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApplyBack
public import Inox.FnTypedBack
public import Inox.SameAlike
public import Inox.ConstFns
public import Inox.AsmApply
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Functions of the input are of a type of functions where their encodings are

`fn_back`: a function of the input that relates to one of the encoded program that type checks at what
the encoder makes of a type of functions is of the type, for any types of parameters and results. The
typing of the arguments is determined in the input (`ArgsDet`): a function that the input may or may not
have at the type, by different answers that agree with determination, relates to none that the encoded
program has. The results of the function are typed where those of its encoding are (`Back`), and
it is congruent (`congr_back`), as arguments that are the same in the input have encodings that are
the same, and so do the results. That asks whether values are the same with any answers that agree with
determination, which typed values don't depend on (`SameAns`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Whether values of the type `t` of the input that relate at the kind `k` are the same at the depth `d`
doesn't depend on the answers, where they agree with determination. -/
def SameAnsAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty) (k : Kind) : Prop :=
  ∀ a a' b b', Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    ∀ qa, O.ConsistentC qa → same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a b

/-- `SameAnsAt` at all depths. -/
def SameAns (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop :=
  ∀ d, SameAnsAt O Ps P N R E T0 S d t k

/-- The typing of values at the type `t` of the program `Q` is determined. -/
def TypeDet (O : Oracle) (Q : Program) (t : Ty) : Prop := ∀ v, O.WFC (.has_type Q (.Env [] []) v t)

/-- The values of the elements are the same where `E` says they are, whatever the answers. -/
def ElemsSame (O : Oracle) (Ps : Program) (S : Sig) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) : Prop :=
  ∀ qa i, S.foElem i = true → ∀ a b, Dom (R i) a → Dom (R i) b → ∀ d, 0 < d → same_upto_with O qa Ps d a b = E i a b

/-- Values of the kinds without functions. -/
theorem fo_sameAns (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hel : ElemsSame O Ps S R E)
    {A : Id → Bool} (hA : S.fo A) {t : Ty} {k : Kind} (hk : FK S A k) :
    SameAns O Ps P N R E T0 S t k := by
  intro d a a' b b' ha hb _ _ qa _
  by_cases hd : 0 < d
  · have key := fun qa => fo_same_size (P := P) (N := N) (T0 := T0) (qa := qa) hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA (hel qa)
      (sizeOf a + sizeOf b + 1) hk (a := a) (b := b) (by omega) (by omega) ⟨_, ha⟩ ⟨_, hb⟩ d hd
    rw [key, key]
  · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

/-- Tuples. -/
theorem tuple_sameAns (hO : O.Sound) (hT : O.Answered) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    (h : SameAns O Ps P N R E T0 S t k) (hr : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) :
    SameAns O Ps P N R E T0 S (.TupleType (t :: ts)) (.tuple (k :: ks)) := by
  intro d a a' b b' ha hb ta tb qa hqa
  by_cases hd : 0 < d
  · cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 ta
    cases e
    obtain ⟨_, _, e, u1, u2⟩ := (tuple_cons_iff hO hT).1 tb
    cases e
    have e2 := hr d _ _ _ _ a2 c2 t2 u2 qa hqa
    rw [same_upto_tuple hd, same_upto_tuple hd] at e2 ⊢
    simp only [all_same_upto_with]
    rw [h d _ _ _ _ a1 c1 t1 u1 qa hqa, e2]
  · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true) (hR : O.Respects)
  (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
  (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
include hB hSo hF ht hR h0 hFt

/-- A function of the input that relates to one of the encoded program has the same values with any answers
that agree with determination, at arguments that have encodings, where it terminates or bodies have no
assumptions. -/
theorem value_answers {ts : List Ty} {ks : List Kind} {k : Kind}
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') {vs : List Value}
    (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 Ps true n f vs = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 Ps true l f vs = .Ok x := by
  have hO := hB.sound
  have hT := hB.typing
  suffices h : ∃ m y, apply_with O qa2 Ps true m f vs = .Ok y by
    obtain ⟨m, y, ey⟩ := h
    have e1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m) _ vs).ok (h1.apply_hopeful e)
    have e2 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right n m) _ vs).ok (h2.apply_hopeful ey)
    rw [e1] at e2
    cases e2
    exact ⟨m, fun l hl => (Inox.BridgeWith.apply_mono_all hO hl _ vs).ok ey⟩
  rcases hA with hA | ⟨hft, hterm⟩
  · obtain ⟨w, v', hvw, hr⟩ := (hargs [] []).fwd _ tv
    obtain ⟨ws, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    obtain ⟨ws', vs', rfl, hr', -⟩ := relE_of_tuple hr.1.1
    obtain ⟨x1, e1, -⟩ := (Inox.QEquiv.apply_rr' hR h1.1 (P := Ps) (gd := true)
      (Inox.Equivalent.eqv_refl f) hvs n).ok e
    obtain ⟨x', m, -, e2⟩ := apply_fwd_asm hB hSo hF ht hf hr' (qa := qa1) (qa' := O.answer)
      (fun ha => by rw [hA] at ha; cases ha) e1
    obtain ⟨y, m', ey, -⟩ := apply_back hB hSo hF ⟨ht, hA⟩ hf hr' qa2 O.answer e2
    obtain ⟨y1, e3, -⟩ := (Inox.QEquiv.apply_rr' hR h2.1 (P := Ps) (gd := true)
      (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' hvs) m').ok ey
    exact ⟨m', y1, e3⟩
  · have c := (hT.det hO (q := .function_terminates Ps (.Env [] []) f ts) hterm).rhs h2
    have av := h2.2 _ _ (hT.det_have_types hO ((tupleV_iff hO hT).1 tv))
    obtain ⟨_, _, _, _, _, ft⟩ := Ps
    simp only [Inox.AsmConverse.ftOf] at hft
    subst hft
    simp only [Oracle.rhsWith, decide_eq_true_eq] at c
    have c := c vs
    rw [av] at c
    simpa using c

/-- The values of functions of the input at arguments that have encodings are equivalent to ones that have
encodings. -/
theorem value_results {ts : List Ty} {ks : List Kind} {k : Kind}
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) {vs : List Value}
    (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true) {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') {qa : Question → Bool} (h1 : O.ConsistentC qa) {n : Int} {x : Value}
    (e : apply_with O qa Ps true n f vs = .Ok x) :
    ∃ y x', equiv_value x y = true ∧ Rel O P N R E T0 S k y x' := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨w, v', hvw, hr⟩ := (hargs [] []).fwd _ tv
  obtain ⟨ws, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
  obtain ⟨ws', vs', rfl, hr', -⟩ := relE_of_tuple hr.1.1
  obtain ⟨y, e1, hy⟩ := (Inox.QEquiv.apply_rr' hR hT.hopeful_consistentC.1 (P := Ps) (gd := true)
    (Inox.Equivalent.eqv_refl f) hvs n).ok (h1.apply_hopeful e)
  obtain ⟨m, x', -, hx⟩ := (applyBack_base hB h0 hSo hF hR hFt ht hf).hope _ _ hr' _ _ e1
  exact ⟨y, x', hy, hx⟩

omit hSo hF ht hR h0 hFt in
/-- Any answers that agree with determination say of the types of arguments what the oracle does, where the
typing of these is determined. -/
theorem have_types_det {ts : List Ty} (hdet : TypeDet O Ps (.TupleType ts)) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) (vs : List Value) :
    qa (.have_types Ps (.Env [] []) vs ts) = O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) := by
  have hO := hB.sound
  have hT := hB.typing
  have w := hT.wfc_asked (r := .have_types Ps (.Env [] []) vs ts)
    (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs))
  rw [wfc_answer hT hqa w]
  exact Bool.eq_iff_iff.2 (tupleV_iff hO hT).symm

/-- Functions, whose values are the same with any answers at the depth below. -/
theorem fn_sameAnsOk {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    {d : Int} (hd : 0 < d) (hres : SameAnsAt O Ps P N R E T0 S (d - 1) u k) {g g' h h' : Value}
    (hg : Rel O P N R E T0 S (.fn ks k) g g') (hh : Rel O P N R E T0 S (.fn ks k) h h')
    (okg : FnOk O Ps S ts u g) (okh : FnOk O Ps S ts u h) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    same_upto_with O qa Ps d g h = same_upto_with O O.answer Ps d g h := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨ps, body, tys, vars, _, _, _, _, rfl, rfl, -, -⟩ := rel_fn_inv hO hg
  obtain ⟨qs, c, uys, wars, _, _, _, _, rfl, rfl, -, -⟩ := rel_fn_inv hO hh
  obtain ⟨pg, fg, mg⟩ := okg
  obtain ⟨-, fh, mh⟩ := okh
  simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] at pg
  rw [hets] at pg
  -- the values of both functions
  have same : ∀ {qa1 qa2 : Question → Bool}, O.ConsistentC qa1 → O.ConsistentC qa2 → ∀ {vs},
      O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      SameApp O qa1 Ps (.ClosureV ps body (.Env tys vars)) (.ClosureV qs c (.Env uys wars)) vs (d - 1) →
      SameApp O qa2 Ps (.ClosureV ps body (.Env tys vars)) (.ClosureV qs c (.Env uys wars)) vs (d - 1) := by
    intro qa1 qa2 h1 h2 vs tv hs
    have val := fun {f f'} (hf : Rel O P N R E T0 S (.fn ks k) f f')
      (ht' : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
        O.function_terminates Ps (.Env [] []) f ts = true) {q1 q2 : Question → Bool}
      (c1 : O.ConsistentC q1) (c2 : O.ConsistentC q2) {n x} (e : apply_with O q1 Ps true n f vs = .Ok x) =>
      value_answers hB hSo hF ht hR h0 hFt hargs hf tv ht' c1 c2 e
    have res := fun {f} (ff : O.function_has_type Ps (.Env [] []) f ts u = true) {n x}
      (e : apply_with O qa1 Ps true n f vs = .Ok x) =>
      (Inox.Joined.fht_with hO hT ff h1 e).2 ((tupleV_iff hO hT).1 tv)
    rcases hs with hn | ⟨n, x, y, e1, e2, hs⟩
    · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
      · obtain ⟨m, e⟩ := val hg mg h2 h1 e
        exact (hn m x).1 (e m (Int.le_refl m))
      · obtain ⟨m, e⟩ := val hh mh h2 h1 e
        exact (hn m x).2 (e m (Int.le_refl m))
    · obtain ⟨m1, f1⟩ := val hg mg h1 h2 e1
      obtain ⟨m2, f2⟩ := val hh mh h1 h2 e2
      refine .inr ⟨max m1 m2, x, y, f1 _ (Int.le_max_left ..), f2 _ (Int.le_max_right ..), ?_⟩
      obtain ⟨x1, x', hx, rx⟩ := value_results hB hSo hF ht hR h0 hFt hargs tv hg h1 e1
      obtain ⟨y1, y', hy, ry⟩ := value_results hB hSo hF ht hR h0 hFt hargs tv hh h1 e2
      have tx := res fg e1
      have ty := res fh e2
      rw [has_type_ev hT hx] at tx
      rw [has_type_ev hT hy] at ty
      rw [Inox.QEquiv.same_upto_ev hR h1.1 hO.toSoundRest _ hx hy, hres _ _ _ _ rx ry tx ty qa1 h1] at hs
      rw [Inox.QEquiv.same_upto_ev hR h2.1 hO.toSoundRest _ hx hy, hres _ _ _ _ rx ry tx ty qa2 h2]
      exact hs
  rw [same_upto_closure hd _ _ _ _ _ ⟨_, _, _, rfl⟩, same_upto_closure hd _ _ _ _ _ ⟨_, _, _, rfl⟩, pg]
  refine Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro H vs hv
    rw [have_types_det hB hdet hT.consistentC] at hv
    exact same hqa hT.consistentC hv (H vs (by rw [have_types_det hB hdet hqa]; exact hv))
  · intro H vs hv
    rw [have_types_det hB hdet hqa] at hv
    exact same hT.consistentC hqa hv (H vs (by rw [have_types_det hB hdet hT.consistentC]; exact hv))

/-- `fn_sameAnsOk` for the functions of a type of functions. -/
theorem fn_sameAnsAt {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {d : Int} (hd : 0 < d)
    (hres : SameAnsAt O Ps P N R E T0 S (d - 1) u k) :
    SameAnsAt O Ps P N R E T0 S d (.FunctionType ts u) (.fn ks k) := fun _ _ _ _ hg hh tg th _ hqa =>
  fn_sameAnsOk hB hSo hF ht hR h0 hFt hets hargs hdet hd hres hg hh (fnOk_of_typed hB.sound hB.typing hA tg)
    (fnOk_of_typed hB.sound hB.typing hA th) hqa

/-- Functions, at all depths. -/
theorem fn_sameAns {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hres : SameAns O Ps P N R E T0 S u k) :
    SameAns O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := fun d => by
  by_cases hd : 0 < d
  · exact fn_sameAnsAt hB hSo hF ht hR h0 hFt hets hargs hdet hA hd (hres (d - 1))
  · intro _ _ _ _ _ _ _ _ _ _
    rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

open Classical in
/-- A function of the input is congruent, where it has the types of parameters and its values are typed, for arguments
and results that are the same in the input where their encodings are, and where its encoding has no values or the same
ones at encodings of arguments that are the same in the input (`hcg`). -/
theorem congr_back_of {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (_hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true)
    (hcg : ∀ g', Rel O P N R E T0 S (.fn ks k) f g' → equiv_value f' g' = true → ∀ xs ys vs' ws', Rel O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ys) (.TupleV ws') →
      O.has_type Ps (.Env [] []) (.TupleV xs) (.TupleType ts) = true →
      O.has_type Ps (.Env [] []) (.TupleV ys) (.TupleType ts) = true →
      O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts)) = true →
      O.has_type P (.Env [] []) (.TupleV ws') (.TupleType (encTys N ts)) = true →
      (∀ n, 0 < n → same_upto_with O O.answer Ps n (.TupleV xs) (.TupleV ys) = true) →
      ∃ zs', Rel O P N R E T0 S (.tuple ks) (.TupleV ys) (.TupleV zs') ∧
        ((∀ n x, ¬ apply_with O O.answer P true n g' vs' = .Ok x ∧ ¬ apply_with O O.answer P true n g' zs' = .Ok x) ∨
          ∃ n x2 y2, (apply_with O O.answer P true n g' vs' = .Ok x2 ∧ apply_with O O.answer P true n g' zs' = .Ok y2) ∧
            ∀ x1 x' y1 y', Rel O P N R E T0 S k x1 x' → Rel O P N R E T0 S k y1 y' → equiv_value x' x2 = true →
              equiv_value y' y2 = true → O.has_type Ps (.Env [] []) x1 u = true →
              O.has_type Ps (.Env [] []) y1 u = true → ∀ d, same_upto_with O O.answer P d x2 y2 = true)) :
    O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨g', hg, hE⟩ := hf
  have hcg := hcg g' hg (Inox.Equivalent.eqv_symm hE)
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
  have pg : erase_all (O.resolve_all tys (param_types ps)) = ts := by
    simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] using hp
  rw [pg] at het
  have al := hargs [] []
  rw [encTy] at al
  refine hT.detC (.congruent Ps (.ClosureV ps body (.Env tys vars))) _ (hT.step fun qa hqa => ?_)
  simp only [Oracle.rhsWith]
  rw [decide_eq_true_iff]
  simp only [env_types, pg]
  intro vs ws
  rw [have_types_det hB hdet hqa, have_types_det hB hdet hqa]
  cases h1 : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) <;>
    cases h2 : O.has_type Ps (.Env [] []) (.TupleV ws) (.TupleType ts) <;>
    simp only [Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_or, Bool.true_and]
  by_cases h3 : ∀ n, all_same_upto_with O qa Ps n vs ws = true
  · simp only [h3, implies_true, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      decide_eq_true_eq]
    -- the arguments of the encoded program that relate to them
    have enc : ∀ {vs}, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true → ∃ xs vs',
        equiv_values vs xs = true ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') ∧
        O.has_type P (.Env [] []) (.TupleV vs') (.TupleType (encTys N ts)) = true := by
      intro vs tv
      obtain ⟨w, v', hvw, hr⟩ := al.fwd _ tv
      obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
      have tw : O.has_type Ps (.Env [] []) (.TupleV xs) (.TupleType ts) = true := by
        rw [← has_type_ev hT hvw]; exact tv
      have tv' := al.pair _ _ hr tw
      obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1.1
      refine ⟨xs, ws', hvs, hr', ?_⟩
      rw [has_type_ev hT (Inox.Equivalent.ev_tuple hve)]; exact tv'
    obtain ⟨xs, vs', hvx, rv, tv'⟩ := enc h1
    obtain ⟨ys, ws', hwy, rw', tw'⟩ := enc h2
    have ev := Inox.Equivalent.ev_tuple hvx
    have ew := Inox.Equivalent.ev_tuple hwy
    have tx := h1
    have ty := h2
    rw [has_type_ev hT ev] at tx
    rw [has_type_ev hT ew] at ty
    have hsame : ∀ n, 0 < n → same_upto_with O O.answer Ps n (.TupleV xs) (.TupleV ys) = true := fun n hn => by
      rw [← hsq n _ _ _ _ rv rw' tx ty qa hqa, ← Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest n ev ew,
        same_upto_tuple hn]
      exact h3 n
    obtain ⟨zs', rz, c⟩ := hcg _ _ _ _ rv rw' tx ty tv' tw' hsame
    -- a value of the function of the input is that with the answers of the oracle, and has an encoding
    have val := fun {vs} (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true)
      {q1 q2 : Question → Bool} (c1 : O.ConsistentC q1) (c2 : O.ConsistentC q2) {n x}
      (e : apply_with O q1 Ps true n (.ClosureV ps body (.Env tys vars)) vs = .Ok x) =>
      value_answers hB hSo hF ht hR h0 hFt hargs hg tv hA c1 c2 e
    have fwd := fun {vs xs vs'} (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true)
      (hvx : equiv_values vs xs = true) (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs')) {n x}
      (e : apply_with O qa Ps true n (.ClosureV ps body (.Env tys vars)) vs = .Ok x) =>
      show ∃ y x' x2 m, equiv_value x y = true ∧ Rel O P N R E T0 S k y x' ∧ equiv_value x' x2 = true ∧
          O.has_type Ps (.Env [] []) y u = true ∧
          ∀ l, m ≤ l → apply_with O O.answer P true l (.ClosureV ps' body' (.Env tys' vars')) vs' = .Ok x2 by
        obtain ⟨m, e1⟩ := val tv hqa hT.consistentC e
        have e1 := e1 m (Int.le_refl m)
        obtain ⟨y, e2, hy⟩ := (Inox.QEquiv.apply_rr' hR hT.respecting (P := Ps) (gd := true)
          (Inox.Equivalent.eqv_refl _) hvx m).ok e1
        obtain ⟨m2, x', x2, hr, hq, e3⟩ := apply_fwdE hB hSo hF ht hR h0 hFt hg (Inox.Equivalent.eqv_refl _) hv
          (Inox.Equivalent.values_refl' _) hT.consistentC e2
        have ty := (Inox.Joined.fht_with hO hT hty hT.consistentC e1).2 ((tupleV_iff hO hT).1 tv)
        rw [has_type_ev hT hy] at ty
        exact ⟨y, x', x2, m2, hy, hr, hq, ty, e3⟩
    have back := fun {vs xs vs'} (tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true)
      (hvx : equiv_values vs xs = true) (hv : Rel O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs')) {n x}
      (e : apply_with O O.answer P true n (.ClosureV ps' body' (.Env tys' vars')) vs' = .Ok x) =>
      show ∃ m y, apply_with O qa Ps true m (.ClosureV ps body (.Env tys vars)) vs = .Ok y by
        have tx := tv
        rw [has_type_ev hT (Inox.Equivalent.ev_tuple hvx)] at tx
        obtain ⟨m, y, e1⟩ := apply_backE hB hSo hF ht hR hg (Inox.Equivalent.eqv_refl _) hv
          (Inox.Equivalent.values_refl' _) hT.consistentC
          (hA.imp id fun h => terminates_at hO hT h.1 h.2 tx) e
        obtain ⟨y1, e2, -⟩ := (Inox.QEquiv.apply_rr' hR hT.respecting (P := Ps) (gd := true)
          (Inox.Equivalent.eqv_refl _) (Inox.Equivalent.values_symm' hvx) m).ok e1
        obtain ⟨m1, e3⟩ := val tv hT.consistentC hqa e2
        exact ⟨m1, y1, e3 m1 (Int.le_refl _)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    rcases c with hn | ⟨n, x2, y2, ⟨e1, e2⟩, hs⟩
    · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
      · obtain ⟨_, _, _, m, -, -, -, -, e⟩ := fwd h1 hvx rv e
        exact (hn m _).1 (e m (Int.le_refl m))
      · obtain ⟨_, _, _, m, -, -, -, -, e⟩ := fwd h2 hwy rz e
        exact (hn m _).2 (e m (Int.le_refl m))
    · obtain ⟨m1, x, ex⟩ := back h1 hvx rv e1
      obtain ⟨m2, y, ey⟩ := back h2 hwy rz e2
      obtain ⟨x1, x', x3, l1, qx, rx, qx', tx1, fx⟩ := fwd h1 hvx rv ex
      obtain ⟨y1, y', y3, l2, qy, ry, qy', ty1, fy⟩ := fwd h2 hwy rz ey
      refine .inr ⟨max m1 m2, x, y, ⟨(Inox.BridgeWith.apply_mono_all hO (Int.le_max_left m1 m2) _ vs).ok ex,
        (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right m1 m2) _ ws).ok ey⟩, fun d => ?_⟩
      have f1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n l1) _ vs').ok e1
      have f2 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n l2) _ zs').ok e2
      rw [fx _ (Int.le_max_right ..)] at f1
      rw [fy _ (Int.le_max_right ..)] at f2
      cases f1
      cases f2
      rw [Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest d qx qy, hrq d _ _ _ _ rx ry tx1 ty1 qa hqa,
        (hres _ _ _ _ rx ry tx1 ty1).ev hO hR qx' qy' O.answer hT.consistentC d]
      exact hs _ _ _ _ rx ry qx' qy' tx1 ty1 d
  · simp [h3]

open Classical in
/-- **A function of the input is congruent where its encoding is**, where it has the types of parameters
and its values are typed, for arguments and results that are the same in the input where their
encodings are. -/
theorem congr_back {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true) (cg : O.congruent P f' = true) :
    O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  refine congr_back_of hB hSo hF ht hR h0 hFt hets hargs hdet hsa hsq hres hrq hf hp hA hty
    fun g' hg hE xs ys vs' ws' rv rw' tx ty tv' tw' hsame => ⟨ws', rw', ?_⟩
  have cP := (hT.det hO (q := .congruent P f') cg).rhs hT.consistentC
  rw [Inox.QEquiv.rhs_congruent hR hT.respecting hO.toSoundRest hE] at cP
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
  have pg : erase_all (O.resolve_all tys (param_types ps)) = ts := by
    simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] using hp
  rw [pg] at het
  simp only [Oracle.rhsWith] at cP
  rw [decide_eq_true_iff] at cP
  simp only [env_types, het] at cP
  have hsame : ∀ n, all_same_upto_with O O.answer P n vs' ws' = true := by
    have pos : ∀ n, 0 < n → all_same_upto_with O O.answer P n vs' ws' = true := fun n hn => by
      have e := hsa _ _ _ _ rv rw' tx ty O.answer hT.consistentC n
      rw [hsame n hn, same_upto_tuple hn] at e
      exact e.symm
    intro n
    by_cases hn : 0 < n
    · exact pos n hn
    · exact all_same_nonpos (by omega) (all_same_length (pos 1 (by omega)))
  have c := cP vs' ws'
  have av : O.answer (.have_types P (.Env [] []) vs' (encTys N ts)) = true := (tupleV_iff hO hT).1 tv'
  have aw : O.answer (.have_types P (.Env [] []) ws' (encTys N ts)) = true := (tupleV_iff hO hT).1 tw'
  rw [av, aw] at c
  simp only [hsame, implies_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at c
  rcases c with hn | ⟨n, x2, y2, ⟨e1, e2⟩, hs⟩
  · exact .inl hn
  · exact .inr ⟨n, x2, y2, ⟨e1, e2⟩, fun _ _ _ _ _ _ _ _ _ _ d => hs d⟩

omit hB hSo hF ht hR h0 hFt in
/-- A closure that checks at a type of functions has the types of its parameters. -/
theorem closure_params (hO : O.Sound) {L : List LambdaEntry} {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps L (.FunctionType ts u) f = true) : FnTyping.ParamsAre O (.Env [] []) ts f := by
  obtain ⟨g', hg, -⟩ := hf
  obtain ⟨ps, body, tys, vars, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hg
  have := (closure_checks hO hc).1
  simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] using this

/-- **A function of the input is of a type of functions where its encoding is of what the encoder makes of
it**, but for being admitted: the function checks at the type in the input, which admits what checks, the
typing of its arguments is determined, and its results are typed where their encodings are. -/
theorem fn_back {plain : Ty → Prop} (hK : Keeps O Ps plain)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    (hs : FnTyping.SameFns Ps P) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (he : erase (.FunctionType ts u) = .FunctionType ts u) (hpl : plain (.TupleType ts))
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hub : ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) u r = true →
      O.has_type P (.Env [] []) r' (encTy N u) = true → O.has_type Ps (.Env [] []) r u = true)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (.FunctionType ts u) f = true)
    (h1 : O.function_has_type P (.Env [] []) f' (encTys N ts) (encTy N u) = true)
    (h2 : O.function_terminates P (.Env [] []) f' (encTys N ts) = true) (cg : O.congruent P f' = true) :
    O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true := by
  have hO := hB.sound
  have hT := hB.typing
  simp only [erase, Ty.FunctionType.injEq] at he
  obtain ⟨hets, heu⟩ := he
  have hetu : erase (.TupleType ts) = .TupleType ts := by simp only [erase, hets]
  have r0 := Inox.Bridge.resolve_empty hO
  have ra0 := Inox.Bridge.resolve_all_empty hO
  have cl := closure_params hO hf hc
  -- the arguments and the values that relate up to equivalence and check
  let RA := fun vs vs' => (∃ xs, equiv_values vs xs = true ∧
    RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs')) ∧
    admissible O Ps (O.lambdas Ps) (.TupleType ts) (.TupleV vs) = true
  let RR := fun r r' => (∃ y, equiv_value r y = true ∧ RelE O P N R E T0 S k y r') ∧
    admissible O Ps (O.lambdas Ps) u r = true
  have args : FnTyping.FwdAlike O Ps P RA (.Env [] []) (.Env [] []) ts (encTys N ts) := by
    refine ⟨fun vs => hT.wfc_asked (q := .has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts))
      (fun qa => by simp only [Oracle.rhsWith]) (hdet _), fun vs hv => ?_⟩
    have tv := (tupleV_iff hO hT).2 hv
    have al := hargs [] []
    rw [encTy] at al
    obtain ⟨w, v', hvw, hr⟩ := al.fwd _ tv
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    have tw : O.has_type Ps (.Env [] []) (.TupleV xs) (.TupleType ts) = true := by
      rw [← has_type_ev hT hvw]; exact tv
    have tv' := al.pair _ _ hr tw
    obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1.1
    exact ⟨vs', (tupleV_iff hO hT).1 tv', ⟨xs, hvs, hr.1.1⟩, hK.typed _ hetu hpl _ _ tv⟩
  have res : FnTyping.PairBack O Ps P RR (.Env [] []) (.Env [] []) u (encTy N u) := by
    rintro r r' ⟨⟨y, hy, hr⟩, ha⟩ hv
    rw [has_type_ev hT hy]
    rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
    exact hub y r' hr ha hv
  have hb0 := applyBack_ev hT hR (fun _ _ _ _ h => applyBack_base hB h0 hSo hF hR hFt ht h) hf
  have hb : FnTyping.ApplyBack O Ps P RA RR f f' := by
    refine ⟨fun vs vs' hv n r e => ?_, fun vs vs' hv n r' e => ?_⟩
    · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
      obtain ⟨y, e1, hy⟩ := (Inox.QEquiv.apply_rr' hR hT.hopeful_consistentC.1 (P := Ps) (gd := true)
        (Inox.Equivalent.eqv_refl f) hvs n).ok e
      obtain ⟨m, r', e2, hr⟩ := hb0.hope _ _ hr n y e1
      exact ⟨m, r', e2, ⟨y, hy, hr⟩, hK.apply _ _ _ _ hc ha _ hT.hopeful_consistentC _ _ e⟩
    · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
      obtain ⟨m, r, e1⟩ := hb0.doubt _ _ hr n r' e
      obtain ⟨y, e2, -⟩ := (Inox.QEquiv.apply_rr' hR hT.doubtful_consistentC.1 (P := Ps) (gd := true)
        (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' hvs) m).ok e1
      exact ⟨m, y, e2⟩
  have hE : FnTyping.FnTysBack O Ps P RA RR (.Env [] []) (.Env [] []) ts (encTys N ts) u (encTy N u) := by
    refine ⟨?_, ?_, args, res⟩
    · simpa only [env_types, env_vars, ra0, erase_all_enc, hets] using args
    · simpa only [env_types, env_vars, r0, erase_enc, heu] using res
  have t1 : O.function_has_type Ps (.Env [] []) f ts u = true :=
    hT.detC _ _ (FnTyping.function_typed_back hO hT hE hb h1)
  have t2 : O.function_terminates Ps (.Env [] []) f ts = true :=
    hT.detC _ _ (FnTyping.function_total_back hO hT hs args hb h2)
  refine FnTyping.fn_typed_back hO hT hs hE hb cl ?_ h1 h2
    (congr_back hB hSo hF ht hR h0 hFt hets hargs hdet hsa hsq hres hrq hf cl (hA.imp id fun h => ⟨h, t2⟩) t1 cg)
  rw [env_types, r0]
  obtain ⟨_, hr0, -⟩ := hf
  obtain ⟨_, _, _, _, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hr0
  exact hAd _ _ _ _ hc

end

end Inox.Encoded
