/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnEncDet
public import Inox.FnAdmit
public import Inox.PairBack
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
# The typing of functions of the input is determined, and functions are typed where their encodings are

Where the bodies of functions have no assumptions, whether a value of the input is of a type of functions
doesn't depend on the answers (`fn_typeDet`), as the functions that the input admits have encodings, and their
values at typed arguments don't depend on the answers then (`value_answers`).

`fnTy_det` and `fnTy_back` are the inductions over the types of functions, of any order (`FnsTy`): the typing of
the values of these types is determined in the input, and a value of the input that checks and relates to a typed
value of the encoded program is typed.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true) (hR : O.Respects) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hA : S.asms = false)
include hB hSo hF ht hR hFt hA

/-- Whether a function that has an encoding has its results typed is determined, where the typing of the arguments
and that of the results are. -/
theorem fht_det {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hdet : TypeDet O Ps (.TupleType ts)) (hdu : TypeDet O Ps u) {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') : O.WFC (.function_has_type Ps (.Env [] []) f ts u) := by
  have hO := hB.sound
  have hT := hB.typing
  refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
  simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_empty hO, hets, heu] at h ⊢
  intro vs n r
  have h := h vs
  rw [have_types_det hB hdet h1] at h
  rw [have_types_det hB hdet h2]
  cases tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) with
  | false => simp
  | true =>
    by_cases e : apply_with O qa2 Ps true n f vs = .Ok r
    · obtain ⟨m, e1⟩ := value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf tv (.inl hA) h2 h1 e
      have := h m r
      rw [e1 m (Int.le_refl m), tv, wfc_answer hT h1 (hdu r)] at this
      rw [wfc_answer hT h2 (hdu r)]
      simpa [e] using this
    · simp [e]

/-- Whether a function that has an encoding terminates is determined, where the typing of the arguments is. -/
theorem terminates_det {ts : List Ty} {ks : List Kind} {k : Kind}
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hdet : TypeDet O Ps (.TupleType ts)) {f f' : Value}
    (hf : Rel O P N R E T0 S (.fn ks k) f f') : O.WFC (.function_terminates Ps (.Env [] []) f ts) := by
  have hT := hB.typing
  refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
  have va := fun {vs} tv {n x} => value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf (vs := vs) tv (.inl hA) h1 h2 (n := n) (x := x)
  have d1 := have_types_det hB hdet h1
  have d2 := have_types_det hB hdet h2
  clear hB hF hFt hargs hdet
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h ⊢
    intro vs
    have h := h vs
    rw [d1] at h
    rw [d2]
    cases tv : O.has_type _ (.Env [] []) (.TupleV vs) (.TupleType ts) with
    | false => simp
    | true =>
      simp only [tv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h ⊢
      obtain ⟨n, r, e⟩ := h
      obtain ⟨m, e⟩ := va tv e
      exact ⟨m, r, e m (Int.le_refl m)⟩

open Classical in
/-- Whether a function that has an encoding and whose results are typed is congruent is determined. -/
theorem congruent_det {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f') (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true) : O.WFC (.congruent Ps f) := by
  have hO := hB.sound
  have hT := hB.typing
  have hf0 := hf
  obtain ⟨ps, body, tys, vars, ps', body', tys', vars', rfl, rfl, -, -⟩ := rel_fn_inv hO hf
  have pg : erase_all (O.resolve_all tys (param_types ps)) = ts := by
    simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] using hp
  refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
  simp only [Oracle.rhsWith] at h ⊢
  rw [decide_eq_true_iff] at h ⊢
  simp only [env_types, pg] at h ⊢
  intro vs ws
  have h := h vs ws
  rw [have_types_det hB hdet h1, have_types_det hB hdet h1] at h
  rw [have_types_det hB hdet h2, have_types_det hB hdet h2]
  cases tv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) <;>
    cases tw : O.has_type Ps (.Env [] []) (.TupleV ws) (.TupleType ts) <;>
    simp only [Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_or, Bool.true_and]
  simp only [tv, tw, Bool.true_and] at h
  -- the arguments are the same with both answers
  have enc : ∀ {vs}, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true → ∃ x v',
      equiv_value (.TupleV vs) x = true ∧ Rel O P N R E T0 S (.tuple ks) x v' ∧
      O.has_type Ps (.Env [] []) x (.TupleType ts) = true := by
    intro vs tv
    obtain ⟨w, v', hvw, hr⟩ := (hargs [] []).fwd _ tv
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1.1
    exact ⟨_, _, hvw, hr', by rw [← has_type_ev hT hvw]; exact tv⟩
  obtain ⟨xs, vs', ev, rv, tx⟩ := enc tv
  obtain ⟨ys, ws', ew, rw', ty⟩ := enc tw
  have same : ∀ {qa}, O.ConsistentC qa → ∀ n,
      same_upto_with O qa Ps n (.TupleV vs) (.TupleV ws) = same_upto_with O O.answer Ps n xs ys := by
    intro qa hqa n
    rw [Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest n ev ew, hsq n _ _ _ _ rv rw' tx ty qa hqa]
  by_cases h3 : ∀ n, all_same_upto_with O qa2 Ps n vs ws = true
  · have h4 : ∀ n, all_same_upto_with O qa1 Ps n vs ws = true := by
      have pos : ∀ n, 0 < n → all_same_upto_with O qa1 Ps n vs ws = true := fun n hn => by
        rw [← same_upto_tuple hn, same h1, ← same h2, same_upto_tuple hn]
        exact h3 n
      intro n
      by_cases hn : 0 < n
      · exact pos n hn
      · exact all_same_nonpos (by omega) (all_same_length (pos 1 (by omega)))
    simp only [h3, h4, implies_true, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    rcases h with hn | ⟨n, x, y, ⟨e1, e2⟩, hs⟩
    · refine .inl fun n x => ⟨fun e => ?_, fun e => ?_⟩
      · obtain ⟨m, e⟩ := value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf0 tv (.inl hA) h2 h1 e
        exact (hn m x).1 (e m (Int.le_refl m))
      · obtain ⟨m, e⟩ := value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf0 tw (.inl hA) h2 h1 e
        exact (hn m x).2 (e m (Int.le_refl m))
    · obtain ⟨m1, f1⟩ := value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf0 tv (.inl hA) h1 h2 e1
      obtain ⟨m2, f2⟩ := value_answers hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs hf0 tw (.inl hA) h1 h2 e2
      refine .inr ⟨max m1 m2, x, y, ⟨f1 _ (Int.le_max_left ..), f2 _ (Int.le_max_right ..)⟩, fun d => ?_⟩
      obtain ⟨x1, x', hx, rx⟩ := value_results hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs tv hf0 h1 e1
      obtain ⟨y1, y', hy, ry⟩ := value_results hB hSo hF ht hR (fun h _ => by simp [hA] at h) hFt hargs tw hf0 h1 e2
      have t1 := (Inox.Joined.fht_with hO hT hty h1 e1).2 ((tupleV_iff hO hT).1 tv)
      have t2 := (Inox.Joined.fht_with hO hT hty h1 e2).2 ((tupleV_iff hO hT).1 tw)
      rw [has_type_ev hT hx] at t1
      rw [has_type_ev hT hy] at t2
      have hs := hs d
      rw [Inox.QEquiv.same_upto_ev hR h1.1 hO.toSoundRest _ hx hy, hrq d _ _ _ _ rx ry t1 t2 qa1 h1] at hs
      rw [Inox.QEquiv.same_upto_ev hR h2.1 hO.toSoundRest _ hx hy, hrq d _ _ _ _ rx ry t1 t2 qa2 h2]
      exact hs
  · simp [h3]

/-- **The typing at a type of functions is determined in the input**, where that of the arguments and of the
results is, and the functions that the input admits have encodings. -/
theorem fn_typeDet {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hdet : TypeDet O Ps (.TupleType ts)) (hdu : TypeDet O Ps u)
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hrq : SameAns O Ps P N R E T0 S u k)
    (hfw : ∀ f, admitted O Ps (.FunctionType ts u) f = true → ∃ w f', equiv_value f w = true ∧
      Rel O P N R E T0 S (.fn ks k) w f') : TypeDet O Ps (.FunctionType ts u) := by
  have hO := hB.sound
  have hT := hB.typing
  intro v
  cases v with
  | ClosureV ps b env =>
    obtain ⟨etys, evars⟩ := env
    cases ha : admitted O Ps (.FunctionType ts u) (.ClosureV ps b (.Env etys evars)) with
    | false =>
      exact Oracle.WFC.leaf fun qa qa' => by
        simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, ha, Bool.and_false]
    | true =>
      by_cases hp : erase_all (O.resolve_all etys (param_types ps)) = erase_all ts
      · obtain ⟨w, f', hw, hr⟩ := hfw _ ha
        have hr0 := hr
        obtain ⟨qs, c, uys, wars, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hr
        have hp' : FnTyping.ParamsAre O (.Env [] []) ts (.ClosureV ps b (.Env etys evars)) := by
          simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO] using hp
        have hq : FnTyping.ParamsAre O (.Env [] []) ts (.ClosureV qs c (.Env uys wars)) :=
          paramsAre_ev hO hw hp'
        have w1 := fht_det hB hSo hF ht hR hFt hA hets heu hargs hdet hdu hr0
        have w2 := terminates_det hB hSo hF ht hR hFt hA hargs hdet hr0
        refine wfc_sq hT (QEquiv.sq_equivalence.symm (sq_ev hw Ps _ _)) (wfc_of hT fun qa1 qa2 h1 h2 h => ?_)
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
        obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
        rw [wfc_answer hT h1 w1] at h4
        rw [wfc_answer hT h1 w2] at h5
        have w3 := congruent_det hB hSo hF ht hR hFt hA hets hargs hdet hsq hrq hr0 hq h4
        rw [wfc_answer hT h1 w3] at h6
        rw [wfc_answer hT h2 w1, wfc_answer hT h2 w2, wfc_answer hT h2 w3]
        exact ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
      · exact Oracle.WFC.leaf fun qa qa' => by
          simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_all_empty hO, hp, decide_false,
            Bool.false_and]
  | _ => exact Oracle.WFC.leaf fun qa qa' => by simp only [Oracle.rhsWith]

end

/-- Tuples. -/
theorem tuple_typeDet (hT : O.Answered) {t : Ty} {ts : List Ty} (h : TypeDet O Ps t)
    (hr : TypeDet O Ps (.TupleType ts)) : TypeDet O Ps (.TupleType (t :: ts)) := by
  intro v
  cases v with
  | TupleV vs =>
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    suffices w : O.WFC (.have_types Ps (.Env [] []) vs (t :: ts)) by
      rw [wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w]
    cases vs with
    | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
    | cons v vs =>
      have w := hT.wfc_asked (r := .have_types Ps (.Env [] []) vs ts)
        (fun qa => by simp only [Oracle.rhsWith]) (hr (.TupleV vs))
      refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
      simp only [Oracle.rhsWith] at e ⊢
      rw [wfc_answer hT h1 (h v), wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 (h v), wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hC : Inox.CallPred.Same S.calls Ps P)
  {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
include hB hSo hC hT

/-- The typing at types without functions is determined. -/
theorem argTy_det {t : Ty} {k : Kind} (h : ArgTy S N Te t k) (ht : erase t = t) :
    TypeDet O Ps (O.resolve tys t) := by
  have a := arg_alike hB hSo hC hT h
  rw [argTy_resolve hB.toBaseCore hT h ht] at a
  exact fun v => hB.typing.wfc (a.wfS [] v)

/-- The converse of `PairE`: the values of the input that relate to a typed value of an element `i` that quantifiers
range over and check at the type of these elements are of that type. -/
def BackE (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop) (T0 : Nat → Ty) (S : Sig)
    (i : Nat) : Prop :=
  S.quant i = true → ∀ gt v v', R i v v' → O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true →
    ValChecks O Ps gt (T0 i) v → O.has_type Ps (.Env [] []) v (T0 i) = true

/-- **Values of the input of a type of parameters without functions are typed where their encodings are**, where
they check and the elements in these types are. -/
theorem arg_back (hW : ∀ d, S.sorts N.wbag ≠ some d) {gt : List Inst}
    {t : Ty} {k : Kind}
    (h : ArgTy S N Te t k) (ho : PartsOf (PartOk Te (OwnedBack O Ps R T0) (BackE O Ps P N R T0 S)) t) :
    ∀ {v v' : Value}, Rel O P N R E T0 S k v v' →
      O.has_type P (.Env [] []) v' (encTy N (erase (O.resolve tys t))) = true →
      ValChecks O Ps gt (erase (O.resolve tys t)) v →
      O.has_type Ps (.Env [] []) v (erase (O.resolve tys t)) = true := by
  have hO := hB.sound
  have hTP := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  induction h with
  | @elem i t k h hq hk =>
    rw [hT.1 i _ h]
    intro v v' hr hv hc
    exact ho.self.1 i h hq _ _ _ (rel_bagKind hB.toBaseCore hk hr) hv hc
  | refine _ ih =>
    rw [hO.resolve]
    simp only [PartsOf] at ho
    simp only [erase]
    intro v v' hr hv hc
    exact ih ho.2 hr hv hc
  | @pure t h hc he =>
    rw [resolve_closed hO _ _ hc]
    intro v v' hr hv _
    rw [← erase_enc, he] at hv
    exact pure_back hB hSo hC hW h [] [] hr hv
  | @inst t k h hc he hPc _ =>
    rw [resolve_closed hO _ _ hc]
    intro v v' hr hv _
    rw [← erase_enc, he] at hv
    exact inst_back hB hSo hC hW hPc h [] [] hr hv
  | @bag i t k _ hk hi ih =>
    rw [hO.resolve]
    simp only [PartsOf] at ho
    simp only [erase, hT.1 i _ hi]
    intro v v' hr _ hc
    refine bag_back hB.toBaseCore hr fun b xs e x n hm ⟨x', hx'⟩ => ?_
    subst e
    exact ho.2 _ rfl i hi gt x x' hx' (hc.bag x n hm)
  | set h hk hn ih =>
    rw [hO.resolve]
    simp only [PartsOf] at ho
    simp only [erase, encTy]
    intro v v' hr hv hc
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    obtain ⟨_, _, e, -, ha, hd⟩ := (set_typed_iff hO hTP).1 hv
    cases e
    refine (set_typed_iff hO hTP).2 ⟨_, _, rfl, ?_, fun x hx' => ?_,
      (distinct_alike hB.toBaseCore hk hx).2 hd⟩
    · simp only [env_types, res]
      exact hc.set_type
    · obtain ⟨x', hx1, hr⟩ := hx.left' x hx'
      exact ih ho.2 hr (ha x' hx1) (hc.set x hx')
  | map h h' hk hn hm _ ihk ihv =>
    rw [hO.resolve]
    simp only [PartsOf] at ho
    simp only [erase, encTy]
    intro v v' hr hv hc
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, -, -, hdt, ha, hn⟩ := (map_typed_iff hO hTP).1 hv
    cases e
    refine (map_typed_iff hO hTP).2 ⟨_, _, _, _, rfl, ?_, ?_, ihv ho.2.2 hd hdt hc.map.1, fun k w hm => ?_,
      (distinct_alike hB.toBaseCore hk hx.keys).2 hn⟩
    · simp only [env_types, res]; exact hc.map_type.1
    · simp only [env_types, res]; exact hc.map_type.2
    · obtain ⟨⟨k', w'⟩, hm1, hr⟩ := hx.left' _ hm
      have h := ha k' w' hm1
      have c := hc.map.2 _ _ hm
      exact ⟨ihk ho.2.1 hr.1 h.1 c.1, ihv ho.2.2 hr.2 h.2 c.2⟩
  | tupleNil =>
    rw [hO.resolve]
    simp only [hO.resolve_all, erase, erase_all]
    intro v v' hr _ _
    cases hr
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons h h' ihs2 ihr =>
    simp only [PartsOf] at ho
    replace ihr := fun v v' => ihr ho.2.2 (v := v) (v' := v')
    rw [hO.resolve] at ihr ⊢
    simp only [] at ihr ⊢
    rw [hO.resolve_all tys (_ :: _)]
    simp only [erase, erase_all, encTy, encTys] at ihr ⊢
    intro v v' hr hv hc
    cases hr with
    | tupleCons h1 h2 =>
      have hc := hc.tuple
      obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hTP).1 hv
      cases e
      exact (tuple_cons_iff hO hTP).2 ⟨_, _, rfl, ihs2 ho.2.1 h1 t1 hc.1, ihr _ _ h2 t2 hc.2⟩

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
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
  (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
    plain (encTy N (O.resolve tys t)))
  (hadm : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D
      (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
    (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
  (hel : ElemsSame O Ps S R E)
  (hdt : S.asms = false ∨ ∀ ts u ks k,
    FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u → ArgTy S N Te (.TupleType ts) (.tuple ks))
  (hfw : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    ∀ f, admitted O Ps (O.resolve tys (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f')
include hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw

/-- **The typing of the values of the input is determined at the types of functions**, and whether these are the
same, where the bodies of functions have no assumptions; where they may have some, that the values are the same
is, for functions whose parameters have no functions. -/
theorem fnTy_det
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k) {t : Ty} {k : Kind}
    {b : Bool} (h : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D b t k)
    (ht : erase t = t) (hkf : argFo A k = true) :
    (S.asms = false → TypeDet O Ps (O.resolve tys t)) ∧ SameAns O Ps P N R E T0 S (O.resolve tys t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  induction h with
  | base h ho => exact ⟨fun _ => argTy_det hB hSo hC hT h ht, fo_sameAns hB.toBaseCore hel hfo ⟨argTy_fo hq hpk h, argTy_elemsFo hB.quantFo hB.paramFo h⟩⟩
  | sort h _ =>
    rw [(hD _ _ _ _ h).1]
    exact hDd _ _ _ _ h
  | @fn b ts u ks k hg hc hts hu ihs2 ihu =>
    have hfw := hfw _ _ _ _ (.fn hg hc hts hu) ht
    have htf := ht
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hkf
    have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
    have al := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hts hp hadm hte
      (by simp only [argFo]; exact hkf.1)
    have alu := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hu hp hadm ht.2 hkf.2
    have ht1 := ihs2 hte (by simp only [argFo]; exact hkf.1)
    have hu1 := ihu ht.2 hkf.2
    have det : TypeDet O Ps (O.resolve tys (.TupleType ts)) :=
      hdt.elim ht1.1 fun h => argTy_det hB hSo hC hT (h _ _ _ _ (.fn hg hc hts hu) htf) hte
    rw [hO.resolve] at al ht1 det hfw ⊢
    simp only [erase, Ty.TupleType.injEq] at al
    exact ⟨fun hA0 => fn_typeDet hB hSo hF htot hR hFt hA0 al.1 alu.1 al.2.2.1 det (hu1.1 hA0) ht1.2 hu1.2 hfw,
      fn_sameAns hB hSo hF htot hR (eqs_of_notBoth (hA ⟨_, _, _, hg⟩)) hFt al.1 al.2.2.1 det (hA ⟨_, _, _, hg⟩) hu1.2⟩
  | @tupleCons b t ts k ks hk hr ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hkf
    have h1 := ih ht.1 hkf.1
    have h2 := ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hkf.2)
    rw [hO.resolve] at h2 ⊢
    simp only [] at h2 ⊢
    rw [hO.resolve_all]
    exact ⟨fun h => tuple_typeDet hTP (h1.1 h) (h2.1 h), tuple_sameAns hO hTP h1.2 h2.2⟩

/-- What a type whose values are typed where they relate and check, in both programs, asks of its parts. -/
abbrev OwnedBoth (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop) (T0 : Nat → Ty) (S : Sig)
    (Te : Nat → Ty → Prop) : Ty → Prop :=
  PartOk Te (fun i => OwnedC O P N R T0 i ∧ OwnedBack O Ps R T0 i)
    fun i => PairE O Ps P N R T0 S i ∧ BackE O Ps P N R T0 S i

omit hK in
/-- `fn_back` at the types of `FnsTy`, given that the results are typed where their encodings are. -/
theorem fnTy_fn_back (hK : Keeps O P plain) {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hA0 : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hf : S.asms = false ∨ ArgTy S N Te (.TupleType ts) (.tuple ks))
    (pl : plainS (O.resolve tys (.TupleType ts)))
    (hts : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false (.TupleType ts) (.tuple ks))
    (hu : FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D u k)
    (ht : erase (.FunctionType ts u) = .FunctionType ts u) (hkf : argFo A (.fn ks k) = true)
    (hub : ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) (O.resolve tys u) r = true →
      O.has_type P (.Env [] []) r' (encTy N (O.resolve tys u)) = true →
      O.has_type Ps (.Env [] []) r (O.resolve tys u) = true) {f f' : Value}
    (hr : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (O.resolve tys (.FunctionType ts u)) f = true)
    (h1 : O.function_has_type P (.Env [] []) f' (encTys N (O.resolve_all tys ts)) (encTy N (O.resolve tys u)) = true)
    (h2 : O.function_terminates P (.Env [] []) f' (encTys N (O.resolve_all tys ts)) = true)
    (cg : O.congruent P f' = true) :
    O.has_type Ps (.Env [] []) f (O.resolve tys (.FunctionType ts u)) = true := by
  have hO := hB.sound
  have htf := ht
  simp only [erase, Ty.FunctionType.injEq] at ht
  simp only [argFo, Bool.and_eq_true] at hkf
  have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
  have al := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hts hp hadm hte
    (by simp only [argFo]; exact hkf.1)
  have alu := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hu hp hadm ht.2 hkf.2
  have ht1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hts hte
    (by simp only [argFo]; exact hkf.1)
  have hu1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hu ht.2 hkf.2
  have det : TypeDet O Ps (O.resolve tys (.TupleType ts)) :=
    hf.elim ht1.1 fun h => argTy_det hB hSo hC hT h hte
  rw [hO.resolve] at al ht1 det pl hc ⊢
  simp only [erase, Ty.TupleType.injEq] at al hc ⊢
  exact fn_back hB hSo hF htot hR (eqs_of_notBoth hA0) hFt hKS hAd hs (by simp only [erase, al.1, alu.1]) pl al.2.2.1 det al.2.2.2 ht1.2
    alu.2.2.2 hu1.2 hA0 hub hr hc h1 h2 cg

/-- **A value of the input is of the type of a parameter of functions, or of functions, of any order, where its
encoding is of what the encoder makes of the type**, where it checks: the input admits what checks. -/
theorem fnTy_back {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k)
    (hDb : ∀ s args k, D true s args k → ∀ r r', RelE O P N R E T0 S k r r' →
      admissible O Ps (O.lambdas Ps) (.ADTType s args) r = true →
      O.has_type P (.Env [] []) r' (encTy N (.ADTType s args)) = true →
      O.has_type Ps (.Env [] []) r (.ADTType s args) = true)
    (hpS : ∀ t k, FnsTyAt S N Te (OwnedBoth O Ps P N R T0 S Te) G D false t k → erase t = t →
      plainS (O.resolve tys t))
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    (hW : ∀ d, S.sorts N.wbag ≠ some d)
    {t : Ty} {k : Kind}
    (h : FnsTy S N Te (OwnedBoth O Ps P N R T0 S Te) G D t k)
    (ht : erase t = t) (hkf : argFo A k = true) :
    ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) (O.resolve tys t) r = true →
      O.has_type P (.Env [] []) r' (encTy N (O.resolve tys t)) = true →
      O.has_type Ps (.Env [] []) r (O.resolve tys t) = true := by
  have hO := hB.sound
  have hTP := hB.typing
  replace h : ∃ b, true = b ∧ FnsTyAt S N Te (OwnedBoth O Ps P N R T0 S Te) G D b t k := ⟨_, rfl, h⟩
  obtain ⟨b, hb, h⟩ := h
  induction h with
  | base h ho =>
    intro r r' ⟨w', hr, hE⟩ hc hv
    obtain ⟨gt, hc⟩ := admissible_checks hc
    have e := argTy_resolve hB.toBaseCore hT h ht
    rw [← has_type_ev hTP hE] at hv
    rw [← e] at hv ⊢
    exact arg_back hB hSo hC hT hW h ((ho hb.symm).mono fun _ h => h.imp (fun _ h => h.2) fun _ h => h.2)
      hr hv hc
  | sort h hs =>
    cases hs hb.symm
    rw [(hD _ _ _ _ h).1]
    exact hDb _ _ _ h
  | @fn b ts u ks k hg hc hts hu ihs2 ihu =>
    have hf := ht
    have hft := FnsTyAt.fn (b := true) hg hc hts hu
    simp only [erase, Ty.FunctionType.injEq] at ht
    have hkf2 := hkf
    simp only [argFo, Bool.and_eq_true] at hkf
    intro r r' hr hc hv
    have hv' := hv
    rw [hO.resolve] at hv'
    simp only [encTy] at hv'
    obtain ⟨w', hr0, hE⟩ := id hr
    obtain ⟨_, _, _, _, ps', b', tys', vars', _, rfl, -, -⟩ := rel_fn_inv hO hr0
    obtain ⟨qs, c, tys2, vars2, pairs, rfl, -, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
    obtain ⟨-, h1, cg, h2⟩ := typed_closure hO hTP hv'
    have low : ∀ {b t k}, FnsTyAt S N Te (OwnedBoth O Ps P N R T0 S Te) G D b t k →
        FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D b t k :=
      fun h => h.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
    exact fnTy_fn_back hB hR hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hK hKS hAd hDd
      (hA ⟨_, _, _, hg⟩) (hdt.imp id fun h => h _ _ _ _ (low hft) hf)
      (hpS _ _ hts (by simp only [erase, ht.1])) (low hts) (low hu) hf hkf2 (ihu ht.2 hkf.2 rfl) hr hc h1 h2 cg
  | @tupleCons b t ts k ks hk hr ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hkf
    have h1 := ih ht.1 hkf.1 hb
    have h2 := ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hkf.2) hb
    rw [hO.resolve] at h2 ⊢
    simp only [encTy] at h2 ⊢
    rw [hO.resolve_all]
    simp only [encTys]
    intro r r' ⟨w', hr0, hE⟩ hc hv
    cases hr0 with
    | tupleCons a1 a2 =>
      obtain ⟨zs, rfl, hE2⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      obtain ⟨z, zs, e, t1, t2⟩ := (tuple_cons_iff hO hTP).1 hv
      cases e
      simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE2
      have hc := admissible_cons hc
      exact (tuple_cons_iff hO hTP).2 ⟨_, _, rfl, h1 _ _ ⟨_, a1, hE2.1⟩ hc.1 t1,
        h2 _ _ ⟨_, a2, Inox.Equivalent.ev_tuple hE2.2⟩ hc.2 t2⟩

end

/-- No type of functions is of `ArgTy`, where the elements that quantifiers range over have none. -/
theorem argTy_not_fn {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {A : Id → Bool}
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (h : ArgTy S N Te (.FunctionType ts u) (.fn ks k)) : False := by
  have : foKind A (.fn ks k) = true := by
    generalize hk : Kind.fn ks k = kf at h
    cases h with
    | elem _ hq' hb =>
      rcases hb with rfl | rfl
      · cases hk
      · exact hq _ hq'
    | pure h1 _ _ =>
      simp only [erase] at h1
      cases h1 with
      | prim h => cases h
    | inst h1 _ _ _ _ =>
      simp only [erase] at h1
      cases h1 with
      | pure h => cases h with
        | prim h => cases h
  simp [foKind] at this

/-- A type of `FnsTy` of a kind of functions is one of functions, where the elements that quantifiers range over
have none. -/
theorem FnsTyAt.fn_inv {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {D : Bool → Id → List Ty → Kind → Prop} {A : Id → Bool} (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    {b : Bool} (h : FnsTyAt S N Te ok G D b (.FunctionType ts u) (.fn ks k)) :
    G (.FunctionType ts u) (.fn ks k) ∧ (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) ∧
      FnsTyAt S N Te ok G D false (.TupleType ts) (.tuple ks) ∧ FnsTy S N Te ok G D u k := by
  cases h with
  | fn hg hc hts hu => exact ⟨hg, hc, hts, hu⟩
  | base h _ => exact (argTy_not_fn hq h).elim

/-- The elements of the stages of `elems` are the same where `value_eq` says so, whatever the answers. -/
theorem elems_same {κ : Nat → Kind}
    (hB : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2)
    {A : Id → Bool} (hA : S.fo A) (hfo : ∀ i, S.foElem i = true → FK S A (κ i)) :
    ElemsSame O Ps S (elems O Ps P N T0 S κ) fun _ => veq O Ps := by
  intro qa
  have key : ∀ n i, S.foElem i = true → KeyEq O Ps (Dom (stage O Ps P N T0 S κ n i)) (veq O Ps) :=
    fun n i hi => {
    eq := fun a b ⟨_, ha⟩ ⟨_, hb⟩ => (hB.keyS i hi).eq a b ⟨_, n, ha⟩ ⟨_, n, hb⟩
    refl := fun a ⟨_, h⟩ => (hB.keyS i hi).refl a ⟨_, n, h⟩
    symm := fun a b ⟨_, ha⟩ ⟨_, hb⟩ => (hB.keyS i hi).symm a b ⟨_, n, ha⟩ ⟨_, n, hb⟩
    trans := fun a b c ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ => (hB.keyS i hi).trans a b c ⟨_, n, ha⟩ ⟨_, n, hb⟩ ⟨_, n, hc⟩ }
  have keyP : ∀ n i, S.foElem i = true → KeyRel O P (stage O Ps P N T0 S κ n i) (veq O Ps) := fun n i hi =>
    ⟨fun a a' b b' ha hb => (hB.key i hi).eq a a' b b' ⟨n, ha⟩ ⟨n, hb⟩⟩
  have up1 : ∀ n i v v', stage O Ps P N T0 S κ n i v v' → stage O Ps P N T0 S κ (n + 1) i v v' := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => h.elim
    | succ n ih => exact fun i v v' h => rel_lift hB.sound hB.names hB.bags ih (key (n + 1)) (keyP (n + 1)) h
  have up : ∀ {n m i v v'}, n ≤ m → stage O Ps P N T0 S κ n i v v' → stage O Ps P N T0 S κ m i v v' := by
    intro n m i v v' h
    induction h with
    | refl => exact id
    | step _ ih => exact fun h => up1 _ _ _ _ (ih h)
  have same : ∀ n m i a b, Dom (stage O Ps P N T0 S κ n i) a → Dom (stage O Ps P N T0 S κ m i) b →
      Dom (stage O Ps P N T0 S κ (max n m) i) a ∧ Dom (stage O Ps P N T0 S κ (max n m) i) b :=
    fun n m i a b ⟨_, ha⟩ ⟨_, hb⟩ =>
      ⟨⟨_, up (Nat.le_max_left ..) ha⟩, ⟨_, up (Nat.le_max_right ..) hb⟩⟩
  have all : ∀ n i, S.foElem i = true → ∀ a b, Dom (stage O Ps P N T0 S κ n i) a →
      Dom (stage O Ps P N T0 S κ n i) b → ∀ d, 0 < d → same_upto_with O qa Ps d a b = veq O Ps a b := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ ⟨_, h⟩ => h.elim
    | succ n ih =>
      intro i hi a b ha hb d hd
      exact fo_same_size hB.sound (key n) (hB.quot.mono fun _ _ _ _ h =>
        rel_lift hB.sound hB.names hB.bags (fun _ _ _ h => ⟨n, h⟩) hB.keyS hB.key h)
        (hB.keyMaps.mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ ⟨v', h⟩ =>
          ⟨v', rel_lift hB.sound hB.names hB.bags (fun _ _ _ h => ⟨n, h⟩) hB.keyS hB.key h⟩) hB.ctorS hB.pctorS hA ih (sizeOf a + sizeOf b + 1) (hfo i hi)
        (by omega) (by omega) ha hb d hd
  intro i hi a b ⟨a', n, ha⟩ ⟨b', m, hb⟩ d hd
  obtain ⟨h1, h2⟩ := same n m i a b ⟨_, ha⟩ ⟨_, hb⟩
  exact all _ i hi a b h1 h2 d hd

end Inox.Encoded
