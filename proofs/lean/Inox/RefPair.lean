/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefColl
public import Inox.EncodesSubst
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
# The encodings of the values of types with refinements, from the input to the encoding

`RefPair` is the half of `RefEncAt` that goes from the input to the encoding: what relates to a value of the type, type
checks and is tidy is of the encoded type. It doesn't ask that each value of the type has an encoding, which for types of
functions comes from the tables of the coverage (`FnsForward`), so it holds of instances of types past these. The pair
halves of the cases of `refTy_encAt` only use the pair halves of their parts (`refTy_pair`), and of the functions what
`FnEnc` says but `fwd` (`FnPairEnc`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of the type `T` of the input and those of the type `T'` of the encoded program, where the variables
`Γ` have values that relate: what relates to a value of `T`, type checks and is tidy is of `T'`. -/
def RefPair (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T T' : Ty) (k : Kind) : Prop :=
  erase T' = encTy N (erase T) ∧ ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
    RelA O P N R E T0 S (erase T) k v v' → Tidy O P N (keptAt N S) T v' → O.has_type Ps (.Env [] vars) v T = true →
      O.has_type P (.Env [] vars') v' T' = true

theorem RefEncAt.toPair {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : RefEncAt O Ps P N R E T0 S none false Γ T T' k) : RefPair O Ps P N R E T0 S Γ T T' k :=
  ⟨h.erased, fun vars vars' v v' => h.pair rfl vars vars' v v' (sizeBelow_none v)⟩

/-- What `FnEnc` says but that each function that the input admits has an encoding. -/
structure FnPairEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T : Ty) (As As' : List Ty)
    (qS qP : List Binding → List Value → Question) (u : Ty) (ks : List Kind) (k : Kind) : Prop
    extends ArgsEnc O Ps P N R E T0 S Γ As As' qS qP ks where
  shape : erase T = .FunctionType As (erase u)
  args0 : ArgAlike O Ps P N R E T0 S (.TupleType As) (.tuple ks)
  sameA : SameTy O Ps P N R E T0 S (.TupleType As) (.tuple ks)
  res0 : ∀ vars vars' v v', RelA O P N R E T0 S (erase u) k v v' → Tidy O P N (keptAt N S) (erase u) v' →
    O.has_type Ps (.Env [] vars) v (erase u) = true → O.has_type P (.Env [] vars') v' (encTy N (erase u)) = true
  sameR : SameTy O Ps P N R E T0 S (erase u) k
  adm : ∀ vars f f', O.has_type Ps (.Env [] vars) f T = true → RelE O P N R E T0 S (.fn ks k) f f' →
    admissible O P (O.lambdas P) (encTy N (erase T)) f' = true → admitted O P (encTy N (erase T)) f' = true

theorem FnEnc.toPairEnc {Γ : List (Id × Kind)} {T : Ty} {As As' : List Ty}
    {qS qP : List Binding → List Value → Question} {u : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k) : FnPairEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k :=
  { h with }

/-- The arguments of the types without refinements have arguments of the input that they encode. -/
theorem FnPairEnc.backAlike (hO : O.Sound) (hT : O.Answered) {Γ : List (Id × Kind)} {T : Ty} {As As' : List Ty}
    {qS qP : List Binding → List Value → Question} {u : Ty} {ks : List Kind} {k : Kind}
    (h : FnPairEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k) (vars vars' : List Binding) : FnTyping.BackAlike O Ps P
      (fun vs vs' => RelA O P N R E T0 S (.TupleType As) (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (.Env [] vars) (.Env [] vars') As (encTys N As) := by
  have h := h.args0 vars vars'
  rw [encTy] at h
  refine ⟨fun vs' => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h.wf (.TupleV vs')), fun vs' hv => ?_⟩
  obtain ⟨v, hv, hr⟩ := h.back _ ((tupleV_iff hO hT).2 hv)
  obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.1.choose_spec.1 rfl
  exact ⟨vs, (tupleV_iff hO hT).1 hv, hr.1⟩


section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- Sets go to their encodings where their elements do. -/
theorem setRef_pair {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefPair O Ps P N R E T0 S Γ A A' k) :
    RefPair O Ps P N R E T0 S Γ (.SetType A) (.SetType A') (.set k) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨by simp only [erase, encTy, h.1], fun vars vars' v v' hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_⟩
  rw [← has_type_ev hT hE]
  rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
  simp only [erase, encTy] at hc
  obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
  obtain ⟨_, _, e, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
  cases e
  simp only [env_types, res] at hb
  refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_, (distinct_rel hB hx).1 hd⟩
  · simp only [env_types, res]
    rw [ht.1, hb, h.1]
  · obtain ⟨x, hx1, hr⟩ := hx.symm.left' x' hx'
    exact h.2 vars vars' x x' hΓ ⟨hr.toE, admissible_set hc x' hx'⟩ (htv.set_inv x') (ha x hx1)

/-- Maps go to their encodings where their keys and values do. -/
theorem mapRef_pair {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (hA : RefPair O Ps P N R E T0 S Γ A A' kk)
    (hV : RefPair O Ps P N R E T0 S Γ B B' kv) :
    RefPair O Ps P N R E T0 S Γ (.MapType A B) (.MapType A' B') (.map kk kv) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨by simp only [erase, encTy, hA.1, hV.1], fun vars vars' v v' hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_⟩
  rw [← has_type_ev hT hE]
  rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
  simp only [erase, encTy] at hc
  obtain ⟨t, t', u, u', xs, xs', d, d', rfl, rfl, hx, hd, ht, hu⟩ := rel_map_inv hr
  obtain ⟨_, _, _, _, e, hb, hb', td, ha, hn⟩ := (map_typed_iff hO hT).1 hv
  cases e
  simp only [env_types, res] at hb hb'
  obtain ⟨cd, cx⟩ := admissible_map hc
  refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
    hV.2 vars vars' d d' hΓ ⟨hd.toE, cd⟩ (htv.map_inv d' d').2 td,
    fun k' w' hm2 => ?_, (distinct_rel hB hx.keys).1 hn⟩
  · simp only [env_types, res]; rw [ht.1, hb, hA.1]
  · simp only [env_types, res]; rw [hu.1, hb', hV.1]
  · obtain ⟨⟨k, w⟩, hm1, hr⟩ := hx.symm.left' _ hm2
    exact ⟨hA.2 vars vars' k k' hΓ ⟨hr.1.toE, (cx k' w' hm2).1⟩ (htv.map_inv k' w').1 (ha k w hm1).1,
      hV.2 vars vars' w w' hΓ ⟨hr.2.toE, (cx k' w' hm2).2⟩ (htv.map_inv k' w').2 (ha k w hm1).2⟩

/-- Tuples of the last component of a dependent tuple go to their encodings where it does. -/
theorem sigmaLastRef_pair {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefPair O Ps P N R E T0 S Γ U U' k) :
    RefPair O Ps P N R E T0 S Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k]) := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨by simp only [erase, erase_params, append_types, encTy, encTys, h.1],
    fun vars vars' v v' hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_⟩
  simp only [erase, erase_params, append_types, encTy, encTys] at hc
  obtain ⟨u, rfl, hu⟩ := (sigma_nil_typed_iff hO hT).1 hv
  cases hr with
  | tupleCons r1 r2 =>
    cases r2
    obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
    cases ys with
    | nil => simp at q
    | cons y ys =>
    cases ys with
    | cons _ _ => simp at q
    | nil =>
    simp only [equiv_values, Bool.and_true] at q
    exact (sigma_nil_typed_iff hO hT).2 ⟨_, rfl,
      h.2 vars vars' _ _ hΓ ⟨⟨_, r1, q⟩, (admissible_cons hc).1⟩ htv.sigmaLast_inv hu⟩

/-- Dependent tuples go to their encodings where their first component does, and the others in its scope. -/
theorem sigmaConsRef_pair {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
    {ks : List Kind} (h : RefPair O Ps P N R E T0 S Γ A A' k)
    (hr : RefPair O Ps P N R E T0 S ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
    RefPair O Ps P N R E T0 S Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U')
      (.tuple (k :: ks)) := by
  have hO := hB.sound
  have hT := hB.typing
  have er := hr.1
  simp only [erase, encTy, Ty.TupleType.injEq] at er
  refine ⟨by simp only [erase, erase_params, append_types, encTy, encTys, h.1, er],
    fun vars vars' v v' hΓ ⟨⟨w', hr0, hE⟩, hc⟩ htv hv => ?_⟩
  simp only [erase, erase_params, append_types, encTy, encTys] at hc
  obtain ⟨a, as, rfl, h1, h2⟩ := (sigma_cons_typed_iff hO hT).1 hv
  cases hr0 with
  | tupleCons r1 r2 =>
    obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
    cases ys with
    | nil => simp at q
    | cons y ys =>
    simp only [equiv_values, Bool.and_eq_true] at q
    have c := admissible_cons hc
    have ht := htv.sigmaCons_inv
    exact (sigma_cons_typed_iff hO hT).2 ⟨_, _, rfl, h.2 vars vars' _ _ hΓ
        ⟨⟨_, r1, q.1⟩, c.1⟩ ht.1 h1, hr.2 _ _ _ _ (hΓ.cons x ⟨_, r1, q.1⟩) ⟨⟨_, r2, Inox.Equivalent.ev_tuple q.2⟩,
        by simpa only [erase, encTy] using c.2⟩ ht.2 h2⟩

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

theorem fnRef_pair {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnPairEnc O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts) (erase_all ts') (HaveQ Ps ts) (HaveQ P ts')
      u ks k)
    (hu : RefPair O Ps P N R E T0 S Γ u u' k) :
    RefPair O Ps P N R E T0 S Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
  have e0 : erase (.FunctionType ts' u') = encTy N (erase (.FunctionType ts u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.1]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.FunctionType ts u)) (.fn ks k) f f' → Tidy O P N (keptAt N S) (.FunctionType ts u) f' →
      O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true →
        O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true := by
    intro vars vars' f f' hΓ hr htf hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := fn_parts hO hT hf
    rw [ee] at hr
    have hF' : FnTyping.FnTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N ts vs')
        (fun r r' => RelA O P N R E T0 S (erase u) k r r' ∧ Tidy O P N (keptAt N S) u r') (.Env [] vars) (.Env [] vars')
        ts ts' u u' := by
      refine ⟨?_, ?_, FnTyping.BackAlike.withArgs
        (R := fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        ⟨fun vs' => h.argsWf vars vars' vs' hΓ, fun vs' hv => h.argsBack vars vars' vs' hΓ hv⟩
        (fun vs' hv => ⟨vars', .inl ⟨ts', h.erased, hv⟩⟩),
        ⟨fun v v' hr => hu.2 vars vars' v v' hΓ hr.1 hr.2⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, h.erased]
        exact (h.backAlike hO hT vars vars').withArgs fun vs' hv =>
          ⟨vars', .inl ⟨_, by rw [erase_all_enc, erase_all_erase_all], hv⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.1]
        exact ⟨fun v v' hr => h.res0 vars vars' v v' hr.1 hr.2.erase⟩
    -- the function of the input at arguments without their refinements
    have hets : erase_all (erase_all ts) = erase_all ts := erase_all_erase_all ts
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.fht_with hO hT hfn hT.consistentC e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, he⟩ vs tv => terminates_at hO hT hft hterm
        ((tupleV_iff hO hT).2 ((he vars vs).1 tv)))
    refine hT.detC _ _ (FnTyping.fn_typed hO hT hs hF' ((apply_alike_ad hR hK ha hr).tidy htf.results) ?_ cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps, b, tys, vs, ps', b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])]
      exact h.adm vars f f' hf hr.1 (by rw [ee]; exact hr.2)
  exact ⟨e0, pair⟩

theorem piRef_pair {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnPairEnc O Ps P N R E T0 S Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps)
      (ParamsQ P ps') u ks k) (hids : param_ids ps' = param_ids ps)
    (hu : RefPair O Ps P N R E T0 S ((param_ids ps).zip ks ++ Γ) u u' k) :
    RefPair O Ps P N R E T0 S Γ (.PiType ps u) (.PiType ps' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.PiType ps u) = .FunctionType (erase_params ps) (erase u) := by simp only [erase]
  have hets : erase_all (erase_params ps) = erase_params ps := erase_all_erase_params ps
  have e0 : erase (.PiType ps' u') = encTy N (erase (.PiType ps u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.1]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.PiType ps u)) (.fn ks k) f f' → Tidy O P N (keptAt N S) (.PiType ps u) f' →
      O.has_type Ps (.Env [] vars) f (.PiType ps u) = true →
        O.has_type P (.Env [] vars') f' (.PiType ps' u') = true := by
    intro vars vars' f f' hΓ hr htf hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := FnTyping.pi_parts hO hT hf
    rw [ee] at hr
    have hF' : FnTyping.PiTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          TArgs O P N (erase_params ps) vs')
        (fun r r' => RelA O P N R E T0 S (erase u) k r r' ∧ Tidy O P N (keptAt N S) u r') (.Env [] vars) (.Env [] vars')
        ps ps' u u' := by
      refine ⟨?_, ?_, fun vs' => h.argsWf vars vars' vs' hΓ, fun vs' hv => (h.argsBack vars vars' vs' hΓ hv).imp
        fun _ h' => ⟨h'.1, h'.2, ⟨vars', .inr ⟨ps', by rw [erase_all_erase_params]; exact h.erased, hv⟩⟩⟩, ?_⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO, h.erased]
        exact (h.backAlike hO hT vars vars').withArgs fun vs' hv =>
          ⟨vars', .inl ⟨_, by simp only [erase_all_enc, erase_all_erase_params], hv⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.1]
        exact ⟨fun v v' hr => h.res0 vars vars' v v' hr.1 hr.2.erase⟩
      · intro vs vs' r r' bs' hra hrr hb
        rw [hids] at hb
        obtain ⟨ws, hw, hq⟩ := relE_tuple hra.1.1
        obtain ⟨bs, hbs, hV⟩ := varsRel_bind hΓ hw hq hb
        exact ⟨bs, hbs, fun ht => hu.2 _ _ r r' hV hrr.1 hrr.2 ht⟩
    -- the function of the input at arguments without their refinements
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      obtain ⟨bs, hbs⟩ := bind_all_params ps vs
        (Inox.Typing.have_types_length hO vs _ ((tupleV_iff hO hT).1 tv))
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.pht_with hO hT hfn hT.consistentC hbs e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, himp⟩ vs tv => pi_terminates_at hO hT hft hterm ((himp vars vs).1 tv))
    refine hT.detC _ _ (FnTyping.pi_fn_typed hO hT hs hF' ((apply_alike_ad hR hK ha hr).tidy htf.pi_results) ?_
      cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps0, b, tys, vs, ps1, b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_params_empty hO, erase_all_erase_params] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.PiType ps u))) (by rw [← e0, erase_erase])]
      exact h.adm vars f f' hf hr.1 (by rw [ee]; exact hr.2)
  exact ⟨e0, pair⟩

/-- **What relates to a value of a type of `RefTy` outside of arguments, type checks and is tidy is of what the
encoder makes of the type**, where the variables in scope have values that relate: `refTy_encAt` without the values of
the type having encodings, from the halves of its parts that go from the input to the encoding. -/
theorem refTy_pair {pos : Bool → Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop} {bag : Ty → Ty → Nat → Prop}
    {srt : Id → List Id → Prop} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop}
    {key : Kind → Ty → Prop}
    (hpos : ∀ t k, pos false t k → erase t = t ∧ PosPair O Ps P N R E T0 S t k)
    (hpred : ∀ Γ k x p p', pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.holds Ps (.Env [] (.Binding x v :: vars)) p = true →
        O.holds P (.Env [] (.Binding x v' :: vars')) p' = true)
    (hfn : ∀ Γ ts ts' u ks k, fn Γ ts ts' u ks k → FnPairEnc O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts)
      (erase_all ts') (HaveQ Ps ts) (HaveQ P ts') u ks k)
    (hpi : ∀ Γ ps ps' u ks k, pi Γ ps ps' u ks k → param_ids ps' = param_ids ps ∧ FnPairEnc O Ps P N R E T0 S Γ
      (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps') u ks k)
    (hbag : ∀ A A' i, bag A A' i → erase A' = encTy N (erase A) ∧
      (∀ x, O.WF (.has_type P (.Env [] []) x A')) ∧
        TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i))
    (hinst : ∀ d s args args' k, inst false d s args args' k → ∀ Γ,
      RefPair O Ps P N R E T0 S Γ (.ADTType s args) (.ADTType s args') k)
    (hsort : ∀ s tps args args' ks, srt s tps → args.length = tps.length → args'.length = tps.length →
      ks.length = tps.length → noBags N (erase_all args) = true → (∀ (j : Nat) A A' k, args[j]? = some A →
        args'[j]? = some A' → ks[j]? = some k → RefPair O Ps P N R E T0 S [] A A' k) → ∀ Γ,
      RefPair O Ps P N R E T0 S Γ (.ADTType s args) (.ADTType s args') (.app s ks))
    {a d : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : RefTy N pos pred fn pi bag srt inst key a d Γ T T' k) : a = false → RefPair O Ps P N R E T0 S Γ T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  induction h with
  | @base a d Γ t k h =>
    intro ha
    subst ha
    obtain ⟨e, h⟩ := hpos t k h
    exact ⟨by rw [erase_enc], fun vars vars' v v' _ hr htv hv => h vars vars' v v' (by rwa [e] at hr) htv hv⟩
  | bag => exact fun h => by cases h
  | @resBag d Γ A A' i h hrf hb =>
    intro _
    obtain ⟨e, hw, h⟩ := hbag A A' i h
    refine ⟨by simp only [erase, erase_all, encTy, e], fun vars vars' v v' _ hr htv hv => ?_⟩
    obtain ⟨⟨w', hw', hE⟩, -⟩ := hr
    cases htv with
    | free hf => simp only [tidyFree, hrf] at hf; cases hf
    | @bag _ tps t ht =>
      obtain ⟨ws, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hE)
      match ws, q with
      | [t2], q =>
        simp only [equiv_values, Bool.and_eq_true] at q
        rw [← has_type_ev hT hE]
        exact sumTree_typed hB.toBaseCore h hw (fun fuel x y hx he => baseRef_eq hO hT hb fuel x y hx he) hw' hv rfl
          (ht.ev q.1) vars'
      | [], q | _ :: _ :: _, q => simp at q
  | @refine a d Γ t t' k x p p' _ hp ih =>
    intro ha
    have ih := ih ha
    refine ⟨by simpa only [erase] using ih.1, fun vars vars' v v' hΓ hr htv hv => ?_⟩
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
    have t1 := ih.2 vars vars' v v' hΓ (by simpa only [erase] using hr) htv.refine_inv h1
    obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
    rw [← has_type_ev hT hE] at t1 ⊢
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, hpred _ _ _ _ _ hp vars vars' v w' hΓ hw h2⟩
  | fn hf _ ih => exact fun _ => fnRef_pair hB hR hK hSo hF htot hFt hs ha (hfn _ _ _ _ _ _ hf) (ih rfl)
  | pi hf _ ih =>
    obtain ⟨h1, h2⟩ := hpi _ _ _ _ _ _ hf
    exact fun _ => piRef_pair hB hR hK hSo hF htot hFt hs ha h2 h1 (ih rfl)
  | @tupleCons a d Γ t t' ts ts' k ks _ _ ih ihr =>
    intro ha0
    have ih := ih ha0
    have ihr := ihr ha0
    have er := ihr.1
    simp only [erase, encTy, Ty.TupleType.injEq] at er
    refine ⟨by simp only [erase, erase_all, encTy, encTys, ih.1, er], fun vars vars' v v' hΓ hr htv hv => ?_⟩
    obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hr
    cases hw with
    | tupleCons r1 r2 =>
      obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases ys with
      | nil => simp at q
      | cons y ys =>
      simp only [equiv_values, Bool.and_eq_true] at q
      simp only [erase, erase_all, encTy, encTys] at hc
      have c := admissible_cons hc
      have ht := htv.tuple_inv
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.2 vars vars' _ _ hΓ ⟨⟨_, r1, q.1⟩, c.1⟩ ht.1 h1,
        ihr.2 vars vars' _ _ hΓ ⟨⟨_, r2, Inox.Equivalent.ev_tuple q.2⟩,
          by simpa only [erase, encTy] using c.2⟩ ht.2 h2⟩
  | inst h => exact fun ha => by subst ha; exact hinst _ _ _ _ _ h _
  | set _ _ ih => exact fun ha => setRef_pair hB.toBaseCore (ih ha)
  | map _ _ _ _ _ ih ih' => exact fun ha => mapRef_pair hB.toBaseCore (ih ha) (ih' ha)
  | sigmaLast _ ih => exact fun ha => sigmaLastRef_pair hB.toBaseCore (ih ha)
  | sigmaCons _ _ ih ihr => exact fun ha => sigmaConsRef_pair hB.toBaseCore (ih ha) (ihr ha)
  | sort hs hl hl' hk hn _ ih =>
    exact fun ha => hsort _ _ _ _ _ hs hl hl' hk hn (fun j A A' k h1 h2 h3 => ih j A A' k h1 h2 h3 ha) _

end

/-! ## Types of `RefTy` under substitutions of their type parameters -/

section Subst
open Inox.TypeSubst

theorem refSub_dsubsts (θ : Id → Option Ty) : ∀ ts : List Ty, dsubsts θ ts = ts.map (dsubst θ)
  | [] => rfl
  | t :: ts => by simp only [dsubsts, List.map_cons, refSub_dsubsts θ ts]

theorem refSub_param_ids (θ : Id → Option Ty) : ∀ ps : List Param, param_ids (psubst θ ps) = param_ids ps
  | [] => by simp [psubst, param_ids]
  | .Param x t :: ps => by simp [psubst, param_ids, refSub_param_ids θ ps]

/-- The variables in scope at the kinds that a substitution makes of theirs. -/
def KSub.scope (σ : KSub) (Γ : List (Id × Kind)) : List (Id × Kind) := Γ.map fun p => (p.1, σ.kind p.2)

theorem KSub.scope_append (σ : KSub) (Γ Δ : List (Id × Kind)) : σ.scope (Γ ++ Δ) = σ.scope Γ ++ σ.scope Δ := by
  simp [KSub.scope]

theorem KSub.scope_zip (σ : KSub) : ∀ (xs : List Id) (ks : List Kind), σ.scope (xs.zip ks) = xs.zip (ks.map σ.kind)
  | [], _ => by simp [KSub.scope]
  | _ :: _, [] => by simp [KSub.scope]
  | x :: xs, k :: ks => by simp [KSub.scope, List.zip_cons_cons, ← KSub.scope_zip σ xs ks]

variable (N : Names) (θ θ' : Id → Option Ty) (σ : KSub)

/-- What a substitution makes of the bases of `RefTy`: the instances of those of the declaration. -/
def SubPos (pos : Bool → Ty → Kind → Prop) (a : Bool) (t : Ty) (k : Kind) : Prop :=
  ∃ t0 k0, pos a t0 k0 ∧ t = dsubst θ t0 ∧ k = σ.kind k0

/-- The instances of the predicates of `RefTy`, in the scope and of the kinds that the substitution makes. -/
def SubPred (pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop) (Γ : List (Id × Kind)) (k : Kind) (x : Id)
    (p p' : Expr) : Prop :=
  ∃ Γ0 k0 p0 p0', pred Γ0 k0 x p0 p0' ∧ Γ = σ.scope Γ0 ∧ k = σ.kind k0 ∧ p = esubst θ p0 ∧ p' = esubst θ' p0'

/-- The instances of the types of functions of `RefTy`. -/
def SubFn (fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop) (Γ : List (Id × Kind))
    (ts ts' : List Ty) (u : Ty) (ks : List Kind) (k : Kind) : Prop :=
  ∃ Γ0 ts0 ts0' u0 ks0 k0, fn Γ0 ts0 ts0' u0 ks0 k0 ∧ Γ = σ.scope Γ0 ∧ ts = dsubsts θ ts0 ∧
    ts' = dsubsts θ' ts0' ∧ u = dsubst θ u0 ∧ ks = ks0.map σ.kind ∧ k = σ.kind k0

/-- The instances of the dependent types of functions of `RefTy`. -/
def SubPi (pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop) (Γ : List (Id × Kind))
    (ps ps' : List Param) (u : Ty) (ks : List Kind) (k : Kind) : Prop :=
  ∃ Γ0 ps0 ps0' u0 ks0 k0, pi Γ0 ps0 ps0' u0 ks0 k0 ∧ Γ = σ.scope Γ0 ∧ ps = psubst θ ps0 ∧
    ps' = psubst θ' ps0' ∧ u = dsubst θ u0 ∧ ks = ks0.map σ.kind ∧ k = σ.kind k0

/-- The instances of the bags of `RefTy`. -/
def SubBag (bag : Ty → Ty → Nat → Prop) (A A' : Ty) (i : Nat) : Prop :=
  ∃ A0 A0' i0, bag A0 A0' i0 ∧ A = dsubst θ A0 ∧ A' = dsubst θ' A0' ∧ i = σ.bag i0

/-- The instances of the sorts at type arguments of `RefTy`. -/
def SubInst (inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop) (a d : Bool) (s : Id) (args args' : List Ty)
    (k : Kind) : Prop :=
  ∃ args0 args0' k0, inst a d s args0 args0' k0 ∧ args = dsubsts θ args0 ∧ args' = dsubsts θ' args0' ∧ k = σ.kind k0

/-- The instances of the keys of maps of `RefTy`. -/
def SubKey (key : Kind → Ty → Prop) (k : Kind) (t : Ty) : Prop :=
  ∃ k0 A, key k0 (erase A) ∧ k = σ.kind k0 ∧ t = erase (dsubst θ A)

/-- **An instance of a type of `RefTy` is of `RefTy`**, with the instances of its parts, where the substitutions
`θ` of the input and `θ'` of the encoding agree with the encoding on the bases, and keep the types without bags and
the bags of refined elements. -/
theorem RefTy.subst {pos : Bool → Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop} {bag : Ty → Ty → Nat → Prop}
    {srt : Id → List Id → Prop} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop} {key : Kind → Ty → Prop}
    (hE : ∀ a t k, pos a t k → dsubst θ' (encTy N t) = encTy N (dsubst θ t))
    (hnb : ∀ A, noBag N (erase A) = true → noBag N (erase (dsubst θ A)) = true)
    (hrf : ∀ A, Inox.Input.tyEq (erase A) A = false → Inox.Input.tyEq (erase (dsubst θ A)) (dsubst θ A) = false)
    (hbr : ∀ A', baseRef A' = true → baseRef (dsubst θ' A') = true)
    {a d : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : RefTy N pos pred fn pi bag srt inst key a d Γ T T' k) :
    RefTy N (SubPos θ σ pos) (SubPred θ θ' σ pred) (SubFn θ θ' σ fn) (SubPi θ θ' σ pi) (SubBag θ θ' σ bag) srt
      (SubInst θ θ' σ inst) (SubKey θ σ key) a d (σ.scope Γ) (dsubst θ T) (dsubst θ' T') (σ.kind k) := by
  have hnbs : ∀ args : List Ty, noBags N (erase_all args) = true →
      noBags N (erase_all (dsubsts θ args)) = true := by
    intro args
    induction args with
    | nil => simp [dsubsts, erase_all, noBags]
    | cons t ts ih =>
      simp only [dsubsts, erase_all, noBags, Bool.and_eq_true]
      exact fun h => ⟨hnb t h.1, ih h.2⟩
  induction h with
  | @base a d Γ t k h =>
    rw [hE a t k h]
    exact .base ⟨t, k, h, rfl, rfl⟩
  | @bag d Γ A A' i h =>
    simp only [dsubst, dsubsts, KSub.kind_bag]
    exact .bag ⟨A, A', i, h, rfl, rfl, rfl⟩
  | @resBag d Γ A A' i h hr hb =>
    simp only [dsubst, dsubsts, KSub.kind_bag]
    exact .resBag ⟨A, A', i, h, rfl, rfl, rfl⟩ (hrf A hr) (hbr A' hb)
  | @refine a d Γ t t' k x p p' _ hp ih =>
    simp only [dsubst]
    exact .refine ih ⟨Γ, k, p, p', hp, rfl, rfl, rfl, rfl⟩
  | @fn a d Γ ts ts' u u' ks k hf _ ih =>
    simp only [dsubst, KSub.kind_fn]
    exact .fn ⟨Γ, ts, ts', u, ks, k, hf, rfl, rfl, rfl, rfl, rfl, rfl⟩ ih
  | @pi a d Γ ps ps' u u' ks k hf _ ih =>
    simp only [dsubst, KSub.kind_fn]
    refine .pi ⟨Γ, ps, ps', u, ks, k, hf, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    rw [refSub_param_ids, ← KSub.scope_zip, ← KSub.scope_append]
    exact ih
  | tupleCons _ _ ih ihr =>
    simp only [dsubst, dsubsts, KSub.kind_tuple, List.map_cons] at ihr ⊢
    exact .tupleCons ih ihr
  | set _ hn ih =>
    simp only [dsubst, KSub.kind_set]
    exact .set ih (hnb _ hn)
  | @map a d Γ A A' B B' kk kv _ _ hn hn' hkk ih ih' =>
    simp only [dsubst, KSub.kind_map]
    exact .map ih ih' (hnb _ hn) (hnb _ hn') ⟨kk, A, hkk, rfl, rfl⟩
  | sigmaLast _ ih =>
    simp only [dsubst, psubst, KSub.kind_tuple, List.map_cons, List.map_nil] at ih ⊢
    exact .sigmaLast ih
  | sigmaCons _ _ ih ihr =>
    simp only [dsubst, psubst, KSub.kind_tuple, List.map_cons, KSub.scope, List.map_cons] at ih ihr ⊢
    exact .sigmaCons ih ihr
  | @sort a d Γ s tps args args' ks hs hl hl' hk hn _ ih =>
    simp only [dsubst, KSub.kind_app]
    refine .sort hs (by rw [refSub_dsubsts, List.length_map, hl]) (by rw [refSub_dsubsts, List.length_map, hl'])
      (by rw [List.length_map, hk]) (hnbs args hn) fun j A A' k h1 h2 h3 => ?_
    rw [refSub_dsubsts, List.getElem?_map] at h1 h2
    rw [List.getElem?_map] at h3
    obtain ⟨A0, e1, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨A0', e2, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨k0, e3, rfl⟩ := Option.map_eq_some_iff.1 h3
    exact ih j A0 A0' k0 e1 e2 e3
  | @inst a d Γ s args args' k h =>
    simp only [dsubst]
    exact .inst ⟨args, args', k, h, rfl, rfl, rfl⟩

end Subst

section EncSubst
open Inox.TypeSubst
variable {N : Names} {θ θ' : Id → Option Ty}

mutual
/-- On types without refinements, substituting the encodings of types in the encoding of a type is encoding the type
where the types are substituted. -/
theorem dsubst_encTy (hθ : ∀ a, θ' a = (θ a).map (encTy N)) :
    ∀ t : Ty, erase t = t → dsubst θ' (encTy N t) = encTy N (dsubst θ t)
  | .TypeParameter a, _ => by
    simp only [encTy, dsubst, hθ a]
    cases θ a <;> rfl
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [encTy, dsubst, dsubsts_encTys hθ ts h]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    simp only [encTy, dsubst, dsubst_encTy hθ u h]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    simp only [encTy, dsubst, dsubsts, dsubst_encTy hθ u h]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    simp only [encTy, dsubst, dsubst_encTy hθ u h.1, dsubst_encTy hθ w h.2]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    simp only [encTy, dsubst, dsubsts_encTys hθ ts h.1, dsubst_encTy hθ u h.2]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    simp only [encTy, dsubst, dsubsts_encTys hθ ts h]
  | .RefinementType x u p, h => by
    simp only [erase] at h
    exact absurd h (erase_ne_ref _ _ _ _)
  | .PiType _ _, h => by simp [erase] at h
  | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by simp only [encTy, dsubst]
/-- `dsubst_encTy` of each type. -/
theorem dsubsts_encTys (hθ : ∀ a, θ' a = (θ a).map (encTy N)) :
    ∀ ts : List Ty, erase_all ts = ts → dsubsts θ' (encTys N ts) = encTys N (dsubsts θ ts)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [encTys, dsubsts, dsubst_encTy hθ t h.1, dsubsts_encTys hθ ts h.2]
end

end EncSubst

section KeepSubst
open Inox.TypeSubst
variable {N : Names} {θ : Id → Option Ty}

theorem noBags_append_types (b : Ty) : ∀ ts : List Ty, noBags N (append_types ts [b]) = (noBags N ts && noBag N b)
  | [] => by simp [append_types, noBags]
  | t :: ts => by simp only [append_types, noBags, noBags_append_types b ts, Bool.and_assoc]

mutual
/-- Substituting types without bags keeps types without bags, once refinements are erased. -/
theorem noBag_erase_dsubst (hθ : ∀ a u, θ a = some u → noBag N (erase u) = true) :
    ∀ A : Ty, noBag N (erase A) = true → noBag N (erase (dsubst θ A)) = true
  | .TypeParameter a, h => by
    simp only [dsubst]
    cases e : θ a with
    | some u => exact hθ a u e
    | none => exact h
  | .TupleType ts, h => by
    simp only [erase, noBag, dsubst] at h ⊢; exact noBags_erase_dsubsts hθ ts h
  | .SetType u, h => by
    simp only [erase, noBag, dsubst] at h ⊢; exact noBag_erase_dsubst hθ u h
  | .BagType u, h => by
    simp only [erase, noBag, dsubst] at h ⊢; exact noBag_erase_dsubst hθ u h
  | .MapType u w, h => by
    simp only [erase, noBag, dsubst, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_erase_dsubst hθ u h.1, noBag_erase_dsubst hθ w h.2⟩
  | .FunctionType ts u, h => by
    simp only [erase, noBag, dsubst, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_erase_dsubsts hθ ts h.1, noBag_erase_dsubst hθ u h.2⟩
  | .ADTType s ts, h => by
    simp only [erase, noBag, dsubst, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_erase_dsubsts hθ ts h.2⟩
  | .RefinementType x u p, h => by
    simp only [erase, dsubst] at h ⊢; exact noBag_erase_dsubst hθ u h
  | .PiType ps u, h => by
    simp only [erase, noBag, dsubst, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_erase_psubst hθ ps h.1, noBag_erase_dsubst hθ u h.2⟩
  | .SigmaType ps u, h => by
    simp only [erase, noBag, dsubst, noBags_append_types, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_erase_psubst hθ ps h.1, noBag_erase_dsubst hθ u h.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h => by simpa only [dsubst] using h
theorem noBags_erase_dsubsts (hθ : ∀ a u, θ a = some u → noBag N (erase u) = true) :
    ∀ ts : List Ty, noBags N (erase_all ts) = true → noBags N (erase_all (dsubsts θ ts)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, dsubsts, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_erase_dsubst hθ t h.1, noBags_erase_dsubsts hθ ts h.2⟩
theorem noBags_erase_psubst (hθ : ∀ a u, θ a = some u → noBag N (erase u) = true) :
    ∀ ps : List Param, noBags N (erase_params ps) = true → noBags N (erase_params (psubst θ ps)) = true
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [erase_params, psubst, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_erase_dsubst hθ t h.1, noBags_erase_psubst hθ ps h.2⟩
end

mutual
/-- A substitution keeps refinements and dependent types: where the instance is without them, so is the type. -/
theorem erase_of_dsubst : ∀ A : Ty, erase (dsubst θ A) = dsubst θ A → erase A = A
  | .TypeParameter a, _ => rfl
  | .TupleType ts, h => by
    simp only [dsubst, erase, Ty.TupleType.injEq] at h ⊢; exact erase_all_of_dsubsts ts h
  | .SetType u, h => by
    simp only [dsubst, erase, Ty.SetType.injEq] at h ⊢; exact erase_of_dsubst u h
  | .BagType u, h => by
    simp only [dsubst, erase, Ty.BagType.injEq] at h ⊢; exact erase_of_dsubst u h
  | .MapType u w, h => by
    simp only [dsubst, erase, Ty.MapType.injEq] at h ⊢; exact ⟨erase_of_dsubst u h.1, erase_of_dsubst w h.2⟩
  | .FunctionType ts u, h => by
    simp only [dsubst, erase, Ty.FunctionType.injEq] at h ⊢; exact ⟨erase_all_of_dsubsts ts h.1, erase_of_dsubst u h.2⟩
  | .ADTType s ts, h => by
    simp only [dsubst, erase, Ty.ADTType.injEq, true_and] at h ⊢; exact erase_all_of_dsubsts ts h
  | .RefinementType x u p, h => by
    simp only [dsubst, erase] at h; exact absurd h (erase_ne_ref _ _ _ _)
  | .PiType _ _, h => by simp [dsubst, erase] at h
  | .SigmaType _ _, h => by simp [dsubst, erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem erase_all_of_dsubsts : ∀ ts : List Ty, erase_all (dsubsts θ ts) = dsubsts θ ts → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [dsubsts, erase_all, List.cons.injEq] at h ⊢
    exact ⟨erase_of_dsubst t h.1, erase_all_of_dsubsts ts h.2⟩
end

/-- `erase_of_dsubst` for the check of `RefTy.resBag`. -/
theorem tyEq_erase_dsubst {A : Ty} (h : Inox.Input.tyEq (erase A) A = false) :
    Inox.Input.tyEq (erase (dsubst θ A)) (dsubst θ A) = false := by
  cases e : Inox.Input.tyEq (erase (dsubst θ A)) (dsubst θ A)
  · rfl
  · have := erase_of_dsubst A (Inox.Input.tyEq_eq e)
    rw [this] at h
    rw [← h]
    exact (tyBeq_refl A).symm

/-- Substitutions keep the refined integers, Booleans and bit-vectors. -/
theorem baseRef_dsubst : ∀ {A : Ty}, baseRef A = true → baseRef (dsubst θ A) = true
  | .RefinementType _ t _, h => by simp only [baseRef, dsubst] at h ⊢; exact baseRef_dsubst h
  | .IntegerType, _ | .BooleanType, _ | .BVType _ _, _ => rfl

end KeepSubst

section IdSubst
open Inox.TypeSubst
variable {σ : Id → Option Ty}

mutual
theorem dsubst_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ t : Ty, dsubst σ t = t
  | .TypeParameter x => by
    simp only [dsubst]
    rcases hσ x with e | e <;> simp [e]
  | .TupleType ts => by simp only [dsubst, dsubsts_idS hσ ts]
  | .SetType u => by simp only [dsubst, dsubst_idS hσ u]
  | .BagType u => by simp only [dsubst, dsubst_idS hσ u]
  | .MapType u w => by simp only [dsubst, dsubst_idS hσ u, dsubst_idS hσ w]
  | .FunctionType ts u => by simp only [dsubst, dsubsts_idS hσ ts, dsubst_idS hσ u]
  | .ADTType s ts => by simp only [dsubst, dsubsts_idS hσ ts]
  | .RefinementType x b p => by simp only [dsubst, dsubst_idS hσ b, esubst_idS hσ p]
  | .PiType ps u => by simp only [dsubst, psubst_idS hσ ps, dsubst_idS hσ u]
  | .SigmaType ps u => by simp only [dsubst, psubst_idS hσ ps, dsubst_idS hσ u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by simp only [dsubst]
theorem dsubsts_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ ts : List Ty, dsubsts σ ts = ts
  | [] => rfl
  | t :: ts => by simp only [dsubsts, dsubst_idS hσ t, dsubsts_idS hσ ts]
theorem psubst_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ ps : List Param, psubst σ ps = ps
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, dsubst_idS hσ t, psubst_idS hσ ps]
theorem epsubst_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ es : List ExprPair, epsubst σ es = es
  | [] => rfl
  | .ExprPair a b :: es => by simp only [epsubst, esubst_idS hσ a, esubst_idS hσ b, epsubst_idS hσ es]
theorem esubsts_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ es : List Expr, esubsts σ es = es
  | [] => rfl
  | e :: es => by simp only [esubsts, esubst_idS hσ e, esubsts_idS hσ es]
theorem esubst_idS (hσ : ∀ x, σ x = none ∨ σ x = some (.TypeParameter x)) : ∀ e : Expr, esubst σ e = e
  | .Assume x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Variable x0 => by simp only [esubst]
  | .Let x0 x1 x2 => by simp only [esubst, esubst_idS hσ x1, esubst_idS hσ x2]
  | .Application x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubsts_idS hσ x1]
  | .Lambda x0 x1 => by simp only [esubst, psubst_idS hσ x0, esubst_idS hσ x1]
  | .Forall x0 x1 => by simp only [esubst, psubst_idS hσ x0, esubst_idS hσ x1]
  | .UninterpretedCall x0 x1 x2 => by simp only [esubst, dsubsts_idS hσ x1, esubsts_idS hσ x2]
  | .Error => by simp only [esubst]
  | .FunctionInvocation x0 x1 x2 => by simp only [esubst, dsubsts_idS hσ x1, esubsts_idS hσ x2]
  | .IfExpr x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .CharLiteral x0 => by simp only [esubst]
  | .BVLiteral x0 x1 x2 => by simp only [esubst]
  | .IntegerLiteral x0 => by simp only [esubst]
  | .FractionLiteral x0 x1 => by simp only [esubst]
  | .FPLiteral x0 x1 x2 => by simp only [esubst]
  | .BooleanLiteral x0 => by simp only [esubst]
  | .StringLiteral x0 => by simp only [esubst]
  | .UnitLiteral => by simp only [esubst]
  | .RoundNearestTiesToEven => by simp only [esubst]
  | .RoundNearestTiesToAway => by simp only [esubst]
  | .RoundTowardPositive => by simp only [esubst]
  | .RoundTowardNegative => by simp only [esubst]
  | .RoundTowardZero => by simp only [esubst]
  | .ADT x0 x1 x2 => by simp only [esubst, dsubsts_idS hσ x1, esubsts_idS hσ x2]
  | .IsConstructor x0 x1 => by simp only [esubst, esubst_idS hσ x0]
  | .ADTSelector x0 x1 => by simp only [esubst, esubst_idS hσ x0]
  | .Equals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .And x0 => by simp only [esubst, esubsts_idS hσ x0]
  | .Or x0 => by simp only [esubst, esubsts_idS hσ x0]
  | .Implies x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Not x0 => by simp only [esubst, esubst_idS hσ x0]
  | .StringConcat x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .SubString x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .StringLength x0 => by simp only [esubst, esubst_idS hσ x0]
  | .Plus x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Minus x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .UMinus x0 => by simp only [esubst, esubst_idS hσ x0]
  | .Times x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Division x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Remainder x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Modulo x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .LessThan x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .GreaterThan x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .LessEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .GreaterEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVNot x0 => by simp only [esubst, esubst_idS hσ x0]
  | .BVAnd x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVOr x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVXor x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVShiftLeft x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVAShiftRight x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVLShiftRight x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BVNarrowingCast x0 x1 => by simp only [esubst, esubst_idS hσ x0]
  | .BVWideningCast x0 x1 => by simp only [esubst, esubst_idS hσ x0]
  | .BVUnsignedToSigned x0 => by simp only [esubst, esubst_idS hσ x0]
  | .BVSignedToUnsigned x0 => by simp only [esubst, esubst_idS hσ x0]
  | .BVToInt x0 => by simp only [esubst, esubst_idS hσ x0]
  | .IntToBV x0 x1 x2 => by simp only [esubst, esubst_idS hσ x2]
  | .FPEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPAdd x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .FPSub x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .FPUMinus x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2, esubst_idS hσ x3]
  | .FPMul x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .FPDiv x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .FPAbs x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPMax x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPMin x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPRound x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .Sqrt x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPCast x0 x1 x2 x3 => by simp only [esubst, esubst_idS hσ x2, esubst_idS hσ x3]
  | .FPFromBinary x0 x1 x2 => by simp only [esubst, esubst_idS hσ x2]
  | .FPToBV x0 x1 x2 x3 => by simp only [esubst, esubst_idS hσ x2, esubst_idS hσ x3]
  | .FPToReal x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPLessThan x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPGreaterThan x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPLessEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPGreaterEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FPIsZero x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsInfinite x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsNaN x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsNegative x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsPositive x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsNormal x0 => by simp only [esubst, esubst_idS hσ x0]
  | .FPIsSubnormal x0 => by simp only [esubst, esubst_idS hσ x0]
  | .Tuple x0 => by simp only [esubst, esubsts_idS hσ x0]
  | .TupleSelect x0 x1 => by simp only [esubst, esubst_idS hσ x0]
  | .FiniteSet x0 x1 => by simp only [esubst, esubsts_idS hσ x0, dsubst_idS hσ x1]
  | .SetAdd x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .ElementOfSet x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .SubsetOf x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .SetIntersection x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .SetUnion x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .SetDifference x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FiniteBag x0 x1 => by simp only [esubst, epsubst_idS hσ x0, dsubst_idS hσ x1]
  | .BagAdd x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .MultiplicityInBag x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BagIntersection x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BagUnion x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .BagDifference x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .FiniteMap x0 x1 x2 x3 => by simp only [esubst, epsubst_idS hσ x0, esubst_idS hσ x1, dsubst_idS hσ x2, dsubst_idS hσ x3]
  | .MapApply x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .MapUpdated x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .MapMerge x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .PropAnd x0 => by simp only [esubst, esubsts_idS hσ x0]
  | .PropOr x0 => by simp only [esubst, esubsts_idS hσ x0]
  | .PropImplies x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .PropNot x0 => by simp only [esubst, esubst_idS hσ x0]
  | .PropEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .PropIf x0 x1 x2 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1, esubst_idS hσ x2]
  | .PropAssume x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .ExtEquals x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .ExtElementOfSet x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
  | .ExtSubsetOf x0 x1 => by simp only [esubst, esubst_idS hσ x0, esubst_idS hσ x1]
end

theorem lookup_zip_tparams : ∀ (xs : List Id) (x : Id),
    (xs.zip (xs.map Ty.TypeParameter)).lookup x = none ∨
      (xs.zip (xs.map Ty.TypeParameter)).lookup x = some (.TypeParameter x)
  | [], _ => .inl rfl
  | y :: ys, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases e : x = y
    · subst e; simp
    · have e' : (x == y) = false := by simpa using e
      simp only [e']
      exact lookup_zip_tparams ys x

/-- The instance of a type at its type parameters is the type. -/
theorem dsubst_tparams (xs : List Id) (T : Ty) :
    dsubst (fun a => (xs.zip (xs.map Ty.TypeParameter)).lookup a) T = T :=
  dsubst_idS (fun x => lookup_zip_tparams xs x) T

end IdSubst

section Inst
open Inox.TypeSubst
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- **An instance of a type of `RefTy` outside of arguments goes to the instance of its encoding**: where the
substitution `θ'` of the encoding is the encodings of the types of `θ`, which have no bags, and the instances of the
parts of the type go to their encodings (`refTy_pair`), at the kinds that `σ` makes of theirs. -/
theorem refTy_pair_inst {pos : Bool → Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop} {bag : Ty → Ty → Nat → Prop}
    {srt : Id → List Id → Prop} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop} {key : Kind → Ty → Prop}
    {θ θ' : Id → Option Ty} {σ : KSub} (hθ : ∀ a, θ' a = (θ a).map (encTy N))
    (hθb : ∀ a u, θ a = some u → noBag N (erase u) = true) (hpe : ∀ a t k, pos a t k → erase t = t)
    (hpos : ∀ t k, SubPos θ σ pos false t k → erase t = t ∧ PosPair O Ps P N R E T0 S t k)
    (hpred : ∀ Γ k x p p', SubPred θ θ' σ pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.holds Ps (.Env [] (.Binding x v :: vars)) p = true →
        O.holds P (.Env [] (.Binding x v' :: vars')) p' = true)
    (hfn : ∀ Γ ts ts' u ks k, SubFn θ θ' σ fn Γ ts ts' u ks k → FnPairEnc O Ps P N R E T0 S Γ (.FunctionType ts u)
      (erase_all ts) (erase_all ts') (HaveQ Ps ts) (HaveQ P ts') u ks k)
    (hpi : ∀ Γ ps ps' u ks k, SubPi θ θ' σ pi Γ ps ps' u ks k → param_ids ps' = param_ids ps ∧
      FnPairEnc O Ps P N R E T0 S Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps')
        u ks k)
    (hbag : ∀ A A' i, SubBag θ θ' σ bag A A' i → erase A' = encTy N (erase A) ∧
      (∀ x, O.WF (.has_type P (.Env [] []) x A')) ∧
        TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i))
    (hinst : ∀ d s args args' k, SubInst θ θ' σ inst false d s args args' k → ∀ Γ,
      RefPair O Ps P N R E T0 S Γ (.ADTType s args) (.ADTType s args') k)
    (hsort : ∀ s tps args args' ks, srt s tps → args.length = tps.length → args'.length = tps.length →
      ks.length = tps.length → noBags N (erase_all args) = true → (∀ (j : Nat) A A' k, args[j]? = some A →
        args'[j]? = some A' → ks[j]? = some k → RefPair O Ps P N R E T0 S [] A A' k) → ∀ Γ,
      RefPair O Ps P N R E T0 S Γ (.ADTType s args) (.ADTType s args') (.app s ks))
    {d : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : RefTy N pos pred fn pi bag srt inst key false d Γ T T' k) :
    RefPair O Ps P N R E T0 S (σ.scope Γ) (dsubst θ T) (dsubst θ' T') (σ.kind k) :=
  refTy_pair hB hR hK hSo hF htot hFt hs ha hpos hpred hfn hpi hbag hinst hsort
    (RefTy.subst N θ θ' σ (fun a t k ht => dsubst_encTy hθ t (hpe a t k ht)) (noBag_erase_dsubst hθb)
      (fun _ h => tyEq_erase_dsubst h) (fun _ h => baseRef_dsubst h) h) rfl

end Inst

end Inox.Encoded
