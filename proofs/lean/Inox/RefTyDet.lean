/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefBack
public import Inox.SortClosDet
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
# The types with refinements whose values correspond in both directions

The values of the types of `RefTy` and those of what the encoder makes of these correspond in both directions
(`refTy_det`): of functions with refined parameters and results (`fn_refDet`, `pi_refDet`), of bags of refined elements, and of sets, maps, tuples and dependent
tuples where those of their parts do.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- The sets of a type and those of its encoding correspond where the elements do. -/
theorem set_refDet (hR : O.Respects) {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (hn : noBag N (erase A) = true)
    (hE : RefEncAt O Ps P N R E T0 S m a Γ A A' k) (h : RefDetAt O Ps P N R E T0 S m a Γ A A' k) :
    RefDetAt O Ps P N R E T0 S m a Γ (.SetType A) (.SetType A') (.set k) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨fun vars vars' v' hm hΓ => wfc_setType hT fun t xs e x hx => h.wf vars vars' x ((e ▸ hm).set hx) hΓ,
    fun hA vars vars' v hm hΓ => wfc_setType hT fun t xs e x hx => h.wfS hA vars vars' x ((e ▸ hm).set hx) hΓ,
    fun ha0 vars vars' v v' hm hΓ ⟨w', hr, q⟩ hc hv => ?_, fun vars vars' v' hm hΓ hv => ?_, fun vars v hm hv => ?_,
    fun vars' v' hm hv => ?_⟩
  · rw [← has_type_ev hT q] at hv
    simp only [erase] at hc
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    obtain ⟨_, _, e, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x hx1 => ?_, (distinct_rel hB hx).2 hd⟩
    · simp only [env_types, res]
      rw [admissible_set_type hc, erase_erase]
    · obtain ⟨x', hx', r⟩ := hx.left' x hx1
      exact h.back ha0 vars vars' x x' (hm.set hx1) hΓ r.toE (admissible_set hc x hx1) (ha x' hx')
  · obtain ⟨b, xs', rfl, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb
    obtain ⟨xs, ys', hr, q, hx⟩ := each_decode fun x' h1 => h.exist vars vars' x' (hm.set h1) hΓ (ha x' h1)
    obtain ⟨u, hu, ht⟩ := tyEnc_left (N := N) (erase A) b (by rw [hb, hE.erased, erase_erase]) (by rwa [erase_erase])
    have q' : equiv_value (.SetV b ys') (.SetV b xs') = true := Inox.Equivalent.ev_set q
    rw [← has_type_ev hT q'] at hv
    obtain ⟨_, _, e, -, -, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    refine ⟨.SetV u xs, ⟨_, rel_set hr ht, q'⟩, (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, hx, (distinct_rel hB hr).2 hd⟩⟩
    simp only [env_types, res]
    rw [hu, erase_erase]
  · obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb
    simp only [erase]
    exact admissible_set_of hO hR (by rw [hb, erase_erase]) hd fun x h1 => h.adm vars x (hm.set h1) (hx x h1)
  · obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb
    simp only [erase, encTy]
    exact admissible_set_of hO hR (by rw [hb, hE.erased, erase_enc, erase_erase]) hd fun x h1 =>
      h.admP vars' x (hm.set h1) (hx x h1)

/-- The maps of a type and those of its encoding correspond where the keys and values do. -/
theorem map_refDet (hR : O.Respects) {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind}
    (hn : noBag N (erase A) = true) (hn' : noBag N (erase B) = true)
    (hkk : S.keyTy (fun i T => T = T0 i) kk (erase A))
    (hE : RefEncAt O Ps P N R E T0 S m a Γ A A' kk) (hE' : RefEncAt O Ps P N R E T0 S m a Γ B B' kv)
    (h : RefDetAt O Ps P N R E T0 S m a Γ A A' kk) (h' : RefDetAt O Ps P N R E T0 S m a Γ B B' kv) :
    RefDetAt O Ps P N R E T0 S m a Γ (.MapType A B) (.MapType A' B') (.map kk kv) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨fun vars vars' v' hm hΓ => wfc_mapType hT fun t u xs d e =>
      ⟨h'.wf vars vars' d (e ▸ hm).map.1 hΓ, fun k w h1 => ⟨h.wf vars vars' k ((e ▸ hm).map.2 k w h1).1 hΓ,
        h'.wf vars vars' w ((e ▸ hm).map.2 k w h1).2 hΓ⟩⟩,
    fun hA vars vars' v hm hΓ => wfc_mapType hT fun t u xs d e =>
      ⟨h'.wfS hA vars vars' d (e ▸ hm).map.1 hΓ, fun k w h1 => ⟨h.wfS hA vars vars' k ((e ▸ hm).map.2 k w h1).1 hΓ,
        h'.wfS hA vars vars' w ((e ▸ hm).map.2 k w h1).2 hΓ⟩⟩,
    fun ha0 vars vars' v v' hm hΓ ⟨w', hr, q⟩ hc hv => ?_, fun vars vars' v' hm hΓ hv => ?_, fun vars v hm hv => ?_,
    fun vars' v' hm hv => ?_⟩
  · rw [← has_type_ev hT q] at hv
    simp only [erase] at hc
    obtain ⟨t, t', u, u', xs, xs', d, d', rfl, rfl, hx, hd, ht, hu⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, -, -, td, ha, hn⟩ := (map_typed_iff hO hT).1 hv
    cases e
    obtain ⟨cd, cx⟩ := admissible_map hc
    obtain ⟨c1, c2⟩ := admissible_map_type hc
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_, h'.back ha0 vars vars' d d' hm.map.1 hΓ hd.toE cd td,
      fun k w h1 => ?_, (distinct_rel hB hx.keys).2 hn⟩
    · simp only [env_types, res]; rw [c1, erase_erase]
    · simp only [env_types, res]; rw [c2, erase_erase]
    · obtain ⟨⟨k', w'⟩, hm1, r⟩ := hx.left' _ h1
      exact ⟨h.back ha0 vars vars' k k' (hm.map.2 k w h1).1 hΓ r.1.toE (cx k w h1).1 (ha k' w' hm1).1,
        h'.back ha0 vars vars' w w' (hm.map.2 k w h1).2 hΓ r.2.toE (cx k w h1).2 (ha k' w' hm1).2⟩
  · obtain ⟨b, c, xs', d', rfl, hb, hc, td, ha, -⟩ := (map_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb hc
    obtain ⟨xs, ys', hr, q, hx⟩ := entries_decode fun k' w' h1 =>
      ⟨h.exist vars vars' k' (hm.map.2 k' w' h1).1 hΓ (ha k' w' h1).1,
        h'.exist vars vars' w' (hm.map.2 k' w' h1).2 hΓ (ha k' w' h1).2⟩
    obtain ⟨d, ⟨e', rd, qd⟩, td⟩ := h'.exist vars vars' d' hm.map.1 hΓ td
    obtain ⟨u, hu, ht⟩ := tyEnc_left (N := N) (erase A) b (by rw [hb, hE.erased, erase_erase]) (by rwa [erase_erase])
    obtain ⟨u2, hu2, ht2⟩ := tyEnc_left (N := N) (erase B) c (by rw [hc, hE'.erased, erase_erase])
      (by rwa [erase_erase])
    have q' : equiv_value (.MapV b c ys' e') (.MapV b c xs' d') = true := Inox.Equivalent.ev_map q qd
    rw [← has_type_ev hT q'] at hv
    obtain ⟨_, _, _, _, e, -, -, -, -, hd⟩ := (map_typed_iff hO hT).1 hv
    cases e
    refine ⟨.MapV u u2 xs d, ⟨_, rel_map hr rd ht ht2 (by rw [hu, erase_erase]; exact hkk), q'⟩,
      (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_, td, hx, (distinct_rel hB hr.keys).2 hd⟩⟩
    · simp only [env_types, res]; rw [hu, erase_erase]
    · simp only [env_types, res]; rw [hu2, erase_erase]
  · obtain ⟨b, c, xs, d, rfl, hb, hc, td, hx, hd⟩ := (map_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb hc
    simp only [erase]
    exact admissible_map_of hO hR (by rw [hb, erase_erase]) (by rw [hc, erase_erase]) hd (h'.adm vars d hm.map.1 td)
      fun k w h1 => ⟨h.adm vars k (hm.map.2 k w h1).1 (hx k w h1).1, h'.adm vars w (hm.map.2 k w h1).2 (hx k w h1).2⟩
  · obtain ⟨b, c, xs, d, rfl, hb, hc, td, hx, hd⟩ := (map_typed_iff hO hT).1 hv
    simp only [env_types, res] at hb hc
    simp only [erase, encTy]
    exact admissible_map_of hO hR (by rw [hb, hE.erased, erase_enc, erase_erase])
      (by rw [hc, hE'.erased, erase_enc, erase_erase]) hd (h'.admP vars' d hm.map.1 td)
      fun k w h1 => ⟨h.admP vars' k (hm.map.2 k w h1).1 (hx k w h1).1,
        h'.admP vars' w (hm.map.2 k w h1).2 (hx k w h1).2⟩

/-- Dependent tuples of one component correspond where it does. -/
theorem sigmaLast_refDet {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefDetAt O Ps P N R E T0 S m a Γ U U' k) :
    RefDetAt O Ps P N R E T0 S m a Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k]) := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨fun vars vars' v' hm hΓ => wfc_sigmaNil hT fun u us e =>
      h.wf vars vars' u (e ▸ hm).cons.1 hΓ,
    fun hA vars vars' v hm hΓ => wfc_sigmaNil hT fun u us e => h.wfS hA vars vars' u (e ▸ hm).cons.1 hΓ,
    fun ha0 vars vars' v v' hm hΓ ⟨w', hr, q⟩ hc hv => ?_, fun vars vars' v' hm hΓ hv => ?_, fun vars v hm hv => ?_,
    fun vars' v' hm hv => ?_⟩
  · obtain ⟨u', rfl, t⟩ := (sigma_nil_typed_iff hO hT).1 hv
    simp only [erase, erase_params, append_types] at hc
    cases hr with
    | tupleCons a1 a2 =>
      cases a2
      simp only [equiv_value, equiv_values, Bool.and_eq_true] at q
      exact (sigma_nil_typed_iff hO hT).2 ⟨_, rfl, h.back ha0 vars vars' _ _ hm.cons.1 hΓ ⟨_, a1, q.1⟩ (admissible_cons hc).1 t⟩
  · obtain ⟨u', rfl, t⟩ := (sigma_nil_typed_iff hO hT).1 hv
    obtain ⟨u, ⟨w, r, q⟩, tu⟩ := h.exist vars vars' u' hm.cons.1 hΓ t
    exact ⟨.TupleV [u], ⟨_, .tupleCons r .tupleNil, Inox.Equivalent.ev_tuple
      (show equiv_values [w] [u'] = true by simp [q])⟩, (sigma_nil_typed_iff hO hT).2 ⟨u, rfl, tu⟩⟩
  · obtain ⟨u, rfl, t⟩ := (sigma_nil_typed_iff hO hT).1 hv
    simp only [erase, erase_params, append_types]
    exact admissible_tuple (h.adm vars _ hm.cons.1 t) admissible_empty
  · obtain ⟨u, rfl, t⟩ := (sigma_nil_typed_iff hO hT).1 hv
    simp only [erase, erase_params, append_types, encTy, encTys]
    exact admissible_tuple (h.admP vars' _ hm.cons.1 t) admissible_empty

/-- Dependent tuples correspond where their first component does, and the others in its scope. -/
theorem sigmaCons_refDet {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
    {ks : List Kind} (hE : RefEncAt O Ps P N R E T0 S m a Γ A A' k) (h : RefDetAt O Ps P N R E T0 S m a Γ A A' k)
    (hr : RefDetAt O Ps P N R E T0 S m a ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
    RefDetAt O Ps P N R E T0 S m a Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U')
      (.tuple (k :: ks)) := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨fun vars vars' v' hm hΓ => wfc_sigmaCons hT fun w' us e =>
      ⟨h.wf vars vars' w' (e ▸ hm).cons.1 hΓ, fun tw => ?_⟩,
    fun hA vars vars' v hm hΓ => wfc_sigmaCons hT fun w us e =>
      ⟨h.wfS hA vars vars' w (e ▸ hm).cons.1 hΓ, fun tw => ?_⟩,
    fun ha0 vars vars' v v' hm hΓ ⟨w', r0, q⟩ hc hv => ?_, fun vars vars' v' hm hΓ hv => ?_, fun vars v hm hv => ?_,
    fun vars' v' hm hv => ?_⟩
  · subst e
    obtain ⟨w, r, -⟩ := h.exist vars vars' w' hm.cons.1 hΓ tw
    exact hr.wf _ _ _ hm.cons.2 (hΓ.cons x r)
  · subst e
    obtain ⟨w1, v1, q, r, -⟩ := hE.fwd vars vars' w hm.cons.1 hΓ tw
    exact wfc_sq hT (sq_envEV (envEV_cons (envEV_refl vars) x (Inox.Equivalent.eqv_symm q)) Ps [] _ _)
      (hr.wfS hA _ _ _ hm.cons.2 (hΓ.cons x r.toE))
  · obtain ⟨a', as', rfl, t1, t2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    simp only [erase, erase_params, append_types] at hc hr
    cases r0 with
    | tupleCons a1 a2 =>
      simp only [equiv_value, equiv_values, Bool.and_eq_true] at q
      have c := admissible_cons hc
      exact (sigma_cons_typed_iff hO hT).2 ⟨_, _, rfl, h.back ha0 vars vars' _ _ hm.cons.1 hΓ ⟨_, a1, q.1⟩ c.1 t1,
        hr.back ha0 _ _ _ _ hm.cons.2 (hΓ.cons x ⟨_, a1, q.1⟩) ⟨_, a2, Inox.Equivalent.ev_tuple q.2⟩
          (by simpa only [erase] using c.2) t2⟩
  · obtain ⟨a', as', rfl, t1, t2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    obtain ⟨a, ⟨a1, ra, qa⟩, h1⟩ := h.exist vars vars' a' hm.cons.1 hΓ t1
    obtain ⟨b, ⟨b1, rb, qb⟩, h2⟩ := hr.exist _ _ _ hm.cons.2 (hΓ.cons x ⟨a1, ra, qa⟩) t2
    obtain ⟨bs, bs', rfl, rfl⟩ := rel_tuple_inv rb rfl
    obtain ⟨_, e, qb⟩ := (Inox.Equivalent.eqv_iff _ _).1 qb
    cases e
    exact ⟨.TupleV (a :: bs), ⟨_, .tupleCons ra rb, Inox.Equivalent.ev_tuple
      (show equiv_values (a1 :: bs') (_ :: _) = true by simp only [equiv_values, qa, qb, Bool.and_self])⟩,
      (sigma_cons_typed_iff hO hT).2 ⟨_, _, rfl, h1, h2⟩⟩
  · obtain ⟨a, as, rfl, t1, t2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    have a2 := hr.adm _ _ hm.cons.2 t2
    simp only [erase, erase_params, append_types] at a2 ⊢
    exact admissible_tuple (h.adm vars _ hm.cons.1 t1) a2
  · obtain ⟨a, as, rfl, t1, t2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    have a2 := hr.admP _ _ hm.cons.2 t2
    simp only [erase, erase_params, append_types, encTy, encTys] at a2 ⊢
    exact admissible_tuple (h.admP vars' _ hm.cons.1 t1) a2

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
  (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
include hB hR h0 hSo hF htot hFt hs

/-- **The values of the types of `RefTy` and those of what the encoder makes of these correspond**, where the
variables in scope have values that relate; those below a size `m`, where this holds of the sorts of `inst`, as in
`refTy_encAt`. -/
theorem refTy_detAt {plain plainS : Ty → Prop} (hK : Keeps O P plain) (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {pos : Bool → Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop} {bag : Ty → Ty → Nat → Prop}
    {srt : Id → List Id → Prop} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop} {key : Kind → Ty → Prop} {m0 : Option Nat}
    (hkey : ∀ k t, key k t → S.keyTy (fun i T => T = T0 i) k t)
    (henc : ∀ a d Γ T T' k, RefTy N pos pred fn pi bag srt inst key a d Γ T T' k → ∀ m, (d = true → m = none) →
      (d = false → m = m0) → RefEncAt O Ps P N R E T0 S m a Γ T T' k)
    (hpos : ∀ a t k, pos a t k → erase t = t ∧ ArgAlike O Ps P N R E T0 S t k ∧
      (a = false → ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) t r = true →
        O.has_type P (.Env [] []) r' (encTy N t) = true → O.has_type Ps (.Env [] []) r t = true))
    (hposD : ∀ a t k, pos a t k → (S.asms = false → TypeDet O Ps t) ∧ plainS t ∧ plain (encTy N t))
    (hpred : ∀ Γ k x p p', pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.WFC (.holds Ps (.Env [] (.Binding x v :: vars)) p) ∧
        O.WFC (.holds P (.Env [] (.Binding x v' :: vars')) p') ∧
        O.holds Ps (.Env [] (.Binding x v :: vars)) p = O.holds P (.Env [] (.Binding x v' :: vars')) p')
    (hfn : ∀ Γ ts ts' u ks k, fn Γ ts ts' u ks k → FnDet O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts)
      (erase_all ts') (HaveQ Ps ts) (HaveQ P ts') u ks k ∧ plainS (.TupleType (erase_all ts)))
    (hpi : ∀ Γ ps ps' u ks k, pi Γ ps ps' u ks k → param_ids ps' = param_ids ps ∧ FnDet O Ps P N R E T0 S Γ
      (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps') u ks k ∧
        plainS (.TupleType (erase_params ps)))
    (hbag : ∀ A A' i, bag A A' i → TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i) ∧
      (∀ vars v, O.has_type Ps (.Env [] vars) v (.BagType A) = true →
        admissible O Ps (O.lambdas Ps) (.BagType (erase A)) v = true) ∧
      ∀ vars v', O.has_type P (.Env [] vars) v' (.ADTType N.wbag [A']) = true →
        admissible O P (O.lambdas P) (encTy N (.BagType (erase A))) v' = true)
    (hrbag : ∀ A A' i, bag A A' i → Inox.Input.tyEq (erase A) A = false → baseRef A' = true →
      ∀ vars vars' v v', RelE O P N R E T0 S (.bag i) v v' →
        admissible O Ps (O.lambdas Ps) (.BagType (erase A)) v = true →
        O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true → O.has_type Ps (.Env [] vars) v (.BagType A) = true)
    (hinst : ∀ a d s args args' k, inst a d s args args' k → ∀ Γ m, (d = true → m = none) →
      (d = false → m = m0) → RefDetAt O Ps P N R E T0 S m a Γ (.ADTType s args) (.ADTType s args') k)
    {fld : Ty → Kind → Prop} (hFB : FieldBase N fld) (hD : FieldSorts S N fld srt)
    (hfld : ∀ a t k, fld t k → ClosedTy O t ∧ pos a t k) {a d : Bool} {Γ : List (Id × Kind)}
    {T T' : Ty} {k : Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ T T' k) : ∀ m, (d = true → m = none) →
      (d = false → m = m0) → RefDetAt O Ps P N R E T0 S m a Γ T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  have base : ∀ (a : Bool) (Γ : List (Id × Kind)) (t : Ty) (k : Kind), pos a t k →
      RefDet O Ps P N R E T0 S a Γ t (encTy N t) k := by
    intro a Γ t k h
    obtain ⟨hd, hpS, hp⟩ := hposD a t k h
    obtain ⟨e, h, hb⟩ := hpos a t k h
    refine .of (fun vars vars' v' _ => (h vars vars').wf v') (fun hA vars _ v _ => wfc_vars hO hT e Ps [] vars v (hd hA v))
      (fun ha vars vars' v v' _ hr hc hv => ?_) (fun vars vars' v' _ hv => ?_)
      (fun vars v hv => by rw [e]; exact hKS.typed t e hpS vars v hv)
      fun vars' v' hv => by rw [e]; exact hK.typed _ (by rw [erase_enc, e]) hp vars' v' hv
    · rw [has_type_vars hO hT e Ps vars []]
      rw [has_type_vars hO hT (by rw [erase_enc, e]) P vars' []] at hv
      rw [e] at hc
      exact hb ha v v' hr hc hv
    · obtain ⟨v, t1, hr⟩ := (h vars vars').back v' hv
      exact ⟨v, hr.1.1, t1⟩
  induction h with
  | base h => exact fun m _ _ => (base _ _ _ _ h).below m
  | @refine a d Γ t t' k x p p' hr0 hp ih =>
    intro m hd hm0
    have ih := ih m hd hm0
    -- the predicates have the same truth on values that relate
    have hpE : ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S k v v' →
        O.WFC (.holds P (.Env [] (.Binding x v' :: vars')) p') ∧
          O.holds Ps (.Env [] (.Binding x v :: vars)) p = O.holds P (.Env [] (.Binding x v' :: vars')) p' := by
      intro vars vars' v v' hΓ ⟨w, hr, hE⟩
      obtain ⟨-, h1, h2⟩ := hpred _ _ _ _ _ hp vars vars' v w hΓ hr
      have ee := envEV_cons (envEV_refl vars') x hE
      refine ⟨?_, h2.trans (holds_envEV hT ee P p')⟩
      obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
        Inox.Equivalent.Diag.nil p'
      exact wfc_sq hT (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
        Inox.Equivalent.Rel.same hd ee⟩))) h1
    refine ⟨fun vars vars' v' hm hΓ => ?_, fun hA vars vars' v hm hΓ => ?_, fun ha0 vars vars' v v' hm hΓ hr hc hv => ?_,
      fun vars vars' v' hm hΓ hv => ?_,
      fun vars v hm hv => by simp only [erase]; exact ih.adm vars v hm ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1,
      fun vars' v' hm hv => by simp only [erase]; exact ih.admP vars' v' hm ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1⟩
    · have w := ih.wf vars vars' v' hm hΓ
      refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
      have h : qa1 (.has_type P (.Env [] vars') v' t') = true ∧
          qa1 (.holds P (.Env [] (.Binding x v' :: vars')) p') = true := by
        cases v' <;> simpa only [Oracle.rhsWith, env_bind, Bool.and_eq_true] using h
      obtain ⟨t1, t2⟩ := h
      rw [wfc_answer hT h1 w] at t1
      obtain ⟨v, hr, -⟩ := ih.exist vars vars' v' hm hΓ t1
      have wp := (hpE vars vars' v v' hΓ hr).1
      rw [wfc_answer hT h1 wp, ← wfc_answer hT h2 wp] at t2
      rw [← wfc_answer hT h2 w] at t1
      cases v' <;> simp only [Oracle.rhsWith, env_bind, t1, t2, Bool.and_self]
    · have w := ih.wfS hA vars vars' v hm hΓ
      refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
      have h : qa1 (.has_type Ps (.Env [] vars) v t) = true ∧
          qa1 (.holds Ps (.Env [] (.Binding x v :: vars)) p) = true := by
        cases v <;> simpa only [Oracle.rhsWith, env_bind, Bool.and_eq_true] using h
      obtain ⟨t1, t2⟩ := h
      rw [wfc_answer hT h1 w] at t1
      obtain ⟨w1, v', q, hr, -⟩ := (henc _ _ _ _ _ _ hr0 m hd hm0).fwd vars vars' v hm hΓ t1
      have wp : O.WFC (.holds Ps (.Env [] (.Binding x v :: vars)) p) := by
        obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
          Inox.Equivalent.Diag.nil p
        exact wfc_sq hT (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
          Inox.Equivalent.Rel.same hd (envEV_cons (envEV_refl vars) x (Inox.Equivalent.eqv_symm q))⟩)))
          (hpred _ _ _ _ _ hp vars vars' w1 v' hΓ hr).1
      rw [wfc_answer hT h1 wp, ← wfc_answer hT h2 wp] at t2
      rw [← wfc_answer hT h2 w] at t1
      cases v <;> simp only [Oracle.rhsWith, env_bind, t1, t2, Bool.and_self]
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      simp only [erase] at hc
      exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih.back ha0 vars vars' v v' hm hΓ hr hc h1,
        by rw [(hpE vars vars' v v' hΓ hr).2]; exact h2⟩
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      obtain ⟨v, hr, t1⟩ := ih.exist vars vars' v' hm hΓ h1
      exact ⟨v, hr, (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, by rw [(hpE vars vars' v v' hΓ hr).2]; exact h2⟩⟩
  | fn hf h ih =>
    obtain ⟨h1, h2⟩ := hfn _ _ _ _ _ _ hf
    exact fun m _ _ => (fn_refDet hB hR h0 hSo hF htot hFt hs hKS hAd h1 h2 (henc _ _ _ _ _ _ h none (fun _ => rfl) (fun h => by cases h))
      (ih none (fun _ => rfl) (fun h => by cases h))).below m
  | pi hf h ih =>
    obtain ⟨h1, h2, h3⟩ := hpi _ _ _ _ _ _ hf
    exact fun m _ _ => (pi_refDet hB hR h0 hSo hF htot hFt hs hKS hAd h2 h1 h3 (henc _ _ _ _ _ _ h none (fun _ => rfl) (fun h => by cases h))
      (ih none (fun _ => rfl) (fun h => by cases h))).below m
  | bag h =>
    obtain ⟨h, h1, h2⟩ := hbag _ _ _ h
    refine fun m _ _ => RefDet.below (.of (fun vars vars' v' _ => hT.wfc (h.wfP vars' v'))
      (fun _ vars vars' v _ => hT.wfc (h.wfS vars v)) (fun h => (by cases h)) (fun vars vars' v' _ hv => ?_)
      (fun vars v hv => ?_) fun vars' v' hv => ?_) m
    · obtain ⟨v, t1, hr⟩ := h.back vars vars' v' hv
      exact ⟨v, hr.toE, t1⟩
    · simp only [erase]; exact h1 vars v hv
    · simp only [erase]; exact h2 vars' v' hv
  | @resBag d Γ A A' i h hrf hb =>
    have hr := hrbag A A' i h hrf hb
    obtain ⟨h, h1, h2⟩ := hbag _ _ _ h
    refine fun m _ _ => RefDet.below (.of (fun vars vars' v' _ => hT.wfc (h.wfP vars' v'))
      (fun _ vars vars' v _ => hT.wfc (h.wfS vars v))
      (fun _ vars vars' v v' _ hr' hc hv => hr vars vars' v v' hr' (by simpa only [erase] using hc) hv)
      (fun vars vars' v' _ hv => ?_) (fun vars v hv => ?_) fun vars' v' hv => ?_) m
    · obtain ⟨v, t1, hr⟩ := h.back vars vars' v' hv
      exact ⟨v, hr.toE, t1⟩
    · simp only [erase]; exact h1 vars v hv
    · simp only [erase]; exact h2 vars' v' hv
  | @tupleCons a d Γ t t' ts ts' k ks _ _ ih ihr =>
    intro m hd hm0
    have ih := ih m hd hm0
    have ihr := ihr m hd hm0
    refine ⟨fun vars vars' v' hm hΓ => wfc_tupleType hT fun u us e =>
        ⟨ih.wf vars vars' u (e ▸ hm).cons.1 hΓ, ihr.wf vars vars' _ (e ▸ hm).cons.2 hΓ⟩,
      fun hA vars vars' v hm hΓ => wfc_tupleType hT fun u us e =>
        ⟨ih.wfS hA vars vars' u (e ▸ hm).cons.1 hΓ, ihr.wfS hA vars vars' _ (e ▸ hm).cons.2 hΓ⟩,
      fun ha0 vars vars' v v' hm hΓ hr hc hv => ?_, fun vars vars' v' hm hΓ hv => ?_, fun vars v hm hv => ?_,
      fun vars' v' hm hv => ?_⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨w', hr0, hE⟩ := hr
      cases hr0 with
      | tupleCons a1 a2 =>
        have hE2 := hE
        simp only [equiv_value, equiv_values, Bool.and_eq_true] at hE2
        simp only [erase, erase_all] at hc ihr
        have hc := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.back ha0 vars vars' _ _ hm.cons.1 hΓ ⟨_, a1, hE2.1⟩ hc.1 t1,
          ihr.back ha0 vars vars' _ _ hm.cons.2 hΓ ⟨_, a2, Inox.Equivalent.ev_tuple hE2.2⟩ hc.2 t2⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨a, ⟨a', ra, ea⟩, h1⟩ := ih.exist vars vars' _ hm.cons.1 hΓ t1
      obtain ⟨b, ⟨b', rb, eb⟩, h2⟩ := ihr.exist vars vars' _ hm.cons.2 hΓ t2
      obtain ⟨bs, bs', rfl, rfl⟩ := rel_tuple_inv rb rfl
      obtain ⟨_, e, eb⟩ := (Inox.Equivalent.eqv_iff _ _).1 eb
      cases e
      exact ⟨.TupleV (a :: bs), ⟨_, .tupleCons ra rb, Inox.Equivalent.ev_tuple (show equiv_values (a' :: bs') (_ :: _) = true by simp only [equiv_values, ea, eb, Bool.and_self])⟩,
        (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h1, h2⟩⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      have a2 := ihr.adm vars _ hm.cons.2 t2
      simp only [erase, erase_all] at a2 ⊢
      exact admissible_tuple (ih.adm vars _ hm.cons.1 t1) a2
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      have a2 := ihr.admP vars' _ hm.cons.2 t2
      simp only [erase, erase_all, encTy, encTys] at a2 ⊢
      exact admissible_tuple (ih.admP vars' _ hm.cons.1 t1) a2
  | inst h => exact fun m hd hm0 => hinst _ _ _ _ _ _ h _ m hd hm0
  | set h hn ih => exact fun m hd hm => set_refDet hB.toBaseCore hR hn (henc _ _ _ _ _ _ h m hd hm) (ih m hd hm)
  | map h h' hn hn' hkk ih ih' =>
    exact fun m hd hm => map_refDet hB.toBaseCore hR hn hn' (hkey _ _ hkk) (henc _ _ _ _ _ _ h m hd hm) (henc _ _ _ _ _ _ h' m hd hm)
      (ih m hd hm) (ih' m hd hm)
  | sigmaLast _ ih => exact fun m hd hm => sigmaLast_refDet hB.toBaseCore (ih m hd hm)
  | sigmaCons h _ ih ihr =>
    exact fun m hd hm => sigmaCons_refDet hB.toBaseCore (henc _ _ _ _ _ _ h m hd hm) (ih m hd hm) (ihr m hd hm)
  | @sort a _ _ _ _ _ _ _ hs hl hl' hk hn ha ih =>
    refine fun m _ _ => RefDet.below (sort_refDet hB.toBaseCore hFB hD (fun t k h => ?_) hs hl hl' hk hn
      (fun j A A' k h1 h2 h3 => (henc _ _ _ _ _ _ (ha j A A' k h1 h2 h3) none (fun _ => rfl) (fun h => by cases h)).erased)
      (fun j A A' k h1 h2 h3 => ih j A A' k h1 h2 h3 none (fun _ => rfl) (fun h => by cases h)) _) m
    have := base a [] t k (hfld a t k h).2
    rw [(hFB t k h).2.2.2.2.1] at this
    exact ⟨(hfld a t k h).1, this⟩

end

end Inox.Encoded
