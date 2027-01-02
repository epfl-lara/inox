/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagStages
public import Inox.Admitting
import all Inox.Semantics

@[expose] public section


/-!
# The relation of the encoder doesn't read the answers of the oracle

`Rel` relates the values of the input to those of the encoded program. It reads the equality of
values and what environments make of types of the oracle, and neither its answers to questions nor
the closures that it admits. All the oracles that are sound on these functions
(`Oracle.SoundRest`) agree on them, so `Rel` is the same relation for all of them (`rel_oracle`), and
so are the elements of bags (`elems_oracle`). An oracle may thus admit the closures that relate to
closures of the input.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- Two oracles have the same equality of values, and make the same of types. -/
structure SameRest (O O' : Oracle) : Prop where
  value_eq : O.value_eq = O'.value_eq
  resolve : O.resolve = O'.resolve
  resolve_all : O.resolve_all = O'.resolve_all

/-- The oracles that are sound on the functions that aren't questions have the same ones. -/
theorem _root_.Inox.Semantics.Oracle.SoundRest.same {O O' : Oracle} (h : O.SoundRest)
    (h' : O'.SoundRest) : SameRest O O' := by
  have e : ∀ {O : Oracle}, O.SoundRest → SameRest O Oracle.base := fun {O} h => by
    have := h.eq_base_admits
    exact ⟨(congrArg Oracle.value_eq this).trans rfl, (congrArg Oracle.resolve this).trans rfl,
      (congrArg Oracle.resolve_all this).trans rfl⟩
  exact ⟨(e h).value_eq.trans (e h').value_eq.symm, (e h).resolve.trans (e h').resolve.symm,
    (e h).resolve_all.trans (e h').resolve_all.symm⟩

theorem SameRest.symm {O O' : Oracle} (h : SameRest O O') : SameRest O' O :=
  ⟨h.value_eq.symm, h.resolve.symm, h.resolve_all.symm⟩

section
variable {O O' : Oracle} (h : SameRest O O') {Ps P : Program} {N : Names}
include h

theorem mult_oracle {t x : Value} {d : Nat} {m : Int} (hm : Mult O P N t x d m) :
    Mult O' P N t x d m := by
  induction hm with
  | leaf tps x => exact .leaf tps x
  | elem tps k x n same d hs => exact .elem tps k x n same d fun f hf => h.value_eq ▸ hs f hf
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 => exact .node tps op l r x d1 d2 m1 m2 ih1 ih2

theorem enc_oracle {R : Value → Value → Prop} {E : Value → Value → Bool} {xs : List BagEntry}
    {t : Value} (he : Enc O P N R E xs t) : Enc O' P N R E xs t :=
  ⟨he.1, fun w w' hw => (he.2 w w' hw).imp fun _ => mult_oracle h⟩

theorem tysAt_oracle {Q : Nat → Bool} {Te : Nat → Ty → Prop} {T0 : Nat → Ty} {tys tys' : List TypeBinding}
    (ht : TysAt O N Q Te T0 tys tys') : TysAt O' N Q Te T0 tys tys' := by
  unfold TysAt at ht ⊢
  rwa [← h.resolve]

/-- Values that relate for an oracle relate for another. -/
theorem Rel.oracle {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {k : Kind} {v v' : Value} (hr : Rel O P N R E T0 S k v v') :
    Rel O' P N R E T0 S k v v' := by
  induction hr with
  | elem i v v' h => exact .elem i v v' h
  | int n => exact .int n
  | bool b => exact .bool b
  | bag i t xs c args hxs henc hc ht hto hfo => exact .bag i t xs c args hxs (enc_oracle h henc) hc ht hto hfo
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | adt hc _ htps ih => exact .adt hc ih htps
  | closure hub hcb Γ0 hp hT hb _ hv hv' hps hnb hty ih =>
    exact .closure hub hcb Γ0 hp (tysAt_oracle h hT) hb ih hv hv' hps hnb (h.resolve ▸ hty)
  | const hb _ hp ht hty ih =>
    refine .const hb ih hp ?_ (h.resolve ▸ hty)
    rwa [← h.resolve_all]
  | prim c v hc => exact .prim c v hc
  | other a n => exact .other a n
  | app hc _ htps hnb ih => exact .app hc ih htps hnb
  | map kt kt' vt vt' xs xs' d d' hl _ _ _ hkt hvt hkk ihk ihw ihd =>
    exact .map kt kt' vt vt' xs xs' d d' hl ihk ihw ihd hkt hvt hkk
  | set t t' xs xs' hl _ ht ih => exact .set t t' xs xs' hl ih ht
  | prop p p' he hcl hT hd _ ih => exact .prop p p' he hcl (tysAt_oracle h hT) hd ih

theorem rel_oracle {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} : Rel O P N R E T0 S = Rel O' P N R E T0 S := by
  funext k v v'
  exact propext ⟨Rel.oracle h, Rel.oracle h.symm⟩

theorem veq_oracle : veq O Ps = veq O' Ps := by
  funext a b
  unfold veq
  rw [h.value_eq]

theorem stage_oracle {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind} :
    ∀ n, stage O Ps P N T0 S κ n = stage O' Ps P N T0 S κ n
  | 0 => rfl
  | n + 1 => by
    funext i v v'
    simp only [stage]
    rw [stage_oracle n, veq_oracle h, rel_oracle h]

/-- The elements of bags, and what the encoder makes of them, are the same for both oracles. -/
theorem elems_oracle {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind} :
    elems O Ps P N T0 S κ = elems O' Ps P N T0 S κ := by
  funext i v v'
  simp only [elems, stage_oracle h]

end

/-! ## Evaluation -/

section
variable {O O' : Oracle} {P : Program}

set_option smartUnfolding false in
theorem apply_with_withAdmits (a : Program → Ty → Value → Bool) (l : Program → List LambdaEntry) :
    apply_with (O.withAdmits a l) = apply_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem same_upto_with_withAdmits (a : Program → Ty → Value → Bool) (l : Program → List LambdaEntry) :
    same_upto_with (O.withAdmits a l) = same_upto_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem same_upto_withAnswers (qa : Question → Bool) : same_upto_with (O.withAnswers qa) = same_upto_with O := by
  with_unfolding_all rfl

/-- Two sound oracles that answer the questions of a program alike apply its functions alike. -/
theorem apply_oracle (hO : O.SoundRest) (hO' : O'.SoundRest) (h : AgreeAt P O.answer O'.answer) (g : Bool) (n : Int)
    (f : Value) (vs : List Value) : apply_with O O.answer P g n f vs = apply_with O' O'.answer P g n f vs := by
  have e : ∀ {O : Oracle}, O.SoundRest → apply_with O = apply_with Oracle.base := fun hO => by
    rw [hO.eq_base_admits, Inox.QEquiv.apply_with_withAnswers, apply_with_withAdmits]
  rw [e hO, e hO']
  exact apply_with_congr (fun _ => eval_with_congr_at (fun _ => h.guard) _) f vs

/-- Two sound oracles that answer the questions of a program alike find the same values the same. -/
theorem same_upto_oracle (hO : O.SoundRest) (hO' : O'.SoundRest) (h : AgreeAt P O.answer O'.answer) (n : Int)
    (a b : Value) : same_upto_with O O.answer P n a b = same_upto_with O' O'.answer P n a b := by
  have e : ∀ {O : Oracle}, O.SoundRest → same_upto_with O = same_upto_with Oracle.base := fun hO => by
    rw [hO.eq_base_admits, same_upto_withAnswers, same_upto_with_withAdmits]
  rw [e hO, e hO']
  exact same_upto_with_congr h n a b

end

end Inox.Encoded
