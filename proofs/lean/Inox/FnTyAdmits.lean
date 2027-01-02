/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyDet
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
# The functions of the encoded program are those that encode functions of the input

`fnTy_admits`: where the encoded program admits, at the types of functions `G`, the encodings of the functions that
the input admits (`AdmitsEnc`), its functions of what the encoder makes of these types are the encodings of the
functions of these types (`Admits`). It goes by induction on the types: a function of the input is of a type where
its encoding is of what the encoder makes of it (`fnTy_back`), given that of the functions in its arguments and
results.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

theorem ty_pos (t : Ty) : 0 < sizeOf t := by
  cases t <;> simp

/-- The types of `G` smaller than `n` that are of `FnsTy`, without refinements, and of kinds whose arguments have no
functions but in types of functions. -/
def Below (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (G : Ty → Kind → Prop)
    (D : Bool → Id → List Ty → Kind → Prop) (A : Id → Bool) (n : Nat) (t : Ty) (k : Kind) : Prop :=
  G t k ∧ sizeOf t < n ∧ FnsTy S N Te ok G D t k ∧ erase t = t ∧ argFo A k = true

/-- The types of functions in a type of `FnsTy` are no larger, are of `FnsTy` themselves, have no refinements
where the type has none, and are of kinds whose arguments have no functions but in types of functions. -/
theorem FnsTyAt.within {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {D : Bool → Id → List Ty → Kind → Prop} {A : Id → Bool}
    {b : Bool} {t : Ty} {k : Kind} (h : FnsTyAt S N Te ok G D b t k) (ht : erase t = t) (hk : argFo A k = true) {n : Nat}
    (hn : sizeOf t < n) :
    FnsTyAt S N Te ok (Below S N Te ok G D A n) D b t k := by
  induction h with
  | base h ho => exact .base h ho
  | sort h hb => exact .sort h hb
  | @fn b ts u ks k hg hc hts hu ihs2 ihu =>
    have ht0 := ht
    have hk0 := hk
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hk
    simp only [Ty.FunctionType.sizeOf_spec] at hn
    exact .fn ⟨hg, by simpa only [Ty.FunctionType.sizeOf_spec] using hn, .fn hg hc hts hu, ht0, hk0⟩ hc
      (ihs2 (by simp only [erase, ht.1]) (by simp only [argFo]; exact hk.1)
        (by simp only [Ty.TupleType.sizeOf_spec]; have := ty_pos u; omega))
      (ihu ht.2 hk.2 (by omega))
  | @tupleCons b t ts k ks _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hk
    simp only [Ty.TupleType.sizeOf_spec, List.cons.sizeOf_spec] at hn
    exact .tupleCons (ih ht.1 hk.1 (by omega))
      (ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hk.2)
        (by simp only [Ty.TupleType.sizeOf_spec]; omega))

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- **The functions of what the encoder makes of a type of functions are the encodings of those of the type**
(`Admits`), at each type of `G` in environments of the types of elements, where the encoded program admits the
encodings of the functions that the input admits (`AdmitsEnc`). -/
theorem fnTy_admits (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
    {plain plainS : Ty → Prop} (hK : Keeps O P plain) (hKS : Keeps O Ps plainS) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
    {G : Ty → Kind → Prop} (hA : AsmsFns S Ps G) {A : Id → Bool} (hfo : S.fo A)
    (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true) (hpk : S.ParamFo A)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f') {D : Bool → Id → List Ty → Kind → Prop}
    (hD : SortsAlike O Ps P N R E T0 S D)
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k)
    (hDb : ∀ s args k, D true s args k → ∀ r r', RelE O P N R E T0 S k r r' →
      admissible O Ps (O.lambdas Ps) (.ADTType s args) r = true →
      O.has_type P (.Env [] []) r' (encTy N (.ADTType s args)) = true →
      O.has_type Ps (.Env [] []) r (.ADTType s args) = true)
    (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
      plain (encTy N (O.resolve tys t)))
    (hpS : ∀ t k, FnsTyAt S N Te (OwnedBoth O Ps P N R T0 S Te) G D false t k → erase t = t → plainS (O.resolve tys t))
    (hel : ElemsSame O Ps S R E) (hW : ∀ d, S.sorts N.wbag ≠ some d)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    (hdt : S.asms = false ∨ ∀ ts u ks k, G (.FunctionType ts u) (.fn ks k) →
      erase (.FunctionType ts u) = .FunctionType ts u → ArgTy S N Te (.TupleType ts) (.tuple ks))
    (hfw : ∀ ts u ks k, G (.FunctionType ts u) (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
      ∀ f, admitted O Ps (O.resolve tys (.FunctionType ts u)) f = true →
        ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f')
    (henc : ∀ ts u ks k, G (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      AdmitsEnc O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k)) :
    ∀ (n : Nat) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}, sizeOf (Ty.FunctionType ts u) < n →
      FnsTy S N Te (OwnedBoth O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
      erase (.FunctionType ts u) = .FunctionType ts u → argFo A (.fn ks k) = true →
      Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k)
  | 0, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, ts, u, ks, k, hn, hft, ht, hkf => by
    have hO := hB.sound
    have hTP := hB.typing
    obtain ⟨hg, hc, hts, hu⟩ := hft.fn_inv hq
    have enc := henc _ _ _ _ hg hc ht
    have htf := ht
    have hkf0 := hkf
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hkf
    have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
    have hka : argFo A (.tuple ks) = true := by simp only [argFo]; exact hkf.1
    simp only [Ty.FunctionType.sizeOf_spec] at hn
    -- the types of functions in the parameters and the results are smaller
    have hts1 := hts.within hte hka (n := n) (by simp only [Ty.TupleType.sizeOf_spec]; have := ty_pos u; omega)
    have hu1 := hu.within ht.2 hkf.2 (n := n) (by omega)
    have low : ∀ {G : Ty → Kind → Prop} {b t k}, FnsTyAt S N Te (OwnedBoth O Ps P N R T0 S Te) G D b t k →
        FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D b t k :=
      fun h => h.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
    have down : ∀ {ok : Ty → Prop} {b t k},
        FnsTyAt S N Te ok (Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n) D b t k →
        FnsTyAt S N Te ok G D b t k := fun h => h.mono (fun _ h => h) (fun _ _ h => h.1) fun _ _ _ _ h => h
    have dt1 := hdt.imp id fun h ts u ks k (hf : FnsTy S N Te (PartsC O Ps P N R T0 S Te)
      (Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n) D
      (.FunctionType ts u) (.fn ks k)) he => h ts u ks k (hf.fn_inv hq).1.1 he
    have adm1 : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te)
        (Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n) D (.FunctionType ts u) (.fn ks k) →
        Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n (.FunctionType ts u) (.fn ks k) →
        (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
        erase (.FunctionType ts u) = .FunctionType ts u →
        Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k) :=
      fun _ _ _ _ _ hg _ he1 => fnTy_admits hB hR hK hKS hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hDd hDb hp hpS hel
        hW hAd hdt hfw henc n hg.2.1 hg.2.2.1 he1 hg.2.2.2.2
    have hp1 := fun t k h => hp t k (down h)
    have fw1 := fun ts u ks k (hf : FnsTy S N Te (PartsC O Ps P N R T0 S Te)
      (Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n) D
      (.FunctionType ts u) (.fn ks k)) he => hfw ts u ks k (hf.fn_inv hq).1.1 he
    have hA1 : AsmsFns S Ps (Below S N Te (OwnedBoth O Ps P N R T0 S Te) G D A n) := hA.mono fun _ _ h => h.1
    have al := fnTyAt_alike hB hR hK hSo hF htot hFt hA1 hfo hq hpk hC hs hT ha hD (low hts1) hp1 adm1 hte hka
    have alu := fnTyAt_alike hB hR hK hSo hF htot hFt hA1 hfo hq hpk hC hs hT ha hD (low hu1) hp1 adm1 ht.2 hkf.2
    have hub := fnTy_back hB hR hK hSo hF htot hFt hA1 hfo hq hpk hC hs hT ha hD hp1 adm1 hel dt1 fw1 hKS hDd hDb
      (fun t k h => hpS t k (down h)) hAd hW hu1 ht.2 hkf.2
    have r1 : O.resolve tys (.FunctionType ts u) = .FunctionType (O.resolve_all tys ts) (O.resolve tys u) := by
      rw [hO.resolve]
    have r2 : O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := by rw [hO.resolve]
    have ee : erase (O.resolve tys (.FunctionType ts u)) = O.resolve tys (.FunctionType ts u) := by
      have := al.1
      rw [r2] at this
      simp only [erase, Ty.TupleType.injEq] at this
      rw [r1]
      simp only [erase, this, alu.1]
    -- a function that the input admits is of the type where its encoding is
    have back : ∀ {f f'}, admitted O Ps (O.resolve tys (.FunctionType ts u)) f = true →
        RelE O P N R E T0 S (.fn ks k) f f' →
        O.has_type P (.Env [] []) f' (encTy N (O.resolve tys (.FunctionType ts u))) = true →
        O.has_type Ps (.Env [] []) f (O.resolve tys (.FunctionType ts u)) = true := by
      intro f f' h1 hr hv
      obtain ⟨ps, b, e, rfl⟩ := relE_closure hO hr
      obtain ⟨etys, evars⟩ := e
      rw [r1] at hv
      simp only [encTy] at hv
      obtain ⟨-, h2, cg, h3⟩ := typed_closure hO hTP hv
      exact fnTy_fn_back hB hR hSo hF htot hFt hA1 hfo hq hpk hC hs hT ha hD hp1 adm1 hel dt1 fw1 hK hKS hAd hDd
        (hA ⟨_, _, _, hg⟩) (hdt.imp id fun h => h _ _ _ _ hg htf) (hpS _ _ hts hte) (low hts1) (low hu1) htf hkf0 hub hr
        (admissible_of_admitted h1) h2 h3 cg
    refine ⟨fun f f' hf hr hc => enc.adm f f' ?_ (by
      rw [r1] at hf ee ⊢
      exact .of_typed ee hf) hr hc, fun f' h => ?_, fun f' h => ?_, enc.fwd⟩
    · rw [r1] at hf ⊢
      have := FnTyping.typed_admitted hO hTP hf
      rwa [env_types, Inox.Bridge.resolve_empty hO] at this
    · obtain ⟨f, h1, h2, h3⟩ := enc.enc f' h
      cases hasm : S.asms with
      | true => exact .inl ⟨f, h2.typed hasm, h3⟩
      | false =>
        have al := al.2.2
        rw [r2] at al
        rw [r1] at ee ⊢
        exact .inr (fn_enc_det hB hSo hF htot hR hFt hasm ee al.1 (alu.2.1 rfl) al.2 alu.2.2.2 h3)
    · have h0 := h
      rw [r1] at h0
      simp only [encTy] at h0
      have := FnTyping.typed_admitted hO hTP h0
      rw [env_types, Inox.Bridge.resolve_empty hO] at this
      obtain ⟨f, h1, -, h3⟩ := enc.enc f' (by rw [r1]; simp only [encTy]; exact this)
      exact ⟨f, back h1 h3 h, h3⟩

end

end Inox.Encoded
