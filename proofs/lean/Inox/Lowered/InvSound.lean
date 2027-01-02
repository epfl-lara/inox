/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Check
public import Inox.Lowered.Representatives
import all Inox.Semantics

@[expose] public section

/-!
# The calls of the invariants checked apart

Where the signature checks the calls of the invariants apart (`LSig.invSep`, `adtInvCallB`), the
lowering of such a call by `LSig.invB` is sound (`InvSound`, `Source.call`): the value that the call
reads needn't be of its kind in `Cd` before its invariant holds, as `TypedData` asks of the
representations of quotients, so the call is lowered where every value but those of quotients
counts (`Vals.upTo`). `LSig.invB` constructs and reads no quotients and compares no datatypes, so
that what the lowering needs of the input holds there too (`source_invB`, `ctors_invB`), and
`inv_sound` is `lowers_eval` and `lowers_stuck` at it.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes}

/-- The constructors of `S` are those of `S.invB`. -/
theorem ctors_invB (hC : Ctors Ps P S) : Ctors Ps P S.invB where
  ctor := hC.ctor
  ctorInj := hC.ctorInj
  ctor1 := hC.ctor1
  fieldInj := hC.fieldInj
  field1 := hC.field1
  targs := hC.targs
  kinds := hC.kinds
  inv := hC.inv
  invFn _ _ h := by simp [LSig.invB] at h
  noEq := hC.noEq
  wrapInf := hC.wrapInf
  elFields _ _ _ _ _ h := by simp [LSig.invB] at h
  eqCl _ h := by simp [LSig.invB] at h
  clFields _ _ _ _ _ h := by simp [LSig.invB] at h
  quotF := hC.quotF
  partialP := hC.partialP
  totalP := hC.totalP
  noInv := hC.noInv
  invHead := hC.invHead
  tctor := hC.tctor
  shapes := hC.shapes

/-- The representatives of the classes of the quotients are as the lowering needs them in
`Cd.upTo`, where the values of the instances of the quotients are those of `Cd` (`hq`). -/
theorem repsOk_upTo {rep : Id → List Ty → List Value → List Value}
    (hR : RepsOk O Ps P S.kinds Cd rep)
    (hq : ∀ {c d : Id} {tps tps' : List Ty} {s : Id} {ks ks' : List LK},
      S.kinds c tps = some (s, ks) → sort_equality Ps c ≠ none → S.kinds d tps' = some (s, ks') →
        S.quots d = true) :
    RepsOk O Ps P S.kinds (Cd.upTo S.kinds S.quots) rep where
  own := hR.own
  has {c s tps ks vs} hne hT h := by
    cases h with
    | data hc _ hd =>
      exact has_upTo (hR.has hne hT (hd c tps vs s ks rfl (hq hT hne hT) hT))
  eq {c s tps vs b x y n r} hne ha hb hx hy he := by
    cases ha with
    | data hc _ hd =>
    cases hb with
    | data hc' _ hd' =>
      exact hR.eq hne (hd c tps vs s _ rfl (hq hc hne hc) hc) (hd' _ _ _ s _ rfl (hq hc hne hc') hc')
        hx hy he
  clo := hR.clo

/-- What the lowering needs of how the input is read holds of `S.invB` in `Cd.upTo`, where the
functions of `S.invFuns` are none that the graph `Gs` answers. -/
theorem source_invB (hO : O.Sound) (hC : Ctors Ps P S)
    (hSV : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
      Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
        lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none)
    (hSO : ∀ c, S.quots c = false → ∀ tps vs, C.rep c tps vs = vs)
    (hR : RepsOk O Ps P S.kinds Cd C.rep)
    (hq : ∀ {c d : Id} {tps tps' : List Ty} {s : Id} {ks ks' : List LK},
      S.kinds c tps = some (s, ks) → sort_equality Ps c ≠ none → S.kinds d tps' = some (s, ks') →
        S.quots d = true)
    (hIF : ∀ f o x, S.invFuns f o = some x → Gs f = none) (hcoll : Cd.CollOk O Ps) :
    Source Gs G O Ps P S.invB C (Cd.upTo S.kinds S.quots) CT where
  inl _ _ _ h := by simp [LSig.invB] at h
  inv := hSV
  ans f o g ks k hs h h' := by
    have := hIF f o _ h
    rw [this] at h'; cases h'
  lem _ _ _ h := by simp [LSig.invB] at h
  holds _ h := by simp [LSig.invB] at h
  keeps := keepsEq_reps (K := S.cmap) hO hC.ctorInj ⟨hC.kindsFn, fun _ _ _ _ _ h => by simp [LSig.invB] at h⟩
    ⟨hC.kindsFn, fun _ h => by simp [LSig.invB] at h, fun _ _ _ _ _ h => by simp [LSig.invB] at h⟩ hC.noEq
    (LSig.keysInfIn_cmap hC.wrapInf) (repsOk_upTo hR hq) (fun _ hs _ _ => by simp [LSig.invB] at hs) hcoll
  good {A fuel env c tps vs w s ks} _ hab _ hw _ _ := by
    intro c2 tps2 vs2 s2 ks2 he hqc _
    cases fconstruct_ok hw
    cases he
    obtain ⟨_, _, h⟩ := hab hqc
    simp [LSig.invB] at h
  pre _ hf := by simp [LSig.invB] at hf
  call h := by simp [LSig.invB] at h
  own := hSO
  abs _ _ _ _ _ h := by simp [LSig.invB] at h
  part _ _ _ _ _ h := by simp [LSig.invB] at h
  partOk _ _ _ _ _ h := by simp [LSig.invB] at h
  read _ _ _ _ h := by simp [LSig.invB] at h
  selRead _ _ _ _ h := by simp [LSig.invB] at h
  qty := qtysOk_none fun _ => rfl
  uconst := uconstsOk_none fun _ _ => rfl
  invP := invPOk_none fun _ => rfl

/-- The lowering of `S.invB` is sound in `Cd.upTo`: `lowers_eval` and `lowers_stuck` there, where its
functions have bodies that it lowers (`hF`), which the graph `Gs` doesn't answer and the graph `G`
doesn't either (`hIF`, `hG`), and the values of the instances of the quotients are those of `Cd`
(`hq`). -/
theorem inv_sound [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S.invB) (hC : Ctors Ps P S)
    (hSV : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
      Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
        lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none)
    (hSO : ∀ c, S.quots c = false → ∀ tps vs, C.rep c tps vs = vs)
    (hR : RepsOk O Ps P S.kinds Cd C.rep)
    (hq : ∀ {c d : Id} {tps tps' : List Ty} {s : Id} {ks ks' : List LK},
      S.kinds c tps = some (s, ks) → sort_equality Ps c ≠ none → S.kinds d tps' = some (s, ks') →
        S.quots d = true)
    (hIF : ∀ f o x, S.invFuns f o = some x → Gs f = none)
    (hG : ∀ f o g ks k, S.invFuns f o = some (g, ks, k) → G g = none)
    (hP2 : S.isPartial = true → partialFns Ps = true) (hcoll : Cd.CollOk O Ps) :
    InvSound Gs G O Ps P S C Cd CT := by
  have hC' := ctors_invB hC
  have hSrc' : Source Gs G O Ps P S.invB C (Cd.upTo S.kinds S.quots) CT := source_invB hO hC hSV hSO hR hq hIF hcoll
  have hG' : ∀ f o g ks k, S.invB.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.invB.isPartial Gs G O Ps S.invB.kinds (Cd.upTo S.kinds S.quots) S.invB.cmap C CT f o g ks k :=
    fun f o g ks k h _ => .inl (hG f o g ks k h)
  have hApp : ∀ g ks k, S.invB.apps g = some (ks, k) → ∀ w, (Cd.upTo S.kinds S.quots) g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.invB.kinds (Cd.upTo S.kinds S.quots) (.tuple ks) (.TupleV vs) →
        VKs S.invB.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r →
          Has S.invB.kinds (Cd.upTo S.kinds S.quots) k r ∧
          ∃ r', VK S.invB.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
    fun _ _ _ h => by simp [LSig.invB] at h
  have hLam : ValuesOk CT S.invB C (Cd.upTo S.kinds S.quots) Gs G O Ps :=
    ⟨fun _ _ _ _ h => by simp [LSig.NamesLam, LSig.invB, LSig.at] at h,
      fun _ _ h => by simp [LSig.invB] at h, fun _ _ h => by simp [LSig.invB] at h,
      fun _ h => by simp [LSig.invB] at h,
      LSig.results_none (.inr fun _ => rfl)⟩
  have hRef : RefsOk Gs G O Ps C (Cd.upTo S.kinds S.quots) S.invB CT :=
    ⟨fun _ _ _ _ _ h => by simp [LSig.uref, LSig.invB] at h, fun _ _ _ _ h => by simp [LSig.invB] at h⟩
  have hPS : PartialOk Gs G O Ps P S.invB C (Cd.upTo S.kinds S.quots) CT := fun _ _ =>
    ⟨fun _ _ _ h => by simp [LSig.invB] at h, fun _ _ _ h => by simp [LSig.invB] at h,
      fun _ _ _ _ h => by simp [LSig.invB] at h, fun _ _ _ _ h => by simp [LSig.invB] at h⟩
  have hInl : ∀ f ps b, S.invB.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.invB.inlT f = some ts → ts = tparams := fun _ _ _ h => by simp [LSig.invB] at h
  have hMerge : MapsOk G O P S.invB := ⟨fun _ _ h => by simp [LSig.invB] at h,
    fun _ h => by simp [LSig.invB] at h, fun _ _ h => by simp [LSig.invB] at h⟩
  intro Θ Γ e e' k h B env env' hE hTy
  refine ⟨fun fuel v hv => ?_, fun hSP fuel hs => ?_⟩
  · obtain ⟨-, v', hvk, B', hB, e2⟩ := lowers_eval hO hTW hF hC' hG' hSrc' hApp
      (fun _ _ _ h => by simp [LSig.invB] at h) (fun _ _ _ _ h => by simp [LSig.invB] at h)
      (fun _ _ _ _ h => by simp [LSig.invB] at h) hLam hInl hRef hMerge (fun h => (h rfl).elim) hPS
      fuel.toNat h B env env' hE hTy fuel (Int.self_le_toNat fuel) v hv
    exact ⟨v', hvk, B', hB rfl, e2⟩
  · have hpS := hP2 hSP
    obtain ⟨m, hm⟩ := lowers_stuck hO hF hC' hG' hSrc' hApp
      (fun _ _ _ h => by simp [LSig.invB] at h) (fun _ _ _ _ h => by simp [LSig.invB] at h)
      (fun _ _ _ _ h => by simp [LSig.invB] at h) hLam hInl hRef hMerge (fun h => (h rfl).elim)
      (Inox.FMono.Lv.asmC hO)
      (lowers_asm hO hTW hF hC' hG' hSrc' hApp (fun _ _ _ h => by simp [LSig.invB] at h)
        (fun _ _ _ _ h => by simp [LSig.invB] at h) (fun _ _ _ _ h => by simp [LSig.invB] at h)
        hLam hInl hRef hMerge (fun h => (h rfl).elim) hPS _ (Inox.FMono.Lv.asmC hO)).1
      (lowers_asm hO hTW hF hC' hG' hSrc' hApp (fun _ _ _ h => by simp [LSig.invB] at h)
        (fun _ _ _ _ h => by simp [LSig.invB] at h) (fun _ _ _ _ h => by simp [LSig.invB] at h)
        hLam hInl hRef hMerge (fun h => (h rfl).elim) hPS _ (Inox.FMono.Lv.asmC hO)).2
      (fun _ _ _ _ _ _ => hpS) hSP rfl (hPS hpS hSP).1 (hPS hpS hSP).2.1 (hPS hpS hSP).2.2.1
      (hPS hpS hSP).2.2.2
      fuel.toNat h B env env' hE hTy fuel (Int.self_le_toNat fuel) hs
    exact ⟨m, fun f hf => peelK_stuck (hm f hf)⟩

end Inox.Lowered
