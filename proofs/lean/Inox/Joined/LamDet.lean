/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DetKinds
public import Inox.Joined.LamSim
public import Inox.Joined.ChainLower
public import Inox.Joined.LinkCodes
public import Inox.Joined.LinkRich
public import Inox.Joined.ParamTyping
public import Inox.Joined.TypedEval
public import Inox.Joined.Mk
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The results of function values are lowered to one value of Logos

A value of the input may be lowered to several values: a code of a function value that a query
quantifies over, for instance, is any integer that stands for it. The results of the lambdas of a
query are of kinds whose values are lowered to one value of Logos (`detRes`): the codes of function
values, the closures that apply these codes, primitive values, values of datatypes of fields of such kinds (`detP`, [`DetKinds.lean`](DetKinds.lean)), values that the
semantics compares, of types whose equality is that of Logos, and tuples of these.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

set_option linter.unusedSectionVars false

section
variable [FunTyping] {D : List Data}

/-- The values of a kind of `detP` are lowered to one value of Logos, where the fields of the datatypes
of `S` are of such kinds, and each integer that a function of `q` takes for a function value is
its code. -/
theorem vk_detP {S : LSig} {C : Codes} (hrp : C.Plain) {CT : DCodes} {Cd : Vals} {q E : Id → Bool}
    (hT : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps)
    (hE : ∀ c s tps ks, S.kinds c tps = some (s, ks) → E s = true → detPs q E ks = true)
    (hq : ∀ h, q h = true → ∀ v j j', CT.ct h j v = true → CT.ct h j' v = true → j = j')
    {k : LK} {r : Value} (h : Has S.kinds Cd k r) :
    (∀ a b, detP q E k = true → VK S.cmap C k r a CT → VK S.cmap C k r b CT → trV D a = trV D b) ∧
    ∀ ks vs as bs, k = .tuple ks → r = .TupleV vs → detPs q E ks = true →
      VKs S.cmap C ks vs as CT → VKs S.cmap C ks vs bs CT → as.map (trV D) = bs.map (trV D) := by
  induction h with
  | tupleNil =>
    have key : ∀ ks vs as bs, LK.tuple [] = .tuple ks → Value.TupleV [] = .TupleV vs →
        detPs q E ks = true → VKs S.cmap C ks vs as CT → VKs S.cmap C ks vs bs CT →
          as.map (trV D) = bs.map (trV D) := by
      intro ks vs as bs h1 h2 _ ha hb
      cases h1; cases h2
      cases as <;> cases bs <;> simp_all [VKs]
    refine ⟨fun a b hd ha hb => ?_, key⟩
    obtain ⟨as, rfl, ha⟩ := vk_tuple_inv ha
    obtain ⟨bs, rfl, hb⟩ := vk_tuple_inv hb
    exact trV_tuple_congr (key _ _ _ _ rfl rfl (by simpa only [detP] using hd) ha hb)
  | @tupleCons k ks v vs hv hr ih1 ih2 =>
    have key : ∀ ks' vs' as bs, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV vs' →
        detPs q E ks' = true → VKs S.cmap C ks' vs' as CT → VKs S.cmap C ks' vs' bs CT →
          as.map (trV D) = bs.map (trV D) := by
      intro ks' vs' as bs h1 h2 hd ha hb
      cases h1; cases h2
      simp only [detPs, Bool.and_eq_true] at hd
      cases as with
      | nil => simp [VKs] at ha
      | cons a as =>
      cases bs with
      | nil => simp [VKs] at hb
      | cons b bs =>
      simp only [VKs] at ha hb
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨ih1.1 a b hd.1 ha.1 hb.1, ih2.2 _ _ _ _ rfl rfl hd.2 ha.2 hb.2⟩
    refine ⟨fun a b hd ha hb => ?_, key⟩
    obtain ⟨as, rfl, ha⟩ := vk_tuple_inv ha
    obtain ⟨bs, rfl, hb⟩ := vk_tuple_inv hb
    exact trV_tuple_congr (key _ _ _ _ rfl rfl (by simpa only [detP] using hd) ha hb)
  | data hc _ _ ih =>
    refine ⟨fun a b hd ha hb => ?_, by simp⟩
    simp only [detP] at hd
    obtain ⟨c1, t1, tp1, ks1, as, rfl, h1, hk1, ha'⟩ := vk_adt_iff.mp ha
    obtain ⟨c2, t2, tp2, ks2, bs, rfl, h2, hk2, hb'⟩ := vk_adt_iff.mp hb
    obtain rfl := (hT _ _ _ _ hc).symm.trans (hT _ _ _ _ hk1)
    obtain rfl := (hT _ _ _ _ hc).symm.trans (hT _ _ _ _ hk2)
    have hc' : S.cmap.kinds _ _ = _ := hc
    rw [hc'] at hk1 hk2
    cases hk1; cases hk2
    rw [h1] at h2
    cases h2
    rw [hrp] at ha' hb'
    exact trV_adt_congr (ih.2 _ _ _ _ rfl rfl (hE _ _ _ _ hc hd) ha' hb')
  | code _ =>
    refine ⟨fun a b hd ha hb => ?_, by simp⟩
    simp only [detP] at hd
    simp only [VK] at ha hb
    cases ha with
    | mk hj1 hb1 =>
    cases hb with
    | mk hj2 hb2 => rw [hq _ hd _ _ _ (codesAt_inv hj1 hb1).2 (codesAt_inv hj2 hb2).2]
  | any | wrap | mset | mmap | fn | tupd | truth => exact ⟨by simp [detP], by simp⟩
  | int | prim | bool | bv | real | str =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK] at ha hb
    rw [ha.2, hb.2]
  | unit | rm =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK, Value.RoundingModeV.injEq, exists_eq_left', true_and] at ha hb
    rw [ha, hb]
  | char | sbv | fp =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK, Value.CharV.injEq, Value.BVV.injEq, Value.FPV.injEq, true_and,
      exists_eq_left'] at ha hb
    rw [ha.1, hb.1]

/-- A program whose sorts have no equality of their own decides that `a` and `b` are equal. -/
structure EqVal (a b : Value) : Prop where
  eq : ∀ {O : Oracle} (_ : O.Sound) {P : Program} (_ : ∀ c, sort_equality P c = none) (fuel : Int),
    O.value_eq P fuel a b = .Ok true

/-- `EqVal` position by position. -/
structure EqVals (as bs : List Value) : Prop where
  eq : ∀ {O : Oracle} (_ : O.Sound) {P : Program} (_ : ∀ c, sort_equality P c = none) (fuel : Int),
    O.values_eq P fuel as bs = .Ok true

theorem EqVals.cons {a b : Value} {as bs : List Value} (h : EqVal a b) (hs : EqVals as bs) :
    EqVals (a :: as) (b :: bs) :=
  ⟨fun hO _ hP fuel => by rw [hO.values_eq]; simp only [h.eq hO hP fuel, hs.eq hO hP fuel, dite_true]⟩

theorem EqVal.tuple {as bs : List Value} (h : EqVals as bs) : EqVal (.TupleV as) (.TupleV bs) :=
  ⟨fun hO _ hP fuel => by rw [hO.value_eq]; exact h.eq hO hP fuel⟩

theorem EqVal.adt {as bs : List Value} (h : EqVals as bs) (c : Id) (tps tps' : List Ty) :
    EqVal (.ADTV c tps as) (.ADTV c tps' bs) :=
  ⟨fun hO _ hP fuel => by
    rw [hO.value_eq]
    simp only [hP c, h.eq hO hP fuel, dite_true]⟩

/-- The values of a kind of `detP` are lowered to values that are equal in a program whose sorts have
no equality of their own (`EqVal`), where the fields of the datatypes
of `S` are of such kinds, and each integer that a function of `q` takes for a function value is
its code. -/
theorem vk_detP_eq {S : LSig} {C : Codes} (hrp : C.Plain) {CT : DCodes} {Cd : Vals} {q E : Id → Bool}
    (hT : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps)
    (hE : ∀ c s tps ks, S.kinds c tps = some (s, ks) → E s = true → detPs q E ks = true)
    (hq : ∀ h, q h = true → ∀ v j j', CT.ct h j v = true → CT.ct h j' v = true → j = j')
    {k : LK} {r : Value} (h : Has S.kinds Cd k r) :
    (∀ a b, detP q E k = true → VK S.cmap C k r a CT → VK S.cmap C k r b CT → EqVal a b) ∧
    ∀ ks vs as bs, k = .tuple ks → r = .TupleV vs → detPs q E ks = true →
      VKs S.cmap C ks vs as CT → VKs S.cmap C ks vs bs CT → EqVals as bs := by
  induction h with
  | tupleNil =>
    have key : ∀ ks vs as bs, LK.tuple [] = .tuple ks → Value.TupleV [] = .TupleV vs →
        detPs q E ks = true → VKs S.cmap C ks vs as CT → VKs S.cmap C ks vs bs CT →
          EqVals as bs := by
      intro ks vs as bs h1 h2 _ ha hb
      cases h1; cases h2
      cases as with
      | cons => simp [VKs] at ha
      | nil =>
      cases bs with
      | cons => simp [VKs] at hb
      | nil => exact ⟨fun hO _ _ _ => by rw [hO.values_eq]⟩
    refine ⟨fun a b hd ha hb => ?_, key⟩
    obtain ⟨as, rfl, ha⟩ := vk_tuple_inv ha
    obtain ⟨bs, rfl, hb⟩ := vk_tuple_inv hb
    exact .tuple (key _ _ _ _ rfl rfl (by simpa only [detP] using hd) ha hb)
  | @tupleCons k ks v vs hv hr ih1 ih2 =>
    have key : ∀ ks' vs' as bs, LK.tuple (k :: ks) = .tuple ks' → Value.TupleV (v :: vs) = .TupleV vs' →
        detPs q E ks' = true → VKs S.cmap C ks' vs' as CT → VKs S.cmap C ks' vs' bs CT →
          EqVals as bs := by
      intro ks' vs' as bs h1 h2 hd ha hb
      cases h1; cases h2
      simp only [detPs, Bool.and_eq_true] at hd
      cases as with
      | nil => simp [VKs] at ha
      | cons a as =>
      cases bs with
      | nil => simp [VKs] at hb
      | cons b bs =>
      simp only [VKs] at ha hb
      exact .cons (ih1.1 a b hd.1 ha.1 hb.1) (ih2.2 _ _ _ _ rfl rfl hd.2 ha.2 hb.2)
    refine ⟨fun a b hd ha hb => ?_, key⟩
    obtain ⟨as, rfl, ha⟩ := vk_tuple_inv ha
    obtain ⟨bs, rfl, hb⟩ := vk_tuple_inv hb
    exact .tuple (key _ _ _ _ rfl rfl (by simpa only [detP] using hd) ha hb)
  | data hc _ _ ih =>
    refine ⟨fun a b hd ha hb => ?_, by simp⟩
    simp only [detP] at hd
    obtain ⟨c1, t1, tp1, ks1, as, rfl, h1, hk1, ha'⟩ := vk_adt_iff.mp ha
    obtain ⟨c2, t2, tp2, ks2, bs, rfl, h2, hk2, hb'⟩ := vk_adt_iff.mp hb
    obtain rfl := (hT _ _ _ _ hc).symm.trans (hT _ _ _ _ hk1)
    obtain rfl := (hT _ _ _ _ hc).symm.trans (hT _ _ _ _ hk2)
    have hc' : S.cmap.kinds _ _ = _ := hc
    rw [hc'] at hk1 hk2
    cases hk1; cases hk2
    rw [h1] at h2
    cases h2
    rw [hrp] at ha' hb'
    exact .adt (ih.2 _ _ _ _ rfl rfl (hE _ _ _ _ hc hd) ha' hb') _ _ _
  | code _ =>
    refine ⟨fun a b hd ha hb => ?_, by simp⟩
    simp only [detP] at hd
    simp only [VK] at ha hb
    cases ha with
    | mk hj1 hb1 =>
    cases hb with
    | mk hj2 hb2 =>
      rw [hq _ hd _ _ _ (codesAt_inv hj1 hb1).2 (codesAt_inv hj2 hb2).2]
      exact ⟨fun hO _ _ _ => by rw [hO.value_eq]; simp⟩
  | any | wrap | mset | mmap | fn | tupd | truth => exact ⟨by simp [detP], by simp⟩
  | @prim v hv =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK] at ha hb
    rw [ha.2, hb.2]
    exact ⟨fun hO _ _ _ => by rw [hO.value_eq]; cases v <;> simp_all [Inox.Encoded.IsPrim]⟩
  | int | bool | bv | real | str =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK] at ha hb
    rw [ha.2, hb.2]
    exact ⟨fun hO _ _ _ => by rw [hO.value_eq]; simp⟩
  | unit | rm =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK, Value.RoundingModeV.injEq, exists_eq_left', true_and] at ha hb
    rw [ha, hb]
    exact ⟨fun hO _ _ _ => by rw [hO.value_eq]; simp [hO.values_eq]⟩
  | char | sbv | fp =>
    refine ⟨fun a b _ ha hb => ?_, by simp⟩
    simp only [VK, Value.CharV.injEq, Value.BVV.injEq, Value.FPV.injEq, true_and,
      exists_eq_left'] at ha hb
    rw [ha.1, hb.1]
    exact ⟨fun hO _ _ _ => by rw [hO.value_eq]; simp⟩

mutual
/-- The results of the kind `k`, of the type `U` of the input, are lowered to one value of Logos of
the type `T`: they are of a kind of `detP`, or of one whose equality the lowering keeps, of a type of
`fo`, of values that the semantics compares, where the equality of `T` is that of Logos, or they are
closures that apply the function values of a function of `q`, or tuples of such values. -/
def detRes (D : List Data) (E F q S : Id → Bool) (fo : Ty → Bool) (k : LK) (U T : Ty) : Bool :=
  detP q S k || eqLK E F k && fo U && eqTyCheck D T || match k, U, T with
    | .tuple ks, .TupleType Us, .TupleType Ts => detRess D E F q S fo ks Us Ts
    | .fn h _, _, .FunctionType _ _ => q h
    | _, _, _ => false
/-- `detRes` position by position. -/
def detRess (D : List Data) (E F q S : Id → Bool) (fo : Ty → Bool) : List LK → List Ty → List Ty → Bool
  | [], [], [] => true
  | k :: ks, U :: Us, T :: Ts => detRes D E F q S fo k U T && detRess D E F q S fo ks Us Ts
  | _, _, _ => false
end

/-- The parameters of the closures `mkClo` of a type of function values. -/
theorem fnParams_of (hFP : FnParamsTy) {h : Id} {ps : List Param} {j : Int} {As : List Ty} {B : Ty}
    (hv : HasV D (mkClo h ps j) (.FunctionType As B)) : ps = Inox.Lowered.fnParams As.length := by
  simp only [mkClo, HasV] at hv
  obtain ⟨h', j', he⟩ := hFP _ _ _ hv.2
  simp only [mkClo, Value.ClosureV.injEq] at he
  exact he.1

mutual
/-- **A result is lowered to one value of Logos.** Two values of the type `T` that the value `r` of
the kind `k` and of the type `U` is lowered to are the same value of Logos. For the function values,
each integer that the dispatcher takes for one has to be its code (`hq`), and the closures have the
parameters `fnParams` (`hFP`). This fails where the query
quantifies over function values of the type: with `g` an integer that codes nothing, which stands for
the default function value, the lambda `x => g` evaluates to `g`, while the graph answers the code of
the default one. -/
theorem vk_det (hFP : FnParamsTy) {G : Graph} {O : Oracle} {C : Codes} (hrp : C.Plain) (hO : O.Sound) {PI P : Program} {S : LSig}
    {Cd : Vals} {CT : DCodes} (hsim : LinkSim noGraph G O P PI S C Cd CT) (hD : DataOk D)
    (hPD : ProgData D P) {q E : Id → Bool}
    (hT : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps)
    (hE : ∀ c s tps ks, S.kinds c tps = some (s, ks) → E s = true → detPs q E ks = true)
    (hq : ∀ h, q h = true → ∀ v j j', CT.ct h j v = true → CT.ct h j' v = true → j = j') :
    ∀ (k : LK) (U T : Ty) {r a b : Value},
      detRes D S.eqSorts S.clSorts q E (fun U => foTy (pSs PI) (foSorts (pCs PI) (pSs PI)) U && foKeys (pCs PI) (pSs PI) U) k U T = true →
      TR (· = O) PI U r r → Has S.kinds Cd k r → VK S.cmap C k r a CT → VK S.cmap C k r b CT →
      HasV D a T → HasV D b T → trV D a = trV D b
  | k, U, T, r, a, b, h, hr, hH, ha, hb, haT, hbT => by
    unfold detRes at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨⟨hk, hfo, hfk⟩, hTe⟩) | h
    · exact (vk_detP hrp hT hE hq hH).1 a b h ha hb
    · have hv := tr_valTy_r hr
      have h2 := hsim.eqk k hk hH hH ha hb (value_eq_canonD (n := 0) hO.toSoundRest hfo (FoKeys.of_foKeys hfk) hv hv)
      rw [value_eq_hasV hD hO P hPD (eqTy_of_check hD hTe) haT hbT] at h2
      simpa using h2
    · split at h
      · next ks Us Ts =>
        obtain ⟨as, rs, rfl, rfl⟩ : ∃ as rs, a = .TupleV as ∧ r = .TupleV rs := by
          cases r <;> cases a <;> simp [VK] at ha
          exact ⟨_, _, rfl, rfl⟩
        obtain ⟨as', h1, ha⟩ := vk_tuple_inv ha
        cases h1
        obtain ⟨bs, rfl, hb⟩ := vk_tuple_inv hb
        simp only [HasV] at haT hbT
        exact trV_tuple_congr (vks_det hFP hrp hO hsim hD hPD hT hE hq ks Us Ts h (tr_tuple_inv hr) hH ha hb
          haT.2 hbT.2)
      · next h0 n As B =>
        simp only [VK] at ha hb
        obtain ⟨j1, ps1, hc1, rfl, -, hl1⟩ := ha
        obtain ⟨j2, ps2, hc2, rfl, -, hl2⟩ := hb
        cases hc1 with
        | mk hj1 hb1 =>
        cases hc2 with
        | mk hj2 hb2 =>
        rw [hq _ h _ _ _ (codesAt_inv hj1 hb1).2 (codesAt_inv hj2 hb2).2,
          fnParams_of hFP haT, fnParams_of hFP hbT]
      · cases h
/-- `vk_det` position by position. -/
theorem vks_det (hFP : FnParamsTy) {G : Graph} {O : Oracle} {C : Codes} (hrp : C.Plain) (hO : O.Sound) {PI P : Program} {S : LSig}
    {Cd : Vals} {CT : DCodes} (hsim : LinkSim noGraph G O P PI S C Cd CT) (hD : DataOk D)
    (hPD : ProgData D P) {q E : Id → Bool}
    (hT : ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps)
    (hE : ∀ c s tps ks, S.kinds c tps = some (s, ks) → E s = true → detPs q E ks = true)
    (hq : ∀ h, q h = true → ∀ v j j', CT.ct h j v = true → CT.ct h j' v = true → j = j') :
    ∀ (ks : List LK) (Us Ts : List Ty) {rs as bs : List Value},
      detRess D S.eqSorts S.clSorts q E (fun U => foTy (pSs PI) (foSorts (pCs PI) (pSs PI)) U && foKeys (pCs PI) (pSs PI) U) ks Us Ts = true →
      TRL (· = O) PI Us rs rs → Has S.kinds Cd (.tuple ks) (.TupleV rs) → VKs S.cmap C ks rs as CT →
      VKs S.cmap C ks rs bs CT → HasVs D as Ts → HasVs D bs Ts → as.map (trV D) = bs.map (trV D)
  | [], Us, Ts, rs, as, bs, _, _, _, ha, hb, _, _ => by
    cases rs <;> cases as <;> cases bs <;> simp_all [VKs]
  | k :: ks, [], _, _, _, _, h, _, _, _, _, _, _ => by simp [detRess] at h
  | k :: ks, _ :: _, [], _, _, _, h, _, _, _, _, _, _ => by simp [detRess] at h
  | k :: ks, U :: Us, T :: Ts, rs, as, bs, h, hr, hH, ha, hb, haT, hbT => by
    simp only [detRess, Bool.and_eq_true] at h
    cases hr with
    | cons hr hrs =>
    cases hH with
    | tupleCons hH hHs =>
    cases as with
    | nil => simp [VKs] at ha
    | cons a as =>
    cases bs with
    | nil => simp [VKs] at hb
    | cons b bs =>
    simp only [VKs] at ha hb
    simp only [HasVs] at haT hbT
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨vk_det hFP hrp hO hsim hD hPD hT hE hq k U T h.1 hr hH ha.1 hb.1 haT.1 hbT.1,
      vks_det hFP hrp hO hsim hD hPD hT hE hq ks Us Ts h.2 hrs hHs ha.2 hb.2 haT.2 hbT.2⟩
end

end

/-- The type arguments of an instance are those at which its constructors have it. -/
theorem kinds_targs {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hc : (L.sig R).kinds c tps = some (s, ks)) :
    (L.sig R).dtargs s = tps ∧ ∃ c', ((c, s), c') ∈ L.κ := by
  have h : L.ctorKinds R c tps = some (s, ks) := hc
  unfold Link.ctorKinds at h
  split at h
  · dsimp only at h
    split at h
    · next h1 =>
      simp only [Bool.and_eq_true] at h1
      cases h
      obtain ⟨c', h2⟩ := Option.isSome_iff_exists.mp h1.1.1
      exact ⟨tysEqB_eq h1.2, c', mem_of_lookupB h2⟩
    · cases h
  · cases h

/-- The constructors of the instances are those of the input. -/
theorem kinds_ctorIn {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hc : (L.sig R).kinds c tps = some (s, ks)) : ∃ fs, Inox.Lowered.CtorIn c fs R.program := by
  have h : L.ctorKinds R c tps = some (s, ks) := hc
  unfold Link.ctorKinds at h
  split at h
  · next fs hl =>
    obtain ⟨-, s2, fs2, he⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases he
    exact ⟨fs, _, hl⟩
  · cases h

theorem detSorts_spec {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hc : (L.sig R).kinds c tps = some (s, ks)) (hs : (L.detSorts R).contains s = true) :
    detPs (fun h => !L.jfTy (erase (L.dTy R h))) (L.detSorts R).contains ks = true := by
  obtain ⟨ht, c', hm⟩ := kinds_targs hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp (filterFix_all (by simp))
    s (List.contains_iff_mem.mp hs)) _ hm
  have ht' : L.instTargs R s = tps := ht
  simp only [ht', hc, bne_self_eq_false, Bool.false_or] at h
  exact h

end Inox.Joined
