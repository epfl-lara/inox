/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
public import Inox.Quotient.CapDeep
public import Inox.Quotient.BagScalars
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The members of classes that the lambdas of a link capture

The query passes one value for all the values of a class that a lambda of the link captures. The members that
`linkCap` chooses are of one class with them, of the types of the captured variables (`capSame_link`): sets of
scalars, tuples, maps, plain datatypes and function values are kept as they are.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasQuotients isCap capMem cmpT cmpA cmpSorts)

mutual
theorem cmpT_plain {E : Bool → Id → Bool} {b : Bool} : ∀ {T : Ty}, capPlain T = true → cmpT E b T = true
  | T, hp => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, w, rfl⟩ <;> rfl
    · simp only [cmpT]; exact cmpA_plain hTs
termination_by T => sizeOf T
theorem cmpA_plain {E : Bool → Id → Bool} {b : Bool} : ∀ {Ts : List Ty}, capPlains Ts = true → cmpA E b Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    obtain ⟨h1, h2⟩ := capPlains_cons h
    simp [cmpA, cmpT_plain (E := E) (b := b) h1, cmpA_plain (E := E) (b := b) h2]
termination_by Ts => sizeOf Ts
end

mutual
theorem foV_primTup : ∀ {w : Value}, primTup w = true → FoV w
  | .TupleV xs, h => .tuple fun x hx => foV_primTups (by simpa only [primTup] using h) x hx
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _ | .BVV _ _ _, _
  | .GenericV _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ => .prim rfl
theorem foV_primTups : ∀ {xs : List Value}, primTups xs = true → ∀ x ∈ xs, FoV x
  | y :: ys, h, x, hx => by
    simp only [primTups, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with hx | hx
    · rw [hx]; exact foV_primTup h.1
    · exact foV_primTups h.2 x hx
end

mutual
/-- The values of the `capPlain` types of type-checked closures have these types. -/
theorem hasE_plain {A : Ask} {O : Oracle} {P : Program} : ∀ {T : Ty}, capPlain T = true → ∀ {w : Value},
    TCVA A P T w → Inox.Quotient.HasE O P T w ∧ Inox.Quotient.Stored O P T w ∧
      Inox.Quotient.detB (fun _ _ => false) T = true
  | T, hp, w, h => by
    rcases capPlain_cases hp with hs | ⟨Ts, rfl, hTs⟩
    · have hb : baseV T w = true := by
        rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, n, rfl⟩ <;> (cases h; assumption)
      refine ⟨.prim ?_, .flat ?_, ?_⟩ <;>
        rcases capScalar_cases hs with rfl | rfl | rfl | rfl | ⟨s, n, rfl⟩ <;> try rfl
      all_goals cases w <;> simp_all [baseV, value_in_range]
    · cases h with
      | base h => simp [baseV] at h
      | tuple h =>
        obtain ⟨h1, h2, h3⟩ := hasE_plains (O := O) hTs h
        exact ⟨.tuple h1 fun p hp => (h2 p hp).1, .tuple fun p hp => (h2 p hp).2, by simpa only [Inox.Quotient.detB] using h3⟩
termination_by T => sizeOf T
theorem hasE_plains {A : Ask} {O : Oracle} {P : Program} : ∀ {Ts : List Ty}, capPlains Ts = true →
    ∀ {xs : List Value}, TCVLA A P Ts xs → xs.length = Ts.length ∧
      (∀ p ∈ xs.zip Ts, Inox.Quotient.HasE O P p.2 p.1 ∧ Inox.Quotient.Stored O P p.2 p.1) ∧
        Inox.Quotient.detBs (fun _ _ => false) Ts = true
  | [], _, xs, h => by cases h; exact ⟨rfl, by simp, rfl⟩
  | T :: Ts, hp, xs, h => by
    obtain ⟨h1, h2⟩ := capPlains_cons hp
    cases h with
    | cons hx hxs =>
    obtain ⟨a1, a2, a3⟩ := hasE_plain (O := O) h1 hx
    obtain ⟨b1, b2, b3⟩ := hasE_plains (O := O) h2 hxs
    refine ⟨by simp [b1], fun p hp => ?_, by simp [Inox.Quotient.detBs, a3, b3]⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨a1, a2⟩
    · exact b2 p hp
termination_by Ts => sizeOf Ts
end

/-- Inox types the values of the `capPlain` types. -/
theorem typed_plain {A : Ask} {O : Oracle} {P P0 : Program} (hTW : O.TypingWF P0) (hO : O.Sound) {T : Ty}
    (hp : capPlain T = true) {w : Value} (h : TCVA A P T w) : O.has_type P (.Env [] []) w T = true := by
  obtain ⟨h1, h2, h3⟩ := hasE_plain (O := O) hp h
  exact hTW.detC _ _ (Inox.Quotient.hasE_closed hTW hO (W := fun _ _ => false)
    (fun _ _ _ _ _ h => by cases h) (fun h => by cases h) h1 h3 h2)

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] [ByResults] in
/-- The types whose values hold no value of a quotient hold no such type. -/
theorem not_holdsQ {P : Program} {W : List (Id × List Ty)} (hW : W.all (ownInst P W) = true) {T : Ty}
    (h : Inox.Quotient.HoldsQ P T) : ownTyB W T = false := by
  have inst : ∀ {c s : Id} {θ : List Ty}, Inox.Quotient.ctorSort P c = some s → Inox.Quotient.inList W s θ = true →
      sort_equality P c = none ∧ ∀ ts, Inox.Quotient.fieldTys P c θ = some ts → ownTysB W ts = true := fun hs hi => by
    have h := Inox.Quotient.allCtors_ok (List.all_eq_true.mp hW _ (Inox.Quotient.inList_mem hi)) hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨h.1, fun ts hts => by have h := h.2; rwa [Inox.Quotient.fieldTysB_eq, hts] at h⟩
  induction h with
  | quot hs hq =>
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [(inst hs (by simpa only [ownTyB] using h)).1] at hq; cases hq
  | field hs hts ht _ ih =>
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [ownTysB_mem ((inst hs (by simpa only [ownTyB] using h)).2 _ hts) _ ht] at ih; cases ih
  | tuple ht _ ih =>
    refine Bool.eq_false_iff.mpr fun h => ?_
    rw [ownTysB_mem (by simpa only [ownTyB] using h) _ ht] at ih; cases ih
  | set _ ih => simpa only [ownTyB] using ih
  | bag => rfl
  | key _ ih | val _ ih => simp only [ownTyB, ih, Bool.false_and, Bool.and_false]

omit [FunTyping] [ByResults] in
/-- The values of the types of `capColl` without values of quotients are captured as they are. -/
theorem isCap_coll_at {P : Program} {S : List Id} {A : Insts} {W : List (Id × List Ty)}
    (hW : W.all (ownInst P W) = true) : ∀ (n : Nat) {T : Ty} {w : Value}, sizeOf w < n → capColl S A T = true →
      ownTyB W (erase T) = true → Inox.Quotient.HasE O P (erase T) w → isCap P w = false := by
  intro n
  induction n with
  | zero => intro T w h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro T w hn hq ho hw
  cases w <;> try rfl
  case SetV b xs =>
    generalize hT : erase T = T' at ho hw
    cases hw with
    | prim h => cases T' <;> simp at h
    | clo h h' => simp [admitted] at h'
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | set hb _ _ =>
      cases T <;> simp only [erase, reduceCtorEq, Ty.SetType.injEq] at hT
      · next E =>
        simp only [capColl] at hq
        rw [capScalar_erase hq] at hT
        subst hT
        simp only [isCap, hb]
        cases E <;> simp_all [capScalar, Inox.Quotient.scalarT]
      · simp [capColl, capScalar] at hq
  case BagV b xs =>
    generalize hT : erase T = T' at ho hw
    cases hw with
    | prim h => cases T' <;> simp at h
    | clo h h' => simp [admitted] at h'
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | bag => simp [ownTyB] at ho
  case ADTV c tps xs =>
    generalize hT : erase T = T' at ho hw
    cases hw with
    | prim h => cases T' <;> simp at h
    | clo h h' => simp [admitted] at h'
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | adt hs _ _ _ _ =>
      have hn : ∀ s, Inox.Quotient.ctorSort P c = some s → ¬ Inox.Quotient.HoldsQ P (.ADTType s tps) := fun s hs' h => by
        rw [hs] at hs'; cases hs'
        rw [not_holdsQ hW h] at ho; cases ho
      have h1 : (sort_equality P c).isSome = false := Bool.eq_false_iff.mpr fun h => hn _ hs (.quot hs h)
      simp only [isCap, h1, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr fun ⟨s, h2, h3⟩ => hn s h2 h3
  case TupleV xs =>
    generalize hT : erase T = T' at ho hw
    cases hw with
    | prim h => cases T' <;> simp at h
    | clo h h' => simp [admitted] at h'
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | tuple hl hw =>
      cases T <;> simp only [erase, reduceCtorEq, Ty.TupleType.injEq] at hT
      · next Ts =>
        simp only [capColl] at hq
        simp only [ownTyB] at ho
        subst hT
        simp only [isCap]
        simp only [Value.TupleV.sizeOf_spec] at hn
        replace hn : sizeOf xs < n := by omega
        clear * - ih hq ho hl hw hn
        induction xs generalizing Ts with
        | nil => rfl
        | cons x xs ihx =>
          cases Ts with
          | nil => simp [erase_all] at hl
          | cons T Ts =>
          simp only [erase_all] at ho hl hw
          simp only [capColls, ownTysB, Bool.and_eq_true] at hq ho
          simp only [List.cons.sizeOf_spec] at hn
          simp only [Inox.Quotient.isCaps, Bool.or_eq_false_iff]
          exact ⟨ih (by omega) hq.1 ho.1 (hw (x, erase T) (.head _)),
            ihx Ts hq.2 ho.2 (by simpa using hl) (fun p hp => hw p (.tail _ hp)) (by omega)⟩
      all_goals simp [capColl, capScalar] at hq

omit [FunTyping] [ByResults] in
/-- The values of the types of `capColl` without values of quotients are captured as they are. -/
theorem isCap_coll {P : Program} {S : List Id} {A : Insts} {T : Ty} {w : Value} (hq : capColl S A T = true)
    (ho : ownTy P (erase T) = true) (hw : Inox.Quotient.HasE O P (erase T) w) : isCap P w = false := by
  simp only [ownTy, Bool.and_eq_true] at ho
  exact isCap_coll_at ho.2 _ (Nat.lt_succ_self _) hq ho.1 hw

omit [FunTyping] [ByResults] in
/-- Tuples of primitive values are captured as they are. -/
theorem isCap_primTup {P : Program} : ∀ (n : Nat) {w : Value}, sizeOf w < n → primTup w = true → isCap P w = false := by
  intro n
  induction n with
  | zero => intro w h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro w hn h
  cases w <;> try first | rfl | (simp [primTup, Inox.Encoded.IsPrim] at h; done)
  case TupleV xs =>
    simp only [primTup] at h
    simp only [isCap]
    simp only [Value.TupleV.sizeOf_spec] at hn
    replace hn : sizeOf xs < n := by omega
    induction xs with
    | nil => rfl
    | cons x xs ihx =>
      simp only [primTups, Bool.and_eq_true] at h
      simp only [List.cons.sizeOf_spec] at hn
      simp only [Inox.Quotient.isCaps, Bool.or_eq_false_iff]
      exact ⟨ih (by omega) h.1, ihx h.2 (by omega)⟩

open Classical in
omit [FunTyping] in
/-- What a link decodes of the values that the query passes for captured values is alike for the values that
the equality of the semantics finds equal. -/
theorem dec_canon {c x : Id} (hg : L.capG R c x = none) {v v' : Value} (h : canonD v = canonD v') :
    L.dec O (linkCd O R.program) R c x v = L.dec O (linkCd O R.program) R c x v' := by
  simp only [Link.dec, hg]
  exact congrArg (fun z => if h : ∃ u v', Has (L.sig R).cmap.kinds (CodeTy O R L)
      (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))) u ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))) u v' (linkCT O (linkCd O R.program) R L) ∧
      canonD v' = z then h.choose else .UnitV) h

/-- The values of the kind that the link gives the type `T`, a type of `capClsTy`, are compared by the quotients
of the instances `es`, whose values have the type, and the representations of quotients that are of the type
are any values of the type. -/
def capClsOk (R : InputRead) (L : Link) (es : List Id) (T : Ty) : Bool :=
  let P := R.program
  let k := argK L.τ (L.ds R) (L.cg R) T
  capClsTy P (erase T) && (keysIn (L.sig R).eqSorts k && repKind (comparedSorts es.contains (L.sig R).clSorts) k) &&
    (repKind (typedInsts R L es).contains k && setTags L.srt (L.instTargs R) k) &&
    tyBeq (Inox.Lowered.kindTy L.srt (L.instTargs R) k) (erase T) &&
    (Inox.Quotient.detB (Inox.Quotient.inList (quotInsts R L)) (erase T) && flatTyB (pSs P) (erase T) && eqCovB P (erase T)) &&
    cmpT (cmpSorts P) false (erase T) &&
    (let det := Inox.Quotient.detB (Inox.Quotient.inList (quotInsts R L))
     Inox.Quotient.capDeepTy P (Inox.Quotient.capLeafB P (cmpSorts P) det) det (erase T)) &&
    (Inox.Quotient.ctors P).all fun k => (sort_equality P (Inox.Quotient.ctorId k)).all fun f => !R.props.contains f

/-- The variables of types of `capClsTy` that the lambdas of the link capture are as `capClsOk` says. -/
def capsClsB (R : InputRead) (L : Link) (es : List Id) : Bool :=
  L.la.all fun (c, as) => as.all fun p => (L.capG R c p.1).isSome || capPlain (L.ltTy c p.1) ||
    L.capCollQ R (L.ltTy c p.1) || capClsOk R L es (L.ltTy c p.1)

omit [FunTyping] [ByResults] in
theorem mem_zip_left {α β : Type} : ∀ {xs : List α} {ys : List β} {a : α}, xs.length = ys.length → a ∈ xs →
    ∃ b, (a, b) ∈ xs.zip ys
  | x :: xs, [], _, h, _ => by simp at h
  | x :: xs, y :: ys, a, h, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, .head _⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (Nat.succ.inj h) ha
      exact ⟨b, .tail _ hb⟩

omit [FunTyping] [ByResults] in
/-- The values of the types of `N`, which are no function types, hold no function values. -/
theorem foV_of_hasE {P : Program} {N : Ty → Prop} (hN : FlatTys P N) (hNf : ∀ ts u, ¬ N (.FunctionType ts u))
    {T : Ty} {v : Value} (h : Inox.Quotient.HasE O P T v) : N T → FoV v := by
  induction h with
  | @prim T v h => intro _; exact .prim (by cases T <;> cases v <;> simp_all [Inox.Encoded.IsPrim])
  | generic => exact fun _ => .prim rfl
  | tuple hl _ ih =>
    intro hT
    refine .tuple fun x hx => ?_
    obtain ⟨t, ht⟩ := mem_zip_left hl hx
    exact ih _ ht (hN.tuple hT _ (List.of_mem_zip ht).2)
  | set _ _ _ ih => exact fun hT => .set fun x hx => ih x hx (hN.set hT)
  | bag => exact fun hT => by have := hN.noBag hT; simp [notBag] at this
  | map _ _ _ _ _ _ i1 i2 i3 =>
    intro hT
    obtain ⟨n1, n2⟩ := hN.map hT
    exact .map (i3 n2) (fun a b h => i1 a b h n1) fun a b h => i2 a b h n2
  | adt hc hf hl _ _ ih =>
    intro hT
    have ha := hN.ok hT
    simp only [HasTyOk, Bool.and_eq_true] at ha
    obtain ⟨Fs, h1, h2⟩ := ctorTys_of_fieldTys hc hf ha.1
    subst h2
    refine .adt fun x hx => ?_
    obtain ⟨t, ht⟩ := mem_zip_left hl hx
    exact ih _ ht (hN.adt hT h1 _ (List.of_mem_zip ht).2)
  | clo => exact fun hT => (hNf _ _ hT).elim
  | prop => exact fun hT => by have := hN.ok hT; simp [HasTyOk] at this

omit [FunTyping] [ByResults] in
/-- The typed values of a type of `capClsTy` are captured as members of their classes. -/
theorem isCap_of_cls {P : Program} {T : Ty} (h : capClsTy P T = true) {w : Value} (hw : Inox.Quotient.HasE O P T w) :
    isCap P w = true := Inox.Quotient.isCap_of_flag h hw

variable {es : List Id} {F : Value → Prop}

omit [FunTyping] in
/-- **The values that a query passes one value for are captured as one value** (`capDeep`), where they are of a type
of `capClsOk`, and the values have this type. -/
theorem capCls_same (H : ClassHyps O R.program (linkProgram R r L) (quotVals (cmpSorts R.program) O R L es F)
      (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) es.contains (L.sig R).eqSorts (L.sig R).clSorts (L.instTargs R) L.srt
      (quotData (dataOf r) L) (Inox.Quotient.fieldShapes R.program) (LinkRep (cmpSorts R.program) O R.program)
      (dataOf r) (foDatas (dataOf r)))
    (hTW : O.TypingWF R.program) (hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program)
    (hbr : ∀ c f tps x, sort_equality R.program c = some f → ¬ R.props.contains f = true →
      LinkRep (cmpSorts R.program) O R.program f tps x →
      Inox.Quotient.BoolRep O R.program (LinkRep (cmpSorts R.program) O R.program) f tps x)
    (hQt : QuotKinds R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt)
    (hKt : KindTys R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt)
    (hD : Inox.Quotient.DetFields O R.program (Inox.Quotient.inList (quotInsts R L)))
    (hDi : Inox.Quotient.InvDet O R.program (Inox.Quotient.inList (quotInsts R L)))
    {T : Ty} (hc : capClsOk R L es T = true) {w1 w2 w1' w2' : Value}
    (h1 : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (argK L.τ (L.ds R) (L.cg R) T) w1)
    (h2 : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (argK L.τ (L.ds R) (L.cg R) T) w2)
    (hv1 : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (argK L.τ (L.ds R) (L.cg R) T) w1 w1' (linkCT O (linkCd O R.program) R L))
    (hv2 : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (argK L.τ (L.ds R) (L.cg R) T) w2 w2' (linkCT O (linkCd O R.program) R L)) (he : canonD w1' = canonD w2') :
    O.has_type R.program (.Env [] []) w1 (erase T) = true ∧ isCap R.program w1 = true ∧
      isCap R.program w2 = true ∧
        let r := Inox.Quotient.capRep O R.program (Inox.Quotient.fieldShapes R.program) (LinkRep (cmpSorts R.program) O R.program)
        Inox.Quotient.capDeep R.program r w1 = Inox.Quotient.capDeep R.program r w2 ∧
          O.has_type R.program (.Env [] []) (Inox.Quotient.capDeep R.program r w1) (erase T) = true := by
  simp only [capClsOk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2, c3⟩, c4, c5⟩, c6⟩, ⟨c7, -⟩, -⟩, c8⟩, c10⟩, c11⟩ := hc
  have hO := H.sound
  have he0 := tyBeq_eq _ _ c6
  have typed : ∀ {w}, Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (argK L.τ (L.ds R) (L.cg R) T) w →
      Inox.Quotient.TyV O R.program (erase T) w ∧ isCap R.program w = true := fun {w} hw => by
    have a := hasE_of_has hQt hKt (fun _ h => h) c4 c5 hw
    have b := stored_of_has (σ := L.srt) (D := L.instTargs R) (O := O) (Ps := R.program) (fun _ h => h) c4 c5 hw
    rw [he0] at a b
    exact ⟨⟨a, b⟩, isCap_of_cls c1 a⟩
  have hel := H.keeps.el (repKind_clK H.boolKinds.cmp c2 c3)
  have hveq : Inox.Quotient.Veq O R.program w1 w2 true := by
    obtain ⟨b, M, hM⟩ := Inox.Quotient.veq_total hO H.laws.bool (H.bools c3 h1) (H.bools c3 h2)
    have e := hel.eq ⟨h1, hv1⟩ ⟨h2, hv2⟩ (hM M (Int.le_refl _))
    rw [he] at e
    simp only [decide_true] at e
    exact e ▸ ⟨M, hM⟩
  obtain ⟨t1, i1⟩ := typed h1
  obtain ⟨t2, i2⟩ := typed h2
  have hdet : ∀ T' v, Inox.Quotient.detB (Inox.Quotient.inList (quotInsts R L)) T' = true →
      Inox.Quotient.TyV O R.program T' v → O.DetC QEquiv.SQ (.has_type R.program (.Env [] []) v T') true :=
    fun T' v h hv => Inox.Quotient.hasE_closed hTW hO hD hDi hv.1 h hv.2
  obtain ⟨a1, a2⟩ := Inox.Quotient.capDeep_same hO hTW H.laws hS (fun f tps x hx => by
      obtain ⟨-, c, -, -, -, hcf, -⟩ := id hx
      refine hbr c f tps x hcf ?_ hx
      obtain ⟨k, hk⟩ := Inox.Quotient.lookup_of_sort_equality hcf
      obtain ⟨hk, hkc⟩ := Inox.Quotient.lookup_ctor_spec hk
      have := c11 k hk
      rw [hkc, hcf] at this
      simpa using this) (fun _ _ _ => .rfl) (fun T' h => Inox.Quotient.erase_simple _ (Inox.Quotient.detB_simple h)) hdet
    (fun c f θ v w hcf hv hw he => H.congr c f θ v w hcf hv hw he) c10 t1 t2 hveq
  exact ⟨hTW.detC _ _ (hdet _ _ c7 t1), i1, i2, a1, hTW.detC _ _ (hdet _ _ c7 a2)⟩

/-- **The values that `q` replaces those that the lambdas of the link capture by are of one class with them**,
where `q` keeps the values that are no members of classes (`isCap`). -/
theorem capSame_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) {C : Codes} {Cd : Vals}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrep : ∀ c tps vs, sort_equality R.program c = none → C.rep c tps vs = vs)
    (hCd : ∀ g w, Cd.code g w → CodeTy O R L g w) {q : Value → Value}
    (hqk : ∀ w, isCap R.program w = false → q w = w)
    (hqc : ∀ {c : Id} {p : Id × Id}, p ∈ (L.la.lookup c).getD [] → L.capG R c p.1 = none →
      capPlain (L.ltTy c p.1) = false → L.capCollQ R (L.ltTy c p.1) = false → ∀ {w1 w1' w2 w2' : Value},
        CapArg O R L C Cd c p.1 w1 w1' → CapArg O R L C Cd c p.1 w2 w2' → canonD w1' = canonD w2' →
        CSame O R.program (erase (L.ltTy c p.1)) w1 w1 ∧ CSame O R.program (erase (L.ltTy c p.1)) (q w1) (q w2) ∧
          CapAt O R L Cd.code (L.ltTy c p.1) w1 ∧ CapAt O R L Cd.code (L.ltTy c p.1) (q w1)) :
    CapSame q O R L C Cd := by
  refine ⟨fun w hw => hqk w (by
    clear hqc hqk; cases w <;> simp_all [Inox.Encoded.IsPrim, isCap]), ?_⟩
  intro c hs p hp w1 w1' w2 w2' h1 h2 he
  obtain ⟨⟨ps0, b0, g⟩, hg⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨⟨hlaO, hnd, -⟩, -, -, hcp, -⟩ := lamsClosed_lam h hg
  by_cases hcl : L.capG R c p.1 = none ∧ capPlain (L.ltTy c p.1) = false ∧ L.capCollQ R (L.ltTy c p.1) = false
  · -- a member of a class
    obtain ⟨hgN, hpl, hco⟩ := hcl
    obtain ⟨T, hT⟩ : ∃ T, L.laTy R c p.1 = some T := by
      rcases hlaO p hp with ⟨-, hs⟩ | ⟨_, _, _, hg', -⟩
      · exact Option.isSome_iff_exists.mp hs
      · rw [hgN] at hg'; cases hg'
    obtain ⟨rfl, -⟩ := laTy_argN hgN hT
    obtain ⟨a1, a2, a3, a4⟩ := hqc hp hgN hpl hco h1 h2 he
    refine ⟨_, hT, a1, a2, a3, a4, fun k hk => ?_⟩
    rw [capPlain_of_scalar (capKd_spec hk).2.2.1] at hpl; cases hpl
  -- it is enough to show it of values that are captured as they are
  suffices key : ∃ T, L.laTy R c p.1 = some T ∧ CSame O R.program (erase T) w1 w1 ∧
      CSame O R.program (erase T) w1 w2 ∧ CapAt O R L Cd.code T w1 ∧ isCap R.program w1 = false ∧
      isCap R.program w2 = false ∧ ∀ k, L.capKd R c p.1 = some k → k.has w1 by
    obtain ⟨T, a1, a2, a3, a4, a5, a6, a7⟩ := key
    refine ⟨T, a1, a2, ?_, a4, ?_, a7⟩
    · rw [hqk _ a5, hqk _ a6]; exact a3
    · rw [hqk _ a5]; exact a4
  obtain ⟨hH1, hV1⟩ := h1
  obtain ⟨hH2, hV2⟩ := h2
  rcases capQ_spec (capsQ_spec hcp p hp) with ⟨hgN, hq⟩ | ⟨g', hgS, hfn⟩
  · obtain ⟨T, hT⟩ : ∃ T, L.laTy R c p.1 = some T := by
      rcases hlaO p hp with ⟨-, hs⟩ | ⟨_, _, _, hg', -⟩
      · exact Option.isSome_iff_exists.mp hs
      · rw [hgN] at hg'; cases hg'
    obtain ⟨rfl, hTN⟩ := laTy_argN hgN hT
    refine ⟨_, hT, ?_⟩
    by_cases hpl : capPlain (L.ltTy c p.1) = true
    · have e1 := dec_plain (O := O) (cd := linkCd O R.program) hgN hpl hH1 hV1
      have e2 := dec_plain (O := O) (cd := linkCd O R.program) hgN hpl hH2 hV2
      obtain rfl : w1 = w2 := by rw [← e1, ← e2, dec_canon hgN he]
      rw [lamKind_plain hgN] at hH1
      obtain ⟨hb, hpr, -, -⟩ := has_plain hpl (has_tdK.mp hH1)
      have hc : CVal O R.program (erase (L.ltTy c p.1)) w1 := by
        rw [capPlain_erase hpl]
        exact val_fo (foTy_plain hpl) (foKeys_plain hpl) (hb _ _)
      have hs : CSame O R.program (erase (L.ltTy c p.1)) w1 w1 := .step (cstep_self hc.selfT)
      have hi : isCap R.program w1 = false := by
        exact isCap_primTup _ (Nat.lt_succ_self _) hpr
      refine ⟨hs, hs, .inl ⟨?_, ?_, foV_primTup hpr⟩, hi, hi, fun k hk => ?_⟩
      · rw [capPlain_erase hpl]; exact typed_plain hTW hO hpl (hb O R.program)
      · rw [capPlain_erase hpl]; exact cmpT_plain hpl
      · obtain ⟨-, -, hsc, rfl⟩ := capKd_spec hk
        exact valK_of_baseV hsc (has_scalar hsc (has_tdK.mp hH1)).1
    · -- a set, a map or a construction of a plain sort, passed as its value
      have hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true := by
        rcases hTN with hI | ⟨hS, -⟩
        · rw [hI] at hpl; exact absurd rfl hpl
        · exact hS
      have hq : L.capCollQ R (L.ltTy c p.1) = true := by
        cases hco : L.capCollQ R (L.ltTy c p.1) with
        | true => rfl
        | false => exact (hcl ⟨hgN, by simpa using hpl, hco⟩).elim
      obtain ⟨a1, a2, a3, a4⟩ := dec_coll off hO hTW hK hS hrep hC hgN hq hH1 hV1
      obtain ⟨b1, b2, b3, b4⟩ := dec_coll off hO hTW hK hS hrep hC hgN hq hH2 hV2
      rw [← dec_canon hgN he] at b1
      have hi : ∀ {w}, O.has_type R.program (.Env [] []) w (erase (L.ltTy c p.1)) = true →
          isCap R.program w = false := fun {w} hw => by
        simp only [Link.capCollQ, Bool.and_eq_true] at hq
        exact isCap_coll hq.1.1.1.2 hq.1.1.2 (Inox.Quotient.tyV_of_type hTW hO (erase_erase _) hw).1
      exact ⟨.trans a1 (.symm a1), .trans a1 (.symm b1), .inl ⟨a2, a3, a4⟩, hi a2, hi b2,
        fun k hk => absurd (capPlain_of_scalar (capKd_spec hk).2.2.1) hpl⟩
  · -- a function value, passed as its code
    have hkk : (L.sig R).lamKind c p.1 = .code g' := by simp only [Link.sig, hgS, hfn]
    have code : ∀ {w w'}, Has (L.sig R).kinds Cd ((L.sig R).lamKind c p.1) w →
        VK (L.sig R).cmap C ((L.sig R).lamKind c p.1) w w' (linkCT O (linkCd O R.program) R L) →
        Cd.code g' w ∧ isCap R.program w = false ∧
          ∃ j, w' = .IntV j ∧ TypedCodeOf O R.program (linkCd O R.program) (L.dTy R g') w j := by
      intro w w' hH hV
      rw [hkk] at hH hV
      cases hH with | code hcd =>
      obtain ⟨_, _, _, j, B, hwe, rfl, hj, hb⟩ := vk_code_clo hV
      rw [codesAt_of_code hC] at hj
      rw [← hwe] at hb
      exact ⟨hcd, by rw [hwe]; rfl, j, rfl, codeOf_codesAt hj hb, codeTy_val (hCd _ _ hcd)⟩
    obtain ⟨c1, i1, j1, rfl, t1⟩ := code hH1 hV1
    obtain ⟨c2, i2, j2, rfl, t2⟩ := code hH2 hV2
    obtain rfl : j1 = j2 := by simpa [canonD] using he
    obtain ⟨Ts, U, happ, hla⟩ : ∃ Ts U, L.appTy R g' = some (.FunctionType Ts U) ∧
        L.laTy R c p.1 = some (.FunctionType Ts U) := by
      rcases hlaO p hp with ⟨hn, -⟩ | ⟨g'', Ts, U, hg'', happ, hla⟩
      · rw [hgS] at hn; cases hn
      · rw [hgS] at hg''; cases hg''; exact ⟨Ts, U, happ, hla⟩
    have hdT : L.dTy R g' = .FunctionType Ts U := by simp only [Link.dTy, happ, Option.getD_some]
    rw [hdT] at t1 t2
    have hs := fun {u w j} => TypedCodeOf.csame (u := u) (w := w) (j := j) (T := .FunctionType Ts U)
      (classCodes_chain (O := O) (P := R.program) hO.toSoundRest)
    refine ⟨_, hla, hs t1 t1, hs t1 t2, .inr ⟨g', Ts, U, rfl, happ, c1⟩, i1, i2, fun k hk => ?_⟩
    obtain ⟨-, hgn, -⟩ := capKd_spec hk
    rw [hgS] at hgn; cases hgn

/-- **The members of the classes that the lambdas of a link capture are of one class with the captured values**, for
the captured sets of values of quotients too (`capsClsB`). -/
theorem capSame_quot (off : ¬ByResults.on) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) (hcl : capsClsB R L es = true)
    (H : ClassHyps O R.program (linkProgram R r L) (quotVals (cmpSorts R.program) O R L es F)
      (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) es.contains (L.sig R).eqSorts (L.sig R).clSorts (L.instTargs R) L.srt
      (quotData (dataOf r) L) (Inox.Quotient.fieldShapes R.program) (LinkRep (cmpSorts R.program) O R.program)
      (dataOf r) (foDatas (dataOf r)))
    (hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program)
    (hbr : ∀ c f tps x, sort_equality R.program c = some f → ¬ R.props.contains f = true →
      LinkRep (cmpSorts R.program) O R.program f tps x →
      Inox.Quotient.BoolRep O R.program (LinkRep (cmpSorts R.program) O R.program) f tps x)
    (hQt : QuotKinds R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt)
    (hKt : KindTys R.program (L.ctorKinds R) (typedInsts R L es).contains (L.instTargs R) L.srt)
    (hD : Inox.Quotient.DetFields O R.program (Inox.Quotient.inList (quotInsts R L)))
    (hDi : Inox.Quotient.InvDet O R.program (Inox.Quotient.inList (quotInsts R L)))
    {N : Ty → Prop} (hN : FlatTys R.program N) (hNf : ∀ ts u, ¬ N (.FunctionType ts u))
    (hNi : ∀ T, Inox.Quotient.detB (Inox.Quotient.inList (quotInsts R L)) T = true → flatTyB (pSs R.program) T = true →
      EqCov R.program T → N T) :
    CapSame (linkCap (cmpSorts R.program) O R F) O R L
      (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (quotVals (cmpSorts R.program) O R L es F) := by
  have hO := H.sound
  have hw : ∀ v, linkCap (cmpSorts R.program) O R F v = if isCap R.program v then
      Inox.Quotient.capDeep R.program (Inox.Quotient.capRep O R.program (Inox.Quotient.fieldShapes R.program)
        (LinkRep (cmpSorts R.program) O R.program)) v else v :=
    fun v => by
      have ha := linkCh_agrees (E := cmpSorts R.program) (O := O) (R := R) (F := F)
      simp only [linkCap, capMem, funext (Inox.Quotient.capOf_with ha.2)]
  refine capSame_link off hO hTW h ?_ H.inj ?_ (fun g w (h : FnVal _ _ _ _ _ _ _) => h.1) (fun w hc => by rw [hw, hc]; rfl) ?_
  · by_cases hHQ : HasQuotients R.program
    · rw [linkCodes_of_eq hHQ]; rfl
    · rw [linkCodes_of_noEq hHQ]
  · intro c tps vs hcn
    rw [H.rep]; exact Inox.Lowered.chosenRep_own hcn tps vs
  intro c p hp hgN hpl hco w1 w1' w2 w2' ⟨h1, hv1⟩ ⟨h2, hv2⟩ he
  have hc : capClsOk R L es (L.ltTy c p.1) = true := by
    cases hl : L.la.lookup c with
    | none => rw [hl] at hp; cases hp
    | some as =>
      rw [hl] at hp
      have := List.all_eq_true.mp (List.all_eq_true.mp hcl _ (Inox.Lowered.mem_of_lookup hl)) p hp
      simpa [hgN, hpl, hco] using this
  rw [lamKind_plain hgN] at h1 h2 hv1 hv2
  obtain ⟨t1, i1, i2, hs, hs'⟩ := capCls_same H hTW hS hbr hQt hKt hD hDi hc (has_tdK.mp h1) (has_tdK.mp h2) (vk_tdK hv1)
    (vk_tdK hv2) (canon_untdK hv2 hv1 he)
  simp only [capClsOk, Bool.and_eq_true] at hc
  have hNT := hNi _ hc.1.1.1.2.1.1 hc.1.1.1.2.1.2 (eqCovB_ok hc.1.1.1.2.2)
  have hcm := hc.1.1.2
  -- a typed value is of one class with itself, without function values
  have good : ∀ {w}, O.has_type R.program (.Env [] []) w (erase (L.ltTy c p.1)) = true →
      CSame O R.program (erase (L.ltTy c p.1)) w w ∧
        CapAt O R L (quotVals (cmpSorts R.program) O R L es F).code (L.ltTy c p.1) w := fun {w} hw => by
    obtain ⟨a, b⟩ := Inox.Quotient.tyV_of_type hTW hO (erase_erase _) hw
    exact ⟨csame_refl hO hTW ⟨tcv_of_hasE hO hTW hN a b hNT, fun on => absurd on off⟩, .inl ⟨hw, hcm, foV_of_hasE hN hNf a hNT⟩⟩
  have e : linkCap (cmpSorts R.program) O R F w1 = linkCap (cmpSorts R.program) O R F w2 := by
    simp only [hw, i1, i2, ite_true]
    exact hs
  have tq : O.has_type R.program (.Env [] []) (linkCap (cmpSorts R.program) O R F w1) (erase (L.ltTy c p.1)) = true := by
    simp only [hw, i1, ite_true]
    exact hs'
  exact ⟨(good t1).1, by rw [← e]; exact (good tq).1, (good t1).2, (good tq).2⟩

end

end Inox.Joined
