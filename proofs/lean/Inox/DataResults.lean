/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnVars
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of the values of datatypes that hold functions

Functions may give values of datatypes that hold functions, and these may give values of the datatype in turn,
as the tail of a stream does. The functions have encodings where the encoded values that relate to typed
results are typed, and where results are the same if their encodings are (`SameTy`). Neither follows from the
size of values, as the results of a function aren't parts of it. Typing is an induction on what a
typing needs (`needs_induct`), and sameness is one on its depth, which is lower at the results of functions.

`dataSorts_pos` gives both for the sorts of `DataSortsInv` whose fields are of types of `PosTy`.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- A value of a sort has fields of the types of its constructor. -/
theorem sort_params (hO : O.Sound) (hT : O.Answered) {Q : Program} {s c : Id} {args tys : List Ty}
    {tps : List Id} {I : Option Id} {vs : List Value} (hs : SortDef Q s tps I)
    (hv : O.has_type Q (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true) :
    ∃ ps, CtorDef Q c s ps ∧ O.params_have_types Q (.Env (bind_types tps args []) []) vs ps = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
  simp only [hss, env_types, Inox.Bridge.resolve_all_empty hO] at hv
  split at hv
  · next c1 s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨rfl, -⟩, hpar, -⟩ := hv
    exact ⟨fields, ⟨c1, hc⟩, hpar⟩
  · cases hv

/-- The type that the type of a field refines is without refinements. -/
theorem FieldEnc.erased {pred : Id → Expr → Expr → Prop} {F F' B : Ty} (h : FieldEnc N pred F F' B) :
    erase B = B := by
  induction h with
  | base h => exact h
  | refine _ _ ih => exact ih

/-! ## Sameness -/

/-- The fields of a constructor are the same where their encodings are. -/
theorem fields_same (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    {d : Int} (hl : args.length = tps.length) {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameBelow O Ps P N R E T0 S d T k n)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsEnc N pr field tps args ps ps' ks)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∀ {vs vs' ws ws' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') → (∀ v ∈ vs, sizeOf v < n) → (∀ v ∈ ws, sizeOf v < n) →
      ∀ vars vars', O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars') ws ps = true →
      all_same_upto_with O O.answer Ps d vs ws = all_same_upto_with O qa P d vs' ws' := by
  induction h with
  | nil => intro _ _ _ _ h1 h2 _ _ _ _ _ _; cases h1; cases h2; simp only [all_same_upto_with]
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ _ _ h1 h2 hs hs' vars vars' hv hw
    cases h1 with
    | tupleCons r1 r2 =>
    cases h2 with
    | tupleCons r3 r4 =>
    obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, u1, u2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hw
    cases q
    have he := hfe _ _ hk
    have hB := hF.erased
    have t0 := field_base hO hT hF t1
    rw [(field_typing hO hT hl hB he Ps vars _).1] at t0
    have u0 := field_base hO hT hF u1
    rw [(field_typing hO hT hl hB he Ps vars' _).1] at u0
    simp only [all_same_upto_with]
    rw [hf _ _ hk _ _ _ _ (hs _ List.mem_cons_self) (hs' _ List.mem_cons_self) r1 r3 t0 u0 qa hqa,
      ih r2 r4 (fun v hv => hs v (List.mem_cons_of_mem _ hv))
        (fun v hv => hs' v (List.mem_cons_of_mem _ hv)) _ _ t2 u2]

/-- The values of a sort below a size are the same at a depth where their encodings are, where those of its fields
are. -/
theorem sort_same (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {n : Nat} {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pr field s args k tps) {d : Int} (hd : 0 < d)
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameBelow O Ps P N R E T0 S d T k n) :
    SameBelow O Ps P N R E T0 S d (.ADTType s args) k (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  -- values of constructors, of fields of the kinds of the constructor
  have key : ∀ {c c2 : Id} {tys tys' us us' : List Ty} {vs vs' ws ws' : List Value},
      sort_equality Ps c = none → sort_equality P c = none →
      (∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      (∀ ks, CtorKind S c2 s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws')) →
      sizeOf (Value.ADTV c tys vs) < n + 1 → sizeOf (Value.ADTV c2 us ws) < n + 1 →
      O.has_type Ps (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true →
      O.has_type Ps (.Env [] []) (.ADTV c2 us ws) (.ADTType s args) = true →
      SameUpAt O Ps P d (.ADTV c tys vs) (.ADTV c tys' vs') (.ADTV c2 us ws) (.ADTV c2 us' ws') := by
    intro c c2 tys tys' us us' vs vs' ws ws' e1 e2 r1 r2 hs hs' hv hw qa hqa
    rw [same_upto_adt hd e1, same_upto_adt hd e2]
    by_cases hc : c = c2
    swap
    · simp [hc]
    subst hc
    obtain ⟨ps, hd1, p1⟩ := sort_params hO hT h.sortS hv
    obtain ⟨_, hd2, p2⟩ := sort_params hO hT h.sortS hw
    obtain rfl := hd1.eq hd2
    obtain ⟨ps', ks, -, hk, hF⟩ := h.ctorS c ps hd1
    rw [fields_same hO hT h.len hfe hf hF hqa (r1 ks hk) (r2 ks hk) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs'
      omega) _ _ p1 p2]
  have kinds : ∀ {c s' : Id} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .adt s' →
      S.ctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, fs0, h0, rfl⟩ | ⟨_, _, e, _, _⟩
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
    · cases e
  have kindsP : ∀ {c s' : Id} {κs : List Kind} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .app s' κs →
      S.pctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple ((substFields κs fs).map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' κs fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, _⟩ | ⟨fs0, κs', e, h0, rfl⟩
    · cases e
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
  intro a a' b b' hs hs' ha hb ta tb
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · have ha0 := ha
    have hb0 := hb
    cases ha with
    | adt h1 r1 _ =>
    cases hb with
    | adt h2 r2 _ =>
    have hcS := sort_equality_ctorQ (hB.ctorS _ _ _ h1)
    have hcP := sort_equality_ctorQ (hB.ctor _ _ _ h1)
    cases hq : S.eqs s with
    | some f =>
      -- a sort with an equality: `same_upto` compares its values as `Equals` does
      rw [hq] at hcS hcP
      exact fun qa hqa => leaf_sameUp hB.eqs (fun d hd => same_upto_eq_adt hd hcS _ _ _)
        (fun _ d hd => same_upto_eq_adt hd hcP _ _ _) ha0 hb0
        (hB.quot.total s (by simp [hq]) _ _ _ _ ha0 hb0) qa hqa d
    | none =>
    rw [hq] at hcS hcP
    exact key hcS hcP (kinds rfl h1 r1) (kinds rfl h2 r2) hs hs' ta tb
  · cases ha with
    | app h1 r1 _ _ =>
    cases hb with
    | app h2 r2 _ _ =>
    exact key (sort_equality_ctor (hB.pctorS _ _ _ h1)) (sort_equality_ctor (hB.pctor _ _ _ h1))
      (kindsP rfl h1 r1) (kindsP rfl h2 r2) hs hs' ta tb

/-! ## The sorts -/

/-- Tuples are the same at a depth where their components are, below a size. -/
theorem tuple_sameBelow (hO : O.Sound) (hT : O.Answered) {d : Int} (hd : 0 < d) {n : Nat} {t : Ty} {ts : List Ty} {k : Kind}
    {ks : List Kind} (h1 : SameBelow O Ps P N R E T0 S d t k n)
    (h2 : SameBelow O Ps P N R E T0 S d (.TupleType ts) (.tuple ks) n) :
    SameBelow O Ps P N R E T0 S d (.TupleType (t :: ts)) (.tuple (k :: ks)) n := by
  intro a a' b b' hs hs' ha hb ta tb qa hqa
  cases ha with
  | tupleCons r1 r2 =>
  cases hb with
  | tupleCons r3 r4 =>
  obtain ⟨v, vs, e1, hv, hvs⟩ := (tuple_cons_iff hO hT).1 ta
  obtain ⟨w, ws, e2, hw, hws⟩ := (tuple_cons_iff hO hT).1 tb
  cases e1
  cases e2
  simp at hs hs'
  have c1 := h1 _ _ _ _ (by omega) (by omega) r1 r3 hv hw qa hqa
  have c2 := h2 _ _ _ _ (by simp; omega) (by simp; omega) r2 r4 hvs hws qa hqa
  rw [same_upto_tuple hd, same_upto_tuple hd] at c2
  rw [same_upto_tuple hd, same_upto_tuple hd]
  simp only [all_same_upto_with]
  rw [c1, c2]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  {X G : Ty → Kind → Prop} (hA : AsmsFns S Ps fun t k => X t k ∨ G t k) {A : Id → Bool} (hfo : S.fo A)
  (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
  (hpk : S.ParamFo A)
  (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
  {Te : Nat → Ty → Prop} (hTe : TysAt O N S.quant Te T0 [] [])
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f') {Y : Bool → Id → List Ty → Kind → Prop}
  {D : Id → List Ty → Kind → Prop}
  (hY : SortsAlike O Ps P N R E T0 S Y)
  (hp : ∀ t k, PosTy S N Te (PartsC O Ps P N R T0 S Te) (fun _ => True) X Y G D t k →
    erase t = t → plain (encTy N t))
  (hpA : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) X Y false t k → erase t = t →
    plain (encTy N t))
  (hX : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) X Y
      (.FunctionType ts u) (.fn ks k) → X (.FunctionType ts u) (.fn ks k) →
    (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    Admits O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
  (hadm : ∀ ts u ks k,
    PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D
      (.FunctionType ts u) (.fn ks k) →
    G (.FunctionType ts u) (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
    AdmitsFwd O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
  {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {B0 : Ty → Kind → Prop}
  (hD : DataSortsInv O Ps P S N pred B0 D)
  (hB0 : ∀ t k, B0 t k → PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k)
  (hBn : ∀ t k, B0 t k → noDrops N S t = true)
  (hDa : ∀ s args k, D s args k → tidyFrees (keptAt N S) args = true)
  (hpr : ∀ s args k, D s args k → ∀ tps, args.length = tps.length → PredsFwd O Ps P N R E T0 S
    (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
  (hI : ∀ s args k, D s args k → InvFwd O Ps P N R E T0 S s args k)

theorem DataTy.pos {ok : Ty → Prop} {F : Kind → Prop} {B : Ty → Kind → Prop}
    (hb : ∀ t k, B t k → PosTy S N Te ok F X Y G D t k) {t : Ty} {k : Kind}
    (h : DataTy B D t k) : PosTy S N Te ok F X Y G D t k := by
  induction h with
  | base h => exact hb _ _ h
  | sort h => exact .sort h
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

theorem DataTy.noDrops {B : Ty → Kind → Prop} (hb : ∀ t k, B t k → noDrops N S t = true) {t : Ty} {k : Kind}
    (h : DataTy B D t k) : noDrops N S t = true := by
  induction h with
  | base h => exact hb _ _ h
  | sort _ => simp only [Inox.Encoded.noDrops]
  | tupleCons _ _ ih ihr =>
    simp only [Inox.Encoded.noDrops, noDropsAll] at ihr ⊢
    simp only [ih, ihr, Bool.and_self]

include hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hTe ha hY hpA hX

/-- The types of `FnsTyAt` correspond in both directions. -/
theorem posTy_base {b : Bool} {t : Ty} {k : Kind}
    (h : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) X Y b t k) (ht : erase t = t)
    (hkf : argFo A k = true) : (b = true → EncAlike O Ps P N R E T0 S t k) ∧ ArgAlike O Ps P N R E T0 S t k ∧
      SameTy O Ps P N R E T0 S t k := by
  have := fnTyAt_alike hB hR hK hSo hF htot hFt (hA.mono fun _ _ h => .inl h) hfo hq hpk hC hs hTe ha hY
    h (fun t k h' ht => by
      rw [Inox.Bridge.resolve_empty hB.sound]; exact hpA t k h' ht)
    (fun ts u ks k h1 h2 h3 h4 => by rw [Inox.Bridge.resolve_empty hB.sound]; exact hX ts u ks k h1 h2 h3 h4) ht hkf
  rw [Inox.Bridge.resolve_empty hB.sound] at this
  exact this.2

include hD hB0

/-- The values of the types of `PosTy` are the same where their encodings are. -/
theorem posTy_same {t : Ty} {k : Kind}
    (h : PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k)
    (ht : erase t = t) : SameTy O Ps P N R E T0 S t k := by
  have hO := hB.sound
  have hT := hB.typing
  have base := @posTy_base _ _ _ _ _ _ _ _ _ _ _ _ _ hB hR _ hK hSo hF htot hFt _ _ hA _ hfo hq hpk hC hs _ hTe ha
    _ hY hpA hX
  -- at a depth, from the depth below and the sorts below a size
  have step : ∀ d : Int, 0 < d → (∀ {t k}, PosTy S N Te (PartsC O Ps P N R T0 S Te)
        (argFo A · = true) X Y G D t k → erase t = t → SameTyAt O Ps P N R E T0 S (d - 1) t k) →
      ∀ n, (∀ s args k, D s args k → SameBelow O Ps P N R E T0 S d (.ADTType s args) k n) →
      ∀ {t k}, PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k →
        erase t = t → SameBelow O Ps P N R E T0 S d t k n := by
    intro d hd low n hsort t k h ht
    induction h with
    | base h hk _ => exact fun a a' b b' _ _ => (base h ht hk).2.2.at d a a' b b'
    | sort h => exact hsort _ _ _ h
    | fn hg hts hk hu _ _ =>
      simp only [erase, Ty.FunctionType.injEq] at ht
      exact fun a a' b b' _ _ => fn_sameTyAt hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht.1
        (base hts (by simp only [erase, ht.1]) hk).2.1 hd (low hu ht.2) a a' b b'
    | drop hg hts hk hu hku _ _ _ _ =>
      simp only [erase, Ty.FunctionType.injEq] at ht
      exact fun a a' b b' _ _ => fn_sameTyAt hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht.1
        (base hts (by simp only [erase, ht.1]) hk).2.1 hd
        ((base hu (by simpa only [erase] using ht.2) hku).2.2.at (d - 1)) a a' b b'
    | tupleCons _ _ ih ihr =>
      simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
      have h1 := ih ht.1
      have h2 := ihr (by simp only [erase, ht.2])
      exact tuple_sameBelow hO hT hd h1 h2
    | set _ _ _ ih =>
      simp only [erase, Ty.SetType.injEq] at ht
      exact fun a a' b b' hs hs' => set_sameBelow hO hT hd (ih ht) a a' b b' (Nat.lt_succ_of_lt hs)
        (Nat.lt_succ_of_lt hs')
    | map _ _ _ _ _ _ _ ih ihv =>
      simp only [erase, Ty.MapType.injEq] at ht
      exact fun a a' b b' hs hs' => map_sameBelow hB.toBaseCore.eqs hT hd (ih ht.1) (ihv ht.2) a a' b b'
        (Nat.lt_succ_of_lt hs) (Nat.lt_succ_of_lt hs')
  have all : ∀ (m : Nat) (d : Int), d ≤ m → ∀ {t k},
      PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k →
        erase t = t → SameTyAt O Ps P N R E T0 S d t k := by
    intro m
    induction m with
    | zero =>
      intro d hd t k _ _ a a' b b' _ _ _ _ qa _
      rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]
    | succ m ih =>
      intro d hm t k h ht
      by_cases hd : 0 < d
      swap
      · intro a a' b b' _ _ _ _ qa _
        rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]
      have low := @ih (d - 1) (by omega)
      have sorts : ∀ n s args k, D s args k → SameBelow O Ps P N R E T0 S d (.ADTType s args) k n := by
        intro n
        induction n with
        | zero => exact fun _ _ _ _ _ _ _ _ h _ => absurd h (Nat.not_lt_zero _)
        | succ n ihn =>
          intro s args k hs
          obtain ⟨-, -, tps, hE⟩ := hD s args k hs
          exact sort_same hB.toBaseCore hE hd (fun T k h => h.2) fun T k h =>
            step d hd low n ihn (h.1.pos hB0) h.2
      exact SameBelow.all fun n => step d hd low n (sorts n) h ht
  exact .of_at fun d => all d.toNat d (by omega) h ht

include hadm hpr hI hBn

/-- What relates to a value of a type of `PosTy` and is admissible at the encoded type is of this type. -/
theorem posTy_pair {t : Ty} {k : Kind}
    (h : PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k)
    (ht : erase t = t) (hnd : noDrops N S t = true) {v v' : Value} (hr : RelA O P N R E T0 S t k v v')
    (hv : O.has_type Ps (.Env [] []) v t = true) : O.has_type P (.Env [] []) v' (encTy N t) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have base := @posTy_base _ _ _ _ _ _ _ _ _ _ _ _ _ hB hR _ hK hSo hF htot hFt _ _ hA _ hfo hq hpk hC hs _ hTe ha
    _ hY hpA hX
  have same := @posTy_same _ _ _ _ _ _ _ _ _ _ _ _ _ hB hR _ hK hSo hF htot hFt _ _ hA _ hfo hq hpk hC hs _ hTe ha
    _ _ hY hpA hX _ _ hD hB0
  refine needs_induct hT (X := fun q => ∀ v t k, q = .has_type Ps (.Env [] []) v t →
    PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D t k → erase t = t →
    noDrops N S t = true →
    ∀ v', RelA O P N R E T0 S t k v v' → O.has_type P (.Env [] []) v' (encTy N t) = true) ?_
    (hT.det hO (q := .has_type Ps (.Env [] []) v t) hv) v t k rfl h ht hnd v' hr
  clear h ht hnd hr hv v v' t k
  rintro q hd ih v t k rfl h ht hnd v' hr
  have hv : O.has_type Ps (.Env [] []) v t = true := hT.detC _ _ hd
  have hZ := NeedsClosed.all (O := O) (.has_type Ps (.Env [] []) v t)
  -- tuples of values whose typing the typing of `v` needs
  have tuples : ∀ {T K}, PosTy S N Te (PartsC O Ps P N R T0 S Te) (argFo A · = true) X Y G D T K →
      erase T = T → noDrops N S T = true → ∀ ts ks vs vs', T = .TupleType ts → K = .tuple ks →
      NeedsAll O (.has_type Ps (.Env [] []) v t) (.have_types Ps (.Env [] []) vs ts) →
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      admissible O P (O.lambdas P) (encTy N (.TupleType ts)) (.TupleV vs') = true →
      O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType ts) = true →
      O.has_type P (.Env [] []) (.TupleV vs') (encTy N (.TupleType ts)) = true := by
    intro T K h ht hnd
    induction h with
    | base h hk =>
      rintro ts ks vs vs' rfl rfl - r c tv
      exact ((base h ht hk).1 rfl [] []).pair _ _ ⟨r.toE, c⟩ tv
    | sort _ => rintro ts ks vs vs' e; cases e
    | fn _ _ _ _ _ _ | drop _ _ _ _ _ _ _ _ _ => rintro ts ks vs vs' e; cases e
    | set _ _ _ _ | map _ _ _ _ _ _ _ _ _ => rintro ts ks vs vs' e; cases e
    | tupleCons hk _ _ ihr =>
      rintro ts ks vs vs' e1 e2 hz r c tv
      cases e1
      cases e2
      simp only [noDrops, noDropsAll, Bool.and_eq_true] at hnd
      simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
      cases r with
      | tupleCons r1 r2 =>
      obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 tv
      cases e
      rw [encTy, encTys] at c ⊢
      have c := admissible_cons c
      rw [← encTy] at c
      have g := ihr (by simp only [erase, ht.2]) (by simp only [noDrops, hnd.2]) _ _ _ _ rfl rfl
        (hz.tail (needs_tail hT)) r2 c.2 t2
      rw [encTy] at g
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl,
        ih _ (hz.tail (needs_head hT)) _ _ _ rfl hk ht.1 hnd.1 _ ⟨r1.toE, c.1⟩, g⟩
  obtain ⟨⟨w, r, hE⟩, c⟩ := hr
  have cw : admissible O P (O.lambdas P) (encTy N t) w = true := by
    rw [Inox.QEquiv.admissible_ev P _ _ hE]; exact c
  cases h with
  | base h hk => exact ((base h ht hk).1 rfl [] []).pair _ _ ⟨⟨w, r, hE⟩, c⟩ hv
  | @fn ts u ks k hg hts hk hu htd =>
    have ad := hadm _ _ _ _ (.fn hg hts hk hu htd) hg ht
    have ht' := ht
    simp only [erase, Ty.FunctionType.injEq] at ht'
    simp only [noDrops, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have htu : tidyFree (keptAt N S) u = true := htd.resolve_right (by rw [hnd.1]; exact Bool.false_ne_true)
    have b := base hts (by simp only [erase, ht'.1]) hk
    exact fn_pair hB.toBaseCore hR hK hs ha ht'.1 ht'.2 b.2.1
      (congr_fwd hB hSo hF htot hR hFt (hA ⟨_, _, _, .inr hg⟩) ht'.1 b.2.1 b.2.2 (same hu ht'.2)) ad
      hZ (TR := Tidy O P N (keptAt N S) u) (fun x x' hx hr _ _ => ih _ hx _ _ _ rfl hu ht'.2 hnd.2 _ hr) .one ⟨⟨w, r, hE⟩, c⟩
      (fun _ _ _ _ _ _ _ => .free htu) hv
  | drop _ _ _ _ _ _ _ _ hdd =>
    simp only [noDrops, Bool.and_eq_true] at hnd
    rw [hdd] at hnd
    exact absurd hnd.1 (by decide)
  | tupleCons hk hr =>
    rw [← has_type_ev hT hE]
    obtain ⟨vs, vs', rfl, rfl⟩ := rel_tuple_inv r rfl
    exact tuples (.tupleCons hk hr) ht hnd _ _ _ _ rfl rfl (.one (needs_tuple hT)) r cw hv
  | set hk hn =>
    rw [← has_type_ev hT hE]
    simp only [erase, Ty.SetType.injEq] at ht
    simp only [noDrops] at hnd
    rw [encTy] at cw
    refine set_rel_typed hB.toBaseCore r hv ?_
    rintro _ _ _ _ rfl rfl x hx x' hx' r -
    exact ih _ (needs_set hT hx) _ _ _ rfl hk ht hnd _ ⟨r.toE, admissible_set cw x' hx'⟩
  | map hk hv' hn hn' _ _ hkk =>
    rw [← has_type_ev hT hE]
    simp only [erase, Ty.MapType.injEq] at ht
    simp only [noDrops, Bool.and_eq_true] at hnd
    rw [encTy] at cw
    refine map_rel_typed hB.toBaseCore r hv ?_
    rintro _ _ _ _ _ _ _ _ rfl rfl
    have c := admissible_map cw
    exact ⟨fun r _ => ih _ (.one (needs_default hT)) _ _ _ rfl hv' ht.2 hnd.2 _ ⟨r.toE, c.1⟩,
      fun k w k' w' hm hm' r1 r2 _ _ =>
        ⟨ih _ (needs_map hT hm).1 _ _ _ rfl hk ht.1 hnd.1 _ ⟨r1.toE, (c.2 k' w' hm').1⟩,
          ih _ (needs_map hT hm).2 _ _ _ rfl hv' ht.2 hnd.2 _ ⟨r2.toE, (c.2 k' w' hm').2⟩⟩⟩
  | sort h =>
    rw [← has_type_ev hT hE]
    obtain ⟨hea, -, tps, hS⟩ := hD _ _ _ h
    exact sort_pair (R := R) (m := sizeOf w) hO hT .admissible
      hZ hS hea (hpr _ _ _ h tps hS.len) (hI _ _ _ h) id (fun T k h => h.2)
      (fun T k h x x' _ hx r hx' c => ih _ hx _ _ _ rfl (h.1.pos hB0) h.2
        (h.1.noDrops hBn) _ ⟨r.toE, c⟩) (Nat.lt_succ_self _)
      .one r hv cw

include hp hDa in
/-- The values of the sorts of `DataSortsInv`, with fields of types of `PosTy` that these sorts are of, have
encodings of the encoded sorts, and are the same where these are. -/
theorem dataSorts_pos {s : Id} {args : List Ty} {k : Kind} (hd : D s args k) :
    EncPos O Ps P N R E T0 S (.ADTType s args) k ∧ SameTy O Ps P N R E T0 S (.ADTType s args) k := by
  have hO := hB.sound
  have hT := hB.typing
  have base := @posTy_base _ _ _ _ _ _ _ _ _ _ _ _ _ hB hR _ hK hSo hF htot hFt _ _ hA _ hfo hq hpk hC hs _ hTe ha
    _ hY hpA hX
  have pair := @posTy_pair _ _ _ _ _ _ _ _ _ _ _ _ _ hB hR _ hK hSo hF htot hFt _ _ hA _ hfo hq hpk hC hs _ hTe ha
    _ _ hY hpA hX hadm _ _ hD hB0 hBn hpr hI
  have hee : erase (.ADTType s args) = .ADTType s args := by simp only [erase, (hD s args k hd).1]
  have fwd : ∀ n s args k, D s args k →
      FwdBelow O Ps P N R E T0 S (.ADTType s args) (.ADTType s (encTys N args)) k n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨hea, -, tps, hE⟩ := hD s args k hd
      refine sort_fwdBelow hO hT hE hea (hpr s args k hd tps hE.len) (hI s args k hd) (fun T k h => h.2)
        fun T k h => ?_
      obtain ⟨h0, ht⟩ := h
      have hnd := h0.noDrops hBn
      have h := DataTy.pos hB0 h0
      clear h0
      induction h with
      | base h hk htf => exact ((base h ht hk).1 rfl).pos htf |>.below hT n
      | sort h => rw [encTy]; exact ih _ _ _ h
      | fn hg hts hk hu htd _ =>
        intro v _ hv
        obtain ⟨w, f', q, r, c, -⟩ := (hadm _ _ _ _ (.fn hg hts hk hu htd) hg ht).fwd v (fn_parts hO hT hv).2.2.2.2
        exact ⟨w, f', q, pair (.fn hg hts hk hu htd) ht hnd ⟨r.toE, c⟩ (by rw [← has_type_ev hT q]; exact hv), r⟩
      | @drop _ _ _ _ _ _ _ _ _ _ _ _ _ hd =>
        simp only [noDrops, hd, Bool.not_true, Bool.false_and] at hnd
        cases hnd
      | tupleCons _ _ ih1 ih2 =>
        simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
        simp only [noDrops, noDropsAll, Bool.and_eq_true] at hnd
        have h1 := ih1 ht.1 hnd.1
        have h2 := ih2 (by simp only [erase, ht.2]) (by simp only [noDrops, hnd.2])
        simp only [encTy, encTys] at h2 ⊢
        exact tuple_fwdBelow hO hT h1 h2
      | set _ hn _ ih1 =>
        simp only [erase, Ty.SetType.injEq] at ht
        simp only [noDrops] at hnd
        exact fun v hs hv => set_fwdBelow hB.toBaseCore ht hn (ih1 ht hnd) v (Nat.lt_succ_of_lt hs) hv
      | map _ _ hn hn' _ _ hkk ih1 ih2 =>
        simp only [erase, Ty.MapType.injEq] at ht
        simp only [noDrops, Bool.and_eq_true] at hnd
        exact fun v hs hv => map_fwdBelow hB.toBaseCore ht.1 ht.2 hn hn'
          (by have := hB.keyAt _ _ _ _ hkk _ _ hTe; rwa [Inox.Bridge.resolve_empty hO, ht.1] at this) (ih1 ht.1 hnd.1) (ih2 ht.2 hnd.2) v
          (Nat.lt_succ_of_lt hs) hv
  exact ⟨.of_below hO hT hK hee (hp _ _ (.sort hd) hee) (by simp only [tidyFree]; exact hDa _ _ _ hd)
      (fun v v' hr hv => pair (.sort hd) hee (by simp only [noDrops]) hr hv)
      fun n => by rw [encTy]; exact fwd n s args k hd,
    posTy_same hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hTe ha hY hpA hX hD hB0 (.sort hd) hee⟩

end

end Inox.Encoded
