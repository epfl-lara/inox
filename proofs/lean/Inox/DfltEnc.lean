/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.TypedEncoder
public import Inox.EncPure
public import Inox.Joined.DfltExpr
public import Inox.Joined.TypeOfBridge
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
# Default expressions of encoded types

A default expression (`dfltE`) of what the encoder makes of a type `T` is what the encoder makes of a
default expression of `T` (`dfltE_enc`), where the constructors that it takes are those of the input,
with fields that the encoder makes of theirs (`CtorsBack`): the datatype of the encoder has none, as the
sort of its trees has an invariant.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Joined

/-- The constructors `D` of the sorts of the encoded program, `cs'` and `ss'`, are ones of the input, `cs`
and `ss`, where the input declares the sorts. The encoder makes their fields of those of the input, which are of
declared types, and none is of the encoder's bags. -/
structure CtorsBack (N : Names) (cs cs' : List Constructor) (ss ss' : List ADTSort) (D : List (Id × Id)) :
    Prop where
  wbag : D.lookup N.wbag = none
  fields : ∀ s c, D.lookup s = some c → ∀ Us Fs', declared_type ss (.ADTType s Us) = true →
    ctorTys cs' ss' s (encTys N Us) c = some Fs' → ∃ Fs, ctorTys cs ss s Us c = some Fs ∧
      erase_all Fs' = encTys N (erase_all Fs) ∧ declared_types ss (erase_all Fs) = true

/-- The expressions of the encoded types come from ones of the types, one by one, where each does. -/
theorem allSome_enc {f g : Ty → Option Expr} {R : Expr → Expr → Prop} {N : Names} :
    ∀ {Ts : List Ty} {es' : List Expr},
      (∀ T ∈ Ts, ∀ e', f (encTy N T) = some e' → ∃ e, g T = some e ∧ R e e') →
      allSome f (encTys N Ts) = some es' → ∃ es, allSome g Ts = some es ∧
        ∀ h : Expr → Expr, (∀ e e', R e e' → e' = h e) → es' = es.map h
  | [], _, _, h => by cases h; exact ⟨[], rfl, fun _ _ => rfl⟩
  | T :: Ts, es', hf, h => by
    simp only [encTys, allSome] at h
    split at h
    · next e' es1 h1 h2 =>
      cases h
      obtain ⟨e, he, hr⟩ := hf T (.head _) _ h1
      obtain ⟨es, hes, hrs⟩ := allSome_enc (fun T hT => hf T (.tail _ hT)) h2
      exact ⟨e :: es, by simp only [allSome, he, hes], fun h hh => by rw [List.map_cons, ← hh e e' hr, ← hrs h hh]⟩
    · cases h

theorem mem_erase_fix : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T}, T ∈ Ts → erase T = T
  | T :: Ts, h, U, hU => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact mem_erase_fix h.2 hU

theorem declared_types_mem {ss : List ADTSort} : ∀ {Ts : List Ty}, declared_types ss Ts = true →
    ∀ {T}, T ∈ Ts → declared_type ss T = true
  | T :: Ts, h, U, hU => by
    simp only [declared_types, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact declared_types_mem h.2 hU

theorem declared_params_dflt {ss : List ADTSort} : ∀ {Ts : List Ty}, declared_types ss Ts = true →
    declared_params ss (Ts.map (.Param "$x")) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    simp only [List.map_cons, declared_params, h.1, declared_params_dflt h.2, Bool.and_self]

theorem encParams_dflt (N : Names) : ∀ Ts : List Ty,
    encParams N (Ts.map (.Param "$x")) = (encTys N Ts).map (.Param "$x")
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, encParams, encTys, encParams_dflt N Ts]

theorem param_types_dflt : ∀ Ts : List Ty, param_types (Ts.map (.Param "$x")) = Ts
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, param_types, param_types_dflt Ts]

theorem seen_enc {N : Names} {T : Ty} (hT : ebeq (encTy N T) (encTy N T) = true) : ∀ {seen : List Ty},
    (encTys N seen).any (ebeq (encTy N T)) = false → seen.any (ebeq T) = false
  | [], _ => rfl
  | U :: seen, h => by
    simp only [encTys, List.any_cons, Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, seen_enc hT h.2⟩
    cases e : ebeq T U with
    | false => rfl
    | true => rw [← ebeq_sound e, hT] at h; exact absurd h.1 (by simp)

section
variable {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}

theorem encL_map (ctx : List Param) : ∀ es : List Expr,
    encL N K P gt sub ctx es = es.map (enc N K P gt sub ctx)
  | [] => rfl
  | e :: es => by rw [encL, encL_map ctx es]; rfl

/-- The context gives the variables of default expressions the types of their type parameters. -/
def DfltVars (L : List Id) (ctx : List Param) : Prop :=
  ∀ a, L.contains a = true → ctx_type ctx (dfltN a) = some (.TypeParameter a)

theorem DfltVars.params {L : List Id} {ctx : List Param} (h : DfltVars L ctx) (Ts As : List Ty) :
    DfltVars L (append_params (zip_params (param_ids (Ts.map (.Param "$x"))) As) ctx) := by
  intro a ha
  have hx : dfltN a ≠ "$x" := by
    intro e
    have := congrArg String.toList e
    simp [dfltN] at this
  induction Ts generalizing As with
  | nil => simpa [param_ids, zip_params, append_params] using h a ha
  | cons T Ts ih =>
    cases As with
    | nil => simpa [param_ids, zip_params, append_params] using h a ha
    | cons A As =>
      simp only [List.map_cons, param_ids, zip_params, append_params, ctx_type]
      rw [dite_eq_right hx]
      exact ih As

theorem type_of_tuple_list {P : Program} {gt : List Inst} {sub ctx : List Param} {es : List Expr} {us : List Ty}
    (ht : type_of P gt sub ctx (.Tuple es) = some (.TupleType us)) : type_of_list P gt sub ctx es = some us := by
  cases P
  simp only [type_of] at ht
  cases hts : type_of_list _ gt sub ctx es with
  | none => rw [hts] at ht; cases ht
  | some ts =>
    rw [hts] at ht
    simp only [map_tuple_type, Option.some.injEq, Ty.TupleType.injEq] at ht
    rw [ht]

theorem mem_encTys {N : Names} {u : Ty} : ∀ {us : List Ty}, u ∈ us → encTy N u ∈ encTys N us
  | u' :: us, hu => by
    simp only [encTys, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact .inl rfl
    · exact .inr (mem_encTys hu)

/-- The encodings of types of bags, possibly refined, have no default values. -/
theorem dfltE_enc_bag {N : Names} {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id}
    (hw : D.lookup N.wbag = none) {u t : Ty} (ht : bagElemOf u = some t) :
    ∀ n seen, dfltE cs ss D L n seen (encTy N u) = none := by
  intro n seen
  cases n with
  | zero => rfl
  | succ n =>
    cases u <;> simp only [bagElemOf, reduceCtorEq] at ht
    · simp only [encTy, dfltE, hw]; split <;> rfl
    · rfl

theorem allSome_none {α β : Type} {f : α → Option β} : ∀ {as : List α} {a : α}, a ∈ as → f a = none →
    allSome f as = none
  | b :: as, a, ha, hf => by
    simp only [allSome]
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hf]
    · rw [allSome_none ha hf]; split <;> simp_all

/-- The encodings of types of tuples whose bags the encoder rebuilds have no default values. -/
theorem dfltE_enc_tuple {N : Names} {K : EncCfg} {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)}
    {L : List Id} (hw : D.lookup N.wbag = none) {us : List Ty} (h : dropTuple N K.dropTys (us.map K.elemTy) = true) :
    ∀ n seen, dfltE cs ss D L n seen (encTy N (.TupleType us)) = none := by
  intro n seen
  obtain ⟨u, hu, t, ht⟩ := dropTuple_bag h
  cases n with
  | zero => rfl
  | succ n =>
    simp only [encTy, dfltE, Option.map_eq_none_iff]
    have hm := mem_encTys (N := N) hu
    exact allSome_none hm (dfltE_enc_bag hw ht n seen)

/-- A default expression has no type of bags where it is of none. -/
theorem dfltE_noBag {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id} {n : Nat}
    {seen : List Ty} {T : Ty} {e : Expr} {ctx : List Param} (hL : DfltVars L ctx)
    (h : dfltE cs ss D L n seen T = some e) (hT : ∀ t, T ≠ .BagType t) (t : Ty) :
    type_of P gt sub ctx e ≠ some (.BagType t) := by
  cases P with
  | Program fs cs' ss' is eqs ft =>
  cases n with
  | zero => cases h
  | succ n =>
    unfold dfltE at h
    split at h
    case h_10 a =>
      split at h
      · next ha =>
        cases h
        rw [type_of, hL a ha]
        simp [erase_type, erase]
      · cases h
    case h_12 => exact absurd rfl (hT _)
    case h_16 =>
      have key : ∃ c Us es, e = .ADT c Us es := by
        split at h
        · cases h
        · split at h
          · split at h
            · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
            · cases h
          · cases h
      obtain ⟨c, Us, es, rfl⟩ := key
      rw [type_of]
      repeat' split
      all_goals simp
    all_goals first
      | cases h
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h)
    all_goals
      rw [type_of]
      try unfold map_tuple_type
      repeat' split
      all_goals first
        | (simp_all [comparing]; done)
        | (dsimp only; split <;> simp)

/-- A default expression has no refined type. -/
theorem dfltE_noRef {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id} {n : Nat}
    {seen : List Ty} {T : Ty} {e : Expr} {ctx : List Param} (hL : DfltVars L ctx)
    (h : dfltE cs ss D L n seen T = some e) (x : Id) (u : Ty) (q : Expr) :
    type_of P gt sub ctx e ≠ some (.RefinementType x u q) := by
  cases P with
  | Program fs cs' ss' is eqs ft =>
  cases n with
  | zero => cases h
  | succ n =>
    unfold dfltE at h
    split at h
    case h_10 a =>
      split at h
      · next ha =>
        cases h
        rw [type_of, hL a ha]
        simp [erase_type, erase]
      · cases h
    case h_16 =>
      have key : ∃ c Us es, e = .ADT c Us es := by
        split at h
        · cases h
        · split at h
          · split at h
            · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
            · cases h
          · cases h
      obtain ⟨c, Us, es, rfl⟩ := key
      rw [type_of]
      repeat' split
      all_goals simp
    all_goals first
      | cases h
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h)
    all_goals
      rw [type_of]
      try unfold map_tuple_type
      repeat' split
      all_goals first
        | (simp_all [comparing]; done)
        | (dsimp only; split <;> simp)

/-- A default expression of a type of tuples is the tuple of defaults of its components, where the default has one. -/
theorem dfltE_tuple_shape {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id} {n : Nat}
    {seen : List Ty} {T : Ty} {e : Expr} {ctx : List Param} (hL : DfltVars L ctx)
    (h : dfltE cs ss D L n seen T = some e) {us : List Ty} (ht : type_of P gt sub ctx e = some (.TupleType us)) :
    ∃ n' Ts es, n = n' + 1 ∧ T = .TupleType Ts ∧ e = .Tuple es ∧ allSome (dfltE cs ss D L n' seen) Ts = some es := by
  cases P with
  | Program fs cs' ss' is eqs ft =>
  cases n with
  | zero => cases h
  | succ n =>
    cases T
    case TupleType Ts =>
      simp only [dfltE, Option.map_eq_some_iff] at h
      obtain ⟨es, hes, rfl⟩ := h
      exact ⟨n, Ts, es, rfl, rfl, rfl, hes⟩
    all_goals exfalso
    case TypeParameter a =>
      simp only [dfltE] at h
      split at h
      · next ha =>
        cases h
        rw [type_of, hL a ha] at ht
        simp [erase_type, erase] at ht
      · cases h
    case ADTType s Us =>
      simp only [dfltE] at h
      have key : ∃ c Us es, e = .ADT c Us es := by
        split at h
        · cases h
        · split at h
          · split at h
            · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; exact ⟨_, _, _, rfl⟩
            · cases h
          · cases h
      obtain ⟨c, Us, es, rfl⟩ := key
      rw [type_of] at ht
      repeat' split at ht
      all_goals simp at ht
    all_goals simp only [dfltE] at h
    all_goals first
      | cases h
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h)
    all_goals
      rw [type_of] at ht
      repeat' split at ht
      all_goals first
        | (simp_all [comparing]; done)
        | (dsimp only at ht; split at ht <;> simp at ht)

/-- The bags, possibly refined, among the types of the components of a default tuple are components of bag types of
its type. -/
theorem dfltE_tuple_bag {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id} {n : Nat}
    {seen : List Ty} {ctx : List Param} (hL : DfltVars L ctx) :
    ∀ {Ts : List Ty} {es : List Expr} {us : List Ty}, allSome (dfltE cs ss D L n seen) Ts = some es →
    type_of_list P gt sub ctx es = some us → ∀ u ∈ us, ∀ t, bagElemOf u = some t → ∃ T ∈ Ts, ∃ t', T = .BagType t'
  | [], es, us, h, hl, u, hu, t, ht => by
    simp only [allSome, Option.some.injEq] at h; subst h
    simp only [type_of_list, Option.some.injEq] at hl; subst hl; cases hu
  | T :: Ts, es, us, h, hl, u, hu, t, ht => by
    simp only [allSome] at h
    split at h
    · rename_i e es0 he hes0
      cases h
      simp only [type_of_list] at hl
      split at hl
      · rename_i v hv
        split at hl
        · rename_i vs hvs
          cases hl
          rcases List.mem_cons.1 hu with rfl | hu
          · refine ⟨T, List.mem_cons_self, ?_⟩
            by_contra hT0
            have hT : ∀ t', T ≠ .BagType t' := fun t' h => hT0 ⟨t', h⟩
            cases u <;> simp only [bagElemOf, reduceCtorEq] at ht
            · cases ht; exact dfltE_noBag hL he hT t hv
            · exact dfltE_noRef hL he _ _ _ hv
          · obtain ⟨T', hT', h'⟩ := dfltE_tuple_bag hL hes0 hvs u hu t ht
            exact ⟨T', List.mem_cons_of_mem _ hT', h'⟩
        · cases hl
      · cases hl
    · cases h

/-- A default expression of an encoded type is the encoding of one of the type. -/
theorem dfltE_enc {cs cs' : List Constructor} {ss ss' : List ADTSort} {D : List (Id × Id)}
    (hD : CtorsBack N cs cs' ss ss' D) {L : List Id} :
    ∀ (n : Nat) {seen : List Ty} {T : Ty} {e' : Expr}, erase T = T → declared_type ss T = true →
      dfltE cs' ss' D L n (encTys N seen) (encTy N T) = some e' →
      ∃ e, dfltE cs ss D L n seen T = some e ∧
        ∀ ctx, DfltVars L ctx → e' = enc N K P gt sub ctx e := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T e' hE hdT h
    have hs : ∀ {seen Ts es'}, erase_all Ts = Ts → declared_types ss Ts = true →
        allSome (dfltE cs' ss' D L n (encTys N seen)) (encTys N Ts) = some es' →
        ∃ es, allSome (dfltE cs ss D L n seen) Ts = some es ∧
          ∀ ctx, DfltVars L ctx → es' = encL N K P gt sub ctx es := by
      intro seen Ts es' hEs hdTs h
      obtain ⟨es, h1, h2⟩ := allSome_enc (fun T hT e' h => ih (mem_erase_fix hEs hT) (declared_types_mem hdTs hT) h) h
      exact ⟨es, h1, fun ctx hc => by rw [encL_map]; exact h2 _ fun e e' hr => hr ctx hc⟩
    cases T with
    | BagType T => simp only [encTy, dfltE, hD.wbag] at h; split at h <;> cases h
    | TypeParameter a =>
      simp only [encTy, dfltE] at h ⊢
      split at h
      · next ha => cases h; rw [ite_eq_left ha]; exact ⟨_, rfl, fun _ _ => rfl⟩
      · cases h
    | SetType T =>
      simp only [encTy, dfltE] at h ⊢; cases h
      exact ⟨_, rfl, fun _ _ => by simp only [enc, encL]⟩
    | MapType k v =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h ⊢
      obtain ⟨d', hd, rfl⟩ := h
      simp only [erase, Ty.MapType.injEq] at hE
      simp only [declared_type, Bool.and_eq_true] at hdT
      obtain ⟨d, h1, h2⟩ := ih hE.2 hdT.2 hd
      exact ⟨_, ⟨d, h1, rfl⟩, fun ctx hc => by simp only [enc, encPairs, ← h2 ctx hc]⟩
    | TupleType Ts =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h ⊢
      obtain ⟨es', hes, rfl⟩ := h
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [declared_type] at hdT
      obtain ⟨es, h1, h2⟩ := hs hE hdT hes
      exact ⟨_, ⟨es, h1, rfl⟩, fun ctx hc => by simp only [enc, ← h2 ctx hc]⟩
    | FunctionType Ts U =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h ⊢
      obtain ⟨b', hb, rfl⟩ := h
      simp only [erase, Ty.FunctionType.injEq] at hE
      simp only [declared_type, Bool.and_eq_true] at hdT
      obtain ⟨b, h1, h2⟩ := ih hE.2 hdT.2 hb
      refine ⟨_, ⟨b, h1, rfl⟩, fun ctx hc => ?_⟩
      have hc' := hc.params Ts (erase_all (subst_types sub (param_types (Ts.map (.Param "$x")))))
      have hU : ∀ t, U ≠ .BagType t := by
        rintro t rfl
        cases n with
        | zero => cases hb
        | succ n => simp only [encTy, dfltE, hD.wbag] at hb; split at hb <;> cases hb
      have hbt := dfltE_noBag (P := P) (gt := gt) (sub := sub) hc' h1 hU
      rw [enc_lambda, encParams_dflt]
      rcases encLamBody_cases N K P gt sub _ b with hl | ⟨t, _, ht, _⟩ | ⟨us, _, ht, _, hdt, _⟩
      · rw [hl, ← h2 _ hc']
      · exact absurd ht (hbt t)
      · exfalso
        obtain ⟨n', Us, es, rfl, rfl, rfl, hes⟩ := dfltE_tuple_shape hc' h1 ht
        obtain ⟨u, hu, t, htu⟩ := dropTuple_bag hdt
        have hl := type_of_tuple_list ht
        obtain ⟨T', hT', t', rfl⟩ := dfltE_tuple_bag hc' hes hl u hu t htu
        simp only [encTy, dfltE, Option.map_eq_some_iff] at hb
        obtain ⟨es', hes', -⟩ := hb
        have hm := mem_encTys (N := N) hT'
        rw [allSome_none hm (dfltE_enc_bag hD.wbag rfl _ _)] at hes'
        cases hes'
    | ADTType s Us =>
      simp only [encTy, dfltE] at h ⊢
      simp only [erase, Ty.ADTType.injEq, true_and] at hE
      split at h
      · cases h
      · next hns =>
        have hse : seen.any (ebeq (.ADTType s Us)) = false := by
          refine seen_enc (N := N) ?_ (by simpa only [encTy, Bool.not_eq_true] using hns)
          have hb := ebeq_erase (encTy N (.ADTType s Us))
          rwa [erase_enc, erase, hE] at hb
        rw [ite_eq_right (by simp [hse])]
        split at h
        · next c hc =>
          split at h
          · next Fs' hFs =>
            obtain ⟨Fs, hF, heq, hdF⟩ := hD.fields s c hc Us Fs' hdT hFs
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨es', hes, rfl⟩ := h
            rw [heq] at hes
            obtain ⟨es, h1, h2⟩ := hs (seen := .ADTType s Us :: seen) (Inox.Semantics.erase_all_erase_all Fs) hdF hes
            simp only [hF, h1]
            exact ⟨_, rfl, fun ctx hc => by simp only [enc, ← h2 ctx hc]⟩
          · cases h
        · cases h
    | RefinementType => simp [encTy, dfltE] at h
    | PropType => simp [encTy, dfltE] at h
    | «PiType» => simp [encTy, dfltE] at h
    | SigmaType => simp [encTy, dfltE] at h
    | _ =>
      simp only [encTy, dfltE] at h ⊢
      cases h
      exact ⟨_, rfl, fun _ _ => by simp only [enc]⟩
end

/-! ## Their types -/

theorem fv_dflt_params {x : Id} : ∀ {Ts : List Ty}, occurs_free_types x Ts = false →
    occurs_free_params x (Ts.map (.Param "$x")) = false
  | [], _ => by simp only [List.map_nil, occurs_free_params]
  | T :: Ts, h => by
    simp only [occurs_free_types, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, occurs_free_params, h.1, fv_dflt_params h.2, Bool.and_false, Bool.or_self]

/-- The free variables of a default expression are those of type parameters. -/
theorem dfltE_free {cs : List Constructor} {ss : List ADTSort} {D : List (Id × Id)} {L : List Id} {x : Id}
    (hx : ∀ a, L.contains a = true → x ≠ dfltN a) : ∀ (n : Nat) {seen : List Ty} {T : Ty} {e : Expr},
      erase T = T → dfltE cs ss D L n seen T = some e → occurs_free x e = false := by
  have ft : ∀ {T}, erase T = T → occurs_free_type x T = false := fun h => h ▸ (Inox.Local.fv_erase x _)
  have fts : ∀ {Ts}, erase_all Ts = Ts → occurs_free_types x Ts = false := fun h => h ▸ (Inox.Local.fv_erase_all x _)
  intro n
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T e hE h
    have hs : ∀ {seen Ts es}, erase_all Ts = Ts → allSome (dfltE cs ss D L n seen) Ts = some es →
        occurs_free_exprs x es = false := by
      intro seen Ts
      induction Ts with
      | nil => intro es _ h; cases h; simp only [occurs_free_exprs]
      | cons T Ts ihT =>
        intro es hEs h
        simp only [erase_all, List.cons.injEq] at hEs
        simp only [allSome] at h
        split at h
        · next e1 es1 h1 h2 =>
          cases h
          simp only [occurs_free_exprs, ih hEs.1 h1, ihT hEs.2 h2, Bool.or_self]
        · cases h
    cases T with
    | TypeParameter a =>
      simp only [dfltE] at h
      split at h
      · next ha => cases h; simpa only [occurs_free, decide_eq_false_iff_not] using hx a ha
      · cases h
    | SetType T =>
      simp only [dfltE] at h; cases h
      simp only [erase, Ty.SetType.injEq] at hE
      simp only [occurs_free, occurs_free_exprs, ft hE, Bool.or_self]
    | BagType T =>
      simp only [dfltE] at h; cases h
      simp only [erase, Ty.BagType.injEq] at hE
      simp only [occurs_free, occurs_free_entries, ft hE, Bool.or_self]
    | MapType k v =>
      simp only [dfltE, Option.map_eq_some_iff] at h
      obtain ⟨d, h1, rfl⟩ := h
      simp only [erase, Ty.MapType.injEq] at hE
      simp only [occurs_free, occurs_free_entries, ih hE.2 h1, ft hE.1, ft hE.2, Bool.or_self]
    | TupleType Ts =>
      simp only [dfltE, Option.map_eq_some_iff] at h
      obtain ⟨es, h1, rfl⟩ := h
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [occurs_free, hs hE h1]
    | FunctionType Ts U =>
      simp only [dfltE, Option.map_eq_some_iff] at h
      obtain ⟨b, h1, rfl⟩ := h
      simp only [erase, Ty.FunctionType.injEq] at hE
      simp only [occurs_free, ih hE.2 h1, fv_dflt_params (fts hE.1), Bool.and_false, Bool.or_self]
    | ADTType s Us =>
      simp only [dfltE] at h
      simp only [erase, Ty.ADTType.injEq, true_and] at hE
      split at h
      · cases h
      split at h
      · split at h
        · next Fs _ =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨es, h1, rfl⟩ := h
          simp only [occurs_free, fts hE, hs (Inox.Semantics.erase_all_erase_all Fs) h1, Bool.or_self]
        · cases h
      · cases h
    | RefinementType => simp [dfltE] at h
    | PropType => simp [dfltE] at h
    | «PiType» => simp [dfltE] at h
    | SigmaType => simp [dfltE] at h
    | _ => simp only [dfltE] at h; cases h; simp only [occurs_free]

/-- A context that gives the variables of default expressions their types gives a lambda whose body is one
what it captures, at declared types. -/
theorem DfltVars.captures {L : List Id} {ctx : List Param} (hL : DfltVars L ctx) {cs : List Constructor}
    {ss : List ADTSort} {D : List (Id × Id)} {n : Nat} {seen : List Ty} {T : Ty} {e : Expr} (hE : erase T = T)
    (h : dfltE cs ss D L n seen T = some e) (ss' : List ADTSort) :
    ctx_vars ctx e = true ∧ declared_params ss' (free_ctx e ctx ctx) = true := by
  have hv : ∀ z, occurs_free z e = true → ∃ a, ctx_type ctx z = some (.TypeParameter a) := by
    intro z hz
    refine Classical.byContradiction fun hn => ?_
    rw [dfltE_free (fun a ha e => hn ⟨a, by rw [e]; exact hL a ha⟩) n hE h] at hz
    cases hz
  constructor
  · simp only [ctx_vars, decide_eq_true_eq]
    intro z
    cases hz : occurs_free z e with
    | false => rfl
    | true => obtain ⟨a, ha⟩ := hv z hz; rw [ha]; rfl
  · rw [Inox.QEquiv.free_ctx_declared_self]
    intro z
    cases hz : occurs_free z e with
    | false => rfl
    | true =>
      obtain ⟨a, ha⟩ := hv z hz
      simp only [ha, Inox.QEquiv.capDeclared, erase, declared_type, Bool.or_true]

/-- What the types of default expressions take of the input and of the encoded program, besides
`CtorsBack`: the sorts of the constructors `D` that the input declares have no invariant there, their
equalities have instances in the input where they have ones in the encoded program, and the input compares
the values of the declared types that the encoded program compares those of the encoding of. -/
structure DfltBack (N : Names) (cs cs' : List Constructor) (ss ss' : List ADTSort) (gt gt' : List Inst)
    (D : List (Id × Id)) : Prop extends CtorsBack N cs cs' ss ss' D where
  inv : ∀ s c, D.lookup s = some c → ∀ srt, lookup_sort ss s = .Ok srt → ∃ ps q, srt = .Sort s ps none q
  eq : ∀ s c, D.lookup s = some c → ∀ Us Fs Fs', ctorTys cs ss s Us c = some Fs →
    equality_ok ss' gt' s (encTys N Us) Fs' = true → equality_ok ss gt s Us Fs = true ∧
      (¬ sort_has_equality ss s = true ∨ eq_types ss (eq_sorts cs ss true) true (erase_all Fs) = true)
  cmp : ∀ t, erase t = t → declared_type ss t = true →
    comparable_type (comparable_sorts cs' ss') (encTy N t) = true → comparable_type (comparable_sorts cs ss) t = true

theorem ctorTys_sort {cs : List Constructor} {ss : List ADTSort} {s c : Id} {Us Fs : List Ty}
    (h : ctorTys cs ss s Us c = some Fs) : ctor_sort cs c = some s := by
  unfold ctorTys at h
  split at h
  · next hc _ =>
    split at h
    · next hb => simp only [Bool.and_eq_true, beq_iff_eq] at hb; simp only [ctor_sort, hc, hb.1]
    · cases h
  · cases h

/-- A default expression has the type that it is of, and is pure, in the input, where that of the
encoded type has a type in the encoded program. -/
theorem dfltE_typed {N : Names} {cs cs' : List Constructor} {ss ss' : List ADTSort} {D : List (Id × Id)}
    {gt gt' : List Inst} (hD : DfltBack N cs cs' ss ss' gt gt' D) {L : List Id} {fs fs' : List FunDef}
    {is is' : List Interpretation} {eqs eqs' : FunctionEquality} {ft ft' : FunctionTypes} :
    ∀ (n : Nat) {seen : List Ty} {T A' : Ty} {e e' : Expr} {ctx ctx' : List Param}, erase T =
        T → declared_type ss T = true →
      dfltE cs ss D L n seen T = some e → dfltE cs' ss' D L n (encTys N seen) (encTy N T) = some e' →
      DfltVars L ctx → type_of (.Program fs' cs' ss' is' eqs' ft') gt' [] ctx' e' = some A' →
      type_of (.Program fs cs ss is eqs ft) gt [] ctx e = some T ∧ pure_expr ss e = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A' e e' ctx ctx' hE hdT h h' hL ht
    have hs : ∀ {seen Ts As' es es'}, erase_all Ts = Ts → declared_types ss Ts = true →
        allSome (dfltE cs ss D L n seen) Ts = some es →
        allSome (dfltE cs' ss' D L n (encTys N seen)) (encTys N Ts) = some es' →
        type_of_list (.Program fs' cs' ss' is' eqs' ft') gt' [] ctx' es' = some As' →
        type_of_list (.Program fs cs ss is eqs ft) gt [] ctx es = some Ts ∧
          pure_exprs ss es = true := by
      intro seen Ts
      induction Ts with
      | nil => intro As' es es' _ _ h h' _; cases h; cases h'; exact ⟨by rw [type_of_list], rfl⟩
      | cons T Ts ihT =>
        intro As' es es' hEs hdTs h h' ht
        simp only [erase_all, List.cons.injEq] at hEs
        simp only [declared_types, Bool.and_eq_true] at hdTs
        simp only [encTys, allSome] at h h'
        split at h
        · next e1 es1 h1 h2 =>
          cases h
          split at h'
          · next e2 es2 h3 h4 =>
            cases h'
            rw [type_of_list] at ht
            split at ht
            · next A1 hA1 =>
              split at ht
              · next As1 hAs1 =>
                obtain ⟨t1, p1⟩ := ih hEs.1 hdTs.1 h1 h3 hL hA1
                obtain ⟨t2, p2⟩ := ihT hEs.2 hdTs.2 h2 h4 hAs1
                exact ⟨by rw [type_of_list, t1, t2], by simp only [pure_exprs, p1, p2, Bool.and_self]⟩
              · cases ht
            · cases ht
          · cases h'
        · cases h
    cases T with
    | BagType T => simp only [encTy, dfltE, hD.wbag] at h'; split at h' <;> cases h'
    | TypeParameter a =>
      simp only [dfltE] at h
      split at h
      · next ha =>
        cases h
        exact ⟨by rw [type_of, hL a ha]; simp only [erase_type, erase], by simp only [pure_expr]⟩
      · cases h
    | SetType T =>
      simp only [encTy, dfltE] at h h'; cases h; cases h'
      simp only [erase, Ty.SetType.injEq] at hE
      refine ⟨by rw [type_of, type_of_list]; simp only [all_same_type, erase_subst_nil, hE, dite_true], ?_⟩
      simp only [declared_type] at hdT
      simp only [pure_expr, pure_exprs, hdT, Bool.and_self]
    | MapType k v =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨d, h1, rfl⟩ := h
      obtain ⟨d', h2, rfl⟩ := h'
      simp only [erase, Ty.MapType.injEq] at hE
      simp only [declared_type, Bool.and_eq_true] at hdT
      rw [type_of] at ht
      split at ht
      · next v2 hv2 =>
        obtain ⟨t1, p1⟩ := ih hE.2 hdT.2 h1 h2 hL hv2
        split at ht
        · simp only [comparing, erase_subst_nil] at ht
          split at ht
          · next hc =>
            rw [erase_enc, hE.1] at hc
            refine ⟨?_, ?_⟩
            · rw [type_of, t1]
              simp only [type_of_pairs, erase_subst_nil, hE.1, hE.2, comparing, hD.cmp k hE.1 hdT.1 hc, and_self, dite_true]
            · simp only [pure_expr, pure_entries, p1, hdT, Bool.and_self]
          · cases ht
        · cases ht
      · cases ht
    | TupleType Ts =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨es, h1, rfl⟩ := h
      obtain ⟨es', h2, rfl⟩ := h'
      simp only [erase, Ty.TupleType.injEq] at hE
      rw [type_of, map_tuple_type_eq, Option.map_eq_some_iff] at ht
      obtain ⟨As', ht, -⟩ := ht
      obtain ⟨t1, p1⟩ := hs hE (by simpa only [declared_type] using hdT) h1 h2 ht
      exact ⟨by rw [type_of, t1]; rfl, by simp only [pure_expr, p1]⟩
    | FunctionType Ts U =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨b, h1, rfl⟩ := h
      obtain ⟨b', h2, rfl⟩ := h'
      simp only [erase, Ty.FunctionType.injEq] at hE
      simp only [declared_type, Bool.and_eq_true] at hdT
      have hlam : dfltE cs ss D L (n + 1) seen (.FunctionType Ts U) =
          some (.Lambda (Ts.map (.Param "$x")) b) := by simp only [dfltE, h1, Option.map_some]
      rw [type_of] at ht
      split at ht
      case isFalse => cases ht
      dsimp only at ht
      split at ht
      · next u hu =>
        obtain ⟨t1, p1⟩ := ih hE.2 hdT.2 h1 h2
          (hL.params Ts (erase_all (subst_types [] (param_types (Ts.map (.Param "$x")))))) hu
        refine ⟨?_, ?_⟩
        · rw [type_of, dite_eq_left (hL.captures (by simp only [erase, hE.1, hE.2]) hlam ss)]
          dsimp only
          rw [t1]
          simp only [erase_substs_nil, param_types_dflt, hE.1]
        · simp only [pure_expr, declared_params_dflt hdT.1, p1, Bool.and_self]
      · cases ht
    | ADTType s Us =>
      simp only [encTy, dfltE] at h h'
      simp only [erase, Ty.ADTType.injEq, true_and] at hE
      split at h
      · cases h
      split at h'
      · cases h'
      split at h
      · next c hc =>
        rw [hc] at h'
        dsimp only at h'
        split at h
        · next Fs hFs =>
          split at h'
          · next Fs' hFs' =>
            obtain ⟨Fs2, hF2, heq, hdF⟩ := hD.fields s c hc Us Fs' hdT hFs'
            cases hFs.symm.trans hF2
            simp only [Option.map_eq_some_iff] at h h'
            obtain ⟨es, h1, rfl⟩ := h
            obtain ⟨es', h2, rfl⟩ := h'
            rw [heq] at h2
            rw [type_of] at ht
            split at ht <;> try cases ht
            next hso =>
            split at ht <;> try cases ht
            split at ht <;> try cases ht
            next As' hAs =>
            split at ht <;> cases ht
            next hok =>
            obtain ⟨t1, p1⟩ := hs (seen := .ADTType s Us :: seen)
                (Inox.Semantics.erase_all_erase_all Fs) hdF h1 h2 hAs
            simp only [declared_type, Bool.and_eq_true] at hdT
            obtain ⟨ps, q, hsort⟩ : ∃ ps q, lookup_sort ss s = .Ok (.Sort s ps none q) := by
              cases hl : lookup_sort ss s with
              | Ok srt => obtain ⟨ps, q, rfl⟩ := hD.inv s c hc srt hl; exact ⟨ps, q, rfl⟩
              | Stuck => simp [hl] at hdT
              | OutOfFuel => simp [hl] at hdT
            have hEu : erase_all (encTys N Us) = encTys N Us := by rw [erase_all_enc, hE]
            have hs' := ctorTys_sort hFs'
            have hq := hok.1.1.2
            rw [erase_substs_nil, hEu] at hq
            obtain ⟨q1, q2⟩ := hD.eq s c hc Us Fs _ hFs (by cases hs'.symm.trans hso; exact hq)
            refine ⟨?_, ?_⟩
            · rw [type_of]
              simp only [ctorTys_sort hFs, erase_substs_nil, hE, field_types_eq, hFs, t1, q1, q2, invariant_ok, hsort]
              simp
            · simp only [pure_expr, hdT.2, p1, Bool.and_self]
          · cases h'
        · cases h
      · cases h
    | RefinementType => simp [dfltE] at h
    | PropType => simp [dfltE] at h
    | «PiType» => simp [dfltE] at h
    | SigmaType => simp [dfltE] at h
    | _ =>
      simp only [encTy, dfltE] at h h'
      cases h; cases h'
      rw [type_of] at ht ⊢
      refine ⟨?_, by simp only [pure_expr]⟩
      first
        | rfl
        | (split at ht
           · next hv => rw [dite_eq_left hv]
           · cases ht)

/-! ## The functions of default bodies -/

theorem dfltN_inj {a b : Id} (h : dfltN a = dfltN b) : a = b := by
  have := congrArg String.toList h
  simp only [dfltN, String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_injective this

/-- A default expression has the free variables of that of the encoded type. -/
theorem dfltE_occurs {N : Names} {cs cs' : List Constructor} {ss ss' : List ADTSort} {D : List (Id × Id)}
    (hD : CtorsBack N cs cs' ss ss' D) {L : List Id} {x : Id} :
    ∀ (n : Nat) {seen : List Ty} {T : Ty} {e e' : Expr}, erase T = T → declared_type ss T = true →
      dfltE cs ss D L n seen T = some e → dfltE cs' ss' D L n (encTys N seen) (encTy N T) = some e' →
      occurs_free x e' = occurs_free x e := by
  have ft : ∀ {T}, erase T = T → occurs_free_type x T = false := fun h => h ▸ (Inox.Local.fv_erase x _)
  have fts : ∀ {Ts}, erase_all Ts = Ts → occurs_free_types x Ts = false := fun h => h ▸ (Inox.Local.fv_erase_all x _)
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T e e' hE hdT h h'
    have hs : ∀ {seen Ts es es'}, erase_all Ts = Ts → declared_types ss Ts = true →
        allSome (dfltE cs ss D L n seen) Ts = some es →
        allSome (dfltE cs' ss' D L n (encTys N seen)) (encTys N Ts) = some es' →
        occurs_free_exprs x es' = occurs_free_exprs x es := by
      intro seen Ts
      induction Ts with
      | nil => intro es es' _ _ h h'; cases h; cases h'; rfl
      | cons T Ts ihT =>
        intro es es' hEs hdTs h h'
        simp only [erase_all, List.cons.injEq] at hEs
        simp only [declared_types, Bool.and_eq_true] at hdTs
        simp only [encTys, allSome] at h h'
        split at h
        · next e1 es1 h1 h2 =>
          cases h
          split at h'
          · next e2 es2 h3 h4 =>
            cases h'
            simp only [occurs_free_exprs, ih hEs.1 hdTs.1 h1 h3, ihT hEs.2 hdTs.2 h2 h4]
          · cases h'
        · cases h
    cases T with
    | BagType T => simp only [encTy, dfltE, hD.wbag] at h'; split at h' <;> cases h'
    | TypeParameter a =>
      simp only [encTy, dfltE] at h h'
      split at h
      · next ha => rw [ite_eq_left ha] at h'; cases h; cases h'; rfl
      · cases h
    | SetType T =>
      simp only [encTy, dfltE] at h h'; cases h; cases h'
      simp only [erase, Ty.SetType.injEq] at hE
      simp only [occurs_free, occurs_free_exprs, ft hE, fvT_enc]
    | MapType k v =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨d, h1, rfl⟩ := h
      obtain ⟨d', h2, rfl⟩ := h'
      simp only [erase, Ty.MapType.injEq] at hE
      simp only [declared_type, Bool.and_eq_true] at hdT
      simp only [occurs_free, occurs_free_entries, ih hE.2 hdT.2 h1 h2, fvT_enc]
    | TupleType Ts =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨es, h1, rfl⟩ := h
      obtain ⟨es', h2, rfl⟩ := h'
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [declared_type] at hdT
      simp only [occurs_free, hs hE hdT h1 h2]
    | FunctionType Ts U =>
      simp only [encTy, dfltE, Option.map_eq_some_iff] at h h'
      obtain ⟨b, h1, rfl⟩ := h
      obtain ⟨b', h2, rfl⟩ := h'
      simp only [erase, Ty.FunctionType.injEq] at hE
      have h0 : occurs_free_types x (encTys N Ts) = false := by rw [fvTs_enc]; exact fts hE.1
      have hp : ∀ Us : List Ty, mem_id x (param_ids (Us.map (.Param "$x"))) = (!Us.isEmpty && decide (x = "$x")) := by
        intro Us
        induction Us with
        | nil => simp [param_ids, mem_id]
        | cons U Us ih => simp [param_ids, mem_id, ih]
      have hl : (encTys N Ts).isEmpty = Ts.isEmpty := by cases Ts <;> rfl
      simp only [declared_type, Bool.and_eq_true] at hdT
      simp only [occurs_free, ih hE.2 hdT.2 h1 h2, fv_dflt_params (fts hE.1), fv_dflt_params h0, hp, hl]
    | ADTType s Us =>
      simp only [encTy, dfltE] at h h'
      simp only [erase, Ty.ADTType.injEq, true_and] at hE
      split at h
      · cases h
      split at h'
      · cases h'
      split at h
      · next c hc =>
        rw [hc] at h'
        dsimp only at h'
        split at h
        · next Fs hFs =>
          split at h'
          · next Fs' hFs' =>
            obtain ⟨Fs2, hF2, heq, hdF⟩ := hD.fields s c hc Us Fs' hdT hFs'
            cases hFs.symm.trans hF2
            simp only [Option.map_eq_some_iff] at h h'
            obtain ⟨es, h1, rfl⟩ := h
            obtain ⟨es', h2, rfl⟩ := h'
            rw [heq] at h2
            simp only [occurs_free, fvTs_enc,
              hs (seen := .ADTType s Us :: seen) (Inox.Semantics.erase_all_erase_all Fs) hdF h1 h2]
          · cases h'
        · cases h
      · cases h
    | RefinementType => simp [dfltE] at h
    | PropType => simp [dfltE] at h
    | «PiType» => simp [dfltE] at h
    | SigmaType => simp [dfltE] at h
    | _ => simp only [encTy, dfltE] at h h'; cases h; cases h'; rfl

/-- The parameters of the variables of default expressions. -/
def dfltParams (L : List Id) : List Param := L.map fun a => .Param (dfltN a) (.TypeParameter a)

/-- Variables of default expressions, with the values of the numbers `g`. -/
def dfltEnv (g : Id → Int) (L : List Id) : List Binding := L.map fun a => .Binding (dfltN a) (.GenericV a (g a))

theorem dfltVars_params : ∀ L : List Id, DfltVars L (dfltParams L)
  | [], _, h => by simp at h
  | b :: L, a, h => by
    simp only [dfltParams, List.map_cons, ctx_type]
    split
    · next e => rw [dfltN_inj e]
    · next e =>
      refine dfltVars_params L a ?_
      have : a ≠ b := fun h => e (by rw [h])
      simpa [this] using h

theorem lookup_dfltEnv (g : Id → Int) : ∀ {L : List Id} {a : Id}, L.contains a = true →
    lookup_var (dfltEnv g L) (dfltN a) = .Ok (.GenericV a (g a))
  | [], _, h => by simp at h
  | b :: L, a, h => by
    simp only [dfltEnv, List.map_cons, lookup_var]
    split
    · next e => rw [dfltN_inj e]
    · next e =>
      have : a ≠ b := fun h => e (by rw [h])
      exact lookup_dfltEnv g (by simpa [this] using h)

/-- The variables of default expressions check at the types of the type parameters. -/
theorem dfltEnv_checks (O : Oracle) (P : Program) (gt : List Inst) (Ls : List LambdaEntry) (g : Id → Int)
    (L : List Id) : ctx_bound (dfltParams L) (dfltEnv g L) = true ∧
      (∀ e, ctx_covers (dfltParams L) (dfltEnv g L) e = true) ∧ (∀ ss, declared_params ss (dfltParams L) = true) ∧
      captured_typed O P gt Ls (dfltParams L) [] (dfltEnv g L) = true := by
  have hsub : ctx_bound (dfltParams L) (dfltEnv g L) = true := by
    have : ∀ L', (∀ a ∈ L', L.contains a = true) → ctx_bound (dfltParams L') (dfltEnv g L) = true := by
      intro L'
      induction L' with
      | nil => intro _; rfl
      | cons a L' ih =>
        intro ha
        simp only [dfltParams, List.map_cons, ctx_bound, lookup_dfltEnv g (ha a (.head _)), Bool.true_and]
        exact ih fun c hc => ha c (.tail _ hc)
    exact this L fun a ha => by simpa using ha
  have hcov : ∀ L', (∀ a ∈ L', L.contains a = true) → ∀ e, ctx_covers (dfltParams L) (dfltEnv g L') e = true := by
    intro L' ha e
    induction L' with
    | nil => rfl
    | cons a L' ih =>
      simp only [dfltEnv, List.map_cons, ctx_covers, dfltVars_params L a (ha a (.head _)), is_some_type, Bool.or_true,
        Bool.true_and]
      exact ih fun c hc => ha c (.tail _ hc)
  have hdp : ∀ ss L', declared_params ss (dfltParams L') = true := by
    intro ss L'
    induction L' with
    | nil => rfl
    | cons a L' ih => simp only [dfltParams, List.map_cons, declared_params, declared_type, Bool.true_and]; exact ih
  have hcap : ∀ L', (∀ a ∈ L', L.contains a = true) → ∀ seen,
      captured_typed O P gt Ls (dfltParams L) seen (dfltEnv g L') = true := by
    intro L' ha
    induction L' with
    | nil => intro seen; simp only [dfltEnv, List.map_nil, captured_typed]
    | cons a L' ih =>
      intro seen
      have ih := ih fun c hc => ha c (.tail _ hc)
      simp only [dfltEnv] at ih
      simp only [dfltEnv, List.map_cons, captured_typed, dfltVars_params L a (ha a (.head _)), erase, value_checks,
        base_value, value_in_range, ih]
      simp
  exact ⟨hsub, hcov L fun a ha => by simpa using ha, fun ss => hdp ss L, hcap L (fun a ha => by simpa using ha) []⟩

/-- **Default functions check in the input**: the function of the parameters `Ts` whose body is a default
expression of `U`, with values for the type parameters `L`, is a value of its type in the input, where that
of the encoded types has a type in the encoded program. -/
theorem value_checks_dflt {O : Oracle} {N : Names} {cs cs' : List Constructor} {ss ss' : List ADTSort}
    {D : List (Id × Id)} {gt gt' : List Inst} (hD : DfltBack N cs cs' ss ss' gt gt' D) {L : List Id}
    {fs fs' : List FunDef} {is is' : List Interpretation} {eqs eqs' : FunctionEquality} {ft ft' : FunctionTypes}
    {Ls : List LambdaEntry} {n : Nat} {Ts : List Ty} {U A' : Ty} {b b' : Expr} {ctx' : List Param}
    {seen : List Ty} (hTs : erase_all Ts = Ts) (hU : erase U = U)
    (hdU : declared_type ss U = true)
    (h : dfltE cs ss D L n seen U = some b) (h' : dfltE cs' ss' D L n (encTys N seen) (encTy N U) = some b')
    (ht : type_of (.Program fs' cs' ss' is' eqs' ft') gt' [] ctx' b' = some A')
    (g : Id → Int) :
    value_checks O (.Program fs cs ss is eqs ft) gt Ls (.FunctionType Ts U)
      (.ClosureV (Ts.map (.Param "$x")) b (.Env [] (dfltEnv g L))) = true := by
  have hx : occurs_free "$x" b = false := dfltE_free (fun a _ e => by
    have := congrArg String.toList e
    simp [dfltN] at this) n hU h
  have hrd : ∀ Us : List Ty, reads_declared ss (Us.map (.Param "$x")) b = true := by
    intro Us
    induction Us with
    | nil => rfl
    | cons U Us ih => simp only [List.map_cons, reads_declared, hx, ih, Bool.not_false, Bool.true_or, Bool.and_self]
  obtain ⟨hsub, hcov, hdp, hcap⟩ := dfltEnv_checks O (.Program fs cs ss is eqs ft) gt Ls g L
  obtain ⟨t1, p1⟩ := dfltE_typed hD (fs := fs) (is := is) (eqs := eqs) (ft := ft) (gt := gt) n
      (seen := seen) hU hdU h h'
    ((dfltVars_params L).params Ts Ts) ht
  rw [value_checks]
  simp only [env_subst, program_sorts, param_types_dflt, erase_substs_nil, hTs, p1, hrd, no_type_bindings, hU]
  simp only [decide_true, Bool.true_and, Bool.and_self, Bool.or_eq_true]
  refine .inl (@decide_eq_true _ (Classical.propDecidable _) ⟨dfltParams L, ?_⟩)
  simp only [hsub, hcov, hdp, hcap,
    erase_substs_nil, param_types_dflt, hTs, hU, t1, is_type]
  simp

end Inox.Encoded
