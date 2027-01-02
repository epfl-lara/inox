/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvOfTyped
public import Inox.Joined.NoAsmEval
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
# Typed values hold admitted closures

The closures of a value that the semantics types, with the open answers, at a type of `tcvTy`, are
closures that the oracle admits: where the admitted closures assume nothing, so does the value
(`noAsmV_of_parts`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

theorem mem_types_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {env : Env} :
    ∀ {xs : List Value} {Ts : List Ty}, openAns O (.have_types P env xs Ts) = true →
      ∀ x ∈ xs, ∃ T ∈ Ts, openAns O (.has_type P env x T) = true
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | x :: xs, T :: Ts, h, y, hy => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨T, .head _, h.1⟩
    · obtain ⟨U, hU, h'⟩ := mem_types_of_open hTW h.2 y hy
      exact ⟨U, .tail _ hU, h'⟩

theorem mem_params_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {tenv : List TypeBinding} :
    ∀ {xs : List Value} {ps : List Param} {vars : List Binding},
      openAns O (.params_have_types P (.Env tenv vars) xs ps) = true →
      ∀ x ∈ xs, ∃ T ∈ param_types ps, ∃ vars, openAns O (.has_type P (.Env tenv vars) x T) = true
  | [], _, _, _, _, hx => by cases hx
  | _ :: _, [], _, h, _, _ => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | x :: xs, .Param y T :: ps, _, h, z, hz => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨T, by simp [param_types], _, h.1⟩
    · obtain ⟨U, hU, w, h'⟩ := mem_params_of_open hTW h.2 z hz
      exact ⟨U, by simp only [param_types, List.mem_cons] at hU ⊢; exact .inr hU, w, h'⟩

theorem mem_sigma_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {tenv : List TypeBinding}
    {U : Ty} : ∀ {ps : List Param} {xs : List Value} {vars : List Binding},
      openAns O (.sigma_has_type P (.Env tenv vars) xs ps U) = true →
      ∀ x ∈ xs, ∃ T, (T ∈ param_types ps ∨ T = U) ∧ ∃ vars,
        openAns O (.has_type P (.Env tenv vars) x T) = true
  | [], [x], vars, h, y, hy => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨U, .inr rfl, vars, h⟩
  | [], [], _, _, _, hx => by cases hx
  | [], _ :: _ :: _, _, h, _, _ | .Param _ _ :: _, [], _, h, _, _ => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | .Param y T :: ps, x :: xs, _, h, z, hz => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨T, .inl (by simp [param_types]), _, h.1⟩
    · obtain ⟨V, hV, w, h'⟩ := mem_sigma_of_open hTW h.2 z hz
      refine ⟨V, hV.imp_left fun hV => ?_, w, h'⟩
      simp only [param_types, List.mem_cons] at hV ⊢; exact .inr hV

theorem all_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {env : Env} {T : Ty} :
    ∀ {xs : List Value}, openAns O (.all_have_type P env xs T) = true →
      ∀ x ∈ xs, openAns O (.has_type P env x T) = true
  | [], _, _, hx => by cases hx
  | x :: xs, h, y, hy => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact all_of_open hTW h.2 y hy

theorem bag_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {env : Env} {T : Ty} :
    ∀ {xs : List BagEntry}, openAns O (.bag_has_type P env xs T) = true →
      ∀ x k, BagEntry.BagEntry x k ∈ xs → openAns O (.has_type P env x T) = true
  | [], _, _, _, hx => by cases hx
  | .BagEntry x j :: xs, h, y, k, hy => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with e | hy
    · cases e; exact h.1.2
    · exact bag_of_open hTW h.2 y k hy

theorem map_of_open {O : Oracle} {P Q : Program} (hTW : O.TypingWF Q) {env : Env} {K V : Ty} :
    ∀ {xs : List MapEntry}, openAns O (.map_has_type P env xs K V) = true →
      ∀ k w, MapEntry.MapEntry k w ∈ xs →
        openAns O (.has_type P env k K) = true ∧ openAns O (.has_type P env w V) = true
  | [], _, _, _, hx => by cases hx
  | .MapEntry x y :: xs, h, k, w, hy => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with e | hy
    · cases e; exact h.1
    · exact map_of_open hTW h.2 k w hy

/-- A value that the semantics types with the open answers, at a type of a class
that the parts of values keep (`PartTypes`), holds only
closures that the oracle admits, and where those assume nothing, it assumes nothing. -/
theorem noAsmV_of_parts {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fs cs ss is eqs ft)) {S : Safe}
    (hA : ∀ t ps b e, admitted O (.Program fs cs ss is eqs ft) t (.ClosureV ps b e) = true →
      noAsmV S (.ClosureV ps b e) = true)
    {ok : Ty → Prop} (hok : PartTypes (.Program fs cs ss is eqs ft) ok) (v : Value) (tenv : List TypeBinding) (T : Ty) (vars : List Binding)
    (hT : ok (erase (Intended.resolveT tenv T)))
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    noAsmV S v = true := by
  have fnc : ∀ t, admitted O (.Program fs cs ss is eqs ft) t v = true → noAsmV S v = true := by
    intro t h
    cases v <;> first | (simp only [noAsmV]; done) | exact hA t _ _ _ h | (simp [admitted] at h)
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase] at hT
    have hb := hok.base hT (by simp only [Oracle.rhsWith] at h; exact h)
    cases v <;> first | (simp only [noAsmV]; done) | (simp [baseV] at hb)
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [Oracle.rhsWith_tparam_none _ (by simpa only [env_types] using hl)] at h
      cases v <;> simp at h; simp [noAsmV]
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT
      refine noAsmV_of_parts hO hTW hA hok v uenv u [] hT ?_
      rwa [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h
  | TupleType Ts =>
    simp only [Intended.resolveT, erase] at hT
    have hT' : ∀ T ∈ Ts, ok (erase (Intended.resolveT tenv T)) :=
      fun T hm => hok.tuple hT _ (mem_resolve hm)
    simp only [Oracle.rhsWith] at h
    cases v <;> simp at h
    rename_i xs
    simp only [noAsmV]
    refine noAsmVs_iff.2 fun x hx => ?_
    have := List.sizeOf_lt_of_mem hx
    obtain ⟨U, hU, hxU⟩ := mem_types_of_open hTW h x hx
    exact noAsmV_of_parts hO hTW hA hok x tenv U vars (hT' U hU) (open_type hTW hxU)
  | ADTType s args =>
    have key : ∃ c xs c' s3 fs' tparams inv eqf, v = .ADTV c (erase_all
        (Intended.resolveA tenv args)) xs ∧ lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧
        openAns O (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs fs') = true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      split at h <;> try cases h
      split at h <;> try cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
      obtain ⟨⟨rfl, ht⟩, h, -⟩ := h
      have ht := @of_decide_eq_true _ (@instDecidableEqList _
        (fun a b => Classical.propDecidable (a = b)) _ _) ht
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
      subst ht
      exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, h⟩
    obtain ⟨c, xs, c', s3, fs', tparams, inv, eqf, rfl, hc, hs, h⟩ := key
    obtain ⟨Fs, hF, he, hTs⟩ := hok.fields hc hs hT
    simp only [noAsmV]
    refine noAsmVs_iff.2 fun x hx => ?_
    have := List.sizeOf_lt_of_mem hx
    obtain ⟨U, hU, w, hxU⟩ := mem_params_of_open hTW h x hx
    exact noAsmV_of_parts hO hTW hA hok x _ U w (hTs U hU) (open_type hTW hxU)
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT
    refine noAsmV_of_parts hO hTW hA hok v tenv U vars hT ?_
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h; exact open_type hTW h.1
  | FunctionType As U =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2
  | PropType =>
    simp only [Intended.resolveT, erase] at hT
    exact absurd hT hok.prop
  | SetType u =>
    simp only [Intended.resolveT, erase] at hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t xs
    simp only [noAsmV]
    refine noAsmVs_iff.2 fun x hx => ?_
    have := List.sizeOf_lt_of_mem hx
    exact noAsmV_of_parts hO hTW hA hok x tenv u vars (hok.set hT)
      (open_type hTW (all_of_open hTW h.2.1 x hx))
  | BagType u =>
    simp only [Intended.resolveT, erase] at hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i t xs
    simp only [noAsmV]
    refine noAsmBag_iff.2 fun x k hx => ?_
    have : sizeOf x < sizeOf (Value.BagV t xs) := by
      have := List.sizeOf_lt_of_mem hx
      simp only [BagEntry.BagEntry.sizeOf_spec, Value.BagV.sizeOf_spec] at this ⊢; omega
    exact noAsmV_of_parts hO hTW hA hok x tenv u vars (hok.bag hT)
      (open_type hTW (bag_of_open hTW h.2.1 x k hx))
  | MapType K V =>
    simp only [Intended.resolveT, erase] at hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i k t xs d
    simp only [noAsmV, Bool.and_eq_true]
    refine ⟨noAsmMap_iff.2 fun x y hx => ?_,
      noAsmV_of_parts hO hTW hA hok d tenv V vars (hok.map hT).2 (open_type hTW h.2.1)⟩
    have hs := List.sizeOf_lt_of_mem hx
    have : sizeOf x < sizeOf (Value.MapV k t xs d) := by
      simp only [MapEntry.MapEntry.sizeOf_spec, Value.MapV.sizeOf_spec] at hs ⊢; omega
    have : sizeOf y < sizeOf (Value.MapV k t xs d) := by
      simp only [MapEntry.MapEntry.sizeOf_spec, Value.MapV.sizeOf_spec] at hs ⊢; omega
    obtain ⟨h1, h2⟩ := map_of_open hTW h.2.2.1 x y hx
    exact ⟨noAsmV_of_parts hO hTW hA hok x tenv K vars (hok.map hT).1 (open_type hTW h1),
      noAsmV_of_parts hO hTW hA hok y tenv V vars (hok.map hT).2 (open_type hTW h2)⟩
  | SigmaType ps U =>
    simp only [Intended.resolveT, erase] at hT
    have hT' := hok.tuple hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i xs
    simp only [noAsmV]
    refine noAsmVs_iff.2 fun x hx => ?_
    have := List.sizeOf_lt_of_mem hx
    obtain ⟨V, hV, w, hxV⟩ := mem_sigma_of_open hTW h x hx
    exact noAsmV_of_parts hO hTW hA hok x tenv V w (by
        rcases hV with hm | rfl
        · exact hT' _ (mem_append_l _ (mem_resolveP hm))
        · exact hT' _ (mem_append_r (.head _) _)) (open_type hTW hxV)
  | _ =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2
termination_by (sizeOf v, sizeOf tenv, sizeOf T)

/-- A closure that an oracle of the typings admits is one that the typings need. -/
theorem admitNeed_of_admitted {O : Oracle} {P : Program} (hTW : O.TypingWF P) {t : Ty}
    {ps : List Param} {b : Expr} {e : Env} (h : admitted O P t (.ClosureV ps b e) = true) :
    O.AdmitNeed P (.ClosureV ps b e) := by
  simp only [admitted, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hi | ha
  · obtain ⟨tys, bs⟩ := e
    exact .inr (.inr (by simp [noAsmV, hi]))
  · by_cases hN : O.NoOpaque P
    · exact (hTW.admits_iff hN _ _).1 ha
    · exact .inl (.inr hN)

/-- A value that an oracle of the typings types with the open answers, at a type of `tcvTy`, is
one that the typings need. -/
theorem admitNeed_of_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (v : Value) (tenv : List TypeBinding) (T : Ty) (vars : List Binding)
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase (Intended.resolveT tenv T)) = true)
    (h : O.rhsWith (openAns O) (.has_type P (.Env tenv vars) v T) = true) :
    O.AdmitNeed P v := by
  by_cases hN : O.AdmitsAny P ∨ progPartial P = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  refine .inr (.inr ?_)
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  refine noAsmV_of_parts hO hTW (fun t ps b e ha => ?_) (tcvTy_parts _) v tenv T vars hT h
  exact ((admitNeed_of_admitted hTW ha).resolve_left fun h' => hN (.inl h')).resolve_left
    fun h' => hN (.inr h')

section
variable {O : Oracle} {P : Program}

theorem admitNeed_or (h : O.AdmitNeed P v) (hN : ¬(O.AdmitsAny P ∨ progPartial P = true)) :
    noAsmV (safeAll P) v = true :=
  (h.resolve_left fun h' => hN (.inl h')).resolve_left fun h' => hN (.inr h')

/-- The components of a tuple that the typings need are. -/
theorem admitNeed_tuple {xs : List Value} (h : O.AdmitNeed P (.TupleV xs)) :
    ∀ x ∈ xs, O.AdmitNeed P x := fun x hx => by
  by_cases hN : O.AdmitsAny P ∨ progPartial P = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  have := admitNeed_or h hN
  simp only [noAsmV] at this
  exact .inr (.inr (noAsmVs_iff.1 this x hx))

/-- A tuple of components that the typings need is. -/
theorem admitNeed_of_tuple {xs : List Value} (h : ∀ x ∈ xs, O.AdmitNeed P x) :
    O.AdmitNeed P (.TupleV xs) := by
  by_cases hN : O.AdmitsAny P ∨ progPartial P = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  refine .inr (.inr ?_)
  simp only [noAsmV]
  exact noAsmVs_iff.2 fun x hx => admitNeed_or (h x hx) hN

/-- The results of a function that the typings need, at arguments that they need, are values that
they need, with any answers. -/
theorem admitNeed_apply (hO : O.SoundRest) {qa : Question → Bool} {g : Bool} {n : Int} {f : Value}
    (hf : O.AdmitNeed P f) {xs : List Value} (hx : ∀ x ∈ xs, O.AdmitNeed P x) {r : Value}
    (h : apply_with O qa P g n f xs = .Ok r) : O.AdmitNeed P r := by
  by_cases hN : O.AdmitsAny P ∨ progPartial P = true
  · exact hN.elim .inl fun h => .inr (.inl h)
  exact .inr (.inr (apply_with_noAsmV hO (safeIn_safeAll P) (admitNeed_or hf hN)
    (noAsmVs_iff.2 fun x hm => admitNeed_or (hx x hm) hN) h))

/-- Values that the semantics types with the open answers at types of `tcvTy` are values that the
typings need. -/
theorem admitNeed_of_types (hO : O.Sound) (hTW : O.TypingWF P) {E : List Binding} {vs : List Value}
    {Ts : List Ty} (hT : ∀ T ∈ Ts, tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : openAns O (.have_types P (.Env [] E) vs Ts) = true) : ∀ x ∈ vs, O.AdmitNeed P x :=
  fun x hx => by
    obtain ⟨T, hT', hxT⟩ := mem_types_of_open hTW h x hx
    exact admitNeed_of_typed hO hTW x [] T E (by rw [Inox.QEquiv.resolveT_nil]; exact hT T hT')
      (open_type hTW hxT)

/-- `admitNeed_of_types`, of parameters. -/
theorem admitNeed_of_params (hO : O.Sound) (hTW : O.TypingWF P) {E : List Binding}
    {vs : List Value} {ps : List Param}
    (hT : ∀ T ∈ param_types ps, tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : openAns O (.params_have_types P (.Env [] E) vs ps) = true) : ∀ x ∈ vs, O.AdmitNeed P x :=
  fun x hx => by
    obtain ⟨T, hT', w, hxT⟩ := mem_params_of_open hTW h x hx
    exact admitNeed_of_typed hO hTW x [] T w (by rw [Inox.QEquiv.resolveT_nil]; exact hT T hT')
      (open_type hTW hxT)

end

end Inox.Joined
