/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Flat
public import Inox.Lowered.Representatives
public import Inox.Joined.ChosenCodes
public import Inox.Joined.CollLow
public import Inox.Joined.Down
public import Inox.Joined.RepTyped
public import Inox.Quotient.Ground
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
# The lowering of inputs of the types of quotients

A value of the input is lowered as the value with the representatives of the quotients in it
(`RepV`), which has no quotient left to choose for: the lowerings of this one (`LowOf`) are those
of the value itself (`vr_unfactor`). It is of the types of the value, where the representatives are
(`RepsOfTy`), so it is lowered to a value of the type of Logos that the type of the input is
(`lower_tyR`, `lower_tupR`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (eqPrim OfTy OfTys substParams)
open Inox.Quotient (HasE HasQuotients hasE_of_type)

variable {cs : List Constructor} {ss : List ADTSort} {rep : Id → List Ty → List Value → List Value}

/-- The erased types of the parameters `ps` are of `G`. -/
def ParamsIn (G : Ty → Prop) (ps : List Param) : Prop := ∀ T ∈ erase_params ps, G T

/-- The representatives are of the types of what they represent, at the types that `G` has the
erasures of. -/
def RepsOfTy (cs : List Constructor) (ss : List ADTSort) (G : Ty → Prop)
    (rep : Id → List Ty → List Value → List Value) : Prop :=
  ∀ T c tps vs, G (erase T) → OfTy cs ss T (.ADTV c tps vs) →
    OfTy cs ss T (.ADTV c tps (rep c tps vs))

/-- The erased types of the fields of a constructor are those of `ctorTys`. -/
theorem erase_substParams (σ : List (Id × Ty)) : ∀ fs : List Param,
    erase_params (substParams σ fs) =
      erase_all ((param_types fs).map (esubst fun x => (eraseSub σ).lookup x))
  | [] => rfl
  | .Param _ T :: fs => by
    simp only [substParams, erase_params, param_types, List.map_cons, erase_all_cons,
      erase_substParams σ fs, ← erase_tsubst_substTy]
    rfl

variable {G : Ty → Prop}

/-- A construction is of the types of another of the same constructor whose fields are of the types
of its fields. -/
theorem ofTy_fields (hG : ClosedUnder cs ss G) {c : Id} {tps : List Ty} {vs ws : List Value}
    (h : ∀ fs, ParamsIn G fs → OfTys cs ss fs vs → OfTys cs ss fs ws) :
    ∀ {T : Ty}, G (erase T) → OfTy cs ss T (.ADTV c tps vs) → OfTy cs ss T (.ADTV c tps ws)
  | T, hT, hv => by
    cases hv with
    | refine hv => exact .refine (ofTy_fields hG h hT hv)
    | @adt _ s args fs _ tparams _ _ hc hs hl hvs _ he =>
      refine .adt hc hs hl (h _ ?_ hvs) he
      intro F hF
      rw [erase_substParams, ← zip_erase_all] at hF
      simp only [erase] at hT
      exact hG.adt (c := c) hT (by simp [ctorTys, hc, hs, erase_all_len, hl]) F hF
termination_by T => sizeOf T

/-- So is a tuple. -/
theorem ofTy_components (hG : ClosedUnder cs ss G) {vs ws : List Value}
    (h : ∀ fs, ParamsIn G fs → OfTys cs ss fs vs → OfTys cs ss fs ws) :
    ∀ {T : Ty}, G (erase T) → OfTy cs ss T (.TupleV vs) → OfTy cs ss T (.TupleV ws)
  | _, hT, .refine hv => .refine (ofTy_components hG h hT hv)
  | _, hT, .tuple hvs => .tuple (h _ (fun F hF => hG.tuple (by simpa only [erase] using hT) F
      (by rwa [erase_all_params])) hvs)
  | _, hT, .sigma hvs => .sigma (h _ (fun F hF => hG.tuple (by simpa only [erase] using hT) F
      (by rwa [append_erase_params])) hvs)

theorem repV_eqPrim {v w : Value} (h : RepV rep v w) (hw : eqPrim w = true) : w = v := by
  cases h <;> first | rfl | simp [eqPrim] at hw

theorem repVs_eqPrim : ∀ {vs ws : List Value}, RepVs rep vs ws → (∀ w ∈ ws, eqPrim w = true) → ws = vs
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hw => by
    rw [repV_eqPrim h (hw _ (.head _)), repVs_eqPrim hs fun w h => hw w (.tail _ h)]

theorem repVE_eqPrim : ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
    (∀ k ∈ map_keys ys, eqPrim k = true) → map_keys ys = map_keys xs
  | _, _, .nil, _ => rfl
  | _, _, .cons h _ hs, hw => by
    simp only [map_keys, List.mem_cons, forall_eq_or_imp] at hw ⊢
    rw [repV_eqPrim h hw.1, repVE_eqPrim hs hw.2]

/-- A set is of the types of another whose elements are of the types of its elements, and that is
the same where its elements are scalars. -/
theorem ofTy_elemsR (hG : ClosedUnder cs ss G) {B : Ty} {vs ws : List Value}
    (h : ∀ A, G (erase A) → (∀ v ∈ vs, OfTy cs ss A v) → ∀ w ∈ ws, OfTy cs ss A w)
    (he : (∀ w ∈ ws, eqPrim w = true) → ws = vs) :
    ∀ {T : Ty}, G (erase T) → OfTy cs ss T (.SetV B vs) → OfTy cs ss T (.SetV B ws)
  | _, hT, .refine hv => .refine (ofTy_elemsR hG h he hT hv)
  | _, hT, .set hvs hB hn => .set (h _ (hG.set (by simpa only [erase] using hT)) hvs) hB fun hw => by
      have := he hw
      subst this
      exact hn hw

/-- So is a map. -/
theorem ofTy_entriesR (hG : ClosedUnder cs ss G) {B B' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : ∀ A, G (erase A) → (∀ k w, MapEntry.MapEntry k w ∈ xs → OfTy cs ss A k) →
      ∀ k w, MapEntry.MapEntry k w ∈ ys → OfTy cs ss A k)
    (hw : ∀ A, G (erase A) → (∀ k w, MapEntry.MapEntry k w ∈ xs → OfTy cs ss A w) →
      ∀ k w, MapEntry.MapEntry k w ∈ ys → OfTy cs ss A w)
    (hd : ∀ A, G (erase A) → OfTy cs ss A d → OfTy cs ss A e)
    (he : (∀ k ∈ map_keys ys, eqPrim k = true) → map_keys ys = map_keys xs) :
    ∀ {T : Ty}, G (erase T) → OfTy cs ss T (.MapV B B' xs d) → OfTy cs ss T (.MapV B B' ys e)
  | _, hT, .refine hv => .refine (ofTy_entriesR hG hk hw hd he hT hv)
  | _, hT, .map h1 h2 h3 h4 h5 hn =>
    have hG' := hG.map (by simpa only [erase] using hT)
    .map (hk _ hG'.1 h1) (hw _ hG'.2 h2) (hd _ hG'.2 h3) h4 h5 fun hp => by
      have := he hp
      rw [this] at hp ⊢
      exact hn hp

mutual
/-- A value with its representatives is of the types of the value. -/
theorem ofTy_repV (hG : ClosedUnder cs ss G) (hR : RepsOfTy cs ss G rep) :
    ∀ {v w : Value}, RepV rep v w → ∀ {T : Ty}, G (erase T) → OfTy cs ss T v → OfTy cs ss T w
  | _, _, .leaf _, _, _, hv => hv
  | _, _, .adt h, _, hT, hv =>
    ofTy_fields hG (fun _ hp hf => ofTys_repVs hG hR h hp hf) hT (hR _ _ _ _ hT hv)
  | _, _, .tuple h, _, hT, hv => ofTy_components hG (fun _ hp hf => ofTys_repVs hG hR h hp hf) hT hv
  | _, _, .set h, _, hT, hv =>
    ofTy_elemsR hG (fun _ hA hv => ofTy_repVs hG hR h hA hv) (repVs_eqPrim h) hT hv
  | _, _, .map h hd, _, hT, hv =>
    ofTy_entriesR hG (fun _ hA hv => (ofTy_repVE hG hR h).1 hA hv)
      (fun _ hA hv => (ofTy_repVE hG hR h).2 hA hv) (fun _ hA hv => ofTy_repV hG hR hd hA hv)
      (repVE_eqPrim h) hT hv
theorem ofTy_repVs (hG : ClosedUnder cs ss G) (hR : RepsOfTy cs ss G rep) :
    ∀ {vs ws : List Value}, RepVs rep vs ws → ∀ {A : Ty}, G (erase A) →
      (∀ v ∈ vs, OfTy cs ss A v) → ∀ w ∈ ws, OfTy cs ss A w
  | _, _, .nil, _, _, _ => fun _ h => by cases h
  | _, _, .cons h hs, _, hA, hv =>
    List.forall_mem_cons.mpr ⟨ofTy_repV hG hR h hA (hv _ (.head _)),
      ofTy_repVs hG hR hs hA fun v h => hv v (.tail _ h)⟩
theorem ofTy_repVE (hG : ClosedUnder cs ss G) (hR : RepsOfTy cs ss G rep) :
    ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
      (∀ {A : Ty}, G (erase A) → (∀ k w, MapEntry.MapEntry k w ∈ xs → OfTy cs ss A k) →
        ∀ k w, MapEntry.MapEntry k w ∈ ys → OfTy cs ss A k) ∧
      ∀ {A : Ty}, G (erase A) → (∀ k w, MapEntry.MapEntry k w ∈ xs → OfTy cs ss A w) →
        ∀ k w, MapEntry.MapEntry k w ∈ ys → OfTy cs ss A w
  | _, _, .nil => ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
  | _, _, .cons ha hb hs =>
    ⟨fun hA hv k w h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ofTy_repV hG hR ha hA (hv _ _ (.head _))
      · exact (ofTy_repVE hG hR hs).1 hA (fun k w h => hv k w (.tail _ h)) k w h,
    fun hA hv k w h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ofTy_repV hG hR hb hA (hv _ _ (.head _))
      · exact (ofTy_repVE hG hR hs).2 hA (fun k w h => hv k w (.tail _ h)) k w h⟩
theorem ofTys_repVs (hG : ClosedUnder cs ss G) (hR : RepsOfTy cs ss G rep) :
    ∀ {vs ws : List Value}, RepVs rep vs ws → ∀ {fs : List Param}, ParamsIn G fs →
      OfTys cs ss fs vs → OfTys cs ss fs ws
  | _, _, .nil, _, _, h => h
  | _, _, .cons h hs, _, hp, .cons hv hr =>
    .cons (ofTy_repV hG hR h (hp _ (by simp [erase_params])) hv)
      (ofTys_repVs hG hR hs (fun F hF => hp F (by simp [erase_params, hF])) hr)
end

/-! ## Every value has representatives -/

theorem repVs_exists {n : Nat} (ih : ∀ v : Value, sizeOf v < n → ∃ w, RepV rep v w) :
    ∀ vs : List Value, (∀ v ∈ vs, sizeOf v < n) → ∃ ws, RepVs rep vs ws
  | [], _ => ⟨[], .nil⟩
  | v :: vs, h =>
    let ⟨w, hw⟩ := ih v (h v List.mem_cons_self)
    let ⟨ws, hws⟩ := repVs_exists ih vs fun u hu => h u (List.mem_cons_of_mem _ hu)
    ⟨w :: ws, .cons hw hws⟩

theorem repVE_exists {n : Nat} (ih : ∀ v : Value, sizeOf v < n → ∃ w, RepV rep v w) :
    ∀ xs : List MapEntry, sizeOf xs < n → ∃ ys, RepVE rep xs ys
  | [], _ => ⟨[], .nil⟩
  | .MapEntry a b :: xs, h => by
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at h
    obtain ⟨a', ha⟩ := ih a (by omega)
    obtain ⟨b', hb⟩ := ih b (by omega)
    obtain ⟨ys, hys⟩ := repVE_exists ih xs (by omega)
    exact ⟨_, .cons ha hb hys⟩

theorem repV_exists (hS : RepsSmaller rep) (v : Value) : ∃ w, RepV rep v w := by
  suffices h : ∀ n, ∀ v : Value, sizeOf v < n → ∃ w, RepV rep v w from h _ v (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro v hv
    cases v with
    | ADTV c tps vs =>
      obtain ⟨ws, hws⟩ := repVs_exists ih (rep c tps vs) fun w hw => by
        have := hS c tps vs w hw; omega
      exact ⟨_, .adt hws⟩
    | TupleV vs =>
      obtain ⟨ws, hws⟩ := repVs_exists ih vs fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv; omega
      exact ⟨_, .tuple hws⟩
    | SetV A vs =>
      obtain ⟨ws, hws⟩ := repVs_exists ih vs fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv; omega
      exact ⟨_, .set hws⟩
    | MapV A B xs d =>
      simp only [Value.MapV.sizeOf_spec] at hv
      obtain ⟨ys, hys⟩ := repVE_exists ih xs (by omega)
      obtain ⟨e, he⟩ := ih d (by omega)
      exact ⟨_, .map hys he⟩
    | _ => exact ⟨_, .leaf rfl⟩

open Classical in
/-- The value `v` with the representatives of the quotients in it. -/
noncomputable def repOf (rep : Id → List Ty → List Value → List Value) (v : Value) : Value :=
  if h : ∃ w, RepV rep v w then h.choose else v

theorem repOf_spec (hS : RepsSmaller rep) (v : Value) : RepV rep v (repOf rep v) := by
  unfold repOf
  rw [dite_eq_left (repV_exists hS v)]
  exact (repV_exists hS v).choose_spec

/-! ## The lowering -/

section
variable {K : CMap} {D : List Data} {M : List (Ty × Id)} {C : Codes}
  {cd : Ty → Value → Int}

/-- The values with their representatives have no quotient left to choose for. -/
theorem ownReps_flat : OwnReps cs M C.flat := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- A value of the input of a type that is lowered to a type of Logos is related to each of the
lowerings of the value with its representatives, which are of that type. -/
theorem lower_tyR (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hG : ClosedUnder cs ss G)
    (hR : RepsOfTy cs ss G C.rep)
    {T : Ty} {v u : Value} {T' : Ty} {w : Value}
    (hT : G (erase T)) (hv : OfTy cs ss T v)
    (h : fieldTyOk M T T' = true) (hu : RepV C.rep v u) (hw : LowOf cd K u w) :
    VR K C v w ∧ HasV D w T' :=
  let ⟨h1, h2⟩ := lower_tyL (C := C.flat) hM hC ownReps_flat (ofTy_repV hG hR hu hT hv) h hw
  ⟨vr_unfactor hu h1, h2⟩

/-- `lower_tyR` of a tuple. -/
theorem lower_tupR (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hG : ClosedUnder cs ss G)
    (hR : RepsOfTy cs ss G C.rep)
    {T : Ty} {v u : Value} {T' : Ty} {w : Value}
    (hT : G (erase T)) (hv : OfTy cs ss T v)
    (h : tupTyOk D M T T' = true) (hu : RepV C.rep v u) (hw : LowOf cd K u w) :
    VR K C v w ∧ HasV D w T' :=
  let ⟨h1, h2⟩ := lower_tupL (C := C.flat) hM hC ownReps_flat (ofTy_repV hG hR hu hT hv) h hw
  ⟨vr_unfactor hu h1, h2⟩

end

/-! ## Values that the semantics types -/

section
variable {O : Oracle} {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  {ft : FunctionTypes} {K : CMap} {D : List Data} {M : List (Ty × Id)}

/-- The types of datatypes in `M` have as many type arguments as their sorts have parameters. -/
def AritiesOk (ss : List ADTSort) (M : List (Ty × Id)) : Prop :=
  ∀ s tps s', (Ty.ADTType s tps, s') ∈ M → sortArityEq ss s tps = true

theorem ofTy_typed_fields (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {n : Nat}
    (ih : ∀ v, sizeOf v < n → ∀ (T T' : Ty) (E : Env), O.has_type Pin E v T = true →
      fieldTyOk M (O.resolve (env_types E) T) T' = true →
        OfTy cs ss (O.resolve (env_types E) T) v)
    {tps : List Id} {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      fieldsMatch M (substParams (tps.zip (O.resolve_all tenv args)) fs) fs' = true →
      O.params_have_types Pin E vs fs = true →
        OfTys cs ss (substParams (tps.zip (O.resolve_all tenv args)) fs) vs
  | [], _, [], _, _, _, _, _ => .nil
  | [], _, _ :: _, _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, _, [], _, _, _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, [], _ :: _, _, _, _, hm, _ => by simp [substParams, fieldsMatch] at hm
  | .Param f T :: fs, (f', T') :: fs', v :: vs, E, henv, hsz, hm, h => by
    simp only [substParams, fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at hm
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    have hres := resolve_inst hO tps args tenv T
    rw [← henv] at hres
    refine .cons ?_ (ofTy_typed_fields hO hTW ih fs fs' vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv) (fun u hu => hsz u (by simp [hu]))
      hm.2 hvs)
    rw [← hres] at hm ⊢
    rcases hm.1 with hm | ⟨hm, -⟩
    · exact ih v (hsz v (by simp)) T T' E hv hm
    · obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW _ T E v (Nat.lt_succ_self _) hv hm
      revert hm
      cases O.resolve (env_types E) T <;> intro hm <;> simp [isArrow] at hm
      · exact .fn
      · exact .pi

/-- A value that the semantics types at a type that is lowered to one of Logos is of the type. -/
theorem ofTy_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hM : dataMapOk cs ss K D M = true) (hA : AritiesOk ss M) :
    ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env),
      sizeOf (env_types E) + sizeOf T < m →
        O.has_type (.Program fns cs ss is eqm ft) E v T = true →
          fieldTyOk M (O.resolve (env_types E) T) T' = true →
            OfTy cs ss (O.resolve (env_types E) T) v
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, hm, h, hT => by
    rw [hO.resolve] at hT ⊢
    cases T with
    | IntegerType | BooleanType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      constructor
    | RealType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .real (rat_of_canon h.1 h.2)
    | StringType =>
      rw [has_type_kept hO rfl] at h
      have h := (primOf_iff.mp h).2
      cases v <;> simp [prim_has_type] at h
      exact .str (bound_of_valid_chars h)
    | BVType s w =>
      obtain ⟨rfl, -, h0⟩ := fieldTyOk_bv hT
      rw [has_type_kept hO (by simpa [keptTy] using h0)] at h
      have h := (primOf_iff.mp h).2
      cases v <;> simp [prim_has_type] at h
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
      exact .bv ⟨h0, h1, by rwa [pow2_eq' (by omega)] at h2⟩
    | TypeParameter a =>
      simp only at hT ⊢
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact ofTy_typed hO hTW hM hA (n + 1) v hsz m u T' (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact .refine (ofTy_typed hO hTW hM hA (n + 1) v hsz m U T' E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hT)
    | ADTType s args =>
      simp only at hT ⊢
      obtain ⟨s', rfl, hmem⟩ := fieldTyOk_adt hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨hcm, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hlc
            cases hk
            obtain rfl := lookup_sort_name hls
            have har := hA _ _ _ hmem
            simp only [sortArityEq, hls, beq_iff_eq] at har
            have hd := List.all_eq_true.mp hM _ hmem
            simp only [hls] at hd
            have hk := List.all_eq_true.mp hd _ hcm
            simp only [bne_self_eq_false, Bool.false_or] at hk
            split at hk
            · split at hk
              · next d i fs' hf =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                refine .adt hlc hls har (ofTy_typed_fields hO hTW
                  (fun u hu T T' E => ofTy_typed hO hTW hM hA n u hu _ T T' E (Nat.lt_succ_self _))
                  fields fs' vs (.Env (bind_types tparams args (env_types E)) []) rfl
                  (fun w hw => ?_) hk.2.1 hpv) rfl
                have := List.sizeOf_lt_of_mem hw
                simp only [Value.ADTV.sizeOf_spec] at hsz
                omega
              · cases hk
            · cases hk
          · cases h
        · cases h
      | _ => simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT

variable {C : Codes} {cd : Ty → Value → Int}

/-- `lower_vhL` where the values of quotients are lowered to chosen members of their classes: a value
of the input of its type is related to each of the lowerings of the value with its representatives,
which are of the type of Logos. -/
theorem lower_vhR (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hM : dataMapOk cs ss K D M = true) (hA : AritiesOk ss M)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hG : ClosedUnder cs ss G)
    (hR : RepsOfTy cs ss G C.rep) {T T' : Ty} {E : Env} {v u w : Value}
    (h : O.has_type (.Program fns cs ss is eqm ft) E v T = true)
    (hT : fieldTyOk M (O.resolve (env_types E) T) T' = true)
    (hGT : G (erase (O.resolve (env_types E) T))) (hu : RepV C.rep v u) (hw : LowOf cd K u w) :
    VR K C v w ∧ HasV D w T' :=
  lower_tyR hM hC hG hR hGT
    (ofTy_typed hO hTW hM hA _ v (Nat.lt_succ_self _) _ T T' E (Nat.lt_succ_self _) h hT) hT hu hw

end

/-! ## The chosen members -/

section
variable {O : Oracle} {P : Program} {E : Bool → Id → Bool} {N : Ty → Prop}

/-- A construction has the erased type of its sort at the type arguments that it holds. -/
theorem ofTy_adt_erase {c : Id} {tps : List Ty} {vs : List Value} : ∀ {T : Ty},
    OfTy cs ss T (.ADTV c tps vs) →
      ∃ s fs, erase T = .ADTType s tps ∧ lookup_ctor cs c = .Ok (.Constructor c s fs)
  | T, hv => by
    cases hv with
    | refine hv =>
      have := ofTy_adt_erase hv
      simpa only [erase] using this
    | adt hc _ _ _ he => exact ⟨_, _, by rw [erase, he], hc⟩
termination_by T => sizeOf T

/-- The types of quotients among those of `G` are of `N`. -/
def QuotTys (P : Program) (G N : Ty → Prop) : Prop :=
  ∀ c s fs tps, lookup_ctor (pCs P) c = .Ok (.Constructor c s fs) → sort_equality P c ≠ none →
    G (.ADTType s tps) → N (.ADTType s tps)

/-- The chosen members of the classes of the values of quotients are of the types of these. -/
theorem repsOfTy_chosen [ByResults] [KeepsAdmitted O P] (hO : O.Sound) (hT : O.TypingWF P)
    (hL : Inox.Quotient.GLaws O P (LinkRep E O P))
    (hinj : ∀ {c d f : Id}, sort_equality P c = some f → sort_equality P d = some f → c = d)
    (hN : FlatTys P N) (hq : QuotTys P G N) :
    RepsOfTy (pCs P) (pSs P) G
      (chosenRep O P (Inox.Quotient.fieldShapes P) (LinkRep E O P)) := by
  intro T c tps vs hG hv
  rcases chosenRep_spec hO hL hinj (F := Inox.Quotient.fieldShapes P) c tps vs with
    h | ⟨f, y, hf, hy, h, -⟩
  · rwa [h]
  · rw [h]
    obtain ⟨-, c', env, s', args, hf', ht⟩ := hy
    cases hinj hf' hf
    obtain ⟨s, fs, he, hc⟩ := ofTy_adt_erase hv
    refine ofTy_of_tcv (A := .admitted O P) ?_
    rw [he] at hG ⊢
    have := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) ht
    refine tcv_of_hasE hO hT hN ?_ (.flat rfl) (hq c s fs tps hc (by simp [hf]) hG)
    rw [Intended.resolveT] at this
    simp only [erase] at this ⊢
    cases this with
    | prim h => simp [prim_has_type] at h
    | adt h1 h2 h3 h4 h5 =>
      have hs : Inox.Quotient.ctorSort P c = some s := by
        cases P; simp only [Inox.Quotient.ctorSort, pCs] at hc ⊢; rw [hc]
      cases hs.symm.trans h1
      exact .adt h1 h2 h3 h4 h5

/-- They aren't larger. -/
theorem repsSmaller_chosen (hO : O.Sound) {Rep : Id → List Ty → Value → Prop}
    (hL : Inox.Quotient.GLaws O P Rep)
    (hinj : ∀ {c d f : Id}, sort_equality P c = some f → sort_equality P d = some f → c = d)
    {F : Id → List Ty → Option (List Inox.Quotient.Shape)} :
    RepsSmaller (chosenRep O P F Rep) := by
  intro c tps vs w hw
  rcases chosenRep_spec hO hL hinj (F := F) c tps vs with h | ⟨f, y, -, -, h, hle⟩
  · rw [h] at hw
    have := List.sizeOf_lt_of_mem hw
    simp only [Value.ADTV.sizeOf_spec]
    omega
  · rw [h, List.mem_singleton] at hw
    subst hw
    simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at hle ⊢
    omega

/-- The type `T` that the link lowers is, where it is one of a quotient, one without refinements in
its type arguments, of data. -/
def QuotTysClosed (P : Program) (W : Id → List Ty → Bool) (M : List (Ty × Id)) : Prop :=
  ∀ s tps s', (Ty.ADTType s tps, s') ∈ M → ∀ c fs,
    lookup_ctor (pCs P) c = .Ok (.Constructor c s fs) → sort_equality P c ≠ none →
      Inox.Quotient.simpleA tps = true ∧ W s tps = true

/-- The chosen members of the classes of the values of quotients have the types of these. -/
theorem repsTyped_chosen [ByResults] (hO : O.Sound) (hT : O.TypingWF P)
    (hL : Inox.Quotient.GLaws O P (LinkRep E O P))
    (hinj : ∀ {c d f : Id}, sort_equality P c = some f → sort_equality P d = some f → c = d)
    {W : Id → List Ty → Bool} (hW : Inox.Quotient.DetFields O P W) (hI : Inox.Quotient.InvDet O P W)
    {M : List (Ty × Id)} (hM : QuotTysClosed P W M) :
    RepsTyped O P M (chosenRep O P (Inox.Quotient.fieldShapes P) (LinkRep E O P)) := by
  intro c tps vs s args env s' hm h
  rcases chosenRep_spec hO hL hinj (F := Inox.Quotient.fieldShapes P) c tps vs with
    h' | ⟨f, y, hf, hy, h', -⟩
  · rwa [h']
  rw [h']
  obtain ⟨-, c', env', s0, args', hf', ht⟩ := hy
  cases hinj hf' hf
  -- the constructor is of the sort `s`, and the type arguments are `tps`
  have key : ∀ {vs : List Value} {s : Id} {args : List Ty} {env : Env},
      O.has_type P env (.ADTV c tps vs) (.ADTType s args) = true →
        (∃ fs, lookup_ctor (pCs P) c = .Ok (.Constructor c s fs)) ∧
          erase_all (Intended.resolveA (env_types env) args) = tps := by
    intro vs s args env h
    rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
    cases P with
    | Program fns cs ss is eqm ft =>
    dsimp only at h
    split at h
    · next c1 s2 fields hk =>
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, -⟩ := h
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at h1
        obtain ⟨-, _, _, hk'⟩ := Inox.Simplified.lookup_ctor_mem hk
        cases hk'
        exact ⟨⟨fields, hk⟩, h1.symm⟩
      · cases h
    · cases h
  obtain ⟨⟨fs, hc⟩, e1⟩ := key h
  obtain ⟨⟨fs', hc'⟩, e2⟩ := key ht
  cases hc.symm.trans hc'
  have hres : O.resolve (env_types env) (.ADTType s args) =
      .ADTType s (Intended.resolveA (env_types env) args) := by
    rw [Intended.soundRest_resolve_eq hO.toSoundRest, Intended.resolveT]
  rw [hres] at hm
  obtain ⟨hs, hw⟩ := hM _ _ _ hm c fs hc (by simp [hf])
  rw [Inox.Quotient.erase_simpleA _ hs] at e1
  rw [e1] at hs hw
  have e : erase (Intended.resolveT (env_types env') (.ADTType s args')) = .ADTType s tps := by
    simp only [Intended.resolveT, erase, e2]
  have h1 := Inox.Quotient.closed_type hT hO hW hI ht
    (by rw [e]; simp [Inox.Quotient.detB, hs, hw])
  rw [e] at h1
  have e3 : Intended.resolveT (env_types env) (.ADTType s args) = .ADTType s tps := by
    rw [Intended.resolveT, e1]
  have h2 := Inox.Quotient.sq_closed (P := P) (tys := env_types env) (vs := env_vars env)
    (v := .ADTV c tps [y]) (t := .ADTType s args) (by rw [e3]; simpa [Inox.Quotient.simpleT] using hs)
  rw [e3] at h2
  cases env
  exact hT.detC _ _ (h1.inv hT.rhs_sq (Inox.QEquiv.sq_equivalence.symm h2))

end

/-! ## What the link needs of the representatives -/

/-- What the proof of the link needs of the representatives that the codes `C` give the values of the
input: they are smaller, and of the types of what they represent, so that the values of the types of
`G` are related to the lowerings of the values with their representatives. -/
structure RepsOk (O : Oracle) (P : Program) (K : CMap) (D : List Data)
    (M : List (Ty × Id)) (C : Codes) (cd : Ty → Value → Int) (G : Ty → Prop) : Prop where
  small : RepsSmaller C.rep
  typed : RepsTyped O P M C.rep
  low : ∀ {T T' : Ty} {E : Env} {v u w : Value}, O.has_type P E v T = true →
    fieldTyOk M (O.resolve (env_types E) T) T' = true → G (erase (O.resolve (env_types E) T)) →
      RepV C.rep v u → LowOf cd K u w → VR K C v w ∧ HasV D w T'
  lowTy : ∀ {T T' : Ty} {v u w : Value}, OfTy (pCs P) (pSs P) T v → fieldTyOk M T T' = true →
    G (erase T) → RepV C.rep v u → LowOf cd K u w → VR K C v w ∧ HasV D w T'
  lowTup : ∀ {T T' : Ty} {v u w : Value}, OfTy (pCs P) (pSs P) T v → tupTyOk D M T T' = true →
    G (erase T) → RepV C.rep v u → LowOf cd K u w → VR K C v w ∧ HasV D w T'

section
variable {O : Oracle} {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  {ft : FunctionTypes} {K : CMap} {D : List Data} {M : List (Ty × Id)}
  {C : Codes} {cd : Ty → Value → Int}

/-- Values are lowered as the values with the chosen members of the classes of the quotients in
them. -/
theorem repsOk_chosen [ByResults] {E : Bool → Id → Bool} {N : Ty → Prop} {W : Id → List Ty → Bool}
    [KeepsAdmitted O (.Program fns cs ss is eqm ft)] (hO : O.Sound)
    (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hM : dataMapOk cs ss K D M = true)
    (hA : AritiesOk ss M) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hG : ClosedUnder cs ss G)
    (hrep : C.rep = chosenRep O (.Program fns cs ss is eqm ft)
      (Inox.Quotient.fieldShapes (.Program fns cs ss is eqm ft))
      (LinkRep E O (.Program fns cs ss is eqm ft)))
    (hL : Inox.Quotient.GLaws O (.Program fns cs ss is eqm ft)
      (LinkRep E O (.Program fns cs ss is eqm ft)))
    (hinj : ∀ {c d f : Id}, sort_equality (.Program fns cs ss is eqm ft) c = some f →
      sort_equality (.Program fns cs ss is eqm ft) d = some f → c = d)
    (hN : FlatTys (.Program fns cs ss is eqm ft) N) (hq : QuotTys (.Program fns cs ss is eqm ft) G N)
    (hW : Inox.Quotient.DetFields O (.Program fns cs ss is eqm ft) W)
    (hI : Inox.Quotient.InvDet O (.Program fns cs ss is eqm ft) W)
    (hMq : QuotTysClosed (.Program fns cs ss is eqm ft) W M) :
    RepsOk O (.Program fns cs ss is eqm ft) K D M C cd G := by
  have hR : RepsOfTy cs ss G C.rep := hrep ▸ repsOfTy_chosen hO hTW hL hinj hN hq
  exact {
    small := hrep ▸ repsSmaller_chosen hO hL hinj
    typed := hrep ▸ repsTyped_chosen hO hTW hL hinj hW hI hMq
    low := fun ht hT hGT hu hw => lower_vhR hO hTW hM hA hC hG hR ht hT hGT hu hw
    lowTy := fun hv hT hGT hu hw => lower_tyR hM hC hG hR hGT hv hT hu hw
    lowTup := fun hv hT hGT hu hw => lower_tupR hM hC hG hR hGT hv hT hu hw }

end

end Inox.Joined
