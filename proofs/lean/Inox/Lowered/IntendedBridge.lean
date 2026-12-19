/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.IntendedClasses
import Inox.Lowered.LowerSound
import Inox.SameClosures
import Inox.Scoped

/-!
# Computable bridge to the intended model of dispatchers and coded lambdas

Computable Boolean checks (`keCheck`, `ktCheck`, `kpCheck`, `kpfCheck`, `dataKindsCheck`,
`kindsInCheck`, `kbCheck`, `kbsCheck`, `funTysCheck`, `ctorsInjCheck`, `appsCheck`, `dispCheck`)
with soundness proofs discharging every hypothesis of `hApp_classes`, `appTyped_dom`, and
`appCongr_typed`, plus `ktaCheck`/`kpaCheck`/`dataArgsCheck`/`dispPlainCheck` for plain dispatcher
argument kinds (`appTyped_plain`, `have_typed`).

Combines dispatchers (`dispG`) and coded lambda constants (`lamG`) into `intendedGraph`, proves
`DispGraph`, `intendedGraph_none`, `LamCongr`/`LamClass` for `lamG`, and composes `lower_lowers`,
`lowers_eval`, and `hApp_classes` into `lower_eval_intended_dom` and `lower_eval_intended`.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Local (noS tsubst tsubsts tsubst_noS tsubsts_noS)
open Inox.Classes (Same)
open Inox.Encoded (FunIn)

/-! ## Helpers -/

section Helpers

theorem lookup_ctor_mem {c c1 s : Id} {fs : List Param} :
    ∀ {cs : List Constructor},
      lookup_ctor cs c = .Ok (.Constructor c1 s fs) →
      c = c1 ∧ Constructor.Constructor c1 s fs ∈ cs
  | [], h => by simp [lookup_ctor] at h
  | .Constructor d s0 fs0 :: rest, h => by
    simp only [lookup_ctor] at h
    split at h
    · next hcd =>
      cases h
      exact ⟨hcd, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2⟩ := lookup_ctor_mem h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem lookup_sort_mem {s s3 : Id} {tps : List Id} {inv eqf : Option Id} :
    ∀ {ss : List ADTSort},
      lookup_sort ss s = .Ok (.Sort s3 tps inv eqf) →
      s = s3 ∧ ADTSort.Sort s3 tps inv eqf ∈ ss
  | [], h => by simp [lookup_sort] at h
  | .Sort t tps0 inv0 eq0 :: rest, h => by
    simp only [lookup_sort] at h
    split at h
    · next hst =>
      cases h
      exact ⟨hst, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2⟩ := lookup_sort_mem h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- Computable check that a list of identifiers has no duplicates. -/
def nodupB : List Id → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

theorem nodupB_spec : ∀ {xs : List Id}, nodupB xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupB_spec h.2⟩


end Helpers

/-! ## Computable decidable checks for dispatcher typing and faithfulness -/

section Checks

/-- Computable check for `KE`. -/
def keCheck (D : Id → Bool) (Ta : Id → List Ty) : EK → Ty → Bool
  | e, .RefinementType _ U _ => keCheck D Ta e U
  | .prim .int, .IntegerType => true
  | .prim .bool, .BooleanType => true
  | .prim .real, .RealType => true
  | .prim (.bv s w), .BVType s' w' => s == s' && w == w' && decide (0 < w)
  | .data s, .ADTType s' args => s == s' && D s && tysEqB args (Ta s) && Inox.Local.tysGround (Ta s)
  | .set e, .SetType U => keCheck D Ta e U
  | _, _ => false

theorem keCheck_sound {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {e : EK} {T : Ty}, keCheck D Ta e T = true → KE (fun s => D s = true) Ta e T := by
  intro e T h
  cases T <;> cases e <;> (try cases ‹PK›) <;>
    simp only [keCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
    first
    | contradiction
    | exact .ref (keCheck_sound h)
    | exact .int
    | exact .bool
    | exact .real
    | (rcases h with ⟨⟨rfl, rfl⟩, hw⟩; exact .bv hw)
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩; rw [tysEqB_eq hargs]; exact .data hD hg)
    | exact .set (keCheck_sound h)
termination_by _ T => sizeOf T

mutual
/-- Computable check for `KT`. -/
def ktCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : LK → Ty → Bool
  | k, .RefinementType _ U _ => ktCheck Tg D Ta k U
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w' && decide (0 < w)
  | .rm, .RoundingModeType => true
  | .code g, T => match Tg g with
    | some T' => tyEq 100 T' T
    | none => false
  | .data s, .ADTType s' args => s == s' && D s && tysEqB args (Ta s) && Inox.Local.tysGround (Ta s)
  | .tuple ks, .TupleType Ts => ktsCheck Tg D Ta ks Ts
  | .set e, .SetType U => keCheck D Ta e U
  | .map a b, .MapType U W => keCheck D Ta a U && keCheck D Ta b W
  | _, _ => false

/-- Computable check for `KTs`. -/
def ktsCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => ktCheck Tg D Ta k T && ktsCheck Tg D Ta ks Ts
  | _, _ => false
end

mutual
theorem ktCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {k : LK} {T : Ty}, ktCheck Tg D Ta k T = true → KT Tg (fun s => D s = true) Ta k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [ktCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
    first
    | contradiction
    | exact .ref (ktCheck_sound h)
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨⟨rfl, rfl⟩, hw⟩; exact .bv hw)
    | exact .rm
    | (split at h <;> first | cases h | (rw [← tyEq_eq _ _ _ h]; exact .code ‹_›))
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩; rw [tysEqB_eq hargs]; exact .data hD hg)
    | exact .tuple (ktsCheck_sound h)
    | exact .set (keCheck_sound h)
    | (rcases h with ⟨h1, h2⟩; exact .map (keCheck_sound h1) (keCheck_sound h2))
termination_by _ T => sizeOf T

theorem ktsCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, ktsCheck Tg D Ta ks Ts = true →
      KTs Tg (fun s => D s = true) Ta ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [ktsCheck] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [ktsCheck] at h
    | cons T Ts =>
      simp only [ktsCheck, Bool.and_eq_true] at h
      exact .cons (ktCheck_sound h.1) (ktsCheck_sound h.2)
termination_by _ Ts => sizeOf Ts
end

mutual
/-- Computable check for `KP` under `noS` (hence no `TypeParameter` resolution needed). -/
def kpCheckNoS (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : LK → Ty → Bool
  | k, .RefinementType _ U _ => kpCheckNoS Tg D Ta k U
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w' && decide (0 < w)
  | .rm, .RoundingModeType => true
  | .data s, .ADTType s' args => s == s' && D s && tysEqB args (Ta s) && Inox.Local.tysGround (Ta s)
  | .code g, T => match Tg g with
    | some (.FunctionType As B) =>
      tyEq 100 T (.FunctionType As B) && Inox.Local.tyClosed (.FunctionType As B)
    | _ => false
  | .tuple ks, .TupleType Ts => kpsCheckNoS Tg D Ta ks Ts
  | _, _ => false

/-- Computable check for `KPs` under `noS`. -/
def kpsCheckNoS (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) :
    List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => kpCheckNoS Tg D Ta k T && kpsCheckNoS Tg D Ta ks Ts
  | _, _ => false
end

mutual
theorem kpCheckNoS_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {k : LK} {T : Ty}, kpCheckNoS Tg D Ta k T = true →
      KP Tg (fun s => D s = true) Ta noS k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [kpCheckNoS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
    first
    | contradiction
    | exact .ref (kpCheckNoS_sound h)
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨⟨rfl, rfl⟩, hw⟩; exact .bv hw)
    | exact .rm
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩
       exact .data hD (by rw [tsubsts_noS, tysEqB_eq hargs]) hg)
    | (split at h <;> first
       | cases h
       | (simp only [Bool.and_eq_true] at h
          exact .code ‹_› (by rw [tsubst_noS]; exact tyEq_eq _ _ _ h.1) h.2))
    | exact .tuple (kpsCheckNoS_sound h)
termination_by _ T => sizeOf T

theorem kpsCheckNoS_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, kpsCheckNoS Tg D Ta ks Ts = true →
      KPs Tg (fun s => D s = true) Ta noS ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [kpsCheckNoS] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [kpsCheckNoS] at h
    | cons T Ts =>
      simp only [kpsCheckNoS, Bool.and_eq_true] at h
      exact .cons (kpCheckNoS_sound h.1) (kpsCheckNoS_sound h.2)
termination_by _ Ts => sizeOf Ts
end

mutual
/-- Computable check for `KP`. -/
def kpCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : LK → Ty → Bool
  | k, .RefinementType _ U _ => kpCheck Tg D Ta σ k U
  | k, .TypeParameter x => match σ x with
    | some u => kpCheckNoS Tg D Ta k u
    | none => false
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w' && decide (0 < w)
  | .rm, .RoundingModeType => true
  | .data s, .ADTType s' args =>
    s == s' && D s && tysEqB (tsubsts σ args) (Ta s) && Inox.Local.tysGround (Ta s)
  | .code g, T => match Tg g with
    | some (.FunctionType As B) =>
      tyEq 100 (tsubst σ T) (.FunctionType As B) && Inox.Local.tyClosed (.FunctionType As B)
    | _ => false
  | .tuple ks, .TupleType Ts => kpsCheck Tg D Ta σ ks Ts
  | _, _ => false

/-- Computable check for `KPs`. -/
def kpsCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => kpCheck Tg D Ta σ k T && kpsCheck Tg D Ta σ ks Ts
  | _, _ => false
end

mutual
theorem kpCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {k : LK} {T : Ty}, kpCheck Tg D Ta σ k T = true →
      KP Tg (fun s => D s = true) Ta σ k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [kpCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
    first
    | contradiction
    | exact .ref (kpCheck_sound h)
    | (split at h <;> first | cases h | exact .tparam ‹_› (kpCheckNoS_sound h))
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨⟨rfl, rfl⟩, hw⟩; exact .bv hw)
    | exact .rm
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩; exact .data hD (tysEqB_eq hargs) hg)
    | (split at h <;> first
       | cases h
       | (simp only [Bool.and_eq_true] at h
          exact .code ‹_› (tyEq_eq _ _ _ h.1) h.2))
    | exact .tuple (kpsCheck_sound h)
termination_by _ T => sizeOf T

theorem kpsCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, kpsCheck Tg D Ta σ ks Ts = true →
      KPs Tg (fun s => D s = true) Ta σ ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [kpsCheck] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [kpsCheck] at h
    | cons T Ts =>
      simp only [kpsCheck, Bool.and_eq_true] at h
      exact .cons (kpCheck_sound h.1) (kpsCheck_sound h.2)
termination_by _ Ts => sizeOf Ts
end

/-- Computable check for `KPf`. -/
def kpfCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : List LK → List Param → Bool
  | [], [] => true
  | k :: ks, .Param _ t :: ps => kpCheck Tg D Ta σ k t && kpfCheck Tg D Ta σ ks ps
  | _, _ => false

theorem kpfCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {ks : List LK} {fields : List Param}, kpfCheck Tg D Ta σ ks fields = true →
      KPf Tg (fun s => D s = true) Ta σ ks fields
  | [], [], _ => trivial
  | k :: ks, .Param _ t :: ps, h => by
    simp only [kpfCheck, Bool.and_eq_true] at h
    exact ⟨kpCheck_sound h.1, kpfCheck_sound h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [kpfCheck] at h

/-- Computable check for `DataKinds`. Checks each `s ∈ ds` (when `D s`) and every constructor of
`Ps` of sort `s`. -/
def dataKindsCheck (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool)
    (Ta : Id → List Ty) (ds : List Id) : Bool :=
  match Ps with
  | .Program _ cs ss _ _ _ =>
    ds.all fun s =>
      if D s then
        match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) =>
          cs.all fun
            | .Constructor c s_c fields =>
              if s_c == s then
                match S.kinds c, S.ctors c with
                | some (sk, tps, ks), some _ =>
                  sk == s && tysEqB tps (erase_all (Ta s)) &&
                    kpfCheck Tg D Ta (bindS tparams (Ta s)) ks fields
                | _, _ => false
              else true
        | _ => false
      else true

theorem dataKindsCheck_sound {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {ds : List Id} (hDs : ∀ s, D s = true → s ∈ ds)
    (h : dataKindsCheck Ps S Tg D Ta ds = true) :
    DataKinds Ps S Tg (fun s => D s = true) Ta := by
  cases Ps with
  | Program fs cs ss is eq ft =>
  intro s hs
  have hmem := hDs s hs
  simp only [dataKindsCheck, List.all_eq_true] at h
  have h1 := h s hmem
  simp only [hs, ↓reduceIte] at h1
  cases hss : lookup_sort ss s with
  | Ok srt =>
    obtain ⟨s3, tparams, inv, eqf⟩ := srt
    rw [hss] at h1
    refine ⟨s3, tparams, inv, eqf, rfl, fun c c1 fields hc => ?_⟩
    obtain ⟨rfl, hcm⟩ := lookup_ctor_mem hc
    have h2 := List.all_eq_true.mp h1 (.Constructor c s fields) hcm
    simp only [beq_self_eq_true, ↓reduceIte] at h2
    cases hk : S.kinds c with
    | none => simp [hk] at h2
    | some val =>
      obtain ⟨sk, tps, ks⟩ := val
      cases hct : S.ctors c with
      | none => simp [hk, hct] at h2
      | some c' =>
        simp only [hk, hct, Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨⟨rfl, htps⟩, hkpf⟩
        rw [tysEqB_eq htps]
        exact ⟨ks, c', rfl, rfl, kpfCheck_sound hkpf⟩
  | Stuck => simp [hss] at h1
  | OutOfFuel => simp [hss] at h1

/-- Computable check for `KindsIn`. Checks every `c ∈ cs` in `S.kinds`. -/
def kindsInCheck (Ps : Program) (S : LSig) (D : Id → Bool) (cs : List Id) : Bool :=
  match Ps with
  | .Program _ p_cs _ _ _ _ =>
    cs.all fun c =>
      match S.kinds c with
      | some _ =>
        match lookup_ctor p_cs c with
        | .Ok (.Constructor _ s0 _) => D s0
        | _ => false
      | none => true

theorem kindsInCheck_sound {Ps : Program} {S : LSig} {D : Id → Bool} {cs : List Id}
    (hCs : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ cs)
    (h : kindsInCheck Ps S D cs = true) :
    KindsIn Ps S (fun s => D s = true) := by
  cases Ps with
  | Program fs p_cs ss is eq ft =>
  intro c s tps ks hk
  have h1 := List.all_eq_true.mp h c (hCs c s tps ks hk)
  simp only [hk] at h1
  cases hc : lookup_ctor p_cs c with
  | Ok ctor =>
    obtain ⟨c1, s0, fields⟩ := ctor
    rw [hc] at h1
    exact ⟨c1, s0, fields, rfl, h1⟩
  | Stuck => simp [hc] at h1
  | OutOfFuel => simp [hc] at h1

/-- Computable check for `KB`. -/
def kbCheck : LK → Ty → Bool
  | k, .RefinementType _ U _ => kbCheck k U
  | .set _, .SetType _ => true
  | .map _ _, .MapType _ _ => true
  | .tuple ks, .TupleType Ts => kbsCheck ks Ts || BaseFrees ks
  | k, _ => BaseFree k
where
  kbsCheck : List LK → List Ty → Bool
    | [], [] => true
    | k :: ks, T :: Ts => kbCheck k T && kbsCheck ks Ts
    | _, _ => false

mutual
theorem kbCheck_sound : ∀ {k : LK} {T : Ty}, kbCheck k T = true → KB k T := by
  intro k T h
  cases T with
  | RefinementType _ U _ => exact .ref (kbCheck_sound h)
  | SetType _ =>
    cases k with
    | set _ => exact .set
    | _ => exact .free h
  | MapType _ _ =>
    cases k with
    | map _ _ => exact .map
    | _ => exact .free h
  | TupleType Ts =>
    cases k with
    | tuple ks =>
      simp only [kbCheck, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .tuple (kbsCheck_sound h)
      · exact .free h
    | _ => exact .free h
  | _ => exact .free h
termination_by _ T => sizeOf T

theorem kbsCheck_sound : ∀ {ks : List LK} {Ts : List Ty}, kbCheck.kbsCheck ks Ts = true → KBs ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [kbCheck.kbsCheck] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [kbCheck.kbsCheck] at h
    | cons T Ts =>
      simp only [kbCheck.kbsCheck, Bool.and_eq_true] at h
      exact .cons (kbCheck_sound h.1) (kbsCheck_sound h.2)
termination_by _ Ts => sizeOf Ts
end

abbrev kbsCheck := kbCheck.kbsCheck

/-- Computable check for `FunTys Tg`. -/
def funTysCheck (Tg : Id → Option Ty) (gs : List Id) : Bool :=
  gs.all fun g => match Tg g with
    | some (.FunctionType _ _) => true
    | some _ => false
    | none => true

theorem funTysCheck_sound {Tg : Id → Option Ty} {gs : List Id}
    (hTg : ∀ g T, Tg g = some T → g ∈ gs) (h : funTysCheck Tg gs = true) :
    FunTys Tg := by
  intro g T hT
  have h1 := List.all_eq_true.mp h g (hTg g T hT)
  rw [hT] at h1
  cases T with
  | FunctionType As B => exact ⟨As, B, rfl⟩
  | _ => simp at h1

/-- Computable check for injectivity of `S.ctors` on constructors in `cs`. -/
def ctorsInjCheck (ctors : Id → Option Id) (cs : List Id) : Bool :=
  cs.all fun c => match ctors c with
    | none => true
    | some c' => cs.all fun d => match ctors d with
      | none => true
      | some d' => if c' == d' then c == d else true

theorem ctorsInjCheck_sound {ctors : Id → Option Id} {cs : List Id}
    (hCs : ∀ c c', ctors c = some c' → c ∈ cs) (h : ctorsInjCheck ctors cs = true) :
    ∀ c d c', ctors c = some c' → ctors d = some c' → c = d := by
  intro c d c' hc hd
  have h1 := List.all_eq_true.mp h c (hCs c c' hc)
  rw [hc] at h1
  have h2 := List.all_eq_true.mp h1 d (hCs d c' hd)
  rw [hd] at h2
  simpa using h2

/-- Computable check for dispatcher kinds: `FKs ks`, `FK k`, and `KT` / `KBs` on `Tg g`. -/
def appsCheck (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (gs : List Id) : Bool :=
  gs.all fun g => match S.apps g with
    | none => true
    | some (ks, k) =>
      FKs ks && FK k && match Tg g with
        | none => true
        | some (.FunctionType As B) => ktCheck Tg D Ta k B && kbsCheck ks As
        | some _ => false

theorem appsCheck_fk {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {gs : List Id} (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gs)
    (h : appsCheck S Tg D Ta gs = true) :
    ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true := by
  intro g ks k hg
  have h1 := List.all_eq_true.mp h g (hGs g ks k hg)
  rw [hg] at h1
  simp only [Bool.and_eq_true] at h1
  exact h1.1

theorem appsCheck_kt {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {gs : List Id} (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gs)
    (h : appsCheck S Tg D Ta gs = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg (fun s => D s = true) Ta k B := by
  intro g ks k hg As B hT
  have h1 := List.all_eq_true.mp h g (hGs g ks k hg)
  rw [hg, hT] at h1
  simp only [Bool.and_eq_true] at h1
  exact ktCheck_sound h1.2.1

theorem appsCheck_kb {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {gs : List Id} (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gs)
    (h : appsCheck S Tg D Ta gs = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) → KBs ks As := by
  intro g ks k hg As B hT
  have h1 := List.all_eq_true.mp h g (hGs g ks k hg)
  rw [hg, hT] at h1
  simp only [Bool.and_eq_true] at h1
  exact kbsCheck_sound h1.2.2

/-- Combined computable dispatcher check discharging every hypothesis of `hApp_classes`. -/
def dispCheck (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool)
    (Ta : Id → List Ty) (ds csK csC gsT gsA : List Id) : Bool :=
  dataKindsCheck Ps S Tg D Ta ds &&
  kindsInCheck Ps S D csK &&
  funTysCheck Tg gsT &&
  ctorsInjCheck S.ctors csC &&
  appsCheck S Tg D Ta gsA

theorem dispCheck_dataKinds {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    (hDs : ∀ s, D s = true → s ∈ ds)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    DataKinds Ps S Tg (fun s => D s = true) Ta := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact dataKindsCheck_sound hDs h.1.1.1.1

theorem dispCheck_kindsIn {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    KindsIn Ps S (fun s => D s = true) := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact kindsInCheck_sound hCsK h.1.1.1.2

theorem dispCheck_funTys {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    FunTys Tg := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact funTysCheck_sound hTg h.1.1.2

theorem dispCheck_ctorsInj {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact ctorsInjCheck_sound hCsC h.1.2

theorem dispCheck_appTyped {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id} {env : Env}
    (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    AppTyped O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact appTyped_dom hO (funTysCheck_sound hTg h.1.1.2) codesAll_classCodes hTW
    (dataKindsCheck_sound hDs h.1.1.1.1) (appsCheck_kt hGs h.2)

theorem dispCheck_appCongr {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id} {env : Env}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    AppCongr O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact appCongr_typed hO hR hTW (funTysCheck_sound hTg h.1.1.2) codesAll_classCodes
    (ctorsInjCheck_sound hCsC h.1.2) (dataKindsCheck_sound hDs h.1.1.1.1)
    (kindsInCheck_sound hCsK h.1.1.1.2) (appsCheck_kt hGs h.2)
    (appsCheck_fk hGs h.2) (appsCheck_kb hGs h.2)

theorem dispCheck_hApp_classes {G : Graph} {O : Oracle} {Ps : Program} {S : LSig}
    {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    {env : Env}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    (hG : DispGraph G O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg))
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (h : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, TypedCd O Ps env Tg g w →
      ∀ j B, classCodes j = some B → B w →
      ∀ vs vs', Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
        (∃ As U, Tg g = some (.FunctionType As U) ∧ O.have_types Ps env vs As = true) →
        VKs S.ctors classCodes ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r →
          Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors classCodes k r r' ∧
            ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' := by
  simp only [dispCheck, Bool.and_eq_true] at h
  exact hApp_classes hO hR hTW hG (funTysCheck_sound hTg h.1.1.2) codesAll_classCodes
    (ctorsInjCheck_sound hCsC h.1.2) (dataKindsCheck_sound hDs h.1.1.1.1)
    (kindsInCheck_sound hCsK h.1.1.1.2) (appsCheck_kt hGs h.2)
    (appsCheck_fk hGs h.2) (appsCheck_kb hGs h.2)

/-! ## Computable checks for plain argument kinds (`KTA`, `KPA`, `DataArgs`) -/

mutual
/-- Computable check for `KTA`. -/
def ktaCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : LK → Ty → Bool
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w'
  | .rm, .RoundingModeType => true
  | .code g, T => match Tg g with
    | some T' => tyEq 100 T' T
    | none => false
  | .data s, .ADTType s' args => s == s' && D s && tysEqB args (Ta s) && Inox.Local.tysGround (Ta s)
  | .tuple ks, .TupleType Ts => ktasCheck Tg D Ta ks Ts
  | _, _ => false

/-- Computable check for `KTAs`. -/
def ktasCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => ktaCheck Tg D Ta k T && ktasCheck Tg D Ta ks Ts
  | _, _ => false
end

mutual
theorem ktaCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {k : LK} {T : Ty}, ktaCheck Tg D Ta k T = true → KTA Tg (fun s => D s = true) Ta k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [ktaCheck, Bool.and_eq_true, beq_iff_eq] at h <;>
    first
    | contradiction
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨rfl, rfl⟩; exact .bv)
    | exact .rm
    | (split at h <;> first | cases h | (rw [← tyEq_eq _ _ _ h]; exact .code ‹_›))
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩; rw [tysEqB_eq hargs]; exact .data hD hg)
    | exact .tuple (ktasCheck_sound h)
termination_by _ T => sizeOf T

theorem ktasCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, ktasCheck Tg D Ta ks Ts = true →
      KTAs Tg (fun s => D s = true) Ta ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [ktasCheck] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [ktasCheck] at h
    | cons T Ts =>
      simp only [ktasCheck, Bool.and_eq_true] at h
      exact .cons (ktaCheck_sound h.1) (ktasCheck_sound h.2)
termination_by _ Ts => sizeOf Ts
end

mutual
/-- Computable check for `KPA` under `noS`. -/
def kpaCheckNoS (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) : LK → Ty → Bool
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w'
  | .rm, .RoundingModeType => true
  | .data s, .ADTType s' args => s == s' && D s && tysEqB args (Ta s) && Inox.Local.tysGround (Ta s)
  | .code g, T => match Tg g with
    | some (.FunctionType As B) =>
      tyEq 100 T (.FunctionType As B) && Inox.Local.tyClosed (.FunctionType As B)
    | _ => false
  | .tuple ks, .TupleType Ts => kpasCheckNoS Tg D Ta ks Ts
  | _, _ => false

/-- Computable check for `KPAs` under `noS`. -/
def kpasCheckNoS (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty) :
    List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => kpaCheckNoS Tg D Ta k T && kpasCheckNoS Tg D Ta ks Ts
  | _, _ => false
end

mutual
theorem kpaCheckNoS_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {k : LK} {T : Ty}, kpaCheckNoS Tg D Ta k T = true →
      KPA Tg (fun s => D s = true) Ta noS k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [kpaCheckNoS, Bool.and_eq_true, beq_iff_eq] at h <;>
    first
    | contradiction
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨rfl, rfl⟩; exact .bv)
    | exact .rm
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩
       exact .data hD (by rw [tsubsts_noS, tysEqB_eq hargs]) hg)
    | (split at h <;> first
       | cases h
       | (simp only [Bool.and_eq_true] at h
          exact .code ‹_› (by rw [tsubst_noS]; exact tyEq_eq _ _ _ h.1) h.2))
    | exact .tuple (kpasCheckNoS_sound h)
termination_by _ T => sizeOf T

theorem kpasCheckNoS_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, kpasCheckNoS Tg D Ta ks Ts = true →
      KPAs Tg (fun s => D s = true) Ta noS ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [kpasCheckNoS] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [kpasCheckNoS] at h
    | cons T Ts =>
      simp only [kpasCheckNoS, Bool.and_eq_true] at h
      exact .cons (kpaCheckNoS_sound h.1) (kpasCheckNoS_sound h.2)
termination_by _ Ts => sizeOf Ts
end

mutual
/-- Computable check for `KPA`. -/
def kpaCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : LK → Ty → Bool
  | k, .TypeParameter x => match σ x with
    | some u => kpaCheckNoS Tg D Ta k u
    | none => false
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .unit, .UnitType => true
  | .char, .CharType => true
  | .real, .RealType => true
  | .bv s w, .BVType s' w' => s == s' && w == w'
  | .rm, .RoundingModeType => true
  | .data s, .ADTType s' args =>
    s == s' && D s && tysEqB (tsubsts σ args) (Ta s) && Inox.Local.tysGround (Ta s)
  | .code g, T => match Tg g with
    | some (.FunctionType As B) =>
      tyEq 100 (tsubst σ T) (.FunctionType As B) && Inox.Local.tyClosed (.FunctionType As B)
    | _ => false
  | .tuple ks, .TupleType Ts => kpasCheck Tg D Ta σ ks Ts
  | _, _ => false

/-- Computable check for `KPAs`. -/
def kpasCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => kpaCheck Tg D Ta σ k T && kpasCheck Tg D Ta σ ks Ts
  | _, _ => false
end

mutual
theorem kpaCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {k : LK} {T : Ty}, kpaCheck Tg D Ta σ k T = true →
      KPA Tg (fun s => D s = true) Ta σ k T := by
  intro k T h
  cases T <;> cases k <;>
    simp only [kpaCheck, Bool.and_eq_true, beq_iff_eq] at h <;>
    first
    | contradiction
    | (split at h <;> first | cases h | exact .tparam ‹_› (kpaCheckNoS_sound h))
    | exact .int
    | exact .bool
    | exact .unit
    | exact .char
    | exact .real
    | (rcases h with ⟨rfl, rfl⟩; exact .bv)
    | exact .rm
    | (rcases h with ⟨⟨⟨rfl, hD⟩, hargs⟩, hg⟩; exact .data hD (tysEqB_eq hargs) hg)
    | (split at h <;> first
       | cases h
       | (simp only [Bool.and_eq_true] at h
          exact .code ‹_› (tyEq_eq _ _ _ h.1) h.2))
    | exact .tuple (kpasCheck_sound h)
termination_by _ T => sizeOf T

theorem kpasCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {ks : List LK} {Ts : List Ty}, kpasCheck Tg D Ta σ ks Ts = true →
      KPAs Tg (fun s => D s = true) Ta σ ks Ts := by
  intro ks Ts h
  cases ks with
  | nil => cases Ts with | nil => exact .nil | cons _ _ => simp [kpasCheck] at h
  | cons k ks =>
    cases Ts with
    | nil => simp [kpasCheck] at h
    | cons T Ts =>
      simp only [kpasCheck, Bool.and_eq_true] at h
      exact .cons (kpaCheck_sound h.1) (kpasCheck_sound h.2)
termination_by _ Ts => sizeOf Ts
end

/-- Computable check for `KPAf`. -/
def kpafCheck (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (σ : Id → Option Ty) : List LK → List Param → Bool
  | [], [] => true
  | k :: ks, .Param _ t :: ps => kpaCheck Tg D Ta σ k t && kpafCheck Tg D Ta σ ks ps
  | _, _ => false

theorem kpafCheck_sound {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {σ : Id → Option Ty} :
    ∀ {ks : List LK} {fields : List Param}, kpafCheck Tg D Ta σ ks fields = true →
      KPAf Tg (fun s => D s = true) Ta σ ks fields
  | [], [], _ => trivial
  | k :: ks, .Param _ t :: ps, h => by
    simp only [kpafCheck, Bool.and_eq_true] at h
    exact ⟨kpaCheck_sound h.1, kpafCheck_sound h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [kpafCheck] at h

/-- Computable check for `DataArgs`. -/
def dataArgsCheck (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool)
    (Ta : Id → List Ty) (csK : List Id) : Bool :=
  match Ps with
  | .Program _ cs ss _ _ _ =>
    csK.all fun c => match S.kinds c with
      | none => true
      | some (s, tps, ks) =>
        if D s then
          tysEqB tps (erase_all (Ta s)) &&
          match lookup_ctor cs c, lookup_sort ss s with
          | .Ok (.Constructor _ sc fields), .Ok (.Sort _ tparams none _) =>
            sc == s && kpafCheck Tg D Ta (bindS tparams (Ta s)) ks fields
          | _, _ => false
        else true

theorem dataArgsCheck_sound {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool}
    {Ta : Id → List Ty} {csK : List Id}
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (h : dataArgsCheck Ps S Tg D Ta csK = true) :
    DataArgs Ps S Tg (fun s => D s = true) Ta := by
  cases Ps with
  | Program fs cs ss is eq ft =>
  intro s hs c tps ks hk
  have h1 := List.all_eq_true.mp h c (hCsK c s tps ks hk)
  simp only [hk, hs, ↓reduceIte, Bool.and_eq_true] at h1
  refine ⟨tysEqB_eq h1.1, ?_⟩
  cases hc : lookup_ctor cs c with
  | Ok ctor =>
    obtain ⟨c1, sc, fields⟩ := ctor
    cases hss : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨s3, tparams, inv, eqf⟩ := srt
      cases inv with
      | none =>
        simp only [hc, hss, Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1.2 with ⟨rfl, hkpf⟩
        exact ⟨c1, fields, s3, tparams, eqf, rfl, rfl, kpafCheck_sound hkpf⟩
      | some _ => simp [hc, hss] at h1
    | Stuck => simp [hc, hss] at h1
    | OutOfFuel => simp [hc, hss] at h1
  | Stuck => simp [hc] at h1
  | OutOfFuel => simp [hc] at h1

/-- Computable check that every dispatcher `g ∈ gs` in `S.apps` has a function type in `Tg` whose
parameters match `KTAs`. -/
def appsPlainCheck (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool) (Ta : Id → List Ty)
    (gs : List Id) : Bool :=
  gs.all fun g => match S.apps g with
    | none => true
    | some (ks, _) => match Tg g with
      | some (.FunctionType As _) => ktasCheck Tg D Ta ks As
      | _ => false

theorem appsPlainCheck_sound {S : LSig} {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty}
    {gs : List Id} (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gs)
    (h : appsPlainCheck S Tg D Ta gs = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∃ As B, Tg g = some (.FunctionType As B) ∧
      KTAs Tg (fun s => D s = true) Ta ks As := by
  intro g ks k hg
  have h1 := List.all_eq_true.mp h g (hGs g ks k hg)
  rw [hg] at h1
  cases hT : Tg g with
  | none => simp [hT] at h1
  | some T =>
    cases T with
    | FunctionType As B =>
      simp only [hT] at h1
      exact ⟨As, B, rfl, ktasCheck_sound h1⟩
    | _ => simp [hT] at h1

/-- Extended computable check combining `dispCheck` with `dataArgsCheck` and `appsPlainCheck`,
discharging `hApp` of `lowers_eval` without an external `typedDom` assumption. -/
def dispPlainCheck (Ps : Program) (S : LSig) (Tg : Id → Option Ty) (D : Id → Bool)
    (Ta : Id → List Ty) (ds csK csC gsT gsA : List Id) : Bool :=
  dispCheck Ps S Tg D Ta ds csK csC gsT gsA &&
  dataArgsCheck Ps S Tg D Ta csK &&
  appsPlainCheck S Tg D Ta gsA

theorem dispPlainCheck_hApp {G : Graph} {O : Oracle} {Ps : Program} {S : LSig}
    {Tg : Id → Option Ty} {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA : List Id}
    {env : Env}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    (hG : DispGraph G O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg))
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (h : dispPlainCheck Ps S Tg D Ta ds csK csC gsT gsA = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, TypedCd O Ps env Tg g w →
      ∀ j B, classCodes j = some B → B w →
      ∀ vs vs', Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
        VKs S.ctors classCodes ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r →
          Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors classCodes k r r' ∧
            ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' := by
  simp only [dispPlainCheck, Bool.and_eq_true] at h
  have hDA := dataArgsCheck_sound hCsK h.1.2
  have hPlain := appsPlainCheck_sound hGs h.2
  intro g ks k hg w hw j B hj hB vs vs' hvs hvk fuel r hr
  obtain ⟨As, U, hT, hktas⟩ := hPlain g ks k hg
  exact dispCheck_hApp_classes hO hR hTW hG hDs hCsK hCsC hTg hGs h.1.1 g ks k hg w hw j B hj hB
    vs vs' hvs ⟨As, U, hT, hO.det (have_typed hO hDA hktas hvs)⟩ hvk fuel r hr

end Checks

/-! ## Lambda codes and the combined intended graph -/

section GraphBridge

/-- Whether a type contains no dependent or refinement subterms (hence has no free term
variables). -/
def noDepTy : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts | .ADTType _ ts => noDepTys ts
  | .SetType u | .BagType u => noDepTy u
  | .MapType u w => noDepTy u && noDepTy w
  | .FunctionType ts u => noDepTys ts && noDepTy u
  | _ => true
where
  noDepTys : List Ty → Bool
    | [] => true
    | t :: ts => noDepTy t && noDepTys ts

mutual
theorem occurs_free_noDepTy : ∀ {T : Ty} (z : Id), noDepTy T = true → occurs_free_type z T = false
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .PropType, _, _ => by
    simp [occurs_free_type]
  | .TupleType ts, z, h => by
    simp only [noDepTy] at h
    simpa [occurs_free_type] using occurs_free_noDepTys z h
  | .ADTType _ ts, z, h => by
    simp only [noDepTy] at h
    simpa [occurs_free_type] using occurs_free_noDepTys z h
  | .SetType u, z, h => by
    simp only [noDepTy] at h
    simpa [occurs_free_type] using occurs_free_noDepTy z h
  | .BagType u, z, h => by
    simp only [noDepTy] at h
    simpa [occurs_free_type] using occurs_free_noDepTy z h
  | .MapType u w, z, h => by
    simp only [noDepTy, Bool.and_eq_true] at h
    simp [occurs_free_type, occurs_free_noDepTy z h.1, occurs_free_noDepTy z h.2]
  | .FunctionType ts u, z, h => by
    simp only [noDepTy, Bool.and_eq_true] at h
    simp [occurs_free_type, occurs_free_noDepTys z h.1, occurs_free_noDepTy z h.2]
  | .RefinementType _ _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [noDepTy] at h

theorem occurs_free_noDepTys : ∀ {ts : List Ty} (z : Id), noDepTy.noDepTys ts = true →
    occurs_free_types z ts = false
  | [], _, _ => by simp [occurs_free_types]
  | t :: ts, z, h => by
    simp only [noDepTy.noDepTys, Bool.and_eq_true] at h
    simp [occurs_free_types, occurs_free_noDepTy z h.1, occurs_free_noDepTys z h.2]
end

theorem occurs_free_params_noDep : ∀ {ps : List Param} (z : Id),
    (param_types ps).all noDepTy = true → occurs_free_params z ps = false
  | [], _, _ => by simp [occurs_free_params]
  | .Param _ T :: ps, z, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    simp [occurs_free_params, occurs_free_noDepTy z h.1, occurs_free_params_noDep z h.2]

theorem free_lam_noDep_scoped {ps : List Param} {b : Expr} {X : List Id} {z : Id}
    (hp : (param_types ps).all noDepTy = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ X) b = true)
    (hz : occurs_free z (.Lambda ps b) = true) : z ∈ X := by
  simp only [occurs_free, occurs_free_params_noDep z hp, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true'] at hz
  have hm := Inox.Scoped.free_of_inScope hsc hz.2
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd (Inox.Canon.mem_id_iff.mpr hm) (by simp [hz.1])
  · exact hm

/-- The closures of a lambda constant `c` of `S.lamsC` at arguments `vs`, relating captured
variables through `LamArgV`. -/
def lamCE (S : LSig) (C : Codes) (Cd : Id → Value → Prop) (c : Id) (ps : List Param) (b : Expr) :
    List Value → Value → Prop :=
  fun vs w => ∃ env, w = .ClosureV ps b env ∧ env_types env = [] ∧
    capture env (.Lambda ps b) = env ∧
    List.Forall₂ (fun p v => ∃ u, lookup_var (env_vars env) p.1 = .Ok u ∧
      LamArgV S C Cd c p.1 u v) (S.lamArgs c) vs

/-- Computable check for `S.lamsC` constants: disjoint from `S.apps`, distinct argument names,
free variables scoped in `param_ids ps ++ (S.lamArgs c).map Prod.fst`, and every `lamFn` dispatcher
present in `Tg`. -/
def lamsCCheck (S : LSig) (Tg : Id → Option Ty) (csL : List Id) : Bool :=
  csL.all fun c => match S.lamsC c with
    | none => true
    | some (ps, b, _) =>
      (S.apps c).isNone &&
      nodupB ((S.lamArgs c).map Prod.fst) &&
      (param_types ps).all noDepTy &&
      Inox.Scoped.inScope (param_ids ps ++ (S.lamArgs c).map Prod.fst) b &&
      (S.lamArgs c).all fun p => match S.lamFn c p.1 with
        | some g => (Tg g).isSome
        | none => true

theorem lookup_zipBind_mem :
    ∀ {as : List (Id × Id)} {us : List Value} {vars : List Binding},
      (as.map Prod.fst).Nodup →
      List.Forall₂ (fun p u => lookup_var vars p.1 = .Ok u) as us →
      ∀ z ∈ as.map Prod.fst,
        lookup_var (Inox.Classes.zipBind (as.map Prod.fst) us) z = lookup_var vars z
  | [], [], _, _, .nil, z, hz => by simp at hz
  | p :: as, u :: us, vars, hnd, .cons h1 hr, z, hz => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Inox.Classes.zipBind, List.map_cons, List.zip_cons_cons, lookup_var]
    by_cases hzp : z = p.1
    · subst hzp
      simp only [↓reduceDIte]
      exact h1.symm
    · simp only [hzp, ↓reduceDIte]
      have hz' : z ∈ as.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hz
        exact hz.resolve_left hzp
      exact lookup_zipBind_mem hnd.2 hr z hz'

theorem lamArgV_same {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {env0 : Env}
    (hO : O.Sound) (hF : FunTys Tg) {c x : Id} {u1 u2 v : Value}
    (h1 : LamArgV S classCodes (TypedCd O Ps env0 Tg) c x u1 v)
    (h2 : LamArgV S classCodes (TypedCd O Ps env0 Tg) c x u2 v) :
    Same u1 u2 := by
  rcases h1 with ⟨hn1, _, rfl⟩ | ⟨g1, hg1, hcd1, hvr1⟩
  · rcases h2 with ⟨_, _, rfl⟩ | ⟨g2, hg2, _, _⟩
    · exact Same.refl _
    · rw [hn1] at hg2; cases hg2
  · rcases h2 with ⟨hn2, _, _⟩ | ⟨g2, hg2, hcd2, hvr2⟩
    · rw [hg1] at hn2; cases hn2
    · obtain ⟨T1, hT1, ht1⟩ := hcd1
      obtain ⟨As1, B1, rfl⟩ := hF g1 T1 hT1
      obtain ⟨ps1, b1, e1, hu1⟩ := typed_fn_closure hO ht1
      obtain ⟨T2, hT2, ht2⟩ := hcd2
      obtain ⟨As2, B2, rfl⟩ := hF g2 T2 hT2
      obtain ⟨ps2, b2, e2, hu2⟩ := typed_fn_closure hO ht2
      rw [hu1] at hvr1 ⊢
      rw [hu2] at hvr2 ⊢
      cases hvr1 with
      | prim hp => simp [Inox.Encoded.IsPrim] at hp
      | code hj1 hB1 =>
        cases hvr2 with
        | code hj2 hB2 =>
          rw [hj1] at hj2
          cases hj2
          exact (classCoded_classCodes _ _ hj1 (.ClosureV ps1 b1 e1) (.ClosureV ps2 b2 e2) hB1).mp hB2

theorem lamArgV_extract {S : LSig} {C : Codes} {Cd : Id → Value → Prop} {c : Id}
    {vars1 vars2 : List Binding} :
    ∀ {as : List (Id × Id)} {vs : List Value},
      List.Forall₂ (fun p v => ∃ u, lookup_var vars1 p.1 = .Ok u ∧ LamArgV S C Cd c p.1 u v) as vs →
      List.Forall₂ (fun p v => ∃ u, lookup_var vars2 p.1 = .Ok u ∧ LamArgV S C Cd c p.1 u v) as vs →
      ∃ us1 us2,
        List.Forall₂ (fun p u => lookup_var vars1 p.1 = .Ok u) as us1 ∧
        List.Forall₂ (fun p u => lookup_var vars2 p.1 = .Ok u) as us2 ∧
        List.Forall₂ (fun u1 u2 => ∃ x v, LamArgV S C Cd c x u1 v ∧ LamArgV S C Cd c x u2 v) us1 us2
  | [], [], .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | p :: as, v :: vs, .cons ⟨u1, hu1, hl1⟩ r1, .cons ⟨u2, hu2, hl2⟩ r2 => by
    obtain ⟨us1, us2, ha1, ha2, hs⟩ := lamArgV_extract r1 r2
    exact ⟨u1 :: us1, u2 :: us2, .cons hu1 ha1, .cons hu2 ha2, .cons ⟨p.1, v, hl1, hl2⟩ hs⟩

/-- Two closures satisfying `lamCE` for the same arguments are in the same class, hence
`LamCongr classCodes (lamCE ...)`. -/
theorem lamCongr_lamCE {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {env0 : Env}
    (hO : O.Sound) (hF : FunTys Tg) {c : Id} {ps : List Param} {b : Expr}
    (hnd : ((S.lamArgs c).map Prod.fst).Nodup)
    (hfr : ∀ z, occurs_free z (.Lambda ps b) = true → z ∈ (S.lamArgs c).map Prod.fst) :
    LamCongr classCodes (lamCE S classCodes (TypedCd O Ps env0 Tg) c ps b) := by
  intro vs w w' j B hw hw' hj hB
  obtain ⟨⟨tys1, vars1⟩, rfl, ht1, hc1, hws1⟩ := hw
  obtain ⟨⟨tys2, vars2⟩, rfl, ht2, hc2, hws2⟩ := hw'
  simp only [env_types] at ht1 ht2
  subst ht1 ht2
  obtain ⟨us1, us2, hu1, hu2, hrel⟩ := lamArgV_extract hws1 hws2
  have hsame : List.Forall₂ Same us1 us2 :=
    hrel.imp fun _ _ ⟨_, _, hl1, hl2⟩ => lamArgV_same hO hF hl1 hl2
  have hc1' : vars1 = sort_bindings (trim_vars (.Lambda ps b) []
      (Inox.Classes.zipBind ((S.lamArgs c).map Prod.fst) us1)) := by
    have hs := Inox.Canon.sort_trim_eq (e := .Lambda ps b) (v1 := vars1)
      (v2 := Inox.Classes.zipBind ((S.lamArgs c).map Prod.fst) us1) fun z hz =>
      (lookup_zipBind_mem hnd hu1 z (hfr z hz)).symm
    simp only [capture, Env.Env.injEq] at hc1
    exact hc1.2.symm.trans hs
  have hc2' : vars2 = sort_bindings (trim_vars (.Lambda ps b) []
      (Inox.Classes.zipBind ((S.lamArgs c).map Prod.fst) us2)) := by
    have hs := Inox.Canon.sort_trim_eq (e := .Lambda ps b) (v1 := vars2)
      (v2 := Inox.Classes.zipBind ((S.lamArgs c).map Prod.fst) us2) fun z hz =>
      (lookup_zipBind_mem hnd hu2 z (hfr z hz)).symm
    simp only [capture, Env.Env.injEq] at hc2
    exact hc2.2.symm.trans hs
  have hSw : Same (.ClosureV ps b (.Env [] vars1)) (.ClosureV ps b (.Env [] vars2)) := by
    rw [hc1', hc2']
    exact Inox.Classes.same_closure_zip ps b [] ((S.lamArgs c).map Prod.fst) [] hsame
  exact (classCoded_classCodes j B hj (.ClosureV ps b (.Env [] vars2))
    (.ClosureV ps b (.Env [] vars1)) hB).mpr hSw.symm

theorem lamClass_lamCE {S : LSig} {Cd : Id → Value → Prop} {c : Id} {ps : List Param} {b : Expr} :
    LamClass classCodes (lamCE S classCodes Cd c ps b) := by
  intro vs w ⟨env, hw, _⟩
  subst hw
  exact codesAll_classCodes ps b env

theorem lamG_lamCE {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty} {env0 : Env}
    (hO : O.Sound) (hF : FunTys Tg) {c : Id} {ps : List Param} {b : Expr}
    (hnd : ((S.lamArgs c).map Prod.fst).Nodup)
    (hfr : ∀ z, occurs_free z (.Lambda ps b) = true → z ∈ (S.lamArgs c).map Prod.fst)
    {vs : List Value} {w : Value}
    (hw : lamCE S classCodes (TypedCd O Ps env0 Tg) c ps b vs w) :
    ∃ j B, classCodes j = some B ∧ B w ∧
      lamG classCodes (lamCE S classCodes (TypedCd O Ps env0 Tg) c ps b) vs = .Ok (.IntV j) :=
  lamG_code (lamCongr_lamCE hO hF hnd hfr) lamClass_lamCE hw

/-- The combined intended graph: dispatchers (`S.apps`) map to `dispG`, coded lambda constants
(`S.lamsC` with `S.apps = none`) map to `lamG`, and all other symbols fall back to `baseG`. -/
noncomputable def intendedGraph (O : Oracle) (Ps : Program) (S : LSig) (Tg : Id → Option Ty)
    (env : Env) (baseG : Graph) : Graph :=
  fun x => match S.apps x with
  | some (ks, k) => some (dispG O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg) x ks k)
  | none => match S.lamsC x with
    | some (ps, b, _) =>
      some (lamG classCodes (lamCE S classCodes (TypedCd O Ps env Tg) x ps b))
    | none => baseG x

theorem dispGraph_intendedGraph (O : Oracle) (Ps : Program) (S : LSig) (Tg : Id → Option Ty)
    (env : Env) (baseG : Graph) :
    DispGraph (intendedGraph O Ps S Tg env baseG) O Ps S classCodes (TypedCd O Ps env Tg)
      (typedDom O Ps env Tg) := by
  intro g ks k hg
  simp [intendedGraph, hg]

theorem intendedGraph_lamC {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {env : Env} {baseG : Graph} {c : Id} {ps : List Param} {b : Expr} {h : Id}
    (hl : S.lamsC c = some (ps, b, h)) (ha : S.apps c = none) :
    intendedGraph O Ps S Tg env baseG c =
      some (lamG classCodes (lamCE S classCodes (TypedCd O Ps env Tg) c ps b)) := by
  simp [intendedGraph, ha, hl]

theorem intendedGraph_eq_none {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {env : Env} {baseG : Graph} {g : Id} (ha : S.apps g = none) (hl : S.lamsC g = none)
    (hb : baseG g = none) :
    intendedGraph O Ps S Tg env baseG g = none := by
  simp [intendedGraph, ha, hl, hb]

theorem intendedGraph_other {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {env : Env} {baseG : Graph} {g : Id} (ha : S.apps g = none) (hl : S.lamsC g = none) :
    intendedGraph O Ps S Tg env baseG g = baseG g := by
  simp [intendedGraph, ha, hl]

theorem intendedGraph_none {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {env : Env} {baseG : Graph}
    (h : ∀ f g ks k, S.funs f = some (g, ks, k) →
      S.apps g = none ∧ S.lamsC g = none ∧ baseG g = none) :
    ∀ f g ks k, S.funs f = some (g, ks, k) → intendedGraph O Ps S Tg env baseG g = none := by
  intro f g ks k hf
  obtain ⟨ha, hl, hb⟩ := h f g ks k hf
  exact intendedGraph_eq_none ha hl hb

theorem intended_hLamC {O : Oracle} {Ps : Program} {S : LSig} {Tg : Id → Option Ty}
    {env0 : Env} {baseG : Graph} {csL : List Id}
    (hO : O.Sound) (hF : FunTys Tg)
    (hCsL : ∀ c ps b h, S.lamsC c = some (ps, b, h) → c ∈ csL)
    (hlc : lamsCCheck S Tg csL = true)
    (hLamTy : ∀ c ps b h env, S.lamsC c = some (ps, b, h) → env_types env = [] →
      capture env (.Lambda ps b) = env →
      (∀ p ∈ S.lamArgs c, ∃ w v, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v) →
      TypedCd O Ps env0 Tg h (.ClosureV ps b env)) :
    ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v) (S.lamArgs c) vs →
      List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w →
          LamCT DCodes.all S c p.1 w v) (S.lamArgs c) vs →
      Has S.kinds (TypedCd O Ps env0 Tg) (.code h) (.ClosureV ps b env) ∧ ∃ j B,
        classCodes j = some B ∧ B (.ClosureV ps b env) ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc vs = .Ok (.IntV j) := by
  intro c ps b h hl env hty hcap vs hvs _
  have hc := List.all_eq_true.mp hlc c (hCsL c ps b h hl)
  simp only [hl, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  rcases hc with ⟨⟨⟨⟨ha, hnd⟩, hnp⟩, hsc⟩, _⟩
  have hmem : ∀ {as : List (Id × Id)} {ws : List Value},
      List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v) as ws →
      ∀ p ∈ as, ∃ w v, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v := by
    intro as ws hrs
    induction hrs with
    | nil => intro p hp; cases hp
    | cons hx _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨w, h1, h2⟩ := hx; exact ⟨w, _, h1, h2⟩
      · exact ih p hp
  have hTyped : TypedCd O Ps env0 Tg h (.ClosureV ps b env) :=
    hLamTy c ps b h env hl hty hcap (hmem hvs)
  have hw : lamCE S classCodes (TypedCd O Ps env0 Tg) c ps b vs (.ClosureV ps b env) :=
    ⟨env, rfl, hty, hcap, hvs⟩
  obtain ⟨j, B, hj, hB, hlg⟩ := lamG_lamCE hO hF (nodupB_spec hnd)
    (fun z hz => free_lam_noDep_scoped hnp hsc hz) hw
  exact ⟨.code hTyped, j, B, hj, hB, _, intendedGraph_lamC hl ha, hlg⟩

end GraphBridge

/-! ## Top-level composition: `lower` + `lowers_eval` + `hApp_classes` under `intendedGraph` -/

section TopLevel

/-- Top-level soundness theorem composing `lower_lowers`, `lowers_eval`, and `hApp_classes` under
`intendedGraph`, for general dispatchers with an explicit domain typing hypothesis `hDom`. -/
theorem lower_eval_intended_dom {O : Oracle} {Ps P : Program} {S : LSig} {Tg : Id → Option Ty}
    {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA csL : List Id}
    {env0 : Env} {baseG : Graph}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (hCsL : ∀ c ps b h, S.lamsC c = some (ps, b, h) → c ∈ csL)
    (hDisp : dispCheck Ps S Tg D Ta ds csK csC gsT gsA = true)
    (hLamsC : lamsCCheck S Tg csL = true)
    (hDom : ∀ g ks k, S.apps g = some (ks, k) → ∀ vs,
      Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) → typedDom O Ps env0 Tg g vs)
    (hLamTy : ∀ c ps b h env, S.lamsC c = some (ps, b, h) → env_types env = [] →
      capture env (.Lambda ps b) = env →
      (∀ p ∈ S.lamArgs c, ∃ w v, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v) →
      TypedCd O Ps env0 Tg h (.ClosureV ps b env))
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) →
      S.apps g = none ∧ S.lamsC g = none ∧ baseG g = none)
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, TypedCd O Ps env0 Tg g w ∧ classCodes j = some B ∧ B w ∧
        fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, intendedGraph O Ps S Tg env0 baseG t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, TypedCd O Ps env0 Tg g w ∧ classCodes j = some B ∧ B w ∧
        fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (TypedCd O Ps env0 Tg) k v ∧ ∃ gg, intendedGraph O Ps S Tg env0 baseG g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall (intendedGraph O Ps S Tg env0 baseG) O P fuel p.2 [] [] [] = .Ok w ∧
          lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i)
        (S.lamArgs c) vs →
      Has S.kinds (TypedCd O Ps env0 Tg) (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps',
        classCodes j = some B ∧ B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧
        (param_ids ps').length = n ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, (intendedGraph O Ps S Tg env0 baseG) t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk (intendedGraph O Ps S Tg env0 baseG) O P S)
    (hBase : S.urefs ≠ [] → BaseSound (intendedGraph O Ps S Tg env0 baseG) O Ps P classCodes
      (TypedCd O Ps env0 Tg) S)
    (hNT : NoTP S Ps)
    (hS0 : S.tenv = [])
    {lc : List Param → Expr → Option Id} (n : Nat) {m : Nat} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (hl : lower S lc n Γ e = some (e', k))
    (B : Int) (env env' : Env)
    (hE : EnvOk (intendedGraph O Ps S Tg env0 baseG) O P S.ctors classCodes S.kinds
      (TypedCd O Ps env0 Tg) B Γ env env')
    (hTy : LamTy S env) (fuel : Int) (hf : fuel ≤ m) (v : Value)
    (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds (TypedCd O Ps env0 Tg) k v ∧ ∃ v' : Value, VK S.ctors classCodes k v v' ∧
      ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' →
          feval (intendedGraph O Ps S Tg env0 baseG) O P fuel' env' e' = .Ok v' := by
  have hS : S.at [] = S := by cases S; simp only [LSig.at] at hS0 ⊢; rw [hS0]
  have hLow : Lowers (S.at []) Γ e e' k := by rw [hS]; exact lower_lowers n hl
  have hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, TypedCd O Ps env0 Tg g w →
      ∀ j B, classCodes j = some B → B w →
      ∀ vs vs', Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) →
        VKs S.ctors classCodes ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r →
          Has S.kinds (TypedCd O Ps env0 Tg) k r ∧ ∃ r', VK S.ctors classCodes k r r' ∧
            ∃ gg, intendedGraph O Ps S Tg env0 baseG g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
    fun g ks k hg w hw j B hj hB vs vs' hvs =>
      dispCheck_hApp_classes hO hR hTW (dispGraph_intendedGraph O Ps S Tg env0 baseG)
        hDs hCsK hCsC hTg hGs hDisp g ks k hg w hw j B hj hB vs vs' hvs (hDom g ks k hg vs hvs)
  have hFunTys := dispCheck_funTys hTg hDisp
  have hLC := intended_hLamC (baseG := baseG) hO hFunTys hCsL hLamsC hLamTy
  have hNone := intendedGraph_none (O := O) (Ps := Ps) (S := S) (Tg := Tg) (env := env0) hG
  exact lowers_eval (CT := DCodes.all) (C := classCodes) hO hTW hF hC hNone hApp hUn hUnT hGF hLam hLC hInl hRef hMerge hBase hNT (fun h => nomatch h) m hLow
    B env env' hE ⟨tyOk_nil _ _, hTy⟩ fuel hf v hv

/-- Top-level soundness theorem composing `lower_lowers`, `lowers_eval`, and `hApp_classes` under
`intendedGraph` when `dispPlainCheck` verifies plain argument kinds (`KTA`/`DataArgs`). -/
theorem lower_eval_intended {O : Oracle} {Ps P : Program} {S : LSig} {Tg : Id → Option Ty}
    {D : Id → Bool} {Ta : Id → List Ty} {ds csK csC gsT gsA csL : List Id}
    {env0 : Env} {baseG : Graph}
    (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hDs : ∀ s, D s = true → s ∈ ds)
    (hCsK : ∀ c s tps ks, S.kinds c = some (s, tps, ks) → c ∈ csK)
    (hCsC : ∀ c c', S.ctors c = some c' → c ∈ csC)
    (hTg : ∀ g T, Tg g = some T → g ∈ gsT)
    (hGs : ∀ g ks k, S.apps g = some (ks, k) → g ∈ gsA)
    (hCsL : ∀ c ps b h, S.lamsC c = some (ps, b, h) → c ∈ csL)
    (hDisp : dispPlainCheck Ps S Tg D Ta ds csK csC gsT gsA = true)
    (hLamsC : lamsCCheck S Tg csL = true)
    (hLamTy : ∀ c ps b h env, S.lamsC c = some (ps, b, h) → env_types env = [] →
      capture env (.Lambda ps b) = env →
      (∀ p ∈ S.lamArgs c, ∃ w v, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S classCodes (TypedCd O Ps env0 Tg) c p.1 w v) →
      TypedCd O Ps env0 Tg h (.ClosureV ps b env))
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) →
      S.apps g = none ∧ S.lamsC g = none ∧ baseG g = none)
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, TypedCd O Ps env0 Tg g w ∧ classCodes j = some B ∧ B w ∧
        fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, intendedGraph O Ps S Tg env0 baseG t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, TypedCd O Ps env0 Tg g w ∧ classCodes j = some B ∧ B w ∧
        fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (TypedCd O Ps env0 Tg) k v ∧ ∃ gg, intendedGraph O Ps S Tg env0 baseG g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall (intendedGraph O Ps S Tg env0 baseG) O P fuel p.2 [] [] [] = .Ok w ∧
          lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i)
        (S.lamArgs c) vs →
      Has S.kinds (TypedCd O Ps env0 Tg) (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps',
        classCodes j = some B ∧ B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧
        (param_ids ps').length = n ∧
        ∃ gc, intendedGraph O Ps S Tg env0 baseG c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds (TypedCd O Ps env0 Tg) (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, (intendedGraph O Ps S Tg env0 baseG) t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk (intendedGraph O Ps S Tg env0 baseG) O P S)
    (hBase : S.urefs ≠ [] → BaseSound (intendedGraph O Ps S Tg env0 baseG) O Ps P classCodes
      (TypedCd O Ps env0 Tg) S)
    (hNT : NoTP S Ps)
    (hS0 : S.tenv = [])
    {lc : List Param → Expr → Option Id} (n : Nat) {m : Nat} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (hl : lower S lc n Γ e = some (e', k))
    (B : Int) (env env' : Env)
    (hE : EnvOk (intendedGraph O Ps S Tg env0 baseG) O P S.ctors classCodes S.kinds
      (TypedCd O Ps env0 Tg) B Γ env env')
    (hTy : LamTy S env) (fuel : Int) (hf : fuel ≤ m) (v : Value)
    (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds (TypedCd O Ps env0 Tg) k v ∧ ∃ v' : Value, VK S.ctors classCodes k v v' ∧
      ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
        ∀ fuel' : Int, max fuel B' ≤ fuel' →
          feval (intendedGraph O Ps S Tg env0 baseG) O P fuel' env' e' = .Ok v' := by
  simp only [dispPlainCheck, Bool.and_eq_true] at hDisp
  refine lower_eval_intended_dom hO hR hTW hF hC hDs hCsK hCsC hTg hGs hCsL hDisp.1.1 hLamsC
    (fun g ks k hg vs hvs => ?_) hLamTy hG hUn hUnT hGF hLam hInl hRef hMerge hBase hNT hS0 n hl B env env'
    hE hTy fuel hf v hv
  obtain ⟨As, U, hT, hktas⟩ := appsPlainCheck_sound hGs hDisp.2 g ks k hg
  exact ⟨As, U, hT, hO.det (have_typed hO (dataArgsCheck_sound hCsK hDisp.1.2) hktas hvs)⟩

end TopLevel

end Inox.Lowered
