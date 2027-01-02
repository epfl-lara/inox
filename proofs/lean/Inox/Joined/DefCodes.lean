/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ClassLower
public import Inox.Joined.DfltFns
public import Inox.Joined.Down
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypedClosures
public import Inox.DeclaredErase
public import Inox.LocalTyping
public import Inox.Joined.LamsPure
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
# The function values that integers stand for

The query quantifies over the integers where the input quantifies over function values, but not
every integer is the code of a function value of a type. An integer that is the code of none stands
for a default function value of the type (`dfltV`), whose body is a literal, so that every integer
stands for a function value of the type (`codeOf_total`), and for those of one class only
(`codeOf_csame`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge Inox.Classes

theorem param_types_dflt (Ts : List Ty) : param_types (Ts.map (.Param "$x")) = Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_types, ih]

/-- The body of a default function value is of the type of its result. -/
theorem dfltB_tc {cs : List Constructor} {ss : List ADTSort} {Ts : List Ty} {U : Ty} {b : Expr}
    (h : dfltB cs ss Ts U = some b) :
    tcE cs ss [] [] ((param_ids (Ts.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x"))).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++
        dfltCtx (tyPars (erase U))) b = some (erase U) := by
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  split at h
  · next T hT =>
    simp only [Bool.and_eq_true] at h
    rw [hT, ebeq_sound h.1]
  · cases h

/-- The semantics admits the closures of a default function value. -/
theorem dfltB_pure {cs : List Constructor} {ss : List ADTSort} {Ts : List Ty} {U : Ty} {b : Expr}
    (h : dfltB cs ss Ts U = some b) :
    lamsPure cs ss [] [] (dfltCtx (tyPars (erase U))) (.Lambda (Ts.map (.Param "$x")) b) = true := by
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.2
  · cases h

/-- A body that isn't evaluated keeps `lamsPure`. -/
theorem lamsPure_assume {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} (h : lamsPure cs ss [] [] Γ (.Lambda ps b) = true) :
    lamsPure cs ss [] [] Γ (.Lambda ps (.Assume (.BooleanLiteral false) b)) = true := by
  have hf : ∀ x, occurs_free x (.Assume (.BooleanLiteral false) b) = occurs_free x b := fun x => by
    simp [occurs_free]
  have hr : ∀ ps, reads_declared ss ps (.Assume (.BooleanLiteral false) b) = reads_declared ss ps b := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp only [reads_declared, hf, ih]
  simp only [lamsPure, partsOk, pureParts, occurs_free, pure_expr, hr, Bool.false_or, Bool.true_and,
    List.isEmpty_nil, Bool.true_or, Bool.and_true] at h ⊢
  exact h

theorem ibVarTy_dfltCtx {x : Id} {T : Ty} : ∀ {L : List Id}, ibVarTy (dfltCtx L) x = some T →
    ∃ a, T = .TypeParameter a ∧ lookup_var (dfltVars L) x = .Ok (.GenericV a 0)
  | [], h => by simp [dfltCtx, ibVarTy] at h
  | a :: L, h => by
    simp only [dfltCtx, List.map_cons, ibVarTy] at h
    simp only [dfltVars, List.map_cons, lookup_var]
    split at h
    · next hx => cases h; exact ⟨a, rfl, by simp [hx]⟩
    · next hx => simp only [hx, dite_false]; exact ibVarTy_dfltCtx h

theorem lookup_dfltVars {x : Id} {v : Value} : ∀ {L : List Id}, lookup_var (dfltVars L) x = .Ok v →
    (ibVarTy (dfltCtx L) x).isSome = true
  | [], h => by simp [dfltVars, lookup_var] at h
  | a :: L, h => by
    simp only [dfltVars, List.map_cons, lookup_var] at h
    simp only [dfltCtx, List.map_cons, ibVarTy]
    split at h
    · next hx => simp [hx]
    · next hx => simp only [hx, ite_false]; exact lookup_dfltVars h

/-- A closure whose body is an error: of no type, and without a value. -/
def errV : Value := .ClosureV [] .Error (.Env [] [])

/-- A function value of a type of functions that has a default one, whose applications get stuck, and
one of no type (`errV`) at the other types. -/
def stuckV (cs : List Constructor) (ss : List ADTSort) : Ty → Value
  | .FunctionType Ts U => match dfltB cs ss Ts U with
    | some b => .ClosureV (Ts.map (.Param "$x")) (.Assume (.BooleanLiteral false) b)
        (.Env [] (dfltVars (tyPars (erase U))))
    | none => errV
  | _ => errV

theorem stuckV_none {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : dfltV cs ss T = none) :
    stuckV cs ss T = errV := by
  cases T <;> simp only [dfltV, Option.map_eq_none_iff] at h <;> simp only [stuckV]
  rw [h]

variable {O : Oracle} {P : Program} [ByResults] {cd : Ty → Value → Int}

theorem errV_apply (n : Int) (xs : List Value) (r : Value) : apply O P true n errV xs ≠ .Ok r := by
  intro h
  unfold errV at h
  rw [apply] at h
  split at h
  · cases h
  · split at h
    · simp [eval] at h
    · cases h
    · cases h

/-- No application of `stuckV` has a value. -/
theorem stuckV_apply (T : Ty) (n : Int) (xs : List Value) (r : Value) :
    apply O P true n (stuckV (pCs P) (pSs P) T) xs ≠ .Ok r := by
  intro h
  unfold stuckV at h
  split at h
  · split at h
    · rw [apply] at h
      split at h
      · cases h
      · split at h
        · simp [eval, eval_bool] at h
        · cases h
        · cases h
    · exact errV_apply _ _ _ h
  · exact errV_apply _ _ _ h

/-- A closure of the parameters of a default function value that captures its values is of the types of
the parameters and of its body, where the semantics admits it. -/
theorem dflt_clo [KeepsAdmitted O P] (hO : O.Sound) {Ts : List Ty} {U : Ty} {b : Expr} {L : List Id}
    (hb : tcE (pCs P) (pSs P) [] [] ((param_ids (Ts.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x"))).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++
        dfltCtx L) b = some (erase U))
    (hp : lamsPure (pCs P) (pSs P) [] [] (dfltCtx L) (.Lambda (Ts.map (.Param "$x")) b) = true) :
    TCV O P (erase (.FunctionType Ts U)) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] (dfltVars L))) := by
  have hbd : CtxBound (dfltCtx L) (dfltVars L) (.Lambda (Ts.map (.Param "$x")) b) := fun x _ =>
    ⟨fun h => by
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨a, -, ha⟩ := ibVarTy_dfltCtx hT
      exact ⟨_, ha⟩, fun ⟨_, h⟩ => lookup_dfltVars h⟩
  have hval : CtxV O P (dfltCtx L) (dfltVars L) := fun x T v hx hv => by
    obtain ⟨a, rfl, ha⟩ := ibVarTy_dfltCtx hx
    rw [ha] at hv; cases hv
    exact .base (by simp [erase, baseV])
  have h0 := (KeepsAdmitted.lamsOk hO gtOk_nil hp).lams _ _ _ .lam _ hb [] _ tyAgree_nil tysOk_nil hbd hval
  have : Asked _ := ⟨h0⟩
  have := TCVA.clo (A := .admitted O P) (P := P) (tys := []) (vs := dfltVars L) [] gtOk_nil []
    (dfltCtx L) hb hbd hval tyAgree_nil
  simpa only [param_types_dflt, esubsts_nil, erase, erase_erase] using this

/-- The default function value of a type is of the erased type. -/
theorem dfltV_tcv [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} {v : Value}
    (h : dfltV (pCs P) (pSs P) T = some v) : TCV O P (erase T) v := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact dflt_clo hO (dfltB_tc hb) (dfltB_pure hb)

theorem stuckV_tcv [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} {v : Value}
    (h : dfltV (pCs P) (pSs P) T = some v) : TCV O P (erase T) (stuckV (pCs P) (pSs P) T) := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [stuckV, hb]
  exact dflt_clo hO (by simp only [tcE, isTy, dfltB_tc hb]; simp [ebeq]) (lamsPure_assume (dfltB_pure hb))

/-- Where the classes go by results, the default function values are the same as themselves as functions. -/
def DfltPer (O : Oracle) (P : Program) : Prop :=
  ∀ T v, perTy P (erase T) = true → dfltV (pCs P) (pSs P) (erase T) = some v → PerS O P (erase T) v v

/-- The integer `j` is the code of no function value of the erasure of `T`, which has a default
function value, `v`. -/
def DfltAt (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  dfltV (pCs P) (pSs P) (erase T) = some v ∧ ∀ T' w, erase T' = erase T → CVal O P (erase T) w →
    cd T' w ≠ j

/-- The integer `j` stands for the function value `v` at the type `T`: it is its code, or the code of
no function value of the type, and `v` is the default one. -/
def CodeOf (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ DfltAt O P cd T v j

/-- `CodeOf`, where an integer that is the code of no function value stands for the default one at the
erased types of `dt` only. -/
def CodeAt (O : Oracle) (P : Program) (cd : Ty → Value → Int) (dt : Ty → Prop) (T : Ty) (v : Value)
    (j : Int) : Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ dt (erase T) ∧ DfltAt O P cd T v j

theorem CodeAt.codeOf {dt : Ty → Prop} {T : Ty} {v : Value} {j : Int} (h : CodeAt O P cd dt T v j) :
    CodeOf O P cd T v j := h.imp id And.right

theorem codeOf_cd (cd : Ty → Value → Int) (T : Ty) (v : Value) : CodeOf O P cd T v (cd T v) :=
  .inl ⟨T, rfl, rfl⟩

theorem codeOf_erase {T T' : Ty} (h : erase T = erase T') {v : Value} {j : Int}
    (hv : CodeOf O P cd T v j) : CodeOf O P cd T' v j := by
  simpa only [CodeOf, DfltAt, h] using hv

/-- Every integer stands for a function value of a type that has a default one. -/
theorem codeOf_total [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} (hd : ByResults.on → perTy P (erase T) = true ∧ DfltPer O P) (h : (dfltV (pCs P) (pSs P) (erase T)).isSome = true) (j : Int) :
    ∃ v, CodeOf O P cd T v j ∧ CVal O P (erase T) v := by
  by_cases hj : ∃ T' w, erase T' = erase T ∧ CVal O P (erase T) w ∧ cd T' w = j
  · obtain ⟨T', w, hT, hw, hj⟩ := hj
    exact ⟨w, .inl ⟨T', hT, hj⟩, hw⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, .inr ⟨hv, fun T' w hT hw he => hj ⟨T', w, hT, hw, he⟩⟩,
      by simpa only [erase_erase] using dfltV_tcv (O := O) (P := P) hO hv, fun on => by
        simpa only [erase_erase] using (hd on).2 T v (hd on).1 hv⟩

/-- An integer stands for the function values of one class of a type. -/
theorem codeOf_csame [EvalAdmits (.admitted O P) P] (hC : ClassCodes O P cd) {T : Ty} {u w : Value} {j : Int}
    (hu : CodeOf O P cd T u j) (hw : CodeOf O P cd T w j) (tu : CVal O P (erase T) u)
    (tw : CVal O P (erase T) w) : CSame O P (erase T) u w := by
  rcases hu with ⟨T1, h1, hu⟩ | ⟨hu, nu⟩ <;> rcases hw with ⟨T2, h2, hw⟩ | ⟨hw, nw⟩
  · exact hC.same (hu.trans hw.symm) tu.selfT tw.selfT
  · exact absurd hu (nw T1 u h1 tu)
  · exact absurd hw (nu T2 w h2 tw)
  · cases hu.symm.trans hw
    exact .step (cstep_self tu.selfT)

/-- Where all integers are codes of a type, none stands for the default function value otherwise. -/
theorem not_dfltAt (hC : ClassCodes O P cd) {T : Ty} (hf : ByResults.full (erase T) = true)
    (hi : InfT O P (erase T)) {v : Value} {j : Int} : ¬ DfltAt O P cd T v j := fun h =>
  let ⟨w, hw, hj⟩ := hC.full hf hi j
  h.2 T w rfl hw.val hj

/-- The function values that each integer stands for, at any type. -/
noncomputable def codesT (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Inox.Lowered.Codes where
  code j := some fun v => ∃ T, CodeOf O P cd T v j

theorem codesT_plain {cd : Ty → Value → Int} : (codesT O P cd).Plain := rfl

theorem codesT_code (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, codesT O P cd (cd T v) = some B ∧ B v :=
  ⟨_, rfl, T, codeOf_cd cd T v⟩

/-- The integer `j` stands for `v`, a function value of the type `T`. -/
def TypedCodeOf (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  CodeOf O P cd T v j ∧ CVal O P (erase T) v

/-- `TypedCodeOf`, where an integer that is the code of no function value stands for the default one
at the erased types of `dt` only. -/
def TypedCodeAt (O : Oracle) (P : Program) (cd : Ty → Value → Int) (dt : Ty → Prop) (T : Ty)
    (v : Value) (j : Int) : Prop :=
  CodeAt O P cd dt T v j ∧ CVal O P (erase T) v

theorem TypedCodeAt.typed {dt : Ty → Prop} {T : Ty} {v : Value} {j : Int}
    (h : TypedCodeAt O P cd dt T v j) : TypedCodeOf O P cd T v j := ⟨h.1.codeOf, h.2⟩

theorem TypedCodeOf.csame [EvalAdmits (.admitted O P) P] (hC : ClassCodes O P cd) {T : Ty} {u w : Value} {j : Int}
    (hu : TypedCodeOf O P cd T u j) (hw : TypedCodeOf O P cd T w j) : CSame O P (erase T) u w :=
  codeOf_csame hC hu.1 hw.1 hu.2 hw.2

theorem trl_of_forall : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (fun x T => SelfT O P (erase T) x) xs Ts → SelfTs O P (erase_all Ts) xs
  | _, _, .nil => by simp only [erase_all]; exact selfsW_nil
  | _, _, .cons h hs => by simp only [erase_all]; exact selfsW_cons h (trl_of_forall hs)

/-- `errV` has no type. -/
theorem errV_ntcv {T : Ty} (h : TCV O P T errV) : False :=
  go h rfl
where
  go : ∀ {T : Ty} {v : Value}, TCV O P T v → v = errV → False
  | _, _, .base h, e => by subst e; simp [errV, baseV] at h
  | _, _, .refine h, e => go h e
  | _, _, .clo (hA := _) _ _ _ _ hb .., e => by cases e; simp [tcE] at hb
  | _, _, .tuple _, e | _, _, .adt (hA := _) .., e | _, _, .prop .., e | _, _, .set (hA := _) .., e
  | _, _, .bag (hA := _) .., e | _, _, .map (hA := _) .., e => by cases e

/-- No function value that the code of `stuckV` stands for has a value when applied: the default one
isn't among them. Where the classes go by results, `stuckV` may be of no class, and this is so where
the codes of no function value don't stand for the default one, and not all integers are codes. These
types have a default function value otherwise. -/
theorem typedCodeAt_stuckV [KeepsAdmitted O P] {dt : Ty → Prop} (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    (hC : ClassCodes O P cd) {T T0 : Ty} (h0 : erase T0 = erase T)
    (off : ByResults.on → ¬ dt (erase T) ∧ ByResults.full (erase T) = false)
    (hfull : ByResults.full (erase T) = true → (dfltV (pCs P) (pSs P) (erase T)).isSome = true)
    {Ts : List Ty} {U : Ty} (hT : erase T = .FunctionType Ts U) {w : Value}
    (hw : TypedCodeAt O P cd dt T w (cd T0 (stuckV (pCs P) (pSs P) (erase T0)))) {xs : List Value}
    (hxs : SelfTs O P Ts xs) (n : Int) (r : Value) : apply O P true n w xs ≠ .Ok r := by
  intro ha
  -- the type of `stuckV`, where it has one
  have ht : (dfltV (pCs P) (pSs P) (erase T)).isSome = true → TCV O P (erase T) (stuckV (pCs P) (pSs P) (erase T)) :=
    fun h => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      simpa only [erase_erase] using stuckV_tcv (O := O) (P := P) hO hv
  obtain ⟨⟨T1, h1, h⟩ | ⟨hdt, hd, hn⟩, tw⟩ := hw
  · rw [h0] at h
    have hs : SelfT O P (erase T) (stuckV (pCs P) (pSs P) (erase T)) := by
      cases hf : ByResults.full (erase T) with
      | true => exact selfT_of_tcv (ht (hfull hf)) fun on => by rw [(off on).2] at hf; cases hf
      | false =>
        obtain ⟨B, hB, hs⟩ := hC.typed h.symm tw.selfT hf
        cases hd : (dfltV (pCs P) (pSs P) (erase T)).isSome with
        | true => rwa [tcv_uniq hO.toSoundRest hs.tcv (ht hd) hB (erase_erase T)] at hs
        | false =>
          rw [stuckV_none (by simpa using hd)] at hs
          exact (errV_ntcv hs.tcv).elim
    have hc := hC.same (A := T) h tw.selfT hs
    rw [hT] at hc
    obtain ⟨m, b, hb, -⟩ := (csame_apply_fun hO hTW hxs hc).1 n r ha
    exact stuckV_apply _ _ _ _ hb
  · refine hn T0 _ h0 ?_ rfl
    rw [h0]
    exact ⟨ht (by simp [hd]), fun on => ((off on).1 hdt).elim⟩

open Classical in
/-- A function value of the type `T` that `j` stands for, where there is one. -/
noncomputable def decodeT (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (j : Int) :
    Value :=
  if h : ∃ v, TypedCodeOf O P cd T v j then h.choose else .IntV j

theorem decodeT_spec {T : Ty} {v : Value} {j : Int} (hv : TypedCodeOf O P cd T v j) :
    TypedCodeOf O P cd T (decodeT O P cd T j) j := by
  have h : ∃ v, TypedCodeOf O P cd T v j := ⟨v, hv⟩
  simp only [decodeT, dite_eq_left h]
  exact h.choose_spec

/-- The integer of a type, so that every integer is one of a type. -/
def tyInt : Ty → Int
  | .BVType _ n => n
  | _ => 0

open Classical in
/-- Codes at types such that each integer that stands for a function value is its code at some
type. -/
noncomputable def allCd (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Ty → Value → Int :=
  fun T v => if ∃ T', CodeOf O P cd T' v (tyInt T) then tyInt T else cd T v

theorem allCd_of {T : Ty} {v : Value} {j : Int} (h : CodeOf O P cd T v j) :
    allCd O P cd (.BVType true j) v = j := by
  unfold allCd
  exact ite_eq_left ⟨T, h⟩

theorem codesT_all (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, codesT O P cd (allCd O P cd T v) = some B ∧ B v := by
  refine ⟨_, rfl, ?_⟩
  unfold allCd
  split
  · next h => exact h
  · exact ⟨T, codeOf_cd cd T v⟩

mutual
/-- A lowering with codes is one with those of `allCd`. -/
theorem lowOf_all {K : Id → List Ty → Option Id} :
    ∀ {v w : Value}, LowOf cd K v w → LowOf (allCd O P cd) K v w
  | .ClosureV ps b e, _, .clo T => by
    have h := LowOf.clo (cd := allCd O P cd) (K := K) (ps := ps) (b := b) (e := e)
      (.BVType true (cd T (.ClosureV ps b e)))
    rwa [allCd_of (codeOf_cd cd T _)] at h
  | _, _, .tuple h => .tuple (lowOfs_all h)
  | _, _, .adt h => .adt (lowOfs_all h)
  | _, _, .other hc ht ha => by
    rw [lowerV_other (cd' := allCd O P cd .UnitType) hc ht ha]
    exact .other hc ht ha
/-- `lowOf_all`, position by position. -/
theorem lowOfs_all {K : Id → List Ty → Option Id} :
    ∀ {vs ws : List Value}, LowOfs cd K vs ws → LowOfs (allCd O P cd) K vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (lowOf_all h) (lowOfs_all hs)
end

/-- What holds of the lowerings with the codes of `allCd` holds of those with codes. -/
theorem invLow_of_all {Pin Pout : Program} {K : Id → List Ty → Option Id} {I : Id → Option Id}
    (h : InvLow (allCd O P cd) O Pin Pout K I) : InvLow cd O Pin Pout K I :=
  fun s g hg T E w hw hr w' hw' => h s g hg T E w hw hr w' (lowOf_all hw')

end Inox.Joined
