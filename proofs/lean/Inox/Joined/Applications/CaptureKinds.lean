/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Guards
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.WitsAt
public import Inox.Joined.InputLams
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

section CapKinds
variable {L : Link} {R : InputRead}

/-- The kind of a set: of sets, or any value. -/
theorem valK_set (τ : List (Id × Id)) (ds : Insts) (A : Ty) :
    valK τ ds (.SetType A) = .any ∨ ∃ B k, valK τ ds (.SetType A) = .mset B k := by
  rw [valK, ekOf]
  cases ekOf τ ds A with
  | none => exact .inl rfl
  | some k => exact .inr ⟨_, _, rfl⟩

/-- The kind of a map: of maps, or any value. -/
theorem valK_map (τ : List (Id × Id)) (ds : Insts) (A B : Ty) :
    valK τ ds (.MapType A B) = .any ∨ ∃ A' B' k w, valK τ ds (.MapType A B) = .mmap A' B' k w := by
  rw [valK, ekOf]
  split
  · exact .inr ⟨_, _, _, _, rfl⟩
  · unfold tabK
    split
    · exact .inr ⟨_, _, _, _, rfl⟩
    · exact .inl rfl

theorem eqKind_set {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {A : Ty} :
    eqKind E (valK τ ds (.SetType A)) = false := by
  rcases valK_set τ ds A with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem eqKind_map {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {A B : Ty} :
    eqKind E (valK τ ds (.MapType A B)) = false := by
  rcases valK_map τ ds A B with h | ⟨_, _, _, _, h⟩ <;> rw [h] <;> rfl

/-- A value of the type of a variable that a lambda captures is of the kind of the variable. -/
theorem has_capKind {E : Id → Bool} {Cd : Vals} (hCd : HasData R.ctors R.sorts Cd) :
    ∀ {T : Ty} {v : Value}, OfTy R.ctors R.sorts T v →
      eqKind E (valK L.τ (L.ds R) T) = true → L.capData R T = true →
      Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v
  | _, _, .int _, _, _ => .int _
  | _, _, .bool _, _, _ => .bool _
  | _, _, .real h, _, _ => by obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _, _, .str h, _, _ => .str h
  | _, _, .adt hc hs hl hvs he, _, hd => by
    simp only [Link.capData, Bool.and_eq_true] at hd
    exact has_dataKind hd.1 hd.2 hCd (.adt hc hs hl hvs he)
  | _, _, .refine hv, hk, hd => by
    rw [valK] at hk ⊢
    exact has_capKind hCd hv hk (by simpa only [Link.capData] using hd)
  | .BVType s w, _, .bv h, hk, _ => by
    cases s with
    | true => simp [valK, eqKind] at hk
    | false => exact .bv h
  | _, _, .set _ _ _, h, _ => by rw [eqKind_set] at h; cases h
  | _, _, .map _ _ _ _ _ _, h, _ => by rw [eqKind_map] at h; cases h
  | _, _, .tparam _ _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | _, _, .char _, h, _ | _, _, .unit, h, _ | _, _, .fp _ _ _, h, _
  | _, _, .rm _, h, _ | _, _, .fn, h, _ | _, _, .pi, h, _
  | _, _, .tuple _, h, _ | _, _, .sigma _, h, _ | _, _, .bag _, h, _ | _, _, .prop, h, _ => by
    simp [valK, eqKind] at h

theorem capData_kind {s : Id} : ∀ {T : Ty}, L.capData R T = true →
    valK L.τ (L.ds R) T = .data s →
    L.dataKind R s = true
  | .ADTType _ _, h, hk => by
    simp only [Link.capData, Bool.and_eq_true] at h
    cases hk
    exact h.1
  | .RefinementType _ T _, h, hk => by
    rw [valK] at hk
    exact capData_kind (T := T) (by simpa only [Link.capData] using h) hk
  | .SetType A, _, h => by
    rcases valK_set L.τ (L.ds R) A with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  | .MapType A B, _, h => by
    rcases valK_map L.τ (L.ds R) A B with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] at h <;> cases h
  | .BVType _ _, _, h | .TypeParameter _, _, h => by
    simp only [valK] at h
    split at h <;> simp at h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TupleType _, _, h
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [valK] at h

/-- The kind of a type is plain, where the lowering keeps the equality of its values. -/
theorem kindOfTy_plain_of_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} :
    ∀ {T : Ty}, eqKind E (valK τ ds T) = true → (kindOfTy T).plain = true
  | .RefinementType _ T _, h => by
    rw [valK] at h; rw [kindOfTy]; exact kindOfTy_plain_of_eqKind h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .ADTType _ _, _ => rfl
  | .StringType, _ | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ | .SigmaType _ _, _ => rfl
  | .BVType s _, h => by
    cases s with
    | true => simp [valK, eqKind] at h
    | false => rfl
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h => by
    simp [valK, eqKind] at h

/-- The types of the variables that lambdas capture, of kinds whose equality the lowering keeps:
none is of functions, sets, maps, tuples or type parameters, and the query has its variables
without conversions. -/
theorem eqKind_ty {E : Id → Bool} {T : Ty} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hd : L.capData R T = true) (y : Id) :
    isFunArrow T = false ∧ isArrow T = false ∧ (∀ Ts, T ≠ .TupleType Ts) ∧
      smKind L.τ (L.ds R) T = none ∧ wrapTy L.τ T = none ∧
      (L.ctxD R y T).1 = .Variable y ∧ (L.ctxD R y T).2.plain = true := by
  cases T with
  | BVType s w =>
    cases s with
    | true => simp [valK, eqKind] at hk
    | false => simp [isFunArrow, isArrow, smKind, wrapTy, Link.ctxD, ctxOf, isSignedTy, varKindOfTy,
        LK.plain]
  | ADTType s Us =>
    have hr : (L.ds R).rich s Us = false := by
      by_contra h
      have h1 := richAt_rich (Bool.eq_true_of_not_eq_false h)
      simp only [Link.capData, Bool.and_eq_true] at hd
      simpa [h1] using dataKind_notRich hd.1
    refine ⟨rfl, rfl, by simp, by simp [smKind, hr], rfl, ?_⟩
    unfold Link.ctxD
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | RefinementType x B p =>
    have h0 : (ctxOf y (.RefinementType x B p)).1 = .Variable y ∧
        (ctxOf y (.RefinementType x B p)).2.plain = true :=
      ⟨rfl, kindOfTy_plain_of_eqKind (T := B) hk⟩
    refine ⟨rfl, rfl, by simp, rfl, rfl, ?_⟩
    unfold Link.ctxD
    dsimp only
    split
    · split
      · exact ⟨rfl, rfl⟩
      · exact h0
    · exact h0
  | StringType | IntegerType | BooleanType | RealType =>
    exact ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | SetType A => rw [eqKind_set] at hk; cases hk
  | MapType A B => rw [eqKind_map] at hk; cases hk
  | _ =>
    simp only [valK] at hk
    revert hk
    repeat' split
    all_goals simp [eqKind]

/-- `Link.fk` gives no kind to a type whose equality the lowering keeps. -/
theorem fk_none_of_eqKind {E : Id → Bool} {T : Ty} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hd : L.capData R T = true) : L.fk R T = none := by
  cases T with
  | ADTType s Us =>
    rcases hf : L.fk R (.ADTType s Us) with _ | k
    · rfl
    · simp only [Link.capData, Bool.and_eq_true] at hd
      simpa [fk_rich hf] using dataKind_notRich hd.1
  | SetType A => rw [eqKind_set] at hk; cases hk
  | MapType A B => rw [eqKind_map] at hk; cases hk
  | TupleType Ts => exact absurd rfl ((eqKind_ty (L := L) (R := R) hk hd "").2.2.1 Ts)
  | _ => exact fk_none rfl

/-- A type whose equality the lowering keeps has no function values, sets or maps in it, so that its
values are of the kind of `valK` as arguments, too. -/
theorem argK_of_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} :
    ∀ {T : Ty}, eqKind E (valK τ ds T) = true → argK τ ds cg T = valK τ ds T
  | .RefinementType _ T _, h => by
    simp only [valK] at h; simp only [argK, valK]; exact argK_of_eqKind h
  | .SetType _, h => by rw [eqKind_set] at h; cases h
  | .MapType _ _, h => by rw [eqKind_map] at h; cases h
  | .FunctionType _ _, h | .PiType _ _, h | .TupleType _, h => by simp [valK, eqKind] at h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .ADTType _ _, _ | .StringType, _
  | .TypeParameter _, _ | .BagType _, _ | .PropType, _ | .SigmaType _ _, _
  | .BVType _ _, _ | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl

theorem argK_kept {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {T : Ty}
    (h : keptTy T = true) : argK τ ds cg T = primK T := by
  rw [← valK_kept (τ := τ) (ds := ds) h]
  cases T <;> first | rfl | simp [keptTy] at h

/-- A tuple of values of `keptTy` is of the kind of its type, and is lowered to itself. -/
theorem kept_tuple {K : CMap} {C : Codes} {Cd : Vals} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {vs : List Value} {Ts : List Ty}
    (hT : Ts.all keptTy = true) (h : List.Forall₂ WitV.WitV0 vs Ts) :
    Has K.kinds Cd (argK τ ds cg (.TupleType Ts)) (.TupleV vs) ∧
      VK K C (argK τ ds cg (.TupleType Ts)) (.TupleV vs) (.TupleV vs) CT := by
  simp only [argK, VK]
  induction h with
  | nil => exact ⟨.tupleNil, by simp only [argKs, VKs]⟩
  | @cons v T vs Ts hv _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hT
    obtain ⟨h1, h2⟩ := ih hT.2
    simp only [argKs, argK_kept hT.1, VKs]
    have hh : Has K.kinds Cd (primK T) v := kept_has hv
    exact ⟨.tupleCons hh h1, vk_primLike (primK_primLike T) hh, h2⟩

/-- A value of a datatype of a variable that a lambda captures is lowered at the kind of the datatype
to what it is up to the names of the constructors: it has no function values in it. -/
theorem vk_capData {Cd : Vals} (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {T : Ty} {v v' : Value} {C : Codes} {CT : DCodes} (hrp : C.Plain) (hd : L.capData R T = true)
    (hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v) (h : VR (L.sig R).cmap C v v') :
    ∀ s, valK L.τ (L.ds R) T = .data s → VK (L.sig R).cmap C (.data s) v v' CT := by
  intro s hs
  rw [hs] at hh
  exact vk_of_vr_df hrp (sig_plain L R) hCd (dataKind_notRich (capData_kind hd hs)) h hh
    (.noClo (dataKind_noClo (capData_kind hd hs) hh))

/-- The kind of a variable of the type `T` in the context is that of its values, for the datatypes
that lambdas capture. -/
theorem ctxD_capData {T : Ty} {s : Id} (hd : L.capData R T = true)
    (hk : valK L.τ (L.ds R) T = .data s) (y : Id) : (L.ctxD R y T).2 = .data s := by
  have hb : ∀ {T : Ty}, L.capData R T = true → valK L.τ (L.ds R) T = .data s →
      ∃ s0 Us, baseTy T = .ADTType s0 Us ∧ s = L.nm s0 (erase_all Us) ∧ L.dataKind R s = true ∧
        L.instIs R s s0 Us = true := by
    intro T
    induction T using baseTy.induct with
    | case1 x U p ih =>
      intro h1 h2
      rw [valK] at h2
      exact ih (by simpa only [Link.capData] using h1) h2
    | case2 T hT =>
      intro h1 h2
      cases T with
      | ADTType s0 Us =>
        simp only [Link.capData, Bool.and_eq_true] at h1
        rw [valK] at h2
        cases h2
        exact ⟨_, _, rfl, rfl, h1.1, h1.2⟩
      | RefinementType x B p => exact absurd rfl (hT x B p)
      | SetType A => rcases valK_set L.τ (L.ds R) A with h' | ⟨_, _, h'⟩ <;> rw [h'] at h2 <;> cases h2
      | MapType A B =>
        rcases valK_map L.τ (L.ds R) A B with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] at h2 <;> cases h2
      | _ =>
        simp only [valK] at h2
        revert h2
        repeat' split
        all_goals simp
  obtain ⟨s0, Us, h1, rfl, h2, h3⟩ := hb hd hk
  unfold Link.ctxD
  cases T with
  | ADTType s1 Us1 =>
    cases h1
    simp [h2, h3]
  | RefinementType x B p =>
    rw [baseTy] at h1
    simp [h1, h2, h3]
  | _ => cases h1

/-- A value of the kind of a variable that a lambda captures relates to its lowering at this kind. -/
theorem vk_cap {E : Id → Bool} {Cd : Vals} {T : Ty} {v v' : Value}
    {C : Codes} {CT : DCodes} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v)
    (hs : ∀ s, valK L.τ (L.ds R) T = .data s → VK (L.sig R).cmap C (.data s) v v' CT)
    (h : VK (L.sig R).cmap C .any v v' CT) :
    VK (L.sig R).cmap C (valK L.τ (L.ds R) T) v v' CT := by
  by_cases hs' : ∃ s, valK L.τ (L.ds R) T = .data s
  · obtain ⟨s, hs'⟩ := hs'
    rw [hs']
    exact hs s hs'
  · have hp : (valK L.τ (L.ds R) T).primLike = true := by
      revert hk hs'
      cases valK L.τ (L.ds R) T <;> simp [eqKind, LK.primLike]
    rw [any_prim h (has_primLike hp hh)]; exact vk_primLike hp hh
end CapKinds

/-- Whether the rules about lambdas know that the query passes, for the variable `q.1` that the lambda
`c` of the link captures, the lowering of a value of its type by `q.2`: `q.1` is a function value (a
variable of the input, or one that `capG` reads as one, as a witness of a quantifier), a
variable of the input that is lowered to `q.2` at the kind of its values, or of a type whose equality
the lowering keeps, or a witness of tuples of such values. A tuple that Logos passes as a value of a datatype
(`Link.ltd`) is a variable of the input. -/
def Link.capOk (L : Link) (R : InputRead) (c : Id) (q : Id × Id) : Bool :=
  ((L.ltd.lookup q.1).isNone && match L.ψ.lookup q.1 with
  | some _ => true
  | none => (L.capG R c q.1).isSome ||
    (eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy c q.1)) &&
      L.capData R (L.ltTy c q.1) ||
    match L.pre q.2 with
      | none => match L.ltTy c q.1 with
        | .TupleType Ts => Ts.all keptTy
        | _ => false
      | some _ => match L.ctx R q.1 with
        | some (a, k) =>
          match Inox.Lowered.capAt a k (argK L.τ (L.ds R) (L.cg R) (L.ltTy c q.1)) with
          | some (.Variable y) => y == q.2
          | _ => false
        | none => false)) ||
  (L.ψ.lookup q.1).isNone && (L.ltd.lookup q.1).isSome && (L.pre q.2).isSome && match L.ctx R q.1 with
    | some (.Variable y, k) => y == q.2 && k.eqB (tdK (L.ltd.lookup q.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c q.1)))
    | _ => false

/-- The code of the closures of the lambda of `ps` and `b` of the link, which `h` applies, whose
captured variables `xs` the query passes as `ws`. -/
noncomputable def Link.lcCode (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (c : Id) (ps : List Param)
    (b : Expr) (h : Id) (xs : List Id) (ws : List Value) : Int :=
  cd (L.dTy R h) (.ClosureV ps b (.Env []
    (capEnv ps b xs (decArgs (xs.map (L.dec O cd R c)) ws))))

/-- The value `v` of a variable of the query that witnesses a parameter of the type `T`, and what the
query has for it. -/
def AwOk (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes)
    (T : Ty) (v : Value) : Prop :=
  AWitV O R.program (L.wits R).ek v T ∧
    ((L.wits R).ek T = none →
      VK (L.sig R).cmap C .any v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) CT ∧
        (VR (L.sig R).cmap C v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) ∨
          ∃ U k, CollV v U k)) ∧
    ∀ k, (L.wits R).ek T = some k → OfTy R.ctors R.sorts T v ∧
      VK (L.sig R).cmap C k v (witLow cd R L T v) CT

/-- The values of the witnesses of the parameters of quantifiers, of the types that the check of the
link gives the variables of the query that witness them, are lowered as the query has them, and
only those of primitive types, tuples or function values may have no value. -/
theorem aw_values {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} {C : Codes} {CT : DCodes} {AW : List (Id × Value)} {D : List Data}
    {Rf : List Refinement} {I : Id → Option Id} {V : List (Id × Ty)}
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps R.ctors L.μ C)
    (hw : ∀ p ∈ V, ∀ T', (L.wkeys R).lookup p.1 = some T' →
      witTyOk D R L p.1 T' p.2 = true)
    (hEl : ∀ T k v, (L.wits R).ek T = some k → OfTy R.ctors R.sorts T v →
      VK (L.sig R).cmap C k v (witLow cd R L T v) CT)
    (hnd : ((L.wkeys R).map Prod.fst).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW) :
    (∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      AwOk O cd R L C CT T v) ∧
    ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k := by
  refine ⟨fun y T v hA hT hy => ?_, fun y T hA hT hy => ?_⟩
  · obtain ⟨T1, hT1, hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hA)
    have hTT := lookup_nodup hnd hT1
    simp only at hTT hwv
    rw [hT] at hTT
    cases hTT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    refine ⟨hwv, fun hek => ?_, fun k hek => ?_⟩
    · rcases witTyOk_cases (hw p hp _ hT) with ⟨-, hc⟩ | ⟨k, hk, -⟩
      · have hv := (awit_vh (K := (L.sig R).cmap) (CT := CT) hO hTW hM hRC hC hrep hwv hek hc
          (lowerT_low R.ctors R.sorts _ _ T v)).1
        exact ⟨hv.elim vk_any_of_vr And.left, hv.imp_right And.right⟩
      · rw [hek] at hk; cases hk
    · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hwv
      have hof := witEl_ofTy hO hTW hek ht
      exact ⟨hof, hEl _ _ _ hek hof⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    rcases witTyOk_cases (hw p hp _ hT) with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
    rotate_right
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (((hc | ⟨-, hok⟩) | hc) | hc) | ⟨-, hok⟩
    · obtain ⟨h1, h2⟩ := witTyEq_eq hc
      exact .inl (h1 ▸ h2)
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    · obtain ⟨h1, Ts, h2, -⟩ := witTupOk_spec hc
      exact .inr (.inl ⟨Ts, h1.trans h2⟩)
    · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
      exact .inr (.inr hc.2)
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb

/-- The value of the variable of the query of a variable of the input that a lambda captures, of a
kind whose equality the lowering keeps, is the lowering of the value of that of the input. -/
theorem laVal_pre_vr {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {G : Graph}
    {Pq : Program} {C : Codes} {Cd : Vals} {CT : DCodes} {bs bs' : List Binding}
    {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool} {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg WD y))
    (hEnv : EnvOk G O Pq (L.sig R).cmap C (L.sig R).kinds Cd B0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT)
    (hρ : ∀ x y k, L.ctx R x = some (.Variable y, k) → L.pre y = some x ∧
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    {q : Id × Id} {T : Ty} {E : Id → Bool} (hTk : R.vars.lookup q.1 = some T)
    (hek : eqKind E (valK L.τ (L.ds R) T) = true) (hcd : L.capData R T = true)
    (hψq : L.ψ.lookup q.1 = none)
    (hpq : L.pre q.2 = some q.1) {w : Value} (hw : lookup_var bs q.1 = .Ok w) :
    VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
      ∀ s, valK L.τ (L.ds R) T = .data s →
        VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT := by
  obtain ⟨hf, -, hnt, hsm, hwr, -⟩ := eqKind_ty (L := L) (R := R) hek hcd q.2
  obtain ⟨y, hy⟩ : ∃ y, L.ρ.lookup q.1 = some y := by
    unfold Link.pre at hpq
    obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hpq
    obtain ⟨y, hy, -⟩ := lookup_of_mem (List.mem_of_find?_eq_some hz)
    exact ⟨y, by rw [← hz1]; exact hy⟩
  obtain ⟨-, -, -, -, -, hv1, hv2⟩ := eqKind_ty (L := L) (R := R) hek hcd y
  have hctx : L.ctx R q.1 = some (.Variable y, (L.ctxD R y T).2) := by
    simp only [Link.ctx, hy, hTk, hf, hsm, fk_none_of_eqKind hek hcd, hwr, Bool.false_eq_true, ite_false]
    rw [← hv1]
  obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
  obtain ⟨w', hw', -, v', hvk, hev⟩ := hEnv _ _ _ hctx
  simp only [env_vars] at hw'
  rw [hw] at hw'; cases hw'
  have hev := hev (max B0 1) (le_max_left _ _)
  simp only [fevalA, env_vars] at hev
  rw [hl' y hym] at hev
  have hval : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg WD z =
      lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T w := by
    intro z hz
    simp only [queryVal, hz, hTk, hw, hf, Bool.false_eq_true, ite_false, tdWrap_of_ne hnt]
  have hvr : VK (L.sig R).cmap C .any w v' CT ∧ ∀ s, valK L.τ (L.ds R) T = .data s →
      VK (L.sig R).cmap C (.data s) w v' CT := ⟨vk_sub (by
    revert hv2; cases (L.ctxD R y T).2 <;> simp [LK.plain, Inox.Lowered.Sub]) hvk, fun s hs => by
      rwa [ctxD_capData hcd hs y] at hvk⟩
  rwa [← Result.Ok.inj hev, hval y hpy, ← hval _ hpq,
    queryVal_laVal_pre (AW' := AW') hψq hpq] at hvr

/-- A type of elements whose equality the lowering keeps is of a kind of values that are lowered to
related ones. -/
theorem ekOf_sub_any {E : Id → Bool} {τ : List (Id × Id)} {ds ds' : Insts} :
    ∀ {T : Ty} {k : LK}, eqKind E (valK τ ds T) = true → ekOf τ ds' T = some k →
      Inox.Lowered.Sub k .any = true
  | .RefinementType _ T _, _, h, hk => by
    simp only [valK] at h; simp only [ekOf] at hk; exact ekOf_sub_any h hk
  | .SetType _, _, h, _ => by rw [eqKind_set] at h; cases h
  | .MapType _ _, _, h, _ => by rw [eqKind_map] at h; cases h
  | .IntegerType, _, _, hk | .BooleanType, _, _, hk | .RealType, _, _, hk
  | .StringType, _, _, hk => by cases hk; rfl
  | .BVType s w, _, h, hk => by
    simp only [ekOf] at hk
    split at hk <;> cases hk
    cases s
    · rfl
    · simp [valK, eqKind] at h
  | .TypeParameter a, _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | .ADTType _ _, _, _, hk => by
    simp only [ekOf] at hk
    split at hk
    · cases hk; rfl
    · split at hk <;> cases hk
      rfl
  | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _ => by simp [valK, eqKind] at h
  | .SigmaType _ _, _, h, _ => by simp [valK, eqKind] at h
  | .BagType _, _, _, hk | .PropType, _, _, hk | .PiType _ _, _, _, hk => by simp [ekOf] at hk

theorem eqKind_sub_any {E : Id → Bool} {k : LK} (h : eqKind E k = true) :
    Inox.Lowered.Sub k .any = true := by
  cases k <;> first | rfl | (simp [eqKind] at h)

/-- The kind along a type (`kA`) whose values have an equality that the lowering keeps is that of its
values, where both give the instances of the datatypes the same names. -/
theorem kA_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {dom : Id → List Ty → Bool}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} (hn : ∀ s Us, nm s Us = ds.name s (erase_all Us)) :
    ∀ {T : Ty} {k : LK}, eqKind E (valK τ ds T) = true → kA τ dom nm cg T = some k → k = valK τ ds T
  | .RefinementType _ T _, _, h, hk => by
    simp only [valK] at h ⊢; simp only [kA] at hk; exact kA_eqKind hn h hk
  | .SetType _, _, h, _ => by rw [eqKind_set] at h; cases h
  | .MapType _ _, _, h, _ => by rw [eqKind_map] at h; cases h
  | .IntegerType, _, _, hk | .BooleanType, _, _, hk | .RealType, _, _, hk
  | .StringType, _, _, hk => by cases hk; rfl
  | .BVType s w, _, _, hk => by
    simp only [kA] at hk
    split at hk <;> cases hk
    rfl
  | .TypeParameter a, _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | .ADTType s Us, _, _, hk => by
    simp only [kA] at hk
    split at hk <;> cases hk
    simp only [valK, hn]
  | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _ => by simp [valK, eqKind] at h
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [valK, eqKind] at h
  | .BagType _, _, _, hk | .PropType, _, _, hk => by simp [kA] at hk

/-- The kind of the elements of a datatype is the kind of its values, where both give its instances
the same names. -/
theorem ekOf_data {τ : List (Id × Id)} {ds ds' : Insts} (hn : ds.name = ds'.name)
    (hd : ∀ s, ds' s = true → ds'.name s [] = s) :
    ∀ {T : Ty} {k : LK} {s : Id}, valK τ ds T = .data s → ekOf τ ds' T = some k → k = .data s
  | .RefinementType _ T _, _, _, h, hk => by
    simp only [valK] at h; simp only [ekOf] at hk; exact ekOf_data hn hd (T := T) h hk
  | .ADTType s Us, _, _, h, hk => by
    simp only [valK, hn] at h
    simp only [ekOf] at hk
    split at hk
    · cases hk; exact h
    · split at hk
      · next hc =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨rfl, hs⟩ := hc
        cases hk
        rwa [erase_all, hd s hs] at h
      · cases hk
  | .BVType s _, _, _, h, _ => by cases s <;> simp [valK] at h
  | .SetType A, _, _, h, _ => by
    simp only [valK, ekOf] at h
    cases hA : ekOf τ ds A <;> simp [hA] at h
  | .MapType A B, _, _, h, _ => by
    rcases valK_map τ ds A B with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] at h <;> cases h
  | .TypeParameter a, _, _, h, _ => by simp only [valK] at h; split at h <;> cases h
  | .IntegerType, _, _, h, _ | .BooleanType, _, _, h, _ | .RealType, _, _, h, _
  | .StringType, _, _, h, _
  | .FunctionType _ _, _, _, h, _ | .TupleType _, _, _, h, _ | .UnitType, _, _, h, _
  | .CharType, _, _, h, _ | .FPType _ _, _, _, h, _ | .RoundingModeType, _, _, h, _
  | .BagType _, _, _, h, _ | .PropType, _, _, h, _ | .PiType _ _, _, _, h, _
  | .SigmaType _ _, _, _, h, _ => by simp [valK] at h

/-- The value `laVal` that the query passes for a variable `q.1` that a lambda captures and that is
no function value is the lowering of a value of the kind of the variable, where the lowering keeps
the equality of the values of its type: that of a witness, or of a variable of the input, whose
lowering is `hpre`. -/
theorem laVal_has {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {C : Codes} {Cd : Vals} (hrp : C.Plain) (hCdD : HasData R.ctors R.sorts Cd)
    (hCdT : Cd.Typed O R.program) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {CT : DCodes} {bs : List Binding} {AW AW' : List (Id × Value)}
    (hTW : O.TypingWF R.program)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L C CT T v)
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    {q : Id × Id} (hq : LaOk R r L c q) (hcg : L.capG R c q.1 = none)
    (hng : L.ωg.any (·.2 == q.2) = false)
    (hek : eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy c q.1)) = true)
    (hcd : L.capData R (L.ltTy c q.1) = true)
    (hpre : ∀ w, L.pre q.2 = some q.1 → lookup_var bs q.1 = .Ok w →
      L.capData R (L.ltTy c q.1) = true →
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) (L.ltTy c q.1) = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT) :
    ∃ w, Has (L.sig R).kinds Cd (valK L.τ (L.ds R) (L.ltTy c q.1)) w ∧
      VK (L.sig R).cmap C (valK L.τ (L.ds R) (L.ltTy c q.1)) w (laVal cd R r L bs AW' q) CT := by
  have hψq := Link.capG_none hcg
  rcases hq with ⟨-, -, hw1⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩
  rotate_left
  · rw [hcg] at h; cases h
  · rw [hψq] at h; cases h
  generalize L.ltTy c q.1 = T0 at hw1 hek hcd hpre ⊢
  suffices h : ∃ w, Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) w ∧
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) T0 = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT by
    obtain ⟨w, h, h1, h2⟩ := h
    exact ⟨w, h, vk_cap hek h h2 h1⟩
  rcases hw1 with ⟨hpq, hAB⟩ | ⟨hpq, hTk, T, hTq⟩
  · rcases hAB with ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩
    swap
    · simp only [List.any_eq_false, beq_iff_eq] at hng
      exact absurd hqe (hng q' hq')
    have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
    have hct : L.witCodeTy R q.2 = T0 := by simp [Link.witCodeTy, hwq]
    cases hA : AW.lookup q.2 with
    | some v =>
      obtain ⟨hw, hr, he⟩ := hAWv _ _ _ hA hwq hm
      have hlw : laVal cd R r L bs AW' q = witLow cd R L T0 v := by
        simp only [laVal, hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none,
          Bool.false_eq_true, ite_false]
      cases hek0 : (L.wits R).ek T0 with
      | some k =>
        obtain ⟨hof, hvk⟩ := he k hek0
        rw [hlw]
        have hk0 : Inox.Lowered.Sub k .any = true ∧
            ∀ s, valK L.τ (L.ds R) T0 = .data s → k = .data s := by
          rcases Link.wits_ek hek0 with he | ⟨-, hgk⟩
          · exact ⟨ekOf_sub_any hek he, fun s hs =>
              ekOf_data (ds := L.ds R) (ds' := L.witDs R) rfl linkInsts_wit.name_nil hs he⟩
          · have h := (fnK_spec (gk_spec hgk).2.2.1).2.1
            replace h := kA_eqKind (ds := L.ds R) (fun _ _ => rfl) hek h
            exact ⟨h ▸ eqKind_sub_any hek, fun s hs => h.trans hs⟩
        exact ⟨v, has_capKind hCdD hof hek hcd, vk_sub hk0.1 hvk, fun s hs => hk0.2 s hs ▸ hvk⟩
      | none =>
      suffices hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) v by
        rw [hlw, witLow_none hek0]
        refine ⟨v, hh, (hr hek0).1, (hr hek0).2.elim (vk_capData hCd hrp hcd hh)
          fun ⟨U, k, hcv⟩ s hs => ?_⟩
        rw [hs] at hh
        rcases collV_cases hcv with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;> cases hh
      rcases hw with hw | ⟨s, tps, E, rfl, hcl, ht, -⟩ | ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ | ⟨_, hcv⟩ | ⟨h, -⟩
      rotate_right
      · rw [hek0] at h; cases h
      · have hk0 : keptTy T0 = true := by
          cases T0 <;> cases v <;> first | exact hw.1 | simp [valK, eqKind] at hek
        rw [valK_kept hk0]
        exact kept_has ((witV_kept hk0).mp hw)
      · simp only [Link.capData, Bool.and_eq_true] at hcd
        exact dataKind_hasR hO hTW hCdT hcd.1 hcd.2 (adtRes hO hcl) ht
      · simp [valK, eqKind] at hek
      · simp [valK, eqKind] at hek
      · rcases collV_cases hcv with ⟨_, _, E, _, -, rfl, -⟩ | ⟨_, _, _, _, E, F, _, _, -, rfl, -⟩
        · cases h : ekOf L.τ (L.ds R) E <;> simp [valK, ekOf, h, eqKind] at hek
        · rw [eqKind_map] at hek; cases hek
    | none =>
      have hlw := laVal.eq_def cd R r L bs AW' q
      simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
        ite_false] at hlw
      rcases hAWd _ _ hA hwq hm with hk0 | ⟨Ts, rfl⟩ | ⟨k, hk0⟩
      · have hw0 : WitV.WitV0 (laVal cd R r L bs AW' q) T0 := by
          rw [hlw]
          cases T0 <;>
            exact dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) q.2) hk0
        have hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) (laVal cd R r L bs AW' q) := by
          rw [valK_kept hk0]; exact kept_has hw0
        have hvr : VR (L.sig R).cmap C (laVal cd R r L bs AW' q) (laVal cd R r L bs AW' q) :=
          .prim (witV0_prim hw0)
        exact ⟨_, hh, vk_any_of_vr hvr, vk_capData hCd hrp hcd hh hvr⟩
      · simp [valK, eqKind] at hek
      · obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk0 <;>
          simp [valK, eqKind] at hek
  · obtain ⟨hf, hna, -⟩ := eqKind_ty (L := L) (R := R) hek hcd q.2
    obtain ⟨w, hw, hwT⟩ := hbsT _ _ _ hTk hpq hna
    exact ⟨w, has_capKind hCdD hwT hek hcd, hpre w hpq hw hcd⟩

theorem witKinds_kept : ∀ {Ts : List Ty}, Ts.all keptTy = true → (witKinds Ts).isSome = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, hk⟩ := witKind_kept h.1
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (witKinds_kept h.2)
    have hb : baseTy T = T := by have := h.1; cases T <;> simp [keptTy] at this <;> rfl
    simp only [witKinds, hb, hk, hks, Option.isSome_some]

/-- The value `laVal` that the query passes for a witness of a type of tuples of values of `keptTy`
that a lambda captures is a tuple of such values. -/
theorem laVal_tuple {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} {CT : DCodes} {bs : List Binding}
    {AW AW' : List (Id × Value)}
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L C CT T v)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    {q : Id × Id} (hq : LaOk R r L c q) (hψq : L.ψ.lookup q.1 = none) (hpq : L.pre q.2 = none)
    (hng : L.ωg.any (·.2 == q.2) = false) {Ts : List Ty} (hT : L.ltTy c q.1 = .TupleType Ts)
    (hTs : Ts.all keptTy = true) :
    ∃ vs, laVal cd R r L bs AW' q = .TupleV vs ∧ List.Forall₂ WitV.WitV0 vs Ts := by
  rcases hq with ⟨-, -, ⟨-, ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ | ⟨h, -⟩⟩ |
    ⟨_, _, _, -, -, -, -, -, -, -, h, -⟩ | ⟨_, _, _, h, -⟩
  · have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
    rw [hT] at hwq
    have hct : L.witCodeTy R q.2 = .TupleType Ts := by simp [Link.witCodeTy, hwq]
    cases hA : AW.lookup q.2 with
    | some v =>
      obtain ⟨hw, hr, -⟩ := hAWv _ _ _ hA hwq hm
      have hek : (L.wits R).ek (.TupleType Ts) = none :=
        ((L.wits R).ek_wit _ (by simp [witKindT, witKinds_kept hTs]) (by simp)).1
      replace hr := (hr hek).1
      obtain ⟨vs, rfl, hvs⟩ : ∃ vs, v = .TupleV vs ∧ List.Forall₂ WitV.WitV0 vs Ts := by
        rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩ | ⟨_, h⟩ | ⟨h, -⟩
        · exact witV_tuple hw
        · cases h
        · cases h
        · cases h
        · simp [CollV] at h
        · rw [hek] at h; cases h
      refine ⟨vs, ?_, hvs⟩
      have hlw : laVal cd R r L bs AW' q =
          lowerT R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) (.TupleV vs) := by
        rw [← witLow_none hek]
        simp only [laVal, hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none,
          Bool.false_eq_true, ite_false]
      rw [hlw]
      simp only [lowerT] at hr ⊢
      clear hlw hA hwq hct hT hw hek
      generalize lowerTs R.ctors R.sorts cd (L.sig R).ctors Ts vs = ws at hr ⊢
      rename' hr => hr0
      cases vk_any.mp hr0 with
      | tuple hr =>
        congr 1
        clear hr0
        induction hvs generalizing ws with
        | nil => cases hr; rfl
        | cons hv _ ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hTs
          cases hr with
          | cons h1 h2 => rw [ih hTs.2 _ h2, any_prim (vk_any.mpr h1) (witV0_prim hv)]
      | prim _ => rfl
      | @kind k _ _ hk _ h =>
        cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
        · cases vk_data.mp h
        · simp [VK] at h
        · simp [VK] at h
    | none =>
      refine ⟨Ts.map dflt, ?_, tup_dflt (List.all_eq_true.mp hTs)⟩
      have hlw := laVal.eq_def cd R r L bs AW' q
      simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
        ite_false] at hlw
      exact hlw
  · simp only [List.any_eq_false, beq_iff_eq] at hng
    exact absurd hqe (hng q' hq')
  · rw [hpq] at h; cases h
  · rw [hT] at h; simp [witFnKind] at h
  · rw [hψq] at h; cases h

/-- The value `laVal` that the query passes for a witness of function values that a lambda captures is
the code of a function value of its type: the witness, or, where the quantifier has none, one that
`0` is the code of. -/
theorem laVal_fnWit {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} [PerLink O R L] {bs : List Binding} {AW AW' : List (Id × Value)}
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    (hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW)
    (hW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L))
    {q : Id × Id} {T : Ty} {g : Id} (hψq : L.ψ.lookup q.1 = none) (hpq : L.pre q.2 = none)
    (hwq : (L.wkeys R).lookup q.2 = some T) (hk : witFnKind (L.wits R) T = some (.code g))
    (hd : witOk R L q.2 = true ∨ L.qfn R T = some g)
    (hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) :
    ∃ w, Has (L.sig R).kinds (CodeTy O R L) (.code g) w ∧
      VK (L.sig R).cmap (codesT O R.program cd) (.code g) w (laVal cd R r L bs AW' q)
        (linkCT O cd R L) := by
  have hS := (witFnKind_shape hk).1
  have hlw := laVal.eq_def cd R r L bs AW' q
  cases hA : AW.lookup q.2 with
  | some v =>
    obtain ⟨hwv, hr, -⟩ := hAWv _ _ _ hA hwq hm
    have hek : (L.wits R).ek T = none := by
      rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact (L.wits R).ek_fn _ _
      · exact (L.wits R).ek_pi _ _
    have hct : L.witCodeTy R q.2 = T := by simp [Link.witCodeTy, hwq]
    obtain ⟨ps, b, e, hv⟩ := awit_clo hO hTW hS hwv
    have hvr := (hr hek).2.resolve_right fun ⟨_, _, h⟩ => by rw [hv] at h; simp [CollV] at h
    simp only [hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none, Bool.false_eq_true,
      ite_false, witLow_none hek] at hlw
    have hdf := df_witFn (cd := cd) (K := (L.sig R).ctors) (O := O) (v := v) hwq hk
    rw [hct] at hdf
    refine ⟨v, .code ?_, ?_⟩
    · obtain ⟨vars, ht⟩ := awit_fn_has hS hek hwv
      exact hW.fns T g hk vars v ht
    · rw [hlw]
      exact vk_of_vr_df codesT_plain (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e })
        (sig_plain L R) (fun _ _ h => h) rfl hvr (.code ⟨ps, b, e, hv⟩) hdf
  | none =>
    rcases hd with hd | hd
    · obtain ⟨v, hv⟩ := hAWadt _ hd
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    · obtain ⟨u, -, hH, hV⟩ := qfn_code hO hTW hC hd (.Env [] []) (dfltCode cd R T) rfl
      have h0 : laVal cd R r L bs AW' q = .IntV (dfltCode cd R T) := by
        simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
          ite_false] at hlw
        rw [hlw]
        rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [hk]
      exact ⟨u, hH, h0 ▸ hV⟩

/-- The function values of the lambdas of `S` with the lets of `LSig.lamDefs` around them
(`letsFn`), in the values of the variables that they capture: the lets can be moved into the lambda,
and, whether they have values or not, the function values are of the kind of the lambda, and the graph
of the constant of the lambda gives their lowerings. -/
def LiftOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (G : Graph) (O : Oracle)
    (Ps : Program) : Prop :=
  ∀ c ps b k, S.lams c = some (ps, b, k) → letsIn ps (S.lamDefs c) = true ∧
    ∀ vs ws, List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV CT S C Cd c p.1 w v) (S.lamArgs c) ws →
    Has S.kinds Cd k (letsFn O Ps (S.lamDefs c) ps b vs) ∧
      ∃ v', VK S.cmap C k (letsFn O Ps (S.lamDefs c) ps b vs) v' CT ∧
        ∃ gc, G c = some gc ∧ gc ws = .Ok v'

/-- `LamVar`, for all values that the captured variables may have: at any values `ws'` of the query that
the equality of the semantics finds the same as its own, `ws`, and any values of the input that are
lowered to these, the code of the variable is that of the closure of the lambda. -/
def LamVarAll (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (kd : Id → LK) (val : Int → Value)
    (code : List Value → Int) (bs' : List Binding) (c : Id) (ps : List Param) (b : Expr) (h : Id)
    (as : List (Id × Id)) : Prop :=
  LamVar S C Cd CT kd val code bs' c ps b h as ∧
  ∀ vs ws ws', List.Forall₂ (fun p v => lookup_var bs' p.2 = .Ok v) as ws →
    List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧ CapVal S C Cd CT kd p.1 w v) as ws' →
    ws'.map canonD = ws.map canonD →
    ∃ B, codesAt CT h C (code ws) = some B ∧
      B (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) ∧
      Cd h (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b)))

/-- The variables of the query that name lambdas of the link have the codes of closures of these
lambdas, or the closures that apply these codes, as `val` gives them (`Inox.Lowered.LamVar`), where
the variables that they capture are free in them, and the query has the variables that these are
read from. -/
theorem lamVar_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] {G : Graph}
    {Pq : Program} {bs bs' : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool}
    {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg WD y))
    (hEnv : EnvOk G O Pq (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCs : ClassCodes O R.program cd)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hρ : ∀ x y k, L.ctx R x = some (.Variable y, k) → L.pre y = some x ∧
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k)
    (hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW)
    (hW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L))
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
      (AW ++ AWg).lookup y = AW.lookup y)
    (hLift : LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) G O R.program)
    {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value}
    (hlk : (L.sig R).lams c = some (ps, b, k)) (hld : L.ld.lookup c = none)
    (hcd : ∀ v, Has (L.sig R).kinds (CodeTy O R L) k v → CodeTy O R L h v)
    (hdec : ∀ i e, VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (val i) (linkCT O cd R L) →
      ∃ B, codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B ∧ B (.ClosureV ps b e))
    (hgr : G c = some fun ws =>
      .Ok (val (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst) ws)))
    (hqc : lookup_var bs' c = .Ok (val (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)
      (((L.la.lookup c).getD []).map (laVal cd R r L bs (AW ++ AWg))))))
    (hwit : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p)
    (hnd : (((L.la.lookup c).getD []).map Prod.fst).Nodup)
    (hfr : ∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) :
    LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c) val
      (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
      ((L.la.lookup c).getD []) := by
  generalize has : (L.la.lookup c).getD [] = as at *
  -- the captured variables have values in the input, of which the query has the lowerings
  have hval : ∀ p ∈ as, ∃ w, lookup_var bs' p.2 = .Ok (laVal cd R r L bs (AW ++ AWg) p) ∧
      LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w
        (laVal cd R r L bs (AW ++ AWg) p) := by
    intro q hq
    rcases hwit q hq with ⟨hcg, -, hw1⟩ |
      ⟨g0, -, -, hψq, hcg, hf, -, -, hpq, hwq, hk, hd, T', hTq⟩ |
      ⟨g0, -, -, hψq, -, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
    · have hψq := Link.capG_none hcg
      obtain ⟨hng, hco⟩ := (hfr q hq).2
      -- the query has the value of the variable, and the lowering of that of the input
      have hl : lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
        rcases hw1 with ⟨hpq, ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ | ⟨hpq, hTk, T, hTq⟩
        · rw [hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩),
            queryVal_laVal_wit hψq hpq hwq (hAWw _ _ hwq)]
        · simp only [List.any_eq_false, beq_iff_eq] at hng
          exact absurd hqe (hng q' hq')
        · rw [hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩),
            queryVal_laVal_pre (AW' := AW ++ AWg) hψq hpq]
      have hco := (Bool.or_eq_true ..).mp hco
      rcases hco with hco | hco
      swap
      · -- a tuple of the input that the query passes as a value of a datatype
        simp only [Bool.and_eq_true] at hco
        obtain ⟨-, hco⟩ := hco
        split at hco
        swap
        · cases hco
        next y k hctx =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hco
        obtain ⟨rfl, hk⟩ := hco
        have hk := LK.eqB_eq _ _ hk
        obtain ⟨w, -, hH, v', hvk, hev⟩ := hEnv _ _ _ hctx
        have hev := hev (max B0 1) (le_max_left _ _)
        simp only [fevalA, env_vars] at hev
        rw [hl] at hev
        have hkk : (L.sig R).lamKind c q.1 = k := by
          rw [hk]; simp only [Link.sig, hcg]
        simp only [LamArgV, hkk]
        exact ⟨w, by rw [hl, Result.Ok.inj hev], hH, Result.Ok.inj hev ▸ hvk⟩
      have htd : L.ltd.lookup q.1 = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hco; exact hco.1
      have hk : (L.sig R).lamKind c q.1 = argK L.τ (L.ds R) (L.cg R) (L.ltTy c q.1) := by
        simp only [Link.sig, hcg, htd, tdK_none]
      simp only [LamArgV, hk]
      simp only [htd, Option.isNone_none, Bool.true_and, hψq, hcg, Option.isSome_none,
        Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hco
      rcases hco with ⟨hek, hcd⟩ | hco
      · obtain ⟨w, h2, h3⟩ := laVal_has (Cd := CodeTy O R L) hO codesT_plain (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ h => codeTy_clo h) hTW hbsT hAWv hAWd hAWw
          (hwit q hq) hcg hng hek hcd (fun w hpq hw hcd => by
          have hTk : R.vars.lookup q.1 = some (L.ltTy c q.1) := by
            rcases hw1 with ⟨h, -⟩ | ⟨-, h, -⟩
            · rw [hpq] at h; cases h
            · exact h
          exact laVal_pre_vr hl' hEnv hρ hTk hek hcd hψq hpq hw)
        rw [argK_of_eqKind hek]
        exact ⟨w, hl, h2, h3⟩
      split at hco
      · next hpq =>
        split at hco
        · next Ts hT =>
          obtain ⟨vs, hv, hvs⟩ := laVal_tuple (bs := bs) hAWv hAWw (hwit q hq) hψq hpq hng hT hco
          rw [hv] at hl
          rw [hT, hv]
          exact ⟨.TupleV vs, hl, kept_tuple (K := (L.sig R).cmap) hco hvs⟩
        · cases hco
      split at hco
      swap
      · cases hco
      next a k hctx =>
      split at hco
      swap
      · cases hco
      next y hca =>
      obtain rfl : y = q.2 := by simpa using hco
      obtain ⟨w, -, hH, v', hvk, hev⟩ := hEnv _ _ _ hctx
      have hev := hev (max B0 1) (le_max_left _ _)
      rcases Inox.Lowered.capAt_spec hca with ⟨rfl, rfl⟩ | ⟨n, hkn, rfl, rfl⟩
      · simp only [fevalA, env_vars] at hev
        rw [hl] at hev
        rw [Result.Ok.inj hev]
        exact ⟨w, by rw [hl, Result.Ok.inj hev], hH, hvk⟩
      · cases hH with
        | bv hb =>
          rw [vk_prim_eq hvk rfl] at hev
          obtain ⟨w', x', he, hev⟩ := Inox.Lowered.toSigned_inv hev
          cases he
          simp only [fevalA, env_vars] at hev
          rw [hl] at hev
          rw [hkn, Result.Ok.inj hev]
          exact ⟨_, by rw [hl, Result.Ok.inj hev], .sbv hb, _, rfl, rfl, hb⟩
    · have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
        List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
      have hl : lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
        rw [hl' q.2 hm, queryVal_laVal_wit hψq hpq hwq (hAWw _ _ hwq)]
      obtain ⟨w, hH, hV⟩ := laVal_fnWit (bs := bs) hO hTW hCs hAWv hAWw hAWadt hW hψq hpq hwq hk hd hm
      have hk : (L.sig R).lamKind c q.1 = .code g0 := by simp only [Link.sig, hcg, hf]
      simp only [LamArgV, hk]
      exact ⟨w, hl, hH, hV⟩
    · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
      obtain ⟨y, hy⟩ : ∃ y, L.ρ.lookup q.1 = some y := by
        unfold Link.pre at hpq
        obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hpq
        obtain ⟨y, hy, -⟩ := lookup_of_mem (List.mem_of_find?_eq_some hz)
        exact ⟨y, by rw [← hz1]; exact hy⟩
      have hk : (L.sig R).lamKind c q.1 = match L.fnT.lookup g0 with
          | some n => .fn g0 n
          | none => .code g0 := by
        simp only [Link.sig, Link.capG_some hψq]
        cases L.fnT.lookup g0 <;> rfl
      have hctx : L.ctx R q.1 = some (.Variable y, (L.sig R).lamKind c q.1) := by
        rw [hk]
        simp only [Link.ctx, hy, hT, hfT, hψq, ite_true]
        cases L.fnT.lookup g0 <;> rfl
      obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
      obtain ⟨w, hw, hhas, v', hvk, hev⟩ := hEnv _ _ _ hctx
      have hev := hev (max B0 1) (le_max_left _ _)
      simp only [env_vars] at hw
      have hqv : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg WD z =
          laVal cd R r L bs (AW ++ AWg) q := by
        intro z hz
        simp only [queryVal, hz, hT, hw, hfT, ite_true, hψq, laVal, Option.isSome_some]
      have hv' : v' = laVal cd R r L bs (AW ++ AWg) q := by
        have h1 := hev
        simp only [fevalA, env_vars] at h1
        rw [hl' y hym, hqv y hpy] at h1
        exact (Result.Ok.inj h1).symm
      subst hv'
      exact ⟨w, by rw [hl, hqv _ hpq], hhas, hvk⟩
  have : Nonempty Value := ⟨.UnitV⟩
  choose! wf hwf using hval
  -- the closure of the captured values
  have hF2 := forall₂_of_map (P := fun p w => w = wf p) wf as fun _ _ => rfl
  have hlu : ∀ p ∈ as, lookup_var (capEnv ps b (as.map Prod.fst) (as.map wf)) p.1 =
      .Ok (wf p) := by
    intro p hp
    obtain ⟨w, rfl, hw⟩ := lookup_zipB hF2 hnd p hp
    rw [capEnv, Inox.Canon.lookup_sort_trim (hfr p hp).1]
    exact hw
  have hds : (L.sig R).lamDefs c = [] := by simp only [Link.sig, hld, Option.getD_none]
  have hcap : capture (.Env [] (capEnv ps b (as.map Prod.fst) (as.map wf))) (.Lambda ps b) =
      .Env [] (capEnv ps b (as.map Prod.fst) (as.map wf)) :=
    Inox.FMono.capture_idem (.Env [] (zipB (as.map Prod.fst) (as.map wf))) (.Lambda ps b)
  have hla : (L.sig R).lamArgs c = as := has
  obtain ⟨hhas, v', hvk, gc, hgc, hgv⟩ := (hLift c ps b k hlk).2
    (capEnv ps b (as.map Prod.fst) (as.map wf)) (as.map (laVal cd R r L bs (AW ++ AWg)))
    (by rw [hla]; exact forall₂_of_map _ as fun p hp => ⟨wf p, hlu p hp, (hwf p hp).2⟩)
  rw [hds, letsFn_nil hO, hcap] at hhas hvk
  rw [hgr] at hgc
  cases hgc
  cases hgv
  obtain ⟨B, hj, hB⟩ := hdec _ _ hvk
  refine ⟨⟨_, as.map (laVal cd R r L bs (AW ++ AWg)), B, hqc, hj, hB, hcd _ hhas,
    forall₂_of_map _ as fun p hp => ⟨_, hlu p hp, (hwf p hp).1, (hwf p hp).2⟩⟩,
    fun vs1 ws ws' h1 h2 h3 => ?_⟩
  obtain rfl : ws = as.map (laVal cd R r L bs (AW ++ AWg)) := by
    have h4 := forall₂_of_map (P := fun p v => lookup_var bs' p.2 = .Ok v)
      (laVal cd R r L bs (AW ++ AWg)) as fun p hp => (hwf p hp).1
    revert h1 h4
    generalize as.map (laVal cd R r L bs (AW ++ AWg)) = us
    clear * -
    intro h1 h4
    induction h1 generalizing us with
    | nil => cases h4; rfl
    | cons h _ ih =>
      cases h4 with
      | cons h' hr => rw [h] at h'; cases h'; rw [ih _ hr]
  obtain ⟨hhas1, v1, hvk1, gc1, hgc1, hgv1⟩ := (hLift c ps b k hlk).2 vs1 ws' (by rw [hla]; exact h2)
  rw [hds, letsFn_nil hO] at hhas1 hvk1
  rw [hgr] at hgc1
  cases hgc1
  cases hgv1
  have hdecs : ∀ {fs : List (Value → Value)} {us us' : List Value},
      (∀ f ∈ fs, ∀ v v', canonD v = canonD v' → f v = f v') → us'.map canonD = us.map canonD →
      decArgs fs us' = decArgs fs us := by
    clear * -
    intro fs
    induction fs with
    | nil => intros; simp only [decArgs]
    | cons f fs ih =>
      intro us us' hf h
      cases us <;> cases us' <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq] at h
      · rfl
      · simp only [decArgs]
        rw [hf f (.head _) _ _ h.1, ih (fun g hg => hf g (.tail _ hg)) h.2]
  have hc : L.lcCode O cd R c ps b h (as.map Prod.fst) ws' =
      L.lcCode O cd R c ps b h (as.map Prod.fst) (as.map (laVal cd R r L bs (AW ++ AWg))) := by
    simp only [Link.lcCode]
    rw [hdecs (fun f hf v v' hv => ?_) h3]
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hf
    exact dec_congr hv
  rw [hc] at hvk1
  obtain ⟨B1, hj1, hB1⟩ := hdec _ _ hvk1
  exact ⟨B1, hj1, hB1, hcd _ hhas1⟩

/-- A proposition or a call under assumptions has no applications of the function values of the query at
Boolean literals that `boolAppsT` reads. -/
theorem boolAppsT_of_qchain {q : Expr} (h : qchain q = true) : Inox.Bridge.boolAppsT q = [] := by
  cases q <;> simp_all [qchain, Inox.FMono.propForm, Inox.Bridge.boolAppsT, Inox.Bridge.boolApps]

/-- Whether Inox types the values of the variable `x` of the input, of the type `T`, at the erasure of `T`: its type
has no refinements, or its values are function values that terminate at the arguments of their types. -/
def givenTy (R : InputRead) (x : Id) (T : Ty) : Bool :=
  isFnTy T && !R.loose T || ebeq (R.tyOf x T) (erase T)

/-- The variables of the input have values in `bs` of their types as Inox types them, where `givenTy` says so. -/
def VarsGiven (O : Oracle) (R : InputRead) (bs : List Binding) : Prop :=
  ∀ x T, R.vars.lookup x = some T → givenTy R x T = true → ∃ v, lookup_var bs x = .Ok v ∧
    ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true

/-- What the link theorem gives of the lambdas of the link: the link `L` is `L0` with or without
its refinements of results, at some values `inBs` of the input, the lowering of the expressions of
the input by `L` is right in the graph `G` (`Inox.Lowered.LinkSim`), the variables of the query that
stand for those of the input have the values that these are lowered to, and the variables of the query that name lambdas of `Link.lc`
have the codes of closures of these (`Inox.Lowered.LamVar`), and those that name lambdas of
`Link.lm` the closures that apply such codes, at the values `vs` of the variables of the query. The
graph answers the calls of these variables with their values (`names`). Those that name lambdas that the semantics
types by what the constraints say are codes of values of these types (`inLams`). The instances that the steps of
the simplifications read are among some that Inox accepts (`steps`). The values of the variables of the input are of
their types as Inox types them (`given`). -/
structure LamsLinked (O : Oracle) (R : InputRead) (r : TermSteps) (L0 L : Link) (G : Graph)
    (vs : List Value) : Prop where
  link : ∃ Bs, L = Link.withInBs { L0 with ur := [] } Bs ∨ L = (L0.withRefs R r).withInBs Bs
  steps : ∀ e, GTSub R.program (R.stepGt e)
  sim : LinkSim noGraph G O (linkProgram R r L0) R.program (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) (linkCT O (linkCd O R.program) R L)
  apps : ∀ h ks k, (L.sig R).apps h = some (ks, k) →
    AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program (linkCd O R.program))
      (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k
  lifts : LiftOk (linkCT O (linkCd O R.program) R L) (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) G O R.program
  env : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∃ bsI B0, EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds
      (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs) (linkCT O (linkCd O R.program) R L)
  vars : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVarAll (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        .IntV (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])
  varsFn : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVarAll (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        (mkClo h (Inox.Lowered.fnParams ps.length))
        (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])
  names : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
      vs = .Ok bs →
    Inox.Subst.ConstsOk G (L.lmArgsW false) bs
  inLams : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
      vs = .Ok bs → ∀ c h T, inLamOk R r L0 c h T = true →
    ∃ v v', lookup_var bs c = .Ok v' ∧ O.has_type R.program (.Env [] []) v T = true ∧
      VK (L0.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code h) v v' (linkCT O (linkCd O R.program) R L0)
  given : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∃ bsI B0, EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds
      (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs) (linkCT O (linkCd O R.program) R L) ∧ VarsGiven O R bsI

/-- What a solution of the input gives of the query, without the facts that the check doesn't
cover: the
graph `G` is that of a link `L` that `linkCheckAt` accepts. -/
def LinkModelBase (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    WitsW G O R r L0 (Env.Env [] bs)) ∧
  (∃ L, linkCheckAt R r L = true ∧
    G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph (L0.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L0.outer)
        (Inox.TypedTerms.witGroups R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L0 G)) ∧
    LamsLinked O R r L0 L G vs) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-! ## Witnesses with failures at the link

The query reads two function variables of the input as closures `mkClo h ps j` of the codes `j` of
their values, which the function `h` of the graph applies by the function value of the code, and
variables of the input at which these differ (`Link.dw`, `WitFIn`) as the lowerings of their values.
At the kinds of the parameters and at results of a kind whose equality the lowering keeps
(`witFOk`), the closures differ there as `WitVF` asks (`witF_apps`). -/

/-- The graph of the link answers the applications of the function values that the function `h` is
called for exactly where these have values. -/
theorem appsBoth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) (hnq : L.quots = none)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    {h : Id} {ks : List LK} {k : LK} (hk : (L.sig R).apps h = some (ks, k)) :
    AppsBoth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) h ks k := by
  intro w hw j B hj hb xs xs' hxs hvr
  obtain ⟨gg, hgg, -, hex⟩ := app_link_ex hO hCC hTW hψ hψr hgt hwa hnq hK hk hw hj hb hxs hvr
  refine ⟨gg, hgg, hex.1, fun n v hv => ?_⟩
  obtain ⟨hv1, v', hv', gg', hgg', hq'⟩ :=
    app_link_sem hO hTW hCC rfl hdm hψ hψr hgt hwa hnq hK hDE h ks k hk w hw j B hj hb xs xs' hxs hvr n v hv
  rw [hgg] at hgg'
  cases hgg'
  exact ⟨hv1, v', hv', hq'⟩

/-- The values of the variables of `witArgsOk` are of the kinds `ks`, and those of the variables of
the query are their lowerings. -/
theorem witArgsOk_spec {R : InputRead} {L : Link} {G : Graph} {O : Oracle} {P : Program}
    {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {CT : DCodes} {bs bs' : List Binding}
    (hEnv : EnvOk G O P K C T Cd 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT) :
    ∀ {ks : List LK} {ys : List Id} {xs : List Value}, witArgsOk (L.ctx R) ks ys = true →
      List.Forall₂ (fun y x => lookup_var bs y = .Ok x) ys xs →
      ∃ xs', List.Forall₂ (fun y x => lookup_var bs' y = .Ok x) ys xs' ∧ xs'.length = ks.length ∧
        Has T Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs xs' CT
  | [], [], _, _, h => by cases h; exact ⟨[], .nil, rfl, .tupleNil, by simp [VKs]⟩
  | k :: ks, y :: ys, _, hc, h => by
    cases h with
    | @cons _ x _ xs hx hxs =>
    simp only [witArgsOk, Bool.and_eq_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨xs', h1, h2, h3, h4⟩ := witArgsOk_spec hEnv hc2 hxs
    split at hc1
    · next y' k' hy =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      obtain ⟨rfl, hs⟩ := hc1
      obtain ⟨v, hv, hk, v', hvk, hf⟩ := hEnv _ _ _ hy
      simp only [env_vars] at hv
      rw [hx] at hv
      cases hv
      have hf0 := hf 0 (le_refl _)
      simp only [fevalA, env_vars] at hf0
      exact ⟨v' :: xs', .cons hf0 h1, by simp [h2], .tupleCons (has_sub hs hk) h3, by
        simp only [VKs]; exact ⟨vk_sub hs hvk, h4⟩⟩
    · next y' w hy =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      obtain ⟨rfl, hs⟩ := hc1
      obtain ⟨v, hv, hk, v', hvk, hf⟩ := hEnv _ _ _ hy
      simp only [env_vars] at hv
      rw [hx] at hv
      cases hv
      have hf0 := hf 0 (le_refl _)
      cases hk with
      | bv hb =>
      simp only [VK] at hvk
      simp only [fevalA, env_vars] at hf0
      obtain ⟨-, rfl⟩ := hvk
      split at hf0
      · next a ha =>
        split at hf0
        · cases hf0
          exact ⟨_ :: xs', .cons ha h1, by simp [h2], .tupleCons (has_sub hs (.sbv hb)) h3, by
            simp only [VKs]; exact ⟨vk_sub hs ⟨_, rfl, rfl, hb⟩, h4⟩⟩
        · cases hf0
      · cases hf0
      · cases hf0
    · cases hc1
  | [], _ :: _, _, hc, _ | _ :: _, [], _, hc, _ => by simp [witArgsOk] at hc

/-- The value `v'` that a function value is lowered to at the kind `k` has the code `j`. -/
def codeVal : LK → Value → Int → Prop
  | .fn h _, v', j => ∃ ps, v' = mkClo h ps j
  | .code _, v', j => v' = .IntV j
  | _, _, _ => True

/-- The results of the type `T` of applications of function values are codes. -/
theorem isCode_app {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {L : Link} {C : Codes} {D : List Data} {g : Id} {Ts : List Ty}
    {U T : Ty} (hg : L.appTy R g = some (.FunctionType Ts U)) (hU : isFunArrow U = true)
    (hT : erase U = erase T) {gg : List Value → Result Value} {vs : List Value} {v : Value}
    (hgg : appGraph cd O R L C D g = some gg) (hv : gg vs = .Ok v) : IsCode cd O R.program T v := by
  obtain ⟨As, B, rfl⟩ : ∃ As B, U = .FunctionType As B := by
    cases U <;> first | exact ⟨_, _, rfl⟩ | cases hU
  simp only [appGraph, hg, Option.some.injEq] at hgg
  subst hgg
  -- the code of the value of the application
  have key : ∀ {u}, appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
      (L.argTyped R) (L.argsW cd O R C Ts) Ts (.FunctionType As B) vs = .Ok u →
      ∃ w, CVal O R.program (erase T) w ∧ u = .IntV (cd (.FunctionType As B) w) := by
    intro u hu
    obtain ⟨j, xs', rfl⟩ : ∃ j xs', vs = .IntV j :: xs' := by
      unfold appFun at hu
      split at hu
      · exact ⟨_, _, rfl⟩
      · cases hu
    obtain ⟨w, r, xs, hw, -, -, hr, -, rfl, hxs, -⟩ := appFun_okA hu
    have hwt := hw.2
    simp only [erase] at hwt
    have ht : CVal O R.program (erase (.FunctionType As B)) r :=
      SelfT.val (results_self (worlds_world hO hTW) hwt.selfT (trl_of_forall hxs) hr.choose_spec)
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure (O := O) (R := R) (T := .FunctionType As B) ⟨rfl, ht.1⟩
    refine ⟨_, hT ▸ ht, ?_⟩
    simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
  cases hf : fnRes L.fg (.FunctionType As B) with
  | none =>
    rw [hf] at hv
    obtain ⟨w, hw, rfl⟩ := key hv
    exact ⟨_, w, hT, hw, .inl rfl⟩
  | some p =>
    obtain ⟨h, n⟩ := p
    rw [hf] at hv
    simp only [wrapF] at hv
    split at hv
    · next j hj =>
      cases hv
      obtain ⟨w, hw, he⟩ := key hj
      cases he
      exact ⟨_, w, hT, hw, .inr ⟨_, _, rfl⟩⟩
    · next hn =>
      obtain ⟨w, hw, rfl⟩ := key hv
      exact absurd hv (hn _)

/-- The query reads, at the values `bs'` of its variables, the expressions of function values that
the link lowers to variables (`sideLow`) at the values `bs` of the variables of the input: each such
variable is the lowering of the value of its expression, a closure of the parameters `fnParams`, or a
code, with the code of this value (`sideCode`), and those of `codeLeaf` are codes. The other expressions of the query that the link lowers
expressions of the input to are lowerings of their values. -/
def SideRead (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (Pq : Program) (bs bs' : List Binding) : Prop :=
  (∀ {e : Expr} {y h : Id} {k : LK}, (k = .code h ∨ ∃ n, k = .fn h n) →
    lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L (.Variable y)) k = true →
    sideCode R L h k e y = true →
    fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
    ∀ (fuel : Int) v, feval noGraph O R.program fuel (.Env [] bs) e = .Ok v →
      ∃ v', lookup_var bs' y = .Ok v' ∧ Has (L.sig R).kinds (CodeTy O R L) k v ∧
        VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
        (L.jfTy (erase (L.dTy R h)) = true → codeVal k v' (cd (L.dTy R h) v))) ∧
  (∀ {y : Id} {v : Value},
    fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
    lookup_var bs' y = .Ok v → ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length) ∧
  (∀ {y : Id} {T : Ty} {v : Value},
    codeLeaf R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) T (.Variable y) = true →
    lookup_var bs' y = .Ok v → IsCode cd O R.program T v) ∧
  ∀ {e e' : Expr} {k : LK}, lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L e') k = true →
    ∀ (fuel : Int) v, feval noGraph O R.program fuel (.Env [] bs) e = .Ok v →
      ∃ m v', feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m (.Env [] bs') e' = .Ok v' ∧
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
        VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L)

/-- The values of the expressions of `codeLeaf` are codes. -/
theorem SideRead.codeLeaf {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} {Pq Pq' : Program}
    {bs bs' bsX : List Binding} (hS : SideRead cd O R r L Pq bs bs')
    (hX : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bsX y = lookup_var bs' y) {T : Ty} {e' : Expr} {m : Int} {v : Value}
    (h : codeLeaf R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) T e' = true)
    (hv : feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq' m (.Env [] bsX) e' = .Ok v) :
    IsCode cd O R.program T v := by
  have h0 := h
  unfold Inox.Joined.codeLeaf at h
  split at h
  · next y =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨T0, hT0⟩ := Option.isSome_iff_exists.mp h.1
    simp only [fevalA, env_vars] at hv
    rw [hX y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hT0, rfl⟩)] at hv
    exact hS.2.2.1 h0 hv
  · next g args =>
    split at h
    · next Ts U hg =>
      simp only [Bool.and_eq_true] at h
      have hgg : ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg := by
        simp only [appGraph, hg]; exact ⟨_, rfl⟩
      obtain ⟨gg, hgg⟩ := hgg
      simp only [fevalA] at hv
      split at hv
      · rw [fcallA] at hv
        split at hv
        · cases hv
        · rw [hgg] at hv
          exact isCode_app hO hTW hg h.1 (Inox.Lowered.tyEq_eq _ _ _ h.2) hgg hv
      · cases hv
      · cases hv
    · cases h
  · cases h

end Inox.Joined
