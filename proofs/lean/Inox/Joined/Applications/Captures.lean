/- Copyright 2009-2026 EPFL, Lausanne -/
module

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
public import Inox.Joined.PredVals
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
/-- The bindings of the variables `xs` to the values `ws`, in order. -/
def zipB (xs : List Id) (ws : List Value) : List Binding :=
  (xs.zip ws).map fun (x, w) => .Binding x w

/-- The environment that the closures of the lambda of the parameters `ps` and the body `b` of
the link capture, where its variables `xs` have the values `ws`: the bindings of its free
variables, in the order of their names (`capture`). -/
def capEnv (ps : List Param) (b : Expr) (xs : List Id) (ws : List Value) : List Binding :=
  sort_bindings (trim_vars (.Lambda ps b) [] (zipB xs ws))

/-- The code of a function value at a type of the erasure of that of a dispatcher is one of its
codes. -/
theorem codesAt_cd {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {CT : DCodes}
    (hCT : L.Takes R cd CT) {h : Id} {T : Ty} (hT : erase T = erase (L.dTy R h)) (v : Value) :
    ∃ B, codesAt CT h (codesT O R.program cd) (cd T v) = some B ∧ B v :=
  let ⟨_, hj, hb⟩ := codesT_code cd T v
  codesAt_mk hj hb (hCT _ _ v hT)

/-- The codes of the function values of the input in the link: the classes of values related
to themselves at the erasure of the type at which they are taken (`chainCodeT`). -/
noncomputable def linkCd (O : Oracle) (P : Program) : Ty → Value → Int :=
  fun T => chainCodeT O P (erase T)

/-- Each function value has one code at each dispatcher of the link of whose type the query
quantifies over no function values, and the datatypes of `Link.oneList` hold function values of these
only. -/
theorem oneCode_link {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hC : ClassCd O R.program cd) :
    Inox.Lowered.Own.OneCode (L.oneAt R) (L.oneList R).contains (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) := by
  obtain ⟨-, c, rfl, -⟩ := hC
  have key : ∀ {h j v B}, L.oneAt R h = true → codesAt (linkCT O (fun T => c (erase T)) R L) h
      (codesT O R.program fun T => c (erase T)) j = some B → B v → c (erase (L.dTy R h)) v = j := by
    intro h j v B hq hB hv
    have hqf : L.jfTy (erase (L.dTy R h)) = false := by simpa [Link.oneAt] using hq
    simp only [codesAt, codesT, Option.map_some, Option.some.injEq] at hB
    subst hB
    have := hv.2
    simp only [linkCT, hqf, Bool.false_eq_true, false_and, or_false, decide_eq_true_eq] at this
    obtain ⟨T, hT, h⟩ := this
    rwa [hT] at h
  refine ⟨fun h hq v j j' B B' h1 h2 h3 h4 => (key hq h1 h2).symm.trans (key hq h3 h4),
    fun c s tps ks hk hs => ?_⟩
  rw [Inox.Lowered.Own.codesIns_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := Inox.Lowered.Own.codesIn (L.oneAt R)) hs).2

/-- The function values inside the values of any kind are of some dispatcher. -/
theorem codesIn_all : ∀ k : LK, Inox.Lowered.Own.codesIn (fun _ => true) (fun _ => true) k = true
  | .mset _ e => by simp only [Inox.Lowered.Own.codesIn, codesIn_all e]
  | .mmap _ _ k w => by simp only [Inox.Lowered.Own.codesIn, codesIn_all k, codesIn_all w, Bool.and_self]
  | .tuple ks | .tupd _ ks => by simp only [Inox.Lowered.Own.codesIn, codesIns_all ks]
  | .code _ | .fn _ _ | .data _ | .any | .prim | .int | .bool | .real | .str | .char | .unit | .rm
  | .bv _ _ | .sbv _ | .fp _ _ | .wrap _ | .truth => by simp only [Inox.Lowered.Own.codesIn]
where
  /-- `codesIn_all` of each kind. -/
  codesIns_all : ∀ ks : List LK,
      Inox.Lowered.Own.codesIns (fun _ => true) (fun _ => true) ks = true
    | [] => rfl
    | k :: ks => by simp only [Inox.Lowered.Own.codesIns, codesIn_all k, codesIns_all ks, Bool.and_self]

/-- Each function value has one code of its own at each dispatcher of the link, whatever the query
quantifies over. -/
theorem oneCode_own {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hC : ClassCd O R.program cd) :
    Inox.Lowered.Own.OneCode (fun _ => true) (fun _ => true) (L.sig R).cmap (codesT O R.program cd)
      (ownCT cd R L) := by
  obtain ⟨-, c, rfl, -⟩ := hC
  have key : ∀ {h j v B}, codesAt (ownCT (fun T => c (erase T)) R L) h
      (codesT O R.program fun T => c (erase T)) j = some B → B v → c (erase (L.dTy R h)) v = j := by
    intro h j v B hB hv
    simp only [codesAt, codesT, Option.map_some, Option.some.injEq] at hB
    subst hB
    have := hv.2
    simp only [ownCT, decide_eq_true_eq] at this
    obtain ⟨T, hT, h⟩ := this
    rwa [hT] at h
  refine ⟨fun h _ v j j' B B' h1 h2 h3 h4 => (key h1 h2).symm.trans (key h3 h4), fun _ _ _ _ _ _ => ?_⟩
  exact codesIn_all.codesIns_all _

theorem classCd_link {O : Oracle} (hO : O.SoundRest) {P : Program} [EvalAdmits (.admitted O P) P] : ClassCd O P (linkCd O P) := classCd_chain hO

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The type of the interpretation of the uninterpreted function `f` at the type arguments `θ`,
at which its code is taken. -/
def interpTy (R : InputRead) (f : Id) (θ : List Ty) : Ty :=
  tyAt ((R.unintTparams f).zip θ) (R.unintTy f)

/-- What the classes by results need of the link: the semantics gives its types to the values of the
classes (`ResultsOk`), these are the values of the types of the functions that apply function values, or
the types are ones whose function values needn't terminate and are the same as themselves as functions (`selfFn`),
and the relation of the classes speaks of the types of the variables that lambdas capture. -/
class PerLink (O : Oracle) (R : InputRead) (L : Link) : Prop where
  res : ByResults.on → ResultsOk O R.program
  app : ByResults.on → ∀ g T, L.appTy R g = some T →
    (toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∨
      selfFn R.loosePats R.ctors R.sorts (erase T) = true) ∧ perTy R.program (erase T) = true
  looses : ByResults.on → ByResults.looses = R.loosePats
  cap : ByResults.on → ∀ c x T, L.laTy R c x = some T → perTy R.program (erase T) = true
  var : ByResults.on → ∀ x T, R.vars.lookup x = some T → (L.fk R T).isSome = true →
    toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∧
        (R.tyOf x T = erase T ∨ isFnTy (R.tyOf x T) = true ∧ totalFnTy R.detTy (R.tyOf x T) = true) ∨
      (selfFn R.loosePats R.ctors R.sorts (erase T) = true ∨ L.kfIn R = true ∧ R.innerOk (R.tyOf x T) = true) ∧
        perTy R.program (erase T) = true
  /-- where functions are partial, no typing symbol guards the results of an uninterpreted function -/
  tot : ByResults.on → R.total = true ∨ ∀ p ∈ L.υ, L.uguardOf R p.1 = none
  quant : L.qt = true → ByResults.on
  mono : ByResults.on → ∀ f θ, L.θs.lookup f = some θ →
    L.qfTy (erase (interpTy R (L.fn f) θ)) = false
  qtOn : ByResults.on → L.qt = true
  full : ∀ T, erase T = T → ByResults.full T = true → InfT O R.program T ∧
    (dfltV R.ctors R.sorts T).isSome = true ∧ (ByResults.on → L.qfTy T = true)
  junk : ∀ T, L.qfTy T = true → L.jfTy T = false → ByResults.full T = true
  jq : ∀ T, L.jfTy T = true → L.qfTy T = true

/-- The value `w` is a function value of the type of those whose applications call `g`: a closure
whose body type checks (`FunPlain`), of the erasure of the type as Inox types it where `g` is of
`Link.clTyped`, that the classes speak of. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) : Vals where
  code g w := ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    (L.clTyped R g = true → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) ∧
    (ByResults.on → PerS O R.program (erase T) w w)
  coll := Dist O R.program

open Classical in
/-- A value of the kind `k`, with codes of `Cd` that `CT` accepts, that is lowered to `v` up to the
equality of the semantics, as sets and maps are up to the order of their entries, and `()` where
there is none. -/
noncomputable def decodeK (K : CMap) (C : Codes) (Cd : Vals) (CT : DCodes) (k : LK)
    (v : Value) : Value :=
  if h : ∃ u v', Has K.kinds Cd k u ∧ VK K C k u v' CT ∧ canonD v' = canonD v then h.choose
  else .UnitV

/-- The value that a value `v` of the kind `tdK d k` is lowered to at the kind `k`: the components of
the construction of a datatype of tuples, as a tuple. -/
def untdK : Option Id → LK → Value → Value
  | some _, .tuple _, .ADTV _ _ vs => .TupleV vs
  | _, _, v => v

/-- The values of a tuple that Logos passes as a construction of its components are those of its kind. -/
theorem has_tdK {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {d : Option Id} {k : LK}
    {w : Value} : Has T Cd (tdK d k) w ↔ Has T Cd k w := by
  cases d with
  | none => rw [tdK_none]
  | some c =>
    cases k
    case tuple ks =>
      show Has T Cd (.tupd c ks) w ↔ Has T Cd (.tuple ks) w
      exact ⟨fun h => by cases h; assumption, fun h => by cases w <;> first | exact .tupd h | cases h⟩
    all_goals exact Iff.rfl

/-- A value of the kind `tdK d k` is lowered at the kind `k` to `untdK` of what it is lowered to. -/
theorem vk_tdK {K : CMap} {C : Codes} {CT : DCodes} {d : Option Id} {k : LK} {w v : Value}
    (h : VK K C (tdK d k) w v CT) : VK K C k w (untdK d k v) CT := by
  cases d with
  | none => rw [tdK_none] at h; exact h
  | some c =>
    cases k
    case tuple ks =>
      change VK K C (.tupd c ks) w v CT at h
      cases w <;> cases v <;> simp only [VK] at h
      exact h.2
    all_goals exact h

/-- What a value of the kind `tdK d k` is lowered to is lowered to in another way where it is so at `k`. -/
theorem vk_tdK_mono {K K' : CMap} {C C' : Codes} {CT CT' : DCodes} {d : Option Id} {k : LK} {w v : Value}
    (hk : ∀ v, VK K C k w v CT → VK K' C' k w v CT') (h : VK K C (tdK d k) w v CT) :
    VK K' C' (tdK d k) w v CT' := by
  cases d with
  | none => rw [tdK_none] at h ⊢; exact hk _ h
  | some c =>
    cases k
    case tuple ks =>
      change VK K C (.tupd c ks) w v CT at h
      change VK K' C' (.tupd c ks) w v CT'
      cases w <;> cases v <;> simp only [VK] at h ⊢
      rename_i vs _ _ vs'
      exact ⟨h.1, hk (.TupleV vs') h.2⟩
    all_goals exact hk _ h

/-- Values of the kind `tdK d k` that are lowered to values of the same normal form are lowered at the kind
`k` to values of the same normal form. -/
theorem canon_untdK {K K' : CMap} {C C' : Codes} {CT CT' : DCodes} {d : Option Id} {k : LK}
    {w u v v' : Value} (hv : VK K C (tdK d k) w v CT) (hu : VK K' C' (tdK d k) u v' CT')
    (hc : canonD v' = canonD v) :
    canonD (untdK d k v') = canonD (untdK d k v) := by
  cases d with
  | none => exact hc
  | some c =>
    cases k
    case tuple ks =>
      change VK K C (.tupd c ks) w v CT at hv
      change VK K' C' (.tupd c ks) u v' CT' at hu
      cases w <;> cases v <;> simp only [VK] at hv
      cases u <;> cases v' <;> simp only [VK] at hu
      simp only [canonD, Value.ADTV.injEq] at hc
      simp only [untdK, canonD, hc.2.2]
    all_goals exact hc

/-- The value of the variable `x` that the lambda `c` captures, from the one that the query passes: a
function value of its code, where `capG` reads `x` as one, and otherwise a value of the type of
`Link.lt` that is lowered to it. -/
noncomputable def Link.dec (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (c x : Id) :
    Value → Value :=
  match L.capG R c x with
  | some g => fun
    | .IntV j => decodeT O R.program cd (L.dTy R g) j
    | .ClosureV _ (.FunctionInvocation _ _ (.IntegerLiteral j :: _)) _ =>
      decodeT O R.program cd (L.dTy R g) j
    | _ => .UnitV
  | none => decodeK (L.sig R).cmap (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
      (tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x)))

/-- `Link.dec` of each variable that the lambda `c` captures. -/
noncomputable def Link.decs (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead)
    (c : Id) (as : List (Id × Id)) : List (Value → Value) :=
  as.map fun p => L.dec O cd R c p.1

/-- The values `ws` of the variables that a lambda captures, as the query passes them, decoded. -/
def decArgs : List (Value → Value) → List Value → List Value
  | f :: fs, w :: ws => f w :: decArgs fs ws
  | _, _ => []

/-- Values that the equality of the semantics finds the same are decoded alike. -/
theorem dec_congr {L : Link} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {c x : Id}
    {v v' : Value} (h : canonD v = canonD v') : L.dec O cd R c x v = L.dec O cd R c x v' := by
  unfold Link.dec
  cases L.capG R c x with
  | some g =>
    cases v <;> cases v' <;> simp only [canonD, reduceCtorEq] at h <;> first | rfl | (cases h; rfl)
  | none =>
    simp only [decodeK]
    generalize canonD v = c at h ⊢
    subst h
    rfl

theorem decArgs_congr {L : Link} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {c : Id} :
    ∀ {as : List (Id × Id)} {ws ws' : List Value}, canonDs ws = canonDs ws' →
      decArgs (L.decs O cd R c as) ws = decArgs (L.decs O cd R c as) ws'
  | [], [], [], _ | [], [], _ :: _, _ | [], _ :: _, [], _ | [], _ :: _, _ :: _, _
  | _ :: _, [], [], _ => rfl
  | p :: as, w :: ws, w' :: ws', h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [Link.decs, List.map_cons, decArgs, dec_congr h.1]
    exact congrArg _ (decArgs_congr h.2)
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [canonDs] at h

/-- The type at which the function values of the witness `y` are coded: the type of the
parameter it witnesses (`wkeys`). -/
def Link.witCodeTy (L : Link) (R : InputRead) (y : Id) : Ty :=
  ((L.wkeys R).lookup y).getD .UnitType

/-- The value of the query of the value `v` of a variable that witnesses a parameter of the type `T`: the
values of the types of elements that `Link.wits` gives a kind are lowered through their elements
(`lowC`), or along the type where they may have function values inside (`lowA`), and the others as
`lowerT` has them. -/
noncomputable def witLow (cd : Ty → Value → Int) (R : InputRead) (L : Link) (T : Ty) (v : Value) : Value :=
  if ((L.wits R).ek T).isSome then
    if (ekOf L.τ (L.witDs R) T).isSome then lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v
    else lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v
  else lowerT R.ctors R.sorts cd (L.sig R).ctors T v

theorem witLow_some {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty} {k : LK}
    (h : (L.wits R).ek T = some k) (he : ekOf L.τ (L.witDs R) T = some k) (v : Value) :
    witLow cd R L T v = lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v := by
  simp [witLow, h, he]

theorem witLow_fn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty} {k : LK}
    (h : (L.wits R).ek T = some k) (he : ekOf L.τ (L.witDs R) T = none) (v : Value) :
    witLow cd R L T v = lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v := by
  simp [witLow, h, he]

theorem witLow_none {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty}
    (h : (L.wits R).ek T = none) (v : Value) :
    witLow cd R L T v = lowerT R.ctors R.sorts cd (L.sig R).ctors T v := by
  simp [witLow, h]

/-- The value of a witness of a quantifier of the integers: the witness `AW`, or `0`. -/
noncomputable def awVal (cd : Ty → Value → Int) (R : InputRead) (L : Link) (AW : List (Id × Value))
    (y : Id) : Value :=
  match AW.lookup y with
  | some v => witLow cd R L (L.witCodeTy R y) v
  | none => .IntV 0

/-- The value of a variable of the query of the type `T` that witnesses nothing: `b` for a Boolean,
and otherwise the default of the type. -/
def dfltW (b : Bool) : Ty → Value
  | .BooleanType => .BoolV b
  | T => dflt T

theorem dfltW_witV0 {b : Bool} {T : Ty} (hk : keptTy T = true) : WitV.WitV0 (dfltW b T) T := by
  cases T <;> first | exact ⟨rfl, rfl⟩ | exact dflt_witV0 hk

/-- The code of the default function value of the type `T`, where it has one. -/
def dfltCode (cd : Ty → Value → Int) (R : InputRead) (T : Ty) : Int :=
  match dfltV R.ctors R.sorts (erase T) with
  | some w => cd T w
  | none => 0

/-- The value that the query gives to the variable `p.2` that stands for the variable `p.1` that a
lambda of the link captures, as `queryVal` gives it: the function value of the input, as its code or
as the closure that applies it, for a variable of a function, the value of the variable of the input that `p.2` stands for, and
otherwise the witness, or its default. -/
noncomputable def laVal (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link)
    (bs : List Binding) (AW : List (Id × Value)) (p : Id × Id) : Value :=
  if (L.ψ.lookup p.1).isSome then match lookup_var bs p.1 with
    | .Ok v => L.fnVal p.1 (cd (L.xCodeTy R p.1) v)
    | _ => .IntV 0
  else match L.pre p.2 with
    | some x => match R.vars.lookup x, lookup_var bs x with
      | some T, .Ok v =>
        if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
        else tdWrap (L.td.lookup p.2) T
          (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
      | _, _ => .UnitV
    | none => match AW.lookup p.2 with
      | some v => witLow cd R L (L.witCodeTy R p.2) v
      | none => match (L.wkeys R).lookup p.2 with
        | some .IntegerType => .IntV 0
        | some (.TupleType Ts) => dfltT (.TupleType Ts)
        | some T => if (witFnKind (L.wits R) T).isSome then .IntV (dfltCode cd R T)
          else dfltW (!negated (queryOf r.tuples (appIds r) r.query) p.2) T
        | none => .IntV 0

/-- The distinct integers of the set of the variable `x` of the input. -/
def sdInts (bs : List Binding) (x : Id) : List Int :=
  match lookup_var bs x with
  | .Ok (.SetV _ xs) => (xs.filterMap fun | .IntV i => some i | _ => none).dedup
  | _ => []

/-- The first of the integers of the set of the variable of the input that `sd` names the
variable `y` of the query for an element of. -/
def sdElem (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, e, _) => if e == y then
    (match sdInts bs x with
      | i :: _ => some (.IntV i)
      | [] => none) else none

/-- The set of the other integers of the set of the variable of the input that `sd` names the
variable `y` of the query for the rest of. -/
def sdRest (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, _, rest) => if rest == y then
    (match sdInts bs x with
      | _ :: is => some (.SetV .IntegerType (is.map .IntV))
      | [] => none) else none

theorem sdInts_nodup (bs : List Binding) (x : Id) : (sdInts bs x).Nodup := by
  unfold sdInts
  split
  · exact List.nodup_dedup _
  · exact List.nodup_nil

/-- A set of distinct integers is of the type of sets of integers. -/
theorem has_type_intSet {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} (env : Env) {is : List Int} (hn : is.Nodup) :
    O.has_type P env (.SetV .IntegerType (is.map .IntV)) (.SetType .IntegerType) = true := by
  refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨_, _, rfl, ?_, fun x hx => ?_, 0, ?_⟩
  · rw [hO.resolve]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
  · rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
      (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [contains_function])
      fun a ha b hb => ?_]
    · simpa [List.map_map, Function.comp_def] using hn
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      rw [hO.value_eq]; simp

theorem sdElem_getD (L : Link) (bs : List Binding) (y : Id) (j : Int) :
    ∃ i, (sdElem L bs y).getD (.IntV j) = .IntV i := by
  cases h : sdElem L bs y with
  | none => exact ⟨j, rfl⟩
  | some v =>
    unfold sdElem at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next i _ _ => cases hf; exact ⟨i, rfl⟩
      · cases hf
    · cases hf

theorem sdRest_getD (L : Link) (bs : List Binding) (y : Id) :
    ∃ is : List Int, is.Nodup ∧
      (sdRest L bs y).getD (.SetV .IntegerType []) = .SetV .IntegerType (is.map .IntV) := by
  cases h : sdRest L bs y with
  | none => exact ⟨[], List.nodup_nil, rfl⟩
  | some v =>
    unfold sdRest at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next is hs =>
        cases hf
        have hn := sdInts_nodup bs x
        rw [hs] at hn
        exact ⟨is, (List.nodup_cons.mp hn).2, rfl⟩
      · cases hf
    · cases hf

/-- The unfolded typing of a set of integers holds where the value of the set is that of its
integers `is0`, and, where they are some, its element and its rest are one of them and the
others, and its body is `true`. -/
theorem setAsm_eval {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {m : Int}
    {bs : List Binding} {q e rest : Id} {B0 B1 Bq : Ty} {b : Expr} {is0 : List Int}
    (hq : lookup_var bs q = .Ok (.SetV Bq (is0.map .IntV)))
    (hne : is0 ≠ [] → ∃ (i0 : Int) (is : List Int), (∀ k, k ∈ is0 ↔ k = i0 ∨ k ∈ is) ∧
      lookup_var bs e = .Ok (.IntV i0) ∧
      lookup_var bs rest = .Ok (.SetV .IntegerType (is.map .IntV)) ∧
      fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) =
      .Ok (.SetV (O.resolve [] B) (([] : List Int).map .IntV)) := fun B => by
    rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hVE : ∀ B B' (xs ys : List Int), O.value_eq P m (.SetV B (xs.map .IntV))
      (.SetV B' (ys.map .IntV)) =
      .Ok (xs.all (fun i => decide (i ∈ ys)) && ys.all (fun i => decide (i ∈ xs))) := by
    intro B B' xs ys
    rw [hO.value_eq]
    dsimp only
    rw [subset_ints hO xs ys, subset_ints hO ys xs]
    cases xs.all (fun i => decide (i ∈ ys)) <;> simp
  have hc0 := hEq _ _ _ _ (by rw [hV]; exact hq) (hF B0)
  rw [hVE] at hc0
  by_cases h0 : is0 = []
  · subst h0
    simp only [List.all_nil, Bool.and_self] at hc0
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  · obtain ⟨i0, is, hmem, he, hr, hb⟩ := hne h0
    have hf : is0.all (fun i => decide (i ∈ ([] : List Int))) = false := by
      cases is0 with
      | nil => exact absurd rfl h0
      | cons _ _ => simp
    rw [hf, Bool.false_and] at hc0
    obtain ⟨ks, hks, hki⟩ := set_insert_ints hO [] i0
    obtain ⟨ks2, hks2, hki2⟩ := set_insert_all_ints hO ks is
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) (ks.map .IntV)) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [hki P m]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) (ks2.map .IntV)) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [hki2 P m]
      rfl
    have hc1 := hEq _ _ _ _ (by rw [hV]; exact hq) hun
    have hsub1 : is0.all (fun i => decide (i ∈ ks2)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hks2, hks]
      rcases (hmem k).mp hk with h | h
      · exact .inl (.inl h)
      · exact .inr h
    have hsub2 : ks2.all (fun i => decide (i ∈ is0)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hmem]
      rcases (hks2 k).mp hk with h | h
      · rcases (hks k).mp h with h | h
        · exact .inl h
        · cases h
      · exact .inr h
    rw [hVE, hsub1, hsub2, Bool.and_self] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

/-- The first of a list that `f` answers, where `f` answers none of those before the first that
`p` holds of. -/
theorem findSome?_of_find? {α β : Type} {p : α → Bool} {f : α → Option β} {a : α} {b : β}
    (hf : ∀ y, p y = false → f y = none) (ha : f a = some b) :
    ∀ {l : List α}, l.find? p = some a → l.findSome? f = some b
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy] at h
      cases h
      simp [ha]
    · have hy' : p y = false := by simpa using hy
      rw [List.find?_cons_of_neg (by simpa using hy')] at h
      simp only [List.findSome?_cons, hf y hy']
      exact findSome?_of_find? hf ha h

/-- The element that `sd` names for the variable of a set with members is its first integer. -/
theorem sd_any_of_find {L : Link} {f : Id × Id × Id → Bool} {z : Id} {u : Id × Id × Id}
    (hf : L.sd.find? f = some u) (hz : f u = true → (u.2.1 == z || u.2.2 == z) = true) :
    L.sd.any (fun u => u.2.1 == z || u.2.2 == z) = true :=
  List.any_eq_true.mpr ⟨u, List.mem_of_find?_eq_some hf, hz (List.find?_some hf)⟩

theorem sdElem_some {L : Link} {bs : List Binding} {x e e0 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.1 == e) = some (x, e0, rest)) (hs : sdInts bs x = i0 :: is) :
    sdElem L bs e = some (.IntV i0) := by
  have he : e0 = e := by simpa using List.find?_some hf
  subst he
  unfold sdElem
  refine findSome?_of_find? (p := (·.2.1 == e0)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The rest that `sd` names for the variable of a set with members is the set of its other
integers. -/
theorem sdRest_some {L : Link} {bs : List Binding} {x e1 r1 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) (hs : sdInts bs x = i0 :: is) :
    sdRest L bs rest = some (.SetV .IntegerType (is.map .IntV)) := by
  have hr : r1 = rest := by simpa using List.find?_some hf
  subst hr
  unfold sdRest
  refine findSome?_of_find? (p := (·.2.2 == r1)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The distinct integers of a set of the input whose values are those integers. -/
theorem sdInts_eq {bs : List Binding} {x : Id} {B : Ty} {is0 : List Int}
    (hv : lookup_var bs x = .Ok (.SetV B (is0.map .IntV))) (hn : is0.Nodup) :
    sdInts bs x = is0 := by
  unfold sdInts
  rw [hv]
  dsimp only
  have h2 : ((is0.map Value.IntV).filterMap fun | .IntV i => some i | _ => none) = is0 := by
    clear hv hn
    induction is0 with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.filterMap_cons, ih]
  exact (congrArg List.dedup h2).trans hn.dedup

/-- The elements of a set of integers and those of what it is lowered to are the same
integers. -/
theorem pm_int {K : CMap} {C : Codes} {CT : DCodes} {xs xs' : List Value}
    (h : Pm (fun v v' => VK K C .int v v' CT) xs xs') :
    ∃ is is' : List Int, xs = is.map .IntV ∧ xs' = is'.map .IntV ∧ ∀ k, k ∈ is ↔ k ∈ is' := by
  have key : ∀ {ys : List Value}, (∀ y ∈ ys, ∃ i, y = .IntV i) → ∃ is : List Int, ys = is.map .IntV := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons y ys ih =>
      intro h
      obtain ⟨i, rfl⟩ := h y (by simp)
      obtain ⟨is, rfl⟩ := ih fun z hz => h z (by simp [hz])
      exact ⟨i :: is, rfl⟩
  obtain ⟨is, rfl⟩ := key (ys := xs) fun y hy => by
    obtain ⟨_, -, hi, -⟩ := h.1 y hy; exact hi
  obtain ⟨is', rfl⟩ := key (ys := xs') fun y hy => by
    obtain ⟨_, -, ⟨i, rfl⟩, rfl⟩ := h.2 y hy; exact ⟨i, rfl⟩
  refine ⟨is, is', rfl, rfl, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨y, hy, -, rfl⟩ := h.1 (.IntV k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    simpa using hy
  · obtain ⟨y, hy, -, he⟩ := h.2 (.IntV k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    subst he
    simpa using hy

theorem pm_int_refl {K : CMap} {C : Codes} {CT : DCodes} (is : List Int) :
    Pm (fun v v' => VK K C .int v v' CT) (is.map .IntV) (is.map .IntV) := by
  constructor <;>
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, hy, ⟨i, rfl⟩, rfl⟩

/-- Integers are distinct values exactly where they are distinct. -/
theorem distinct_ints {O : Oracle} (hO : O.Sound) {P : Program} (fuel : Int) (is : List Int) :
    distinct_values O P fuel (is.map .IntV) = .Ok (decide is.Nodup) := by
  rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
    (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [contains_function])
    fun a ha b hb => ?_]
  · simp [List.map_map, Function.comp_def]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hO.value_eq]; simp

/-- The value that the query gives to the variable `y` of a witness, as `queryVal` gives it: the
witness `AW`, or a default. -/
noncomputable def witQ (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link)
    (AW : List (Id × Value)) (y : Id) : Value :=
  match AW.lookup y with
  | some v => witLow cd R L (L.witCodeTy R y) v
  | none => match (L.wkeys R).lookup y with
    | some .IntegerType => .IntV 0
    | some (.TupleType Ts) => dfltT (.TupleType Ts)
    | some T => if (witFnKind (L.wits R) T).isSome then .IntV (dfltCode cd R T)
      else dfltW (!negated (queryOf r.tuples (appIds r) r.query) y) T
    | none => .UnitV

theorem qDflt_witV {T : Ty} {v : Value} (h : qDflt T = some v) : WitV v T := by
  cases T
  case TupleType Ts =>
    simp only [qDflt] at h
    split at h
    · next hk =>
      cases h
      exact tup_dflt fun U hU => List.all_eq_true.mp hk U hU
    · cases h
  all_goals
    simp only [qDflt] at h
    split at h
    · next hk =>
      cases h
      exact (witV_kept hk).mpr (dflt_witV0 hk)
    · cases h

theorem qDflt_hasV {D : List Data} {T : Ty} {v : Value} (h : qDflt T = some v) (hF : FragTy D T) :
    HasV D v T := by
  cases T
  case TupleType Ts =>
    simp only [qDflt] at h
    split at h
    · next hk =>
      cases h
      exact hasV_tuple_of hF ((tup_dflt fun U hU => List.all_eq_true.mp hk U hU).imp
        fun _ _ h => kept_hasV h)
    · cases h
  all_goals
    simp only [qDflt] at h
    split at h
    · next hk =>
      cases h
      exact kept_hasV (dflt_witV0 hk)
    · cases h

/-- The value that the query gives to the part `y` of a set of `L.sw`, where `base` gives the variable
of the set its value, if it is a witness of `W` and `y` is a part of no other set: for the element, the
first element of the set, or a default of the type of its elements that `L.sw` gives where the set is
empty (`qDflt`),
and for the rest, the set itself. -/
def swVal (W : List (Id × Ty)) (L : Link) (base : Id → Value) (y : Id) : Option Value :=
  match L.sw.filter (fun t => t.2.2.1 == y || t.2.2.2 == y) with
  | [(p, Tp, e, _)] => if (W.lookup p).isSome then some (if y == e then (match base p, Tp with
      | .SetV _ (x :: _), _ => x
      | _, .SetType A => (qDflt A).getD .UnitV
      | _, _ => .UnitV) else base p) else none
  | _ => none

theorem swVal_none {W : List (Id × Ty)} {L : Link} {base : Id → Value} {y : Id}
    (h : L.swPart y = false) : swVal W L base y = none := by
  unfold swVal
  have : L.sw.filter (fun t => t.2.2.1 == y || t.2.2.2 == y) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t ht
    simp only [Link.swPart, List.any_eq_false] at h
    simpa using h t ht
  rw [this]

theorem swVal_nil {L : Link} {base : Id → Value} {y : Id} :
    swVal [] L base y = none := by
  unfold swVal
  split
  · simp
  · rfl

/-- What `Link.swVarOk` says of a part `z` of a set `t` of `L.sw`: `t` is the only set that `z` is a
part of, and it is a witness, of a type of sets, of elements of the type of `z` where `z` is its
element, and of the type of `z` where `z` is its rest. -/
theorem swVarOk_spec {L : Link} {D : List Data} {W Γt : List (Id × Ty)} {z : Id} {T : Ty}
    (h : L.swVarOk D W Γt z T = true) {t : Id × Ty × Id × Id} (ht : t ∈ L.sw)
    (hz : t.2.2.1 = z ∨ t.2.2.2 = z) :
    L.sw.filter (fun t => t.2.2.1 == z || t.2.2.2 == z) = [t] ∧ L.pre t.1 = none ∧
      (W.lookup t.1).isSome = true ∧ L.swPart t.1 = false ∧ ∃ A, Γt.lookup t.1 = some (.SetType A) ∧
      (z = t.2.2.1 → t.2.1 = .SetType A ∧ Inox.Lowered.tyEq 100 T A = true ∧ eqTyCheck D A = true ∧
        (qDflt A).isSome = true) ∧
      (z ≠ t.2.2.1 → z = t.2.2.2 ∧ Inox.Lowered.tyEq 100 T (.SetType A) = true ∧
        eqTyCheck D A = true) := by
  have hmem : t ∈ L.sw.filter (fun t => t.2.2.1 == z || t.2.2.2 == z) :=
    List.mem_filter.mpr ⟨ht, by rcases hz with h | h <;> simp [h]⟩
  unfold Link.swVarOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next p U' e0 r0 hf =>
    rw [hf] at hmem
    obtain rfl := List.mem_singleton.mp hmem
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hp, hw⟩, hsp⟩, hA⟩ := h
    refine ⟨hf, hp, hw, hsp, ?_⟩
    split at hA
    · next A hA' =>
      refine ⟨A, hA', fun he => ?_, fun hne => ?_⟩
      · subst he
        simp only [↓reduceIte, Bool.and_eq_true] at hA
        obtain ⟨⟨⟨hTp, h1⟩, h2⟩, h3⟩ := hA
        exact ⟨Inox.Lowered.tyEq_eq _ _ _ hTp, h1, h2, h3⟩
      · simp only [hne, ↓reduceIte] at hA
        simpa [and_assoc] using hA
    · cases hA
  · cases h

/-- A variable that names a lambda, stands for the truth of a quantifier or is a part of a set of
integers of `L.sd` is no part of a set of `L.sw`, where it is a variable of the query that no variable
of the input is lowered to and no witness, which `Link.swVarOk` holds of if it is a part. -/
theorem swPart_false {L : Link} {D : List Data} {W Γt : List (Id × Ty)} {z : Id} {T : Ty}
    (h : L.swPart z = true → L.swVarOk D W Γt z T = true)
    (hx : (L.lc.lookup z).isSome ∨ (L.lm.lookup z).isSome ∨ (L.tv.lookup z).isSome ∨
      L.sd.any (fun u => u.2.1 == z || u.2.2 == z)) : L.swPart z = false := by
  cases hs : L.swPart z with
  | false => rfl
  | true =>
    have h' := h hs
    unfold Link.swVarOk at h'
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, bne_iff_ne, ne_eq] at h'
    obtain ⟨⟨⟨⟨hlc, hlm⟩, htv⟩, hsd⟩, -⟩ := h'
    rcases hx with hx | hx | hx | hx
    · simp [hlc] at hx
    · simp [hlm] at hx
    · simp [htv] at hx
    · obtain ⟨u, hu, hu'⟩ := List.any_eq_true.mp hx
      have := hsd u hu
      simp only [Bool.or_eq_true, beq_iff_eq] at hu'
      rcases hu' with h1 | h1 <;> simp_all

/-- The value that the query gives to the variable `y`: that of the variable of the input that
`y` stands for, as Logos reads it; otherwise the witness `AW` of the quantifier that is false, or
a default. -/
noncomputable def queryVal (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
    (AW AWg : List (Id × Value)) (WD : Id → Option Bool) (y : Id) : Value :=
  match L.pre y with
  | some x => match R.vars.lookup x, lookup_var bs x with
    | some T, .Ok v =>
      if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
      else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
    | _, _ => .UnitV
  | none => match AW.lookup y with
    | some v => witLow cd R L (L.witCodeTy R y) v
    | none => match (L.wkeys R).lookup y with
      | some .IntegerType => .IntV 0
      | some (.TupleType Ts) => dfltT (.TupleType Ts)
      | some T => if (witFnKind (L.wits R) T).isSome then .IntV (dfltCode cd R T)
        else dfltW (!negated (queryOf r.tuples (appIds r) r.query) y) T
      | none => match swVal (L.wkeys R) L (witQ cd R r L AW) y with
      | some v => v
      | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | some .IntegerType => match L.lc.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            .IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R y as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => (sdElem L bs y).getD (.IntV 0)
        | some (.SetType .IntegerType) => (sdRest L bs y).getD (.SetV .IntegerType [])
        | some (.FunctionType _ _) => match L.lm.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R y as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
        | _ => .BoolV ((WD y).getD (!negated (queryOf r.tuples (appIds r) r.query) y))

/-- A witness of a quantifier that stands for no variable of the input has the value `witQ`. -/
theorem queryVal_witQ {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {y : Id}
    (hp : L.pre y = none) (hw : ((L.wkeys R).lookup y).isSome = true) :
    queryVal O cd R r L bs AW AWg WD y = witQ cd R r L AW y := by
  rw [queryVal.eq_def, witQ.eq_def]
  simp only [hp]
  cases AW.lookup y with
  | some v => rfl
  | none =>
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hw
    rw [hT]
    cases T <;> rfl

/-- A part of a set of `L.sw` that is neither a variable of the input nor a witness has the value
`swVal`. -/
theorem queryVal_swVal {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {y : Id}
    {v : Value} (hp : L.pre y = none) (hA : AW.lookup y = none) (hw : (L.wkeys R).lookup y = none)
    (hs : swVal (L.wkeys R) L (witQ cd R r L AW) y = some v) :
    queryVal O cd R r L bs AW AWg WD y = v := by
  rw [queryVal.eq_def]
  simp only [hp, hA, hw, hs]

/-- The variable `p.2` of a witness that stands for the variable `p.1` that a lambda captures has
the value `laVal` in the query. -/
theorem queryVal_laVal_wit {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool}
    {p : Id × Id} {T : Ty} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = none)
    (hT : (L.wkeys R).lookup p.2 = some T) (hA : AW'.lookup p.2 = AW.lookup p.2) :
    queryVal O cd R r L bs AW AWg WD p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, hT, hA, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases AW.lookup p.2 with
  | some v => rfl
  | none => cases T <;> rfl

/-- The variable `p.2` that the variable `p.1` of the input that a lambda captures is matched with
has the value `laVal` in the query. -/
theorem queryVal_laVal_pre {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool}
    {p : Id × Id} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = some p.1) :
    queryVal O cd R r L bs AW AWg WD p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, Option.isSome_none, Bool.false_eq_true, ite_false]

/-! ## Applications of function values over datatypes -/

theorem kept_plainQ {S : List Id} {T : Ty} (h : keptTy T = true) : plainQField S T = true := by
  cases T with
  | BVType s w => cases s <;> simp_all [keptTy, plainQField]
  | _ => first | rfl | simp [keptTy] at h

/-- Values of a type of `keptTy` that are the same SMT values are the same. -/
theorem trV_inj_kept {D : List Data} {v v' : Value} {T : Ty} (h : WitV.WitV0 v T)
    (h' : WitV.WitV0 v' T) (he : trV D v = trV D v') : v = v' := by
  have hn : ∀ {w : Value}, WitV.WitV0 w T → trV [] w = trV D w := fun {w} hw => by
    have := witV0_prim hw
    cases w <;> simp_all [IsPrim, trV]
  exact trV_inj_plain (D := []) ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ (S := []) rfl v v' T
    (kept_plainQ h.1) (kept_hasV h) (kept_hasV h') (by rw [hn h, hn h', he])

/-- The function values of a type of `toldTy` are total. -/
theorem loose_of_told {R : InputRead} {T : Ty} (h : toldTy R.loosePats true true R.ctors R.sorts (erase T) = true)
    (ha : isArrow T = true) : R.loose T = false := by
  have h := toldTy_tight h
  unfold isArrow at ha
  split at ha
  · simp only [InputRead.loose, erase, looseIn_up (tightTy_fn h).1, Bool.and_false]
  · simp only [InputRead.loose, erase, looseIn_up (tightTy_fn h).1, Bool.and_false]
  · cases ha

/-- `CodeTy` of a function value that Inox types in every environment, or of a type whose function values
needn't terminate. -/
theorem codeTy_of_typed {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] {g : Id} {w : Value} {T : Ty}
    (hT : L.appTy R g = some T) (h : FunPlain O R T w)
    (ht : R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) :
    CodeTy O R L g w :=
  ⟨T, hT, h, fun hc => ht (clTyped_loose hc hT), fun on =>
    let ⟨h1, hp⟩ := PerLink.app (O := O) on _ _ hT
    h1.elim (fun h1 => (((PerLink.res (L := L) on).told.1 _ ((PerLink.looses (O := O) (R := R) (L := L) on) ▸ h1) [] w).1
        (ht (loose_of_told h1 h.1) [])).2 on)
      fun h1 => (PerLink.res (L := L) on).loose _ _ (selfFn_res ((PerLink.looses (O := O) (R := R) (L := L) on) ▸ h1)) hp
        (erase_erase T) h.2⟩

/-- An argument `x` of a parameter of the type `T` of a function value, that, where `T` is a type of
function values of `H`, Inox gives the erasure of `T` in any environment of variables, and that the
classes speak of. -/
def ArgT (O : Oracle) (R : InputRead) (H : Ty → Bool) (x : Value) (T : Ty) : Prop :=
  ArgOf O R x T ∧ (isFnTy T = true → H T = true →
    ∀ E, O.has_type R.program (.Env [] E) x (erase T) = true) ∧
    (ByResults.on → PerS O R.program (erase T) x x)

theorem args_of_argT {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) : List.Forall₂ (ArgOf O R) xs Ts :=
  h.imp fun _ _ h => h.1

/-- Arguments of the erasures of the types of parameters are arguments of the parameters. -/
theorem argTs_of_erase {O : Oracle} {R : InputRead} {H : Ty → Bool}
    (hH : ∀ T, H T = true → H (erase T) = true) : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (ArgT O R H) xs (erase_all Ts) → List.Forall₂ (ArgT O R H) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, T :: _, .cons h hs =>
    .cons ⟨argOf_of_erase h.1, fun hf hT E => by
      simpa only [erase_erase] using h.2.1 (isFnTy_erase hf) (hH T hT) E,
      by simpa only [erase_erase] using h.2.2⟩ (argTs_of_erase hH hs)

/-- `Link.argTyped` doesn't read the refinements of a type. -/
theorem argTyped_erase {L : Link} {R : InputRead} {T : Ty} (h : L.argTyped R T = true) :
    L.argTyped R (erase T) = true := by
  simpa only [Link.argTyped, fnTyGraph, erase_erase] using h

end Inox.Joined
