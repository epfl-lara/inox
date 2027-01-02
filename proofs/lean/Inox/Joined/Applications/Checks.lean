/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.UnintInstances
public import Inox.Joined.Applications.Calls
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

/-- The types of the graphs that the link applies typed function variables through (`fnT`): the
graph `h` gives values of type `B` when it is the graph of the applications of a function
variable whose results the query has as values of `B` (`Link.fitsAt`). The typing of function values that the
link theorem picks (`mkTyping`) types the closures that call these graphs. -/
def linkHs (R : InputRead) (r : TermSteps) (L : Link) (_As : List Ty) (B : Ty) (h : Id) : Prop :=
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ L.fitsAt R r h B U = true

theorem lookup_append_none {l l' : List (Id × Value)} {x : Id}
    (h : l.lookup x = none) : (l ++ l').lookup x = l'.lookup x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

/-- A value without function values in it, as `contains_function` tells. -/
theorem cloFree_has {v : Value} (h : CloFree v) : contains_function v = false := by
  induction h with
  | @prim w hp => cases w <;> simp_all [IsPrim, contains_function]
  | adt _ ih => simp only [contains_function]; exact any_contains_function_false ih
  | tuple _ ih => simp only [contains_function]; exact any_contains_function_false ih

/-- A value of a sort of `elemData` has no function values in it. -/
theorem elemData_noClo {L : Link} {R : InputRead} {s : Id} {v : Value}
    (hd : L.ds R s = true) (hv : OfTy R.ctors R.sorts (.ADTType s []) v) :
    contains_function v = false := by
  obtain ⟨⟨hdk, hsr, hnm, hta⟩, -⟩ := elemData_spec hd
  simp only [Link.dataKind, Bool.and_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  refine cloFree_has (cloFree_plain hS hv ?_)
  simp [plainField, Link.ins, hsr, hnm, hsS, hta, Inox.Lowered.tysEqB, Inox.tysBeq]

theorem appFun_ty {O : Oracle} {R : InputRead} {D : List Data} {K : CMap}
    {C : Codes} {M : List (Ty × Id)} {τ τs : List (Id × Id)} {fo : Ty → Bool} {Ts : List Ty}
    {U T' : Ty}
    (hM : dataMapOk R.ctors R.sorts K D M = true) (hF : FoData D)
    (hDs : DataHasV cd K R.ctors R.sorts D τ τs M ds) (hLs : LowHasV cd K R.ctors R.sorts D τ τs M ds)
    (hU : resOk D M τ τs ds fo U T' = true) (vs : List Value) (v : Value)
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs M ds fg cg H W Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · next hh =>
      cases h
      obtain ⟨_, _, _, _, _, hr, -⟩ := hh.choose_spec
      exact resOk_lower hM hF hDs hLs hU hr
    · cases h
  · cases h

/-- The applications of function values of results of function values have integers, the
codes of the results. -/
theorem appFun_fn {O : Oracle} {R : InputRead} {K : CMap} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts Ts1 : List Ty} {U1 : Ty} (vs : List Value) (v : Value)
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts (.FunctionType Ts1 U1) vs = .Ok v) : ∃ i, v = .IntV i := by
  unfold appFun at h
  split at h
  · split at h
    · next hh =>
      cases h
      obtain ⟨_, _, _, _, _, hr, -⟩ := hh.choose_spec
      generalize hh.choose = w at hr ⊢
      cases hr
      simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
    · cases h
  · cases h

/-- `appFun_ok`, with the arguments of the types of the parameters as `ArgT` asks: function
values among them are of their types as Inox types them. -/
theorem appFun_okA {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok v) :
    ∃ w r xs, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧ (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      v = lowerR R.ctors R.sorts cd K τ τs μ ds U r ∧
      List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧ W xs xs' := by
  simp only [appFun] at h
  split at h
  · next hh =>
    obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, h4, hW⟩ := hh.choose_spec
    simp only [Result.Ok.injEq] at h
    exact ⟨w, _, xs, hbw, h1, h2, ⟨n, h3⟩, h4, h.symm, hS, hW⟩
  · cases h

/-- `appFun` answers with the lowering of the value of an application whose function value has
the code `j` and whose arguments are related to `xs'`, where all such applications that have
values have values lowered alike: for codes by classes, values of one class at `U`. -/
theorem appFun_appL {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {xs xs' : List Value} {n : Int} {r : Value} (hw : TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j)
    (hdet : ∀ w0 xs0 n0 r0, TypedCodeOf O R.program cd (.FunctionType Ts U) w0 j →
      (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 →
        lowerR R.ctors R.sorts cd K τ τs μ ds U r0 = lowerR R.ctors R.sorts cd K τ τs μ ds U r)
    (hvr : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ ds U r) := by
  have h : ∃ r, ∃ xs, (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧
      (∃ w n, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧ apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧ W xs xs' :=
    ⟨r, xs, ⟨xs', rfl, hvr⟩, hxs, hxsS, ⟨w, n, hw, ha⟩, hr, hW⟩
  simp only [appFun]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, -, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  rw [hdet w0 xs0 m _ hb0.typed hvr0 hxs0 hm]

theorem mkClo_inj {h : Id} {ps ps' : List Param} {j j' : Int} (he : mkClo h ps j = mkClo h ps' j') :
    j = j' := by
  simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq, List.cons.injEq,
    Expr.IntegerLiteral.injEq] at he
  exact he.2.1.2.2.1

/-- A closure at the kind of a dispatcher is lowered to an integer or a closure, which its normal
form is. -/
theorem vk_fn_canonD {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {h : Id}
    (hk : k = .code h ∨ ∃ n, k = .fn h n) {ps : List Param} {b : Expr} {e : Env} {u v : Value}
    (hu : VK K C k (.ClosureV ps b e) u CT) (hc : canonD u = canonD v) : v = u := by
  rcases hk with rfl | ⟨n, rfl⟩
  · obtain ⟨_, _, _, j, _, -, rfl, -⟩ := vk_code_clo hu
    exact eq_int_of_canonD hc
  · obtain ⟨j, ps', -, rfl, -⟩ := hu
    exact eq_clo_of_canonD (by simpa only [mkClo] using hc)

/-- Function values of the erased type of a dispatcher `h`, lowered at a kind of `h` to one value, are
of one class at that type, with codes by classes. -/
theorem csame_of_vk {K : CMap} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    {O : Oracle} [EvalAdmits (.admitted O R.program) R.program] (hC : ClassCodes O R.program cd) {k : LK} {h : Id}
    (hk : k = .code h ∨ ∃ n, k = .fn h n) {u w u' : Value}
    (hu : VK K (codesT O R.program cd) k u u' (linkCT O cd R L))
    (hw : VK K (codesT O R.program cd) k w u' (linkCT O cd R L))
    (hcu : ∃ ps b e, u = .ClosureV ps b e) (hcw : ∃ ps b e, w = .ClosureV ps b e)
    (tu : CVal O R.program (erase (L.dTy R h)) u) (tw : CVal O R.program (erase (L.dTy R h)) w) :
    CSame O R.program (erase (L.dTy R h)) u w := by
  obtain ⟨ps, b, e, rfl⟩ := hcu
  obtain ⟨qs, c, f, rfl⟩ := hcw
  obtain ⟨j, hj, h1⟩ := vk_codeOf hk hu
  obtain ⟨j', hj', h2⟩ := vk_codeOf hk hw
  obtain rfl : j = j' := by
    rcases h1 with ⟨rfl, -⟩ | ⟨qs1, rfl⟩ <;> rcases h2 with ⟨h2, -⟩ | ⟨qs2, h2⟩
    · exact Value.IntV.inj h2
    · cases h2
    · cases h2
    · exact mkClo_inj h2
  exact codeOf_csame hC hj hj' tu tw

section
variable {O : Oracle} {R : InputRead} {L : Link}

/-- `argL_csame` at a type of `Link.argP`. -/
theorem argP_csame [EvalAdmits (.admitted O R.program) R.program]
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {C : Codes} {CT CT' : DCodes} (hrp : C.Plain)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (hT : L.argP R T = true) {x y a b : Value}
    (hx : OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x)
    (hy : OfTy R.ctors R.sorts T y ∧ TCV O R.program (erase T) y)
    (h1 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) x a CT)
    (h2 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) y b CT')
    (hc : canonD a = canonD b) (sx : ByResults.on → PerS O R.program (erase T) x x)
    (sy : ByResults.on → PerS O R.program (erase T) y y) : CSame O R.program (erase T) x y := by
  rw [argL_argK hT] at h1 h2
  have hR : RichIn (L.ds R) (pCs R.program) (pSs R.program) (L.sig R).cmap.kinds (L.foE R) R.fo :=
    richIn_link L R fun _ h => h
  exact argL_csame (P := R.program) (dsIn_link L R) hrp hR
    (fun i h => Bool.or_eq_true_iff.mpr (.inl h)) hK (foCtors_link hS) hS (fun _ h => InputRead.fo_fo h) hT
    (fun _ h => InputRead.fo_keys h) hx.1 hy.1 (hasColls_of_tcv hx.2) (hasColls_of_tcv hy.2) h1 h2 hc sx sy

/-- Function values at a kind of a dispatcher that are lowered at the codes of the link to
values of the same normal form are of one class. -/
theorem fn_csame [EvalAdmits (.admitted O R.program) R.program] {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd) {K : CMap} {k : LK} {g : Id}
    (hk : k = .code g ∨ ∃ n, k = .fn g n) {x y a b : Value} (ha : VK K (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK K (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) (hx : ∃ ps b e, x = .ClosureV ps b e)
    (hy : ∃ ps b e, y = .ClosureV ps b e) (tx : CVal O R.program (erase (L.dTy R g)) x)
    (ty : CVal O R.program (erase (L.dTy R g)) y) :
    CSame O R.program (erase (L.dTy R g)) x y := by
  obtain ⟨_, _, _, rfl⟩ := id hy
  obtain rfl := vk_fn_canonD hk hb hc.symm
  exact csame_of_vk hC hk ha hb hx hy tx ty

/-- Function values at a kind of `Link.fnAt` that are lowered at the codes of the link to values of the same normal
form are of one class. -/
theorem fnAt_csame [EvalAdmits (.admitted O R.program) R.program] {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd) {k : LK} {Ts : List Ty} {U : Ty}
    {x y a b : Value} (hf : L.fnAt R k (.FunctionType Ts U) = true) (tx : CVal O R.program (.FunctionType Ts U) x)
    (ty : CVal O R.program (.FunctionType Ts U) y)
    (h1 : VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L))
    (h2 : VK (L.sig R).cmap (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) :
    CSame O R.program (.FunctionType Ts U) x y := by
  have hclo : ∀ {v : Value}, CVal O R.program (.FunctionType Ts U) v → ∃ ps b e, v = .ClosureV ps b e :=
    fun hv => by
      cases hv.1 with
      | base h => simp [baseV] at h
      | clo => exact ⟨_, _, _, rfl⟩
  have key : ∀ {g : Id}, (k = .code g ∨ ∃ n, k = .fn g n) → (match L.appTy R g with
      | some T => Inox.Lowered.tyEq 100 (.FunctionType Ts U) (erase T)
      | none => false) = true → CSame O R.program (.FunctionType Ts U) x y := fun {g} hk hf => by
    split at hf
    · next T hT =>
      have hdT : .FunctionType Ts U = erase (L.dTy R g) := by
        rw [Inox.Lowered.tyEq_eq _ _ _ hf]; simp [Link.dTy, hT]
      have h := fn_csame hC hk h1 h2 hc (hclo tx) (hclo ty) (hdT ▸ tx) (hdT ▸ ty)
      rwa [← hdT] at h
    · cases hf
  unfold Link.fnAt at hf
  split at hf
  · exact key (.inl rfl) hf
  · exact key (.inr ⟨_, rfl⟩) hf
  · cases hf

/-- Values at a kind and a type of `Link.classOk` that are lowered at the codes of the
link to values of the same normal form are of one class. -/
theorem classOk_csame [KeepsAdmitted O R.program] (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {U : Ty} (hk : L.classOk R k U = true) {x y a b : Value} (hx : CVal O R.program U x)
    (hy : CVal O R.program U y) (ha : VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK (L.sig R).cmap (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) :
    CSame O R.program U x y := by
  exact ck_csame (fun _ _ _ => instAt_ok) hO codesT_plain hK (link_kindsFn L R) (foCtors_link hS)
    (fnAt_csame hC) _ (Nat.lt_succ_self _) hk hx hy ha hb hc

/-- `classOk_csame` for the kinds and types of `Link.classOkT`. -/
theorem classOkT_csame [KeepsAdmitted O R.program] (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {U : Ty} (hk : L.classOkT R k U = true) {x y a b : Value} (hx : CVal O R.program U x)
    (hy : CVal O R.program U y) (ha : VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK (L.sig R).cmap (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) :
    CSame O R.program U x y :=
  ckT_csame (fun _ _ _ => instAt_ok) (fun _ _ _ => instAtT_ok) (fun _ h => toldTy_of_b h) hO codesT_plain hK
    (link_kindsFn L R) (foCtors_link hS) (fnAt_csame hC) _ (Nat.lt_succ_self _) hk hx hy ha hb hc

/-- Maps over Booleans or bit-vectors of `Link.argT` that are lowered at the codes of the link to tables of
the same lookups (`canonA`) are of one class: they are equal for the semantics (`canonK`). -/
theorem argT_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {A B : Ty} (ht : L.argT R A B = true) {x y a b : Value}
    (hx : OfTy R.ctors R.sorts (.MapType A B) x ∧ CVal O R.program (erase (.MapType A B)) x)
    (hy : OfTy R.ctors R.sorts (.MapType A B) y ∧ CVal O R.program (erase (.MapType A B)) y)
    (h1 : VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) (.MapType A B)) x a
      (linkCT O cd R L))
    (h2 : VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) (.MapType A B)) y b
      (linkCT O cd R L))
    (hc : canonA (.MapType A B) a = canonA (.MapType A B) b) :
    CSame O R.program (erase (.MapType A B)) x y := by
  obtain ⟨hf, hA, hB, hfo, hfT⟩ := argT_spec ht
  simp only [argK, ekOf_map_fin hf, Option.getD_none, argL_argK hA, argL_argK hB] at h1 h2
  rw [vk_own codesT_plain] at h1 h2
  have hfA : finTag (erase (erase A)) = true := by rw [erase_erase]; exact hf
  obtain ⟨hL, hkeys⟩ := valK_tab (K := (L.sig R).cmap) (C := codesT O R.program cd) hf hA
  have hw := argL_foK (E := L.foE R) (dsIn_link L R) (fun i h => Bool.or_eq_true_iff.mpr (.inl h))
    (richIn_link L R (fo := R.fo) fun _ h => h).el (plainSorts_erased hS) hB
  have hkB : KeyTy R.ctors R.sorts (erase B) := FoKeys.of_foKeys (P := R.program) (InputRead.fo_keys hfo)
  have vx := valTy_of_ofTy _ x _ (Nat.lt_succ_self _) hx.1 hfT
  have vy := valTy_of_ofTy _ y _ (Nat.lt_succ_self _) hy.1 hfT
  have hkc : KeyTyK R.ctors R.sorts (erase (.MapType A B)) := by
    refine KeyTyK.of_step ⟨.inr hfA, ?_, keyTyK_of_keyTy hkB⟩
    refine KeyTy.of_step ?_
    cases hE : erase A <;> rw [hE] at hf <;> trivial
  have hk : canonK x = canonK y := by
    cases hx with
    | intro hx _ =>
    cases hx with
    | @map _ _ tA tB xs d hxk hxw hxd hek _ _ =>
    cases hy with
    | intro hy _ =>
    cases hy with
    | @map _ _ tA' tB' ys e hyk hyw hyd hek' _ _ =>
    cases a <;> try (simp only [Own.VK] at h1; done)
    cases b <;> try (simp only [Own.VK] at h2; done)
    have nv : ∀ {zs : List MapEntry} {z : Value}, (∀ k w, MapEntry.MapEntry k w ∈ zs → OfTy R.ctors R.sorts B w) →
        OfTy R.ctors R.sorts B z → ∀ κ, noFin (mget zs z κ) = true := fun hw hd κ =>
      noFin_of_keyTy hkB (valTy_of_ofTy _ _ _ (Nat.lt_succ_self _) (mget_holds hw hd κ)
        (by simp only [erase, foTy, Bool.and_eq_true] at hfT; exact hfT.2))
    refine Own.vk_tab_canonK hK (foCtors_link hS) hL hw (by rw [erase_erase]; exact hkeys) h1 h2
      (hek.trans (erase_erase A).symm) (hek'.trans (erase_erase A).symm)
      (foV_of_fo (P := R.program) hfT vx) (foV_of_fo (P := R.program) hfT vy)
      (fun κ _ => nv hxw hxd κ) (fun κ _ => nv hyw hyd κ) ?_
    simp only [canonA, tabKeyOf, hf, ite_true, tabNF, Value.TupleV.injEq, List.map_inj_left] at hc
    intro κ' hκ'
    exact hc κ' (by rwa [← tabKeys_valK hf])
  exact .step ⟨hx.2.selfT, hy.2.selfT, .inl (.tr _ leafOks_self (.permK hfT hkc vx vy hk)
    (.permK hfT hkc vy vx hk.symm))⟩

mutual
/-- Values of a type of `argN` that are lowered at the codes of the link to values of the
same normal form are of one class. -/
theorem argN_csame [KeepsAdmitted O R.program] (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ {T : Ty}, L.argN R T = true → ∀ {x y a b : Value}, OfTy R.ctors R.sorts T x ∧ CVal O R.program (erase T) x →
      OfTy R.ctors R.sorts T y ∧ CVal O R.program (erase T) y →
      VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) x a (linkCT O cd R L) →
      VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) y b (linkCT O cd R L) →
      canonA T a = canonA T b → CSame O R.program (erase T) x y
  | .FunctionType As B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1 h2
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    have hdT : erase (L.dTy R g) = erase (.FunctionType As B) := by simp [Link.dTy, hT', he]
    have hclo : ∀ {v : Value}, OfTy R.ctors R.sorts (.FunctionType As B) v →
        ∃ ps b e, v = .ClosureV ps b e := fun h => by cases h; exact ⟨_, _, _, rfl⟩
    rw [← hdT]
    exact fn_csame hC (.inl rfl) h1 h2 hc (hclo hx.1) (hclo hy.1) (hdT ▸ hx.2) (hdT ▸ hy.2)
  | .PiType qs B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1 h2
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    have hdT : erase (L.dTy R g) = erase (.PiType qs B) := by simp [Link.dTy, hT', he]
    have hclo : ∀ {v : Value}, OfTy R.ctors R.sorts (.PiType qs B) v →
        ∃ ps b e, v = .ClosureV ps b e := fun h => by cases h; exact ⟨_, _, _, rfl⟩
    rw [← hdT]
    exact fn_csame hC (.inl rfl) h1 h2 hc (hclo hx.1) (hclo hy.1) (hdT ▸ hx.2) (hdT ▸ hy.2)
  | .RefinementType _ T _, hT, x, y, a, b, ⟨hx, hx'⟩, ⟨hy, hy'⟩, h1, h2, hc => by
    rw [canonA_refine] at hc
    simp only [Link.argN] at hT
    simp only [argK] at h1 h2
    rw [erase_refinement] at hx' hy' ⊢
    cases hx with
    | refine hx => cases hy with
      | refine hy => exact argN_csame hO hK hC hS hT ⟨hx, hx'⟩ ⟨hy, hy'⟩ h1 h2 hc
  | .TupleType Ts, hT, x, y, a, b, ⟨hx, hx'⟩, ⟨hy, hy'⟩, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN] at hT
    simp only [argK] at h1 h2
    cases hx with
    | tuple hx => cases hy with
      | tuple hy =>
      simp only [erase] at hx' hy' ⊢
      obtain ⟨_, he, tx⟩ := val_tuple hx'
      cases he
      obtain ⟨_, he, ty⟩ := val_tuple hy'
      cases he
      cases a <;> simp only [VK] at h1
      cases b <;> simp only [VK] at h2
      simp only [canonD, Value.TupleV.injEq] at hc
      exact csame_tuple (argNs_csame hO hK hC hS hT (forall_of_ofTys hx) tx (forall_of_ofTys hy) ty
        h1 h2 hc)
  | .SetType E, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨he, -⟩, hk⟩
    · exact argP_csame hK codesT_plain hS hT ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ h1 h2 hc hx.2.2 hy.2.2
    simp only [argK, he, Option.getD_none] at h1 h2
    simp only [erase] at hx hy ⊢
    exact classOk_csame hO hK hC hS (by simp only [Link.classOk, ck, Bool.or_eq_true]; exact .inl hk)
      hx.2 hy.2 h1 h2 hc
  | .MapType A B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with (hT | ⟨⟨⟨⟨he, ha⟩, hkt⟩, -⟩, hk⟩) | ht
    · have hcl : countless (erase A) = true := by
        simp only [Link.argP, argL, Bool.and_eq_true] at hT; exact hT.1.1.1.2
      rw [canonA_none (tabKeyOf_map_countless hcl), canonA_none (tabKeyOf_map_countless hcl)] at hc
      exact argP_csame hK codesT_plain hS hT ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ h1 h2 hc hx.2.2 hy.2.2
    swap
    · exact argT_csame hK hS ht hx hy h1 h2 hc
    rw [canonA_none (tabKeyOf_map_countless hkt.2), canonA_none (tabKeyOf_map_countless hkt.2)] at hc
    simp only [argK, he, Option.getD_none] at h1 h2
    simp only [erase] at hx hy ⊢
    refine classOk_csame hO hK hC hS ?_ hx.2 hy.2 h1 h2 hc
    have hfa := argL_foK (E := L.foE R) (dsIn_link L R) (fun i h => Bool.or_eq_true_iff.mpr (.inl h))
      (richIn_link L R (fo := R.fo) fun _ h => h).el (plainSorts_erased hS) ha
    simp only [Link.classOk, ck, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl ⟨⟨⟨by rw [argL_argK ha]; exact hfa, by simpa using hkt.2⟩, hkt⟩, hk⟩
  | .ADTType s Us, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at hT
    rcases hT with (hT | ⟨-, hk⟩) | hT
    · exact argP_csame hK codesT_plain hS hT ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ h1 h2 hc hx.2.2 hy.2.2
    · exact classOkT_csame hO hK hC hS hk hx.2 hy.2 h1 h2 hc
    · obtain rfl := low_eq hK (toldArg_spec hT).2.2.1 hx.2.1 hy.2.1 ((vk_own codesT_plain).mp h1)
        ((vk_own codesT_plain).mp h2) hc
      exact .step ⟨hx.2.selfT, hx.2.selfT, .inl
        (.tr _ leafOks_self (tcv_tr hx.2.1) (tcv_tr hx.2.1))⟩
  | .IntegerType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BooleanType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .UnitType, hT, x, y, a, b, hx, hy, h1, h2, hc | .CharType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .RealType, hT, x, y, a, b, hx, hy, h1, h2, hc | .StringType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .FPType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .RoundingModeType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BVType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .TypeParameter _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BagType _, hT, x, y, a, b, hx, hy, h1, h2, hc | .PropType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .SigmaType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [canonA, tabKeyOf] at hc
    simp only [Link.argN] at hT
    exact argP_csame hK codesT_plain hS hT ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ h1 h2 hc hx.2.2 hy.2.2
/-- `argN_csame` position by position. -/
theorem argNs_csame [KeepsAdmitted O R.program] (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ {Ts : List Ty}, L.argNs R Ts = true → ∀ {xs ys as bs : List Value},
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → CVals O R.program (erase_all Ts) xs →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) ys Ts → CVals O R.program (erase_all Ts) ys →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) xs as (linkCT O cd R L) →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) ys bs (linkCT O cd R L) →
      canonDs as = canonDs bs → RelTs (CSame O R.program) (erase_all Ts) xs ys
  | [], _, _, _, _, _, .nil, _, .nil, _, _, _, _ => by simp only [erase_all]; trivial
  | T :: Ts, hT, x :: xs, y :: ys, as, bs, .cons hx hxs, tx, .cons hy hys, ty, h1, h2, hc => by
    simp only [Link.argNs, Bool.and_eq_true] at hT
    simp only [erase_all] at tx ty ⊢
    simp only [argKs] at h1 h2
    obtain ⟨tx, txs⟩ := vals_cons tx
    obtain ⟨ty, tys⟩ := vals_cons ty
    cases as <;> simp only [VKs] at h1
    cases bs <;> simp only [VKs] at h2
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨argN_csame hO hK hC hS hT.1 ⟨hx, tx⟩ ⟨hy, ty⟩ h1.1 h2.1 (canonA_of_canonD _ hc.1),
      argNs_csame hO hK hC hS hT.2 hxs txs hys tys h1.2 h2.2 hc.2⟩
end
end

/-- The type of a variable in a context of erased types. -/
theorem ibVarTy_erase {Γ : List (Id × Ty)} {x : Id} :
    ibVarTy (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) x = (ibVarTy Γ x).map erase := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => simp only [List.map_cons, ctxL_cons, ibVarTy, ih]; split <;> rfl

/-- Arguments of the types `Ts`, at the link codes, and other values of those types related by
their kinds to lowered values of the same normal forms, are of one class at
the erased types, where each argument is related to itself: function values of a type with a dispatcher
whose type has the same erasure are of one class by their codes (`csame_of_vk`), and the others by
`argL_csame`. -/
theorem csames_of_vks {R : InputRead} {L : Link} {O : Oracle} [KeepsAdmitted O R.program]
    (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {ds : Insts} (hds : ds.name = L.nm)
    {fg : List (Ty × Id)} :
    ∀ {Ts : List Ty} {xs xs0 xs' : List Value},
      List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) xs Ts →
      List.Forall₂ (ArgT O R H) xs0 Ts →
      (∀ T ∈ Ts, (∃ h, isArrow T = true ∧
          (paramKind L.τ (L.ds R) fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) fg (L.cg R) T = .fn h n) ∧
          erase (L.dTy R h) = erase T) ∨ L.argC R T = true) →
      List.Forall₂ (fun v T => CVal O R.program (erase T) v) xs Ts →
      VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.ds R) fg (L.cg R))) xs xs' (linkCT O cd R L) →
      (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧ VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.ds R) fg (L.cg R))) xs0 xs'' (linkCT O cd R L)) →
      RelTs (CSame O R.program) (erase_all Ts) xs0 xs
  | [], _, _, _, .nil, .nil, _, _, _, _ => by simp [erase_all, RelTs]
  | T :: Ts, x :: xs, x0 :: xs0, xs', .cons h hr, .cons h0 hr0, hT, .cons hs hsr, h1,
      ⟨xs'', hse, h2⟩ => by
    cases xs' with
    | nil => simp [VKs] at h1
    | cons v' xs' =>
    cases xs'' with
    | nil => simp [VKs] at h2
    | cons v'' xs'' =>
      simp only [List.map_cons, VKs] at h1 h2
      simp only [canonAs, List.cons.injEq] at hse
      simp only [erase_all, RelTs]
      refine ⟨?_, csames_of_vks hO hK hC hS hds hr hr0 (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hsr
        h1.2 ⟨xs'', hse.2, h2.2⟩⟩
      rcases hT T List.mem_cons_self with ⟨g, har, hk, hdT⟩ | ha
      · have hse1 : canonD v'' = canonD v' := by
          rw [canonA_none (by cases T <;> simp_all [isArrow, tabKeyOf]),
            canonA_none (by cases T <;> simp_all [isArrow, tabKeyOf])] at hse
          exact hse.1
        exact .symm (hdT ▸ fn_csame hC hk h1.1 h2.1 hse1.symm (closure_of_arrow har h)
          (closure_of_arrow har h0.1.1) (by rw [hdT]; exact hs) (by rw [hdT]; exact ⟨h0.1.2, h0.2.2⟩))
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1 h2
        exact .symm (argN_csame hO hK hC hS ha.2 ⟨h, hs⟩ ⟨h0.1.1, h0.1.2, h0.2.2⟩ h1.1 h2.1 hse.1.symm)

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    (hF : FoData D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (foData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : qArgsT D SD Ts Ts' = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true)
    (hr : resOk D L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType ∧ fnRes L.fg U = none) :
    GraphTy (appGraph cd O R L C D) D s := by
  refine ⟨appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U,
    appGraph_app hT (hr.elim fnRes_resOk (·.2.2)), fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr, -⟩
    · exact appFun_ty hM hF (dataHasV_link hM hF hrm) (lowHasV_link hF hrf) hr vs v hv
    · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
      rw [hsr]; simp [HasV]
  · intro vs' v' hvs' he hv'
    rw [hp] at hvs hvs'
    have hl := hasVs_iff.mpr hvs
    have hl' := hasVs_iff.mpr hvs'
    obtain ⟨x, us, rfl⟩ : ∃ x us, vs = x :: us := by cases vs <;> simp_all [HasVs]
    obtain ⟨y, us', rfl⟩ : ∃ y us', vs' = y :: us' := by cases vs' <;> simp_all [HasVs]
    simp only [HasVs, List.map_cons, List.cons.injEq] at hl hl' he
    have hxy : canonD x = canonD y :=
      (trV_canonD hD hl.1 hl'.1 (by cases x <;> simp_all [HasV]; exact .prim rfl)
        (by cases y <;> simp_all [HasV]; exact .prim rfl) (by cases x <;> simp_all [HasV, noFin])
        (by cases y <;> simp_all [HasV, noFin])).mp he.1
    have := appFun_congr_canonA (cd := cd) (O := O) (R := R) (K := (L.sig R).cmap) (C := C)
      (CT := linkCT O cd R L) (ds := L.ds R) (H := L.argTyped R) (τ := L.τ) (τs := L.τs) (μ := L.μ)
      (fg := L.fg) (cg := L.cg R) (U := U) (argsRel_argsW (cd := cd) (O := O) (R := R) (L := L) (C := C)) hxy
      (trVs_canonAs hD hSD Ts us us' Ts' hTs' hl.2 hl'.2 he.2)
    rw [← this, hv] at hv'
    cases hv'
    rfl

/-- `appFun` gets stuck where it has no value. -/
theorem appFun_stuck {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty}
    {U : Ty} {W : List Value → List Value → Prop} {vs : List Value}
    (h : ∀ v, appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs ≠ .Ok v) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs = .Stuck := by
  unfold appFun at h ⊢
  split
  · split
    · next hh => exact absurd (dite_eq_left hh) (h _)
    · rfl
  · rfl

/-- With codes at erased types that give the function values of one class one code, results of one
class are lowered alike (`resOk_csame`), function values in their fields included. -/
theorem appFun_app_classN {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {K : CMap} (hC : ClassCd O R.program cd)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {j : Int} {w : Value} {xs xs' : List Value} {n : Int} {r : Value}
    (hw : TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j)
    (hargs : ∀ xs0, (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧
        VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts → RelTs (CSame O R.program) (erase_all Ts) xs0 xs)
    (hvr : VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hres : ∀ r0, CSame O R.program (erase U) r0 r →
      lowerR R.ctors R.sorts cd K τ τs μ ds U r0 = lowerR R.ctors R.sorts cd K τ τs μ ds U r) :
    appFun cd O R K (codesT O R.program cd) CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') =
      .Ok (lowerR R.ctors R.sorts cd K τ τs μ ds U r) :=
  appFun_appL hw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    have hfs := hb0.csame hC.1 hw.typed
    simp only [erase] at hfs
    obtain ⟨m, b, hb, hab⟩ := csame_apply hO hTW hfs (hargs xs0 hvr0 hxs0) hm
    have := Inox.Bridge.apply_ok_unique hO hb ha
    subst this
    exact hres _ hab) hvr hxs hxsS hW ha hr

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, hnd, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hnd.1 b hb')
    · exact absurd he (hnd.1 a ha')
    · exact eq_of_nodup_map hnd.2 ha' hb' he

/-- The parameters of the function values that a graph applies: of `argL`, or of `fnArg`, of typed
function values or of codes. -/
def ArgsL (L : Link) (R : InputRead) (Ts : List Ty) : Prop :=
  ∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
    fnArg (L.cg R) T = true

theorem argsL_of {L : Link} {R : InputRead} {Ts : List Ty}
    (h : Ts.all (fun T => L.argC R T || fnArg L.fg T ||
      fnArg (L.cg R) T) = true) : ArgsL L R Ts := fun T hT => by
  have := List.all_eq_true.mp h T hT
  simp only [Bool.or_eq_true, or_assoc] at this
  exact this

/-- What `appCheck` checks. -/
theorem appCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheck R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.quots = none →
        (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) ∧
      (L.quots = none → ArgsL L R Ts) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      ((∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType ∧
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ fnRes L.fg U = none ∧ L.appTy R g0 = some U) ∧
        ∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
          qArgsT (dataOf r) (foDatas (dataOf r)) Ts Ts' = true) ∨
        (∀ s ∈ freeSigs r, s.name ≠ g) ∧ ∃ T', L.resTo R r g U T' = true) := by
  unfold appCheck at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      obtain ⟨hAB, hSD, hm⟩ : _ ∧ _ ∧ _ := by
        simp only [Bool.and_eq_true] at hm
        exact ⟨hm.1.1, hm.1.2, hm.2⟩
      have hAB : L.quots = none → _ ∧ _ := fun h0 => by
        simp only [h0, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hAB; exact hAB
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      refine ⟨Ts, U, hx, hg, fun h0 => (hAB h0).1, fun h0 => argsL_of (hAB h0).2,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hSD, ?_⟩
      rcases hm with ⟨s, hs', ⟨hn, hr⟩, hp⟩ | ⟨hno, hUU⟩
      · split at hp
        · next Ts' hps =>
          refine .inl ⟨s, hs', hn, fun h0 => ?_, fun g0 h0 => ?_,
            Ts', hps, hp⟩
          · rcases resTo_spec hr with ⟨-, h⟩ | ⟨g0, _, _, hc, -⟩
            · exact h
            · rw [h0] at hc; cases hc
          · rcases resTo_spec hr with ⟨hc, -⟩ | ⟨g1, Ts1, U1, hc, hU, hI, hf, ha⟩
            · rw [h0] at hc; cases hc
            · rw [h0] at hc; cases hc
              exact ⟨hI, ⟨Ts1, U1, hU⟩, hf, ha⟩
        · cases hp
      · simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hno
        refine .inr ⟨hno, ?_⟩
        rcases hUU with ⟨hrc, hUU⟩ | ⟨p, -, -, s, -, -, hr⟩
        · exact ⟨U, by unfold Link.resTo; rw [Option.isNone_iff_eq_none.mp hrc]; exact hUU⟩
        · exact ⟨_, hr⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckT` checks. -/
theorem appCheckT_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckT R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.quots = none →
        (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) ∧
      (L.quots = none → ArgsL L R Ts) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      (∀ s ∈ sigsR r, s.name ≠ g) ∧ L.resCode g = none ∧ L.fnT.lookup g = some Ts.length ∧
      ((fnRes L.fg U).isSome = true ∨
        ∃ T, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T = true) := by
  unfold appCheckT at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
        ne_eq, Option.isNone_iff_eq_none] at hm
      obtain ⟨⟨⟨⟨⟨hAB, hSD⟩, hsR⟩, hrc⟩, hfn⟩, hr⟩ := hm
      have hAB : L.quots = none → _ ∧ _ := fun h0 => by
        simp only [h0, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hAB; exact hAB
      exact ⟨Ts, U, hx, hg, fun h0 => by simpa using (hAB h0).1,
        fun h0 => argsL_of (List.all_eq_true.mpr (by simpa using (hAB h0).2)),
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, by simpa using hSD, hsR, hrc, hfn,
        (Bool.or_eq_true_iff.mp hr).imp id fun h =>
          let ⟨s, _, hs⟩ := List.any_eq_true.mp h; ⟨s, hs⟩⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckN` checks. -/
theorem appCheckN_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckN R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ s ∈ sigsR r, s.name ≠ g) ∧ L.resCode g = none := by
  unfold appCheckN at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨hf, he⟩, hsR⟩, hs⟩, hφ⟩, hrc⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      exact ⟨Ts, U, hx, hg, fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hsR, hrc⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckL` checks of every link: the types and names, and, of the graphs that `Link.na`
doesn't have, what `appCheck` and `appCheckT` both check. -/
theorem appCheckL_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (∀ s ∈ freeSigs r, s.name = g → L.na.contains g = false) ∧
      (L.na.contains g = false → L.quots = none →
        (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
        ArgsL L R Ts ∧
        (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
        (L.resCode g = none → (fnRes L.fg U).isSome = true ∨
          ∃ T', resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true)) := by
  unfold appCheckL at h
  split at h
  · next hn =>
    obtain ⟨Ts, U, h1, h2, h5, h6, hsR, -⟩ := appCheckN_spec h
    exact ⟨Ts, U, h1, h2, h5, h6, fun s hs he =>
      absurd he (hsR s (List.mem_append_right _ hs)), fun h0 => by rw [hn] at h0; cases h0⟩
  next hn =>
  have hn : L.na.contains g = false := by simpa using hn
  split at h
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, -, -, -, hr⟩ := appCheckT_spec h
    exact ⟨Ts, U, h1, h2, h5, h6, fun _ _ _ => hn, fun _ hq => ⟨h3 hq, h4 hq, h7, fun _ => hr⟩⟩
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, hs⟩ := appCheck_spec h
    refine ⟨Ts, U, h1, h2, h5, h6, fun _ _ _ => hn, fun _ hq => ⟨h3 hq, h4 hq, h7, fun h0 => ?_⟩⟩
    rcases hs with ⟨s, -, -, hr, -⟩ | ⟨-, _, hUU⟩
    · exact .inr ⟨_, hr h0⟩
    · rcases resTo_spec hUU with ⟨-, h⟩ | ⟨g0, _, _, hc, -⟩
      · exact .inr ⟨_, h⟩
      · rw [h0] at hc; cases hc

/-- `appCheckL` where the results are codes is `appCheck`. -/
theorem appCheckL_res {R : InputRead} {r : TermSteps} {L : Link} {x g g0 : Id}
    (h : appCheckL R r L x g = true) (hrc : L.resCode g = some g0) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, -, hrc'⟩ := appCheckN_spec h
    rw [hrc] at hrc'; cases hrc'
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hrc', -⟩ := appCheckT_spec h
    rw [hrc] at hrc'; cases hrc'
  · exact h

/-- `appCheckL` of a function of the query is `appCheck`. -/
theorem appCheckL_plain {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) {s : Sig} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, hsR, -⟩ := appCheckN_spec h
    exact absurd hn (hsR s (List.mem_append_right _ hs))
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, hsR, -⟩ := appCheckT_spec h
    exact absurd hn (hsR s (List.mem_append_right _ hs))
  · exact h

/-- `Link.na` has no function that `rappCheck` accepts. -/
theorem rappCheck_na {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : L.na.contains g = false := by
  unfold rappCheck at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1.1.1
  · cases h

/-- What `rappCheck` checks. -/
theorem rappCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : ∃ Ts0 Ts U,
      L.xTy R x = some (.FunctionType Ts0 (.FunctionType Ts U)) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg (L.cg R) T = true) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ p ∈ L.ψ, p.2 ≠ g) ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ L.resTo R r g U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArgF (dataOf r) (foDatas (dataOf r)) T = true := by
  unfold rappCheck at h
  split at h
  · next Ts0 Ts U T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hc1⟩, he⟩, hs⟩, hφ⟩, hψ⟩, ⟨hS, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := h
    replace hc1 := fun T hT => (hc1 T hT)
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    split at hp
    · next Ts' hps =>
      exact ⟨Ts0, Ts, U, hx, hg, hc1, List.all_eq_true.mpr hS,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hψ, List.all_eq_true.mpr hSD, s, hs',
        hn, hr, Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
    · cases hp
  · cases h

theorem unintsCheck_spec {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) : (L.υ.map Prod.snd).Nodup ∧ ∀ f c, (f, c) ∈ L.υ →
      (∃ f' tps T, R.unintTys.find? (·.1 == L.fn f) = some (f', tps, T) ∧
        (L.θs.lookup f = none → tps = [] ∧ L.fn f = f) ∧
        (∀ θ, L.θs.lookup f = some θ → θ.length = tps.length ∧ R.fvTy f = none ∧
          L.fieldFnTy R f = none) ∧
        R.fnOk (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ ((∀ p ∈ L.ψr, p.2 ≠ c) ∧ ∀ p ∈ L.gt, p.1 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps, htot⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, hgt⟩, s, hs,
    ⟨hn, hp⟩, hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0, and_assoc] using htps, htot⟩,
    Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', ⟨hψr, hgt⟩, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

/-- The function values that the dispatcher of an uninterpreted function applies are of the type of
the function, at the type arguments of the instance that `f` names. -/
theorem unint_xTy {R : InputRead} {r : TermSteps} {L : Link} (hυ : unintsCheck R r L = true)
    {f c : Id} (hu : L.υ.lookup f = some c) {T : Ty} (hT : L.unintTyOf R f = some T) :
    L.xTy R f = some (plainTy T) := by
  obtain ⟨⟨f', tps, T0, hfd, htp0, htpθ, -⟩, hvn, -⟩ :=
    (unintsCheck_spec hυ).2 _ _ (Inox.Lowered.mem_of_lookup hu)
  obtain ⟨tps', T0', -, hfd', hl, rfl⟩ := unintTyOf_spec hT
  rw [hfd] at hfd'
  cases hfd'
  rcases hθs : L.θs.lookup f with _ | θ'
  · obtain ⟨rfl, hfn⟩ := htp0 hθs
    rw [hfn] at hfd
    rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]
  · obtain ⟨-, hnv, hnf⟩ := htpθ θ' hθs
    simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd, Link.unintTargs]

/-- A link without typing symbols guards no refinement of a result by typing symbols. -/
theorem uguardOf_nil {R : InputRead} {L : Link} (h : L.tys = []) (f : Id) : L.uguardOf R f = none := by
  have hs : ∀ {Ts : List Ty}, Ts.all (L.freePar R) = false → L.paramSyms R Ts = none := by
    intro Ts
    induction Ts with
    | nil => intro h; cases h
    | cons T Ts ih =>
      intro hT
      simp only [Link.paramSyms, symsBy]
      cases hf : L.freePar R T with
      | true =>
        rw [List.all_cons, hf, Bool.true_and] at hT
        have := ih hT
        simp only [Link.paramSyms] at this
        rw [this]
        split
        · next h => cases h
        · rfl
      | false =>
        have : L.paramSym R T = none := by
          simp only [Link.paramSym, hf, h, List.findSome?_nil, Option.map_none, Bool.false_eq_true, ite_false, ite_self]
        rw [this]
  unfold Link.uguardOf
  split
  · split
    · rfl
    · next hn =>
      exact hs (by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn; exact hn.2)
  · rfl

/-- What `guardSortsOk` checks of the parameters of an uninterpreted function of refined results. -/
theorem guardSortsOk_spec {R : InputRead} {r : TermSteps} {L : Link} (h : unintsCheck R r L = true)
    (ht : R.total = false) (hty : L.tys ≠ []) {f : Id} {ps : List Param} {U : Ty}
    {x : List Id × Id × Expr} (hf : (f, x) ∈ L.ur)
    (hfd : L.unintTyOf R f = some (.PiType ps U)) :
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∀ T ∈ param_types ps, ((((L.freePar R T = true ∨ L.fnPar R T = true) ∨
        collTy R.stepGt R.ctors R.sorts T = true) ∨ L.decDeep R T = true) ∨
          ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A) ∧
        deepParOk R r L T = true := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true] at h
  have hg := h.1.2
  unfold guardSortsOk at hg
  simp only [ht, Bool.false_or, Bool.and_eq_true] at hg
  have h2 := List.all_eq_true.mp ((Bool.or_eq_true_iff.mp hg.1.2).resolve_left
    fun h => hty (List.isEmpty_iff.mp h)) _ hf
  simp only [hfd, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at h2
  exact ⟨hg.1.1, fun T hT => (h2 T hT).symm⟩

/-- What `guardSortsOk` checks of the parameters of a guarded uninterpreted function accepted by
`Link.restypOf` via its refined-result branch (not only `L.ur`). -/
theorem guardSortsOk_restyp {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) (ht : R.total = false) {f c t : Id} {ps : List Param}
    {U : Ty} {ts : List (Option Id)} (hf : (f, c) ∈ L.υ)
    (hfd : L.unintTyOf R f = some (.PiType ps U)) (hts : L.uguardOf R f = some ts)
    (hna : (param_types ps).all (argAsIs (L.argTyped R) R.ctors R.sorts) = false)
    (htr : L.restypOf R f t = true) {t' : Id} {k' : LK} {U' : Ty}
    (hmt : (t', k', U') ∈ L.tys) (hte : t' = t) :
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∀ T ∈ param_types ps, ((((L.freePar R T = true ∨ L.fnPar R T = true) ∨
        collTy R.stepGt R.ctors R.sorts T = true) ∨ L.decDeep R T = true) ∨
          ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A) ∧
        deepParOk R r L T = true := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true] at h
  have hg := h.1.2
  unfold guardSortsOk at hg
  simp only [ht, Bool.false_or, Bool.and_eq_true] at hg
  have h2 := List.all_eq_true.mp hg.2 _ hf
  have hany : L.tys.any (fun q => L.restypOf R f q.1) = true :=
    List.any_eq_true.mpr ⟨(t', k', U'), hmt, by rwa [hte]⟩
  simp only [hts, hfd] at h2
  rw [ite_eq_left (by simp [hna, hany])] at h2
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at h2
  exact ⟨hg.1.1, fun T hT => (h2 T hT).symm⟩

theorem mergeKeyCheck_spec {D : List Data} {cs : List Constructor} {K : Ty}
    (h : mergeKeyCheck D cs K = true) :
    Inox.MergeFn.MergeKeyD D K ∧
      ∀ k, K = .ADTType k [] → ∀ c' c0 ps, lookup_ctor cs c' = .Ok (.Constructor c0 k ps) →
        ∃ y, ps = [.Param y .IntegerType] := by
  cases K with
  | IntegerType | BooleanType | RealType | BVType _ _ =>
    exact ⟨trivial, fun _ hK => by cases hK⟩
  | ADTType k args =>
    cases args with
    | nil =>
      simp only [mergeKeyCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
        Bool.or_eq_true] at h
      refine ⟨?_, ?_⟩
      · intro c0 d i fs hf hdn
        obtain ⟨hd, hi⟩ := findCtor_spec hf
        rcases h.1 d hd with hn | hall
        · exact absurd hdn hn
        · have := hall (c0, fs) (List.mem_of_getElem? hi)
          revert this
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
      · intro k' hkk c' c0 ps hl'
        cases hkk
        obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hl'
        rcases h.2 _ hmem with hn | hps
        · simp at hn
        · revert hps
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
    | cons _ _ => simp [mergeKeyCheck] at h
  | _ => simp [mergeKeyCheck] at h

/-- What `mergeCheck` checks of a function that merges maps. -/
theorem mergeCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {m : MergeEntry}
    (hm : mergeCheck R r L m = true) :
    (∃ e ∈ r.equations, (sigOf e).name = m.g) ∧
    (∃ p1 p2 p3 b, FunIn m.g [] [p1, p2, p3] b (linkProgram R r L) ∧
      Inox.MergeFn.mergeBodyOk (fun t => !R.exact && L.mergeTyped R m.c t || L.quots.isSome && (typingSyms r L).contains t)
        m.h m.c m.keyTy
        [(p1, .ks), (p2, .m1), (p3, .m2)] b = true ∧
      Inox.MergeFn.MergeKeyD (dataOf r) m.keyTy ∧
      (∀ k, m.keyTy = .ADTType k [] → ∀ c' c0 ps,
        lookup_ctor ((dataOf r).flatMap (ctorsOfDataR (L.refinements R))) c' =
          .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]) ∧
      ∃ s ∈ freeSigs r, s.name = m.h ∧
        s.params.map Prod.snd = [.IntegerType, .SetType m.keyTy,
          .MapType m.keyTy m.valTy, .MapType m.keyTy m.valTy] ∧
        s.ret = .MapType m.keyTy m.valTy) ∧
    (∃ s ∈ freeSigs r, s.name = m.c ∧ s.params = [] ∧ s.ret = .IntegerType) ∧
    m.h ≠ m.c ∧ L.appTy R m.h = none ∧ L.appTy R m.c = none ∧
    (∀ p ∈ L.υ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ m' ∈ L.mg, m'.h ≠ m.c) ∧ (∀ p ∈ L.φ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ m.h ∧ (sigOf e).name ≠ m.c) := by
  unfold mergeCheck at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, hc⟩, hhc⟩, hah⟩, hac⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hm
  refine ⟨?_, ?_, ?_, by simpa using hhc, by simpa using hah, by simpa using hac, ?_, ?_, ?_, ?_⟩
  · simp only [sigsOf, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hg
    exact hg
  · split at hb
    · next g0 tps ps pts rt b hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hb
      obtain ⟨⟨rfl, rfl⟩, hb⟩ := hb
      split at hb
      · next p1 p2 p3 =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hb
        obtain ⟨⟨hbo, hmk⟩, s, hs, hsn, hsh⟩ := hb
        obtain ⟨hD, hcs⟩ := mergeKeyCheck_spec hmk
        refine ⟨p1, p2, p3, b, ⟨_, _, hl⟩, hbo, hD, hcs, s, hs, hsn, ?_⟩
        revert hsh
        split
        · next K1 K2 B1 K3 B2 K4 B3 hp hr =>
          simp only [Bool.and_eq_true]
          rintro ⟨⟨⟨⟨⟨⟨hK1, hK2⟩, hK3⟩, hK4⟩, hB1⟩, hB2⟩, hB3⟩
          cases Inox.Lowered.tyEq_eq _ _ _ hK1
          cases Inox.Lowered.tyEq_eq _ _ _ hK2
          cases Inox.Lowered.tyEq_eq _ _ _ hK3
          cases Inox.Lowered.tyEq_eq _ _ _ hK4
          cases Inox.Lowered.tyEq_eq _ _ _ hB1
          cases Inox.Lowered.tyEq_eq _ _ _ hB2
          cases Inox.Lowered.tyEq_eq _ _ _ hB3
          exact ⟨hp, hr⟩
        · simp
      · simp at hb
    · cases hb
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨s, hs, ⟨hn, hp⟩, hr⟩ := hc
    refine ⟨s, hs, hn, hp, ?_⟩
    revert hr; cases s.ret <;> simp
  · simpa [List.all_eq_true] using hυ
  · simpa [List.all_eq_true] using hmg
  · simpa [List.all_eq_true] using hφ
  · simp only [sigsOf, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    exact he

/-- The graph of the functions that applications of function values call answers the calls of
the free function that a function that merges maps constrains with the merge. -/
theorem merge_graphH {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.h = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.h) :
    appGraph cd O R L C D m.h = some Inox.MergeFn.mergeG := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem merge_graphC {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.c = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.c) (hc : ∀ m' ∈ L.mg, m'.h ≠ m.c) :
    appGraph cd O R L C D m.c = some fun _ => .Ok (.IntV (mergeCode cd L m.c)) := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have hn : L.mg.any (·.h == m.c) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨m', hm', he⟩ := List.any_eq_true.mp h'
    exact hc m' hm' (by simpa using he)
  rw [ite_eq_right (by simp only [hn]; decide), ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem constCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {K V : Ty}
    (hc : constCheck R r L (g, K, V) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.params.map Prod.snd = [V] ∧ s.ret = .MapType K V) ∧
    (kind (dataOf r) (.MapType K V)).isSome = true ∧ L.appTy R g = none ∧
    (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold constCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hT⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hk, hT, hυ, fun m hm => ?_, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hp⟩, hr⟩ := h
    refine ⟨s, hs, hn, ?_, ?_⟩
    · split at hp
      · next V' hV => rw [hV, Inox.Lowered.tyEq_eq _ _ _ hp]
      · cases hp
    · split at hr
      · next K' V' hR =>
        simp only [Bool.and_eq_true] at hr
        rw [hR, Inox.Lowered.tyEq_eq _ _ _ hr.1, Inox.Lowered.tyEq_eq _ _ _ hr.2]
      · cases hr
  · exact hmg m hm
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that constant maps are lowered to calls of is the constant map
of its argument. -/
theorem const_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {c : Id × Ty × Ty} (hf : L.cs.find? (·.1 == g) = some c) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) :
    appGraph cd O R L C D g = some (Inox.Lowered.constG c.2.1 c.2.2) := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide), hf]
  rfl

/-- The functions that constant maps are lowered to calls of evaluate to the constant map of their
argument. -/
theorem constOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    {P : Program} (hc : ∀ c ∈ L.cs, constCheck R r L c = true) {g : Id}
    (h : L.cs.any (·.1 == g) = true) :
    Inox.Lowered.ConstOk (appGraph cd O R L C D) O P g ((L.cs.find? (·.1 == g)).map (·.2.1)) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
    rcases h' : L.cs.find? (·.1 == g) with _ | c0
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
    · exact ⟨c0, h'⟩
  have he0 : c0.1 = g := by simpa using List.find?_some hc0
  obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
    (V := c0.2.2) (hc _ (List.mem_of_find?_eq_some hc0))
  rw [he0] at hT hυc hmc
  exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc) fun K' h' => by
    rw [hc0] at h'; exact Option.some.inj h'

/-- What `tysCheck` checks of a typing symbol `g`: the free functions of the query named `g`
are of one parameter to the Booleans, no other table of the graph answers `g`, and `g` is no
function of the input and no equation of the query. -/
theorem tysCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : tysCheck R r L (g, k, T) = true) :
    (∀ s ∈ freeSigs r, s.name = g → ∃ A, s.params.map Prod.snd = [A] ∧ s.ret = .BooleanType ∧
      s.app = false ∧ s.fail = false) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ L.lf.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, hφ⟩, he⟩, -⟩ := hc
  refine ⟨fun s hs' hn => ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, hφ, he⟩
  · have h := hs s hs'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨⟨⟨hl, hr⟩, happ⟩, hfail⟩, -⟩
    · exact absurd hn h
    · obtain ⟨⟨x, A⟩, ha⟩ : ∃ a, s.params = [a] := by
        match s.params, hl with
        | [a], _ => exact ⟨a, rfl⟩
      refine ⟨A, by simp [ha], ?_, happ, hfail⟩
      revert hr
      cases s.ret <;> simp

/-- The parameter of a typing symbol that says of what type the lowerings that it holds of are
(`Link.symTy`) is of that type. -/
theorem tysCheck_symTy {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T A : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hA : L.symTy R T = some A) :
    ∀ s ∈ freeSigs r, s.name = g → s.params.map Prod.snd = [A] := by
  intro s hs hn
  unfold tysCheck at hc
  have h := (Bool.and_eq_true_iff.mp hc).2
  simp only [hA, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact Inox.Lowered.tysEqB_eq ((h s hs).resolve_left fun h => h hn)

/-- The parameter sort of a typing symbol of `symSortOk` lowers its type, at a plain kind, or is the
integers of the codes of the values of a type of functions, or is the sort of a type of elements
(`elemSym`), or of tuples of primitive values, or a wrapper's, or one without refined fields
(`plainSym`), or of a map over keys of a kind of tables (`tabSym`), or of a datatype of
`Link.refData`. -/
theorem symSortOk_field {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : symSortOk R r L (g, k, T) = true) {s} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    ∃ A, s.params.map Prod.snd = [A] ∧
      (k.plain = true ∧ (fieldTyOk L.μ T A = true ∨ A = .IntegerType) ∨
        ekIs L.τ (L.ds R) T k = true ∧ elemSym R r L T A = true ∨
        tupSym (dataOf r) T A = true ∨ wrapSymOk R r L k A = true ∨
        plainSym R r L T A = true ∨ tabSym R r L T A = true ∨
        k.plain = true ∧ fieldTyOk (L.refData R r) T A = true) := by
  simp only [symSortOk, List.all_eq_true] at hc
  have h := hc s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | hm
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      refine ⟨A, rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with (((((⟨hk, hm | ⟨-, hm⟩⟩ | hm) | ⟨-, hm⟩) | hm) | ⟨-, hm | hm⟩) | ⟨-, hm⟩) | hm
      · exact .inl ⟨hk, .inl hm⟩
      · exact .inl ⟨hk, .inr (by cases A <;> simp_all)⟩
      · exact .inr (.inl hm)
      · exact .inr (.inr (.inl hm))
      · exact .inr (.inr (.inr (.inl hm)))
      · exact .inr (.inr (.inr (.inr (.inl hm))))
      · exact .inr (.inr (.inl hm))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hm)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hm)))))
    | [] => simp
    | _ :: _ :: _ => simp

/-- The sort of the parameter of a typing symbol of a type of tuples that the check accepts, at a
plain kind. -/
theorem tysCheck_tup {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k k' : LK} {T T' : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hpl : k.plain = true)
    (ht : guardedTup T = some (T', k')) : tupSym (dataOf r) T T' = true := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨s, hs, hn⟩ := hc.1.1.1.1.1.1.1.1.1.1.1.2
  have h := hc.1.1.1.1.1.1.1.1.1.1.1.1 s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, hpl, ht, Bool.not_true,
    Option.isNone_some, Bool.false_eq_true, false_or] at h
  rcases h with h | ⟨-, hm⟩
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      obtain ⟨_, hg, -⟩ := tupSym_spec hm
      cases hg.symm.trans ht
      exact hm
    | [] => simp
    | _ :: _ :: _ => simp

/-- The graph answers a typing symbol that no other table answers as `typingGraph` does. -/
theorem typing_graph_eq {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {F : List Value → Result Value} (hf : typingGraph cd O R L C D g = some F)
    (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) :
    appGraph cd O R L C D g = some F := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp only [hf]; rfl

/-- The graph answers a typing symbol of `tys` that no other table answers with the typing of its
type. -/
theorem typing_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g g0 : Id} {k : LK}
    {T : Ty} (hf : L.tys.find? (·.1 == g) = some (g0, k, T)) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) :
    appGraph cd O R L C D g =
      some (typingGB (L.mngC O cd R g) D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T) :=
  typing_graph_eq (by simp only [typingGraph, hf]) hT hυ hm hcs hfp hl hlc hlf

/-- The graph answers a typing symbol of a type that mentions variables (`Link.tysD`) with the
typing of its type where they have their values. -/
theorem typingD_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) {g g0 : Id} {k : LK} {T : Ty}
    {δ : List (Id × Expr)} (h0 : L.tys.find? (·.1 == g) = none)
    (hf : L.tysD.find? (·.1 == g) = some (g0, k, T, δ)) :
    appGraph cd O R L C D g = some (typingGS D O R.program (L.sig R).cmap
      (L.fnCodes O cd R C T) (.Env [] (depEnv O R L.inBs δ)) k T) := by
  have he : g0 = g := by simpa using List.find?_some hf
  subst he
  obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys (g0, k, T)
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩)))
  exact typing_graph_eq (by simp only [typingGraph, h0, hf, Option.map_some]) hT hυ hmg hcs hfp hl
    hlc hlf

/-- The graph answers every typing symbol of the link by the typing of its type, in some
environment. -/
theorem typingAll_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) {g : Id} (hg : ∃ t ∈ L.tysAll, t.1 = g) :
    ∃ opn env k T, (g, k, T) ∈ L.tysAll ∧ (∀ A, opn.ty = some A → L.symTy R T = some A) ∧
      appGraph cd O R L C D g = some (typingGB opn D O R.program (L.sig R).cmap
        (L.fnCodes O cd R C T) env k T) := by
  cases h0 : L.tys.find? (·.1 == g) with
  | some t =>
    obtain ⟨g0, k, T⟩ := t
    have hm := List.mem_append_left (L.tysD.map fun t => (t.1, t.2.1, t.2.2.1))
      (List.mem_of_find?_eq_some h0)
    have he : g0 = g := by simpa using List.find?_some h0
    subst he
    obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys _ hm)
    exact ⟨L.mngC O cd R g0, _, k, T, hm, fun _ h => mng_ty h0 h, typing_graph h0 hT hυ hmg hcs hfp hl hlc hlf⟩
  | none =>
    cases h1 : L.tysD.find? (·.1 == g) with
    | some t =>
      obtain ⟨g0, k, T, δ⟩ := t
      have he : g0 = g := by simpa using List.find?_some h1
      subst he
      exact ⟨⟨true, none, .all⟩, _, k, T, List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some h1, rfl⟩), (fun _ h => by cases h),
        (typingD_graph htys h0 h1).trans (congrArg some typingGB_open.symm)⟩
    | none =>
      obtain ⟨t, ht, he⟩ := hg
      rcases List.mem_append.mp ht with ht | ht
      · exact absurd he (by simpa using List.find?_eq_none.mp h0 _ ht)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact absurd he (by simpa using List.find?_eq_none.mp h1 _ ht')

/-- The functions that the graph always answers (`Link.total`) never get stuck. -/
theorem answersNS_of_total {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (hcs : ∀ c ∈ L.cs, constCheck R r L c = true) (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true)
    (hnd : ((freeSigs r).map Sig.name).Nodup) {s : Sig} (hs : s ∈ freeSigs r)
    (h : L.total s.name = true) : AnswersNS (appGraph cd O R L C D) D s := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨c0, hc0⟩ : ∃ c, L.cs.find? (·.1 == s.name) = some c := by
      rcases h' : L.cs.find? (·.1 == s.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have he0 : c0.1 = s.name := by simpa using List.find?_some hc0
    obtain ⟨g0, K, V⟩ := c0
    obtain ⟨⟨s', hs', hsn, hsp, -⟩, -, hT, hυ, hm, -, -⟩ :=
      constCheck_spec (hcs _ (List.mem_of_find?_eq_some hc0))
    obtain rfl : s = s' := eq_of_nodup_map hnd hs hs' (he0.symm.trans hsn.symm)
    simp only at he0
    subst he0
    refine ⟨_, const_graph hc0 hT hυ hm, fun vs hvs => ?_⟩
    rw [hsp] at hvs
    match vs, hvs with
    | [_], .cons _ .nil => simp [Inox.Lowered.constG]
  · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
    obtain ⟨_, env, k, T, hm0, -, hG⟩ := typingAll_graph (cd := cd) (O := O) (C := C)
      (D := D) htys ⟨c, hc, by simpa using he⟩
    obtain ⟨A, hA, -⟩ := (tysCheck_spec (htys _ hm0)).1 s hs rfl
    refine ⟨_, hG, fun vs hvs => ?_⟩
    rw [hA] at hvs
    match vs, hvs with
    | [_], .cons _ .nil => simp [typingGB]

/-- The graph of a link whose typing symbols `tysCheck` accepts interprets them by `typingGB`. -/
theorem tysGraph_appGraph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    Inox.Rules.TysGraph (L.mngC O cd R) (appGraph cd O R L C D) D O R.program (L.sig R).cmap
      (L.fnCodes O cd R C) L.tys := by
  intro g g0 k T hf
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys _ hm)
  have he : g0 = g := by simpa using List.find?_some hf
  subst he
  exact typing_graph hf hT hυ hmg hcs hfp hl hlc hlf

/-- The interpretation of an uninterpreted function at the type arguments of the instance that `f`
names is of the type of the function there (`Link.unintTyOf`). -/
theorem interps_at {O : Oracle} {R : InputRead} (hit : R.InterpsTyped O) {L : Link} {f : Id} {T : Ty}
    (hT : L.unintTyOf R f = some T) {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hmi : Interpretation.Interpretation (L.fn f) (L.unintTargs f) ps pts r b ∈ R.interps) :
    FunTyped O R T (interpClosure T ps b) ∧
      O.has_type R.program (.Env [] []) (interpClosure T ps b) T = true ∧
      (R.refinedAt (L.fn f) = true → ResultsRefined O R T (interpClosure T ps b)) := by
  obtain ⟨tps, T0, hfm, -, hl, rfl⟩ := unintTyOf_spec hT
  exact hit.2.2 _ tps T0 hfm _ ps _ _ b hmi hl

theorem interpTy_at {R : InputRead} {L : Link} {f : Id} {T : Ty} (hT : L.unintTyOf R f = some T) :
    interpTy R (L.fn f) (L.unintTargs f) = T := by
  obtain ⟨tps, T0, -, hfd, -, rfl⟩ := unintTyOf_spec hT
  simp [interpTy, InputRead.unintTy, InputRead.unintTparams, hfd]

theorem interpAt_at {R : InputRead} {L : Link} {f : Id} {T : Ty} (hT : L.unintTyOf R f = some T)
    {f0 : Id} {θ : List Ty} {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (hl : lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok (.Interpretation f0 θ ps pts r b)) :
    interpAt R (L.fn f) (L.unintTargs f) = interpClosure T ps b := by
  simp only [interpAt, hl]
  exact congrArg (interpClosure · ps b) (interpTy_at hT)

/-- An uninterpreted function without type parameters that the link lowers the calls of has an
interpretation. -/
theorem interp_plain {O : Oracle} {R : InputRead} (hit : R.InterpsTyped O) {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) {f c : Id} (hu : L.υ.lookup f = some c)
    (hp : L.plainFn f = true) :
    ∃ i, lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok i := by
  obtain ⟨⟨f', tps, T0, hfd, htp0, -⟩, -⟩ :=
    (unintsCheck_spec hυ).2 _ _ (Inox.Lowered.mem_of_lookup hu)
  obtain ⟨rfl, hfn⟩ := htp0 (plainFn_spec hp).2
  have hff : f' = L.fn f := by simpa using List.find?_some hfd
  subst hff
  obtain ⟨ps0, _, _, b0, hmi0⟩ := hit.2.1 _ _ (List.mem_of_find?_eq_some hfd)
  rw [(ukey_spec (ukey_plain hp)).2]
  exact lookup_interpretation_some hmi0

/-- An uninterpreted function whose call has a value has an interpretation. -/
theorem unintEvalAt_interp {O : Oracle} {R : InputRead} {f : Id} {θ : List Ty} {fuel : Int}
    {vs : List Value} {v : Value} (hv : unintEvalAt noGraph O R.program fuel f θ vs = .Ok v) :
    ∃ i, lookup_interpretation R.interps f θ = .Ok i := by
  rw [unintEvalAt_unfolds] at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next hl => exact ⟨_, hl⟩
  · cases hv
  · cases hv

/-- The call of an uninterpreted function at the type arguments `θ` is the application of its
interpretation there, as a closure at any type `T` of the function. -/
theorem unintEvalAt_apply {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (T : Ty) {f : Id} {θ : List Ty} {fuel : Int} {vs : List Value} {v : Value}
    (hv : unintEvalAt noGraph O R.program fuel f θ vs = .Ok v) :
    ∃ ps pts r b, Interpretation.Interpretation f θ ps pts r b ∈ R.interps ∧
      apply O R.program true fuel (interpClosure T ps b) vs = .Ok v := by
  rw [unintEvalAt_unfolds] at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next f0 tps0 ps' pts r b hl =>
    obtain ⟨hmi, ps'', pts', r', b', hi⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi
    obtain ⟨h1, h2, rfl, rfl, rfl, rfl⟩ := hi
    subst f0 tps0
    split at hv
    · next bs' hbs' =>
      exact ⟨ps', pts, r, b, hmi,
        Inox.Truth.fapply_sound_guarded hO hTW (by rw [fapply_interp hpos hbs']; exact hv)⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The typing symbol of `Link.utypOf` has a Boolean value of every value. -/
theorem utyp_bool {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f t : Id} (ht : L.utypOf R f = some t)
    (v : Value) :
    ∃ gt b, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧ gt [v] = .Ok (.BoolV b) := by
  unfold Link.utypOf at ht
  split at ht
  · split at ht
    · obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      split at he
      · next t0 U hf =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact ⟨_, _, tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd)
          htys _ _ _ _ hf, rfl⟩
      · cases he
    · cases ht
  · cases ht

/-- The graph answers the typing symbol that the lowering assumes of the code of the
interpretation of an uninterpreted function (`Link.utypOf`) with `true` at that code: the
interpretation is a closure of the type of the function, which `typingGS` reads without its
refinements. -/
theorem utyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f t : Id} (ht : L.utypOf R f = some t)
    {i : Interpretation}
    (hl : lookup_interpretation R.interps (L.fn f) (L.unintTargs f) = .Ok i) :
    ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧
      gt [.IntV (cd (interpTy R (L.fn f) (L.unintTargs f)) (interpAt R (L.fn f) (L.unintTargs f)))] =
        .Ok (.BoolV true) := by
  unfold Link.utypOf at ht
  split at ht
  · next T hfd =>
    split at ht
    · next hfn =>
      obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      generalize hV : (if (!R.total || totalFnTy R.detTy T) = true then erase T else T) = V at he
      split at he
      · next t0 U hf =>
        obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp he
        obtain ⟨hk, hU⟩ := Bool.and_eq_true_iff.1 hc
        cases he
        have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
          _ _ _ _ hf
        refine ⟨_, hG, ?_⟩
        have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
        subst hUe
        obtain ⟨hmi, ps', _, _, b', rfl⟩ := lookup_interpretation_mem hl
        have hit2 := (interps_at hit hfd hmi).2.1
        rw [interpTy_at hfd, interpAt_at hfd hl]
        simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        have hVT : erase U = erase T ∧
            O.has_type R.program (.Env [] []) (interpClosure T ps' b') U = true := by
          subst hV
          split
          · next htot =>
            exact ⟨erase_erase T, has_type_erase_isFn hO hTW hfn
              (fun ht => by simpa [ht] using htot) hit2 []⟩
          · exact ⟨rfl, hit2⟩
        have hfU : isFnTy U = true := by
          rw [← isFnTy_erase_eq, hVT.1, isFnTy_erase_eq]; exact hfn
        refine holds_self (holdsC_fn hfU
          (.inl (typingAt_of ⟨interpClosure T ps' b', hVT.2, ?_⟩)))
        obtain ⟨B, hB, hb⟩ := fnCodes_code (O := O) (cd := cd) (L := L) (T' := T)
          hVT.1.symm (interpClosure T ps' b')
        split at hk
        · exact vk_any_of_vr (.code hB hb)
        · exact vk_code_of (by simpa only [codesAt_all] using hB) hb
        · cases hk
      · cases he
    · cases ht
  · cases ht

/-- `Link.instArrow` with the type parameters of the sort. -/
theorem instArrow_eq {L : Link} {R : InputRead} {i s' : Id} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts (L.srt i) = .Ok (.Sort s' tparams inv eq))
    (T : Ty) : L.instArrow R i T = arrowAt (tparams.zip (L.instTargs R i)) T := by
  unfold Link.instArrow Link.instTargs
  simp only [hs]
  cases tparams <;> simp

/-- The dispatcher that a field of function values of a sort of `fnSort` is matched with applies
function values of the type of the field at the instance of the sort. -/
theorem fnSort_disp {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s' f g : Id} {T0 : Ty} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts (L.srt i) = .Ok (.Sort s' tparams inv eq))
    {T1 : Ty} (harr : isFnTy T1 = true) (hk : L.fieldKind R i (.Param f T1) = .code g)
    (hty : (match L.fieldFnTy R (L.fieldKey i f) with
      | some U => tyEq 100 U (fnFieldTy (L.instArrow R i T0))
      | none => false) = true) :
    L.appTy R g = some (fnFieldTy (arrowAt (tparams.zip (L.instTargs R i)) T0)) := by
  obtain ⟨hnv, hg⟩ := fieldKind_code harr hk
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  simp only at hxT hgT
  split at hty
  · next U0 hU0 =>
    have hx : L.xTy R (L.fieldKey i f) = some U0 := by
      simp only [Option.isNone_iff_eq_none] at hnv
      simp [Link.xTy, hnv, hU0]
    rw [hx] at hxT
    cases hxT
    rw [hgT, Inox.Lowered.tyEq_eq _ _ _ hty, instArrow_eq hs]
  · cases hty

/-- The sorts that `cloSort` holds of are of `CloSorts`. -/
theorem cloSorts_spec {R : InputRead} {r : TermSteps} {L : Link} {S : List Id}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) (h : S.all (L.cloSort R S) = true) :
    L.CloSorts R S := by
  intro s hs
  have h := List.all_eq_true.mp h s hs
  unfold Link.cloSort at h
  split at h
  · next s' tps inv hsl =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hri, rfl⟩, -⟩, hl⟩, he⟩, hc⟩ := h
    refine ⟨tps, inv, hsl, hl, tysEqB_eq he, hri, fun c fs hm f T hf => ?_⟩
    have := hc _ hm
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
    have := this _ hf
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨hp, ht⟩ | ⟨⟨harr, hk⟩, hty⟩
    · exact .inl ⟨hp, tyEq_eq _ _ _ ht⟩
    · refine .inr ⟨harr, ?_⟩
      generalize hfk : L.fieldKind R s (.Param f
        (Inox.Simplified.substTy (tps.zip (L.instTargs R s)) T)) = k at hk
      cases k with
      | code g => exact ⟨g, _, rfl, fnSort_disp hψ hsl (isFnTy_arrowAt _ T ▸ harr) hfk hty, by rw [erase_fnFieldTy]; rfl⟩
      | _ => simp at hk
  · cases h

/-- Inox types the arguments of `ArgT` of the types of `argAsIs` as they are. -/
theorem has_type_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {H : Ty → Bool} {vars : List Binding} {a : Value} {T : Ty}
    (h : argAsIs H R.ctors R.sorts T = true) (ha : ArgT O R H a T) : O.has_type R.program (.Env [] vars) a T = true := by
  simp only [argAsIs, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨hf, he⟩, hH⟩
  · exact has_type_arg hO hTW ha.1.1 h
  · have h1 := ha.2.1 (by cases T <;> simp_all [isFnTy]) hH vars
    rwa [Inox.Lowered.tyEq_eq _ _ _ he] at h1

/-- `has_type_argAsIs` of each argument. -/
theorem have_types_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {H : Ty → Bool} {vars : List Binding} :
    ∀ {vs : List Value} {Ts : List Ty},
      Ts.all (argAsIs H R.ctors R.sorts) = true → List.Forall₂ (ArgT O R H) vs Ts →
      O.have_types R.program (.Env [] vars) vs Ts = true
  | [], [], _, _ => by rw [(hTW.so hO).have_types]; twf
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, T :: Ts, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨has_type_argAsIs hO hTW hT.1 h, have_types_argAsIs hO hTW hT.2 hr⟩

/-- `has_type_argAsIs` of each argument, of the parameters of a dependent type. -/
theorem params_have_types_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {H : Ty → Bool} :
    ∀ {ps : List Param} {vs : List Value} {vars : List Binding},
      (param_types ps).all (argAsIs H R.ctors R.sorts) = true →
      List.Forall₂ (ArgT O R H) vs (param_types ps) →
      O.params_have_types R.program (.Env [] vars) vs ps = true
  | [], [], _, _, _ => by rw [(hTW.so hO).params_have_types]; twf
  | [], _ :: _, _, _, h => by simp [param_types] at h
  | .Param _ _ :: _, [], _, _, h => by simp [param_types] at h
  | .Param x T :: ps, v :: vs, vars, hT, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at hT h
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨has_type_argAsIs hO hTW hT.1 h, params_have_types_argAsIs hO hTW hT.2 hr⟩

/-- The typing symbol of the results of an uninterpreted function (`Link.restypOf`) holds of what
they are lowered to: unconditionally when all parameters pass `argAsIs` or `Link.uguardOf R f = none`,
and otherwise on arguments where the domain guards of `Link.uguardOf` evaluate to `true` (#827). -/
theorem restyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCodes O R.program cd)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link} [PerLink O R L]
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hυ : unintsCheck R r L = true)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) (hnq : L.quots = none) {f c g t : Id}
    (hu : L.υ.lookup f = some c) (hg : L.ψ.lookup f = some g)
    (ht : L.restypOf R f t = true) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {vs : List Value}
    (hHas : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) {fuel : Int} {v : Value}
    (hv : unintEvalAt noGraph O R.program fuel (L.fn f) (L.unintTargs f) vs = .Ok v) {v' : Value}
    (hvk : VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L)) :
    (L.uguardOf R f = none →
      ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
        gt [v'] = .Ok (.BoolV true)) ∧
    ∀ ts, L.uguardOf R f = some ts → ∀ vs', VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs'
      (linkCT O cd R L) →
      (ts.length = vs'.length → ∀ gs, GuardVals (appGraph cd O R L (codesT O R.program cd) (dataOf r))
        ts vs' gs → gs.all id = true →
        ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
          gt [v'] = .Ok (.BoolV true)) ∧
      (ts.length ≠ vs'.length →
        ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
          gt [v'] = .Ok (.BoolV true)) := by
  have ht0 := ht
  rw [restypOf_eq] at ht
  unfold Link.restypOfAux at ht
  split at ht
  · next T g' t' k' U' hfd hg' hft =>
    rw [hg] at hg'
    cases hg'
    split at ht
    · next Ts U _ k0 hst hks =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨hcl, hcond⟩, hkk⟩, hkT⟩, hU'⟩ := ht
      -- the kinds of the applications are those of the plain type of `f`
      obtain ⟨hna, hk⟩ := sig_apps_inv hk
      obtain ⟨Ts0, U0, hxT, hgT, -, -, -, hL⟩ :=
        appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      obtain ⟨hS, hArgs, -⟩ := hL hna hnq
      rw [unint_xTy hυ hu hfd] at hxT
      have hT0 : Ts0 = erase_all Ts := by
        cases T <;> simp only [unintSigTys, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hst
        all_goals
          obtain ⟨rfl, rfl⟩ := hst
          simp only [plainTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
          first | exact hxT.1.symm | exact hxT.1.symm.trans (erase_params_types _)
      subst hT0
      simp only [hgT, Option.bind_some, funKinds, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hk hks
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨-, rfl⟩ := hks
      have hargE := (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt hArgs
        (argTys_per (O := O) hgT) hHas).2
      have hargs := argTs_of_erase (H := L.argTyped R) (fun _ => argTyped_erase) hargE
      -- the result, of its type `U` where the parameters are bound, is of the type `U'` of the
      -- typing symbol: `U` or the type that it refines is closed
      have hlift : ∀ E, O.has_type R.program (.Env [] E) v U = true →
          O.has_type R.program (.Env [] []) v U' = true := fun E hvE => by
        rcases hcl with hcl | ⟨hcb, hal⟩
        · have hvT := has_type_closedC hTW hcl hvE
          rcases hU' with h | h
          · rw [tyAlpha_has_type hTW h]; exact hvT
          · rw [tyAlpha_has_type hTW h]; exact has_type_base hO hTW U hvT
        · rw [tyAlpha_has_type hTW hal]
          exact has_type_closedC hTW hcb (has_type_base hO hTW U hvE)
      have hfin : O.has_type R.program (.Env [] []) v U' = true →
          ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
            gt [v'] = .Ok (.BoolV true) := fun hvT' => by
        have hG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd)
          htys _ _ _ _ hft
        refine ⟨_, hG, ?_⟩
        obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT' hvk)
        simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        exact holds_self (holdsC_of ⟨a, hl, v, hvT', ha⟩)
      by_cases hTs : Ts.all (argAsIs (L.argTyped R) R.ctors R.sorts) = true
      · have hvT : O.has_type R.program (.Env [] []) v U' = true := by
          obtain ⟨ps', _, _, b, hmi, happ⟩ := unintEvalAt_apply hO hTW T hv
          have hft := (interps_at hit hfd hmi).1
          unfold FunTyped at hft
          cases T <;> simp only [unintSigTys, reduceCtorEq, Option.some.injEq,
            Prod.mk.injEq] at hst
          · obtain ⟨rfl, rfl⟩ := hst
            exact hlift [] (((hft.2.2 vs (args_of_argT hargs)).answer hTW fuel v happ).2
              (have_types_argAsIs hO hTW hTs hargs))
          · obtain ⟨rfl, rfl⟩ := hst
            obtain ⟨bs, -, h⟩ := ((hft.2.2 vs (args_of_argT hargs)).answer hTW fuel v happ).2
              (params_have_types_argAsIs hO hTW hTs hargs)
            exact hlift _ h
        have hr0 := hfin hvT
        exact ⟨fun _ => hr0, fun _ _ _ _ => ⟨fun _ _ _ _ => hr0, fun _ => hr0⟩⟩
      · have hTsF : Ts.all (argAsIs (L.argTyped R) R.ctors R.sorts) = false :=
          Bool.eq_false_iff.mpr hTs
        rcases hcond with hbad | ⟨⟨hTref, _⟩, hdom⟩
        · exact absurd hbad hTs
        obtain ⟨ps, y, B, pred, rfl⟩ : ∃ ps y B pred, T = .PiType ps (.RefinementType y B pred) := by
          cases T
          case «PiType» ps U0 =>
            cases U0
            case RefinementType y B pred => exact ⟨ps, y, B, pred, rfl⟩
            all_goals (change false = true at hTref; cases hTref)
          all_goals (change false = true at hTref; cases hTref)
        simp only [unintSigTys, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        have hargO : List.Forall₂ (ArgOf O R) vs (param_types ps) := args_of_argT hargs
        have htyped : (R.refinedAt (L.fn f) = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true) →
            O.has_type R.program (.Env [] []) v U' = true := by
          intro hpt
          obtain ⟨ps', _, _, b, hmi, happ⟩ := unintEvalAt_apply hO hTW _ hv
          have hit0 := interps_at hit hfd hmi
          rcases hpt with htot | hpt
          · have hrr := hit0.2.2 htot
            obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids ps) vs (by
              rw [hargO.length_eq, param_types_len, Inox.Simplified.param_ids_length])
            exact hlift _ (hrr vs hargO fuel v happ bs hbs)
          · have hft := hit0.1
            unfold FunTyped at hft
            obtain ⟨bs, -, h⟩ := ((hft.2.2 vs hargO).answer hTW fuel v happ).2 hpt
            exact hlift _ h
        have hargP : List.Forall₂ (fun v T => ArgOf O R v (erase T) ∧ (isFnTy T = true →
            L.argTyped R (erase T) = true → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))
              vs (param_types ps) := by
          rw [erase_all_eq_map] at hargE
          exact (List.forall₂_map_right_iff.mp hargE).imp fun v T h =>
            ⟨h.1, fun hf ha E => by
              rw [← erase_erase T]; exact h.2.1 (by rw [isFnTy_erase_eq]; exact hf) ha E⟩
        refine ⟨fun hug => ?_, fun ts hts vs' hvs' => ?_⟩
        · rcases hdom with (htot | hfree) | hsome
          · exact hfin (htyped (.inl htot))
          · exact hfin (htyped (.inr (params_free (L := L) hO hTW hargP (List.all_eq_true.mp hfree))))
          · rw [hug] at hsome; cases hsome
        · obtain ⟨htot, hts'⟩ : R.total = false ∧ L.paramSyms R (param_types ps) = some ts := by
            have := hts
            simp only [Link.uguardOf, hfd] at this
            split at this
            · cases this
            · next hn => exact ⟨by revert hn; cases R.total <;> simp, this⟩
          have hlen : ts.length = vs'.length := by
            obtain ⟨hvl, hkl⟩ := Inox.Lowered.vks_length hvs'
            rw [uguardOf_length hfd hts, ← hvl, ← hkl, List.length_map,
              erase_all_eq_map, List.length_map]
          refine ⟨fun _ gs hgs hall => ?_, fun hne => absurd hlen hne⟩
          obtain ⟨hQ, hsorts⟩ := guardSortsOk_restyp hυ htot (Inox.Lowered.mem_of_lookup hu)
            hfd hts hTsF ht0 (List.mem_of_find?_eq_some hft) (by simpa using List.find?_some hft)
          have hsorts' : ∀ T ∈ param_types ps, L.decTy R T = true → L.freePar R T = false →
              collTy R.stepGt R.ctors R.sorts T = true ∨
                ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A :=
            fun T hT h1 h2 => by
              rcases (hsorts T hT).1 with (((h | h) | h) | h) | h
              · rw [h] at h2; cases h2
              · simp only [Link.decTy, Bool.and_eq_true] at h1
                have := argL_isFnTy h1.1
                rw [fnPar_isFnTy h] at this; cases this
              · exact .inl h
              · simp only [Link.decDeep, h1, Bool.not_true, Bool.false_and,
                  Bool.false_eq_true] at h
              · exact .inr h
          have : NotByResults := ⟨fun on => by
            rcases PerLink.tot (O := O) (R := R) (L := L) on with h | h
            · rw [h] at htot; cases htot
            · rw [h _ (Inox.Lowered.mem_of_lookup hu)] at hts; cases hts⟩
          have hDk : RkData O R.program (dataOf r) (L.sig R).cmap (rkIn (L.rkInsts R (dataOf r))) :=
            rkFix_ok (P := R.program) (fun h => by
              obtain ⟨fs, hl, -, hθ, -⟩ := link_kinds_inv h
              exact ⟨hθ, _, _, (Inox.Simplified.lookup_ctor_mem hl).1⟩) _ _
          have hks' : (erase_all (param_types ps)).map (paramKind L.τ (L.ds R) L.fg (L.cg R)) =
              (param_types ps).map (L.parKind R) := by
            rw [erase_all_eq_map, List.map_map]; rfl
          obtain ⟨gs0, hgs0, hgt0⟩ := params_of_syms hO hTW hCC hD hQ hM hK hDk (keysCDatas_all _)
            hts' hsorts' (fun T hT hdd t A hs hty => by
              have h := (hsorts T hT).2
              simp only [deepParOk, hdd, hs, hty, Bool.not_true, Bool.false_or, Option.any_some,
                deepSort, Bool.and_eq_true] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨hN, hq⟩, hkd⟩, hrk⟩, hfA⟩, hat⟩, hLt⟩, htg⟩ := h
              exact ⟨hN, hq, fragTy_of_kind hFo hkd, hrk, hfA, hat, hLt,
                fun g k U hf => by simpa only [Link.symTags, hf, Bool.and_eq_true] using htg⟩)
            hargP (hks' ▸ hvs')
            fun t ht g k T hf => ⟨fun hT => opn_uguard (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hu))
              hts ht hf hT, tysGraph_appGraph htys t g k T hf⟩
          have heq : gs = gs0 := GuardVals.unique hgs hgs0
          rw [heq] at hall
          exact hfin (htyped (.inr (hgt0 hall [])))
    · cases ht
  · cases ht

/-- The graph answers the typing symbols of the link at every value with a Boolean. -/
theorem typs_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) :
    TypBoolOk (L.sig R) (appGraph cd O R L C D) := by
  intro t ht
  obtain ⟨t', ht', he⟩ := List.any_eq_true.mp ht
  obtain ⟨opn, env, k, T, -, -, hG⟩ := typingAll_graph (cd := cd) (D := D) (O := O) (C := C) htys
    ⟨t', ht', by simpa using he⟩
  exact ⟨_, hG, fun v => ⟨_, rfl⟩⟩

/-- The typing symbols of `Link.valKindsOf` hold of what the values of their kinds are lowered to:
such a value is of the type of the symbol. -/
theorem valKinds_graph {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    ValTypOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (appGraph cd O R L (codesT O R.program cd) D) := by
  intro t k hk
  simp only [Link.sig, Link.valKindsOf] at hk
  split at hk
  · next t' k' U hft =>
    have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys _ _ _ _ hft
    refine ⟨_, hG, fun v v' hv hvk => ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · split at hk
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨hat, hal⟩, hS⟩, hkk⟩, hkT⟩ := hc
        obtain rfl := List.mem_singleton.mp hk
        rw [argL_paramKind hal] at hv
        have h0 := argL_ofTy (ds := L.ds R) (dsIn_link L R) (richIn_link L R fun _ h => h) hS hal hv
        have hvT : O.has_type R.program (.Env [] []) v U = true :=
          (Bool.or_eq_true_iff.1 hat).elim (has_type_arg hO hTW h0) (has_type_collPlain hO hTW h0)
        obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
        simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
      · cases hk
    · split at hk
      · next As B =>
        obtain ⟨g, -, hk⟩ := List.mem_flatMap.mp hk
        split at hk
        · next T hT =>
          split at hk
          · next he =>
            simp only [Bool.and_eq_true] at he
            obtain ⟨he, hgc⟩ := he
            obtain ⟨hk, hkk⟩ := List.mem_filter.mp hk
            simp only [Bool.and_eq_true] at hkk
            obtain ⟨hkk, hkT⟩ := hkk
            have hcd : CodeTy O R L g v := by
              rcases List.mem_cons.mp hk with rfl | hk
              · cases hv; assumption
              · obtain rfl := List.mem_singleton.mp hk
                cases hv; assumption
            obtain ⟨T', hT', -, hty, -⟩ := hcd
            rw [hT] at hT'
            cases hT'
            have hvT := hty hgc []
            rw [← Inox.Lowered.tyEq_eq _ _ _ he] at hvT
            obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
            simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
            exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
          · cases hk
        · cases hk
      · cases hk
  · cases hk

/-- `apply_has_type` of an oracle that types the values that it answers for. -/
theorem apply_has_type_tw {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (hf : O.has_type P env f (.FunctionType As B) = true) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) : O.has_type P env r B = true := by
  rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at hf
  cases f <;> simp only [Bool.and_eq_true, reduceCtorEq] at hf
  have h := hf.1.2
  rw [(hTW.so hO).function_has_type _ _ _ _ _ (by twf)] at h
  simp only [decide_eq_true_eq] at h
  have h := h vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at h
  exact h.2

/-- The typing symbols of `Link.apptypOf` hold of what the results of the applications of function values
are lowered to: Inox types the function values and their arguments, and so the results. -/
theorem apptyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} [PerLink O R L] (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    AppTypOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) noGraph
      (appGraph cd O R L (codesT O R.program cd) D) O R.program := by
  intro g t ht ks k hk
  simp only [Link.sig, Link.apptypOf, argC_argR] at ht
  split at ht
  · next t' k' U' Ts U hft hT =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨hcl, hU⟩, hkk⟩, hkT⟩, hS⟩, hTs⟩ := ht
    have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys _ _ _ _ hft
    refine ⟨_, hG, fun w vs fuel v v' hw hHas hv hvk => ?_⟩
    obtain ⟨-, hk⟩ := sig_apps_inv hk
    simp only [hT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hTs' := fun T h => by simpa only [Bool.and_eq_true, Bool.or_eq_true] using List.all_eq_true.mp hTs T h
    have hxs := (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt
      (fun T h => or_assoc.mp (hTs' T h).2) (argTys_per (O := O) hT) hHas).2
    have hE : erase_all Ts = Ts := by
      clear * - hTs'
      induction Ts with
      | nil => rfl
      | cons T0 Ts ih =>
        rw [erase_all_cons, Inox.Lowered.tyEq_eq _ _ _ (hTs' T0 (.head _)).1.2,
          ih fun T h => hTs' T (.tail _ h)]
    obtain ⟨T', hT', -, hty, -⟩ := hw
    rw [hT] at hT'
    cases hT'
    have hwt := hty hcl []
    simp only [erase, hE] at hwt
    have hvT := apply_has_type_tw hO hTW hwt
      (have_types_argAsIs hO hTW (List.all_eq_true.mpr fun T h => (hTs' T h).1.1) hxs)
      (Inox.Truth.fapply_sound_guarded hO hTW hv)
    rw [← Inox.Lowered.tyEq_eq _ _ _ hU] at hvT
    obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
    simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
    exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
  · cases ht

/-- What `Link.restypOf` reads of the typing symbol. -/
theorem restypOf_sym {R : InputRead} {L : Link} {f t : Id} (ht : L.restypOf R f t = true) :
    ∃ t' k' U', L.tys.find? (·.1 == t) = some (t', k', U') := by
  rw [restypOf_eq] at ht
  unfold Link.restypOfAux at ht
  split at ht
  · next h => exact ⟨_, _, _, h⟩
  · cases ht

/-- The typing symbol of the type that the result of an uninterpreted function refines
(`Link.rtypOf`) holds of what its results, values of that type, are lowered to. -/
theorem rtyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f g t : Id}
    {ps : List Param} {U : Ty} (hfd : L.unintTyOf R f = some (.PiType ps U))
    (hg : L.ψ.lookup f = some g) {ks : List LK} {k : LK} (hk : (L.sig R).apps g = some (ks, k))
    (ht : L.rtypOf R f = some t) {v : Value} (hv : OfTy R.ctors R.sorts (baseTy U) v) :
    ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧
      ∀ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) →
        gt [v'] = .Ok (.BoolV true) := by
  obtain ⟨-, hk⟩ := sig_apps_inv hk
  unfold Link.rtypOf at ht
  rw [hfd, hg] at ht
  simp only at ht
  split at ht
  · next ks1 k1 hks =>
    obtain ⟨T, hT, hfk⟩ := Option.bind_eq_some_iff.mp hks
    simp only [hT, Option.bind_some, hfk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, rfl⟩ := hk
    split at ht
    · next hat =>
      obtain ⟨⟨t1, k2, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      split at he
      · next t0 k' U' hf =>
        split at he
        · next hc =>
          cases he
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hkk, hU⟩, hkT⟩ := hc
          refine ⟨_, tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
            _ _ _ _ hf, fun v' hvk => ?_⟩
          have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
          subst hUe
          have hvT : O.has_type R.program (.Env [] []) v (baseTy U) = true :=
            has_type_arg hO hTW hv hat
          obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
          simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
          exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
        · cases he
      · cases he
    · cases ht
  · cases ht

/-- The type of a variable of the input other than one of function values or of dependent tuples
mentions no variable. -/
theorem closed_tyOf {R : InputRead} (hR : R.funTysOk = true) {x : Id} {T : Ty}
    (hx : R.vars.lookup x = some T) (hf : isFnTy (R.tyOf x T) = false)
    (hs : ∀ ps U, R.tyOf x T ≠ .SigmaType ps U) : closedIn 100 [] (R.tyOf x T) = true := by
  unfold InputRead.funTysOk at hR
  simp only [Bool.and_eq_true] at hR
  have hm := Inox.Lowered.mem_of_lookup hx
  have h1 := List.all_eq_true.mp hR.1.1 (x, T) hm
  have h3 := List.all_eq_true.mp hR.2 (x, T) hm
  simp only [hf, Bool.false_or] at h3
  unfold InputRead.tyOf at hf hs ⊢
  simp only at h1
  cases hl : R.funTys.lookup x with
  | none => exact (varClosed_spec h3).1
  | some T' =>
    rw [hl, Option.getD_some] at hf hs
    rw [Option.getD_some]
    simp only [hl, Bool.and_eq_true] at h1
    by_cases hS : ∃ A, T' = .SetType A
    · obtain ⟨A, rfl⟩ := hS
      simpa using h1.2
    by_cases hr : ∃ y B p, T' = .RefinementType y B p
    · obtain ⟨y, B, p, rfl⟩ := hr
      simpa using h1.2
    have he := Inox.Lowered.tyEq_eq 100 _ _ h1.1
    rw [(varTy_of_not_sigma hs (fun A h => hS ⟨A, h⟩) fun y B p h => hr ⟨y, B, p, h⟩).1] at he
    have hp : plainTy T' = T' := by cases T' <;> first | rfl | cases hf
    rw [← hp, he]
    exact (varClosed_spec h3).1

/-- What `Link.typedVars` says of the variables of the query that it types: a variable of no
function type, or one of a closed type of function values (`fnTypedAsm`). -/
theorem typedVars_spec {R : InputRead} {L : Link} {q g : Id} (h : (q, g) ∈ L.typedVars R) :
    (∃ x T T' k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = false ∧
      closedIn 100 [] (R.tyOf x T) = true ∧
      L.ctx R x = some (.Variable q, k) ∧ symKind k' k = true ∧
      L.tys.find? (·.1 == g) = some (g0, k', T') ∧ tyAlpha T' (R.tyOf x T) = true ∧
      L.fnKindOk R T' k = true) ∨ fnTypedAsm R L g q = true := by
  unfold Link.typedVars at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.mem_filterMap.mp h
  simp only at hx
  split at hx
  · next T q' k hT hctx =>
    split at hx
    · right
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx
      obtain ⟨t, ht, rfl, rfl⟩ := hx
      have h1 := List.find?_some ht
      exact h1
    · next hnf =>
      left
      split at hx
      · next g' k1 T1 _ =>
        split at hx
        · next g0 k' T' hf =>
          split at hx
          · next hok =>
            cases hx
            simp only [Bool.and_eq_true] at hok
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
            exact ⟨x, T, T', k, k', g0, hT, by simpa using hnf, h3, hctx, h1, hf, h2, h4⟩
          · cases hx
        · cases hx
      · cases hx
  · cases hx

/-- What `fnTypedAsm` says: `q` is the lowering of a function variable of the input, of a closed
function type, whose typing symbol, or that of the type with contracts on its parameters, is `g`. -/
theorem fnTypedAsm_spec {R : InputRead} {L : Link} {g q : Id} (h : fnTypedAsm R L g q = true) :
    ∃ x T T' k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = true ∧
      closedIn 100 [] (R.tyOf x T) = true ∧ L.ctx R x = some (.Variable q, k) ∧
      symKind k' k = true ∧ L.tys.find? (·.1 == g) = some (g0, k', T') ∧
      (tyAlpha T' (R.tyOf x T) = true ∨ widerFnTy R T' (R.tyOf x T) = true) ∧
      L.fnKindOk R T' k = true := by
  unfold fnTypedAsm at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
  simp only at hx
  split at hx
  · next T hT =>
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨hf, hc⟩, hm⟩ := hx
    split at hm
    · next q' k g0 k' T' hq hfd =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨rfl, hk⟩, hty⟩, hkT⟩ := hm
      exact ⟨x, T, T', k, k', g0, hT, hf, hc, hq, hk, hfd, hty, hkT⟩
    · cases hm
  · cases hx

/-- What `refTypedAsm` says: `q` is the lowering of a variable of the input whose type, with
refinements that the constraints of the input state, is the closed type of the typing symbol `g`. -/
theorem refTypedAsm_spec {R : InputRead} {L : Link} {g q : Id} (h : refTypedAsm R L g q = true) :
    ∃ x T T' T1 k k' g0, R.vars.lookup x = some T ∧ closedIn 100 [] (R.tyOf x T) = true ∧
      L.ctx R x = some (.Variable q, k) ∧ symKind k' k = true ∧
      L.tys.find? (·.1 == g) = some (g0, k', T') ∧
      refinedTy (R.query.flatMap (conjs 1000)) x (R.tyOf x T) T' = some T1 ∧
      closedIn 100 [] T1 = true ∧ L.fnKindOk R T' k = true := by
  unfold refTypedAsm at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
  simp only at hx
  split at hx
  · next T hT =>
    simp only [Bool.and_eq_true] at hx
    obtain ⟨hc, hm⟩ := hx
    split at hm
    · next q' k g0 k' T' hq hfd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨rfl, hk⟩, hkT⟩, hr⟩ := hm
      obtain ⟨T1, hr, hc1⟩ := (Option.any_eq_true _ _).mp hr
      exact ⟨x, T, T', T1, k, k', g0, hT, hc, hq, hk, hfd, hr, hc1, hkT⟩
    · cases hm
  · cases hx

/-- The invariant of a datatype holds of a value of the datatype: its call at an expression of
that value is `true`. -/
theorem inv_call_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsHeld O R.program) {bs : List Binding} {e : Expr}
    {s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (he : ∀ m, feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {w : List Binding} (hv : O.has_type R.program (.Env [] w) v (.ADTType s tps) = true)
    (hs : lookup_sort (boolSorts R.funs R.sorts) s = .Ok (.Sort s0 tparams (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (.FunctionInvocation f tps [e]) =
        .Ok (.BoolV true) := by
  have hsb := hs
  replace hs := (lookup_boolSorts_inv hs).1
  simp only [InputRead.program] at hv he ⊢
  have hv0 := hv
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps0 vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      have hwi := hTW.wf_adt_inv hO hv0 hc' hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hv
      obtain ⟨_, _, N, r, hN, hr⟩ := hv
      obtain rfl := holds_bool (hBI _ _ _ _ _ hsb _ _ _ _ _ hN) hr
      simp only [env_types] at hN
      have hN := hIH _ _ _ _ _ hs _ _ _ _ _ hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
          (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok hN
      simp [fevalA, feval_listA, he m, hcall, env_types]
    · simp at hv
  | _ => simp at hv

/-- The conjuncts of an expression that isn't a conjunction are itself. -/
theorem conjsOf_not_and {b : Expr} (h : ¬ ∃ cs, b = .And cs) : conjsOf b = [b] := by
  cases b <;> simp_all [conjsOf]

/-- The expression `q'` of the query holds in the reading `QH`, and evaluates to `true` where it has
no equality of function values. -/
def PHe (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (env : Env) (m : Int) (q' : Expr) : Prop :=
  QH G O P D S m Γ env q' ∧
    (hasFnEq D S Γ q' = false → feval G O P m env q' = .Ok (.BoolV true))

theorem phe_of_eval {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {q' : Expr}
    (h : feval G O P m env q' = .Ok (.BoolV true)) : PHe G O P D S Γ env m q' :=
  ⟨.bool h, fun _ => h⟩

/-- An implication holds where its condition is true and its conclusion holds. -/
theorem phe_implies {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {a q' : Expr}
    (ha : feval G O P m env a = .Ok (.BoolV true)) (h : PHe G O P D S Γ env m q') :
    PHe G O P D S Γ env m (.Implies a q') :=
  ⟨.impR h.1, fun hf => feval_implies_ok ha (h.2 (by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf; exact hf.2))⟩

/-- A variable of the query is equal to itself, whatever its type but the sets of function
values. -/
theorem varEq_holds {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data}
    (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P) {S : List Sig} {Γ : List (Id × Ty)}
    {env : Env} {m : Int} {y : Id} {T : Ty} {w : Value}
    (hq : (inferQ D S Γ (.Equals (.Variable y) (.Variable y))).isSome = true)
    (hT : Γ.lookup y = some T) (hns : ∀ As B, T ≠ .SetType (.FunctionType As B))
    (hw : lookup_var (env_vars env) y = .Ok w) (hv : HasV D w T) :
    PHe G O P D S Γ env m (.Equals (.Variable y) (.Variable y)) := by
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq
  have hev : feval G O P m env (.Variable y) = .Ok w := by simp only [fevalA, hw]
  cases inferQ_sound hD hF S Γ _ _ hq' with
  | leaf h =>
    cases h with
    | equals ha _ hE =>
      cases ha with
      | var hx _ =>
        rw [hT] at hx
        cases hx
        rcases hE with hE | ⟨As, B, rfl, _⟩ | ⟨A, rfl, As, B, rfl, _⟩
        · refine phe_of_eval ?_
          rw [feval_equals_ok hev hev, value_eq_hasV hD hO P hPD hE hv hv]
          simp
        · refine ⟨.fnEq ?_ hev hev rfl, fun h => ?_⟩
          · simp [tyE, hT, arrowTyB]
          · simp [hasFnEq, tyE, hT, arrowTyB] at h
        · exact absurd rfl (hns As B)

/-- An assumption that holds, on an expression that holds. -/
theorem PHe.assume {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {a b : Expr}
    (ha : feval_boolA (asmC G O P) G O P m env a = .Ok true) (hb : PHe G O P D S Γ env m b) :
    PHe G O P D S Γ env m (.Assume a b) := by
  refine ⟨.assume (fevalA_of_boolA ha) hb.1, fun hf => ?_⟩
  have hb' := hb.2 (by simpa [hasFnEq] using hf)
  simp [fevalA, ha, hb']

/-- Where the conjuncts that `guardStrip` removes are `true`, an expression holds, or doesn't, in
the reading `QH`, as what `guardStrip` leaves of it. -/
theorem guardStrip_qh {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {hd : Expr → Bool} :
    ∀ k q, (∀ e ∈ stripGuards hd k q, feval G O P m env e = .Ok (.BoolV true)) →
      (QH G O P D S m Γ env (guardStrip hd k q) → QH G O P D S m Γ env q) ∧
      (QF G O P D S m Γ env (guardStrip hd k q) → QF G O P D S m Γ env q)
  | 0, q, _ => by simp [guardStrip]
  | k + 1, q, H => by
    have hT := fun v => guardStrip_eval' (A := asmC G O P) (G := G) (O := O) (P := P) (n := m)
      (env := env) (hd := hd) (k + 1) q v H
    unfold guardStrip at hT ⊢
    split
    · rename_i a b
      simp only at hT
      have H1 : ∀ e ∈ (condsOf a).filter hd, feval G O P m env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have ih := guardStrip_qh k b (D := D) (S := S) (Γ := Γ) (m := m) (env := env) (hd := hd)
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split
      · next hr =>
        have ha := guardRest_true' H1 hr (fun _ h => by cases h)
        exact ⟨fun h => .assume ha (ih.1 h), fun h => .assume ha (ih.2 h)⟩
      · next a' hr =>
        simp only [hr] at hT
        have ha := fun h' => guardRest_true' H1 hr (fun _ h => by cases h; exact h')
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | assume hp hb => exact .assume (ha hp) (ih.1 hb)
          | bool h => exact .bool (hT _ h)
        · cases h with
          | assume hp hb => exact .assume (ha hp) (ih.2 hb)
          | bool h => exact .bool (hT _ h)
    · rename_i a b
      simp only at hT
      have H1 : ∀ e ∈ (condsOf a).filter hd, feval G O P m env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have ih := guardStrip_qh k b (D := D) (S := S) (Γ := Γ) (m := m) (env := env) (hd := hd)
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split
      · next hr =>
        have ha := guardRest_true' H1 hr (fun _ h => by cases h)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | not h => exact .not (.imp (.bool ha) (ih.2 h))
          | bool h => simp only [hr] at hT; exact .bool (hT _ h)
        · cases h with
          | not h => exact .not (.impR (ih.1 h))
          | bool h => simp only [hr] at hT; exact .bool (hT _ h)
      · next a' hr =>
        simp only [hr] at hT
        have hneg : ∀ (e : Expr) (c : Bool), feval G O P m env e = .Ok (.BoolV c) →
            feval G O P m env (.Not e) = .Ok (.BoolV !c) := fun e c h => by
          simp [fevalA, feval_boolA, h]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | not h =>
            cases h with
            | imp ha hb => exact .not (.imp ha (ih.2 hb))
            | bool h => exact .bool (hT _ (hneg _ _ h))
          | bool h => exact .bool (hT _ h)
        · cases h with
          | not h =>
            cases h with
            | impL ha => exact .not (.impL ha)
            | impR hb => exact .not (.impR (ih.1 hb))
            | bool h => exact .bool (hT _ (hneg _ _ h))
          | bool h => exact .bool (hT _ h)
    · exact ⟨id, id⟩

/-- `guardStrip` leaves no equality of function values where there was none. -/
theorem guardStrip_noFnEq {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {hd : Expr → Bool} :
    ∀ k q, hasFnEq D S Γ q = false → hasFnEq D S Γ (guardStrip hd k q) = false
  | 0, q, h => by simpa [guardStrip] using h
  | k + 1, q, h => by
    unfold guardStrip
    split
    · have h' := guardStrip_noFnEq (hd := hd) k _ (by simpa [hasFnEq] using h)
      split
      · exact h'
      · simpa [hasFnEq] using h'
    · simp only [hasFnEq, Bool.or_eq_false_iff] at h
      have h' := guardStrip_noFnEq (hd := hd) k _ h.2
      split <;> simp [hasFnEq, h.1, h']
    · exact h

/-- `PHe` of what `guardStrip` leaves of an expression, where what it removes is `true`. -/
theorem guardStrip_phe {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {hd : Expr → Bool} (k : Nat) (q : Expr)
    (H : ∀ e ∈ stripGuards hd k q, feval G O P m env e = .Ok (.BoolV true))
    (h : PHe G O P D S Γ env m (guardStrip hd k q)) : PHe G O P D S Γ env m q :=
  ⟨(guardStrip_qh k q H).1 h.1, fun hf => guardStrip_eval' k q _ H (h.2 (guardStrip_noFnEq k q hf))⟩

/-- What an expression under assumptions that `hd` accepts needs to hold: that the assumptions
hold, and that what `ok` accepts under them does. -/
theorem typedAsmsOk_holds {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {hd ok : Expr → Bool}
    (hAsm : ∀ a, hd a = true → ∃ N : Int, ∀ m, N ≤ m →
      feval_boolA (asmC G O P) G O P m env a = .Ok true)
    (hok : ∀ b, ok b = true → ∃ N : Int, ∀ m, N ≤ m → PHe G O P D S Γ env m b) :
    ∀ n q', typedAsmsOk hd ok n q' = true →
      ∃ N : Int, ∀ m, N ≤ m → PHe G O P D S Γ env m q' := by
  intro n
  induction n with
  | zero => intro q' h; simp [typedAsmsOk] at h
  | succ n ih =>
    intro q' h
    cases q' with
    | Assume a b =>
      simp only [typedAsmsOk, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨ha, hb⟩ | h
      · obtain ⟨Na, hNa⟩ := hAsm a ha
        obtain ⟨Nb, hNb⟩ := hb.elim (hok b) (ih b)
        exact ⟨max Na Nb, fun m hm => .assume (hNa m (le_trans (le_max_left _ _) hm))
          (hNb m (le_trans (le_max_right _ _) hm))⟩
      · -- the conjunction of an assumption that holds with another one `c`
        split at h
        · rename_i a1 c
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨ha, hb⟩ := h
          obtain ⟨Na, hNa⟩ := hAsm a1 ha
          obtain ⟨Nb, hNb⟩ := hb.elim (hok _) (ih _)
          refine ⟨max Na Nb, fun m hm => ?_⟩
          have hA' := hNa m (le_trans (le_max_left _ _) hm)
          have hB' := hNb m (le_trans (le_max_right _ _) hm)
          have hand (hc : feval_boolA (asmC G O P) G O P m env c = .Ok true) :
              feval_boolA (asmC G O P) G O P m env (.And [a1, c]) = .Ok true := by
            rw [feval_boolA, fevalA, feval_andA, hA']
            simp only [dite_true, feval_andA, hc]
          have hinv (he : feval G O P m env (.Assume c b) = .Ok (.BoolV true)) :
              feval G O P m env (.Assume (.And [a1, c]) b) = .Ok (.BoolV true) := by
            rw [fevalA] at he
            split at he
            · rename_i bc hc
              split at he
              · subst_vars
                rw [fevalA, hand hc]
                simp [he]
              · cases he
            · cases he
            · cases he
          refine ⟨?_, fun hf => hinv (hB'.2 (by simpa [hasFnEq] using hf))⟩
          cases hB'.1 with
          | assume hp hb => exact .assume (fevalA_of_boolA (hand (by rw [feval_boolA, hp]))) hb
          | bool he => exact .bool (hinv he)
        · simp at h
    | _ => simp [typedAsmsOk] at h

/-- What `typedAsm` says. -/
theorem typedAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : typedAsm R L Γs a = true) :
    (∃ g q, a = .FunctionInvocation g [] [.Variable q] ∧
      (((q, g) ∈ L.typedVars R ∨ fnTypedAsm R L g q = true) ∨ refTypedAsm R L g q = true)) ∨
    (∃ g e, a = .FunctionInvocation g [] [e] ∧
      (pathTypedAsm R L g e = true ∨ witTypedAsm R L g e = true ∨ depTypedAsm R L g e = true)) ∨
    (∃ x T, R.vars.lookup x = some T ∧ closedIn 100 [] (R.tyOf x T) = true ∧
      unfTypingOk R L (fun _ => false) (L.ctx R) L.parts 40 (.Variable x) (R.tyOf x T) none a = true) ∨
    setTypingAsm R L Γs a = true := by
  simp only [typedAsm, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · next g q =>
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h
      exact .inl ⟨g, q, rfl, h⟩
    · cases h
  · split at h
    · next g e =>
      simp only [Bool.or_eq_true, or_assoc] at h
      exact .inr (.inl ⟨g, e, rfl, h⟩)
    · cases h
  · obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
    simp only at hx
    split at hx
    · next T hT =>
      simp only [Bool.and_eq_true] at hx
      exact .inr (.inr (.inl ⟨x, T, hT, hx.1, hx.2⟩))
    · cases hx
  · exact .inr (.inr (.inr h))

/-- What `setTypingAsm` says. -/
theorem setTypingAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : setTypingAsm R L Γs a = true) :
    ∃ q B0 B1 e rest b x T U, a = .IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
        (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
          (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b) ∧
      e ≠ rest ∧ Γs.lookup e = some .IntegerType ∧ Γs.lookup rest = some (.SetType .IntegerType) ∧
      L.pre e = none ∧ L.pre rest = none ∧ (L.wkeys R).lookup e = none ∧
      (L.wkeys R).lookup rest = none ∧ L.lc.lookup e = none ∧ L.lm.lookup rest = none ∧
      (∃ e0, L.sd.find? (·.2.1 == e) = some (x, e0, rest)) ∧
      (∃ e1 r1, L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) ∧
      R.vars.lookup x = some T ∧ R.tyOf x T = .SetType U ∧ intRefTy 100 U = true ∧
      L.ctx R x = some (.Variable q, .mset (some .IntegerType) .int) ∧
      ∀ c ∈ conjsOf b, refTypingAt R L (.Variable e) .int U c = true ∨
        ∃ g g0, c = .FunctionInvocation g [] [.Variable rest] ∧
          L.tys.find? (·.1 == g) = some (g0, .mset (some .IntegerType) .int, .SetType U) := by
  unfold setTypingAsm at h
  split at h
  · next q B0 q' B1 e rest b =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hne⟩, hΓe⟩, hΓr⟩, hpe⟩, hpr⟩, hwe⟩, hwr⟩, hlc⟩, hlm⟩, h⟩ := h
    subst hq
    have hΓe' : Γs.lookup e = some .IntegerType := by
      split at hΓe
      · assumption
      · cases hΓe
    have hΓr' : Γs.lookup rest = some (.SetType .IntegerType) := by
      split at hΓr
      · assumption
      · cases hΓr
    split at h
    · next x e0 rest0 x' e1 r1 hf1 hf2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hr0, hx'⟩, h⟩ := h
      subst hr0 hx'
      split at h
      · next T hT =>
        split at h
        · next U hU =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hU', hctx⟩, hcs⟩ := h
          have hctx' : L.ctx R x' = some (.Variable q', .mset (some .IntegerType) .int) := by
            revert hctx
            split
            · next q0 hq0 => simp only [beq_iff_eq]; rintro rfl; exact hq0
            · simp
          refine ⟨q', B0, B1, e, rest0, b, x', T, U, rfl, hne, hΓe', hΓr', hpe, hpr, hwe, hwr, hlc, hlm,
            ⟨e0, hf1⟩, ⟨e1, r1, hf2⟩, hT, hU, hU', hctx', fun c hc => ?_⟩
          have := hcs c hc
          simp only [Bool.or_eq_true] at this
          rcases this with h1 | h2
          · exact .inl h1
          · refine .inr ?_
            split at h2
            · next g rest' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · next g0 T' hf =>
                obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h2
                exact ⟨g, g0, rfl, hf⟩
              · cases h2
            · cases h2
        · cases h
      · cases h
    · cases h
  · cases h

/-- The call of a function that the graph answers with the typing of a type at an expression whose
value is the lowering of a value of the type is `true`. -/
theorem typingGB_call {opn : Mng} {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Codes} {g : Id} {k : LK} {T : Ty} {env0 : Env}
    (hg : G g = some (typingGB opn D O Ps K C env0 k T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w) (hw : TypingAtC O Ps K C opn.ct env0 k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true := by
  have hn' : ¬ n ≤ 0 := by omega
  rw [feval_boolA, fevalA, feval_listA, he, feval_listA]
  simp only
  rw [fcallA]
  simp only [hn', dite_false, hg, Inox.Joined.typingGB_of (D := D) hw]

/-- The call of a typing symbol of the graph at an expression whose value is the lowering of a
value of its type, at a kind like that of the symbol, is `true`. -/
theorem typingSym_call {opn : Id → Inox.Joined.Mng} {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Ty → Codes} {tys : List (Id × LK × Ty)}
    (hG : Inox.Rules.TysGraph opn G D O Ps K C tys) {g g0 : Id} {k : LK} {T : Ty}
    (hf : tys.find? (·.1 == g) = some (g0, k, T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w)
    (hw : TypingAtC O Ps K (C T) (opn g).ct (.Env [] []) k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true :=
  typingGB_call (hG g g0 k T hf) hn he hw

/-- A conjunction of conjuncts that are `true` is `true`. -/
theorem feval_andA_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} :
    ∀ {cs : List Expr}, (∀ c ∈ cs, feval_boolA A G O P n env c = .Ok true) →
      feval_andA A G O P n env cs = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | c :: cs, h => by
    rw [feval_andA]
    simp only [h c List.mem_cons_self, dite_true]
    exact feval_andA_true fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-- The component of a tuple of a tuple type is of the type at its position. -/
theorem nth_have_types {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {E : Env} :
    ∀ {Ts : List Ty} {vs : List Value} {i : Nat} {U : Ty},
      O.have_types P E vs Ts = true → Ts[i]? = some U →
      ∃ u, nth vs (i + 1) = .Ok u ∧ O.has_type P E u U = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp at h
  | T :: Ts, v :: vs, i, U, h, hi => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, by simp [nth], h.1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨u, hu, ht⟩ := nth_have_types hO hTW h.2 hi
      refine ⟨u, ?_, ht⟩
      rw [nth, dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [← hu]; congr 1; omega

end Inox.Joined
