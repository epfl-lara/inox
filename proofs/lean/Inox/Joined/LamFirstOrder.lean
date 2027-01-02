/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FirstOrder
public import Inox.Joined.LamSim
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Lowering with lambdas, without other function values

`ApplyLams` is `ApplyOnly` where the signature may name lambdas by constants (`LSig.lams`). The
constraints of the query that `holdsCheck` accepts then hold where those of the input do
(`holds_applyLams`), with any graph `Gs` that the input is read with, if the graph of the query
answers the constants of the lambdas with the lowerings of their closures (`LamOk`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn IsPrim)

/-- The signature `S` lowers no function values but those that dispatchers apply (`LSig.apps`) and
the closures of the lambdas that it names by constants (`LSig.lams`), and no merges of maps or
operations on floating-point numbers. It may lower constant maps (`LSig.consts`). -/
structure ApplyLams (S : LSig) : Prop where
  tenv : S.tenv = absTys S.abs
  utyp : ∀ f θ, S.utyp f θ = none
  restyp : ∀ f θ t, S.restyp f θ t = false
  gfuns : ∀ f, S.gfuns f = none
  valKinds : ∀ t, S.valKinds t = []
  apptyp : ∀ g t, S.apptyp g t = false
  fps : ∀ g, S.fps g = none
  tysI : ∀ t, S.tysI t = none
  qfn : ∀ T, S.qfn T = none
  typs : ∀ t, S.typs t = false
  invSorts : S.invSorts = []
  noLoose : S.loose = false
  quots : S.hasQuots = true

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- Next to quotients, nothing is said of the results of function values. -/
theorem ApplyLams.pred (hS : ApplyLams S) {A : Asm} : Inox.Simplified.Results S.tab Cd Gs O Ps A :=
  LSig.results_none (.inl hS.quots)

/-- The type parameters of the input are their own types. -/
theorem ApplyLams.tyOk0 (hS : ApplyLams S) (hO : O.Sound) : TyOk0 O S := fun _ he => by
  rw [hS.tenv]; exact tyOk_abs hO _ he

mutual
/-- A closed type has its type parameters, none, bound in any `Θ`. -/
theorem boundTy_of_closedTy (Θ : List (Id × Ty)) : ∀ {t : Ty}, closedTy t = true → boundTy Θ t = true
  | .TypeParameter _, h => by simp [closedTy] at h
  | .TupleType ts, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTys_of_closedTys Θ h
  | .SetType u, h | .BagType u, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTy_of_closedTy Θ h
  | .MapType u w, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTy_of_closedTy Θ h.1, boundTy_of_closedTy Θ h.2, Bool.and_self]
  | .FunctionType ts u, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTys_of_closedTys Θ h.1, boundTy_of_closedTy Θ h.2, Bool.and_self]
  | .ADTType _ ts, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTys_of_closedTys Θ h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simpa only [boundTy] using h
/-- `boundTy_of_closedTy` of each type. -/
theorem boundTys_of_closedTys (Θ : List (Id × Ty)) : ∀ {ts : List Ty}, closedTys ts = true → boundTys Θ ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    simp only [boundTys, boundTy_of_closedTy Θ h.1, boundTys_of_closedTys Θ h.2, Bool.and_self]
end

/-- Type arguments whose type parameters are those of the input are themselves at its types. -/
theorem ApplyLams.tysAt (hS : ApplyLams S) {tps : List Ty} (hcl : boundTys S.tenv tps = true) :
    TysAt S.tenv tps tps := by
  have hm : tps.map (Inox.Lowered.tyAt S.tenv) = tps := by
    rw [hS.tenv]
    exact List.map_id'' (fun t => tyAt_free (freeTs_ids S.abs) t) _
  exact ⟨hm, hcl⟩

/-- The refinements of the results of uninterpreted functions that the signature assumes (`LSig.urefs`) hold on
the graph `Gs` that the input is read with, whatever the typing symbols of the query, which guard none of
them. -/
def UrefsOk (S : LSig) (Cd : Vals) (Gs : Graph) (O : Oracle) (Ps : Program) : Prop :=
  ∀ f θ xs r pred, S.uref f θ = some (xs, r, pred) → ∀ c g ks k, S.UnintAt f θ c g → S.apps g = some (ks, k) →
    S.uguard f θ = none ∧ S.rtyp f θ = none ∧ ∀ fuel vs v, Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEvalAt Gs O Ps fuel f θ vs = .Ok v → ∃ bs, bind_all xs vs = .Ok bs ∧
        Inox.Lowered.RefHolds Gs O Ps (.Env [] (.Binding r v :: bs)) pred

/-- Where the signature refines no results of uninterpreted functions, there is nothing to say of them. -/
theorem urefsOk_nil (h : S.urefs = []) : UrefsOk S Cd Gs O Ps :=
  fun f _ _ _ _ h' => by simp [LSig.uref, h] at h'

/-- The refinements of the results of uninterpreted functions that the signature assumes hold (`UrefsOk`), and
their predicates are lowered soundly, without assuming any. -/
def RefsLow (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs G : Graph) (O : Oracle) (Ps P : Program) : Prop :=
  UrefsOk S Cd Gs O Ps ∧ (S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)

/-- A signature of `ApplyLams` guards nothing by typing symbols. -/
theorem ApplyLams.typsOk (hS : ApplyLams S) : TypsOkT Gs G O Ps C Cd S CT :=
  fun f θ _ _ _ _ _ _ _ => ⟨fun _ h => (by rw [hS.utyp] at h; cases h),
    fun _ h => by rw [hS.restyp] at h; cases h⟩

theorem RefsLow.refsOk (h : RefsLow CT S C Cd Gs G O Ps P) (hS : ApplyLams S) : RefsOk Gs G O Ps C Cd S CT :=
  ⟨fun f θ xs r pred hr c g ks k hu hg => by
    obtain ⟨h1, h2, h3⟩ := h.1 f θ xs r pred hr c g ks k hu hg
    refine ⟨fun ts h => (by rw [h1] at h; cases h), fun fuel vs v hH hv => ?_⟩
    obtain ⟨bs, hb, hp⟩ := h3 fuel vs v hH hv
    exact ⟨bs, hb, fun _ => hp, fun t h => (by rw [h2] at h; cases h), fun ts h => (by rw [h1] at h; cases h)⟩,
    hS.typsOk⟩

/-- Each uninterpreted function that calls are lowered to applications for (`LSig.UnintAt`), where its
calls have values or the input has partial functions, has a function value that is applied as it is, and
the graph of the query answers its constant with the code of this value. -/
def UnintLow (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (Gs G : Graph) (O : Oracle) (Ps : Program) : Prop :=
  ∀ f θ c g, S.UnintAt f θ c g →
    (partialFns Ps = true ∨ (∃ fuel vs r, unintEvalAt Gs O Ps fuel f θ vs = .Ok r) ∨
      θ = [] ∧ ∃ fuel vs r, unintSem O Ps fuel f vs = .Ok r) →
    ∃ w j B gc, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      (∀ fuel vs r, unintEvalAt Gs O Ps fuel f θ vs = .Ok r → fapply Gs O Ps fuel w vs = .Ok r) ∧
      (∀ fuel vs, unintEvalAt Gs O Ps fuel f θ vs = .Stuck → fapply Gs O Ps fuel w vs = .Stuck) ∧
      (θ = [] → ∀ fuel vs r, unintSem O Ps fuel f vs = .Ok r → ∃ m, apply O Ps true m w vs = .Ok r)

/-- Where the signature lowers no calls of uninterpreted functions, the graph needn't answer any. -/
theorem unintLow_none (h : ∀ f, S.unints f = none) (hT : ∀ f θ, S.unintsT f θ = none) :
    UnintLow CT S C Cd Gs G O Ps := fun f θ c g hu => by
  rcases hu with ⟨-, hu⟩ | hu
  · rw [h] at hu; cases hu
  · rw [hT] at hu; cases hu

theorem UnintLow.uns (hU : UnintLow CT S C Cd Gs G O Ps) (hS : ApplyLams S) : UnintsOk Gs G O Ps C Cd S CT :=
  fun f c g h fuel vs r hr => by
    obtain ⟨w, j, B, gc, h1, h2, h3, h4, h5, h6, -⟩ := hU f [] c g (.inl ⟨rfl, h⟩) (.inr (.inl ⟨fuel, vs, r, hr⟩))
    exact ⟨w, j, B, h1, h2, h3, h6 _ _ _ hr, gc, h4, h5, fun _ h => (by rw [hS.utyp] at h; cases h),
      fun _ h => by rw [hS.restyp] at h; cases h⟩

theorem UnintLow.unsT (hU : UnintLow CT S C Cd Gs G O Ps) : ∀ f θ c g, S.unintsT f θ = some (c, g) →
    ∀ fuel vs r, unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) := fun f θ c g h fuel vs r hr => by
  obtain ⟨w, j, B, gc, h1, h2, h3, h4, h5, h6, -⟩ := hU f θ c g (.inr h) (.inr (.inl ⟨fuel, vs, r, hr⟩))
  exact ⟨w, j, B, h1, h2, h3, h6 _ _ _ hr, gc, h4, h5⟩

/-- The calls of the uninterpreted functions in the semantics have what the graph of the query answers. -/
theorem UnintLow.sem (hU : UnintLow CT S C Cd Gs G O Ps) (hAp : AppsOk Gs G O Ps S C Cd CT) :
    ∀ u c g ks k, S.unints u = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs vs' r,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        unintSem O Ps fuel u vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ j gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
            ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' := fun u c g ks k h hk fuel vs vs' r hH hv hr => by
  obtain ⟨w, j, B, gc, h1, h2, h3, h4, h5, -, -, h6⟩ := hU u [] c g (.inl ⟨rfl, h⟩) (.inr (.inr ⟨rfl, fuel, vs, r, hr⟩))
  obtain ⟨m, hm⟩ := h6 rfl _ _ _ hr
  obtain ⟨h0, r', hr', hg⟩ := hAp.sem g ks k hk w h1 j B h2 h3 vs vs' hH hv m r hm
  exact ⟨h0, r', hr', j, gc, h4, h5, hg⟩

/-- Under partial functions, the calls of the lowered program get stuck where those of the input do. -/
theorem UnintLow.partialOk (hU : UnintLow CT S C Cd Gs G O Ps) (hS : ApplyLams S)
    (hAp : AppsOk Gs G O Ps S C Cd CT) : PartialOk Gs G O Ps P S C Cd CT := fun hp _ =>
  ⟨hAp.stuck, fun f c g h => by
      obtain ⟨w, j, B, gc, h1, h2, h3, h4, h5, -, h6, -⟩ := hU f [] c g (.inl ⟨rfl, h⟩) (.inl hp)
      exact ⟨gc, _, h4, h5, fun _ h => (by rw [hS.utyp] at h; cases h), fun fuel vs hs ks k vs' hk hH hv =>
        hAp.stuck g ks k hk w h1 j B h2 h3 vs vs' hH hv fuel (h6 _ _ hs)⟩,
    fun f θ c g h => by
      obtain ⟨w, j, B, gc, h1, h2, h3, h4, h5, -, h6, -⟩ := hU f θ c g (.inr h) (.inl hp)
      exact ⟨gc, _, h4, h5, fun _ h => (by rw [hS.utyp] at h; cases h), fun fuel vs hs ks k vs' hk hH hv =>
        hAp.stuck g ks k hk w h1 j B h2 h3 vs vs' hH hv fuel (h6 _ _ hs)⟩,
    fun f _ _ _ h => by rw [hS.gfuns] at h; cases h⟩

/-- **The predicates of the refinements of the results of uninterpreted functions are lowered soundly**, where the
functions that they call are lowered without assuming any refinement (`LSig.base`), whether the graph of the query
answers their calls or not. -/
theorem baseSound_applyLams [ByResults] [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] (hO : O.Sound)
    (hTW : O.TypingWF Ps) (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hUn : UnintLow CT S C Cd Gs G O Ps) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S.base)
    (hC : Ctors Ps P S) (hr : ∀ f o x, S.rfuns f o = some x → S.funs f o = some x)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams) :
    BaseSound Gs G O Ps P C Cd S CT := by
  have hCb : Ctors Ps P S.base :=
    { ctor := hC.ctor, ctorInj := hC.ctorInj, ctor1 := hC.ctor1, fieldInj := hC.fieldInj,
      field1 := hC.field1, targs := hC.targs, kinds := hC.kinds, inv := hC.inv, invHead := hC.invHead, invFn := hC.invFn,
      noEq := hC.noEq, wrapInf := hC.wrapInf,
      elFields := hC.elFields, eqCl := hC.eqCl, clFields := hC.clFields,
      quotF := hC.quotF, partialP := hC.partialP, totalP := hC.totalP, noInv := hC.noInv,
      tctor := hC.tctor, shapes := hC.shapes }
  have hRb : RefsOk Gs G O Ps C Cd S.base CT :=
    ⟨fun f θ xs r pred h => by simp [LSig.uref, LSig.base] at h, hS.typsOk (G := G) (C := C) (Cd := Cd) (CT := CT)⟩
  have hMb : Inox.Lowered.MapsOk G O P S.base :=
    ⟨fun g kk h => by simp [LSig.base] at h, fun g h => by simp [LSig.base] at h,
      fun g o h => by simp [LSig.base] at h⟩
  have hGb : ∀ f o g ks k, S.base.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k :=
    fun f o g ks k h hn => hG f o g ks k (hr f o _ h) hn
  have hGF : ∀ f x, S.base.gfuns f = some x → False := fun f _ h => by
    rw [show S.base.gfuns f = S.gfuns f from rfl, hS.gfuns] at h; cases h
  have hV : ValuesOk CT S.base C Cd Gs G O Ps :=
    ⟨hLam, fun t k h => (by rw [show S.base.valKinds t = S.valKinds t from rfl, hS.valKinds] at h; cases h),
      fun g t h => (by rw [show S.base.apptyp g t = S.apptyp g t from rfl, hS.apptyp] at h; cases h),
      fun t h => (by rw [show S.base.typs t = S.typs t from rfl, hS.typs] at h; cases h), hS.pred⟩
  have hSb := hSrc.base hr
  refine ⟨fun n Γ e e' k h B env env' hE fuel v hv => ?_,
    fun n Γ e e' hp h B env env' hE fuel r hr => ?_⟩
  swap
  · have hl := (lowers_sound S.base n).1 _ _ _ _ h
    rw [show LK.any = propK e by simp [propK, hp]] at hl
    exact lowers_truth (S := S.base) (Θ := []) hO hTW hF hCb hGb hSb hAp.ok (hUn.uns hS) hUn.unsT
      (fun f _ _ _ h => (hGF f _ h).elim) hV hInl hRb hMb (fun h => absurd rfl h) (hUn.partialOk (P := P) hS hAp)
      (by rw [LSig.at_self S.base rfl]; exact hl) hE (tyOk_nil _ _) hr
  obtain ⟨hk, v', rv, B', -, e2⟩ := lowers_eval0T (S := S.base) hO hTW hF hCb hGb hSb
    hAp.ok (hUn.uns hS) hUn.unsT (fun f _ _ _ h => (hGF f _ h).elim) hV hInl hRb hMb (fun h => absurd rfl h) (hUn.partialOk (P := P) hS hAp) fuel.toNat
    ((lowers_sound _ n).1 _ _ _ _ h) B env env' hE (tyOk_nil _ _) fuel (Int.self_le_toNat fuel) v hv
  exact ⟨hk, v', rv, max fuel B', fun f hf => e2 f hf⟩

/-- The values of the input that `up` gives of values of the query, for quantifiers over the sorts of `M`
(`UpOk`): a value of the query of a datatype that `M` matches with a sort of the input is lowered from
one of that sort, and those that are not constructions are themselves. -/
structure UpPairs (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (up : Value → Value) (M : List (Id × List Ty × Id)) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  tuple : ∀ vs, (∀ v ∈ vs, IsPrim v = true) → up (.TupleV vs) = .TupleV vs
  data : ∀ v' s Ts s' E E', (s, Ts, s') ∈ M → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    O.has_type Ps E (up v') (.ADTType s Ts) = true ∧
      Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') ∧
      VK S.cmap C (fieldKindOfTy S.instOf (.ADTType s Ts)) (up v') v' CT

/-- The typing functions of `S.typFns` (`UpOk`): their calls at the values of their datatypes of the query
have Boolean values, and a value of the datatype of one that holds of it is lowered from the value of the
input that `up` gives, of the type of the typing function. -/
structure TypFnsUp (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (up : Value → Value) : Prop where
  total : ∀ v' T g s' E tenv, (T, g, s') ∈ S.typFns → O.has_type P E v' (.ADTType s' []) = true →
    ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] tenv [v'] = .Ok (.BoolV b)
  guarded : ∀ v' T g s' E E', (T, g, s') ∈ S.typFns → env_types E = [] →
    O.has_type P E' v' (.ADTType s' []) = true →
    (∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
    O.has_type Ps E (up v') T = true ∧
      Has S.kinds Cd (fieldKindOfTy S.instOf T) (up v') ∧ VK S.cmap C (fieldKindOfTy S.instOf T) (up v') v' CT

/-- The typing symbols of `S.typSyms` (`UpOk`): their calls at values of their sorts have Boolean values, and a value
of such a sort of collections or tuples that one holds of is lowered from the value of the input that `up` gives, of the
type of the symbol. -/
structure TypSymsUp (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (up : Value → Value) : Prop where
  wf : ∀ e ∈ S.typSyms, ∀ env v, O.WF (.has_type P env v e.2.2.2)
  total : ∀ v' T k g A E tenv, (T, k, g, A) ∈ S.typSyms → O.has_type P E v' A = true →
    ∃ b f0, ∀ f, f0 ≤ f → fcall G O P f g [] tenv [v'] = .Ok (.BoolV b)
  guarded : ∀ v' T k g A E E', (T, k, g, A) ∈ S.typSyms → symSort A = true → env_types E = [] →
    O.has_type P E' v' A = true → (∃ f tenv, fcall G O P f g [] tenv [v'] = .Ok (.BoolV true)) →
    O.has_type Ps E (up v') T = true ∧ Has S.kinds Cd k (up v') ∧ VK S.cmap C k (up v') v' CT

/-- Without typing symbols, there is nothing to say of them. -/
theorem typSymsUp_nil {up : Value → Value} (h : S.typSyms = []) : TypSymsUp G O Ps P S C Cd CT up :=
  ⟨fun _ hm => (by rw [h] at hm; cases hm), fun _ _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm),
    fun _ _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm)⟩

/-- Without typing functions, there is nothing to say of them. -/
theorem typFnsUp_nil {up : Value → Value} (h : S.typFns = []) : TypFnsUp G O Ps P S C Cd CT up :=
  ⟨fun _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm), fun _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm)⟩

/-- Without quantifiers over data, each value stands for itself. -/
theorem upPairs_nil : UpPairs O Ps P S C Cd CT id [] :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩

/-- A construction is of one sort of the program without type arguments. -/
theorem sort_unique (hO : O.Sound) (hTP : O.TypingWF P) {v : Value} {s s' : Id} {E E' : Env}
    (h : O.has_type P E v (.ADTType s []) = true) (h' : O.has_type P E' v (.ADTType s' []) = true) :
    (∃ c t xs, v = .ADTV c t xs) ∧ s = s' := by
  have hA := hTP.toAnswered
  rw [(hTP.so hO).has_type _ _ _ _ (by twf)] at h h'
  cases v <;> simp only [Bool.false_eq_true] at h h'
  cases P with
  | Program fs cs ss is fe ft =>
  dsimp only at h h'
  split at h
  · next hc =>
    rw [hc] at h'
    dsimp only at h'
    split at h
    · next hs =>
      split at h'
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h h'
        exact ⟨⟨_, _, _, rfl⟩, h.1.1.trans h'.1.1.symm⟩
      · cases h'
    · cases h
  · cases h

open Classical in
/-- Values of the input for each value of the query of the datatypes that `M` matches, each with one sort,
give a function that `UpPairs` holds of, which is `u0` at the values of the sorts `D`. -/
theorem upPairs_of (hO : O.Sound) (hTP : O.TypingWF P) {M : List (Id × List Ty × Id)} (D : Id → Prop)
    (u0 : Value → Value)
    (hM : ∀ m ∈ M, ∀ m' ∈ M, m.2.2 = m'.2.2 → m = m')
    (h : ∀ m ∈ M, ¬ D m.2.2 → ∀ v' E', O.has_type P E' v' (.ADTType m.2.2 []) = true → ∃ v,
      (∀ E, env_types E = [] → O.has_type Ps E v (.ADTType m.1 m.2.1) = true) ∧
        Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) v ∧
        VK S.cmap C (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) v v' CT)
    (hD : ∀ m ∈ M, D m.2.2 → ∀ v' E', O.has_type P E' v' (.ADTType m.2.2 []) = true →
      (∀ E, env_types E = [] → O.has_type Ps E (u0 v') (.ADTType m.1 m.2.1) = true) ∧
        Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) (u0 v') ∧
        VK S.cmap C (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) (u0 v') v' CT) :
    ∃ up, UpPairs O Ps P S C Cd CT up M ∧
      ∀ v' s' E', D s' → O.has_type P E' v' (.ADTType s' []) = true → up v' = u0 v' := by
  have key : ∀ v', ∃ v, ((¬ ∃ c t xs, v' = .ADTV c t xs) → v = v') ∧
      (∀ s' E', D s' → O.has_type P E' v' (.ADTType s' []) = true → v = u0 v') ∧ ∀ m ∈ M, ∀ E',
      O.has_type P E' v' (.ADTType m.2.2 []) = true →
      (∀ E, env_types E = [] → O.has_type Ps E v (.ADTType m.1 m.2.1) = true) ∧
        Has S.kinds Cd (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) v ∧
        VK S.cmap C (fieldKindOfTy S.instOf (.ADTType m.1 m.2.1)) v v' CT := by
    intro v'
    by_cases hd : ∃ s' E', D s' ∧ O.has_type P E' v' (.ADTType s' []) = true
    · obtain ⟨s', E', hs', ht⟩ := hd
      refine ⟨u0 v', fun hn => absurd (sort_unique hO hTP ht ht).1 hn, fun _ _ _ _ => rfl,
        fun m hm E1 ht' => ?_⟩
      have he := (sort_unique hO hTP ht ht').2
      exact hD m hm (he ▸ hs') v' E1 ht'
    by_cases hv : ∃ m ∈ M, ∃ E', O.has_type P E' v' (.ADTType m.2.2 []) = true
    · obtain ⟨m, hm, E', ht⟩ := hv
      obtain ⟨v, hv⟩ := h m hm (fun hs => hd ⟨_, _, hs, ht⟩) v' E' ht
      refine ⟨v, fun hn => absurd (sort_unique hO hTP ht ht).1 hn,
        fun s' E1 hs ht1 => absurd ⟨s', E1, hs, ht1⟩ hd, fun m' hm' E1 ht' => ?_⟩
      cases hM m hm m' hm' (sort_unique hO hTP ht ht').2
      exact hv
    · exact ⟨v', fun _ => rfl, fun s' E1 hs ht1 => absurd ⟨s', E1, hs, ht1⟩ hd,
        fun m hm E' ht => absurd ⟨m, hm, E', ht⟩ hv⟩
  choose up h1 h0 h2 using key
  exact ⟨up, ⟨fun v hv => h1 v (by rintro ⟨c, t, xs, rfl⟩; cases hv),
    fun vs _ => h1 _ (by rintro ⟨c, t, xs, h⟩; cases h),
    fun v' s Ts s' E E' hm hE ht => (h2 v' _ hm E' ht).imp_left fun h => h E hE⟩, h0⟩

/-- The constraint `q'` of the query that `holdsCheck` accepts for the constraint `q` of the input,
without the typings, the witnesses and the guards of quantifiers over data, holds where `q` does, if
the graph of the query answers the dispatchers of the function values as the input applies these,
where the signature names lambdas by constants, which the graph of the query
answers with the lowerings of their closures (`hLam`), and lowers constant maps to calls of functions
that the graph answers with these maps (`hK`), and names the functions of failures by ones that the graph answers
so (`hNf`). -/
theorem holds_applyLams [ByResults] [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps) (hUn : UnintLow CT S C Cd Gs G O Ps)
    (hRf : RefsLow CT S C Cd Gs G O Ps P)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g)) (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk)
    (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hIn : InputOn Gs G O Ps P S C Cd CT cd)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps ∧ progBoolSorts Pc = progBoolSorts Ps ∧
      (∀ GT, GTOk Pc GT → GTOk Ps GT) ∧ (S.total = false → partialFns Ps = true))
    {se : Bool} (hSE : se = true → SelfEqs O Ps)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hW : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
      ∃ i, v' = .ADTV c [] [.IntV i])
    (hBI : InvsBool O Ps) (hcl : Cd.DistColl O Ps) {up : Value → Value} {M : List (Id × List Ty × Id)}
    (hU : UpPairs O Ps P S C Cd CT up M) (hTF : TypFnsUp G O Ps P S C Cd CT up)
    (hTS : TypSymsUp G O Ps P S C Cd CT up)
    (hNf : ∀ f g, S.nf f = some g → Inox.Lowered.Evaluated.FailsOf G f g) {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hty : env_types env = []) (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    {n : Nat} {q q' : Expr} {fuel : Int}
    (h : holdsCheck S (fun _ => false) (selfNx se) Pc qd (fun _ _ _ _ => false) M Γ [] {} [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_sound hO hTW hTP hF hC hG hIn.src
    hAp.ok
    (hUn.uns hS)
    hUn.unsT
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    hInl
    (hRf.refsOk hS)
    ⟨hM, hK,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    hRf.2
    (hUn.partialOk (P := P) hS hAp)
    (hS.tyOk0 hO) hPc hDK hBI hIn.invs hIn.truth hIn.refs
    ⟨fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h), hAp.sem,
      hNf, hUn.sem hAp⟩
    (fun t _ _ _ h => by rw [hS.tysI] at h; cases h)
    (up := up)
    { prim := hU.prim
      data := hU.data
      wrap := hW
      tuple := hU.tuple
      total := hTF.total
      guarded := hTF.guarded
      tuples := fun _ _ _ h => (Inox.Lowered.has_type_tuple hO hTP).mp h
      symWF := hTS.wf
      symTotal := hTS.total
      symGuarded := hTS.guarded
      inv := fun _ _ _ _ _ _ _ h => by rw [hS.invSorts] at h; cases h
      shapes := hC.shapes
      code := fun T _ h => by rw [hS.qfn] at h; cases h }
    hty (noStuckAt_self hSE) (witsOk_nil hcl)
    hE (fun _ h => by cases h) (fun _ h => by cases h) hQW
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h) n q q' (max fuel 0) (le_max_right _ _)
    (fun _ h => by cases h) h
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel 0) q _).ok hq)

/-- Where `S` names no lambdas, the graph needn't answer any. -/
theorem lamOk_none (hS : ∀ c, S.lams c = none) : LamOk CT S C Cd Gs G O Ps :=
  fun _ c _ _ h => by obtain ⟨_, _, h, -⟩ := h; rw [LSig.at, hS] at h; cases h

end Inox.Joined
