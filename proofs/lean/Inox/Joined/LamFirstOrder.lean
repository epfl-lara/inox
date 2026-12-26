/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FirstOrder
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
  unints : ∀ f, S.unints f = none
  unintsT : ∀ f θ, S.unintsT f θ = none
  gfuns : ∀ f, S.gfuns f = none
  valKinds : ∀ t, S.valKinds t = []
  urefs : S.urefs = []
  fps : ∀ g, S.fps g = none
  nf : ∀ f, S.nf f = none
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

/-- A signature of `ApplyLams` refines no results of uninterpreted functions. -/
theorem ApplyLams.refsOk (hS : ApplyLams S) : RefsOk Gs G O Ps C Cd S CT :=
  ⟨fun f _ _ _ _ h => by simp [LSig.uref, hS.urefs] at h,
    fun f _ _ _ h => by rw [hS.unintsT] at h; cases h⟩

/-- The values of the input that `up` gives of values of the query, for quantifiers over the sorts of `M`
(`UpOk`): a value of the query of a datatype that `M` matches with a sort of the input is lowered from
one of that sort, and those that are not constructions are themselves. -/
structure UpPairs (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (up : Value → Value) (M : List (Id × List Ty × Id)) : Prop where
  prim : ∀ v, IsPrim v = true → up v = v
  tuple : ∀ vs, up (.TupleV vs) = .TupleV vs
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

/-- Without typing functions, there is nothing to say of them. -/
theorem typFnsUp_nil {up : Value → Value} (h : S.typFns = []) : TypFnsUp G O Ps P S C Cd CT up :=
  ⟨fun _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm), fun _ _ _ _ _ _ hm => (by rw [h] at hm; cases hm)⟩

/-- Without quantifiers over data, each value stands for itself. -/
theorem upPairs_nil : UpPairs O Ps P S C Cd CT id [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩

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
    fun vs => h1 _ (by rintro ⟨c, t, xs, h⟩; cases h),
    fun v' s Ts s' E E' hm hE ht => (h2 v' _ hm E' ht).imp_left fun h => h E hE⟩, h0⟩

/-- The constraint `q'` of the query that `holdsCheck` accepts for the constraint `q` of the input,
without the typings, the witnesses and the guards of quantifiers over data, holds where `q` does, if
the graph of the query answers the dispatchers of the function values as the input applies these,
where the signature names lambdas by constants, which the graph of the query
answers with the lowerings of their closures (`hLam`), and lowers constant maps to calls of functions
that the graph answers with these maps (`hK`). -/
theorem holds_applyLams [ByResults] [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g)) (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk)
    (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hIn : InputOn Gs G O Ps P S C Cd CT cd)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps ∧ progBoolSorts Pc = progBoolSorts Ps)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hW : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
      ∃ i, v' = .ADTV c [] [.IntV i])
    (hBI : InvsBool O Ps) (hcl : Cd.DistColl O Ps) {up : Value → Value} {M : List (Id × List Ty × Id)}
    (hU : UpPairs O Ps P S C Cd CT up M) (hTF : TypFnsUp G O Ps P S C Cd CT up) {qd : Id → Bool}
    (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hty : env_types env = []) (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    {n : Nat} {q q' : Expr} {fuel : Int}
    (h : holdsCheck S (fun _ => false) noNx Pc qd (fun _ _ _ _ => false) M Γ [] {} [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_sound hO hTW hTP hF hC hG hIn.src
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    hInl
    hS.refsOk
    ⟨hM, hK,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun _ _ => ⟨hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    (hS.tyOk0 hO) hPc hDK hBI hIn.invs hIn.truth hIn.refs
    ⟨fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h), hAp.sem,
      fun f _ h => (by rw [hS.nf] at h; cases h), fun u _ _ _ _ h => (by rw [hS.unints] at h; cases h)⟩
    (fun t _ _ _ h => by rw [hS.tysI] at h; cases h)
    (up := up)
    { prim := hU.prim
      data := hU.data
      wrap := hW
      tuple := hU.tuple
      total := hTF.total
      guarded := hTF.guarded
      inv := fun _ _ _ _ _ _ _ h => by rw [hS.invSorts] at h; cases h
      shapes := hC.shapes
      code := fun T _ h => by rw [hS.qfn] at h; cases h }
    hty noStuckAt_none (witsOk_nil hcl)
    hE (fun _ h => by cases h) (fun _ h => by cases h) hQW
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h) n q q' (max fuel 0) (le_max_right _ _)
    (fun _ h => by cases h) h
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel 0) q _).ok hq)

/-- Where `S` names no lambdas, the graph needn't answer any. -/
theorem lamOk_none (hS : ∀ c, S.lams c = none) : LamOk CT S C Cd Gs G O Ps :=
  fun _ c _ _ h => by obtain ⟨_, _, h, -⟩ := h; rw [LSig.at, hS] at h; cases h

end Inox.Joined
