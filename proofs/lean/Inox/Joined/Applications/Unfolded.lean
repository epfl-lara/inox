/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Checks
public import Inox.Joined.TypingsTrue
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

section Unfolded
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {R : InputRead} {L : Link}
  {C : Codes} {Cd : Vals} {CT : DCodes} {bs : List Binding} {env' : Env} {B0 : Int}

/-- What a value that the lowering relates gives for the expressions that `Lowers` lowers. -/
def LowerEval (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes)
    (Cd : Vals) (CT : DCodes) : Prop :=
  ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers (L.sig R) Γ e e' k →
    ∀ (B : Int) (bs : List Binding) (env' : Env),
      EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B Γ (Env.Env [] bs) env' CT →
      ∀ (fuel : Int) (v : Value), feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok v →
        Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' CT ∧
          ∃ B' : Int, ∀ f', max fuel B' ≤ f' → feval G O P f' env' e' = .Ok v'

/-! ## Values made of primitive values, tuples and constructions -/

/-- A value made of primitive values, tuples and constructions alone. -/
inductive StructV : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : StructV v
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, StructV x) :
      StructV (.ADTV c tps vs)
  | tuple {vs : List Value} (h : ∀ x ∈ vs, StructV x) : StructV (.TupleV vs)

theorem structV_adt {c : Id} {tps : List Ty} {vs : List Value} (h : StructV (.ADTV c tps vs)) :
    ∀ x ∈ vs, StructV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | adt h => exact h

theorem structV_tuple {vs : List Value} (h : StructV (.TupleV vs)) : ∀ x ∈ vs, StructV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | tuple h => exact h

/-- The equality of a program whose sorts have no equality of their own finds a value of `StructV`
equal to itself, at any fuel. -/
theorem structV_refl {O : Oracle} (hO : O.Sound) {P : Program} (hne : ∀ c, sort_equality P c = none) :
    ∀ {v : Value}, StructV v → ∀ m, O.value_eq P m v v = .Ok true := by
  have hvs : ∀ {vs : List Value}, (∀ x ∈ vs, ∀ m, O.value_eq P m x x = .Ok true) →
      ∀ m, O.values_eq P m vs vs = .Ok true := by
    intro vs h m
    induction vs with
    | nil => rw [hO.values_eq]
    | cons x xs ih =>
      rw [hO.values_eq]
      simp only [h x List.mem_cons_self m, dite_true]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
  intro v hv
  induction hv with
  | @prim v h => intro m; rw [hO.value_eq]; cases v <;> simp_all [IsPrim]
  | @adt c _ _ _ ih => intro m; rw [hO.value_eq]; simp only [hne c, dite_true]; exact hvs ih m
  | tuple _ ih => intro m; rw [hO.value_eq]; exact hvs ih m

theorem structTys_iff {S : List Id} {bd : Id → Bool} : ∀ {Ts : List Ty},
    structTys S bd Ts = true ↔ ∀ T ∈ Ts, structTy S bd T = true
  | [] => by simp [structTys]
  | T :: Ts => by simp [structTys, structTys_iff (Ts := Ts)]

mutual
/-- The types of `structTy` where the type parameters are bound to closed types of `structTy`. -/
theorem structTy_subst {S : List Id} {bd : Id → Bool} {σ : List (Id × Ty)}
    (hσ : ∀ a, bd a = true → ∃ U, σ.lookup a = some U ∧ structTy S (fun _ => false) U = true) :
    ∀ T, structTy S bd T = true → structTy S (fun _ => false) (substTy σ T) = true
  | .TypeParameter a, h => by
    obtain ⟨U, hU, hs⟩ := hσ a (by simpa only [structTy] using h)
    simpa only [substTy, hU, Option.getD_some] using hs
  | .RefinementType _ T _, h => by
    simp only [structTy, substTy] at h ⊢; exact structTy_subst hσ T h
  | .TupleType Ts, h => by
    simp only [structTy, substTy] at h ⊢; exact structTys_subst hσ Ts h
  | .ADTType s Ts, h => by
    simp only [structTy, substTy, Bool.and_eq_true] at h ⊢; exact ⟨h.1, structTys_subst hσ Ts h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .CharType, _
  | .UnitType, _ | .RoundingModeType, _ | .FPType _ _, _ | .BVType _ _, _ => by
    simp only [substTy, structTy]
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h => by simp [structTy] at h
/-- `structTy_subst` of each type. -/
theorem structTys_subst {S : List Id} {bd : Id → Bool} {σ : List (Id × Ty)}
    (hσ : ∀ a, bd a = true → ∃ U, σ.lookup a = some U ∧ structTy S (fun _ => false) U = true) :
    ∀ Ts, structTys S bd Ts = true → structTys S (fun _ => false) (substTys σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [structTys, substTys, Bool.and_eq_true] at h ⊢
    exact ⟨structTy_subst hσ T h.1, structTys_subst hσ Ts h.2⟩
end

theorem param_types_substParams (σ : List (Id × Ty)) :
    ∀ fs : List Param, param_types (substParams σ fs) = substTys σ (param_types fs)
  | [] => by simp [param_types, substParams, substTys]
  | .Param f T :: fs => by
    simp [param_types, substParams, substTys, param_types_substParams σ fs]

omit [ByResults] in
theorem param_types_unnamed : ∀ Ts : List Ty, param_types (Ts.map (Param.Param "")) = Ts
  | [] => by simp [param_types]
  | T :: Ts => by simp [param_types, param_types_unnamed Ts]

/-- Each of the parameters `as` is bound to one of the types `Ts`, as many as they are. -/
theorem lookup_zip_of_mem : ∀ {as : List Id} {Ts : List Ty} {a : Id}, as.length = Ts.length →
    a ∈ as → ∃ U ∈ Ts, (as.zip Ts).lookup a = some U
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, hl, _ => by simp at hl
  | b :: as, T :: Ts, a, hl, h => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hab : a = b
    · subst hab; exact ⟨T, List.mem_cons_self, by simp⟩
    · have hm : a ∈ as := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hab
        · exact h
      obtain ⟨U, hU, hl'⟩ := lookup_zip_of_mem (by simpa using hl) hm
      exact ⟨U, List.mem_cons_of_mem _ hU, by simp only [show (a == b) = false by simpa using hab, hl']⟩

mutual
/-- A value of a type of `structTy`, as `OfTy` types it, is of `StructV`, where the sorts of `S` are
of `structSort`. -/
theorem structV_of_ofTy {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    (hS : ∀ s ∈ S, structSort cs ss S s = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → structTy S (fun _ => false) T = true → StructV v
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _ | _, _, .char _, _
  | _, _, .unit, _ | _, _, .fp _ _ _, _ | _, _, .rm _, _ | _, _, .str _, _
  | _, _, .tparam _ _, _ => .prim rfl
  | _, _, .refine h, hT => structV_of_ofTy hS h (by simpa only [structTy] using hT)
  | _, _, .tuple h, hT =>
    .tuple (structVs_of_ofTys hS h (by rw [param_types_unnamed]; simpa only [structTy] using hT))
  | _, _, .adt hc hs hl hvs _, hT => by
    simp only [structTy, Bool.and_eq_true, List.contains_iff_mem] at hT
    have hsf := hS _ hT.1
    simp only [structSort, hs] at hsf
    have hf := List.all_eq_true.mp hsf _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hf
    refine .adt (structVs_of_ofTys hS hvs ?_)
    rw [param_types_substParams]
    refine structTys_subst (fun a ha => ?_) _ hf
    obtain ⟨U, hU, hl'⟩ := lookup_zip_of_mem hl (List.contains_iff_mem.mp ha)
    exact ⟨U, hl', structTys_iff.mp hT.2 U hU⟩
  | _, _, .fn, hT | _, _, .pi, hT | _, _, .set _ _ _, hT | _, _, .map _ _ _ _ _ _, hT
  | _, _, .sigma _, hT | _, _, .bag _, hT | _, _, .prop, hT => by simp [structTy] at hT
/-- `structV_of_ofTy` of each field. -/
theorem structVs_of_ofTys {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    (hS : ∀ s ∈ S, structSort cs ss S s = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      structTys S (fun _ => false) (param_types fs) = true → ∀ x ∈ vs, StructV x
  | _, _, .nil, _ => by simp
  | _, _, .cons h hr, hT => by
    simp only [param_types, structTys, Bool.and_eq_true] at hT
    exact List.forall_mem_cons.mpr ⟨structV_of_ofTy hS h hT.1, structVs_of_ofTys hS hr hT.2⟩
end

theorem structV_rels {R : LK → Value → Value → Prop}
    (hR : ∀ k v v', StructV v → R k v v' → StructV v') :
    ∀ {ks : List LK} {vs vs' : List Value}, (∀ x ∈ vs, StructV x) → Own.Rels R ks vs vs' →
      ∀ x ∈ vs', StructV x
  | [], [], [], _, _ => by simp
  | k :: ks, v :: vs, v' :: vs', hv, h => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hR k v x (hv v List.mem_cons_self) h.1
    · exact structV_rels hR (fun y hy => hv y (List.mem_cons_of_mem _ hy)) h.2 x hx
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => (h : False).elim

mutual
theorem structV_anyR {K : CMap} {C : Codes} {R : LK → Value → Value → Prop}
    (hR : ∀ k v v', StructV v → R k v v' → StructV v') :
    ∀ {v v' : Value}, StructV v → Own.AnyR K C R v v' → StructV v'
  | _, _, hv, .prim _ => hv
  | _, _, hv, .adt _ hs => .adt (structV_anyRs hR (structV_adt hv) hs)
  | _, _, hv, .tuple hs => .tuple (structV_anyRs hR (structV_tuple hv) hs)
  | _, _, _, .code _ _ => .prim rfl
  | _, _, hv, .prop _ _ _ _ => by cases hv with | prim h => simp [IsPrim] at h
  | _, _, hv, .kind _ _ h => hR _ _ _ hv h
theorem structV_anyRs {K : CMap} {C : Codes} {R : LK → Value → Value → Prop}
    (hR : ∀ k v v', StructV v → R k v v' → StructV v') :
    ∀ {vs vs' : List Value}, (∀ x ∈ vs, StructV x) → Own.AnyRs K C R vs vs' → ∀ x ∈ vs', StructV x
  | _, _, _, .nil => by simp
  | _, _, hv, .cons h hs => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact structV_anyR hR (hv _ List.mem_cons_self) h
    · exact structV_anyRs hR (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hs x hx
end

theorem structV_vkn {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ (n : Nat) {k : LK} {v v' : Value}, StructV v → Own.VKn K C CT n k v v' → StructV v'
  | 0, _, _, _, _, h => h.elim
  | n + 1, k, v, v', hv, h => by
    have ih : ∀ k v v', StructV v → Own.VKn K C CT n k v v' → StructV v' :=
      fun _ _ _ hv h => structV_vkn n hv h
    change Own.VKF K C CT (Own.VKn K C CT n) k v v' at h
    cases k with
    | any => exact structV_anyR ih hv h
    | data s =>
      cases h with
      | mk _ _ hs => exact .adt (structV_rels ih (structV_adt hv) hs)
    | tuple ks =>
      cases v <;> cases v' <;> try exact (h : False).elim
      exact .tuple (structV_rels ih (structV_tuple hv) h)
    | tupd c ks =>
      cases v <;> cases v' <;> try exact (h : False).elim
      exact .adt (structV_rels ih (structV_tuple hv) h.2)
    | mset A e =>
      cases v <;> cases v' <;> try exact (h : False).elim
      cases hv with | prim h => simp [IsPrim] at h
    | mmap A B k w =>
      cases v <;> cases v' <;> try exact (h : False).elim
      cases hv with | prim h => simp [IsPrim] at h
    | int | prim | bool | bv | real | str => exact h.2 ▸ hv
    | wrap w =>
      obtain ⟨i, tps, -, rfl⟩ := h
      exact .adt fun x hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact .prim rfl
    | char => obtain ⟨c, -, rfl, -⟩ := h; exact .prim rfl
    | unit => obtain ⟨-, rfl⟩ := h; exact .tuple (by simp)
    | sbv w => obtain ⟨x, -, rfl, -⟩ := h; exact .prim rfl
    | fp e s => obtain ⟨x, -, rfl, -⟩ := h; exact .prim rfl
    | rm => obtain ⟨m, -, rfl⟩ := h; exact .prim rfl
    | code g => cases (h : Own.CodeR _ _ _) with | mk _ _ => exact .prim rfl
    | truth => exact h.2 ▸ .prim rfl
    | fn g n' =>
      obtain ⟨j, ps, hc, -⟩ := h
      cases hc
      cases hv with | prim h => simp [IsPrim] at h

/-- Where values are lowered as they are, a value of `StructV` is lowered to one. -/
theorem structV_vk {K : CMap} {C : Codes} {CT : DCodes} (hC : C.Plain) {k : LK} {v v' : Value}
    (hv : StructV v) (h : VK K C k v v' CT) : StructV v' := by
  obtain ⟨n, h⟩ := Own.vk_iff_vkw.mp ((vk_own hC).mp h)
  exact structV_vkn n hv h

/-- The call of a function at an expression whose value is one that the call of the function at is
`true` is `true`. -/
theorem typFn_call {A : Asm} {G : Graph} {O : Oracle} {P : Program} {g : Id} {e : Expr} {env : Env}
    {w : Value} {n : Int} (he : fevalA A G O P n env e = .Ok w)
    (hc : fcallA A G O P n g [] (env_types env) [w] = .Ok (.BoolV true)) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true := by
  rw [feval_boolA, fevalA, feval_listA, he, feval_listA]
  simp only [hc]

/-- The assumption `c` of `leafTypingOk` holds where `es` has a value of the type `T`. -/
theorem leafTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) (hCP : C.Plain) (hne : ∀ c, sort_equality P c = none)
    (hTF : typFnsSimple R L.typFns = true → ∀ v, TrueAtV (asmC G O P) G O R.program P L.typFns L.nm
      (L.sig R).cmap C CT (env_types env') v)
    {tv : Id → Bool}
    (htv : ∀ y, tv y = true → lookup_var (env_vars env') y = .Ok (.BoolV true)) {es : Expr} {T : Ty} {c : Expr}
    (h : leafTypingOk R L tv Γ es T c = true) {u : Value} {bsE : List Binding}
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok u)
    (htu : O.has_type R.program (Env.Env [] bsE) u T = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true := by
  simp only [leafTypingOk, Bool.or_eq_true] at h
  rcases h with (((((h | h) | hrt) | h) | h) | hq) | htf
  rotate_left 4
  · -- the inhabitation of a type parameter, a variable of the query that is true
    split at h
    · next y a => exact ⟨0, fun m _ => by simp [feval_boolA, fevalA, htv y h]⟩
    · cases h
  · -- the equality of the lowering with itself, of a sort with an equality of its own: the value is
    -- made of primitive values, tuples and constructions, and so is what it is lowered to, which the
    -- equality of the query, whose sorts have no equality of their own, finds equal to itself
    unfold ownEqTypingOk at hq
    split at hq
    · next a b s tps =>
      simp only [Bool.and_eq_true] at hq
      obtain ⟨⟨⟨⟨-, hcs⟩, hcl⟩, hst⟩, hl⟩ := hq
      split at hl
      · next e'' k hl' =>
        simp only [Bool.and_eq_true] at hl
        cases Inox.Lowered.exprEq_eq _ _ _ hl.1
        cases Inox.Lowered.exprEq_eq _ _ _ hl.2
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl') _ _ _ hEnv 0 _ (hu _ 0)
        have hof := Inox.BagInput.ofTy_of_typed hO hTW.toAnswered hcs hcl htu
        have hsu := structV_vk hCP (structV_of_ofTy (structSorts_spec _ _) hof hst) hvku
        exact ⟨max 0 B', fun m hm => by
          simp [feval_boolA, fevalA, hev m hm, structV_refl hO hne hsu m]⟩
      · cases hl
    · cases hq
  · -- the call of the typing function of the type, at the lowering
    unfold typFnLeafOk at htf
    split at htf
    · next g e' s Ts =>
      simp only [Bool.and_eq_true] at htf
      obtain ⟨⟨-, hsm⟩, htf⟩ := htf
      split at htf
      · next e'' k g0 s' hl hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at htf
        obtain ⟨⟨rfl, he⟩, hk⟩ := htf
        cases Inox.Lowered.exprEq_eq _ _ _ he
        cases LK.eqB_eq _ _ hk
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        obtain ⟨f0, hb⟩ := hTF hsm u' u _ g0 s' (Env.Env [] bsE) (.ADTType s Ts) (typFnOf_mem hf)
          (resolve_nil hO _) htu hvku
        exact ⟨max (max 0 B') f0, fun m hm => typFn_call (hev m (by omega)) (hb m (by omega))⟩
      · cases htf
    · cases htf
  · -- the typing symbol, called at the lowering
    split at h
    · next g e' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hcl, h⟩ := h
      split at h
      · next e'' k g0 k' T' hl hf =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨he, hk⟩, hT⟩, hkT⟩ := h
        cases Inox.Lowered.exprEq_eq _ _ _ he
        have htu0 := (tyAlpha_has_type hTW hT [] u).trans (has_type_closed hO hTW hcl htu)
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega))
          (by rw [hop]; exact (vk_of_symKind hk (hCF.vk hkT htu0 hvku)).imp fun _ h => ⟨h.1, _, htu0, h.2⟩)⟩
      · cases h
    · cases h
  · -- the predicate of the refinement
    split at h
    · next z B p =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hB, hpure⟩, hl⟩ := h
      simp only [Option.any_eq_true] at hl
      obtain ⟨c'', hc', he⟩ := hl
      cases Inox.Lowered.exprEq_eq _ _ _ he
      (rw [(hTW.so hO).has_type] at htu <;> try twf)
      simp only [Bool.and_eq_true] at htu
      obtain ⟨hi, hh⟩ := htu
      have hnp := np_of_has_type hO hTW (fun _ => rfl) hB hi
      rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
      obtain ⟨f0, w0, hf0, hw0⟩ := hh
      simp only [env_bind] at hf0
      have hpe := Inox.Input.pureExprCheck_sound hpure
      have hw1 : w0 = .BoolV true := holds_true (eval_pure_noprop hpe hnp hf0) hw0
      subst hw1
      have hin : feval noGraph O R.program f0 (Env.Env [] bs) (substVar z es p) =
          .Ok (.BoolV true) := by
        rw [feval_substVar hO (Q' := R.program) (hu _ f0) hpe [] bsE]
        exact hf0
      obtain ⟨-, b', hvkb, B', hev⟩ := hLE
        (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
        _ _ _ hEnv f0 _ hin
      rw [show b' = .BoolV true from any_prim hvkb rfl] at hev
      exact ⟨max f0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
    · cases h
  · -- the predicate of one of the refinements, with its variable bound to the lowering
    unfold refTypingOk at hrt
    split at hrt
    · next e'' k2 hl =>
      obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
      obtain ⟨hhas, u', hvku, B', hev⟩ :=
        hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
      obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 T htu
        (fun _ _ => rfl) r0 hr0
      have hE0 := envOk_letIn (B := max 0 B') (Γ := fun _ => none) (env := Env.Env [] bsE)
        (x := r0.1) (fun _ _ _ h => by cases h) hhas hvku (fun f hf => hev f hf)
      simp only [env_bind] at hE0
      obtain ⟨hh, w', rw', B'', hm⟩ :=
        hLE ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE0 f0 _ hf0
      have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
        subst h
        cases Inox.Lowered.has_primLike rfl hh
      rw [holds_true hnp hw] at rw'
      rw [vk_primLike_eq rfl rw'] at hm
      exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
    · cases hrt
  · -- the invariant of the datatype
    split at h
    · next s' tps' =>
      split at h
      · next s0' tp' f eqf hsl =>
        simp only [Option.any_eq_true] at h
        obtain ⟨c'', hc', he⟩ := h
        cases Inox.Lowered.exprEq_eq _ _ _ he
        obtain ⟨N0, hN0⟩ := inv_call_holds hO hTW hBI hIH (bs := bs) (fun m => hu _ m) htu hsl
        obtain ⟨-, b', hvkb, B', hev⟩ := hLE
          (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
          _ _ _ hEnv N0 _ (hN0 N0 (le_refl _))
        rw [show b' = .BoolV true from any_prim hvkb rfl] at hev
        exact ⟨max N0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
      · cases h
    · cases h

/-- A constructor of a datatype of one instance is lowered to the same one at any type arguments. -/
theorem link_ctors1 {R : InputRead} {L : Link} {c c' : Id} (hc : (L.sig R).ctors1 c = some c')
    (θ : List Ty) : (L.sig R).ctors c θ = some c' := by
  simp only [Link.sig] at hc
  split at hc
  · next h1 =>
    split at hc
    · next h2 => simp only [Link.sig, Link.ctorAt, h1, nm_oneInst h2]; exact hc
    · cases hc
  · cases hc

/-- A construction of the constructor `cI` at the instance `vtps` that is lowered at a kind of
`instKind` is lowered to one of the constructor that this instance of `cI` is lowered to. -/
theorem instKind_ctor {R : InputRead} {L : Link} {C : Codes} {CT : DCodes} {k : LK} {cI c'' : Id}
    {vtps : List Ty} (hk : instKind R L k cI vtps = true)
    (hK : (L.sig R).ctors cI vtps = some c'')
    (hsub : ∀ {v v' : Value}, VK (L.sig R).cmap C k v v' CT → VK (L.sig R).cmap C .any v v' CT)
    {vs : List Value} {u : Value} (hv : VK (L.sig R).cmap C k (.ADTV cI vtps vs) u CT) :
    ∃ tps' vs', u = .ADTV c'' tps' vs' := by
  unfold instKind at hk
  split at hk
  · next i =>
    split at hk
    · next j ks hj =>
      obtain rfl := eq_of_beq hk
      cases vk_data.mp hv with
      | mk hc hk' hs =>
        obtain ⟨-, -, -, h1, -⟩ := link_kinds_inv hj
        obtain ⟨-, -, -, h2, -⟩ := link_kinds_inv hk'
        subst h1 h2
        cases hK.symm.trans hc
        exact ⟨_, _, rfl⟩
    · cases hk
  · obtain ⟨c2, tps', vs', θ2, rfl, hK2, -⟩ := any_adt_inv (hsub hv)
    obtain ⟨c3, h3⟩ := Option.isSome_iff_exists.mp hk
    have h1 := link_ctors1 h3 vtps
    have h2 := link_ctors1 h3 θ2
    cases hK.symm.trans h1
    cases Option.some.inj (h2.symm.trans hK2)
    exact ⟨_, _, rfl⟩

/-- What `testAt` says: the condition has the value `b` where `es` has a value of the constructor
`cI`. -/
theorem testAt_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {es : Expr} {cI : Id} {g : Expr} {b : Bool}
    {vtps : List Ty} (h : testAt R L Γ es cI vtps g = some b) {vs : List Value}
    (hu : ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok (.ADTV cI vtps vs)) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b := by
  unfold testAt at h
  split at h
  · cases h
    exact ⟨0, fun m _ => by simp [feval_boolA, fevalA]⟩
  · next y' c' =>
    split at h
    · next e k c'' hl hK =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true] at hc
        cases Inox.Lowered.exprEq_eq _ _ _ hc.1.1
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        obtain ⟨tps', vs', rfl⟩ := instKind_ctor hc.2 hK (vk_sub hc.1.2) hvku
        refine ⟨max 0 B', fun m hm => ?_⟩
        have hym := hev m hm
        subst h
        by_cases hcc : c'' = c'
        · subst hcc; simp [feval_boolA, fevalA, hym]
        · simp [feval_boolA, fevalA, hym, hcc, Ne.symm hcc]
      · cases h
    · cases h
  · cases h

/-- An expression of the query that a Boolean expression of the input is lowered to has the value
of that expression. -/
theorem lowersB_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {b : Bool}
    (h : lowersCheck (L.sig R) 1000 Γ e g .prim = true)
    (hv : ∀ n, fevalA (asmC noGraph O R.program) noGraph O R.program n (Env.Env [] bs) e =
      .Ok (.BoolV b)) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b := by
  obtain ⟨-, b', hvkb, B', hev⟩ := hLE ((lowers_sound _ 1000).1 _ _ _ _ h) _ _ _ hEnv 0 _ (hv 0)
  rw [show b' = .BoolV b from hvkb.2] at hev
  exact ⟨max 0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩

/-- The typing of a set or a map that isn't empty where it is made of its parts. -/
theorem partIte_holds {g g' b : Expr} {b0 : Bool}
    (h1 : ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0)
    (h2 : b0 = false → (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) ∧
      ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env'
      (.IfExpr g (.BooleanLiteral true) (.Assume g' b)) = .Ok true := by
  obtain ⟨N1, h1⟩ := h1
  cases b0 with
  | true =>
    refine ⟨N1, fun m hm => ?_⟩
    rw [feval_boolA, fevalA, h1 m hm]
    simp [fevalA]
  | false =>
    obtain ⟨⟨N2, h2⟩, hc⟩ := h2 rfl
    obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
      feval_boolA (asmC G O P) G O P m env' c = .Ok true) (conjsOf b) hc
    refine ⟨max N1 (max N2 N), fun m hm => ?_⟩
    have hb : fevalA (asmC G O P) G O P m env' b = .Ok (.BoolV true) := by
      by_cases hA : ∃ cs, b = .And cs
      · obtain ⟨cs, rfl⟩ := hA
        rw [fevalA]
        exact feval_andA_true fun c hc => hN c hc m (by omega)
      · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
          m (by omega))
    rw [feval_boolA, fevalA, h1 m (by omega)]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, h2 m (by omega)]
    simp [hb]

/-- What the query compares by the normal forms of what the values of the kinds of `clK` are lowered
to (`partLow`): each function value has one code at each dispatcher of whose type the query
quantifies over no function values, and the program of the query has no equality of its own and counts
the lowered keys of maps as infinite. -/
structure OneLow (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) :
    Prop where
  inj : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d
  noEq : ∀ c, sort_equality P c = none
  keys : (L.sig R).cmap.KeysInfIn P
  plain : C.Plain
  one : Inox.Lowered.Own.OneCode (L.oneAt R) (L.oneList R).contains (L.sig R).cmap C CT

/-- What an expression whose value doesn't depend on the evaluator is lowered to. -/
theorem lowsK_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {k : LK} {v : Value}
    (h : lowersCheck (L.sig R) 1000 Γ e g k = true)
    (hv : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) :
    Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' CT ∧
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v' := by
  obtain ⟨hh, v', hvk, B', hev⟩ := hLE ((lowers_sound _ 1000).1 _ _ _ _ h) _ _ _ hEnv 0 _ (hv _ 0)
  exact ⟨hh, v', hvk, max 0 B', fun m hm => hev m hm⟩

/-- `lowsK_eval` without representatives of quotients. -/
theorem lowsK_own (hr : C.Plain)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {k : LK} {v : Value}
    (h : lowersCheck (L.sig R) 1000 Γ e g k = true)
    (hv : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) :
    Has (L.sig R).kinds Cd k v ∧ ∃ v', Inox.Lowered.Own.VK (L.sig R).cmap C k v v' CT ∧
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v' :=
  let ⟨hh, v', hvk, hev⟩ := lowsK_eval hEnv hLE h hv
  ⟨hh, v', (vk_own hr).mp hvk, hev⟩

/-- The set `v` has an element, or the map `v` an entry. -/
def HasParts : Value → Prop
  | .SetV _ xs => xs ≠ []
  | .MapV _ _ es _ => es ≠ []
  | _ => True

/-- The conditions of `partLowOf` hold: the first is `true` where the set or map is empty, and the
second holds, where `chk` says what is lowered to what and `one` of which kinds the function values
have one code each, at the codes that `CT` takes. -/
theorem partLowOf_holds (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hne : ∀ c, sort_equality P c = none) (hP : (L.sig R).cmap.KeysInfIn P) {J H : Id → Bool}
    (hC : Inox.Lowered.Own.OneCode J H (L.sig R).cmap C CT)
    {chk : Expr → Expr → LK → Bool} {one : LK → Bool}
    (hone : ∀ k, one k = true → Inox.Lowered.Own.codesIn J H k = true)
    (hchk : ∀ {e g : Expr} {k : LK} {v : Value}, chk e g k = true →
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) →
      Has (L.sig R).kinds Cd k v ∧ ∃ v', Inox.Lowered.Own.VK (L.sig R).cmap C k v v' CT ∧
        ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v')
    {d : PartDef} {g g' : Expr} (h : partLowOf R L Γ chk one d g g' = true) {v : Value} (hb : PartBinds bs v d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  have hvar : ∀ {x w}, lookup_var bs x = .Ok w → ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) (.Variable x) = .Ok w := fun h A n => by
    rw [fevalA]; exact h
  have hE := link_elKinds L R
  have hF := link_clKinds L R
  unfold partLowOf at h
  split at h
  · next p e rest U q V q' s r =>
    obtain ⟨hr, B, xs, rfl, hx⟩ := hb
    split at h
    · next A ke e' hΓ hs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hq, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨hh, a, hva, N1, he1⟩ := hchk h1 hu
      refine ⟨_, ⟨N1, fun m hm => by
        rw [feval_boolA, Inox.Lowered.Own.set_empty_query hO hva (he1 m hm)]⟩, fun hb0 => ?_⟩
      have hne' : xs ≠ [] := by simpa using hb0
      refine ⟨hne', ?_⟩
      obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne'
      obtain ⟨-, a2, hva2, N2, he2⟩ := hchk h2 hu
      obtain ⟨-, b, hvb, N3, he3⟩ := hchk h3 (hvar hr)
      obtain ⟨-, x', hvx, N4, he4⟩ := hchk h4 (hvar (hx x xs' rfl))
      refine ⟨max (max N1 N2) (max N3 N4), fun m hm => ?_⟩
      rw [feval_boolA, Inox.Lowered.Own.set_parts_query hO hK hE hF hC hne hP hk (hone _ hq) hh (.head _)
        hva2 hvb hvx hs (he2 m (by omega)) (he3 m (by omega)) (he4 m (by omega))]
    · cases h
  · next p k w dv rest K V q δ K' V' q' r k' w' =>
    obtain ⟨hr, k0, v0, es, δ0, rfl, hδ, hx⟩ := hb
    split at h
    · next A B kk kw hΓ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      obtain ⟨hh, a, hva, N1, he1⟩ := hchk h1 hu
      obtain ⟨-, d', hvd, N6, he6⟩ := hchk h6 (hvar hδ)
      obtain ⟨b0, hb0, hem⟩ := Inox.Lowered.Own.map_empty_query (V1 := K') (V2 := V') hO hK hE hF hC
        hne hP hk (hone _ hq) hh hva hvd
      refine ⟨b0, ⟨max N1 N6, fun m hm => by
        rw [feval_boolA, hem (he1 m (by omega)) (he6 m (by omega))]⟩, fun hb => ?_⟩
      have hne' : es ≠ [] := fun he => by rw [hb0 he] at hb; cases hb
      refine ⟨hne', ?_⟩
      obtain ⟨⟨a0, b1⟩, es', rfl⟩ := List.exists_cons_of_ne_nil hne'
      obtain ⟨ha0, hb1⟩ := hx a0 b1 es' rfl
      obtain ⟨-, a2, hva2, N2, he2⟩ := hchk h2 hu
      obtain ⟨-, b, hvb, N3, he3⟩ := hchk h3 (hvar hr)
      obtain ⟨-, x', hvx, N4, he4⟩ := hchk h4 (hvar ha0)
      obtain ⟨-, y', hvy, N5, he5⟩ := hchk h5 (hvar hb1)
      refine ⟨max (max N1 N2) (max N3 (max N4 N5)), fun m hm => ?_⟩
      rw [feval_boolA, Inox.Lowered.Own.map_parts_query hO hK hE hF hC hne hP hk (hone _ hq) hh hva2 hvb hvx hvy
        (he2 m (by omega)) (he3 m (by omega)) (he4 m (by omega)) (he5 m (by omega))]
    · cases h
  · cases h

/-- The function values inside the values of the variables of the context have one code each: the
values are lowered to the codes of the function values themselves. -/
def OwnEnv (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals)
    (B0 : Int) (Γ : Id → Option (Expr × LK)) (env env' : Env) : Prop :=
  ∃ CT, Inox.Lowered.Own.OneCode (fun _ => true) (fun _ => true) (L.sig R).cmap C CT ∧
    EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ env env' CT

/-- The conditions of `partLow` hold: the first is `true` where the set or map is empty, and the
second holds. -/
theorem partLow_holds (hO : O.Sound) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {d : PartDef} {g g' : Expr}
    (h : partLow R L Γ d g g' = true) {v : Value} (hb : PartBinds bs v d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  simp only [partLow, Bool.or_eq_true] at h
  rcases h with h | h
  · exact partLowOf_holds hO hOne.inj hOne.noEq hOne.keys hOne.one (fun _ h => h)
      (fun h hv => lowsK_own hOne.plain hEnv hLE h hv) h hb hu
  · obtain ⟨CT', hC, hE⟩ := hOwn
    refine partLowOf_holds (Cd := Cd) hO hOne.inj hOne.noEq hOne.keys hC (fun k _ => codesIn_all k) (fun h hv => ?_) h hb hu
    unfold ctxLow at h
    split at h
    · next x =>
      obtain ⟨⟨q', k'⟩, hx, h⟩ := (Option.any_eq_true _ _).mp h
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      obtain rfl := LK.eqB_eq _ _ h.2
      obtain ⟨w, hw, hh, v', hvk, hev⟩ := hE x _ _ hx
      have hv0 := hv (asmC G O P) 0
      rw [fevalA, hw] at hv0
      cases hv0
      exact ⟨hh, v', (vk_own hOne.plain).mp hvk, B0, hev⟩
    · cases h

/-- The conditions of a typing unfolded at the parts of a set or a map hold: the first is `true` where
the set or map is empty, and the second holds. -/
theorem partEqs_holds (hO : O.Sound) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {d : PartDef} {g g' : Expr}
    (h : partEqs R L Γ d g g' = true) {v : Value} (hd : PartAt O R bs d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  obtain ⟨hofv, hb⟩ := hd v hu
  simp only [partEqs, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hfo, hkc⟩, h⟩ | h
  swap
  · exact partLow_holds hO hOne hOwn hEnv hLE h hb hu
  split at h
  · next p e rest U =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, B, xs, rfl, hx⟩ := hb
    simp only [PartDef.ty, erase, foTy] at hfo
    simp only [PartDef.ty, erase, keyCTy] at hkc
    refine ⟨_, lowersB_eval hEnv hLE h.1 fun n => set_empty_eval (P := R.program) hO (hu _ n),
      fun h0 => ?_⟩
    have hne : xs ≠ [] := by simpa using h0
    refine ⟨hne, ?_⟩
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact lowersB_eval hEnv hLE h.2 fun n => set_parts_eval (P := R.program) hO hfo (FoKeys.of_foKeys hkc) (hu _ n)
      hofv (.head _) (hx x xs' rfl) hr
  · next p k w dv rest K V =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, k0, v0, es, δ, rfl, hδ, hx⟩ := hb
    simp only [PartDef.ty, erase, foTy, Bool.and_eq_true] at hfo
    refine ⟨_, lowersB_eval hEnv hLE h.1 fun n =>
      map_empty_eval (P := R.program) hO hfo.1 (FoKeys.of_foKeys (by simp only [PartDef.ty] at hkc; exact hkc)) hfo.2 (hu _ n) hofv hδ, fun h0 => ?_⟩
    have hne : es ≠ [] := by
      rintro rfl
      exact absurd (canonD_map_iff.mpr ⟨rfl, fun _ => rfl⟩) (@of_decide_eq_false _ (_) h0)
    refine ⟨hne, ?_⟩
    obtain ⟨⟨a, b'⟩, es', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨ha, hb'⟩ := hx a b' es' rfl
    exact lowersB_eval hEnv hLE h.2 fun n =>
      map_parts_eval (P := R.program) hO hfo.1 (FoKeys.of_foKeys (by simp only [PartDef.ty] at hkc; exact hkc)) hfo.2 (hu _ n) hofv ha hb' hr

/-- An assumption of `partGuard` holds where the path of the definition has a value of the type `T`
and the variables of the definition its parts. -/
theorem partGuard_holds (hO : O.Sound) (hTW : O.TypingWF R.program) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {rec : Expr → Ty → Expr → Bool} {T : Ty} {d : PartDef}
    {a : Expr} (hd : PartAt O R bs d) (h : partGuard R L Γ rec T d a = true)
    (hrec : ∀ e U c, rec e U c = true → ∀ (w : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok w) →
      O.has_type R.program (Env.Env [] bsE) w U = true →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true)
    {v : Value} {bsE : List Binding}
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v)
    (hty : O.has_type R.program (Env.Env [] bsE) v T = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' a = .Ok true := by
  obtain ⟨-, hb⟩ := hd v hu
  have hvar : ∀ {x w}, lookup_var bs x = .Ok w → ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) (.Variable x) = .Ok w := fun h A n => by
    rw [fevalA]; exact h
  unfold partGuard at h
  split at h
  · next p e rest U W =>
    split at h
    · next g g' b =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨hg, hcs⟩ := h
      obtain ⟨hr, B, xs, rfl, hx⟩ := hb
      obtain ⟨_, _, he, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty
      cases he
      obtain ⟨b0, h0, h1⟩ := partEqs_holds hO hOne hOwn hEnv hLE hg hd hu
      refine partIte_holds h0 fun hb0 => ?_
      obtain ⟨hne, h2⟩ := h1 hb0
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨h2, fun c hc => ?_⟩
      rcases hcs c hc with h | h
      · exact hrec _ _ _ h x bsE (hvar (hx x xs rfl)) (hxs x (.head _))
      · exact hrec _ _ _ h _ bsE (hvar hr) hty
    · cases h
  · next p k w dv rest K V A B =>
    obtain ⟨hr, k0, v0, es, δ, rfl, hδ, hx⟩ := hb
    obtain ⟨_, _, _, _, he, -, -, hdT, hes, -⟩ := (Inox.Lowered.has_type_map hO hTW).mp hty
    cases he
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hrec _ _ _ h δ bsE (hvar hδ) hdT
    · split at h
      · next g g' b =>
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
        obtain ⟨hg, hcs⟩ := h
        obtain ⟨b0, h0, h1⟩ := partEqs_holds hO hOne hOwn hEnv hLE hg hd hu
        refine partIte_holds h0 fun hb0 => ?_
        obtain ⟨hne, h2⟩ := h1 hb0
        obtain ⟨⟨a, b'⟩, es, rfl⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨ha, hb'⟩ := hx a b' es rfl
        refine ⟨h2, fun c hc => ?_⟩
        rcases hcs c hc with (h | h) | h
        · exact hrec _ _ _ h a bsE (hvar ha) (hes a b' (.head _)).1
        · exact hrec _ _ _ h b' bsE (hvar hb') (hes a b' (.head _)).2
        · exact hrec _ _ _ h _ bsE (hvar hr) hty
      · cases h
  · cases h

/-- An assumption of `unfTypingOk` holds where `es` has a value of the type `T`, of the
constructor of `κ` where there is one. -/
theorem unfTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) (hCP : C.Plain) (hne : ∀ c, sort_equality P c = none)
    (hTF : typFnsSimple R L.typFns = true → ∀ v, TrueAtV (asmC G O P) G O R.program P L.typFns L.nm
      (L.sig R).cmap C CT (env_types env') v)
    {tv : Id → Bool}
    (htv : ∀ y, tv y = true → lookup_var (env_vars env') y = .Ok (.BoolV true)) {ps : List PartDef}
    (hPA : ∀ d ∈ ps, PartAt O R bs d ∧ OneLow O P R L C CT ∧
      OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env') :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr), unfTypingOk R L tv Γ ps n es T κ a = true →
      ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      (∀ cI fs, κ = some (cI, fs) → ∃ vtps vs s, v = .ADTV cI vtps vs ∧
        lookup_ctor R.ctors cI = .Ok (.Constructor cI s fs)) →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' a = .Ok true := by
  intro n
  induction n with
  | zero => intro es T κ a h; cases h
  | succ n ih =>
    intro es T κ a h v bsE hu hty hκ
    unfold unfTypingOk at h
    replace h := (Bool.and_eq_true_iff.mp h).2
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    rotate_left 3
    · -- unfolded at the parts of a set or a map
      obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      refine partGuard_holds hO hTW (hPA d hd).2.1 (hPA d hd).2.2 hEnv hLE (hPA d hd).1 h.2 (fun e U c hc w bsE' hw hwt => ?_) hu hty
      exact ih e U none c hc w bsE' hw hwt (fun _ _ h => by cases h)
    · exact leafTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE hCP hne hTF htv h hu hty
    · split at h
      · next b => subst h; exact ⟨0, fun m _ => by simp [feval_boolA, fevalA]⟩
      · next as =>
        obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
          feval_boolA (asmC G O P) G O P m env' c = .Ok true) as fun c hc =>
            ih es T κ c (List.all_eq_true.mp h c hc) v bsE hu hty hκ
        refine ⟨N, fun m hm => ?_⟩
        have := feval_andA_true fun c hc => hN c hc m hm
        simp [feval_boolA, fevalA, this]
      · next g a1 a2 =>
        split at h
        · next cI fs s0 tps0 =>
          split at h
          · next b hb =>
            obtain ⟨vtps, vs, s, rfl, -⟩ := hκ cI fs rfl
            obtain ⟨_, _, _, _, _, _, _, _, _, he, _, _, rfl, _⟩ :=
              (Inox.Lowered.has_type_adt hO hTW).mp hty
            cases he
            have hte : erase_all (O.resolve_all (env_types (Env.Env [] bsE)) tps0) = erase_all tps0 := by
              simp only [env_types, resolve_all_empty hO]
            rw [hte] at hu hκ hty
            obtain ⟨N1, h1⟩ := testAt_eval hEnv hLE hb hu
            obtain ⟨N2, h2⟩ := ih es _ _ _ h _ bsE hu hty hκ
            refine ⟨max N1 N2, fun m hm => ?_⟩
            have h1' := h1 m (by omega)
            have h2' := fevalA_of_boolA (h2 m (by omega))
            cases b <;> simp_all [feval_boolA, fevalA]
          · cases h
        · cases h
      · cases h
    · replace h := (Bool.and_eq_true_iff.mp h).2
      split at h
      · next z B p =>
        refine ih es B κ a h v bsE hu ?_ hκ
        (rw [(hTW.so hO).has_type] at hty <;> try twf)
        simp only [Bool.and_eq_true] at hty
        exact hty.1
      · next Ts =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next U hU =>
          (rw [(hTW.so hO).has_type] at hty <;> try twf)
          cases v <;> simp only [Bool.false_eq_true] at hty
          next vs =>
          obtain ⟨u, hn, ht⟩ := nth_have_types hO hTW hty hU
          exact ih _ U none a hi u bsE (fun A m => by
            simp only [fevalA, hu A m, hn]) ht (fun _ _ h => by cases h)
        · cases hi
      · next Ps U =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next V hV =>
          obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hty
          obtain ⟨u, hn, ht⟩ := sigma_comp (a := es) (k := 1) (f := fun
              | .TupleSelect _ j => match nth vs j with
                | .Ok w => w
                | _ => .UnitV
              | _ => .UnitV) hvs
            (fun m w hw => by simp only [nth_succ_of_getElem? vs m w hw]) hV
          exact ih _ V none a hi u _ (fun A m => by
            simp only [fevalA, hu A m, nth_succ_of_getElem? vs i u hn]) ht (fun _ _ h => by cases h)
        · cases hi
      · next s tps =>
        obtain ⟨cI, vtps, vs, fs, tparams, rfl, hc, -, -⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        have hm := (lookup_ctor_mem hc).1
        have h1 := List.all_eq_true.mp h _ hm
        simp only [bne_self_eq_false, Bool.false_or] at h1
        exact ih es _ _ a h1 _ bsE hu hty fun cI' fs' he => by
          cases he; exact ⟨_, _, _, rfl, hc⟩
      · next s tps cI fs =>
        obtain ⟨vtps, vs, s1, rfl, hc⟩ := hκ cI fs rfl
        obtain ⟨cI', vtps', vs', fs', tparams, he, hc', hσ, hp0⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        cases he
        rw [hc] at hc'
        cases hc'
        obtain ⟨⟨sel, T0⟩, -, hp⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
        simp only at hp
        split at hp
        · next U hT' =>
          cases hU : fieldTy fs sel with
          | none => simp [hU] at hT'
          | some U0 =>
          simp only [hU, Option.bind_some] at hT'
          obtain ⟨u, E'', hsel, hE'', ht⟩ := select_field_ty hO hTW hp0 hU
          rw [hσ] at hT'
          obtain ⟨⟨ts, bs'⟩, hE', ht'⟩ :=
            fieldTyAt_typed hO hTW (plainOk_plain O R) (by rw [hE'']; rfl) hT' ht
          simp only [env_types] at hE'
          subst hE'
          refine ih _ U none a hp u bs' (fun A m => ?_) ht' (fun _ _ h => by cases h)
          have := hu A m
          simp only [InputRead.program] at this ⊢
          simp only [fevalA, this, hc, hsel]
        · cases hp
      · cases h

/-- A proposition of `typingP` holds where `es` has a value of the type `T`, of the constructor of
`κ` where there is one, where the propositions that the calls of the invariants of datatypes are
lowered to (`invLeafP`) hold where those of the input do (`hinv`). -/
theorem typingP_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) (hCP : C.Plain) (hne : ∀ c, sort_equality P c = none)
    (hTF : typFnsSimple R L.typFns = true → ∀ v, TrueAtV (asmC G O P) G O R.program P L.typFns L.nm
      (L.sig R).cmap C CT (env_types env') v)
    (hinv : ∀ es T a, invLeafP R L Γ es T a = true → ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      EvAt (fun m => ftruth G O P m env' a) true) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      typingP R L Γ n es T κ a = true →
      ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      (∀ cI fs, κ = some (cI, fs) → ∃ vtps vs s, v = .ADTV cI vtps vs ∧
        lookup_ctor R.ctors cI = .Ok (.Constructor cI s fs)) →
      EvAt (fun m => ftruth G O P m env' a) true := by
  intro n
  induction n with
  | zero => intro es T κ a h; cases h
  | succ n ih =>
    intro es T κ a h v bsE hu hty hκ
    unfold typingP at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · -- an assumption of `unfTypingOk`, a Boolean expression
      obtain ⟨N, hN⟩ := unfTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE hCP hne hTF
        (fun y h => by cases h) (ps := []) (fun _ h => by cases h) 40 es T κ a (Bool.and_eq_true_iff.mp h).2 v bsE hu hty hκ
      exact ⟨N, fun m hm => ftruth_of_boolA (hN m hm)⟩
    · -- the lowering of the call of the invariant of the datatype
      exact hinv es T a h v bsE hu hty
    · split at h
      · next as =>
        obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => ftruth G O P m env' c = .Ok true) as
          fun c hc => ih es T κ c (List.all_eq_true.mp h c hc) v bsE hu hty hκ
        refine ⟨N, fun m hm => ?_⟩
        beta_reduce
        rw [ftruthA]
        exact ftruth_allA_of fun c hc => hN c hc m hm
      · next g a1 a2 =>
        split at h
        · next cI fs s0 tps0 =>
          split at h
          · next b hb =>
            obtain ⟨vtps, vs, s, rfl, -⟩ := hκ cI fs rfl
            obtain ⟨_, _, _, _, _, _, _, _, _, he, _, _, rfl, _⟩ :=
              (Inox.Lowered.has_type_adt hO hTW).mp hty
            cases he
            have hte : erase_all (O.resolve_all (env_types (Env.Env [] bsE)) tps0) = erase_all tps0 := by
              simp only [env_types, resolve_all_empty hO]
            rw [hte] at hu hκ hty
            obtain ⟨N1, h1⟩ := testAt_eval hEnv hLE hb hu
            obtain ⟨N2, h2⟩ := ih es _ _ _ h _ bsE hu hty hκ
            refine ⟨max N1 N2, fun m hm => ?_⟩
            have h1' := ftruth_of_boolA (h1 m (by omega))
            have h2' := h2 m (by omega)
            beta_reduce at h2' ⊢
            rw [ftruthA, h1']
            cases b <;> simpa using h2'
          · cases h
        · cases h
      · cases h
    · split at h
      · next z B p =>
        refine ih es B κ a h v bsE hu ?_ hκ
        (rw [(hTW.so hO).has_type] at hty <;> try twf)
        simp only [Bool.and_eq_true] at hty
        exact hty.1
      · next Ts =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next U hU =>
          (rw [(hTW.so hO).has_type] at hty <;> try twf)
          cases v <;> simp only [Bool.false_eq_true] at hty
          next vs =>
          obtain ⟨u, hn, ht⟩ := nth_have_types hO hTW hty hU
          exact ih _ U none a hi u bsE (fun A m => by
            simp only [fevalA, hu A m, hn]) ht (fun _ _ h => by cases h)
        · cases hi
      · next Ps U =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next V hV =>
          obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hty
          obtain ⟨u, hn, ht⟩ := sigma_comp (a := es) (k := 1) (f := fun
              | .TupleSelect _ j => match nth vs j with
                | .Ok w => w
                | _ => .UnitV
              | _ => .UnitV) hvs
            (fun m w hw => by simp only [nth_succ_of_getElem? vs m w hw]) hV
          exact ih _ V none a hi u _ (fun A m => by
            simp only [fevalA, hu A m, nth_succ_of_getElem? vs i u hn]) ht (fun _ _ h => by cases h)
        · cases hi
      · next s tps =>
        obtain ⟨cI, vtps, vs, fs, tparams, rfl, hc, -, -⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        have hm := (lookup_ctor_mem hc).1
        have h1 := List.all_eq_true.mp h _ hm
        simp only [bne_self_eq_false, Bool.false_or] at h1
        exact ih es _ _ a h1 _ bsE hu hty fun cI' fs' he => by
          cases he; exact ⟨_, _, _, rfl, hc⟩
      · next s tps cI fs =>
        obtain ⟨vtps, vs, s1, rfl, hc⟩ := hκ cI fs rfl
        obtain ⟨cI', vtps', vs', fs', tparams, he, hc', hσ, hp0⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        cases he
        rw [hc] at hc'
        cases hc'
        obtain ⟨⟨sel, T0⟩, -, hp⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
        simp only at hp
        split at hp
        · next U hT' =>
          cases hU : fieldTy fs sel with
          | none => simp [hU] at hT'
          | some U0 =>
          simp only [hU, Option.bind_some] at hT'
          obtain ⟨u, E'', hsel, hE'', ht⟩ := select_field_ty hO hTW hp0 hU
          rw [hσ] at hT'
          obtain ⟨⟨ts, bs'⟩, hE', ht'⟩ :=
            fieldTyAt_typed hO hTW (plainOk_plain O R) (by rw [hE'']; rfl) hT' ht
          simp only [env_types] at hE'
          subst hE'
          refine ih _ U none a hp u bs' (fun A m => ?_) ht' (fun _ _ h => by cases h)
          have := hu A m
          simp only [InputRead.program] at this ⊢
          simp only [fevalA, this, hc, hsel]
        · cases hp
      · cases h

/-- What the query gives the parts of the sets of `L.sw` that are variables of the query (`qv`, `swVal`):
the set itself to the rest, the first of its elements to the element, and the unfolded typing of the
set holds where what it states of its parts does. -/
def SwAt (G : Graph) (O : Oracle) (P : Program) (L : Link) (W : List (Id × Ty)) (qv : Id → Bool)
    (env' : Env) : Prop :=
  (∀ y U e rest, (y, U, e, rest) ∈ L.sw → qv y = true → qv e = true → qv rest = true → e ≠ rest →
    L.pre e = none → L.pre rest = none → W.lookup e = none → W.lookup rest = none →
    ∀ B xs, lookup_var (env_vars env') y = .Ok (.SetV B xs) →
    lookup_var (env_vars env') rest = .Ok (.SetV B xs) ∧
    (∀ x xs', xs = x :: xs' → lookup_var (env_vars env') e = .Ok x) ∧
    ∀ B0 B1 b, (xs ≠ [] → ∃ N : Int, ∀ m, N ≤ m → fevalA (asmC G O P) G O P m env' b = .Ok (.BoolV true)) →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' (.IfExpr (.Equals (.Variable y)
        (.FiniteSet [] B0)) (.BooleanLiteral true) (.Assume (.Equals (.Variable y)
          (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true) ∧
  -- and the unfolding that names the rest only
  ∀ y U e rest, (y, U, e, rest) ∈ L.sw → qv y = true → qv rest = true → e ≠ rest →
    L.pre rest = none → W.lookup rest = none →
    ∀ B xs, lookup_var (env_vars env') y = .Ok (.SetV B xs) →
    lookup_var (env_vars env') rest = .Ok (.SetV B xs) ∧
    ∀ B0 b, (xs ≠ [] → ∃ N : Int, ∀ m, N ≤ m → fevalA (asmC G O P) G O P m env' b = .Ok (.BoolV true)) →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' (.IfExpr (.Equals (.Variable y)
        (.FiniteSet [] B0)) (.BooleanLiteral true) b) = .Ok true

theorem lookup_of_feval_var {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} {y : Id}
    {v : Value} (h : feval G O P fuel env (.Variable y) = .Ok v) : lookup_var (env_vars env) y = .Ok v := by
  cases env with
  | Env tys bs => simpa [fevalA, env_vars] using h

/-- The typings of `swTyping` hold, where the variables of the query of the parts of the sets have
the values of `SwAt`. -/
theorem swTyping_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program) (hLE : LowerEval G O P R L C Cd CT) (hCP : C.Plain)
    (hne : ∀ c, sort_equality P c = none)
    (hTF : typFnsSimple R L.typFns = true → ∀ v, TrueAtV (asmC G O P) G O R.program P L.typFns L.nm
      (L.sig R).cmap C CT (env_types env') v)
    {tv qv : Id → Bool}
    (htv : ∀ y, tv y = true → lookup_var (env_vars env') y = .Ok (.BoolV true))
    (hSW : SwAt G O P L (L.wkeys R) qv env')
    {Γ : Id → Option (Expr × LK)} {x y : Id} {k : LK} {T : Ty} {g : Expr}
    (hx : Γ x = some (.Variable y, k)) (h : swTyping R L tv qv Γ y k T g = true)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    {v : Value} {bsE : List Binding} (hv : lookup_var bs x = .Ok v)
    (ht : O.has_type R.program (Env.Env [] bsE) v T = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok true := by
  unfold swTyping at h
  split at h
  · next q B0' q' B1' e rest b A ke U =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true,
      List.all_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, her⟩, hey⟩, hry⟩, hqy⟩, hqe⟩, hqr⟩, hpe⟩, hpr⟩, hwe⟩, hwr⟩,
      ⟨⟨y0, U0, e0, r0⟩, hmem, hsw⟩⟩, hcs⟩ := h
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsw
    simp only at h1 h2 h3
    subst y0 e0 r0
    obtain ⟨v0, hv0, hHas, v', hvk, hfe⟩ := hEnv x _ _ hx
    simp only [env_vars, hv] at hv0
    cases hv0
    have hy := lookup_of_feval_var (hfe B0 (le_refl _))
    obtain ⟨Bv, xs, rfl, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW.toAnswered).mp ht
    cases hHas with
    | mset hmH _ _ _ =>
    cases v' with
    | SetV B' xs' =>
      have hpm : Pm (fun a a' => VK (L.sig R).cmap C ke a a' CT) xs xs' := hvk
      obtain ⟨hr, he, hguard⟩ := hSW.1 _ _ _ _ hmem hqy hqe hqr her hpe hpr hwe hwr B' xs' hy
      refine hguard B0' B1' b fun hn => ?_
      obtain ⟨x0, xs0, rfl⟩ : ∃ x0 xs0, xs' = x0 :: xs0 := by
        cases xs' with
        | nil => exact absurd rfl hn
        | cons x0 xs0 => exact ⟨x0, xs0, rfl⟩
      have hle := he x0 xs0 rfl
      obtain ⟨w, hw, hww⟩ := hpm.2 x0 (.head _)
      have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
          feval_boolA (asmC G O P) G O P m env' c = .Ok true := by
        intro c hc
        rcases Bool.or_eq_true_iff.mp (hcs c hc) with hc | hc
        · exact leafTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH
            (envOk_letIn (x := e) hEnv (hmH w hw) hww fun f _ => by
              cases env' with
              | Env tys bs' => simpa [fevalA, env_vars] using hle)
            hLE hCP hne hTF htv hc (u := w) (bsE := bsE)
            (fun A m => by simp [fevalA, env_bind, env_vars, lookup_var]) (hxs w hw)
        · exact leafTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH
            (envOk_letIn (x := rest) hEnv (Has.mset hmH ‹_› ‹_› ‹_›) hvk fun f _ => by
              cases env' with
              | Env tys bs' => simpa [fevalA, env_vars] using hr)
            hLE hCP hne hTF htv hc (u := .SetV Bv xs) (bsE := bsE)
            (fun A m => by simp [fevalA, env_bind, env_vars, lookup_var]) ht
      obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
        feval_boolA (asmC G O P) G O P m env' c = .Ok true) (conjsOf b) hconj
      refine ⟨N, fun m hm => ?_⟩
      by_cases hA : ∃ cs, b = .And cs
      · obtain ⟨cs, rfl⟩ := hA
        rw [fevalA]
        exact feval_andA_true fun c hc => hN c hc m hm
      · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _) m hm)
    | _ => exact (hvk : False).elim
  · next q B0' b A ke U hnA =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true,
      List.all_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, ⟨y0, U0, e, rest⟩, hmem, ⟨⟨⟨⟨⟨⟨⟨h1, her⟩, hry⟩, hqy⟩, hqr⟩, hpr⟩, hwr⟩, hcs⟩⟩ := h
    simp only at h1 her hry hqy hqr hpr hwr hcs
    subst y0
    obtain ⟨v0, hv0, hHas, v', hvk, hfe⟩ := hEnv x _ _ hx
    simp only [env_vars, hv] at hv0
    cases hv0
    have hy := lookup_of_feval_var (hfe B0 (le_refl _))
    obtain ⟨Bv, xs, rfl, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW.toAnswered).mp ht
    cases hHas with
    | mset hmH _ _ _ =>
    cases v' with
    | SetV B' xs' =>
      obtain ⟨hr, hguard⟩ := hSW.2 _ _ _ _ hmem hqy hqr her hpr hwr B' xs' hy
      refine hguard B0' b fun _ => ?_
      have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
          feval_boolA (asmC G O P) G O P m env' c = .Ok true := by
        intro c hc
        exact leafTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH
          (envOk_letIn (x := rest) hEnv (Has.mset hmH ‹_› ‹_› ‹_›) hvk fun f _ => by
            cases env' with
            | Env tys bs' => simpa [fevalA, env_vars] using hr)
          hLE hCP hne hTF htv (hcs c hc) (u := .SetV Bv xs) (bsE := bsE)
          (fun A m => by simp [fevalA, env_bind, env_vars, lookup_var]) ht
      obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
        feval_boolA (asmC G O P) G O P m env' c = .Ok true) (conjsOf b) hconj
      refine ⟨N, fun m hm => ?_⟩
      by_cases hA : ∃ cs, b = .And cs
      · obtain ⟨cs, rfl⟩ := hA
        rw [fevalA]
        exact feval_andA_true fun c hc => hN c hc m hm
      · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _) m hm)
    | _ => exact (hvk : False).elim
  · cases h

/-- `typGuards` accepts guards that hold. -/
theorem typGuards_ok (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program) (hLE : LowerEval G O P R L C Cd CT) (hCP : C.Plain)
    (hne : ∀ c, sort_equality P c = none)
    (hTF : typFnsSimple R L.typFns = true → ∀ v, TrueAtV (asmC G O P) G O R.program P L.typFns L.nm
      (L.sig R).cmap C CT (env_types env') v)
    (hWA : ∀ g e, witTypedAsm R L g e = true → ∃ N : Int, ∀ m, N ≤ m →
      feval_boolA (asmC G O P) G O P m env' (.FunctionInvocation g [] [e]) = .Ok true) {r : TermSteps}
    (htv : ∀ y, trueVar R r L y = true → lookup_var (env_vars env') y = .Ok (.BoolV true))
    (hSW : SwAt G O P L (L.wkeys R) (fun z => (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z)) env') :
    TypGuardsOk G O P R.program (L.sig R) C Cd CT B0 env' (typGuards R r L) := by
  intro Γ x T g h vars hEnv v bsE hv ht
  rcases Bool.or_eq_true_iff.mp h with h | h
  swap
  · split at h
    · next y k hx =>
      exact swTyping_holds hO hTW hCF hop hTG hRH hBI hIH hLE hCP hne hTF htv hSW hx h hEnv hv ht
    · cases h
  rcases Bool.or_eq_true_iff.mp h with h | h
  swap
  · split at h
    · exact hWA _ _ h
    · cases h
  exact unfTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE hCP hne hTF htv (ps := []) (fun _ h => by cases h) 40 _ T none g h v bsE
    (fun A m => by simp only [fevalA, env_vars, hv]) ht (fun _ _ h => by cases h)

end Unfolded

/-- The bindings of distinct variables to values related to them give each its value. -/
theorem lookup_zipB {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → (as.map Prod.fst).Nodup → ∀ p ∈ as,
      ∃ w, P p w ∧ lookup_var (zipB (as.map Prod.fst) ws) p.1 = .Ok w
  | [], [], .nil, _, _, hp => by cases hp
  | q :: as, w :: ws, .cons h1 h2, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [zipB, List.map_cons, List.zip_cons_cons, List.map_cons] at *
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1, by simp [lookup_var]⟩
    · obtain ⟨u, hu, hl⟩ := lookup_zipB h2 hnd.2 p hp
      have hne : p.1 ≠ q.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
      refine ⟨u, hu, ?_⟩
      simp only [lookup_var]
      rw [dite_eq_right hne]
      exact hl

theorem forall₂_mem {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → ∀ p ∈ as, ∃ w, P p w
  | [], [], .nil, _, hp => by cases hp
  | _ :: _, w :: _, .cons h1 h2, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1⟩
    · exact forall₂_mem h2 p hp

/-- The graph answers the constant of a lambda of the link with the closure that applies the code
of the lambda's closure through its function `h`, in the environment of the values of the
variables that it captures, which the call takes as arguments. -/
theorem lam_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : L.lm.lookup c = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl]
  rfl

theorem tys_eq_of_zip : ∀ {l1 l2 : List Ty}, l1.length = l2.length →
    (l1.zip l2).all (fun p => Inox.Lowered.tyEq 100 p.1 p.2) = true → l1 = l2
  | [], [], _, _ => rfl
  | A :: l1, B :: l2, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [Inox.Lowered.tyEq_eq _ _ _ h.1, tys_eq_of_zip (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem fpCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id}
    {o : Inox.Lowered.FpFn} (hc : fpCheck R r L (g, o) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.app = false ∧ s.fail = false ∧
      s.params.map Prod.snd = o.params ∧ s.ret = o.ret) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ L.lm.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold fpCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hT⟩, hυ⟩, hmg⟩, hcs⟩, hlm⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, fun m hm => hmg m hm, hcs, hlm, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hn, ha⟩, hf⟩, hl⟩, hz⟩, hr⟩ := h
    exact ⟨s, hs, hn, ha, hf, tys_eq_of_zip hl hz, Inox.Lowered.tyEq_eq _ _ _ hr⟩
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that an operation on floating-point numbers is lowered to calls
of is the operation. -/
theorem fp_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {q : Id × Inox.Lowered.FpFn} (hf : L.fps.find? (·.1 == g) = some q)
    (hT : L.appTy R g = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ g)
    (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hl : L.lm.lookup g = none) :
    appGraph cd O R L C D g = some q.2.graph := by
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
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl, hf]
  rfl

/-- The context of the captured variables `as` has the types of the variables that an expression of
`lamClosedIn` names, where the environment has their values. -/
theorem ctxBound_captured {ps : List Param} {b : Expr} {Γ : List (Id × Ty)}
    {vs : List Binding} (hsc : lamClosedIn (Γ.map Prod.fst) ps b = true)
    (h : ∀ p ∈ Γ, ∃ a, lookup_var vs p.1 = .Ok a) : CtxBound Γ vs (.Lambda ps b) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_closedIn hsc hx)
  refine ⟨fun _ => h p hp, fun _ => ?_⟩
  clear h hsc hx
  induction Γ with
  | nil => cases hp
  | cons q Γ ih =>
    simp only [ibVarTy]
    split
    · rfl
    · next hne =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd rfl hne
      · exact ih hp

/-- The first of environments of values of the same classes, on both sides. -/
theorem envSame_self {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvSame O P Γ vs1 vs2) : EnvSame O P Γ vs1 vs1 :=
  fun x T hx => (h x T hx).imp (fun ⟨a, _, h1, _, h2⟩ => ⟨a, a, h1, h1, .trans h2 (.symm h2)⟩)
    fun h => ⟨h.1, h.1⟩

/-- The second of related environments has values of the variables of which the first has. -/
theorem envRel_bound {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel R Γ vs1 vs2) (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a) :
    ∀ p ∈ Γ, ∃ a, lookup_var vs2 p.1 = .Ok a := by
  intro p hp
  obtain ⟨T, hT⟩ : ∃ T, ibVarTy Γ p.1 = some T := by
    clear h hb
    induction Γ with
    | nil => cases hp
    | cons q Γ ih =>
      simp only [ibVarTy]
      split
      · exact ⟨_, rfl⟩
      · next hne => exact ih ((List.mem_cons.mp hp).resolve_left fun e => hne (e ▸ rfl))
  rcases h _ _ hT with ⟨_, a, _, h2, _⟩ | ⟨h1, _⟩
  · exact ⟨a, h2⟩
  · obtain ⟨a, ha⟩ := hb p hp
    rw [h1] at ha; cases ha

/-- What `LamWf` gives in environments whose values have the same codes, without the refinements of
the types of its context. -/
theorem envRel_erase {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)}
    {vs1 vs2 : List Binding} (h : EnvRel R Γ vs1 vs2) :
    EnvRel R (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) vs1 vs2 := fun x T hx => by
  rw [ibVarTy_erase, Option.map_eq_some_iff] at hx
  obtain ⟨T0, hx, rfl⟩ := hx
  rw [erase_erase]
  exact h x T0 hx

theorem ctxBound_erase {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} (h : CtxBound Γ vs e) :
    CtxBound (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) vs e := fun x hx => by
  rw [ibVarTy_erase, Option.isSome_map]; exact h x hx

/-- A value of a type-checked lambda with lets around it is a function value of its type, and it has
the code of the value that the lambda has in any environment of values of the same codes, where the
environment binds no type parameter or the lambda names none. -/
theorem lamWf_val {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {Γ : List (Id × Ty)} {e : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ e (.FunctionType Ts U)) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvSame O R.program Γ vs1 vs2)
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams e) {n : Int} {v : Value}
    (h : eval O R.program true n (.Env tys vs1) e = .Ok v) :
    (FunPlain O R (.FunctionType Ts U) v ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) v v)) ∧ ∃ m v', eval O R.program true m (.Env [] vs2) e = .Ok v' ∧
      linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U) v' := by
  obtain ⟨hc, gt, hgt, hT, hs, hp, hq⟩ := hw.ok (instsOf_ok hO hTW)
  have hbd := ctxBound_erase (ctxBound_captured hc hb)
  have H : ∃ GT σ, GTOk R.program GT ∧ InstAgree (instL gt) GT ∧ TyAgree σ tys ∧ tcE R.ctors R.sorts GT σ
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase (.FunctionType Ts U)) ∧
      Inox.Equivalent.EV (.ClosureV [] e (.Env tys vs1)) (.ClosureV [] e (.Env [] vs1)) := by
    rcases hty with rfl | hty
    · exact ⟨_, [], gtOk_of_instances_ok hgt, instAgree_refl _, tyAgree_nil, hT, Inox.Equivalent.eqv_refl _⟩
    · obtain ⟨GT, hGT, hA, hT1⟩ := tcE_noTyParams hO.toSoundRest (gtOk_of_instances_ok hgt) tyAgree_nil
        (tyAgree_tysOf tys) hty hT
      exact ⟨GT, _, hGT, hA, tyAgree_tysOf tys, hT1,
        Inox.TypeSubst.ev_tyfree_clo rfl hty tys [] vs1⟩
  obtain ⟨GT, σ, hGT, hA, hag, hT1, hev⟩ := H
  obtain ⟨ht, m, v', hv', he⟩ := (let_val (P := R.program) hO hTW hGT hag
    hT1 (tcE_mono hA _ _ _ hT) (KeepsAdmitted.lamsOk hO hGT (lamsPure_lambda (P := R.program) hp)) (evalSame_of_lamWf hO hTW hR hs) hev
    (fun _ h => h) hbd
    (ctxBound_erase (ctxBound_captured hc (envRel_bound hv hb))) (envRel_erase hv)).1 h
  rw [erase_erase] at ht he
  exact ⟨⟨⟨rfl, ht.tcv⟩, ht.per⟩, m, v', hv', he⟩

/-- `lamWf_val`, for the expression of a function of type parameters, evaluated where these have the
types of `Θ`, that is the type-checked one with these types in their place. -/
theorem lamWf_val_inst {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {Γ Θ : List (Id × Ty)} {e : Expr} {Ts : List Ty} {U : Ty}
    (he : ∀ a u, Θ.lookup a = some u → erase u = u)
    (hX : Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS Θ)) e = e)
    (hw : LamWf R Γ (Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e) (.FunctionType Ts U))
    {vs1 vs2 : List Binding} (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvSame O R.program Γ vs1 vs2)
    {tys : List TypeBinding} (hTy : TyOk O Θ (.Env tys vs1)) {n : Int} {v : Value}
    (h : eval O R.program true n (.Env tys vs1) e = .Ok v) :
    (FunPlain O R (.FunctionType Ts U) v ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) v v)) ∧ ∃ m v', eval O R.program true m (.Env [] vs2)
        (Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e) = .Ok v' ∧
      linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U) v' := by
  obtain ⟨hc, gt, hgt, hT, hs, hp, hq⟩ := hw.ok (instsOf_ok hO hTW)
  obtain ⟨ht, m, v', hv', hco⟩ := let_val_inst (P := R.program) hO hTW (gtOk_of_instances_ok hgt)
    (fun a u hu => by
      rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact hTy a u hu) he hX hT
    (KeepsAdmitted.lamsOk hO (gtOk_of_instances_ok hgt) hp) (evalSame_of_lamWf hO hTW hR hs)
    (ctxBound_erase (ctxBound_captured hc hb))
    (ctxBound_erase (ctxBound_captured hc (envRel_bound hv hb))) (envRel_erase hv) h
  rw [erase_erase] at ht hco
  exact ⟨⟨⟨rfl, ht.tcv⟩, ht.per⟩, m, v', hv', hco⟩

/-- The function value of a type-checked lambda with lets around it (`letsFn`) is of its type, and
has one code in environments of values of the same classes. -/
theorem lamWf_letsFn {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {Γ : List (Id × Ty)} {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U))
    (hw' : LamWf R Γ (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U))
    {vs1 vs2 : List Binding} (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvSame O R.program Γ vs1 vs2) :
    (FunPlain O R (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (letsFn O R.program ds ps b vs1)
        (letsFn O R.program ds ps b vs1))) ∧
      linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) =
        linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs2) := by
  obtain ⟨hc, gt, hgt, hT, hs, hp, hq⟩ := hw.ok (instsOf_ok hO hTW)
  obtain ⟨hc', gt', hgt', hT', hs', hp', hq'⟩ := hw'.ok (instsOf_ok hO hTW)
  obtain ⟨ht, he⟩ := letsFn_code (P := R.program) hO hTW (gtOk_of_instances_ok hgt)
    (gtOk_of_instances_ok hgt') hT hT' (KeepsAdmitted.lamsOk hO (gtOk_of_instances_ok hgt) hp)
    (KeepsAdmitted.lamsOk hO (gtOk_of_instances_ok hgt') hp') (evalSame_of_lamWf hO hTW hR hs)
    (evalSame_of_lamWf hO hTW hR hs') (ctxBound_erase (ctxBound_captured hc hb))
    (ctxBound_erase (ctxBound_captured hc' hb))
    (ctxBound_erase (ctxBound_captured hc (envRel_bound hv hb)))
    (ctxBound_erase (ctxBound_captured hc' (envRel_bound hv hb))) (envRel_erase hv)
  rw [erase_erase] at ht he
  exact ⟨⟨⟨rfl, ht.tcv⟩, ht.per⟩, he⟩

/-- `CodeTy` of a closure of a lambda of the link. -/
theorem codeTy_lam {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} {c h : Id} {ps : List Param} {b : Expr} {T : Ty} {w : Value}
    (hT : L.appTy R h = some T)
    (hv : FunPlain O R T w ∧ (ByResults.on → PerS O R.program (erase T) w w))
    (hl : (c, ps, b, h) ∈ L.lm ++ (L.lc ++ L.lf)) : CodeTy O R L h w := by
  obtain ⟨hv, hs⟩ := hv
  refine ⟨_, hT, hv, fun hc E => ?_, hs⟩
  rcases clTyped_spec hc with ⟨hP, T', hT', hTU⟩ | ⟨-, hc⟩
  · obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hv E
  · exact absurd rfl (hc _ hl)

/-- `CodeTy`, whatever the dispatcher `g` is: Inox gives `w` its type in every environment, unless the
function values of this type needn't terminate (`InputRead.loose`). -/
def CodeTyE (O : Oracle) (R : InputRead) (L : Link) : Vals where
  code g w := ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true)
  coll := Dist O R.program

theorem CodeTyE.codeTy {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] (g : Id) (w : Value) :
    CodeTyE O R L g w → CodeTy O R L g w :=
  fun ⟨_, hT, h1, h2⟩ => codeTy_of_typed hT h1 h2

/-- `Has` is monotone in the predicate of the function values. -/
theorem has_cd_mono
    {Tk : Id → List Ty → Option (Id × List LK)}
    {Cd1 Cd2 : Vals}
    (h : ∀ g w, Cd1 g w → Cd2 g w) (hd : ∀ v, Cd1.data v → Cd2.data v)
    (hc : ∀ xs, Cd1.coll xs → Cd2.coll xs) :
    ∀ {k v}, Inox.Lowered.Has Tk Cd1 k v → Inox.Lowered.Has Tk Cd2 k v :=
  has_vals_mono h hd hc

/-- The function values of `CodeTy` are of the type of the dispatcher. -/
theorem codeTy_tcv {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : TCV O R.program (erase (L.dTy R g)) w := by
  obtain ⟨T, hT, hp, -⟩ := h
  simpa only [Link.dTy, hT, Option.getD_some] using hp.2

/-- The classes speak of the function values of `CodeTy`. -/
theorem codeTy_val {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : CVal O R.program (erase (L.dTy R g)) w := by
  obtain ⟨T, hT, hp, -, hs⟩ := h
  have h : CVal O R.program (erase T) w := ⟨hp.2, hs⟩
  simpa only [Link.dTy, hT, Option.getD_some] using h

end Inox.Joined
