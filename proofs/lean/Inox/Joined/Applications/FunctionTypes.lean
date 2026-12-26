/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Unfolded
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

/-- The function values of `CodeTy` are closures. -/
theorem codeTy_clo {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : ∃ ps b e, w = .ClosureV ps b e :=
  funPlain_closure h.choose_spec.2.1

/-- The kind of the types of `keptTy`. -/
theorem valK_kept {τ : List (Id × Id)} {ds : Insts} {T : Ty} (h : keptTy T = true) :
    valK τ ds T = primK T := by
  cases T with
  | BVType s w => cases s <;> simp_all [keptTy, valK, primK]
  | _ => first | rfl | simp [keptTy] at h

/-- The type that `Link.laTy` gives a variable that `Link.capG` doesn't read as a function value is
the integers, or one of `Link.argN`. -/
theorem laTy_argN {R : InputRead} {L : Link} {c x : Id} {T : Ty} (hg : L.capG R c x = none)
    (hT : L.laTy R c x = some T) : T = L.ltTy c x ∧ (T = .IntegerType ∨
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
        L.argN R T = true) := by
  simp only [Link.laTy, hg] at hT
  cases hl : L.lt.lookup (c, x) with
  | none =>
    simp only [hl, Option.some.injEq] at hT
    subst hT
    exact ⟨by simp [Link.ltTy, hl], .inl rfl⟩
  | some T' =>
    simp only [hl] at hT
    split at hT
    · next hc =>
      cases hT
      exact ⟨by simp [Link.ltTy, hl], .inr (by simpa only [Link.capTy, Bool.and_eq_true] using hc)⟩
    · cases hT

/-- The kind of a field of an instance that is none of `Link.rich` is that of its type, that of any
value, or that of the codes of a dispatcher. -/
theorem fieldKind_cases (L : Link) (R : InputRead) {i : Id} (hi : L.rich i = false) (f : Id) (T : Ty) :
    (L.fieldKind R i (.Param f T) = fieldKindOfTy L.nm T ∧ L.notRich T) ∨
      L.fieldKind R i (.Param f T) = .any ∨ ∃ g, L.fieldKind R i (.Param f T) = .code g := by
  have h0 : L.fieldKind0 R i (.Param f T) = fieldKindOfTy L.nm T ∨
      ∃ g, L.fieldKind0 R i (.Param f T) = .code g := by
    simp only [Link.fieldKind0]
    split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  simp only [Link.fieldKind, hi, Bool.false_eq_true, ite_false]
  rcases h0 with h | ⟨g, h⟩ <;> rw [h]
  · cases hk : fieldKindOfTy L.nm T
    case data j =>
      cases hj : L.rich j
      · exact .inl ⟨by simp [hj], fun j' h' => by rw [hk] at h'; cases h'; exact hj⟩
      · exact .inr (.inl (by simp [hj]))
    all_goals exact .inl ⟨rfl, fun j' h' => by rw [hk] at h'; cases h'⟩
  · exact .inr (.inr ⟨g, rfl⟩)

/-- The fields of the constructors of `anyCtors` of the link are of kinds in that of any value. -/
theorem anyFields_link (L : Link) (R : InputRead) : Inox.TypedTerms.AnyFields (L.sig R).cmap := by
  intro c θ c' s ks hc hF hk
  obtain ⟨fs, hl, hnm, -, rfl⟩ := link_kinds_inv hk
  have hκ : L.κ.lookup (c, s) = some c' := by
    simp only [Link.sig] at hc
    rwa [ctorAt_eq hl, hnm] at hc
  have hF : L.fieldsAllOf R (Inox.Lowered.Sub · .any) (· == c') = true := hF
  unfold Link.fieldsAllOf at hF
  have h := List.all_eq_true.mp hF _ (mem_of_lookupB hκ)
  dsimp only at h
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, hl] at h
  clear hk hl hF
  revert h
  induction L.instFields R s fs with
  | nil => exact fun _ => rfl
  | cons p fs ih =>
    intro h
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, SubAny, h.1, ih h.2, Bool.and_self]

/-- Values of the kinds of `eqKindT` that are lowered to the same value are equal. -/
theorem capInj_link {R : InputRead} {L : Link} {Ps P : Program} (hC : Ctors Ps P (L.sig R)) :
    Inox.Lowered.CapInj (L.sig R) := by
  refine ⟨hC.ctorInj, fun c s tps ks hc hs => ?_, hC.targs⟩
  have e : (L.sig R).injSorts = (L.injList R).contains := rfl
  rw [e] at hs ⊢
  unfold Link.injList at hs ⊢
  split at hs
  · cases hs
  · next hq =>
    rw [ite_eq_right hq]
    exact kinds_all hc hs (keptList_spec (chk := eqKind) hs).2

/-- The decoded values of the variables that a lambda of the link captures, with the values of
the variables: values of one class, as one value of the query, or one code, stands for both. -/
theorem lamArgs_dec {R : InputRead} [KeepsAdmitted O R.program] (hO : O.Sound) {L : Link} [PerLink O R L] {c : Id}
    {vars : List Binding}
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hcl : L.CloSorts R (L.cloSorts R)) :
    ∀ {as : List (Id × Id)} {ws : List Value}, (∀ p ∈ as, LaW R L c p) →
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧
        Inox.Lowered.LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c
          p.1 w v) as ws →
      List.Forall₂ (fun p d => ∃ u, lookup_var vars p.1 = .Ok u ∧
          (L.capG R c p.1 = none ∧ (∃ T, L.laTy R c p.1 = some T ∧ CVal O R.program (erase T) u ∧
              CSame O R.program (erase T) u d) ∨
            ∃ g, L.capG R c p.1 = some g ∧ CodeTy O R L g u ∧ ∃ j,
              TypedCodeOf O R.program cd (L.dTy R g) u j ∧
                TypedCodeOf O R.program cd (L.dTy R g) d j))
        as (decArgs (L.decs O cd R c as) ws)
  | [], [], _, .nil => by simp [decArgs, Link.decs]
  | p :: as, v :: ws, hw, .cons ⟨w, hlw, hH, hvk⟩ hr => by
    refine .cons ⟨w, hlw, ?_⟩
      (lamArgs_dec hO hC hK hcl (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hr)
    have hp := hw p List.mem_cons_self
    cases hs : L.capG R c p.1 with
    | none =>
      obtain ⟨T, hT⟩ : ∃ T, L.laTy R c p.1 = some T := by
        rcases hp with ⟨-, h⟩ | ⟨g, _, _, hg, -⟩
        · exact Option.isSome_iff_exists.mp h
        · rw [hs] at hg; cases hg
      obtain ⟨rfl, hTN⟩ := laTy_argN hs hT
      have hk : (L.sig R).lamKind c p.1 =
          tdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) := by
        simp only [Link.sig, hs]
      rw [hk] at hH hvk
      have hex : ∃ u v', Has (L.sig R).cmap.kinds (CodeTy O R L)
          (tdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1))) u ∧
          VK (L.sig R).cmap (codesT O R.program cd)
            (tdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)))
            u v' (linkCT O cd R L) ∧ canonD v' = canonD v := ⟨w, v, hH, hvk, rfl⟩
      obtain ⟨v', hd⟩ := hex.choose_spec
      refine .inl ⟨rfl, _, hT, ?_⟩
      simp only [Link.dec, hs, decodeK, dite_eq_left hex]
      generalize hex.choose = d at hd
      -- a tuple that Logos passes as a construction of its components is read as the tuple
      obtain ⟨hd1, hd2, hd3⟩ := hd
      have hd : Has (L.sig R).cmap.kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) d ∧
          VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1))
            d (untdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v') (linkCT O cd R L) ∧
          canonD (untdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v') =
            canonD (untdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v) :=
        ⟨has_tdK.mp hd1, vk_tdK hd2, canon_untdK hvk hd2 hd3⟩
      replace hH := has_tdK.mp hH
      replace hvk := vk_tdK hvk
      clear hd1 hd2 hd3 hex
      generalize untdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v' = v' at hd
      generalize untdK (L.ltd.lookup p.1) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) v = v at hd hvk
      rcases hTN with hI | ⟨hS, hN⟩
      · rw [hI] at hH hvk hd ⊢
        cases hH with | int i =>
        obtain ⟨hHd, hvd, hce⟩ := hd
        cases hHd with | int i' =>
        cases vk_primLike_eq rfl hvk
        cases vk_primLike_eq rfl hvd
        simp only [canonD, Value.IntV.injEq] at hce
        subst hce
        have ht : ∀ i, CVal O R.program .IntegerType (.IntV i) := fun _ =>
          val_fo (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base rfl)
        exact ⟨ht _, .step (cstep_self (ht _).selfT)⟩
      · have hp := fun on => PerLink.cap (O := O) on _ _ _ hT
        have h1 := argN_val hS hcl hN hp hH
        exact ⟨h1, argN_csame hO hK hC hS hN ⟨(argN_of_has hS hcl hN hH).1, h1⟩
          ⟨(argN_of_has hS hcl hN hd.1).1, argN_val hS hcl hN hp hd.1⟩ hvk hd.2.1 hd.2.2.symm⟩
    | some g =>
      -- the code of a function value, in either reading
      have hcode : CodeTy O R L g w ∧ ∃ j B,
          codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          L.dec O cd R c p.1 v = decodeT O R.program cd (L.dTy R g) j := by
        cases hn : L.fnT.lookup g with
        | none =>
          have hk : (L.sig R).lamKind c p.1 = .code g := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | code hcd =>
          obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
          obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := Inox.Lowered.vk_code_clo hvk
          cases h
          exact ⟨hcd, j, B, hj, hb, by simp only [Link.dec, hs]⟩
        | some n =>
          have hk : (L.sig R).lamKind c p.1 = .fn g n := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | fn hcd =>
          obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
          simp only [VK] at hvk
          obtain ⟨j, qs, hvr, rfl, -, -⟩ := hvk
          cases hvr with
          | mk hj hb => exact ⟨hcd, j, _, hj, hb, by simp only [Link.dec, hs, mkClo]⟩
      obtain ⟨hcd, j, B, hj, hb, hd⟩ := hcode
      have hu : TypedCodeOf O R.program cd (L.dTy R g) w j := ⟨codeOf_codesAt hj hb, codeTy_val hcd⟩
      exact .inr ⟨g, rfl, hcd, j, hu, by beta_reduce; rw [hd]; exact decodeT_spec hu⟩

/-- The graph of a constant of a lambda that the query names by its code, or lifts, with the lets
around it. -/
theorem lf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c)
    (hlm : L.lm.lookup c = none) (hfp : ∀ q ∈ L.fps, q.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (.IntV (cd (L.dTy R h) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws))))) := by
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
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hlm,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hl]
  rfl

/-- The graph of a constant of a lambda without lets around it. -/
theorem lc_graph {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c)
    (hlm : L.lm.lookup c = none) (hfp : ∀ q ∈ L.fps, q.1 ≠ c)
    (hld : L.ld.lookup c = none) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (.IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) := by
  rw [lf_graph hl hT hυ hm hcs hlm hfp, hld]
  simp only [Option.getD_none, letsFn_nil hO]
  rfl

/-- The parameters of the function of Logos that stands for an operation on floating-point
numbers are bit-vectors. -/
theorem fpFn_params_bv (o : Inox.Lowered.FpFn) :
    ∀ T ∈ o.params, (∃ w, T = .BVType false w) ∨ T = .RealType := by
  intro T hT
  cases o <;> simp only [Inox.Lowered.FpFn.params, List.mem_cons,     List.not_mem_nil, or_false] at hT <;>
    first
      | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩
      | (rcases hT with rfl | hT
         · exact .inl ⟨_, rfl⟩
         · first | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩ | exact .inr hT)

/-- The results of an operation on floating-point numbers are of the type of the result of the
function of Logos that stands for it. -/
theorem fpFn_ret_ty {D : List Data} {o : Inox.Lowered.FpFn} {vs : List Value} {v : Value}
    (hv : o.graph vs = .Ok v) : HasV D v o.ret := by
  have hb : ∀ {e s x : Int}, Inox.Lowered.fpBits e s x = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro e s x h
    unfold Inox.Lowered.fpBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  have hc : ∀ {m : RoundingMode} {e s : Int} {w : Value}, Inox.Lowered.fpCastBits m e s w = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro m e s w h
    unfold Inox.Lowered.fpCastBits at h
    split at h
    · exact hb h
    · cases h
    · cases h
  have hr : ∀ {e s x : Int}, Inox.Lowered.fpToReal e s x = .Ok v → HasV D v .RealType := by
    intro e s x h
    unfold Inox.Lowered.fpToReal at h
    split at h
    · cases h
    · split at h
      rename_i n d heq
      have hd := Inox.Lowered.FpRange.fp_rat_den_pos (e := e) (s := s) (x := x)
      rw [heq] at hd
      simp only [Inox.Lowered.FpRange.ratDen] at hd
      rw [real_eq (by omega)] at h
      cases h
      exact hasV_real_of _
  have hw : ∀ {w x : Int}, Inox.Lowered.bvBits w x = .Ok v → HasV D v (.BVType false w) := by
    intro w x h
    unfold Inox.Lowered.bvBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  unfold Inox.Lowered.FpFn.graph at hv
  split at hv
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fpCmp_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fp_class_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  all_goals first
    | exact hb hv
    | exact hr hv
    | cases hv
    | (split at hv
       · first | exact hb hv | exact hc hv | exact hw hv
       · cases hv)

/-- Values of bit-vector types with the same SMT values are the same. -/
theorem bv_args_eq {D : List Data} {vs vs' : List Value} {Ts : List Ty}
    (hT : ∀ T ∈ Ts, (∃ w, T = .BVType false w) ∨ T = .RealType) (h1 : List.Forall₂ (HasV D) vs Ts)
    (h2 : List.Forall₂ (HasV D) vs' Ts) (h : vs.map (trV D) = vs'.map (trV D)) : vs = vs' := by
  induction h1 generalizing vs' with
  | nil => cases h2; rfl
  | @cons v T vs Ts hv _ ih =>
    cases h2 with
    | @cons v' _ vs' _ hv' r2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hvv : v = v' := by
        rcases hT T (by simp) with ⟨w, rfl⟩ | rfl
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv');
            simp_all [trV]
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv')
          obtain ⟨q, rfl, rfl⟩ := hv
          obtain ⟨q', rfl, rfl⟩ := hv'
          have h1 := h.1
          simp only [trV, ratOf_num_den] at h1
          injection h1 with h1
          have : q = q' := by simpa [SmtEval.native_rat_to_real] using h1
          subst this; rfl
      rw [hvv, ih (fun T' hT' => hT T' (by simp [hT'])) r2 h.2]

theorem instFields_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.instFields { R with interps := is } = L.instFields R := rfl

theorem fieldKind_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.fieldKind { R with interps := is } = L.fieldKind R := rfl

/-- The function of no parameters of the code of the interpretation of an uninterpreted
function gives the code. -/
theorem unint_graphAt {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id}
    (hm : (f, c) ∈ L.υ) :
    appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some fun _ =>
      .Ok (.IntV (cd (interpTy R (L.fn f) ((L.θs.lookup f).getD []))
        (interpAt R (L.fn f) ((L.θs.lookup f).getD [])))) := by
  have hU := unintsCheck_spec hυ
  obtain ⟨-, -, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
  have hT : L.appTy R c = none := appTy_none hψc hψrc (wa_not_unint hwa hm)
  obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c) = some q := by
    rcases h' : L.υ.find? (·.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, c) := by
    have hqm := List.mem_of_find?_eq_some hq
    have hqe : q.2 = c := by simpa using List.find?_some hq
    exact eq_of_nodup_map hU.1 hqm hm hqe
  subst hq1
  simp only [appGraph, hT, hq]

/-- The datatypes of the link that are lowered at their own kinds have fields of first-order kinds. -/
theorem dataFo_link (L : Link) (R : InputRead) : DataFo L.τ (L.ds R) (L.sig R).kinds := by
  refine ⟨(L.sig R).eqSorts, fun s Us e he => ?_, (link_elKinds L R).fo⟩
  simp only [ekOf] at he
  split at he
  · next hr => cases he; exact (richAt_spec hr).2.2.2
  · split at he <;> cases he
    next hs => exact (elemData_spec (Bool.and_eq_true_iff.mp hs).2).2.1

/-- The values of the datatypes of the elements of sets of the link are of their kinds. -/
theorem elemData_has {O : Oracle} {R : InputRead} {L : Link} {s : Id} (hs : L.ds R s = true)
    {x : Value} (hx : OfTy R.ctors R.sorts (.ADTType s []) x) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) x := by
  obtain ⟨⟨hdk, hsrt, hnm, hinst⟩, -, -⟩ := elemData_spec hs
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  have h := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK (fun _ _ _ _ _ _ => trivial) hx
    (by simpa [PlainFieldE, Link.ins, erase_all, hnm, hsrt, hinst] using hsS)
  simpa [fieldKindOfTy, Link.ins, erase_all, hnm] using h

/-- The kinds that are plain and none of a datatype are of `LK.plainIn`. -/
theorem plainIn_of_plain {P : Id → Bool} {k : LK} (h : k.plain = true) (hd : ∀ s, k ≠ .data s) :
    k.plainIn P = true := by
  cases k <;> first | exact h | exact absurd rfl (hd _)

/-- The fields of the constructors of the instances that are none of `Link.rich` are of the kinds of
`LK.plain`, and those of datatypes are of such instances. -/
theorem sig_plain (L : Link) (R : InputRead) :
    ∀ c s tps ks, (L.sig R).cmap.kinds c tps = some (s, ks) → (!L.rich s) = true →
      ks.all (LK.plainIn fun s => !L.rich s) = true := by
  intro c s tps ks hc hs
  obtain ⟨fs, -, -, -, rfl⟩ := link_kinds_inv hc
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  rintro ⟨f, T⟩ -
  rcases fieldKind_cases L R (by simpa using hs) f T with ⟨h, hT⟩ | h | ⟨g, h⟩ <;> rw [h]
  · by_cases hd : ∃ j, fieldKindOfTy L.nm T = .data j
    · obtain ⟨j, hj⟩ := hd
      rw [hj]
      show (!L.rich j) = true
      rw [hT j hj]; rfl
    · exact plainIn_of_plain (fieldKindOfTy_plain _ T) fun j hj => hd ⟨j, hj⟩
  · rfl
  · rfl

/-- A variable of a type whose values are lowered as those of a field is none of a kind of `smKind`. -/
theorem smKind_field {R : InputRead} {L : Link} {D : List Data}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) {T T' : Ty}
    (h : fieldTyOk L.μ T T' = true) : smKind L.τ (L.ds R) T = none := by
  cases T with
  | ADTType s Us =>
    have hr : (L.ds R).rich s Us = false := by
      by_contra hr
      have h1 := (richAt_spec (Bool.eq_true_of_not_eq_false hr)).2.1
      rw [richIn_field hdm h] at h1; cases h1
    simp [smKind, hr]
  | _ => first | rfl | simp [fieldTyOk] at h

/-- The instances of `dataKind` are none of `Link.rich`. -/
theorem dataKind_notRich {L : Link} {R : InputRead} {i : Id} (h : L.dataKind R i = true) :
    (!L.rich i) = true := by
  simp only [Link.dataKind, Bool.and_eq_true, List.contains_iff_mem] at h
  have h1 : L.rich i = false := plainSort_rich (List.all_eq_true.mp h.1.2 i h.1.1)
  rw [h1]; rfl

/-- The instances of `fnSort` are none of `Link.rich`. -/
theorem fnSort_notRich {L : Link} {R : InputRead} {i : Id} (h : L.fnSort R i = true) :
    (!L.rich i) = true := by
  have h := List.all_eq_true.mp (fnSorts_ok L R) i (by simpa [Link.fnSort] using h)
  unfold Link.fnSortOk at h
  have h := (Bool.and_eq_true_iff.mp h).1
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  · cases h

theorem dsorts_notRich {L : Link} {R : InputRead} {s : Id} {tps : List Ty}
    (h : (L.sig R).dsorts s (erase_all tps) = true) :
    (!L.rich ((L.sig R).instOf s (erase_all tps))) = true := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  unfold Link.dataArg at hi
  simp only [erase_all_erase_all] at hi
  split at hi <;> cases hi
  next hc => exact dataKind_notRich (Bool.and_eq_true_iff.mp hc).1

theorem witDK_notRich {L : Link} {R : InputRead} {i s : Id} {tps : List Ty}
    (h : L.witDK R s tps = some i) : (!L.rich i) = true := by
  unfold Link.witDK at h
  simp only at h
  split at h <;> cases h
  next hc =>
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨-, hd | ⟨⟨hfn, -⟩, -⟩⟩
  · exact dataKind_notRich hd
  · exact fnSort_notRich hfn

/-- The witnesses of the sorts of `witInst` are lowered at the kinds of these, and not along their
types. -/
theorem witInst_ek {L : Link} {R : InputRead} {i s : Id} {tps : List Ty} {e : Expr}
    (h : witInst (L.sig R) (exDK (L.witDK R) e) s tps = some i) (hcl : closedTys tps = true) :
    (L.wits R).ek (.ADTType s tps) = none := by
  refine wits_ek_notRich hcl ?_
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · simp only [dataWitI] at h
    split at h
    · next hd =>
      simp only [dataWit, Bool.and_eq_true] at hd
      have := dsorts_notRich hd.1
      simpa [Link.sig, erase_all_erase_all] using this
    · cases h
  · unfold exDK at h
    split at h
    · cases h
    · have hn := witDK_notRich h
      unfold Link.witDK at h
      simp only at h
      split at h <;> cases h
      exact hn

/-- The sets and maps that `kA_onto` makes of the values of a model are distinct for the semantics of
the input: what their elements are lowered to contains no functions, and the semantics of the query,
which finds these distinct, and that of the input compare those by their normal forms. -/
theorem collOfHas_codeTy {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {CT : DCodes}
    {P : Program} (hO : O.Sound) (hnq : L.quots = none) (hrp : C.Plain) (hne : ∀ c, sort_equality P c = none)
    (hP : (L.sig R).cmap.KeysInfIn P)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d) :
    CollOfHas O P (L.sig R).cmap C CT (CodeTy O R L) (L.sig R).clSorts := by
  have hCd : ∀ g v, CodeTy O R L g v → contains_function v = true := fun g v h => by
    obtain ⟨_, _, _, rfl⟩ := codeTy_clo h; rfl
  have hE := (link_clKinds L R).nf
  refine ⟨fun k ys ws xs hk h hd hs => dist_sublist hO hs ?_, fun k xs hk hh hf hp =>
    dist_of_canonD hO hE.fv (link_noOwnEq L R hnq) hCd (nfK_fvK hk) hh hf hp⟩
  exact Own.dist_of_low hO hK hE (link_noOwnEq L R hnq) hne hP hCd hk
    (h.imp fun _ _ r => ⟨r.1, (vk_own hrp).mp r.2⟩) hd

/-- The values of the datatypes of the link are of their kinds, and lowered to values that these
kinds relate them to. -/
theorem dataHas_link {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {CT : DCodes}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) :
    DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) CT R.ctors R.sorts
      L.τ L.τs L.μ (L.ds R) :=
  dataHas_of (K := (L.sig R).cmap) hdm (P := fun s => !L.rich s) (codesT_code _) codesT_plain (sig_plain L R)
    (fun _ _ h => codeTy_clo h)
    (fun _ hs => (elemData_spec hs).2.2) (fun _ hs => dataKind_notRich (elemData_spec hs).1.1)
    (fun _ hs _ hx => has_coll_true (elemData_has hs hx)) (fun _ hs _ hx => elemData_noClo hs hx)
    fun _ _ hs => ⟨fun _ hx => rich_has (Cd := { CodeTy O R L with coll := fun _ => True }) hs
      (fun _ _ _ _ _ _ => trivial) (fun _ x _ => by unfold Vals.CollOf; split <;> trivial) hx,
      fun _ hy => rich_vk hK codesT_plain hs hy⟩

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

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Vals} {i s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R i = true)
    (hi : L.instIs R i s Us = true) (hCd : HasData R.ctors R.sorts Cd)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  have h := has_data_of_ofTy (Cd := Cd) (List.all_eq_true.mpr hS) hK hCd hv
    (by simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  simpa [fieldKindOfTy, Link.ins, hnm] using h

/-- A value of an instance of `dataKind` has no function values in it. -/
theorem dataKind_noClo {L : Link} {R : InputRead} {Cd : Vals} {i : Id} {v : Value}
    (hdk : L.dataKind R i = true) (h : Has (L.sig R).kinds Cd (.data i) v) :
    contains_function v = false := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (dataSorts_kinds_noClo hS) h (.data hsS)

/-- A value of a sort of `fnSort` that Inox types, at type arguments that mention no variable, is of the
kind of its sort, and lowered at its type to a value that respects the codes of the link. -/
theorem fnSort_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {Us : List Ty}
    {vars : List Binding} {v : Value} {n : Nat}
    (hfn : L.fnSort R i = true) (hi : L.instIs R i s Us = true)
    (hcl : ∀ U ∈ Us, closedIn n [] U = true) (hUs : R.total = true → R.looseArgs = false → erase_all Us = Us)
    (ht : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v ∧ ∀ (cd : Ty → Value → Int) (CT : DCodes),
      L.Takes R cd CT → ∀ T : Ty, erase T = erase (.ADTType s Us) → DF (L.sig R).cmap CT (.data i) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
  have h := has_fnSorts (Cd := CodeTyE O R L) (fnSort_dataSorts hfn) (fnFam_ok L R i)
    (fun hs ha hk hty => fnSort_disp hψ hs ha hk hty)
    (fnStep_typed (Cd := CodeTyE O R L) hO hTW (fnSort_dataSorts hfn) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ h1 h2 h3 => ⟨_, h1, h2, h3⟩) _
    (Nat.lt_succ_self _) (T := .ADTType s Us) (fnFam_self hfn) rfl hi
    ⟨closedAt_of (n := n + 1) (by simpa only [closedIn, List.all_eq_true] using hcl),
      fun h ha => by rw [erase_adt, hUs h ha], _, ht⟩
  exact h

/-- What the results of function values whose applications call a function of Logos satisfy at their
type `U`, and their components at theirs: they are of the type, and Inox types them, or the functions
of Logos that apply the function values inside of them whose function values Inox types are of types
of `typedPart`, where functions are partial. -/
def ResTy (O : Oracle) (R : InputRead) (L : Link) (U : Ty) (v : Value) : Prop :=
  CVal O R.program (erase U) v ∧
    ((∀ E, O.has_type R.program (.Env [] E) v (erase U) = true) ∨
      ∀ g ∈ L.compGs R U, L.clTyped R g = true →
        R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedPart R.ctors R.sorts (erase T) = true)

/-- The functions that apply the function values inside of a component of a tuple. -/
theorem compGs_tuple {L : Link} {R : InputRead} {Ts : List Ty} {T : Ty} {g : Id} (hT : T ∈ Ts)
    (h : g ∈ L.compGs R T) : g ∈ L.compGs R (.TupleType Ts) := by
  simp only [Link.compGs, List.mem_append, tyGs, collFn, kindGs] at h ⊢
  refine h.imp (tysGs_mem hT) fun h => ?_
  split at h
  · next hc => simp only [collFns_mem hT hc, ↓reduceIte]; exact kindsGs_mem hT h
  · cases h

theorem resTys_of {O : Oracle} {R : InputRead} {L : Link} : ∀ {Ts : List Ty} {vs : List Value},
    CVals O R.program (erase_all Ts) vs →
      ((∀ E, List.Forall₂ (fun v t => O.has_type R.program (.Env [] E) v t = true) vs (erase_all Ts)) ∨
        ∀ T ∈ Ts, ∀ g ∈ L.compGs R T, L.clTyped R g = true →
          R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedPart R.ctors R.sorts (erase T) = true) →
      List.Forall₂ (fun v T => ResTy O R L T v) vs Ts
  | [], _, h, _ => by simp only [erase_all] at h; cases h.1; exact .nil
  | T :: Ts, [], h, _ => by simp only [erase_all] at h; cases h.1
  | T :: Ts, _ :: _, h, h2 => by
    simp only [erase_all] at h h2
    obtain ⟨h, hs⟩ := vals_cons h
    refine .cons ⟨h, h2.imp (fun h E => ?_) fun h => h T (.head _)⟩
      (resTys_of hs (h2.imp (fun h E => ?_) fun h T hT => h T (.tail _ hT)))
    · cases h E with | cons h _ => exact h
    · cases h E with | cons _ h => exact h

/-- A function value of `ResTy` is one of the function of Logos that applies it. -/
theorem codeTy_of_resTy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} {g : Id} {T U : Ty} {v : Value} (hT : L.appTy R g = some T) (ha : isArrow T = true)
    (he : erase T = erase U) (h : CVal O R.program (erase U) v)
    (h2 : (∀ E, O.has_type R.program (.Env [] E) v (erase U) = true) ∨ (L.clTyped R g = true →
      R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedPart R.ctors R.sorts (erase T) = true)) :
    CodeTy O R L g v := by
  have hp : FunPlain O R T v := ⟨ha, he ▸ h.1⟩
  refine ⟨T, hT, hp, fun hc => ?_, he ▸ h.2⟩
  rcases h2 with h2 | h2
  · rw [he]; exact h2
  · obtain ⟨hR, T', hT', ht⟩ := h2 hc
    obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hR ht hp

theorem isArrow_of_fnFieldOk {R : InputRead} {σ : List (Id × Ty)} {T : Ty}
    (h : fnFieldOk R σ T = true) : isArrow (fnFieldTy (arrowAt σ T)) = true := by
  simp only [fnFieldOk, Bool.and_eq_true] at h
  revert h
  cases fnFieldTy (arrowAt σ T) <;> simp [isArrow]

/-- The results of function values are as `resOk_vk` asks. -/
theorem resTyped_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) :
    ResTyped cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors
      R.sorts (L.cg R) (L.resData R) (ResTy O R L) where
  tup := fun {Ts vs} ⟨h1, h2⟩ => by
    simp only [erase] at h1 h2
    obtain ⟨xs, hx, h1⟩ := val_tuple h1
    cases hx
    refine resTys_of h1 (h2.imp (fun h E => ?_) fun h T hT g hg => h g (compGs_tuple hT hg))
    obtain ⟨xs, hx, h⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp (h E)
    cases hx
    exact h
  ref := fun ⟨h1, h2⟩ => by
    rw [erase_refinement] at h1 h2
    exact ⟨h1, h2⟩
  fn := fun {T g ps b e} ha hg ⟨h1, h2⟩ => by
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    refine ⟨codeTy_of_resTy hO hTW hT' rfl he h1 (h2.imp id fun h => h g ?_),
      codesAt_cd (linkCT_takes (O := O)) (by simp only [Link.dTy, hT', Option.getD_some]; exact he.symm) _⟩
    cases T <;> simp only [isArrow, Bool.false_eq_true] at ha <;> simp [Link.compGs, tyGs, hg]
  coll := fun ⟨h1, _⟩ => hasColls_of_tcv h1.1
  dat := fun {s Us i v} hc hv ⟨h1, h2⟩ => by
    have hCd : ∀ g v, CodeTy O R L g v → ∃ ps b e, v = .ClosureV ps b e := fun _ _ h => codeTy_clo h
    obtain ⟨hi, hdk | ⟨hfn, hcl⟩⟩ := resData_spec hc
    · have hh := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv
      exact ⟨hh, fun hr => vk_of_vr_df codesT_plain (sig_plain L R) hCd (dataKind_notRich hdk) hr hh (.noClo (dataKind_noClo hdk hh))⟩
    · have ⟨hh, hdf⟩ : Has (L.sig R).kinds (CodeTy O R L) (.data i) v ∧
          DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
            (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v) := by
        rcases h2 with h2 | h2
        · rw [erase_adt] at h2
          obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
          have h := fnSort_of_has_type hO hTW hψ hfn (Us := erase_all Us)
            (by unfold Link.instIs; rw [erase_all_erase_all, hnm, hsrt, ← htp]; simp [Inox.Lowered.tysEqB_refl])
            (List.all_eq_true.mp hcl) (fun _ _ => erase_all_erase_all _) (h2 [])
          exact ⟨has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) h.1, h.2 cd _ linkCT_takes _ (by simp only [erase_adt, erase_all_erase_all])⟩
        · have h := has_fnSorts (Cd := CodeTy O R L) (fnSort_dataSorts hfn) (fnFam_ok L R i)
            (fun hs ha hk hty => fnSort_disp hψ hs ha hk hty)
            (fnStep_val (fnSort_dataSorts hfn) (fun j hj g hg σ T0 w hok hT hw =>
              codeTy_of_resTy hO hTW hT (isArrow_of_fnFieldOk hok) rfl hw (.inr (h2 g (by
                obtain ⟨hnm, -, -⟩ := instIs_spec hi
                refine List.mem_append_left _ ?_
                simp only [tyGs, Link.fieldGs, hnm, hfn, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, List.mem_flatMap]
                exact ⟨j, hj, hg⟩)))) (fun _ _ _ _ _ _ => trivial)) _
            (Nat.lt_succ_self _) (T := .ADTType s Us) (fnFam_self hfn) rfl hi ⟨h1, _, rfl, hv⟩
          exact ⟨h.1, h.2 cd _ linkCT_takes _ rfl⟩
      exact ⟨hh, fun hr => vk_of_vr_df codesT_plain (sig_plain L R) hCd (fnSort_notRich hfn) hr hh hdf⟩

/-- The function values of a type with a graph are related to their codes by the kind of the graph. -/
theorem cgFn_vk {O : Oracle} {R : InputRead} {L : Link} (F : Ty) (g : Id)
    (ps : List Param) (b : Expr) (e : Env) (h : L.cgFn R (erase F) = some g) :
    VK (L.sig R).cmap (codesT O R.program cd) (.code g) (.ClosureV ps b e)
      (.IntV (cd F (.ClosureV ps b e))) (linkCT O cd R L) := by
  obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (cd := cd) (R := R) (L := L) (h := g)
    (T := F) (cgFn_dTy h) (.ClosureV ps b e)
  exact vk_code_of hB0 hb0

/-- The values of the types that `Link.fnK` gives a kind are of the kind, where Inox types them, or the
functions of Logos that apply the function values inside of them whose function values Inox types are
of types of `typedPart`, where functions are partial. -/
theorem fnK_code {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {k : LK} (h : L.fnK R T = some k) {x : Value} (hx : OfTy R.ctors R.sorts T x)
    (ht : CVal O R.program (erase T) x)
    (h2 : TyAt O R T x ∨ ∀ g ∈ kindGs (L.cg R) (L.kfGs R) T, L.clTyped R g = true →
      R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedPart R.ctors R.sorts (erase T) = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x := by
  cases hk : L.kfIn R with
  | false =>
    exact fnK_has_val h (fun _ _ _ _ _ h ht => codeTy_cgFn hO hTW hk h (by rwa [erase_erase]))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ ht => (hasColls_of_tcv ht).collOf) hx ht
  | true =>
    obtain ⟨hkf, h1, -⟩ := fnK_spec h
    refine kA_hasH ((partsH_innerAt hO hTW hk hkf).and (partsH_val (P := R.program) (kindsF_link hkf)))
      (kindsF_link hkf) (fun F g ps b e hg hv => ?_)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ h => (hasColls_of_tcv h.2.1).collOf) _ x _
      (Nat.lt_succ_self _) hx ⟨⟨ht.1, h2⟩, ht⟩ h1
    obtain ⟨⟨-, hv2⟩, hv⟩ := hv
    obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp hg
    obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
    rw [erase_erase] at he
    refine codeTy_of_resTy hO hTW hT rfl he hv ?_
    by_cases hc : L.clTyped R g = true
    · have hF : isFnTy F = true := by rw [← isFnTy_erase_eq, ← he]; rfl
      refine hv2.imp (fun h => h.has_type_fn hO hTW hF ?_) fun h => h g (kindGs_fn hF hg)
      rw [← loose_erase he]; exact clTyped_loose hc hT
    · exact .inr fun h => absurd h hc

/-- **Where the classes go by results, a value that Inox gives a type is the same as itself as functions**: so are
the function values inside of it, in tuples, sets, maps and datatypes, which Inox types at the types of the
functions of Logos that apply them (`Link.kfIn`, `InputRead.innerOk`). -/
theorem innerTy_per {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] (on : ByResults.on) {T' T : Ty} {k : LK} (hf : L.fnK R T = some k)
    (hk : L.kfIn R = true) (hi : R.innerOk T' = true) (hp : perTy R.program (erase T) = true)
    (he : erase T' = erase T) {x : Value} {E : List Binding} (hc : TCV O R.program (erase T) x)
    (ht : O.has_type R.program (.Env [] E) x T' = true) : PerS O R.program (erase T) x x := by
  have hlo := PerLink.looses (O := O) (R := R) (L := L) on
  obtain ⟨hkf, h1, -⟩ := fnK_spec hf
  let Cd : Vals := { code := fun g w => ∃ U, L.appTy R g = some U ∧ PerS O R.program (erase U) w w
                     coll := Dist O R.program }
  have hx := ofTy_of_tcv hc
  refine kA_per (P := R.program) (Cd := Cd) (kindsF_link hkf) (kfdom_eqEv hkf) (fun F g v hg hv => ?_)
    (fun _ h => h) _ x T (Nat.lt_succ_self _) h1 ?_ hx hp
  · obtain ⟨U, hU, hv⟩ := hv
    obtain ⟨Ts, V, hT, he, -⟩ := fnTyGraph_cg (Option.filter_eq_some_iff.mp hg).1
    rw [hU] at hT; cases hT
    rwa [he, erase_erase] at hv
  refine kA_hasH (partsH_innerAt (N := fun _ => False) hO hTW hk hkf) (kindsF_link hkf) (fun F g ps b e hg hv => ?_)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ h => (hasColls_of_tcv h.1).collOf) _ x _
    (Nat.lt_succ_self _) hx ⟨hc, .inl ⟨E, T', he, hi, ht⟩⟩ h1
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp hg
  obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
  rw [erase_erase] at he
  have hF : isFnTy F = true := by rw [← isFnTy_erase_eq, ← he]; rfl
  refine ⟨_, hT, ?_⟩
  obtain ⟨hsf, hpT⟩ := PerLink.app (O := O) (R := R) (L := L) on g _ hT
  rw [he] at hsf hpT ⊢
  rcases hsf with h | h
  · rcases hv2 with hv2 | hv2
    · refine (((PerLink.res (L := L) on).told _ (hlo ▸ h) [] _).1 (hv2.has_type_fn hO hTW hF ?_ [])).2 on
      have ht := toldTy_tight h
      rw [← he] at ht
      simp only [erase] at ht
      rw [InputRead.loose, ← he]
      simp only [erase, looseIn_up (tightTy_fn ht).1, Bool.and_false]
    · exact (hv2 g (kindGs_fn hF hg)).elim
  · exact (PerLink.res (L := L) on).loose _ _ (hlo ▸ h) hpT (erase_erase F) hv1

/-- The values that Inox gives a type of `Link.gk` are ones that the classes speak of. -/
theorem gk_val {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L] {T : Ty} {k : LK} (h : L.gk R T = some k) {E : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] E) v T = true) : CVal O R.program (erase T) v := by
  have htc := tcv_of_clTy hO hTW (gk_spec h).1 ht
  refine ⟨htc, fun on => ?_⟩
  have hfk := (gk_spec h).2.2.1
  unfold Link.gk at h
  obtain ⟨hc, -⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, PerLink.qtOn (O := O) (R := R) (L := L) on, Bool.not_true,
    Bool.false_eq_true, false_or] at hc
  rcases hc.2 with (⟨hf, hfk⟩ | ⟨he, hT⟩) | ⟨⟨hk, hi⟩, hp⟩
  · exact (val_fo (P := R.program) hf hfk htc).2 on
  · rw [Inox.Lowered.tyEq_eq _ _ _ he]
    exact (((PerLink.res (L := L) on).told _ (PerLink.looses (O := O) (R := R) (L := L) on ▸ hT) _ v).1 ht).2 on
  · exact innerTy_per hO hTW on hfk hk hi ((perTy_defs _).trans hp) rfl htc ht

/-- The values that Inox gives a type `T'` are of the kind of the type `T` of the same erasure that they
are lowered along, where `Link.innerTy` holds. -/
theorem innerTy_has {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {T' T : Ty} {k : LK} (hf : L.fnK R T = some k) (hi : L.innerTy R T' T = true)
    (he : erase T' = erase T) {x : Value} {E : List Binding} (hc : CVal O R.program (erase T) x)
    (ht : O.has_type R.program (.Env [] E) x T' = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x := by
  simp only [Link.innerTy, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.and_eq_true,
    Option.any_eq_true] at hi
  rcases hi with (hk | hi) | hi
  · exact fnK_has_val hf (fun _ _ _ _ _ h ht => codeTy_cgFn hO hTW hk h (by rwa [erase_erase]))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ ht => (hasColls_of_tcv ht).collOf) (ofTy_of_tcv hc.1) hc
  · exact fnK_code hO hTW hf (ofTy_of_tcv hc.1) hc (.inl ⟨E, T', he, hi, ht⟩)
  · exact fnK_code hO hTW hf (ofTy_of_tcv hc.1) hc
      (.inr fun g hg hcl => (hi g hg).resolve_left (by simp [hcl]))

/-- The values that Inox gives a type that is lowered along itself (`Link.gk`) are of its kind. -/
theorem gk_has {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L] {T : Ty} {k : LK} (h : L.gk R T = some k) {x : Value} {E : List Binding}
    (ht : O.has_type R.program (.Env [] E) x T = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x :=
  innerTy_has hO hTW (gk_spec h).2.2.1 (gk_inner h) rfl (gk_val hO hTW h ht) ht

/-- The results of function values that are lowered along their types are as `resOk_vk` asks. -/
theorem lowRes_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) :
    LowRes cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors
      R.sorts L.τ L.τs L.μ (L.ds R) (ResTy O R L) where
  has hk hr hp := fnK_code hO hTW (lowK_spec hk) hr hp.1 (hp.2.imp (fun h => tyAt_erase (h [])) fun h g hg =>
    h g (by simp only [Link.compGs, lowK_coll hk, ite_true, List.mem_append]; exact .inr hg))
  vk hk hr hw he := fnK_vk_right hK (lowK_spec hk) cgFn_vk (rep_self hr) (rep_self hw) he

set_option maxHeartbeats 400000 in
/-- Inox types the results `v` of a function value of `CodeTy`, where a function `g` that applies such
results, or function values inside of them (`Link.resSrc`), is of `Link.resIn`: it types the function
value and its arguments. -/
theorem has_type_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g g' : Id} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hs : L.resSrc R g g' = true) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (h : L.resIn R (L.typedGs R) g = true)
    (E : List Binding) : O.has_type R.program (.Env [] E) v (erase U) = true := by
  have h1 := List.all_eq_true.mp h g' hm
  simp only [hs, Bool.not_true, Bool.false_or, hT, Bool.and_eq_true] at h1
  obtain ⟨hc, hTs, hTe⟩ := h1
  have hE : erase_all Ts = Ts := by
    clear hT hw hxs hTs
    induction Ts with
    | nil => rfl
    | cons T0 Ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hTe
      rw [erase_all_cons, Inox.Lowered.tyEq_eq _ _ _ hTe.1, ih hTe.2]
  have hwt := hw hc E
  simp only [erase, hE] at hwt
  exact apply_has_type_tw hO hTW hwt (have_types_argAsIs hO hTW hTs hxs) hv

/-- A result `v` of a function value of `CodeTy` is one of a function `g` that applies such results
(`Link.resSrc`). -/
theorem codeTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} {g g' : Id} {w v : Value} {Ts : List Ty} {U T : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hs : L.resSrc R g g' = true) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (hgT : L.appTy R g = some T)
    (he : erase T = erase U) (hp : FunPlain O R T v)
    (hr : ByResults.on → PerS O R.program (erase T) v v) : CodeTy O R L g v := by
  refine ⟨T, hgT, hp, fun h => ?_, hr⟩
  rcases clTyped_spec h with ⟨hP, T', hT', hTU⟩ | ⟨h, -⟩
  · obtain rfl : T = T' := Option.some.inj (hgT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hp
  · rw [he]; exact has_type_res hO hTW hT hw hs hm hxs hv h

/-- The classes speak of the values of the applications of function values that they speak of to
arguments that they speak of. -/
theorem apply_per_self {O : Oracle} (hO : O.Sound) {R : InputRead}
    {H : Ty → Bool} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hs : ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) w w)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts) (hv : apply O R.program true n w xs = .Ok v)
    (on : ByResults.on) : PerS O R.program (erase U) v v := by
  have hw := hs on
  simp only [erase] at hw
  replace hw := perT_fn hw
  have hx : PerL (fnSpec O R.program) (erase_all Ts) xs xs :=
    (vals_iff_forall₂.2 (by
      have := args_vals hxs
      clear hs hw hv hxs
      induction this with
      | nil => simp only [erase_all]; exact .nil
      | cons h _ ih => simp only [erase_all]; exact .cons h ih)).2 on
  obtain ⟨m, r, hr, h⟩ := (hw.2.2 xs xs hx).2.1 n v hv
  obtain rfl := Inox.Bridge.apply_ok_unique hO hr hv
  exact h

/-- A result `v` of a function value of `CodeTy` that is none, and its components, are of `ResTy`. -/
theorem resTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g' : Id} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hU : isFnTy U = false) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (hp : CVal O R.program (erase U) v) :
    ResTy O R L U v := by
  refine ⟨hp, ?_⟩
  by_cases h : ∃ g ∈ L.compGs R U, L.resIn R (L.typedGs R) g = true
  · obtain ⟨g, hg, h⟩ := h
    exact .inl (has_type_res hO hTW hT hw (by simp [Link.resSrc, hT, hU, hg]) hm hxs hv h)
  · exact .inr fun g hg hc => (clTyped_spec hc).resolve_right fun h' => h ⟨g, hg, h'.1⟩

end Inox.Joined
