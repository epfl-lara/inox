/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamEta
public import Inox.Certify.CapOps
public import Inox.Certify.LamNest
public import Inox.Certify.CapClass
public import Inox.Certify.BuiltClauses
public import Inox.Joined.BuiltFacts
public import Inox.TypedTerms.Steps
public import Inox.Joined.LetsSame
public import Inox.Joined.ContractRuns
public import Std.Data.String.ToNat
import all Inox.FEval
import all Inox.Rules.LamCheck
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

/-!
# Lambdas that apply the function values that they capture to other captured values

A lambda whose body has the application `f(y)` of a function value that it captures to values that it captures, such as
`fun x => g(1)(x)`, or a field of a value that it captures or of the result of such an application, such as
`fun x => g(1).f(x)`, has the results of the lambda that captures this value instead, where the applications in it have
values: in the query, where evaluation goes through their terms. The two lambdas then have one code (`LamSrc.Coded.capture`), so that
what is known of the second one, for instance that it only applies the value of `g(1)`, holds of the first one.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The lambda `s` with the body `b`, which captures the value of the term `tm` of the type `ty` as the variable `z`, of the
kind `k`, and the variables of `s` that `b` reads. -/
def LamSrc.capturing (s : LamSrc) (z : Id) (k : LK) (ty : Ty) (tm : SmtTerm) (b : Expr) : LamSrc where
  clo := s.clo
  ps := s.ps
  b := b
  h := s.h
  kd x := if x == z then k else s.kd x
  caps := ⟨z, z, ty, tm⟩ :: s.caps.filter fun p => !(p.src == z) && occurs_free p.src (.Lambda s.ps b)
  qry x := !(x == z) && s.qry x

/-- The body `c` of the lambda `s` is the template `e0` with the term `t` in the place of the variable `h`, in the lambdas of
the body too, and the lambda `s'` has the one with the variable `z`, of the type `T`, there. -/
def captureOk (R : InputRead) (L : Link) (s s' : LamSrc) (h z : Id) (T : Ty) (t e0 : Expr) (Ts : List Ty) (U : Ty)
    (c : Expr) : Bool :=
  s.okB && s'.okB && s'.typedB R L Ts U && resOkB R U && !(s.caps.any fun p => p.src == z) && !occurs_free z c &&
  ((fvE t).all fun x => s.caps.any fun p => p.src == x) &&
  nestOk R [(h, t, .Variable z)] 20 ((z, T) :: capCtx R L s) s.ps Ts U e0 c s'.b &&
  lamWfC R (capCtx R L s') (.Lambda s'.ps s'.b) (.FunctionType Ts U)

section
variable [inst : Inox.Bridge.FunTyping]

/-- **The lambda that captures the value of a term of its captured variables has the code of the lambda that computes it.** The
term `t` has in the input a value to which that of `tm` is lowered (`hev`), wherever the captured variables have the values of
the query, and two values with one lowering are of one class (`hinj`). -/
theorem LamSrc.Coded.capture {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hD : Decides O R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L]
    {D : List Data} {bs : List Binding} {M : SmtModel}
    {s : LamSrc} {u : SmtTerm} (hs : s.Coded R L O D bs M u) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {Q : List (Expr × List Inox.Simplified.Step)} {c : Expr} (hc : c ∈ sameBodies { R with simps := Q } (s.tys R L Ts) (s.facts R L Ts) s.ps s.b)
    {h z : Id} {k : LK} {T ty : Ty} {tm : SmtTerm} {t e0 b : Expr} (hk : capKTy R L k = some T)
    (ht : captureOk R L s (s.capturing z k ty tm b) h z T t e0 Ts U c = true)
    (hev : ∀ w v : LiftCap → Value, (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
        HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) →
      ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) k r ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k r r' (linkCT O (linkCd O R.program) R L) ∧
        HasV D r' ty ∧ __smtx_model_eval M tm = trV D r' ∧
        ∀ E, (∀ p ∈ s.caps, occurs_free p.src t = true → lookup_var E p.src = .Ok (w p)) →
          eval O R.program true N (.Env [] E) t = .Ok r)
    (hinj : ∀ a a' x x', Has (L.sig R).kinds (CodeTy O R L) k a → Has (L.sig R).kinds (CodeTy O R L) k a' →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a x (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a' x' (linkCT O (linkCd O R.program) R L) →
      HasV D x ty → HasV D x' ty → trV D x = trV D x' → CSame O R.program (erase T) a a') :
    (s.capturing z k ty tm b).Coded R L O D bs M u := by
  simp only [captureOk, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, htc⟩, hU⟩, hzs⟩, hzc⟩, hfv⟩, hn⟩, hwf⟩ := ht
  have hU := resOkB_spec hU
  have hwf := lamWfC_spec hwf
  rw [List.all_eq_true] at hfv
  have hzs : ∀ p ∈ s.caps, p.src ≠ z := fun p hp => by
    simpa using List.any_eq_false.mp hzs p hp
  obtain ⟨w, v, j, hv, he, hB⟩ := hs
  let zc : LiftCap := ⟨z, z, ty, tm⟩
  let K (p : LiftCap) : Prop := p.src ≠ z ∧ occurs_free p.src (.Lambda s.ps b) = true
  have hkeep : ∀ p, p ∈ (s.capturing z k ty tm b).caps ↔ p = zc ∨ p ∈ s.caps ∧ K p := by
    intro p
    simp [LamSrc.capturing, zc, K]
  have hkz : (s.capturing z k ty tm b).kd z = k := by simp [LamSrc.capturing]
  have hkn : ∀ x, x ≠ z → (s.capturing z k ty tm b).kd x = s.kd x := fun x hx => by simp [LamSrc.capturing, hx]
  obtain ⟨r, r', N, hr1, hr2, hr3, hr4, -⟩ := hev w v fun p hp => ⟨(hv p hp).1, (hv p hp).2.1, (hv p hp).2.2.1⟩
  classical
  let ext (f : LiftCap → Value) (a : Value) (p : LiftCap) : Value := if p.src = z then a else f p
  have hz : ∀ p, K p → p.src ≠ z := fun p h => h.1
  have hx1 : ∀ f a, ext f a zc = a := fun f a => by simp [ext, zc]
  have hx2 : ∀ f a p, K p → ext f a p = f p := fun f a p h => by simp [ext, h.1]
  refine ⟨ext w r, ext v r', j, fun p hp => ?_, he, fun w' v' hw' => ?_⟩
  · rcases (hkeep p).1 hp with rfl | ⟨hp, hK⟩
    · rw [hx1, hx1]
      refine ⟨?_, hr3, hr4, fun hq => ?_⟩
      · show CapVal _ _ _ _ _ z _ _
        rw [CapVal, hkz]
        exact ⟨hr1, hr2⟩
      · simp [LamSrc.capturing, zc] at hq
    · rw [hx2 _ _ p hK, hx2 _ _ p hK]
      obtain ⟨h1, h2, h3, h4⟩ := hv p hp
      refine ⟨?_, h2, h3, fun hq => h4 ?_⟩
      · rw [CapVal, hkn _ hK.1]
        exact h1
      · simp only [LamSrc.capturing, Bool.and_eq_true] at hq
        exact hq.2
  -- the values of the captured variables of `s`: those of the other lambda, where it captures them
  let ws (p : LiftCap) : Value := if K p then w' p else w p
  let us (p : LiftCap) : Value := if K p then v' p else v p
  have hws : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) s.kd p.src (ws p) (us p) ∧
      (us p = v p ∨ EqTyF D p.ty ∧ HasV D (us p) p.ty ∧ trV D (us p) = trV D (v p)) := by
    intro p hp
    by_cases hK : K p
    · have := hw' p ((hkeep p).2 (.inr ⟨hp, hK⟩))
      rw [CapVal, hkn _ hK.1, hx2 _ _ p hK] at this
      simp only [ws, us, ite_eq_left hK]
      exact this
    · simp only [ws, us, ite_eq_right hK]
      exact ⟨(hv p hp).1, .inl trivial⟩
  obtain ⟨hs1, hj⟩ := hB ws us hws
  obtain ⟨q, q', N', hq1, hq2, hq3, hq4, hq5⟩ := hev ws us fun p hp => ⟨(hws p hp).1, by
    rcases (hws p hp).2 with h | ⟨-, h2, h3⟩
    · rw [h]; exact ⟨(hv p hp).2.1, (hv p hp).2.2.1⟩
    · exact ⟨h2, (hv p hp).2.2.1.trans h3.symm⟩⟩
  -- the value of the term and that of the variable are of one class
  have hzm := hw' zc ((hkeep zc).2 (.inl rfl))
  rw [hx1] at hzm
  have hzv : CapVal _ _ _ _ _ z _ _ ∧ _ := hzm
  rw [CapVal, hkz] at hzv
  have hzz : HasV D (v' zc) ty ∧ trV D (v' zc) = trV D r' := by
    rcases hzv.2 with h | ⟨-, h2, h3⟩
    · rw [h]; exact ⟨hr3, rfl⟩
    · exact ⟨h2, h3⟩
  have hqs : CSame O R.program (erase T) q (w' zc) :=
    hinj _ _ _ _ hq1 hzv.1.1 hq2 hzv.1.2 hq3 hzz.1 (by rw [hzz.2, ← hr4, hq4])
  have hdT : erase (L.dTy R s.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  have hself : TCV O R.program (erase (L.dTy R s.h)) ((s.capturing z k ty tm b).closure w') :=
    (s.capturing z k ty tm b).tcv_of_typed hO hTW ok2 hT htc fun p hp => (hw' p hp).1
  -- the closures of the body with the variable, at the two values
  generalize hE : env_vars (Semantics.capture (.Env [] (s.vars ws)) (.Lambda s.ps s.b)) = E
  have hEl : ∀ p ∈ s.caps, lookup_var E p.src = .Ok (ws p) := fun p hp => by
    rw [← hE]; exact LamSrc.lookup_captured ok1 ws p hp
  let V (a : Value) : List Binding := .Binding z a :: E
  have hVz : ∀ a, lookup_var (V a) z = .Ok a := fun a => by simp [V, lookup_var]
  have hVn : ∀ a x, x ≠ z → lookup_var (V a) x = lookup_var E x := fun a x hx => by simp [V, lookup_var, hx]
  have hlook : ∀ a, ∀ p ∈ s.caps, K p → lookup_var (V a) p.src = .Ok (w' p) := fun a p hp hK => by
    rw [hVn _ _ hK.1, hEl p hp]; simp only [ws, ite_eq_left hK]
  have hbd : ∀ p ∈ capCtx R L (s.capturing z k ty tm b), ∃ a, lookup_var (V q) p.1 = .Ok a := by
    intro p hp
    obtain ⟨p', hp', hp⟩ := List.mem_filterMap.mp hp
    obtain ⟨T', -, rfl⟩ := Option.map_eq_some_iff.mp hp
    rcases (hkeep p').1 hp' with rfl | ⟨hp', hK⟩
    · exact ⟨_, hVz _⟩
    · exact ⟨_, hlook _ p' hp' hK⟩
  have hsame : EnvSame O R.program (capCtx R L (s.capturing z k ty tm b)) (V q) (V (w' zc)) := by
    intro x T' hx
    obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨T'', hT'', hx⟩ := Option.map_eq_some_iff.mp hx
    cases hx
    rcases (hkeep p).1 hp with rfl | ⟨hp', hK⟩
    · change capKTy R L ((s.capturing z k ty tm b).kd z) = _ at hT''
      rw [hkz, hk] at hT''
      cases hT''
      exact .inl ⟨_, _, hVz _, hVz _, hqs⟩
    · refine .inl ⟨_, _, hlook _ p hp' hK, hlook _ p hp' hK, .step (cstep_self (self_of_kind hT'' ?_))⟩
      exact (hw' p hp).1.1
  obtain ⟨⟨g1p, g1s⟩, hcode⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf hbd hsame
  obtain ⟨⟨g2p, g2s⟩, -⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf
    (envRel_bound hsame hbd) (vs2 := V (w' zc)) (fun x T hx => (hsame x T hx).imp
      (fun ⟨a, a', _, h2, h3⟩ => ⟨a', a', h2, h2, .trans (.symm h3) h3⟩) fun h => ⟨h.2, h.2⟩)
  rw [letsFn_nil hO, letsFn_nil hO] at hcode
  rw [letsFn_nil hO] at g1p g1s g2p g2s
  have G1 := selfT_of_tcv g1p.2 g1s
  have G2 := selfT_of_tcv g2p.2 g2s
  have mid := chainCodeT_inv hO.toSoundRest (erase_erase _) (erase_erase _) (erase_erase _) hcode G1 G2
  simp only [erase] at G1 G2 mid
  rw [hdT] at hs1 hself
  have hf1 : s.closure ws = .ClosureV s.ps s.b (.Env [] E) := by rw [← hE]; rfl
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s.closure ws)
      ((s.capturing z k ty tm b).closure w') := by
    refine .trans ?_ (.trans mid ?_)
    · -- the body with the term, and with the variable that has its value, in its lambdas too
      have hall : ∀ x T', (x, T') ∈ (z, T) :: capCtx R L s →
          ∃ a, lookup_var (V q) x = .Ok a ∧ SelfT O R.program (erase T') a := by
        intro x T' hx
        rcases List.mem_cons.mp hx with he | hx
        · cases he
          exact ⟨q, hVz _, self_of_kind hk hq1⟩
        · obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp hx
          obtain ⟨T'', hT'', hx⟩ := Option.map_eq_some_iff.mp hx
          cases hx
          exact ⟨_, (hVn _ _ (hzs p hp)).trans (hEl p hp), self_of_kind hT'' (hws p hp).1.1⟩
      have mid1 := nestOk_same (N := N') hO hTW hR hn (V := V q) (fun x T' hx => by
          obtain ⟨a, ha, hs⟩ := hall x T' (ibVarTy_pair hx)
          exact .inl ⟨a, a, ha, ha, .step (cstep_self hs)⟩)
        (fun p hp => by obtain ⟨a, ha, -⟩ := hall p.1 p.2 hp; exact ⟨a, ha⟩)
        fun {W} hW n hn p hp => by
          obtain rfl : p = (h, t, .Variable z) := by simpa using hp
          dsimp only
          have h1 := eval_world hO hD hTW.toAnswered hW (hq5 (V q) fun p hp _ =>
            (hVn _ _ (hzs p hp)).trans (hEl p hp))
          obtain ⟨qa, rfl⟩ := world_answers hW
          rw [eval_up (evalOk_withAnswers hO qa) hn h1, eval, env_vars, hVz]
      refine .trans ?_ mid1
      have m1 := (csame_self mid1).1
      have hG := fun e => stepGt_ext (instsOf_ok (O := O) (R := R) hO hTW) e
      have hG' : ∀ e, GTSub (InputRead.program { R with simps := Q }) (InputRead.stepGt { R with simps := Q } e) := hG
      rw [hf1] at hs1 ⊢
      have hctx : ∀ {xs}, TCVL O R.program (erase_all Ts) xs → ∀ bx, bind_all (param_ids s.ps) xs = .Ok bx →
          CtxH O R.program (s.tys R L Ts) (.Env [] (append_env bx E)) := fun hx bx hbx => by
        rw [← hE]; exact LamSrc.ctxH ok1 (fun p hp => (hws p hp).1.1) hx hbx
      have hfac : ∀ {xs}, TCVL O R.program (erase_all Ts) xs → ∀ bx, bind_all (param_ids s.ps) xs = .Ok bx →
          ∀ (As : Asm) (m : Int), ∀ f ∈ s.facts R L Ts, f.Holds (A := As) O R.program m (.Env [] (append_env bx E)) :=
        fun hx bx hbx => by
          rw [← hE]; exact LamSrc.factsH ok1 (fun p hp => (hws p hp).1.1) hx hbx
      have same : ∀ {W : Oracle} {xs : List Value} {n : Int}, apply W R.program true n (.ClosureV s.ps c (.Env [] E)) xs =
          apply W R.program true n (lamVal (V q) (.Lambda s.ps c)) xs := by
        intro W xs n
        simp only [lamVal, Semantics.capture]
        rw [apply, apply]
        split
        · rfl
        · cases hb : bind_all (param_ids s.ps) xs with
          | Ok bx =>
            dsimp only
            rw [eval_captured hb]
            refine Inox.Local.eval_local (fun y hy => ?_) _
            have hyz : y ≠ z := fun e => by rw [e, hzc] at hy; cases hy
            by_cases hyp : y ∈ param_ids s.ps
            · exact Inox.Certify.bind_lookup_mem hb _ _ hyp
            · rw [lookup_bind_not _ hb hyp, lookup_bind_not _ hb hyp, hVn _ _ hyz]
          | _ => rfl
      refine csame_of_ev_results hO hTW hU hs1 m1.1 (fun {W} hW {n xs x} hx hr => ?_) fun {W} hW {n xs x} hx hr => ?_
      · obtain ⟨m, hm⟩ := (apply_sameBodies (R := { R with simps := Q }) hO hG' hc (hctx hx) (hfac hx) hW x).1 ⟨n, hr⟩
        exact ⟨m, x, same.symm.trans hm, Inox.Equivalent.eqv_refl _⟩
      · obtain ⟨m, hm⟩ := (apply_sameBodies (R := { R with simps := Q }) hO hG' hc (hctx hx) (hfac hx) hW x).2 ⟨n, same.trans hr⟩
        exact ⟨m, x, hm, Inox.Equivalent.eqv_refl _⟩
    · -- the closure of the lambda reads the same values
      refine csame_of_ev_results hO hTW hU G2 hself (fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w ?_ hr⟩)
        fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w (Inox.Equivalent.eqv_symm ?_) hr⟩
      all_goals
        refine clo_ev fun y hy => ?_
        rw [Inox.Canon.lookup_sort_trim hy, Inox.Canon.lookup_sort_trim hy]
        have hty := htc
        simp only [LamSrc.typedB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hty
        obtain ⟨-, p, hp, rfl⟩ := hty.1.1.1 y (fvE_sound _ hy)
        rw [LamSrc.lookup_vars ok2 w' p hp]
        rcases (hkeep p).1 hp with rfl | ⟨hp', hK⟩
        · rw [show lookup_var (V (w' zc)) zc.src = _ from hVz _]
          exact Inox.Equivalent.eqv_refl _
        · rw [hlook _ p hp' hK]
          exact Inox.Equivalent.eqv_refl _
  rw [← hj]
  change SelfT O R.program (erase (L.dTy R s.h)) _ ∧ chainCodeT O R.program (erase (L.dTy R s.h)) _ = _
  rw [hdT]
  exact ⟨(csame_self hcs).2, (chainCodeT_eq hcs).symm⟩

/-! ## Applications -/

/-- The values of the kind `k`, lowered to the type `ty` of the query, are of a type of `Link.classOk`, and those of `ty`
that Logos finds equal have one normal form: sets, maps, tuples and datatypes, whatever function values they hold. -/
def heldKind (R : InputRead) (L : Link) (D : List Data) (k : LK) (ty : Ty) : Bool :=
  eqTyCheck D ty && finFreeD D ty && (capDTy R L k).any fun T =>
    (!ByResults.on || perTy R.program (erase T)) && L.classOk R k (erase T)

/-- The lowering of the values of the kind `k` to the type `ty` of the query keeps their classes: these are of a scalar type,
codes, of a first-order type whose maps have keys of infinite types and whose equality the lowering keeps, or of a datatype or a
tuple with function values (`cloK`). -/
def partKind (R : InputRead) (L : Link) (D : List Data) (k : LK) (ty : Ty) : Bool :=
  match k with
  | .code g => tyBeq ty .IntegerType && !L.jfTy (erase (L.dTy R g))
  | k => (match scalarK ty with
      | some k' => k'.eqB k
      | none => false) ||
    (eqLK (L.sig R).eqSorts (L.sig R).clSorts k && eqTyCheck D ty && (capDTy R L k).any fun T =>
      foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (erase T) &&
        foKeys (pCs R.program) (pSs R.program) (erase T)) ||
    cloK R L k && mapFreeArgs D [ty]

/-- The lowering of the values of the kind `k` to the type `ty` of the query keeps their classes: these are as `partKind`
says, or of a type of values that hold function values (`heldKind`). -/
def classKind (R : InputRead) (L : Link) (D : List Data) (k : LK) (ty : Ty) : Bool :=
  heldKind R L D k ty || partKind R L D k ty

theorem classKind_inj {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] {L : Link} [CloOk R L] {D : List Data}
    (hD : DataOk D) {Pl : Program} (hPD : ProgData D Pl)
    (hEq : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).clSorts k = true → EqK O R.program Pl (L.sig R).kinds (CodeTy O R L)
      (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) k)
    (hInj : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d)
    {k : LK} {T ty : Ty} (hk : capKTy R L k = some T) (h : classKind R L D k ty = true) :
    ∀ a a' x x', Has (L.sig R).kinds (CodeTy O R L) k a → Has (L.sig R).kinds (CodeTy O R L) k a' →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a x (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a' x' (linkCT O (linkCd O R.program) R L) →
      HasV D x ty → HasV D x' ty → trV D x = trV D x' → CSame O R.program (erase T) a a' := by
  intro a a' x x' h1 h2 v1 v2 t1 t2 he
  rw [classKind, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨T', hT', hk⟩ := Option.bind_eq_some_iff.mp hk
    rw [Option.ite_none_right_eq_some] at hk
    obtain ⟨-, hk⟩ := hk
    cases hk
    simp only [heldKind, hT', Option.any_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hE, hfr⟩, hp, hc⟩ := h
    exact classOk_same hO hInj hT' hc (fun on => hp.resolve_left (by simp [on])) h1 h2 v1 v2
      ((trV_canonD_eq hD (eqTy_of_check hD hE) t1 t2 (noFin_hasV hfr t1) (noFin_hasV hfr t2)).mp he)
  unfold partKind at h
  split at h
  · next g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨T', hT', hk⟩ := Option.bind_eq_some_iff.mp hk
    rw [Option.ite_none_right_eq_some] at hk
    obtain ⟨-, hk⟩ := hk
    cases hk
    have hg : L.dTy R g = T := by
      simp only [capDTy, capTyOf, kindVTyOf] at hT'
      simp only [Link.dTy, hT', Option.getD_some]
    have c1 : CodeTy O R L g a := by cases h1; assumption
    have c2 : CodeTy O R L g a' := by cases h2; assumption
    obtain ⟨_, _, _, i, B, _, rfl, hi, hb⟩ := vk_code_clo v1
    obtain ⟨_, _, _, j, B', _, rfl, hj, hb'⟩ := vk_code_clo v2
    have hij : i = j := by simpa [trV] using he
    subst hij
    rw [← hg]
    refine chainCodeT_inv hO.toSoundRest (T := erase (L.dTy R g)) (T' := erase (L.dTy R g)) (erase_erase _) (erase_erase _)
      (erase_erase _) ?_ (codeTy_val c1).selfT (codeTy_val c2).selfT
    subst_vars
    rw [code_chain h.2 hi hb, code_chain h.2 hj hb']
  · next hnc =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    swap
    · rw [Bool.and_eq_true] at h
      obtain ⟨T', hT', hk'⟩ := Option.bind_eq_some_iff.mp hk
      rw [Option.ite_none_right_eq_some] at hk'
      obtain ⟨hp, hk'⟩ := hk'
      cases hk'
      have hmf := h.2
      rw [mapFreeArgs, Bool.and_eq_true] at hmf
      have v2' := vks_of_trVs (ks := [k]) (xs := [a']) hD (mapFreeD_spec hmf.1) hmf.2 (.cons t2 .nil) (.cons t1 .nil)
        (by simp only [List.map_cons, he]) (by simp only [VKs]; exact ⟨v2, trivial⟩)
      simp only [VKs] at v2'
      refine (cloK_same hO hInj h1).1 _ _ _ h.1 hT' (fun on => ?_) h2 v1 v2'.1
      simp only [Bool.or_eq_true, Bool.not_eq_true', on, Bool.true_eq_false, false_or] at hp
      rcases hp with hp | hp
      · exact hp
      · split at hp
        · exact absurd rfl (hnc _)
        · simp [cloK] at h
        · cases hp
    rcases Bool.or_eq_true_iff.mp h with h | h
    swap
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he1, he2⟩, he3⟩ := h
      obtain ⟨T', hT', hk'⟩ := Option.bind_eq_some_iff.mp hk
      rw [Option.ite_none_right_eq_some] at hk'
      obtain ⟨-, hk'⟩ := hk'
      cases hk'
      rw [hT', Option.any_some, Bool.and_eq_true] at he3
      by_contra hn
      exact neK_of_eqTy hO hD hPD (hEq _ he1) (V := erase T) he3.1 he3.2 (eqTy_of_check hD he2) (A := (HasV D · ty)) (fun _ h => h)
        h1 h2 v1 v2 t1 t2 (self_of_kind hk h1).tcv (self_of_kind hk h2).tcv hn he
    split at h
    swap
    · cases h
    next k' hk' =>
    have hkk := LK.eqB_eq _ _ h
    subst hkk
    obtain rfl := scalar_inj hk' hD t1 t2 he
    have hs : selfK k' = true := by
      revert hk'
      cases ty <;> simp only [scalarK, reduceCtorEq, false_implies]
      all_goals try split
      all_goals intro hk
      all_goals cases hk
      all_goals rfl
    obtain rfl := vk_self hs v1
    obtain rfl := vk_self hs v2
    exact .step (cstep_self (self_of_kind hk h1))

/-- The test of the constructor `c'` of a value of a datatype. -/
theorem test_eval {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {D : List Data} (hD : DataOk D) {P : Program}
    (hPD : ProgData D P) {M : SmtModel} (hw : model_wf M) {d : Data} {i : Nat} {c' c2 : Id} {fs : List (Id × Ty)}
    (hf : findCtor D c' = some (d, i, fs)) {tps : List Ty} {vs : List Value} {tm : SmtTerm}
    (hv : HasV D (.ADTV c2 tps vs) (.ADTType d.name [])) (hm : __smtx_model_eval M tm = trV D (.ADTV c2 tps vs)) :
    __smtx_model_eval M (.Apply (.DtTester (nm d.name) d.decl i) tm) = .Boolean (decide (c' = c2)) := by
  obtain ⟨-, N', hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("a", .ADTType d.name [], .ADTV c2 tps vs)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p rfl; assumption)
    (e := .IsConstructor (.Variable "a") c') (T := .BooleanType)
    (.isCons hf (.var rfl (hasV_fragTy hv)))
    (n := 1) (u := .BoolV (decide (c' = c2))) (by simp [fevalA, lookup_var, env_vars])
  have e1 := hN "a" _ (.ADTV c2 tps vs) rfl (by simp [lookup_var])
  simp only [tr, hf, __smtx_model_eval] at hu e1 ⊢
  rw [hm, ← e1]
  exact hu

/-- The lambda `s` where the variable `x` of a let in its body has the value of the term `tm` of the type `ty`, of the kind `k`. -/
def LamSrc.letting (s : LamSrc) (x : Id) (k : LK) (ty : Ty) (tm : SmtTerm) : LamSrc :=
  { s with
    kd := fun y => if y == x then k else s.kd y
    caps := ⟨x, x, ty, tm⟩ :: s.caps.filter fun p => !(p.src == x)
    qry := fun y => !(y == x) && s.qry y }

/-- The expression `e` of the variables that `s` captures in the query, `n` deep: a variable, an application, a call, a field, a
component, a conditional, a construction, a tuple, an operation on sets or maps, a test of a constructor, a comparison, or a scalar, of such expressions, or a lambda that the query names, one of `N`. -/
def LamSrc.capTm (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) : LamSrc → Nat → Expr → Option CapTm
  | _, 0, _ => none
  | s, n + 1, e => match e with
    | .Variable x => (s.caps.find? (·.src == x)).map fun p => ⟨s.kd p.src, p.ty, p.tm, []⟩
    | .Application f es => (s.capTm R L D S N n f).bind fun tf => (es.mapM (s.capTm R L D S N n)).bind (appTm R L D S tf)
    | .FunctionInvocation f θ es => (es.mapM (s.capTm R L D S N n)).bind (callTm R L D S f θ)
    | .ADTSelector e f => (s.capTm R L D S N n e).bind fun t => selTm R L D t f
    | .TupleSelect e i => (s.capTm R L D S N n e).bind fun t => compTm D t i
    | .IfExpr c a b => (s.capTm R L D S N n c).bind fun tc => (s.capTm R L D S N n a).bind fun ta =>
      (s.capTm R L D S N n b).bind (iteTm tc ta)
    | .ADT c tps es => (es.mapM (s.capTm R L D S N n)).bind (adtTm R L D c tps)
    | .Tuple es => (es.mapM (s.capTm R L D S N n)).bind (tupTm D)
    | .Lambda ps b => lamTm R L D N s ps b
    | .MapUpdated m a b => (s.capTm R L D S N n m).bind fun tm => (s.capTm R L D S N n a).bind fun ta =>
      (s.capTm R L D S N n b).bind (updTm R L tm ta)
    | .MapApply m a => (s.capTm R L D S N n m).bind fun tm => (s.capTm R L D S N n a).bind (getTm R L tm)
    | .FiniteSet es T => (es.mapM (s.capTm R L D S N n)).bind (finTm R L D T)
    | .SetAdd t a => (s.capTm R L D S N n t).bind fun tt => (s.capTm R L D S N n a).bind (addTm R L D tt)
    | .SetUnion a b => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n b).bind (setTm R L D .union ta)
    | .SetIntersection a b => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n b).bind (setTm R L D .inter ta)
    | .SetDifference a b => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n b).bind (setTm R L D .diff ta)
    | .ElementOfSet a t => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n t).bind (memTm R L D ta)
    | .SubsetOf a b => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n b).bind (subTm R L D ta)
    | .IsConstructor a c => (s.capTm R L D S N n a).bind fun ta => isTm R L D ta c
    | .Equals a b => match scalTm false (s.capTm R L D S N n) (.Equals a b) with
      | some t => some t
      | none => (s.capTm R L D S N n a).bind fun ta => (s.capTm R L D S N n b).bind (eqTm R L D ta)
    | .Let x a b => match scalTm false (s.capTm R L D S N n) (.Let x a b) with
      | some t => some t
      | none => (s.capTm R L D S N n a).bind fun ta =>
        ((s.letting x ta.k ta.ty ta.tm).capTm R L D S N n b).map fun tb => { tb with calls := ta.calls ++ tb.calls }
    | e => match scalTm false (s.capTm R L D S N n) e with
      | some t => some t
      | none => scalTm true (s.capTm R L D S N n) e

omit [ByResults] in
theorem mapM_forall₂ {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    List.Forall₂ (fun b a => f a = some b) l' l
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, l', hl, rfl⟩ := h
    exact .cons hb (mapM_forall₂ hl)

theorem appTm_calls {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {tf t : CapTm} {ts : List CapTm}
    (h : appTm R L D S tf ts = some t) : t.calls = t.tm :: tf.calls ++ ts.flatMap CapTm.calls := by
  unfold appTm at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h <;> cases h
  rfl

theorem callTm_calls {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {f : Id} {θ : List Ty} {t : CapTm}
    {ts : List CapTm} (h : callTm R L D S f θ ts = some t) : t.calls = t.tm :: ts.flatMap CapTm.calls := by
  unfold callTm at h
  obtain ⟨o, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  dsimp only at h
  rw [Option.ite_none_right_eq_some] at h
  cases h.2
  rfl

theorem selTm_calls {R : InputRead} {L : Link} {D : List Data} {t0 t : CapTm} {f : Id} (h : selTm R L D t0 f = some t) :
    ∀ c ∈ t0.calls, c ∈ t.calls := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fun c hc => List.mem_append_right _ hc

theorem compTm_calls {D : List Data} {t0 t : CapTm} {i : Int} (h : compTm D t0 i = some t) : t.calls = t0.calls := by
  unfold compTm at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h <;> cases h
  rfl

theorem appTm_called {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {tf t : CapTm} {ts : List CapTm}
    (h : appTm R L D S tf ts = some t) {P : SmtTerm → Prop} {M : SmtModel} (hm : MetBy P M t.tm) : P t.tm := by
  unfold appTm at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h <;> cases h
  simpa [MetBy, isTest_spine] using hm

theorem callTm_called {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {f : Id} {θ : List Ty} {t : CapTm}
    {ts : List CapTm} (h : callTm R L D S f θ ts = some t) {P : SmtTerm → Prop} {M : SmtModel} (hm : MetBy P M t.tm) :
    P t.tm := by
  unfold callTm at h
  obtain ⟨o, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  dsimp only at h
  rw [Option.ite_none_right_eq_some] at h
  cases h.2
  simpa [MetBy, isTest_spine] using hm

/-- **The value of an expression of captured variables.** Where the query calls the terms of the applications and the calls in it,
the expression has a value in the input, to which that of its term is lowered. -/
theorem LamSrc.capTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L] {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hA : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k)
    (hB : CallsBack O R L G Pl)
    (hI : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hK : (L.sig R).cmap.KeysInfIn Pl)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O Pl D S m M)
    {bs : List Binding} {N : List NamedSrc} (hN : ∀ n ∈ N, n.src.okB = true ∧ (__smtx_model_eval M n.name.guard = .Boolean true →
      n.src.At R L O D bs M n.name.code)) :
    ∀ {s : LamSrc} {w v : LiftCap → Value},
      (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) →
    ∀ (n : Nat) {e : Expr} {t : CapTm}, s.capTm R L D S N n e = some t → (∀ c ∈ t.calls, MetBy (Called G O Pl D S M) M c) →
      t.Holds O R L D M s.caps w e
  | s, w, v, hv, n + 1, e, t, h, hc => by
    have hargs : ∀ {es : List Expr} {ts : List CapTm}, es.mapM (s.capTm R L D S N n) = some ts →
        (∀ t ∈ ts, ∀ c ∈ t.calls, MetBy (Called G O Pl D S M) M c) →
        List.Forall₂ (fun t e => t.Holds O R L D M s.caps w e) ts es := fun hm hts =>
      .flip (forall₂_imp_mem (.flip (mapM_forall₂ hm)) fun e t ht h => capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h (hts t ht))
    have hrec : ∀ {e : Expr} {t : CapTm}, s.capTm R L D S N n e = some t → (∀ c ∈ t.calls, MetBy (Called G O Pl D S M) M c) →
        t.Holds O R L D M s.caps w e := fun h hc => capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h hc
    unfold LamSrc.capTm at h
    split at h
    · next x =>
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv p (List.mem_of_find?_eq_some hp)
      obtain rfl : p.src = x := by simpa using List.find?_some hp
      exact ⟨w p, v p, 0, h1, h2, h3, h4, fun E hE n _ => by
        rw [eval, env_vars]; exact hE p (List.mem_of_find?_eq_some hp) (by simp [occurs_free])⟩
    · obtain ⟨tf, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      rw [appTm_calls h] at hc
      exact appTm_holds hO hty hS hP hA hcalls h (appTm_called h (hc _ (by simp)))
        (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n hf fun c h => hc c (by simp [h]))
        (hargs hts fun t ht c h => hc c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, h⟩)))
    · obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      rw [callTm_calls h] at hc
      exact callTm_holds hO hty hS hP hB hcalls h (callTm_called h (hc _ (.head _)))
        (hargs hts fun t ht c h => hc c (.tail _ (List.mem_flatMap.mpr ⟨t, ht, h⟩)))
    · obtain ⟨t0, h0, h⟩ := Option.bind_eq_some_iff.mp h
      exact selTm_holds hS.data h (fun c h ht => by simpa [MetBy, ht] using hc c h)
        (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h0 fun c hm => hc c (selTm_calls h c hm))
    · obtain ⟨t0, h0, h⟩ := Option.bind_eq_some_iff.mp h
      rw [compTm_calls h] at hc
      exact compTm_holds hS.data h (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h0 hc)
    · obtain ⟨tc, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ta, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h3, h⟩ := Option.bind_eq_some_iff.mp h
      rw [iteTm_calls h] at hc
      exact iteTm_holds h (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h1 fun c h => hc c (by simp [h]))
        (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h2 fun c h => hc c (by simp [h]))
        (capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN hv n h3 fun c h => hc c (by simp [h]))
    · obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      rw [adtTm_calls h] at hc
      exact adtTm_holds hO hS.data h (hargs hts fun t ht c h => hc c (List.mem_flatMap.mpr ⟨t, ht, h⟩))
    · obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      rw [tupTm_calls h] at hc
      exact tupTm_holds hS.data h (hargs hts fun t ht c h => hc c (List.mem_flatMap.mpr ⟨t, ht, h⟩))
    · exact lamTm_holds hO hTW hR hS.data hN hv h
    · obtain ⟨tm, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ta, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h3, h⟩ := Option.bind_eq_some_iff.mp h
      rw [updTm_calls h] at hc
      exact updTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
        (hrec h3 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [getTm_calls h] at hc
      exact getTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ts, hts, h⟩ := Option.bind_eq_some_iff.mp h
      rw [finTm_calls h] at hc
      exact finTm_holds hO hty hS.data hP.data hI hK hw h (hargs hts fun t ht c h => hc c (List.mem_flatMap.mpr ⟨t, ht, h⟩))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [addTm_calls h] at hc
      exact addTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [setTm_calls h] at hc
      exact setTm_holds (o := .union) hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [setTm_calls h] at hc
      exact setTm_holds (o := .inter) hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [setTm_calls h] at hc
      exact setTm_holds (o := .diff) hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [memTm_calls h] at hc
      exact memTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rw [subTm_calls h] at hc
      exact subTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
      rw [isTm_calls h] at hc
      exact isTm_holds hO hty hS.data hP.data hI hw h (hrec h1 hc)
    · split at h
      · next h0 =>
        cases h
        exact scalTm_holds hO hty hS.data hw h0 fun h' hc' => hrec h' fun c h => hc c (hc' c h)
      · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tb, h2, h⟩ := Option.bind_eq_some_iff.mp h
        rw [eqTm_calls h] at hc
        exact eqTm_holds hO hty hS.data hP.data hI hK hw h (hrec h1 fun c h => hc c (by simp [h])) (hrec h2 fun c h => hc c (by simp [h]))
    · next x a b =>
      split at h
      · next h0 =>
        cases h
        exact scalTm_holds hO hty hS.data hw h0 fun h' hc' => hrec h' fun c h => hc c (hc' c h)
      · obtain ⟨ta, h1, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨tb, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨r, r', m, hr, hvk, hty', htm, hev⟩ := hrec h1 fun c h => hc c (by simp [h])
        obtain ⟨u, u', m', hu, hvk', htyu, htmu, hevu⟩ := capTm_holds hO hTW hR hty hS hP hA hB hI hK hw hcalls hN
          (s := s.letting x ta.k ta.ty ta.tm) (w := fun p => if p.src == x then r else w p)
          (v := fun p => if p.src == x then r' else v p) (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · simp only [LamSrc.letting, CapVal, beq_self_eq_true, ite_true]
              exact ⟨⟨hr, hvk⟩, hty', htm⟩
            · obtain ⟨hp, hne⟩ := List.mem_filter.mp hp
              have hne : (p.src == x) = false := by simpa using hne
              simp only [LamSrc.letting, CapVal, hne, Bool.false_eq_true, ite_false]
              exact hv p hp) n h2 fun c h => hc c (by simp [h])
        refine ⟨u, u', max m m', hu, hvk', htyu, htmu, fun E hE k hk => ?_⟩
        rw [max_le_iff] at hk
        rw [eval, hev E (fun p hp ho => hE p hp (by simp [occurs_free, ho])) k hk.1]
        refine hevu _ (fun p hp ho => ?_) k hk.2
        rcases List.mem_cons.mp hp with rfl | hp
        · simp [lookup_var]
        · obtain ⟨hp, hne⟩ := List.mem_filter.mp hp
          have hne : (p.src == x) = false := by simpa using hne
          have hne' : p.src ≠ x := by simpa using hne
          simp only [hne, Bool.false_eq_true, ite_false]
          rw [← hE p hp (by simp [occurs_free, ho, hne'])]
          simp [lookup_var, hne']
    · split at h
      · next h0 =>
        cases h
        exact scalTm_holds hO hty hS.data hw h0 fun h' hc' => hrec h' fun c h => hc c (hc' c h)
      · exact scalTm_holds hO hty hS.data hw h fun h' hc' => hrec h' fun c h => hc c (hc' c h)

/-- What `LamSrc.valOf` takes for a value to capture: only applications, calls, fields and components, also what is built from
such values, or also whether such a value is of a constructor. A test in the place of the value leaves the other reads of it
without what tells that they have values. -/
inductive CapMode where
  | reads | built | tests

/-- Whether the expression `e` is one that `CapMode` takes. -/
def CapMode.takes (big : CapMode) (e : Expr) : Bool :=
  match e with
  | .Variable _ => false
  | .Application _ _ | .FunctionInvocation _ _ _ | .ADTSelector _ _ | .TupleSelect _ _ => true
  | .IsConstructor _ _ => (big matches .tests)
  | _ => !(big matches .reads)

/-- `capTm` of an expression that is more than a variable, where the lowering of its values keeps their classes: of an application,
a call, a field or a component, and with other modes than `CapMode.reads` also of what is built from such values, but not of a
scalar of the captured variables, which `LamSrc.termLifts` captures. -/
def LamSrc.valOf (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (big : CapMode) (s : LamSrc) (e : Expr) : Option CapTm :=
  if big.takes e then
    (s.capTm R L D S N 20 e).filter fun t => classKind R L D t.k t.ty && ((big matches .reads) || !(selfK t.k && t.calls.isEmpty))
  else none

end

/-! ## The lambdas that capture the values of the applications of a body -/

/-- The variable `h`, where `e` is the value of the hole, or the first value of captured variables whose calls `ok` accepts. -/
def cutHere (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (big : CapMode)
    (s : LamSrc) (h : Id) (e : Expr) : StateM (List Hole) (Option Expr) := do
  match ← get with
  | [] =>
    if (s.valOf R L D S N big e).any fun t => t.calls.all ok then
      set [(⟨h, e, h, .IntegerType⟩ : Hole)]
      return some (.Variable h)
    else return none
  | o :: _ => return if exprEq 1000 e o.t then some (.Variable h) else none

/-- What `cutApp` makes of an expression in the body of `s`, `k` lambdas deep. -/
def cutAppAt (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (big : CapMode)
    (s : LamSrc) (h : Id) : Nat → Expr → StateM (List Hole) (Option Expr)
  | k + 1, .Lambda ps b => do
    match ← cutHere R L D S N ok big s h (.Lambda ps b) with
    | some e => return some e
    | none =>
      if (param_ids ps).any fun x => s.caps.any fun p => p.src == x then return none
      return some (.Lambda ps (← absE (cutAppAt R L D S N ok big s h k) b))
  | _, e => cutHere R L D S N ok big s h e

/-- The body `c` with the variable `h` in the place of the first value of captured variables (`valOf`) whose calls `ok` accepts,
at each position of evaluation that has it, also of the lambdas of the body, and the expression of this value. -/
def cutApp (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (big : CapMode) (s : LamSrc) (h : Id) (c : Expr) :
    Expr × List Hole :=
  (absE (cutAppAt R L D S N ok big s h 20) c).run []

/-- The lambda `s` that captures the first value of `cutApp` in its body `c` instead, as the `i`th
variable, with the terms of the calls of this. -/
def LamSrc.capApp (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (big : CapMode) (Ts : List Ty) (U : Ty)
    (i : Nat) (s : LamSrc) (c : Expr) : Option (List SmtTerm × LamSrc) :=
  let h := "call!" ++ toString i
  let z := "value!" ++ toString i
  match cutApp R L D S N ok big s h c with
  | (e0, o :: _) => match s.valOf R L D S N big o.t with
    | some t =>
      let s' := s.capturing z t.k t.ty t.tm ((absE (cutAppAt R L D S N ok big s z 20) c).run [o]).1
      if t.calls.all ok && (capKTy R L t.k).any fun T => captureOk R L s s' h z T o.t e0 Ts U c then some (t.calls, s') else none
    | none => none
  | _ => none

/-- The first position of `e`, `n` deep, with a let of a variable for another one, and its body with this variable. -/
def varLet : Nat → Expr → Option (List Nat × Expr)
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .Let x (.Variable y) b => match Inox.Simplified.subst x (.Variable y) 1000 b with
      | some b' => some ([], b')
      | none => (varLet n b).map fun q => (2 :: q.1, q.2)
    | .Let _ v b => match varLet n v with
      | some q => some (1 :: 0 :: 1 :: q.1, q.2)
      | none => (varLet n b).map fun q => (2 :: q.1, q.2)
    | e => (List.range 20).findSome? fun i => (operandAt i e).bind fun a => (varLet n a).map fun q => (i :: q.1, q.2)

/-- The steps, at most `n`, that put the variables of the lets of variables of `e` (`varLet`) in place. -/
def letSteps : Nat → Expr → List Inox.Simplified.Step
  | 0, _ => []
  | n + 1, e => match varLet 100 e with
    | some (p, t) => match Inox.Simplified.rewriteAt (fun _ _ => some t) (fun _ _ _ => true) [] p e with
      | some e' => ⟨"logic", p, t⟩ :: letSteps n e'
      | none => []
    | none => []

/-- `sameBodies` with the simplifications `Q` for those of the input. -/
def bodiesBy (R : InputRead) (Q : List (Expr × List Inox.Simplified.Step)) (Γ : List (Id × Ty)) (Fs : List Inox.Simplified.Fact)
    (ps : List Param) (b : Expr) : List Expr :=
  sameBodies { R with simps := Q } Γ Fs ps b

theorem bodiesBy_interps (R : InputRead) (is : List Interpretation) : bodiesBy { R with interps := is } = bodiesBy R := by
  funext Q Γ Fs ps b
  exact sameBodies_interps { R with simps := Q } is Γ Fs ps b

/-- The body of the lambda `s` with the variables of its lets of variables in place, if there are such lets: a let of a value
that `s` captures is one. -/
def LamSrc.letBodies (R : InputRead) (L : Link) (s : LamSrc) (Ts : List Ty) : List Expr :=
  match letSteps 100 s.b with
  | [] => []
  | ss => (bodiesBy R [(.Lambda s.ps s.b, ss.map fun t => { t with pos := 2 :: t.pos })] (s.tys R L Ts)
      (s.facts R L Ts) s.ps s.b).filter fun c => !exprEq 1000 c s.b

/-- The lambda `s` with the body `c` of `letBodies`, which reads its captured variable `y` as the `i`th variable of `capApp`. -/
def LamSrc.capVar (R : InputRead) (L : Link) (D : List Data) (Ts : List Ty) (U : Ty) (i : Nat) (s : LamSrc) (c : Expr) : Option LamSrc :=
  s.caps.findSome? fun p =>
    let h := "call!" ++ toString i
    let z := "value!" ++ toString i
    match Inox.Simplified.subst p.src (.Variable h) 1000 c, Inox.Simplified.subst p.src (.Variable z) 1000 c with
    | some e0, some b =>
      let s' := s.capturing z (s.kd p.src) p.ty p.tm b
      if classKind R L D (s.kd p.src) p.ty &&
          (capKTy R L (s.kd p.src)).any fun T => captureOk R L s s' h z T (.Variable p.src) e0 Ts U c then some s' else none
    | _, _ => none

/-- The lambda `s` that captures the values of `capApp`, in at most `n` steps, with
the terms of their calls, if there is one. -/
def LamSrc.capApps (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (big : CapMode) (Ts : List Ty) (U : Ty) :
    Nat → LamSrc → Option (List SmtTerm × LamSrc)
  | 0, _ => none
  | n + 1, s => (((s.bodies R L Ts).findSome? (s.capApp R L D S N ok big Ts U n)).orElse fun _ =>
      ((s.letBodies R L Ts).findSome? (s.capVar R L D Ts U n)).map ([], ·)).map fun q =>
    match LamSrc.capApps R L D S N ok big Ts U n q.2 with
    | some r => (q.1 ++ r.1, r.2)
    | none => q

/-- The lambdas that capture the values of the terms of the bodies of `s` (`LamSrc.lifts`), of the lambdas in these too
(`LamSrc.nestLifts`). -/
def LamSrc.termLifts (R : InputRead) (L : Link) (s : LamSrc) : List LamSrc :=
  (s.lifts R L ++ s.nestLifts R L).map (·.2)

/-- The lambdas that capture the values of the bodies of `s` (`LamSrc.capApps`), also after its terms (`LamSrc.termLifts`),
with the terms of the calls of these. -/
def LamSrc.captured (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (N : List NamedSrc) (ok : SmtTerm → Bool) (s : LamSrc) :
    List (List SmtTerm × LamSrc) :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) =>
    if s.okB && !L.jfTy (erase (L.dTy R s.h)) then
      [.reads, .built, .tests].flatMap fun big => (s :: s.termLifts R L).filterMap (·.capApps R L D S N ok big Ts U 100)
    else []
  | _ => []

section
variable [inst : Inox.Bridge.FunTyping]

/-- What `LamSrc.Coded` takes to be kept by the captures: the applications that the terms `ts` are of have values. -/
structure CapHyps (O : Oracle) (R : InputRead) (L : Link) (G : Graph) (Pl : Program) (D : List Data) (S : List Sig)
    (N : List NamedSrc) (bs : List Binding)
    (M : SmtModel) : Prop where
  sound : O.Sound
  typing : O.TypingWF R.program
  dec : Decides O R.program
  res : ByResults.on → ResultsOk O R.program
  logos : LogosTyping
  wf : model_wf M
  sigs : SigOk D S
  prog : ProgTy G O D S Pl
  apps : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k
  back : CallsBack O R L G Pl
  eqk : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).clSorts k = true → EqK O R.program Pl (L.sig R).kinds (CodeTy O R L)
    (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) k
  inj : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d
  keys : (L.sig R).cmap.KeysInfIn Pl
  calls : ∀ m, CallsOk G O Pl D S m M
  names : ∀ n ∈ N, n.src.okB = true ∧ (__smtx_model_eval M n.name.guard = .Boolean true → n.src.At R L O D bs M n.name.code)

theorem LamSrc.capApp_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] {L : Link} [CloOk R L] {G : Graph}
    [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel} {N : List NamedSrc} {bs : List Binding} (H : CapHyps O R L G Pl D S N bs M)
    {ok : SmtTerm → Bool} {big : CapMode} {Ts : List Ty} {U : Ty} {i : Nat} {s : LamSrc} (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {u : SmtTerm} (hs : s.Coded R L O D bs M u) {c : Expr} (hc : c ∈ s.bodies R L Ts)
    {q : List SmtTerm × LamSrc} (h : s.capApp R L D S N ok big Ts U i c = some q) (hq : ∀ t ∈ q.1, MetBy (Called G O Pl D S M) M t) :
    q.2.Coded R L O D bs M u ∧ q.2.h = s.h := by
  unfold LamSrc.capApp at h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next t hval =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  obtain ⟨T, hk, hcap⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp hok).2
  unfold LamSrc.valOf at hval
  rw [Option.ite_none_right_eq_some] at hval
  replace hval := hval.2
  obtain ⟨hval, hcl⟩ := Option.filter_eq_some_iff.mp hval
  have hcl := (Bool.and_eq_true_iff.mp hcl).1
  refine ⟨hs.capture H.sound H.typing H.dec H.res hT hc hk hcap (fun w v hv => ?_)
    (classKind_inj H.sound H.sigs.data H.prog.data H.eqk H.inj hk hcl), rfl⟩
  obtain ⟨r, r', N, h1, h2, h3, h4, h5⟩ :=
    LamSrc.capTm_holds H.sound H.typing H.res H.logos H.sigs H.prog H.apps H.back H.inj H.keys H.wf H.calls H.names hv 20 hval hq
  exact ⟨r, r', N, h1, h2, h3, h4, fun E hE => h5 E hE N le_rfl⟩

theorem LamSrc.capVar_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] {L : Link} [CloOk R L] {G : Graph}
    [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel} {N : List NamedSrc} {bs : List Binding} (H : CapHyps O R L G Pl D S N bs M)
    {Ts : List Ty} {U : Ty} {i : Nat} {s : LamSrc} (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {u : SmtTerm} (hs : s.Coded R L O D bs M u) {c : Expr} (hc : c ∈ s.letBodies R L Ts)
    {s' : LamSrc} (h : s.capVar R L D Ts U i c = some s') : s'.Coded R L O D bs M u ∧ s'.h = s.h := by
  unfold LamSrc.letBodies at hc
  split at hc
  · cases hc
  replace hc := (List.mem_filter.mp hc).1
  unfold LamSrc.capVar at h
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  swap
  · cases h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  obtain ⟨hcl, hok⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨T, hk, hcap⟩ := (Option.any_eq_true ..).mp hok
  refine ⟨hs.capture H.sound H.typing H.dec H.res hT hc hk hcap (fun w v hv => ?_)
    (classKind_inj H.sound H.sigs.data H.prog.data H.eqk H.inj hk hcl), rfl⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv p hp
  exact ⟨w p, v p, 1, h1, h2, h3, h4, fun E hE => by
    rw [eval, env_vars, hE p hp (by simp [occurs_free])]⟩

theorem LamSrc.capApps_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] {L : Link} [CloOk R L] {G : Graph}
    [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel} {N : List NamedSrc} {bs : List Binding} (H : CapHyps O R L G Pl D S N bs M)
    {ok : SmtTerm → Bool} {big : CapMode} {Ts : List Ty} {U : Ty} {u : SmtTerm} : ∀ (n : Nat) {s : LamSrc},
    L.appTy R s.h = some (.FunctionType Ts U) → s.Coded R L O D bs M u → ∀ {q : List SmtTerm × LamSrc},
      s.capApps R L D S N ok big Ts U n = some q → (∀ t ∈ q.1, MetBy (Called G O Pl D S M) M t) → q.2.Coded R L O D bs M u
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, s, hT, hs, q, h, hq => by
    unfold LamSrc.capApps at h
    obtain ⟨q0, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have key : (∀ t ∈ q0.1, MetBy (Called G O Pl D S M) M t) → q0.2.Coded R L O D bs M u ∧ q0.2.h = s.h := fun hq0 => by
      cases hx : (s.bodies R L Ts).findSome? (s.capApp R L D S N ok big Ts U n) with
      | some q1 =>
        rw [hx] at hf
        cases hf
        have hf := hx
        obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hf
        exact LamSrc.capApp_coded H hT hs hc h hq0
      | none =>
        rw [hx] at hf
        dsimp only [Option.orElse] at hf
        obtain ⟨s', hf2, rfl⟩ := Option.map_eq_some_iff.mp hf
        obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hf2
        exact LamSrc.capVar_coded H hT hs hc h
    cases hr : LamSrc.capApps R L D S N ok big Ts U n q0.2 with
    | some r =>
      simp only [hr] at hq ⊢
      obtain ⟨h1, h2⟩ := key fun t ht => hq t (List.mem_append_left _ ht)
      exact LamSrc.capApps_coded H n (h2 ▸ hT) h1 hr fun t ht => hq t (List.mem_append_right _ ht)
    | none =>
      simp only [hr] at hq ⊢
      exact (key hq).1

theorem LamSrc.termLifts_coded {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L] {D : List Data} (hD : DataOk D)
    (hty : LogosTyping) {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s : LamSrc} {u : SmtTerm}
    (hs : s.Coded R L O D bs M u) {s' : LamSrc} (h : s' ∈ s.termLifts R L) : s'.Coded R L O D bs M u ∧ s'.h = s.h := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hp with hp | hp
  · refine ⟨LamSrc.lifts_coded hO hTW hD hty hw hs hp, ?_⟩
    unfold LamSrc.lifts at hp
    split at hp
    swap
    · cases hp
    split at hp
    swap
    · cases hp
    obtain ⟨c, -, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    swap
    · cases hp
    cases hp
    rfl
  · refine ⟨hs.nestLifts hO hTW hR hD hty hw hp, ?_⟩
    unfold LamSrc.nestLifts at hp
    split at hp
    swap
    · cases hp
    obtain ⟨c, -, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · cases hp
    split at hp
    swap
    · cases hp
    cases hp
    rfl

/-- **The lambdas that capture the values of the applications have the code of the lambda**, where evaluation goes through
these applications. -/
theorem LamSrc.captured_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    {L : Link} [CloOk R L] {G : Graph} [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel}
    {N : List NamedSrc} {bs : List Binding} (H : CapHyps O R L G Pl D S N bs M) {ok : SmtTerm → Bool} {u : SmtTerm} {s : LamSrc}
    (hs : s.Coded R L O D bs M u) {q : List SmtTerm × LamSrc} (hq : q ∈ s.captured R L D S N ok)
    (hc : ∀ t ∈ q.1, MetBy (Called G O Pl D S M) M t) : q.2.Coded R L O D bs M u := by
  unfold LamSrc.captured at hq
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  split at hq
  swap
  · cases hq
  obtain ⟨big, -, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s0, h0, hq'⟩ := List.mem_filterMap.mp hq
  rcases List.mem_cons.mp h0 with rfl | h0
  · exact LamSrc.capApps_coded H 100 hT hs hq' hc
  · have h := LamSrc.termLifts_coded H.sound H.typing H.res H.sigs.data H.logos H.wf hs h0
    exact LamSrc.capApps_coded H 100 (h.2 ▸ hT) h.1 hq' hc

end

/-! ## The clauses of the query -/

/-- The lambda that `n` names with those that capture the values of its body, where the link accepts it: whether
it needs calls or is one of `LamSrc.captured`, and the terms of the calls that the values are of. -/
def refCaps (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (ok : SmtTerm → Bool) (n : LamRef) :
    List (Bool × List SmtTerm × LamSrc) :=
  match letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n with
  | some s => if (srcOkC R r L n && n.calls.all (!isTest ·)) && (s.okB && !L.jfTy (erase (L.dTy R s.h))) then
      ((s :: s.termLifts R L).map fun s => (!n.calls.isEmpty, n.calls, s)) ++
        (s.captured R L (dataOf r) (sigsR r) Ns ok).map fun q => (true, n.calls ++ q.1, q.2) else []
  | none => []

/-- The term `t` with the definitions of `ds` in the places of the constants that they define, in the arguments of calls and of
operators. -/
def putDefs (ds : List (SmtTerm × SmtTerm)) : SmtTerm → SmtTerm
  | .Apply f a => if plainHead f then .Apply (match f with
      | .Apply _ _ => putDefs ds f
      | f => f) (putDefs ds a) else .Apply f a
  | .plus a b => .plus (putDefs ds a) (putDefs ds b)
  | .neg a b => .neg (putDefs ds a) (putDefs ds b)
  | .mult a b => .mult (putDefs ds a) (putDefs ds b)
  | .eq a b => .eq (putDefs ds a) (putDefs ds b)
  | .lt a b => .lt (putDefs ds a) (putDefs ds b)
  | .leq a b => .leq (putDefs ds a) (putDefs ds b)
  | .gt a b => .gt (putDefs ds a) (putDefs ds b)
  | .geq a b => .geq (putDefs ds a) (putDefs ds b)
  | .and a b => .and (putDefs ds a) (putDefs ds b)
  | .or a b => .or (putDefs ds a) (putDefs ds b)
  | .not a => .not (putDefs ds a)
  | .ite a b c => .ite (putDefs ds a) (putDefs ds b) (putDefs ds c)
  | .select a b => .select (putDefs ds a) (putDefs ds b)
  | .store a b c => .store (putDefs ds a) (putDefs ds b) (putDefs ds c)
  | t => match ds.find? fun d => decide (d.1 = t) && valueSortB d.2 with
    | some d => d.2
    | none => t

/-- The calls `J` with the definitions of `ds` of their arguments in place (`putDefs`), each where these definitions hold. -/
def putDefCalls (tups : List native_String) (ds : List (SmtTerm × SmtTerm)) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  J.filterMap fun q =>
    let us := smtArgs q.2
    let ds := (us.flatMap (defsIn tups ds 1000)).dedup
    if ds.isEmpty then none else
      some (ds.foldr defGuard q.1,
        spine (smtHead q.2) (us.map fun u => ds.foldl (fun u _ => putDefs ds u) u))

/-- The conditions of the calls `J` under which evaluation goes through all of the terms `ts`: one for each, which is the
term itself for a test of a constructor. -/
def callGuards (J : List (SmtTerm × SmtTerm)) : List SmtTerm → List (List SmtTerm)
  | [] => [[]]
  | t :: ts =>
    let gs := ((J.filter fun q => decide (q.2 = t)).map Prod.fst).eraseDups
    let gs := if isTest t then [t] else if gs.contains (.Boolean true) then [.Boolean true] else gs
    gs.flatMap fun g => (callGuards J ts).map (g :: ·)

/-- The readings of the lambda `n` with the values that it captures, those of the terms of `calls`: also of fields that
only some constructors have, and without these. -/
def capRefs (R : InputRead) (r : TermSteps) (L : Link) (Ns : List NamedSrc) (calls : List SmtTerm) (n : LamRef) :
    List (Bool × List SmtTerm × LamSrc) :=
  let l := refCaps R r L Ns (fun t => isTest t || calls.contains t) n
  if l.any fun q => q.2.1.any isTest then l ++ refCaps R r L Ns calls.contains n else l

theorem capRefs_mem {R : InputRead} {r : TermSteps} {L : Link} {Ns : List NamedSrc} {calls : List SmtTerm} {n : LamRef}
    {q : Bool × List SmtTerm × LamSrc} (h : q ∈ capRefs R r L Ns calls n) : ∃ ok, q ∈ refCaps R r L Ns ok n := by
  unfold capRefs at h
  dsimp only at h
  split at h
  · exact (List.mem_append.mp h).elim (⟨_, ·⟩) (⟨_, ·⟩)
  · exact ⟨_, h⟩

/-- The equalities of the lambdas `ns1` with the function values that they only apply, and with the lambdas `ns2`, where
one captures the values of applications (`LamSrc.captured`): evaluation goes through these, by the calls `J`. -/
def capClauses (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) (ns1 ns2 : List (LamName LamRef)) :
    List SmtTerm :=
  let calls := J.map Prod.snd
  let Ns := namedSrcs R r L
  let imp (gs : List SmtTerm) (c : SmtTerm) := impAll (gs.filter (· ≠ .Boolean true)) c
  let l1 := ns1.map fun n => (n, capRefs R r L Ns calls n.ref)
  let l2 := ns2.map fun n => (n, capRefs R r L Ns calls n.ref)
  ((l1.flatMap fun (n, l) => l.flatMap fun (cap, ts, s) => if !cap then [] else
      (s.etas R L).flatMap fun t => (callGuards J ts).map fun gs => imp (n.guard :: gs) (.eq n.code t)) ++
    l1.flatMap fun (n1, l1) => l2.flatMap fun (n2, l2) => if n1.code = n2.code then [] else
      l1.flatMap fun (cap1, ts1, s1) => l2.flatMap fun (cap2, ts2, s2) => if !cap1 && !cap2 then [] else
        (srcPairs R L (dataOf r) (LamSrc.bodies R L) s1 s2).flatMap fun ps =>
          (callGuards J (ts1 ++ ts2)).flatMap fun gs =>
            let gs := n1.guard :: n2.guard :: gs ++ (ps.filter fun t => t.1 ≠ t.2).map fun t => .eq t.1 t.2
            [imp gs (.eq n1.code n2.code), imp gs (.eq n2.code n1.code)]).eraseDups.filter
    fun c => decide (__smtx_typeof c = .Bool)

/-- The lambdas `ns`, where they capture the values of applications that `P` holds of, have the codes of the function values
that they only apply, and are equal where the terms that they capture are. -/
def CapsEq (R : InputRead) (r : TermSteps) (L : Link) (ns : List (LamName LamRef)) (P : SmtTerm → Prop) (M : SmtModel) :
    Prop :=
  ∀ ok, ∀ n1 ∈ ns, __smtx_model_eval M n1.guard = SmtValue.Boolean true →
    ∀ q1 ∈ refCaps R r L (namedSrcs R r L) ok n1.ref, (∀ t ∈ q1.2.1, MetBy P M t) →
      (∀ t ∈ q1.2.2.etas R L, __smtx_model_eval M n1.code = __smtx_model_eval M t) ∧
      ∀ n2 ∈ ns, __smtx_model_eval M n2.guard = SmtValue.Boolean true →
        ∀ ok2, ∀ q2 ∈ refCaps R r L (namedSrcs R r L) ok2 n2.ref, (∀ t ∈ q2.2.1, MetBy P M t) →
          ∀ ts ∈ srcPairs R L (dataOf r) (LamSrc.bodies R L) q1.2.2 q2.2.2,
            (∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) → __smtx_model_eval M t.1 = __smtx_model_eval M t.2) →
              __smtx_model_eval M n1.code = __smtx_model_eval M n2.code

theorem putDefs_eval (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {ds : List (SmtTerm × SmtTerm)}
    (h : ∀ d ∈ ds, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) (t : SmtTerm) :
    __smtx_model_eval M (putDefs ds t) = __smtx_model_eval M t := by
  have hd : ∀ t, __smtx_model_eval M (match ds.find? fun d => decide (d.1 = t) && valueSortB d.2 with
      | some d => d.2
      | none => t) = __smtx_model_eval M t := fun t => by
    split
    · next d hf =>
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [← hp.1, eval_eq_true_eq (h d (List.mem_of_find?_eq_some hf)) (ne_regLan_of_valueSortB hty hw hp.2)]
    · rfl
  have ih : ∀ u, sizeOf u < sizeOf t → __smtx_model_eval M (putDefs ds u) = __smtx_model_eval M u :=
    fun u _ => putDefs_eval hty hw h u
  cases t
  case Apply f a =>
    have iha := ih a (by simp)
    have ihf := ih f (by simp; omega)
    unfold putDefs
    split
    · next hp =>
      rw [eval_apply_plain M hp]
      split
      · next f1 f2 =>
        rw [eval_apply_plain M (by unfold putDefs; split <;> rfl), iha, ihf]
      · rw [eval_apply_plain M hp, iha]
    · rfl
  case ite a b c | store a b c =>
    simp only [putDefs, __smtx_model_eval, ih a (by simp; omega), ih b (by simp; omega), ih c (by simp)]
  case plus a b | neg a b | mult a b | eq a b | lt a b | leq a b | gt a b | geq a b | and a b | or a b | select a b =>
    simp only [putDefs, __smtx_model_eval, ih a (by simp; omega), ih b (by simp)]
  case not a => simp only [putDefs, __smtx_model_eval, ih a (by simp)]
  all_goals exact hd _
termination_by t

theorem putDefCalls_called [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} (hty : LogosTyping)
    {M : SmtModel} (hw : model_wf M) {tups : List native_String} {ds J : List (SmtTerm × SmtTerm)}
    (hJ : ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → Called G O P D S M q.2) :
    ∀ q ∈ J ++ putDefCalls tups ds J, __smtx_model_eval M q.1 = SmtValue.Boolean true → Called G O P D S M q.2 := by
  intro q hq hg
  rcases List.mem_append.mp hq with hq | hq
  · exact hJ q hq hg
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  · cases hq
  cases hq
  generalize ((smtArgs p.2).flatMap (defsIn tups ds 1000)).dedup = es at hg ⊢
  obtain ⟨hes, hg⟩ := guard_defs hg
  obtain ⟨s, hs, us, vs, he, hv, hT, hr⟩ := hJ p hp hg
  rw [he, smtHead_uconst_spine, smtArgs_uconst_spine]
  refine ⟨s, hs, _, vs, rfl, ?_, hT, hr⟩
  rw [List.map_map, ← hv]
  refine List.map_congr_left fun u _ => ?_
  have key : ∀ (ls : List (SmtTerm × SmtTerm)) u,
      __smtx_model_eval M (ls.foldl (fun u _ => putDefs es u) u) = __smtx_model_eval M u := by
    intro ls
    induction ls with
    | nil => exact fun _ => rfl
    | cons _ ls ih => exact fun u => by rw [List.foldl_cons, ih, putDefs_eval hty hw hes]
  exact key es u

omit [ByResults] in
theorem callGuards_mem {J : List (SmtTerm × SmtTerm)} {M : SmtModel} {P : SmtTerm → Prop}
    (hJ : ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → P q.2) : ∀ {ts gs : List SmtTerm},
    gs ∈ callGuards J ts → (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) → ∀ t ∈ ts, MetBy P M t
  | t :: ts, gs, h, hg, t', ht => by
    simp only [callGuards, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, hm, gs, hgs, rfl⟩ := h
    rcases List.mem_cons.mp ht with rfl | ht
    · unfold MetBy
      split at hm
      · next ht =>
        simp only [ht, ite_true]
        rw [← List.mem_singleton.mp hm]
        exact hg _ (.head _)
      next ht =>
      simp only [ht, Bool.false_eq_true, ite_false]
      have hm : g ∈ ((J.filter fun q => decide (q.2 = t')).map Prod.fst).eraseDups := by
        split at hm
        · next h => rw [List.mem_singleton.mp hm]; simpa using h
        · exact hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
      obtain ⟨hq, he⟩ := List.mem_filter.mp hq
      exact of_decide_eq_true he ▸ hJ q hq (hg _ (.head _))
    · exact callGuards_mem hJ hgs (fun g h => hg g (.tail _ h)) _ ht

theorem capClauses_hold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel} (hw : model_wf M)
    {J : List (SmtTerm × SmtTerm)} {ns ns1 ns2 : List (LamName LamRef)} {P : SmtTerm → Prop} (h : CapsEq R r L ns P M)
    (hJ : ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → P q.2) (h1 : ∀ n ∈ ns1, n ∈ ns) (h2 : ∀ n ∈ ns2, n ∈ ns) :
    ∀ c ∈ capClauses R r L J ns1 ns2, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  have himp : ∀ {gs : List SmtTerm} {c : SmtTerm}, __smtx_typeof (impAll (gs.filter (· ≠ .Boolean true)) c) = .Bool →
      ((∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) → __smtx_model_eval M c = SmtValue.Boolean true) →
      __smtx_model_eval M (impAll (gs.filter (· ≠ .Boolean true)) c) = SmtValue.Boolean true := fun hb h =>
    eval_impAll hty hw hb fun hg => h fun g hm => by
      by_cases he : g = .Boolean true
      · rw [he]; simp [__smtx_model_eval]
      · exact hg g (List.mem_filter.mpr ⟨hm, by simpa using he⟩)
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  have hb := of_decide_eq_true hb
  rcases List.mem_append.mp (List.mem_eraseDups.mp hc) with hc | hc
  · obtain ⟨_, hm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨cap, ts, s⟩, hs, hc⟩ := List.mem_flatMap.mp hc
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨gs, hgs, rfl⟩ := List.mem_map.mp hc
    obtain ⟨ok, hs⟩ := capRefs_mem hs
    refine himp hb fun hg => eval_eq_of_eq ((h ok n (h1 n hn) (hg _ (.head _)) _ hs ?_).1 t ht)
    exact callGuards_mem hJ hgs fun g h => hg g (.tail _ h)
  · obtain ⟨_, hm1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n1, hn1, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨_, hm2, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n2, hn2, rfl⟩ := List.mem_map.mp hm2
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨⟨cap1, ts1, s1⟩, hs1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨cap2, ts2, s2⟩, hs2, hc⟩ := List.mem_flatMap.mp hc
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨ok1, hs1⟩ := capRefs_mem hs1
    obtain ⟨ok2, hs2⟩ := capRefs_mem hs2
    obtain ⟨ps, hps, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨gs, hgs, hc⟩ := List.mem_flatMap.mp hc
    have key : (∀ g ∈ n1.guard :: n2.guard :: gs ++ (ps.filter fun t => t.1 ≠ t.2).map fun t => SmtTerm.eq t.1 t.2,
        __smtx_model_eval M g = SmtValue.Boolean true) → __smtx_model_eval M n1.code = __smtx_model_eval M n2.code := by
      intro hg
      have hP := callGuards_mem hJ hgs fun g h => hg g (List.mem_append_left _ (.tail _ (.tail _ h)))
      refine (h ok1 n1 (h1 n1 hn1) (hg _ (.head _)) _ hs1 fun t ht => hP t (List.mem_append_left _ ht)).2 n2 (h2 n2 hn2)
        (hg _ (.tail _ (.head _))) ok2 _ hs2 (fun t ht => hP t (List.mem_append_right _ ht)) ps hps fun t ht hr => ?_
      by_cases he : t.1 = t.2
      · rw [he]
      · exact eval_eq_true_eq
          (hg _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, by simpa using he⟩)))) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact himp hb fun hg => eval_eq_of_eq (key hg)
    · exact himp hb fun hg => eval_eq_of_eq (key hg).symm

theorem termLifts_interps (R : InputRead) (is : List Interpretation) (L : Link) (s : LamSrc) :
    s.termLifts { R with interps := is } L = s.termLifts R L := by
  simp only [LamSrc.termLifts, lifts_interps, nestLifts_interps]

theorem classKind_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    classKind { R with interps := is } L = classKind R L := by
  funext D k ty
  simp only [classKind, partKind, heldKind, capDTy_interps, cloK_interps, perTy_interps, classOk_interps]
  rfl

theorem captured_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data) (S : List Sig)
    (N : List NamedSrc) (ok : SmtTerm → Bool) : LamSrc.captured { R with interps := is } L D S N ok = LamSrc.captured R L D S N ok := by
  have hsl : selTm { R with interps := is } L = selTm R L := rfl
  have hap : appTm { R with interps := is } L = appTm R L := rfl
  have hcl := callTm_interps R is L
  have had : adtTm { R with interps := is } L = adtTm R L := rfl
  have his : isTm { R with interps := is } L = isTm R L := rfl
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := ops_congr (R := R) (R' := { R with interps := is }) (L := L) rfl rfl rfl
  have hlm : lamTm { R with interps := is } L = lamTm R L := by
    funext D N s ps b
    simp only [lamTm, capCtx, capKTy_interps]
    rfl
  have hvl : ∀ big s, LamSrc.valOf { R with interps := is } L D S N big s = LamSrc.valOf R L D S N big s := fun big s => by
    have ht : ∀ n s, LamSrc.capTm { R with interps := is } L D S N s n = LamSrc.capTm R L D S N s n := fun n => by
      induction n with
      | zero => intro s; rfl
      | succ n ih => intro s; funext e; cases e <;> simp only [LamSrc.capTm, ih, hap, hcl, hsl, had, his, hlm, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8]
    funext e
    simp only [LamSrc.valOf, ht, classKind_interps]
  have hc : cutAppAt { R with interps := is } L D S N ok = cutAppAt R L D S N ok := by
    funext big s h k
    induction k with
    | zero => funext e; cases e <;> simp only [cutAppAt, cutHere, hvl]
    | succ k ih => funext e; cases e <;> simp only [cutAppAt, cutHere, hvl, ih]
  have hk := capKTy_interps R is L
  have hO : captureOk { R with interps := is } L = captureOk R L := by
    funext s s' h z T t e0 Ts U c
    simp only [captureOk, capCtx, hk]
    rfl
  have h0 : ∀ big Ts U, LamSrc.capApp { R with interps := is } L D S N ok big Ts U = LamSrc.capApp R L D S N ok big Ts U := by
    intro big Ts U
    funext i s c
    simp only [LamSrc.capApp, cutApp, hc, hvl, hO, hk]
  have hlb : ∀ s : LamSrc, s.letBodies { R with interps := is } L = s.letBodies R L := fun s => by
    funext Ts
    simp only [LamSrc.letBodies, bodiesBy_interps, facts_interps, tys_interps]
  have h1 : ∀ Ts U, LamSrc.capVar { R with interps := is } L D Ts U = LamSrc.capVar R L D Ts U := by
    intro Ts U
    funext i s c
    simp only [LamSrc.capVar, hO, hk, classKind_interps]
  have h : ∀ big Ts U n s, LamSrc.capApps { R with interps := is } L D S N ok big Ts U n s = LamSrc.capApps R L D S N ok big Ts U n s := by
    intro big Ts U n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [LamSrc.capApps, bodies_interps, ih, h0, hlb, h1]
  funext s
  simp only [LamSrc.captured, termLifts_interps, h]
  rfl

theorem capClauses_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    capClauses { R with interps := is } r L = capClauses R r L := by
  have h : refCaps { R with interps := is } r L = refCaps R r L := by
    funext Ns ok n
    have h1 : letSrc? { R with interps := is } L = letSrc? R L := by funext D Γ n; cases n <;> rfl
    simp only [refCaps, h1, srcOkC_interps, captured_interps, termLifts_interps]
    rfl
  have h2 : ∀ s : LamSrc, s.etas { R with interps := is } L = s.etas R L := fun s => by
    simp only [LamSrc.etas, bodies_interps]
    rfl
  have h3 : namedSrcs { R with interps := is } r L = namedSrcs R r L := by
    have h4 : srcOk2 { R with interps := is } r L = srcOk2 R r L := by
      funext n
      simp only [srcOk2_interps]
    simp only [namedSrcs, h4, lamSrc_interps, lamNames_interps]
  funext J ns1 ns2
  simp only [capClauses, capRefs, h, h2, h3, bodies_interps, srcPairs_interps]

theorem captured_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R = L.instTargs R) (h4 : capDTy R L' = capDTy R L)
    (h5 : L'.appTy R = L.appTy R) (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R)
    (ha : (L'.sig R).apps = (L.sig R).apps) (he : (L'.sig R).eqSorts = (L.sig R).eqSorts)
    (hq : (L'.sig R).clSorts = (L.sig R).clSorts) (hu : (L'.sig R).funs = (L.sig R).funs)
    (hck : cloK R L' = cloK R L) (hco : L'.classOk R = L.classOk R) (hi : L'.callInsts = L.callInsts) (hoo : L'.looseLets = L.looseLets)
    (hQ : L'.quots = L.quots) :
    LamSrc.bodies R L' = LamSrc.bodies R L ∧ LamSrc.termLifts R L' = LamSrc.termLifts R L ∧
      LamSrc.captured R L' = LamSrc.captured R L := by
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  have hb : LamSrc.bodies R L' = LamSrc.bodies R L := by
    funext s Ts
    simp only [LamSrc.bodies, hf, LamSrc.tys, h4]
  have hc : ∀ s Ts U, LamSrc.typedB s R L' Ts U = LamSrc.typedB s R L Ts U := fun s Ts U => by
    simp only [LamSrc.typedB, LamSrc.ctx, h4]
  have ho : ∀ t s Ts U c, Template.ok t R L' s Ts U c = Template.ok t R L s Ts U c := fun t s Ts U c => by
    simp only [Template.ok, hc]
  have hl : LamSrc.termLifts R L' = LamSrc.termLifts R L := by
    funext s
    simp only [LamSrc.termLifts, LamSrc.lifts, hb, h5, ho, nestLifts_congr h1 h2 h3 h4 h5]
  have hk : capKTy R L' = capKTy R L := by
    funext k
    simp only [capKTy, h4]
  have hK : classKind R L' = classKind R L := by
    funext D k ty
    simp only [classKind, partKind, heldKind, h4, h6, h7, he, hq, hck, hco]
  have hap : appTm R L' = appTm R L := by
    funext D S f as
    simp only [appTm, ha]
  have hcb := callBack_congr h4 hoo
  have hcl : callTm R L' = callTm R L := by
    funext D S f θ as
    simp only [callTm, hu, hi, hcb]
  have hsl : selTm R L' = selTm R L := by
    funext D t f
    simp only [selTm, fieldTm, h1, h2, h3]
  have his : isTm R L' = isTm R L := by
    funext D a c
    simp only [isTm, h1, h2, show (L'.sig R).dtargs = (L.sig R).dtargs from h3]
  have had : adtTm R L' = adtTm R L := by
    funext D c tps as
    simp only [adtTm, h1, h2]
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := ops_congr (R := R) (R' := R) (L := L) (L' := L') hQ he hq
  have hlm : lamTm R L' = lamTm R L := by
    funext D N s ps b
    simp only [lamTm, capCtx, hk, h5, h6, h7]
    rfl
  have hvl : ∀ D S N big s, LamSrc.valOf R L' D S N big s = LamSrc.valOf R L D S N big s := fun D S N big s => by
    have ht : ∀ n s, LamSrc.capTm R L' D S N s n = LamSrc.capTm R L D S N s n := fun n => by
      induction n with
      | zero => intro s; rfl
      | succ n ih => intro s; funext e; cases e <;> simp only [LamSrc.capTm, ih, hap, hcl, hsl, had, his, hlm, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8]
    funext e
    simp only [LamSrc.valOf, ht, hK]
  have hO : captureOk R L' = captureOk R L := by
    funext s s' h z T t e0 Ts U c
    simp only [captureOk, hc, capCtx, hk]
  have hA : ∀ D S N ok big Ts U n s, LamSrc.capApps R L' D S N ok big Ts U n s = LamSrc.capApps R L D S N ok big Ts U n s := by
    intro D S N ok big Ts U n
    have hcut : cutAppAt R L' D S N ok = cutAppAt R L D S N ok := by
      funext big s h k
      induction k with
      | zero => funext e; cases e <;> simp only [cutAppAt, cutHere, hvl]
      | succ k ih => funext e; cases e <;> simp only [cutAppAt, cutHere, hvl, ih]
    have h0 : LamSrc.capApp R L' D S N ok big Ts U = LamSrc.capApp R L D S N ok big Ts U := by
      funext i s c
      simp only [LamSrc.capApp, cutApp, hcut, hvl, hk, hO]
    have h1 : LamSrc.capVar R L' D Ts U = LamSrc.capVar R L D Ts U := by
      funext i s c
      simp only [LamSrc.capVar, hO, hk, hK]
    have hlb : ∀ s : LamSrc, s.letBodies R L' = s.letBodies R L := fun s => by
      funext Ts
      simp only [LamSrc.letBodies, hf, LamSrc.tys, h4]
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [LamSrc.capApps, hb, h0, ih, h1, hlb]
  refine ⟨hb, hl, ?_⟩
  funext D S N ok s
  simp only [LamSrc.captured, h5, h6, h7, hl, hA]

/-- The query counts the lowered keys of maps as infinite where the input does. -/
theorem keysInf_link [inst : Inox.Bridge.FunTyping] {R : InputRead} {r : TermSteps} {L : Link} (hlink : linkCheck R r L = true) :
    (L.sig R).cmap.KeysInfIn (linkProgram R r L) := by
  have hlink := linkCheckAt_accepted hlink
  have hw : wrapKeysCheck L (linkProgram R r L) =
      wrapKeysCheck (L.accepted R r) (linkProgram R r (L.accepted R r)) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  refine LSig.keysInfIn_cmap fun _ hs => noCount_wrapKeys (hw.trans ?_) hs []
  generalize L.accepted R r = L at hlink
  unfold linkCheckAt linkCheckWith linkCheckOn at hlink
  simp only [Bool.and_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hw⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  exact wrapLinkCheck.keys (by simpa only [wrapLinkCheck, Bool.and_eq_true] using hw)

/-- The calls of the query of the functions of the input have values only where those of the input have some. -/
theorem link_callsBack [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    {r : TermSteps} {L : Link} [CloOk R L] {G : Graph} [G.Reads] [G.Unfolds] (hTr : LinkTruth O R r L G) :
    CallsBack O R L G (linkProgram R r L) := by
  intro f g ks k o hf θ hb hθ ids hids vs ws bs hbs hl2 hvs hvks m q hq
  subst hids
  simp only [callBack, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with (⟨⟨⟨htot, hks⟩, hll⟩, hpa⟩ | hb) | hb
  · exact def_call_back hO hRsp hTW hTr htot hks hpa hll (assumesQD_of htot hks hpa)
      (assumesQDL_of htot hks hpa) hf hθ (argIds_nodup _) (argIds_length _) hbs hl2 hvs hvks hq
  all_goals
    obtain ⟨n, a, ha⟩ := (by
      first | exact callValued_ok hO hTW hb hvs hbs | exact callContract_ok hO hRsp hTW hit hb hvs hbs :
        ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ ((argIds ks.length).map .Variable)) = .Ok a)
    obtain ⟨hh, m', q', hq', hvk⟩ := def_call_has hO hRsp hTW hTr hf hθ (argIds_nodup _) (argIds_length _) hbs hl2 hvs
      hvks ha
    have h1 := (Inox.FMono.fcall_mono_all hO (Int.le_max_left m m') g [] [] ws).ok hq
    rw [(Inox.FMono.fcall_mono_all hO (Int.le_max_right m m') g [] [] ws).ok hq'] at h1
    cases h1
    exact ⟨n, a, ha, hh, hvk⟩

/-- `link_callsBack`, for the link with the lambdas that the query names. -/
theorem lamsLinked_callsBack [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    {r : TermSteps} {L0 L : Link} [hcl : CloOk R L] {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs) (hTr : LinkTruth O R r L0 G) : CallsBack O R L G (linkProgram R r L0) := by
  have hc : CloOk R L0 := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact ⟨hcl.clo⟩
    · exact ⟨hcl.clo⟩
  have hb : callBack R L = callBack R L0 := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact callBack_congr rfl rfl
    · exact callBack_congr rfl rfl
  have h : CallsBack O R L0 G (linkProgram R r L0) := link_callsBack hO hRsp hTW hit hTr
  unfold CallsBack at h ⊢
  rw [hb]
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · exact @h
  · exact @h

/-- **The lambdas that the query names, where they capture the values of applications that evaluation goes through, have the
codes of the function values that they only apply, and are equal where what they capture is**, in the models that agree with
the graph of the link. -/
theorem lamNames_caps [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    (hR : ByResults.on → ResultsOk O R.program) {r : TermSteps} {L0 L : Link} [CloOk R L]
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs) (hTr : LinkTruth O R r L0 G)
    (hInj : ∀ c θ d θ' c', (L0.sig R).cmap c θ = some c' → (L0.sig R).cmap d θ' = some c' → c = d)
    (hKi : (L0.sig R).cmap.KeysInfIn (linkProgram R r L0))
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] (C : List SmtTerm) :
    CapsEq R r L0 (lamNamesOf R r L0 C) (Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M) M := by
  have hB' : CallsBack O R L G (linkProgram R r L0) := lamsLinked_callsBack hO hRsp hTW hit hL hTr
  have hInj : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact hInj
  have hKi : (L.sig R).cmap.KeysInfIn (linkProgram R r L0) := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact hKi
  have hN : ∀ n ∈ namedSrcs R r L0, n.src.okB = true ∧ (__smtx_model_eval M n.name.guard = .Boolean true →
      n.src.At R L O (dataOf r) bs M n.name.code) := by
    intro n hn
    obtain ⟨n, hm, hn⟩ := List.mem_filterMap.mp hn
    rw [Option.ite_none_right_eq_some] at hn
    obtain ⟨hk, hn⟩ := hn
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨hs, hok⟩ := Option.filter_eq_some_iff.mp hs
    have hs : lamSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref = some s := by
      rw [← hs]
      obtain ⟨_, rfl | rfl⟩ := hL.link <;> cases n.ref <;> rfl
    exact ⟨hok, fun hg => lamNames_at hO hL hty hS hP hbs hEnv hw hcalls hV C n (List.mem_append_left _ hm) hg (srcOk2_ok hk).1
      (srcOk2_ok hk).2 s hs hok⟩
  have H : CapHyps O R L G (linkProgram R r L0) (dataOf r) (sigsR r) (namedSrcs R r L0) bs M :=
    ⟨hO, hTW, decides hO hRsp hTW.toAnswered _, hR, hty, hw, hS, hP, hL.apps, hB', hL.sim.eqk, hInj, hKi, hcalls, hN⟩
  obtain ⟨hB, hLi, hC⟩ : LamSrc.bodies R L = LamSrc.bodies R L0 ∧ LamSrc.termLifts R L = LamSrc.termLifts R L0 ∧
      LamSrc.captured R L = LamSrc.captured R L0 := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> refine captured_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (cloK_congr (fun _ => rfl) rfl rfl rfl) ?_ ?_ ?_ ?_ <;> rfl
  obtain ⟨hAT, hJF, hDT, hLS⟩ : L.appTy R = L0.appTy R ∧ L.jfTy = L0.jfTy ∧ L.dTy R = L0.dTy R ∧
      ∀ Γ n, letSrc? R L (dataOf r) Γ n = letSrc? R L0 (dataOf r) Γ n := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact ⟨rfl, rfl, rfl, fun Γ n => by cases n <;> rfl⟩
  have hE : LamSrc.etas R L0 = LamSrc.etas R L := by
    funext s
    have : s.etaOf R L = s.etaOf R L0 := by
      funext c
      simp only [LamSrc.etaOf, hDT]
    simp only [LamSrc.etas, hB, hAT, hJF, hDT, this]
  have hSP : srcPairs R L0 (dataOf r) = srcPairs R L (dataOf r) := by
    funext B s1 s2
    simp only [srcPairs, hAT, hJF, hDT]
  have key : ∀ ok, ∀ n ∈ lamNamesOf R r L0 C, __smtx_model_eval M n.guard = SmtValue.Boolean true →
      ∀ q ∈ refCaps R r L0 (namedSrcs R r L0) ok n.ref, (∀ t ∈ q.2.1, MetBy (Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M) M t) →
        q.2.2.Coded R L O (dataOf r) bs M n.code := by
    intro ok n hn hg q hq hc
    unfold refCaps at hq
    split at hq
    swap
    · cases hq
    next s hs =>
    split at hq
    swap
    · cases hq
    next hb =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨⟨h2, hnt⟩, ok, hj⟩ := hb
    have hc1 : ∀ c ∈ n.ref.calls, c ∈ q.2.1 := by
      rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq
      · exact fun _ h => h
      · exact fun _ h => List.mem_append_left _ h
    have hc0 := lamNames_coded hO hRsp hTW hL hty hS hP hbs hEnv hw hcalls hV C n hn hg h2 (fun c h => ⟨hB', by
        have h1 := hc c (hc1 c h)
        have h2 : isTest c = false := by simpa using List.all_eq_true.mp hnt c h
        simpa [MetBy, h2] using h1⟩) s
      ((hLS _ _).trans hs) ok (by rw [hJF, hDT]; exact hj)
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hc0
      · exact (LamSrc.termLifts_coded hO hTW hR hS.data hty hw hc0 (hLi ▸ hp)).1
    · exact LamSrc.captured_coded (q := p) H hc0 (hC ▸ hp) fun c h => hc c (List.mem_append_right _ h)
  intro ok n1 hn1 hg1 q1 hq1 hc1
  have k1 := key ok n1 hn1 hg1 q1 hq1 hc1
  refine ⟨fun t ht => LamSrc.etas_eq hO hTW k1 (hE ▸ ht), fun n2 hn2 hg2 ok2 q2 hq2 hc2 ts hts ht => ?_⟩
  rw [hSP, ← hB] at hts
  exact srcPairs_eq hO hTW hS.data k1 (key ok2 n2 hn2 hg2 q2 hq2 hc2) (fun _ _ _ h => h) hts ht

end Inox.Certify
