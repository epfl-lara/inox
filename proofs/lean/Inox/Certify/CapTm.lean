/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapCalls
public import Inox.Certify.LamInner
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
# The terms of the expressions that a lambda captures

A lambda captures the values of expressions of its captured variables: conditionals, constructions, tuples, and scalars of
the results of applications. In the query these are terms, of the kinds of the values of the expressions (`CapTm.Holds`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

section
variable [inst : Inox.Bridge.FunTyping]

/-! ## Conditionals -/

/-- The conditional of `c` between `a` and `b`. -/
def iteTm (c a b : CapTm) : Option CapTm :=
  if c.k.eqB .bool && a.k.eqB b.k && tyBeq a.ty b.ty then
    some ⟨a.k, a.ty, .ite c.tm a.tm b.tm, c.calls ++ a.calls ++ b.calls⟩ else none

omit [ByResults] in
theorem iteTm_calls {c a b t : CapTm} (h : iteTm c a b = some t) : t.calls = c.calls ++ a.calls ++ b.calls := by
  unfold iteTm at h
  split at h <;> cases h
  rfl

/-- **The value of a conditional.** -/
theorem iteTm_holds {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {M : SmtModel} {cs : List LiftCap}
    {w : LiftCap → Value} {tc ta tb t : CapTm} {c a b : Expr} (h : iteTm tc ta tb = some t)
    (hc : tc.Holds O R L D M cs w c) (ha : ta.Holds O R L D M cs w a) (hb : tb.Holds O R L D M cs w b) :
    t.Holds O R L D M cs w (.IfExpr c a b) := by
  unfold iteTm at h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hk, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hk
  have hkc := LK.eqB_eq _ _ hk.1.1
  have hkb := LK.eqB_eq _ _ hk.1.2
  have htb := tyBeq_eq _ _ hk.2
  obtain ⟨rc, rc', Nc, -, c2, -, c4, c5⟩ := hc.up (e' := .IfExpr c a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .IfExpr c a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨rb, rb', Nb, b1, b2, b3, b4, b5⟩ := hb.up (e' := .IfExpr c a b) fun p _ h => by simp [occurs_free, h]
  rw [hkc] at c2
  simp only [VK] at c2
  obtain ⟨⟨q, rfl⟩, rfl⟩ := c2
  rw [← hkb] at b1 b2
  rw [← htb] at b3
  cases q with
  | true =>
    refine ⟨ra, ra', max Nc Na, a1, a2, a3, ?_, fun E hE n hn => ?_⟩
    · simp only [__smtx_model_eval, c4, trV, ite_boolean, ite_true, a4]
    · simp only [max_le_iff] at hn
      simp only [eval, Inox.Semantics.eval_bool, c5 E hE n hn.1, a5 E hE n hn.2, dite_true]
  | false =>
    refine ⟨rb, rb', max Nc Nb, b1, b2, b3, ?_, fun E hE n hn => ?_⟩
    · simp only [__smtx_model_eval, c4, trV, ite_boolean, b4, Bool.false_eq_true, ite_false]
    · simp only [max_le_iff] at hn
      simp only [eval, Inox.Semantics.eval_bool, c5 E hE n hn.1, b5 E hE n hn.2, Bool.false_eq_true, dite_false]

/-! ## Constructions -/

/-- The construction of `c`, at the type arguments `tps`, of the values `as`. -/
def adtTm (R : InputRead) (L : Link) (D : List Data) (c : Id) (tps : List Ty) (as : List CapTm) : Option CapTm :=
  match (L.sig R).kinds c (erase_all tps) with
  | some (s, ks) => match L.κ.lookup (c, s) with
    | some c' => match findCtor D c' with
      | some (d, i, fs) =>
        if Inox.Closures.noInvCtor R.ctors R.sorts c && kindsEq ks (as.map CapTm.k) &&
            tysBeq (fs.map Prod.snd) (as.map CapTm.ty) then
          some ⟨.data s, .ADTType d.name [], spine (.DtCons (nm d.name) d.decl i) (as.map CapTm.tm), as.flatMap CapTm.calls⟩
        else none
      | none => none
    | none => none
  | none => none

theorem adtTm_calls {R : InputRead} {L : Link} {D : List Data} {c : Id} {tps : List Ty} {as : List CapTm} {t : CapTm}
    (h : adtTm R L D c tps as = some t) : t.calls = as.flatMap CapTm.calls := by
  unfold adtTm at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h <;> cases h
  rfl

/-- A construction of a sort without an invariant is a value. -/
theorem construct_noInv {O : Oracle} {P : Program} {c : Id} (h : Inox.Closures.noInvCtor (pCs P) (pSs P) c = true) (m : Int)
    (vars : List Binding) (tps : List Ty) (vs : List Value) : construct O P true m (.Env [] vars) c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all [] tps)) vs) := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  unfold Inox.Closures.noInvCtor at h
  rw [construct]
  simp only [pCs, pSs] at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h ⊢
    cases hs : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨_, _, inv, _⟩ := srt
      rw [hs] at h
      cases inv
      · rfl
      · simp at h
    | _ => rw [hs] at h; simp at h
  | _ => rw [hc] at h; simp at h

/-- **The value of a construction.** -/
theorem adtTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {c : Id} {tps : List Ty} {ts : List CapTm} {t : CapTm} {es : List Expr}
    (h : adtTm R L D c tps ts = some t) (hes : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    t.Holds O R L D M cs w (.ADT c tps es) := by
  unfold adtTm at h
  split at h
  swap
  · cases h
  next s ks hks =>
  split at h
  swap
  · cases h
  next c' hc =>
  split at h
  swap
  · cases h
  next d i fs hf =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hinv, hk⟩, hty⟩ := hok
  obtain rfl := kindsEq_eq hk
  have hty := tysBeq_eq _ _ hty
  obtain ⟨rs, rs', N, h1, h2, -, h4, h5, h6⟩ := capTms_vals hes
  have hcm : (L.sig R).cmap c (erase_all tps) = some c' := by
    obtain ⟨fs0, hl, hn, -, -⟩ := link_kinds_inv hks
    show L.ctorAt R c _ = some c'
    rw [ctorAt_eq hl, hn]
    exact hc
  rw [← hty] at h4
  refine ⟨.ADTV c (erase_all tps) rs, .ADTV c' [] rs', N, .data hks h1 trivial, ?_, hasV_adt hf h4, ?_, fun E hE n hn => ?_⟩
  · exact vk_adt_iff.mpr ⟨c', [], _, _, rs', rfl, hcm, hks, by rw [codesT_plain]; exact h2⟩
  · rw [eval_spine _ _ _ rfl, h5, applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike]) fun a ha => ?_]
    · simp only [trV, hf, trVs_eq, __smtx_model_eval]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨T, _, hT⟩ := forall₂_left_of_mem h4 u hu
      exact trV_ne hD hT
  · rw [eval, h6 E (fun p hp h => hE p hp (by simp [occurs_free, h])) n hn]
    simp only
    rw [construct_noInv (P := R.program) hinv, Inox.Bridge.resolve_all_empty hO]

/-! ## Tuples -/

/-- The tuple of `as`. -/
def tupTm (D : List Data) (as : List CapTm) : Option CapTm :=
  match findTuple D (trTs D (as.map CapTm.ty)) with
  | some d => some ⟨.tuple (as.map CapTm.k), .TupleType (as.map CapTm.ty), spine (.DtCons (nm d.name) d.decl 0) (as.map CapTm.tm),
      as.flatMap CapTm.calls⟩
  | none => none

omit [ByResults] in
theorem tupTm_calls {D : List Data} {as : List CapTm} {t : CapTm} (h : tupTm D as = some t) :
    t.calls = as.flatMap CapTm.calls := by
  unfold tupTm at h
  split at h <;> cases h
  rfl

/-- **The value of a tuple.** -/
theorem tupTm_holds {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {ts : List CapTm} {t : CapTm} {es : List Expr}
    (h : tupTm D ts = some t) (hes : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    t.Holds O R L D M cs w (.Tuple es) := by
  unfold tupTm at h
  split at h
  swap
  · cases h
  next d hf =>
  cases h
  obtain ⟨rs, rs', N, h1, h2, -, h4, h5, h6⟩ := capTms_vals hes
  have hT : FragTy D (.TupleType (ts.map CapTm.ty)) := by
    simp only [FragTy, hf, Option.isSome_some]
    refine ⟨?_, trivial⟩
    refine fragTys_iff.mpr fun T hT => ?_
    obtain ⟨u, -, hu⟩ := forall₂_left_of_mem h4.flip T hT
    exact hasV_fragTy hu
  refine ⟨.TupleV rs, .TupleV rs', N, h1, by simp only [VK]; exact h2, hasV_tuple_of hT h4, ?_, fun E hE n hn => ?_⟩
  · rw [eval_spine _ _ _ rfl, h5, applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike]) fun a ha => ?_]
    · simp only [trV_tuple hD hf h4, __smtx_model_eval]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨T, _, hT⟩ := forall₂_left_of_mem h4 u hu
      exact trV_ne hD hT
  · rw [eval, h6 E (fun p hp h => hE p hp (by simp [occurs_free, h])) n hn]

/-! ## Scalars -/

omit [ByResults] in
theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    ∀ b ∈ l', ∃ a ∈ l, f a = some b
  | [], _, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; cases hb
  | a :: l, _, h, b, hb => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b0, hb0, l', hl, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, .head _, hb0⟩
    · obtain ⟨a', ha', h⟩ := mapM_mem hl b hb
      exact ⟨a', .tail _ ha', h⟩

/-- What stands for an expression in a scalar of values: a variable, and the largest applications, calls, fields, components,
conditionals, values of maps, memberships, inclusions, tests of constructors, and with `eqs` also comparisons. -/
def cutScal (eqs : Bool) (e : Expr) : StateM (List Hole) (Option Expr) := do
  let hs ← get
  let cut := match e with
  | .Variable _ | .Application _ _ | .FunctionInvocation _ _ _ | .ADTSelector _ _ | .TupleSelect _ _ | .IfExpr _ _ _
  | .MapApply _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .IsConstructor _ _ => true
  | .Equals _ _ => eqs
  | _ => false
  if !cut then return none
  match hs.find? fun h => exprEq 1000 e h.t with
  | some h => return some (.Variable h.h)
  | none =>
    let x := "arg!" ++ toString hs.length
    set (hs ++ [(⟨x, e, x, .IntegerType⟩ : Hole)])
    return some (.Variable x)

/-- The value that the variable of the hole of `p` stands for. -/
def argCap (p : Hole × CapTm) : LiftCap := ⟨p.1.h, p.1.h, p.2.ty, p.2.tm⟩

/-- The scalar `e` of the values that `f` gives, which with `eqs` are also those of the comparisons in it. -/
def scalTm (eqs : Bool) (f : Expr → Option CapTm) (e : Expr) : Option CapTm :=
  let q := (absE (cutScal eqs) e).run []
  (q.2.mapM fun h => (f h.t).map (h, ·)).bind fun ps =>
    let cp := ps.map fun p => (p.1.h, argCap p)
    let σ := ps.map fun p => (p.1.h, p.1.t, Expr.Variable p.1.h)
    let t := cutE (cut2 σ) q.1
    match infer [] [] (cpCtx cp) t with
    | some K => match scalarK K.ty with
      | some k =>
        if cpOk cp && termOk cp t K.ty && (ps.all fun p => selfK p.2.k) && decide (ps.map (·.1.h)).Nodup &&
            exprEq 1000 e (cutE (cut1 σ) q.1) && noBind (fun x => decide (x ∈ cutKeys σ)) q.1 &&
            (ps.all fun p => !occurs_free p.1.h e && (fvE p.1.t).all fun x => occurs_free x e) &&
            (fvE q.1).all fun z => decide (z ∈ cutHs σ) then
          some ⟨k, K.ty, cpTerm cp t, ps.flatMap fun p => p.2.calls⟩ else none
      | none => none
    | none => none

theorem lookup_argCap : ∀ {ps : List (Hole × CapTm)}, (ps.map (·.1.h)).Nodup → ∀ p ∈ ps,
    (ps.map fun p => (p.1.h, argCap p)).lookup p.1.h = some (argCap p)
  | [], _, _, h => by cases h
  | q :: ps, hn, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : (p.1.h == q.1.h) = false := beq_eq_false_iff_ne.mpr fun h => hn.1 (h ▸ List.mem_map_of_mem hp)
      rw [hne]
      exact lookup_argCap hn.2 p hp

/-- One assignment of values to the holes, and one amount of fuel. -/
theorem holes_vals {Q : Hole × CapTm → Value → Int → Prop} (hQ : ∀ p r N N', N ≤ N' → Q p r N → Q p r N') :
    ∀ {ps : List (Hole × CapTm)}, (ps.map (·.1.h)).Nodup → (∀ p ∈ ps, ∃ r N, Q p r N) →
      ∃ (v : LiftCap → Value) (N : Int), ∀ p ∈ ps, Q p (v (argCap p)) N
  | [], _, _ => ⟨fun _ => .UnitV, 0, fun _ h => by cases h⟩
  | q :: ps, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨r, N, hr⟩ := h q (.head _)
    obtain ⟨v, N', hv⟩ := holes_vals hQ hn.2 fun p hp => h p (.tail _ hp)
    refine ⟨fun c => if c.src = q.1.h then r else v c, max N N', fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [argCap, ite_true]
      exact hQ _ _ _ _ (le_max_left _ _) hr
    · have hne : p.1.h ≠ q.1.h := fun h => hn.1 (h ▸ List.mem_map_of_mem hp)
      have := hQ _ _ _ _ (le_max_right N _) (hv p hp)
      simpa only [argCap, hne, ite_false] using this

/-- The calls of a scalar are those of the values in it, which `f` gives. -/
theorem scalTm_calls {eqs : Bool} {f : Expr → Option CapTm} {e : Expr} {t : CapTm} (h : scalTm eqs f e = some t) :
    ∃ ps : List (Hole × CapTm), (∀ p ∈ ps, f p.1.t = some p.2) ∧ t.calls = ps.flatMap fun p => p.2.calls := by
  unfold scalTm at h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, fun p hp => ?_, ?_⟩
  · obtain ⟨h0, -, hq⟩ := mapM_mem hps p hp
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact h1
  · dsimp only at h
    split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    split at h <;> cases h
    rfl

/-- **The value of a scalar of values.** -/
theorem scalTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {eqs : Bool} {f : Expr → Option CapTm} {e : Expr} {t : CapTm}
    (h : scalTm eqs f e = some t)
    (hf : ∀ {e' t'}, f e' = some t' → (∀ c ∈ t'.calls, c ∈ t.calls) → t'.Holds O R L D M cs w e') :
    t.Holds O R L D M cs w e := by
  unfold scalTm at h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  swap
  · cases h
  next K hK =>
  split at h
  swap
  · cases h
  next k hk =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hok
  have h5 := exprEq_eq _ _ _ h5
  have hp : ∀ p ∈ ps, p.2.Holds O R L D M cs w p.1.t := fun p hp => by
    obtain ⟨h0, -, hq⟩ := mapM_mem hps p hp
    obtain ⟨t0, h1, rfl⟩ := Option.map_eq_some_iff.mp hq
    refine hf h1 fun c hc => ?_
    cases h
    exact List.mem_flatMap.mpr ⟨_, hp, hc⟩
  cases h
  obtain ⟨v, N, hv⟩ := holes_vals (Q := fun p r N => HasV D r p.2.ty ∧ __smtx_model_eval M p.2.tm = trV D r ∧
      ∀ E, (∀ q ∈ cs, occurs_free q.src e = true → lookup_var E q.src = .Ok (w q)) →
        ∀ n, N ≤ n → eval O R.program true n (.Env [] E) p.1.t = .Ok r)
    (fun p r N N' hN h => ⟨h.1, h.2.1, fun E hE n hn => h.2.2 E hE n (hN.trans hn)⟩) h4 fun p hq => by
      obtain ⟨r, r', N, -, a2, a3, a4, a5⟩ := (hp p hq).up (e' := e) fun q _ ho => (h7 p hq).2 _ (fvE_sound _ ho)
      obtain rfl := vk_self (h3 p hq) a2
      exact ⟨_, N, a3, a4, a5⟩
  obtain ⟨u, hu, hut, hue⟩ := cpTerm_val hO hty hw hD h1 (v := v) (fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hv p hp).1, (hv p hp).2.1⟩) h2
  obtain ⟨hHV, -, -⟩ := scalar_val hk hu
  refine ⟨u, u, N, (hHV (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) .all).1, (hHV (L.sig R) _ (CodeTy O R L) _).2, hu,
    hut, fun E hE n hn => ?_⟩
  rw [← hue O hO.toSoundRest R.program n _ fun _ _ => rfl]
  conv => lhs; rw [h5]
  refine cut_eval h6 (fun z hz hz' => absurd (h8 z (fvE_sound _ hz)) hz') (fun x hx => ?_) fun q hq => ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [← h5]
    exact (h7 p hp).1
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hl := cpEnv_lookup (v := v) (V := []) (x := p.1.h) (ps.map fun p => (p.1.h, argCap p))
    rw [List.append_nil, lookup_argCap h4 p hp] at hl
    rw [(hv p hp).2.2 E hE n hn, eval, env_vars, hl]

/-! ## Lambdas -/

/-- The types of the variables that the body of `s` reads. -/
def capCtx (R : InputRead) (L : Link) (s : LamSrc) : List (Id × Ty) :=
  s.caps.filterMap fun p => (capKTy R L (s.kd p.src)).map (p.src, ·)

/-- The lambda `l` in the body of `s`, of the dispatcher `h`: it captures the variables that it reads of those of `s`. -/
def LamSrc.inner (s : LamSrc) (h : Id) (ps : List Param) (b : Expr) : LamSrc where
  clo := false
  ps := ps
  b := b
  h := h
  kd := s.kd
  caps := s.caps.filter fun p => occurs_free p.src (.Lambda ps b)
  qry _ := false

/-- The lambda of the parameters `ps` and the body `b` in the body of `s`: a lambda of `N`, which the query names, whose
captured variables have the same terms. -/
def lamTm (R : InputRead) (L : Link) (D : List Data) (N : List NamedSrc) (s : LamSrc) (ps : List Param) (b : Expr) :
    Option CapTm :=
  N.findSome? fun n =>
    if !n.src.clo && decide (n.name.guard = .Boolean true) && !L.jfTy (erase (L.dTy R n.src.h)) then
      let s' := s.inner n.src.h ps b
      match srcTerms D s' (.Lambda ps b) n.src, L.appTy R n.src.h with
      | some ts, some (.FunctionType Ts U) =>
        if (ts.all fun t => decide (t.1 = t.2)) && s'.okB && ((fvE (.Lambda ps b)).all fun x => s'.caps.any fun p => p.src == x) &&
            lamWfC R (capCtx R L s') (.Lambda ps b) (.FunctionType Ts U) then
          some ⟨.code n.src.h, .IntegerType, n.name.code, []⟩ else none
      | _, _ => none
    else none

theorem lamTm_calls {R : InputRead} {L : Link} {D : List Data} {N : List NamedSrc} {s : LamSrc} {ps : List Param} {b : Expr}
    {t : CapTm} (h : lamTm R L D N s ps b = some t) : t.calls = [] := by
  unfold lamTm at h
  obtain ⟨n, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h <;> cases h
  rfl

/-- **The value of a lambda that the query names.** -/
theorem lamTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} [CloOk R L] {D : List Data}
    (hD : DataOk D) {bs : List Binding} {M : SmtModel} {N : List NamedSrc}
    (hN : ∀ n ∈ N, n.src.okB = true ∧ (__smtx_model_eval M n.name.guard = .Boolean true →
      n.src.At R L O D bs M n.name.code)) {s : LamSrc} {w v : LiftCap → Value}
    (hv : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p))
    {ps : List Param} {b : Expr} {t : CapTm} (h : lamTm R L D N s ps b = some t) :
    t.Holds O R L D M s.caps w (.Lambda ps b) := by
  unfold lamTm at h
  obtain ⟨n, hn, h⟩ := List.exists_of_findSome?_eq_some h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hc, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨hclo, hg⟩, hj⟩ := hc
  dsimp only at h
  split at h
  swap
  · cases h
  next ts Ts U hts hT =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨heq, ok1⟩, hfv⟩, hwf⟩ := hok
  obtain ⟨ok2, hat⟩ := hN n hn
  have hat := hat (by rw [hg]; simp only [__smtx_model_eval])
  have hsub : ∀ p ∈ (s.inner n.src.h ps b).caps, p ∈ s.caps ∧ occurs_free p.src (.Lambda ps b) = true := fun p hp =>
    List.mem_filter.mp hp
  have hvals : (s.inner n.src.h ps b).Vals R L O D bs M w v := fun p hp =>
    ⟨(hv p (hsub p hp).1).1, (hv p (hsub p hp).1).2.1, (hv p (hsub p hp).1).2.2, fun h => by cases h⟩
  obtain ⟨w', j, B, hu, hcj, hB, hcty, hev⟩ := srcTerms_eq hD ok1 ok2 hvals hat hts ⟨_, _, rfl⟩
    fun t ht _ => by rw [heq t ht]
  generalize hE' : env_vars (Semantics.capture (.Env [] ((s.inner n.src.h ps b).vars w))
    (.Lambda (s.inner n.src.h ps b).ps (s.inner n.src.h ps b).b)) = E' at hev
  have hEl : ∀ p ∈ (s.inner n.src.h ps b).caps, lookup_var E' p.src = .Ok (w p) := fun p hp => by
    rw [← hE']; exact LamSrc.lookup_captured ok1 w p hp
  have hbd : ∀ p ∈ capCtx R L (s.inner n.src.h ps b), ∃ a, lookup_var E' p.1 = .Ok a := by
    intro p hp
    obtain ⟨p', hp', hp⟩ := List.mem_filterMap.mp hp
    obtain ⟨T', -, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨_, hEl p' hp'⟩
  have hsame : EnvSame O R.program (capCtx R L (s.inner n.src.h ps b)) E' E' := by
    intro x T' hx
    obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨T'', hT'', hx⟩ := Option.map_eq_some_iff.mp hx
    cases hx
    exact .inl ⟨_, _, hEl p hp, hEl p hp, .step (cstep_self (self_of_kind hT'' (hv p (hsub p hp).1).1.1))⟩
  have hwf := lamWfC_spec hwf
  obtain ⟨⟨g1, g2⟩, -⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf hbd hsame
  rw [letsFn_nil hO] at g1 g2
  have hdT : erase (L.dTy R n.src.h) = erase (.FunctionType Ts U) := by
    simp only [Link.dTy, hT, Option.getD_some]
  have G1 := selfT_of_tcv g1.2 g2
  have hcs : CSame O R.program (erase (L.dTy R n.src.h)) (lamVal E' (.Lambda ps b)) (n.src.closure w') :=
    .step ⟨hdT ▸ G1, (codeTy_val hcty).selfT, .inr hev⟩
  have hcode : linkCd O R.program (L.dTy R n.src.h) (lamVal E' (.Lambda ps b)) = j := by
    rw [linkCd, chainCodeT_eq hcs]
    exact code_chain hj hcj hB
  obtain ⟨T0, hT0, -, hty0, -⟩ := hcty
  rw [hT] at hT0
  cases hT0
  refine ⟨lamVal E' (.Lambda ps b), .IntV j, 0, .code ⟨_, hT, g1, fun hc E => ?_, g2⟩, ?_, trivial, ?_, fun E hE n _ => ?_⟩
  · rw [Inox.Quotient.has_type_ev hTW.toAnswered hev]
    exact hty0 hc E
  · obtain ⟨B', hB', hb'⟩ := codesT_code (O := O) (P := R.program) (linkCd O R.program) (L.dTy R n.src.h)
      (lamVal E' (.Lambda ps b))
    rw [hcode] at hB'
    refine vk_code_of (B := fun v => B' v ∧ (linkCT O (linkCd O R.program) R L).ct n.src.h j v = true) ?_
      ⟨hb', hcode ▸ linkCT_ct rfl _⟩
    simp only [codesAt, hB', Option.map_some]
  · rw [hu, hclo]; rfl
  · rw [Inox.Local.eval_local (v2 := E') (fun x hx => ?_) n, eval]
    · rfl
    · obtain ⟨p, hp, rfl⟩ := by
        simpa only [List.any_eq_true, beq_iff_eq] using hfv x (fvE_sound _ hx)
      rw [hE p (hsub p hp).1 hx, hEl p hp]

end

end Inox.Certify
