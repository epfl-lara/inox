/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapTypes
public import Inox.Certify.FieldTerms
public import Inox.Joined.ContractRuns
public import Inox.Joined.ContractVals
public import Inox.Joined.LiftLams
public import Inox.Joined.SideTyping
public import Inox.Joined.WitLink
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

/-!
# The terms of the values that lambdas capture

A lambda captures the values of expressions of its captured variables. In the query these are terms, of the kinds of the
values of the expressions (`CapTm.Holds`): applications of function values, calls of functions, fields of values of
datatypes, and components of tuples. An application or a call has a value where evaluation goes through its term, and a
field where the value is of a constructor that has it.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The kinds of `ks` are those of `ks'`. -/
def kindsEq : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => k.eqB k' && kindsEq ks ks'
  | _, _ => false

omit [ByResults] in
theorem kindsEq_eq : ∀ {ks ks' : List LK}, kindsEq ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [kindsEq, Bool.and_eq_true] at h
    rw [LK.eqB_eq _ _ h.1, kindsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- An expression of captured variables in the query: the kind, the type and the term of its value, and the terms of the
calls in it. -/
structure CapTm where
  k : LK
  ty : Ty
  tm : SmtTerm
  calls : List SmtTerm

section
variable [inst : Inox.Bridge.FunTyping]

/-- The expression `e` has, wherever the variables `cs` have the values `w`, a value to which that of the term of `t` is lowered. -/
def CapTm.Holds (t : CapTm) (O : Oracle) (R : InputRead) (L : Link) (D : List Data) (M : SmtModel) (cs : List LiftCap)
    (w : LiftCap → Value) (e : Expr) : Prop :=
  ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) t.k r ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) t.k r r' (linkCT O (linkCd O R.program) R L) ∧
    HasV D r' t.ty ∧ __smtx_model_eval M t.tm = trV D r' ∧
    ∀ E, (∀ p ∈ cs, occurs_free p.src e = true → lookup_var E p.src = .Ok (w p)) →
      ∀ n, N ≤ n → eval O R.program true n (.Env [] E) e = .Ok r
theorem CapTm.Holds.up {t : CapTm} {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {M : SmtModel} {cs : List LiftCap}
    {w : LiftCap → Value} {e e' : Expr} (h : t.Holds O R L D M cs w e)
    (hf : ∀ p ∈ cs, occurs_free p.src e = true → occurs_free p.src e' = true) :
    ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) t.k r ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) t.k r r' (linkCT O (linkCd O R.program) R L) ∧
      HasV D r' t.ty ∧ __smtx_model_eval M t.tm = trV D r' ∧
      ∀ E, (∀ p ∈ cs, occurs_free p.src e' = true → lookup_var E p.src = .Ok (w p)) →
        ∀ n, N ≤ n → eval O R.program true n (.Env [] E) e = .Ok r := by
  obtain ⟨r, r', N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, r', N, h1, h2, h3, h4, fun E hE => h5 E fun p hp ho => hE p hp (hf p hp ho)⟩

/-- The values of the expressions `es`, which the terms of `ts` have. -/
theorem capTms_vals {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {ts : List CapTm} {es : List Expr}
    (h : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    ∃ rs rs' N, Has (L.sig R).kinds (CodeTy O R L) (.tuple (ts.map CapTm.k)) (.TupleV rs) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (ts.map CapTm.k) rs rs'
        (linkCT O (linkCd O R.program) R L) ∧ rs.length = ts.length ∧ List.Forall₂ (HasV D) rs' (ts.map CapTm.ty) ∧
      (ts.map CapTm.tm).map (__smtx_model_eval M) = rs'.map (trV D) ∧
      ∀ E, (∀ p ∈ cs, occurs_free_exprs p.src es = true → lookup_var E p.src = .Ok (w p)) →
        ∀ n, N ≤ n → eval_list O R.program true n (.Env [] E) es = .Ok rs := by
  induction h with
  | nil => exact ⟨[], [], 0, .tupleNil, trivial, rfl, .nil, rfl, fun _ _ _ _ => by rw [eval_list]⟩
  | cons h _ ih =>
    obtain ⟨r, r', N, a1, a2, a3, a4, a5⟩ := h
    obtain ⟨rs, rs', N', b1, b2, b3, b4, b5, b6⟩ := ih
    refine ⟨r :: rs, r' :: rs', max N N', .tupleCons a1 b1, ?_, by simp [b3], .cons a3 b4, ?_, fun E hE n hn => ?_⟩
    · simp only [List.map_cons, VKs]; exact ⟨a2, b2⟩
    · simp only [List.map_cons, a4, b5]
    · simp only [eval_list, a5 E (fun p hp h => hE p hp (by simp [occurs_free_exprs, h])) n (le_trans (le_max_left _ _) hn),
        b6 E (fun p hp h => hE p hp (by simp [occurs_free_exprs, h])) n (le_trans (le_max_right _ _) hn)]

/-- The application of the function value `f` to `as`. -/
def appTm (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (f : CapTm) (as : List CapTm) : Option CapTm :=
  match f.k with
  | .code g => match (L.sig R).apps g, S.find? fun sg => decide (sg.name = g) with
    | some (ks, k), some sg =>
      if tysBeq (sg.params.map Prod.snd) (f.ty :: as.map CapTm.ty) && tyBeq f.ty .IntegerType && !sg.app &&
          kindsEq ks (as.map CapTm.k) && mapFreeArgs D (as.map CapTm.ty) then
        let tm := spine (.UConst (nm sg.name) (sg.toDef D).ty) (f.tm :: as.map CapTm.tm)
        some ⟨k, sg.ret, tm, tm :: f.calls ++ as.flatMap CapTm.calls⟩ else none
    | _, _ => none
  | _ => none

/-- Whether the term is a test of a constructor. -/
def isTest : SmtTerm → Bool
  | .Apply (.DtTester _ _ _) _ => true
  | _ => false

omit [ByResults] in
theorem isTest_head {t : SmtTerm} (h : isTest t = true) : ∃ s d i, smtHead t = .DtTester s d i := by
  unfold isTest at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

omit [ByResults] in
theorem isTest_spine {n : native_String} {A : SmtType} {us : List SmtTerm} : isTest (spine (.UConst n A) us) = false := by
  cases h : isTest (spine (.UConst n A) us) with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, h⟩ := isTest_head h
    rw [smtHead_uconst_spine] at h
    cases h

theorem fieldTm_tests {R : InputRead} {L : Link} {D : List Data} {k k' : LK} {ty ty' : Ty} {t t' : SmtTerm}
    {ts : List SmtTerm} {f : Id} (h : fieldTm R L D k ty t f = some (k', ty', t', ts)) : ∀ c ∈ ts, isTest c = true := by
  unfold fieldTm at h
  split at h
  swap
  · cases h
  obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q0, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rw [Option.ite_none_right_eq_some] at h
  cases h.2
  intro c hc
  split at hc
  · cases hc
  · cases List.mem_singleton.mp hc; rfl

/-- What an expression needs of the terms of `CapTm.calls`: the tests of constructors hold, and `P` holds of the others,
which are calls. -/
def MetBy (P : SmtTerm → Prop) (M : SmtModel) (t : SmtTerm) : Prop :=
  if isTest t then __smtx_model_eval M t = .Boolean true else P t

/-- The field `f` of the value `t` of a datatype, where it is of a constructor that has the field, as a test says if the
datatype has others. -/
def selTm (R : InputRead) (L : Link) (D : List Data) (t : CapTm) (f : Id) : Option CapTm :=
  (fieldTm R L D t.k t.ty t.tm f).map fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2 ++ t.calls⟩

/-- The component `i` of the tuple `t`. -/
def compTm (D : List Data) (t : CapTm) (i : Int) : Option CapTm :=
  match t.k, t.ty with
  | .tuple ks, .TupleType As => match trT D (.TupleType As), ks[(i - 1).toNat]?, As[(i - 1).toNat]? with
    | .Datatype s dd, some k, some A =>
      if 1 ≤ i then some ⟨k, A, .Apply (.DtSel s dd 0 (i - 1).toNat) t.tm, t.calls⟩ else none
    | _, _, _ => none
  | _, _ => none

/-- The values of the expressions `es` are lowered to what the query applies a function to, where the terms of `ts` are the
arguments. -/
theorem capTms_args {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {ts : List CapTm} {es : List Expr}
    (h : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es)
    (hpl : mapFreeArgs D (ts.map CapTm.ty) = true) {as : List Value} (has : List.Forall₂ (HasV D) as (ts.map CapTm.ty))
    (hus : (ts.map CapTm.tm).map (__smtx_model_eval M) = as.map (trV D)) :
    ∃ rs N, Has (L.sig R).kinds (CodeTy O R L) (.tuple (ts.map CapTm.k)) (.TupleV rs) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (ts.map CapTm.k) rs as
        (linkCT O (linkCd O R.program) R L) ∧ rs.length = ts.length ∧
      ∀ E, (∀ p ∈ cs, occurs_free_exprs p.src es = true → lookup_var E p.src = .Ok (w p)) →
        ∀ n, N ≤ n → eval_list O R.program true n (.Env [] E) es = .Ok rs := by
  obtain ⟨rs, rs', N, a1, a2, a3, a4, a5, a6⟩ := capTms_vals h
  rw [mapFreeArgs, Bool.and_eq_true] at hpl
  exact ⟨rs, N, a1, vks_of_trVs hD (mapFreeD_spec hpl.1) hpl.2 a4 has (a5.symm.trans hus) a2, a3, a6⟩

/-- **The value of an application.** Where the query calls the term of the application, evaluation goes
through the application in the input, and the term has the value to which that of the application is lowered. -/
theorem appTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hA : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {cs : List LiftCap} {w : LiftCap → Value} {tf t : CapTm}
    {ts : List CapTm} {f : Expr} {es : List Expr} (h : appTm R L D S tf ts = some t)
    (hc : Called G O Pl D S M t.tm) (hf : tf.Holds O R L D M cs w f)
    (hes : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    t.Holds O R L D M cs w (.Application f es) := by
  unfold appTm at h
  split at h
  swap
  · cases h
  next g hg =>
  split at h
  swap
  · cases h
  next ks k' sg happ hsg =>
  split at h
  swap
  · cases h
  next hok =>
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hpar, hpt⟩, hap⟩, hks⟩, hpl⟩ := hok
  have hpar := tysBeq_eq _ _ hpar
  have hpt := tyBeq_eq _ _ hpt
  have hks := kindsEq_eq hks
  have hsS := List.mem_of_find?_eq_some hsg
  obtain rfl : sg.name = g := by simpa using List.find?_some hsg
  obtain ⟨rf, rf', Nf, hHas, hVK, hvt, hvm, hEf⟩ := hf
  rw [hg] at hHas hVK
  have hcd : CodeTy O R L sg.name rf := by cases hHas; assumption
  obtain ⟨_, _, _, j, B, rfl, hvj, hj, hb⟩ := vk_code_clo hVK
  -- the call that the query makes
  obtain ⟨s0, hs0, us0, vs0, htm, hus, hvs, n, a, hres⟩ := hc
  have hhd := congrArg smtHead htm
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hhd
  obtain rfl := sig_eq_of_name hS.nodup hs0 hsS (nm_inj (uconst_inj hhd)).symm
  have har := congrArg smtArgs htm
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at har
  subst har
  have hvs' := hvs
  rw [hpar] at hvs
  cases hvs with | @cons v0 _ as _ hv0 hvs =>
  simp only [List.map_cons, List.cons.injEq] at hus
  obtain ⟨hus0, hus⟩ := hus
  -- the code
  obtain rfl : v0 = .IntV j := by
    rw [hpt] at hv0
    have he := hus0.symm.trans hvm
    rw [hvj] at he
    cases v0 <;> simp_all [HasV, trV]
  obtain ⟨rs, Na, hH, hV, -, hEa⟩ := capTms_args hS.data hes hpl hvs hus
  rw [← hks] at hH hV
  obtain ⟨gg, hgg, hback, hforw⟩ := hA _ _ _ happ _ hcd j B hj hb _ _ hH hV
  have hans : s0.prop = false ∧ 0 < n ∧ gg (.IntV j :: as) = .Ok a := by
    rcases hres with ⟨hp, h⟩ | ⟨ha, -⟩
    · have hn : 0 < n := by
        by_contra hn
        rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))] at h
        cases h
      rw [fcall_graph hgg (by omega)] at h
      exact ⟨hp, hn, h⟩
    · simp [ha] at hap
  obtain ⟨m, r, hr⟩ := hback _ hans.2.2
  obtain ⟨hHr, r', hVr, hgr⟩ := hforw _ _ hr
  have hres' : SRes G O Pl n s0 (.IntV j :: as) r' :=
    .inl ⟨hans.1, by rw [fcall_graph hgg (by omega)]; exact hgr⟩
  refine ⟨r, r', max Nf (max Na m), hHr, hVr, sres_hasV hO hty hS hP hsS hvs' hres', ?_, fun E hE n hn => ?_⟩
  · rw [eval_spine _ _ _ rfl, List.map_cons, hus0, hus]
    exact eval_of_sres hcalls hsS hvs' hres'
  · simp only [max_le_iff] at hn
    rw [eval, hEf E (fun p hp h => hE p hp (by simp [occurs_free, h])) n hn.1]
    simp only
    rw [hEa E (fun p hp h => hE p hp (by simp [occurs_free, h])) n hn.2.1]
    exact ((evalOk_of_sound hO).apply hn.2.2 _ _).ok hr

theorem select_at {f : Id} : ∀ {fs : List Param} {vs : List Value} {v : Value}, vs[(Lowered.fieldNames fs).idxOf f]? = some v →
    (Lowered.fieldNames fs).idxOf f < (Lowered.fieldNames fs).length → select_field fs vs f = .Ok v
  | [], _, _, _, h => by simp [Lowered.fieldNames] at h
  | .Param g T :: fs, [], _, hv, _ => by simp at hv
  | .Param g T :: fs, v0 :: vs, v, hv, h => by
    rw [select_field]
    by_cases he : g = f
    · subst he
      simp only [Lowered.fieldNames, List.idxOf_cons_self, List.getElem?_cons_zero, Option.some.injEq] at hv
      simp [hv]
    · have hi : (Lowered.fieldNames (.Param g T :: fs)).idxOf f = (Lowered.fieldNames fs).idxOf f + 1 :=
        List.idxOf_cons_ne _ he
      rw [hi] at hv h
      rw [List.getElem?_cons_succ] at hv
      have h := Nat.lt_of_succ_lt_succ h
      rw [dite_eq_right_of_eq_false (eq_false he)]
      exact select_at hv h

/-- **The value of a field of a value of a datatype**, of a constructor that has the field. -/
theorem selTm_holds {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {O : Oracle} {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {t0 t : CapTm} {e : Expr} {f : Id} (h : selTm R L D t0 f = some t)
    (hts : ∀ c ∈ t.calls, isTest c = true → __smtx_model_eval M c = .Boolean true)
    (he : t0.Holds O R L D M cs w e) : t.Holds O R L D M cs w (.ADTSelector e f) := by
  obtain ⟨⟨k, ty, u, ts⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r, r', N, hH, hV, hvt, hvm, hE⟩ := he
  obtain ⟨c, tps, vs, c0, tps0, fs, u, u', rfl, hl, hu, hjl, hHu, hVu, hut, hue⟩ := fieldTm_holds hD hf
    (fun c hc => hts c (List.mem_append_left _ hc) (fieldTm_tests hf c hc)) hH hV hvt hvm
  refine ⟨u, u', N, hHu, hVu, hut, hue, fun E h n hn => ?_⟩
  rw [eval, hE E (fun p hp hx => h p hp (by simp [occurs_free, hx])) n hn]
  simp only [InputRead.program, hl]
  exact select_at hu hjl

theorem nth_at : ∀ {vs : List Value} {i : Int} {v : Value}, 1 ≤ i → vs[(i - 1).toNat]? = some v → nth vs i = .Ok v
  | [], _, _, _, h => by simp at h
  | v0 :: vs, i, v, hi, h => by
    rw [nth]
    by_cases he : i = 1
    · subst he; simpa using h
    · rw [dite_eq_right_of_eq_false (eq_false he)]
      refine nth_at (by omega) ?_
      rw [show (i - 1).toNat = (i - 1 - 1).toNat + 1 by omega, List.getElem?_cons_succ] at h
      exact h

/-- **The value of a component of a tuple.** -/
theorem compTm_holds {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {M : SmtModel}
    {cs : List LiftCap} {w : LiftCap → Value} {t0 t : CapTm} {e : Expr} {i : Int} (h : compTm D t0 i = some t)
    (he : t0.Holds O R L D M cs w e) : t.Holds O R L D M cs w (.TupleSelect e i) := by
  unfold compTm at h
  split at h
  swap
  · cases h
  next ks As hk hty =>
  split at h
  swap
  · cases h
  next sn dd k A hT hkj hAj =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hi, h⟩ := h
  cases h
  obtain ⟨r, r', N, hH, hV, hvt, hvm, hE⟩ := he
  rw [hk] at hH hV
  rw [hty] at hvt
  obtain ⟨vs, rfl⟩ : ∃ vs, r = .TupleV vs := by cases hH <;> exact ⟨_, rfl⟩
  obtain ⟨vs', rfl, hVs⟩ := vk_tuple_inv hV
  obtain ⟨u, u', hu, hu', hHu, hVu⟩ := vks_get hH hVs _ _ hkj
  obtain ⟨_, he', hvs⟩ := hasV_tuple hvt
  cases he'
  have hut : HasV D u' A := by
    have := (List.forall₂_iff_get.mp hvs).2 _ (List.getElem?_eq_some_iff.mp hu').1 (List.getElem?_eq_some_iff.mp hAj).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp hu').2, (List.getElem?_eq_some_iff.mp hAj).2] at this
    exact this
  refine ⟨u, u', N, hHu, hVu, hut, Inox.TypedTerms.eval_tupSel hD hvm hvt hT hu', fun E h n hn => ?_⟩
  rw [eval, hE E (fun p hp hx => h p hp (by simp [occurs_free, hx])) n hn]
  exact nth_at hi hu

/-- The names of `n` arguments of a call. -/
def argIds (n : Nat) : List Id := (List.range n).map fun i => "arg!" ++ toString i

theorem argIds_length (n : Nat) : (argIds n).length = n := by simp [argIds]

theorem argIds_nodup (n : Nat) : (argIds n).Nodup :=
  (List.nodup_range).map fun i j h => Nat.repr_injective (by simpa using h)

/-- The call of the function `f` of the input, of the type arguments `θ`, always has a value at arguments of the kinds
`ks`, whose types these tell (`lamValuedB`). -/
def callValued (R : InputRead) (L : Link) (f : Id) (θ : List Ty) (ks : List LK) : Bool :=
  (capDTys R L ks).any fun Ts =>
    let ids := argIds ks.length
    let ps := (ids.zip (erase_all Ts)).map fun p => .Param p.1 p.2
    let b : Expr := .FunctionInvocation f θ (ids.map .Variable)
    let l : Expr := .Lambda ps b
    decide (param_ids ps = ids) &&
    ((tcE R.ctors R.sorts (R.stepGt l) [] [] l).any fun T => match erase T with
      | .FunctionType Us _ => tysBeq Us (erase_all Ts)
      | _ => false) &&
    lamsPure R.ctors R.sorts (R.stepGt l) [] [] l && lamValuedB R [] {} ps b (erase_all Ts)

/-- The call of `f` of the input, at the type arguments `θ`, has a value at arguments of the kinds `ks` by its contract, where
functions are total, recursive functions included. -/
def callContract (R : InputRead) (L : Link) (f : Id) (θ : List Ty) (ks : List LK) : Bool :=
  R.total && (capDTys R L ks).any fun Ts => !(erase_all Ts).any arrowTy &&
    (contractVals R fun _ => [θ]).any fun w =>
      decide (w.1 = .DefinedFun f) && ebeqs w.2.1 θ && ebeqs w.2.2 (erase_all Ts)

/-- Where the call of `f` of the query has a value, that of the input has one: in some readings under partial functions, and where it always
has one. -/
def callBack (R : InputRead) (L : Link) (f : Id) (θ : List Ty) (ks : List LK) : Bool :=
  !R.total && R.keepStuck && !L.looseLets && !R.propAsm || callValued R L f θ ks || callContract R L f θ ks

omit [ByResults] in
theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem callBack_congr {R : InputRead} {L L' : Link} (h : capDTy R L' = capDTy R L) (hl : L'.looseLets = L.looseLets) :
    callBack R L' = callBack R L := by
  have hs : capDTys R L' = capDTys R L := by
    funext ks
    have := congrFun h (.tuple ks)
    rw [capDTy_tuple, capDTy_tuple] at this
    exact Option.map_injective (fun _ _ h => by cases h; rfl) this
  funext f θ ks
  simp only [callBack, callValued, callContract, hs, hl]

theorem callBack_interps (R : InputRead) (is : List Interpretation) : callBack { R with interps := is } = callBack R := by
  funext L f θ ks
  unfold callBack callContract
  rw [contractVals_interps]
  rfl

theorem callValued_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {L : Link} [CloOk R L] {f : Id} {θ : List Ty} {ks : List LK}
    (h : callValued R L f θ ks = true) {vs : List Value}
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) {bs : List Binding}
    (hbs : bind_all (argIds ks.length) vs = .Ok bs) :
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ ((argIds ks.length).map .Variable)) = .Ok a := by
  unfold callValued at h
  obtain ⟨Ts, hTs, h⟩ := any_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hids, hT⟩, hp⟩, hv⟩ := h
  obtain ⟨T, hT, hE⟩ := any_some hT
  split at hE
  swap
  · cases hE
  next Us U hE' =>
  obtain rfl := tysBeq_eq _ _ hE
  obtain ⟨vs', he, hty⟩ := (tcv_of_cap hvs).2 ks rfl
  cases he
  obtain ⟨a, k, cs, hcs, hk⟩ := lamValuedB_ok hO hTW (bs := []) hv hT hE' hp (by intro x T a h1 h2; cases h1)
    (by intro x _; simp [ibVarTy, lookup_var]) knownV_nil (hty Ts hTs)
  rw [hids, hbs] at hcs
  cases hcs
  exact ⟨k, a, by simpa [trim_vars, sort_bindings, Inox.ClosedEval.append_env_empty] using hk⟩

theorem callContract_ok {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {L : Link} [CloOk R L] {f : Id} {θ : List Ty}
    {ks : List LK} (h : callContract R L f θ ks = true) {vs : List Value}
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) {bs : List Binding}
    (hbs : bind_all (argIds ks.length) vs = .Ok bs) :
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ ((argIds ks.length).map .Variable)) = .Ok a := by
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨Ts, hTs, h⟩ := any_some h
  obtain ⟨hA, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨w, hw, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, hθ⟩, hT⟩ := h
  obtain ⟨vs', he, hty⟩ := (tcv_of_cap hvs).2 ks rfl
  cases he
  have hx := hty Ts hTs
  rw [← ebeqs_sound hT] at hx hA
  obtain ⟨n, a, ha⟩ := contractVals_ok hO hRsp hTW hit (Rv := TypedV O R.program) (fun _ _ _ h => h) _ w hw vs hx
    (arrowArgs_none hx (by simpa using hA))
  rw [hf, ebeqs_sound hθ] at ha
  refine ⟨max 1 n, a, ?_⟩
  rw [eval, eval_list_vars (bind_lookups (argIds_nodup _) hbs)]
  exact ((evalOk_of_sound hO).call _ _ _ (le_max_right _ _) _ _ _ _).ok ha

/-- Where the query calls the function that `f` of the input is lowered to, with values that the arguments are lowered to,
the call of `f` has a value in the input, which it lowers to: under partial functions (`def_call_back`), and where it
always has one (`callValued`). -/
def CallsBack (O : Oracle) (R : InputRead) (L : Link) (G : Graph) (Pl : Program) : Prop :=
    ∀ {f g : Id} {ks : List LK} {k : LK} {o : Option (List Ty)}, (L.sig R).funs f o = some (g, ks, k) → ∀ {θ : List Ty},
    callBack R L f θ ks = true → (∀ θ', o = some θ' → TysAt [] θ θ') → ∀ {ids : List Id}, ids = argIds ks.length →
    ∀ {vs ws : List Value} {bs : List Binding}, bind_all ids vs = .Ok bs → ids.length = ws.length →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
    VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws (linkCT O (linkCd O R.program) R L) →
    ∀ {m : Int} {q : Value}, fcall G O Pl m g [] [] ws = .Ok q →
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) = .Ok a ∧
      Has (L.sig R).kinds (CodeTy O R L) k a ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a q (linkCT O (linkCd O R.program) R L)

/-- The call of the function `f` of the input, of the type arguments `θ`, with `as`. -/
def callTm (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (f : Id) (θ : List Ty) (as : List CapTm) : Option CapTm :=
    (L.callInsts f).findSome? fun o =>
      match (L.sig R).funs f o with
      | some (g, ks, k) => match S.find? fun sg => decide (sg.name = g) with
        | some sg =>
          if (match o with | some θ' => tysAtB [] θ θ' | none => true) &&
              tysBeq (sg.params.map Prod.snd) (as.map CapTm.ty) && !sg.app && kindsEq ks (as.map CapTm.k) &&
              mapFreeArgs D (as.map CapTm.ty) && callBack R L f θ ks then
            let tm := spine (.UConst (nm sg.name) (sg.toDef D).ty) (as.map CapTm.tm)
            some ⟨k, sg.ret, tm, tm :: as.flatMap CapTm.calls⟩ else none
        | none => none
      | none => none

theorem callTm_interps (R : InputRead) (is : List Interpretation) (L : Link) : callTm { R with interps := is } L = callTm R L := by
  funext D S f θ as
  unfold callTm
  simp only [callBack_interps]
  rfl

/-- `appTm_holds`, for a call of a function of the input. -/
theorem callTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hB : CallsBack O R L G Pl) {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {cs : List LiftCap}
    {w : LiftCap → Value} {f : Id} {θ : List Ty} {t : CapTm} {ts : List CapTm} {es : List Expr}
    (h : callTm R L D S f θ ts = some t) (hc : Called G O Pl D S M t.tm)
    (hes : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    t.Holds O R L D M cs w (.FunctionInvocation f θ es) := by
  unfold callTm at h
  obtain ⟨o, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next g ks k' hf =>
  split at h
  swap
  · cases h
  next sg hsg =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hat, hpar⟩, hap⟩, hks⟩, hpl⟩, hbk⟩ := hok
  have hpar := tysBeq_eq _ _ hpar
  have hks := kindsEq_eq hks
  have hsS := List.mem_of_find?_eq_some hsg
  obtain rfl : sg.name = g := by simpa using List.find?_some hsg
  obtain ⟨s0, hs0, us0, vs0, htm, hus, hvs, n, a, hres⟩ := hc
  have hhd := congrArg smtHead htm
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hhd
  obtain rfl := sig_eq_of_name hS.nodup hs0 hsS (nm_inj (uconst_inj hhd)).symm
  have har := congrArg smtArgs htm
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at har
  subst har
  have hvs' := hvs
  rw [hpar] at hvs
  obtain ⟨rs, Na, hH, hV, hrl, hEa⟩ := capTms_args hS.data hes hpl hvs hus
  have hq : fcall G O Pl n s0.name [] [] vs0 = .Ok a := by
    rcases hres with ⟨-, h⟩ | ⟨ha, -⟩
    · exact h
    · simp [ha] at hap
  -- the call with names for the arguments
  let ids := argIds ts.length
  have hnd : ids.Nodup := argIds_nodup _
  have hl : ids.length = ts.length := argIds_length _
  have hl2 : vs0.length = ts.length := by simpa using hvs.length_eq
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := rs) (by rw [hl, hrl])
  obtain ⟨m, r, hr, hHr, hVr⟩ := hB hf (θ := θ) hbk (fun θ' he => by subst he; exact tysAt_of hat)
    (by rw [hks, List.length_map]) hbs (hl.trans hl2.symm) (hks ▸ hH) (hks ▸ hV) hq
  refine ⟨r, a, max Na m, hHr, hVr, sres_hasV hO hty hS hP hsS hvs' hres, ?_, fun E hE n hn => ?_⟩
  · rw [eval_spine _ _ _ rfl, hus]
    exact eval_of_sres hcalls hsS hvs' hres
  · rw [max_le_iff] at hn
    rw [← eval_up (evalOk_of_sound hO) hn.2 hr, eval, eval, eval_list_vars (bind_lookups hnd hbs),
      hEa E (fun p hp h => hE p hp (by simp [occurs_free, h])) n hn.1]
    rfl

/-- The term of `t` has the value to which a value of the input of the kind of `t` is lowered. -/
def CapTm.Valued (t : CapTm) (O : Oracle) (R : InputRead) (L : Link) (D : List Data) (M : SmtModel) : Prop :=
  ∃ v w, HasV D v t.ty ∧ __smtx_model_eval M t.tm = trV D v ∧ Has (L.sig R).kinds (CodeTy O R L) t.k w ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) t.k w v (linkCT O (linkCd O R.program) R L)

/-- The terms that have values are those of variables with these values. -/
theorem holds_vars {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {M : SmtModel} {ts : List CapTm}
    (h : ∀ t ∈ ts, t.Valued O R L D M) :
    ∃ cs w es, List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es := by
  have : Nonempty Value := ⟨.UnitV⟩
  choose! v w hv he hh hk using h
  let ids := argIds ts.length
  have hl : ids.length = ts.length := argIds_length _
  refine ⟨(ids.zip ts).map fun p => ⟨p.1, p.1, p.2.ty, p.2.tm⟩, fun p => ((ts.map w)[ids.idxOf p.src]?).getD .UnitV,
    ids.map .Variable, List.forall₂_iff_get.mpr ⟨by simp [hl], fun i h1 h2 => ?_⟩⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  have hi : i < ids.length := by omega
  have hm : ts[i] ∈ ts := List.getElem_mem h1
  refine ⟨_, _, 1, hh _ hm, hk _ hm, hv _ hm, he _ hm, fun E hE n hn => ?_⟩
  have := hE ⟨ids[i], ids[i], ts[i].ty, ts[i].tm⟩ (List.mem_map.mpr ⟨(ids[i], ts[i]), List.mem_iff_getElem.mpr
    ⟨i, by simp [hl, h1], by simp⟩, rfl⟩) (by simp [occurs_free])
  rw [eval]
  simpa [env_vars, (argIds_nodup ts.length).idxOf_getElem i hi, h1, ids] using this

/-- **The value of a call that evaluation goes through**, of a function of the input, at terms that have values. -/
theorem callTm_valued {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hB : CallsBack O R L G Pl) {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {f : Id} {θ : List Ty} {t : CapTm}
    {ts : List CapTm} (h : callTm R L D S f θ ts = some t) (hc : Called G O Pl D S M t.tm)
    (hts : ∀ t ∈ ts, t.Valued O R L D M) : t.Valued O R L D M := by
  obtain ⟨cs, w, es, hes⟩ := holds_vars hts
  obtain ⟨r, r', _, h1, h2, h3, h4, -⟩ := callTm_holds hO hty hS hP hB hcalls h hc hes
  exact ⟨r', r, h3, h4, h1, h2⟩

/-- **The value of an application that evaluation goes through**, at terms that have values. -/
theorem appTm_valued {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hA : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {tf t : CapTm} {ts : List CapTm}
    (h : appTm R L D S tf ts = some t) (hc : Called G O Pl D S M t.tm) (hf : tf.Valued O R L D M)
    (hts : ∀ t ∈ ts, t.Valued O R L D M) : t.Valued O R L D M := by
  obtain ⟨cs, w, es, hes⟩ := holds_vars (ts := tf :: ts) (List.forall_mem_cons.mpr ⟨hf, hts⟩)
  cases hes with
  | cons hf hes =>
  obtain ⟨r, r', _, h1, h2, h3, h4, -⟩ := appTm_holds hO hty hS hP hA hcalls h hc hf hes
  exact ⟨r', r, h3, h4, h1, h2⟩

end

end Inox.Certify
