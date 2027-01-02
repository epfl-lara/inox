/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
public import Inox.Rules.Coverage.GeneratorMergedSites
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# A check of `PrintedThroughViews` on a certificate

`printedCheck` reads a certificate's steps: for each instance that it finds (`Found`), the generator's template
of the body, the views that print its rows as the certificate's `define` steps, and the steps up to the last of
them; for each `Enables` step of a target that means its calls, a site of an instance for each blocker and
candidate. `printedThroughViews_of_check` shows that the check gives the premise of `enablesSemBP_of_printed`.
The instances are found by a search that the proof doesn't read (`findAll`): the check verifies what it finds.
The generator's operations `O r` are a parameter, with `Hyp` as a premise.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-! ## Checks of the parts of the premise -/

/-- `p` holds of each subterm of `t`. -/
def allSub (p : SmtTerm → Bool) (t : SmtTerm) : Bool :=
  p t && (argsOf t).attach.all fun a => allSub p a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

theorem allSub_sound {p : SmtTerm → Bool} {t : SmtTerm} (h : allSub p t = true) : ∀ x, SubIn t x → p x = true := by
  intro x hx
  induction hx with
  | refl => unfold allSub at h; exact (Bool.and_eq_true _ _ ▸ h).1
  | arg ha _ ih =>
    apply ih
    unfold allSub at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    exact h.2 _ ha

theorem bodiesOf_lt {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  unfold bodiesOf at h
  split at h <;> simp at h
  subst h; simp

/-- `p` holds of each subterm of `t`, in the bodies of its quantifiers too: the Bool form of `Free`. -/
def allFree (p : SmtTerm → Bool) (t : SmtTerm) : Bool :=
  p t && (argsOf t).attach.all (fun a => allFree p a.1) && (bodiesOf t).attach.all (fun b => allFree p b.1)
termination_by sizeOf t
decreasing_by
  · exact argsOf_lt a.2
  · exact bodiesOf_lt b.2

theorem free_of_allFree {p : SmtTerm → Bool} : ∀ t, allFree p t = true → Free (fun t => p t = false) t
  | t, h => by
    unfold allFree at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨by simp [h1], fun a ha => free_of_allFree a (h2 a ha), fun b hb => free_of_allFree b (h3 b hb)⟩
termination_by t => sizeOf t
decreasing_by
  · exact argsOf_lt ha
  · exact bodiesOf_lt hb

/-- No subterm of `t` is a call. -/
def freeB (o : Ops) (t : SmtTerm) : Bool := allFree (fun s => !o.call s) t

theorem free_of_freeB {o : Ops} {t : SmtTerm} (h : freeB o t = true) : Free (fun t => o.call t = true) t :=
  free_weakenP (fun u hu => by simp [hu]) (free_of_allFree t h)

/-- No let in `t` binds a variable of the name `x` again: the Bool form of `NoShadow`. -/
def noShadowB (x : native_String) (t : SmtTerm) : Bool :=
  allSub (fun u => match letOf u with
    | some (ms, _) => ms.all fun m => match letVarOf m with
      | some (y, _) => y != x
      | none => true
    | none => true) t

theorem noShadow_of_noShadowB {x : native_String} {t : SmtTerm} (h : noShadowB x t = true) : NoShadow x t := by
  intro u hu ms b hl m hm v hv
  have := allSub_sound h u hu
  simp only [hl, List.all_eq_true] at this
  have := this m hm
  simp [hv] at this

/-- `AndKept`, checked. -/
def andKeptB (q : SmtTerm) : Bool :=
  !isAndB q || (decide ((andParts q).foldr SmtTerm.and (.Boolean true) = q) && decide (SmtTerm.Boolean true ∉ andParts q))

/-- `OrKept`, checked. -/
def orKeptB (q : SmtTerm) : Bool :=
  !isOrB q || (decide ((orParts q).foldr SmtTerm.or (.Boolean false) = q) && decide (SmtTerm.Boolean false ∉ orParts q))

theorem andKept_of_B {q : SmtTerm} (h : andKeptB q = true) : AndKept q := fun hq => by
  simp only [andKeptB, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem orKept_of_B {q : SmtTerm} (h : orKeptB q = true) : OrKept q := fun hq => by
  simp only [orKeptB, hq, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

/-- The conditions of `Tame` at the root of `e`, where `hd` tells the symbols that may be the functions of calls
(`hd t = false` only where `t` is `Headless`). -/
def tameRootB (o : Ops) (hd : SmtTerm → Bool) (v : Bool) (e : SmtTerm) : Bool :=
  !o.special e &&
  (match assumeOf e with
    | some (c, _) => freeB o c && !mentions o.special 1000 c && allFree (fun s => (letVarOf s).isNone) c
    | none => true) &&
  (match letVarOf e with
    | some (x, w) => decide (e = .ite (.xor (.eq (.String x) (.String x)) (.Boolean true)) w w)
    | none => true) &&
  (match letOf e with
    | some (ms, b) => ms.all fun m => match letVarOf m with
      | some (x, _) => noShadowB x b
      | none => true
    | none => true) &&
  (match e with
    | .Apply f _ => !o.call f && (markOf f).isNone
    | _ => true) &&
  (match e with
    | .and _ _ => (!v || decide (2 ≤ (andParts e).length)) && (andParts e).all andKeptB
    | .or _ _ => (!v || decide (2 ≤ (orParts e).length)) && (orParts e).all orKeptB
    | .imp _ y => orKeptB y
    | _ => true) &&
  (bodiesOf e).all (fun b => allFree (fun s => !o.call s && (letVarOf s).isNone && !hd s) b) &&
  (argsOf e).all fun a => !hd (spine a).1 || o.call a || (match e with
    | .Apply f _ => decide (f = a)
    | _ => false)

/-- `e` is tame where `v` says whether `rec` visits it: its root and its operands are. -/
def tameAtB (o : Ops) (hd : SmtTerm → Bool) (v : Bool) (e : SmtTerm) : Bool :=
  tameRootB o hd v e && (argsOf e).attach.all fun a => tameAtB o hd (decide (a.1 ∈ visited e)) a.1
termination_by sizeOf e
decreasing_by exact argsOf_lt a.2

def tameB (o : Ops) (hd : SmtTerm → Bool) (e : SmtTerm) : Bool := tameAtB o hd true e

theorem tameAt_of_tameAtB {o : Ops} {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t) :
    ∀ v e, tameAtB o hd v e = true → TameAt o true v e
  | v, e, h => by
      unfold tameAtB at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      obtain ⟨hr, hargs⟩ := h
      unfold tameRootB at hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hl⟩, hns⟩, hf⟩, hshape⟩, hbod⟩, hhead⟩ := hr
      refine ⟨hs, fun c b hab => ?_, fun x w hv => ?_, fun ms b hlo m hm x w hv => ?_, fun f a he => ?_,
        fun x y he => ?_, fun x y he => ?_, fun x y he => ?_, fun b hb => ?_, fun a ha' hn hc => ?_,
        fun a ha' => tameAt_of_tameAtB hhd _ a (hargs a ha')⟩
      · rw [hab] at ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact ⟨fun _ => free_of_freeB ha.1.1, ha.1.2,
          free_weakenP (fun u hu => by simp_all) (free_of_allFree c ha.2)⟩
      · rw [hv] at hl; simpa using hl
      · rw [hlo] at hns
        simp only [List.all_eq_true] at hns
        have := hns m hm
        rw [hv] at this
        exact noShadow_of_noShadowB this
      · subst he
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
        exact hf
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hshape
        exact ⟨fun hv => by rcases hshape.1 with h | h <;> simp_all, fun q hq => andKept_of_B (hshape.2 q hq)⟩
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hshape
        exact ⟨fun hv => by rcases hshape.1 with h | h <;> simp_all, fun q hq => orKept_of_B (hshape.2 q hq)⟩
      · subst he
        exact orKept_of_B (by simpa using hshape)
      · refine free_weakenP (fun u hu => ?_) (free_of_allFree b (hbod b hb))
        rcases hu with hu | hu | hu
        · simp [hu]
        · cases hlv : letVarOf u <;> simp_all
        · cases hh : hd u
          · exact (hu (hhd u hh)).elim
          · simp
      · have := hhead a ha'
        cases hh : hd (spine a).1
        · exact (hn (hhd _ hh)).elim
        · rw [hh, hc] at this
          simp only [Bool.not_true, Bool.false_or] at this
          split at this
          · next f y => exact ⟨y, by simp only [decide_eq_true_eq] at this; rw [this]⟩
          · cases this
termination_by _ e => sizeOf e
decreasing_by exact argsOf_lt ha'

theorem tame_of_tameB {o : Ops} {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t) {e : SmtTerm}
    (h : tameB o hd e = true) : Tame o e :=
  tameAt_of_tameAtB hhd true e h

/-- The rows of the paths of `c` are printed by `define` steps of `sts` through `w` and `v`, and `v` expands
each blocker to its row; so are the meanings of the symbols, which `v` expands to them. -/
def printedB (w v : SmtTerm → SmtTerm) (c : Clauses) (sts : List Extend.Step) : Bool :=
  (c.paths.all fun x =>
    decide (v x.1 = v (andC [x.2.1, x.2.2.1])) &&
    sts.any fun st => match st with
      | .define B R => decide (__eo_to_smt B = w x.1) && decide (__eo_to_smt R = v (andC [x.2.1, x.2.2.1]))
      | _ => false) &&
  (mergedMeanings c).all fun x =>
    decide (v x.1 = v x.2) &&
    sts.any fun st => match st with
      | .define B R => decide (__eo_to_smt B = w x.1) && decide (__eo_to_smt R = v x.2)
      | _ => false

/-- The check of `PrintedInstance.MeansOk` on the meanings `ms`. -/
def meansB (r : TermSteps) (w v : SmtTerm → SmtTerm) (ms : List (SmtTerm × SmtTerm)) : Bool :=
  ms.all fun x =>
    (doneDefs r.fresh).all (fun d => !decide (d.1 = w x.1) || decide (d.2 = v x.2)) &&
    valueSortB (v x.2) && plainHead (v x.2) &&
    match w x.1 with
    | .UConst s _ => decide (Unreserved s)
    | _ => false

theorem meansOk_of_meansB {r : TermSteps} {I : PrintedInstance}
    (h : meansB r I.w I.v (mergedMeanings I.run.2.clauses) = true) : I.MeansOk r := by
  unfold meansB at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  refine ⟨fun x hx d hd h1 => ((h x hx).1.1.1 d hd).resolve_left (not_not.mpr h1), fun x hx => (h x hx).1.1.2,
    fun x hx => (h x hx).1.2, fun x hx => ?_⟩
  have h2 := (h x hx).2
  revert h2
  cases I.w x.1 <;> simp

theorem printedExp_of_printedB {w v : SmtTerm → SmtTerm} {c : Clauses} {sts : List Extend.Step}
    (h : printedB w v c sts = true) : PrintedExp w v c sts := by
  unfold printedB at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hp, hm⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => (hp x hx).1, fun x hx => ?_, fun x hx => (hm x hx).1⟩
  · obtain ⟨st, hst, hm⟩ := (hp x hx).2
    cases st <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨_, _, hst, hm.1, hm.2⟩
  · obtain ⟨st, hst, hm⟩ := (hm x hx).2
    cases st <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨_, _, hst, hm.1, hm.2⟩

/-! ## The instances -/

/-- What the search finds of an instance: the equation (by its place among the certificate's), its body with the
marks and the left side of its equation, the generator's start and call, the views as substitutions, whether the
body may fail, the first fresh number, and how many of the certificate's steps print it. -/
structure Found where
  ei : Nat
  e₀ : SmtTerm
  lhs : SmtTerm
  start : SmtTerm
  call : SmtTerm
  σw : List (native_String × SmtType × SmtTerm)
  σv : List (native_String × SmtType × SmtTerm)
  failing : Bool
  next : Nat
  k : Nat

instance : Inhabited Equation := ⟨{ term := default, args := [], params := [] }⟩

/-- The instance that `F` describes, with the generator's operations `o`. -/
def Found.inst (r : TermSteps) (o : Ops) (fu : SmtTerm → Nat) (F : Found) : PrintedInstance where
  o := o
  w := substSmt F.σw
  v := substSmt F.σv
  start := F.start
  call := F.call
  e₀ := F.e₀
  failing := F.failing
  next := F.next
  sts := r.fresh.take F.k
  e := (pathsOf r).eqs.getD F.ei default
  lhs := F.lhs
  fuel := fu F.e₀

set_option linter.internalConstructors false in
/-- No constant of `t` has a name that `nm` tells (where `mentionsName` looks). -/
def namesFreeB (nm : native_String → Bool) : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .Var _ _ => true
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst s' _ => !nm s'
  | .ite x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .not x1 => namesFreeB nm x1
  | .or x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .and x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .imp x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .xor x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .eq x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | ._at_purify x1 => namesFreeB nm x1
  | .plus x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .neg x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .mult x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .lt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .leq x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .gt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .geq x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .to_real x1 => namesFreeB nm x1
  | .to_int x1 => namesFreeB nm x1
  | .is_int x1 => namesFreeB nm x1
  | .abs x1 => namesFreeB nm x1
  | .uneg x1 => namesFreeB nm x1
  | .div x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .mod x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .divisible x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .int_pow2 x1 => namesFreeB nm x1
  | .int_log2 x1 => namesFreeB nm x1
  | .div_total x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .mod_total x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .select x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .store x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .map_diff x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .concat x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .extract x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .repeat x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvnot x1 => namesFreeB nm x1
  | .bvand x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvor x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvnand x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvnor x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvxor x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvxnor x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvcomp x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvneg x1 => namesFreeB nm x1
  | .bvadd x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvmul x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvudiv x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvurem x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsub x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsdiv x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsrem x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsmod x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvult x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvule x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvugt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvuge x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvslt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsle x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsgt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsge x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvshl x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvlshr x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvashr x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .zero_extend x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .sign_extend x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .rotate_left x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .rotate_right x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvuaddo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvnego x1 => namesFreeB nm x1
  | .bvsaddo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvumulo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsmulo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvusubo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvssubo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .bvsdivo x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .seq_empty _ => true
  | .str_len x1 => namesFreeB nm x1
  | .str_concat x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_substr x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_contains x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_replace x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_indexof x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_at x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_prefixof x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_suffixof x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_rev x1 => namesFreeB nm x1
  | .str_update x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_to_lower x1 => namesFreeB nm x1
  | .str_to_upper x1 => namesFreeB nm x1
  | .str_to_code x1 => namesFreeB nm x1
  | .str_from_code x1 => namesFreeB nm x1
  | .str_is_digit x1 => namesFreeB nm x1
  | .str_to_int x1 => namesFreeB nm x1
  | .str_from_int x1 => namesFreeB nm x1
  | .str_lt x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_leq x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_replace_all x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_replace_re x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_replace_re_all x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_indexof_re x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => namesFreeB nm x1
  | .re_mult x1 => namesFreeB nm x1
  | .re_plus x1 => namesFreeB nm x1
  | .re_exp x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_opt x1 => namesFreeB nm x1
  | .re_comp x1 => namesFreeB nm x1
  | .re_range x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_concat x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_inter x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_union x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_diff x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .re_loop x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .str_in_re x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .seq_unit x1 => namesFreeB nm x1
  | .seq_nth x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .str_indexof_re_split x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .seq_diff x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | ._at_strings_occur_index x1 x2 x3 => namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | ._at_strings_occur_index_re x1 x2 x3 =>
    namesFreeB nm x1 && namesFreeB nm x2 && namesFreeB nm x3
  | .choice _ _ x3 => namesFreeB nm x3
  | .set_empty _ => true
  | .set_singleton x1 => namesFreeB nm x1
  | .set_union x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .set_inter x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .set_minus x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .set_member x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .set_subset x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .qdiv x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .qdiv_total x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .forall _ _ x3 => namesFreeB nm x3
  | .exists _ _ x3 => namesFreeB nm x3
  | .bind _ _ x3 x4 => namesFreeB nm x3 && namesFreeB nm x4
  | .int_to_bv x1 x2 => namesFreeB nm x1 && namesFreeB nm x2
  | .ubv_to_int x1 => namesFreeB nm x1
  | .sbv_to_int x1 => namesFreeB nm x1

set_option maxHeartbeats 4000000 in
theorem namesFree_of_namesFreeB {nm : native_String → Bool} {s : native_String} :
    ∀ (t : SmtTerm), namesFreeB nm t = true → mentionsName s t = true → nm s = false
  | t, h, hm => by
    cases t <;> simp only [namesFreeB, mentionsName, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true,
      beq_iff_eq, Bool.not_eq_true', or_assoc, and_assoc] at h hm ⊢
    all_goals first
      | exact hm ▸ h
      | exact namesFree_of_namesFreeB _ h hm
      | (rcases hm with hm | hm <;> exact namesFree_of_namesFreeB _ (by simp_all) hm)
      | (rcases hm with hm | hm | hm <;> exact namesFree_of_namesFreeB _ (by simp_all) hm)
termination_by t => sizeOf t

/-- The check of `PrintedInstance.Ok` but for `Hyp` and the fuel, at the fuel `fu e₀`. -/
def okB (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) (nm : native_String → Bool) (fu : SmtTerm → Nat) (F : Found) :
    Bool :=
  let I := F.inst r o fu
  decide (F.ei < (pathsOf r).eqs.length) &&
  tameB o hd F.e₀ && namesFreeB nm F.e₀ &&
  printedB I.w I.v (genBody o F.start F.call F.e₀ F.failing F.next (fu F.e₀)).1 I.sts &&
  meansB r I.w I.v (mergedMeanings (genBody o F.start F.call F.e₀ F.failing F.next (fu F.e₀)).1) &&
  decide (I.v F.start = I.w F.start) &&
  (match I.w F.start with | .UConst _ _ => true | _ => false) &&
  decide (__eo_to_smt I.e.term = .eq F.lhs (plainOf F.e₀)) &&
  allSub (fun x => decide (I.w (plainOf x) = I.v (plainOf x))) F.e₀

/-- Where `nm` tells every fresh name, the check gives that the body mentions none. -/
theorem freshBelow_of_okB {r : TermSteps} {o : Ops} {hd : SmtTerm → Bool} {nm : native_String → Bool}
    (hnm : ∀ j pfx T s U, o.fresh j pfx T = .UConst s U → nm s = true) {fu : SmtTerm → Nat} {F : Found} (h : okB r o hd nm fu F = true) :
    FreshBelow o F.next F.e₀ := by
  unfold okB at h
  simp only [Bool.and_eq_true] at h
  intro j pfx T s U hf hm
  have := namesFree_of_namesFreeB F.e₀ h.1.1.1.1.1.1.2 hm
  rw [hnm j pfx T s U hf] at this; cases this

theorem ok_of_okB {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t)
    {nm : native_String → Bool} {fu : SmtTerm → Nat} {F : Found} (h : okB r o hd nm fu F = true)
    (hfu : FuelOk o F.e₀ (fu F.e₀)) : (F.inst r o fu).Ok r := by
  unfold okB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, ht⟩, -⟩, hp⟩, hmb⟩, hvs⟩, hs⟩, hterm⟩, hwv⟩ := h
  refine ⟨hO, .inr (tame_of_tameB hhd ht), printedExp_of_printedB hp, homo_substSmt _, hvs, ?_, ?_, hterm,
    meansOk_of_meansB (by rw [← mergedMeanings_genBody]; exact hmb),
    fun x hx => of_decide_eq_true (allSub_sound hwv x hx), hfu⟩
  · have key : ∀ t : SmtTerm, (match t with | .UConst _ _ => true | _ => false) = true → ∃ s T, t = .UConst s T := by
      intro t ht; cases t <;> simp_all
    exact key _ hs
  · show (pathsOf r).eqs.getD F.ei default ∈ (pathsOf r).eqs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

/-- The check of a blocker `b` and a candidate `q` of an `Enables` step at the place `i`, after the steps `pre`:
the literals under `b` clash, or `b` is the image of the blocker of a site of an instance printed before the step,
whose activation is that of a call `j` that the steps before activate, the view being the substitution of the
arguments of `j` on the body, and `q` the site's call with them. -/
def siteB (r : TermSteps) (o : Ops) (fu : SmtTerm → Nat) (Fs : List Found) (cyc : List SmtTerm) (pre : List Extend.Step) (i : Nat)
    (b : Eo.Term) (q : SmtTerm × SmtTerm) : Bool :=
  let p := pathsSemP (pathsOf r) cyc pre
  clashK (p.withNorm (p.under (__eo_to_smt b))) ||
  Fs.any fun F =>
    let I := F.inst r o fu
    decide (F.k ≤ i) &&
    I.sites.any fun s =>
      decide (__eo_to_smt b = I.w s.1) &&
      (candsOf (startCands r) cyc pre).any fun j =>
        decide (j.1 = I.w I.start) && decide (smtHead I.lhs = smtHead j.2) && paramsB I.e.params (smtArgs j.2) &&
        allSub (fun x => decide (substSmt (I.σ j) (plainOf x) = I.v (plainOf x))) I.e₀ &&
        (decide (q.2 = substSmt (I.σ j) s.2) || decide (q.2 = I.w s.2))

/-- The check of the `Enables` steps of the targets that mean their calls. -/
def enablesB (r : TermSteps) (o : Ops) (fu : SmtTerm → Nat) (Fs : List Found) : Bool :=
  let cyc := semTargets r
  (List.range r.fresh.length).all fun i =>
    match r.fresh[i]? with
    | some (.enables c bs) =>
      !isCyc cyc c || bs.all fun b => (startCands r).all fun q =>
        !decide (q.1 = __eo_to_smt c) || siteB r o fu Fs cyc (r.fresh.take i) i b q
    | _ => true

/-! ## The calls that the generator keeps -/

/-- Whether `t` has no mark (`Unmarked`). -/
def unmarkedB (t : SmtTerm) : Bool :=
  (markOf t).isNone && (argsOf t).attach.all fun a => unmarkedB a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

theorem unmarked_of_unmarkedB : ∀ {t : SmtTerm}, unmarkedB t = true → Unmarked t
  | t, h => by
    rw [unmarkedB] at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
    exact .mk h.1 fun a ha => unmarked_of_unmarkedB (h.2 ⟨a, ha⟩ (List.mem_attach _ _))
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-- Whether `rec` gives `e` back whatever the facts, as an operation of such arguments or a negation
(`Keep.op`, `Keep.not`). -/
def keepOpB (o : Ops) : SmtTerm → Bool
  | .not x => !o.special (.not x) && !isForall (.not x) && keepOpB o x
  | e => !o.special e && (assumeOf e).isNone && (letOf e).isNone && opCase e && !o.quotEq e &&
      (o.quotArg e).isNone && (o.classOf e).isNone && !(o.partialFns && o.construction e && (o.guard e).isSome) &&
      (o.truthOf e).isNone && (argsOf e).attach.all fun ⟨a, _⟩ => keepOpB o a
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | exact argsOf_lt ‹_›
    | exact argsOf_lt (by simp [argsOf])

theorem keep_of_keepOpB {o : Ops} (fs : List SmtTerm) : ∀ {e : SmtTerm}, keepOpB o e = true → Keep o fs e
  | e, h => by
    unfold keepOpB at h
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact .not h.1.1 h.1.2 (keep_of_keepOpB fs h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hl⟩, hc⟩, hq⟩, hqa⟩, hcl⟩, hg⟩, ht⟩, hargs⟩ := h
      exact .op hs ha hl hc ⟨hq, hqa, hcl, hg, ht⟩ fun a h => keep_of_keepOpB fs (hargs ⟨a, h⟩ (List.mem_attach _ _))
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | exact argsOf_lt ‹_›
    | (subst_vars; exact argsOf_lt (by simp [argsOf]))

theorem markOf_mem_argsOf {t b : SmtTerm} (h : markOf t = some b) : b ∈ argsOf t := by
  unfold markOf at h
  split at h
  · cases h; simp [argsOf]
  · split at h
    · cases h; simp [argsOf]
    · cases h
  · cases h

/-- The places of a term are among its subterms. -/
theorem subIn_of_within {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : Within L top e s) :
    SubIn e s := by
  induction h with
  | here => exact .refl
  | fn _ ih => exact .arg (by simp [argsOf]) ih
  | arg _ ih => exact .arg (by simp [argsOf]) ih
  | mark hm _ ih => exact .arg (markOf_mem_argsOf hm) ih
  | iteCond _ _ ih => exact .arg (by simp [argsOf]) ih
  | iteThen _ _ _ ih => exact .arg (by simp [argsOf]) ih
  | iteElse _ _ _ ih => exact .arg (by simp [argsOf]) ih
  | andL _ ih => exact .arg (by simp [argsOf]) ih
  | andR _ _ ih => exact .arg (by simp [argsOf]) ih
  | orL _ ih => exact .arg (by simp [argsOf]) ih
  | orR _ _ ih => exact .arg (by simp [argsOf]) ih
  | impL _ ih => exact .arg (by simp [argsOf]) ih
  | impR _ _ ih => exact .arg (by simp [argsOf]) ih
  | op ha _ ih => exact .arg (entered_sub_argsOf ha) ih

/-- Whether the calls of `e₀` have their arguments kept whatever the facts, and no marks (`KeptCalls`). -/
def keptCallsB (o : Ops) (e₀ : SmtTerm) : Bool :=
  allSub (fun s => !o.call s || ((argsOf s).all (keepOpB o) && unmarkedB s)) e₀

theorem keptCalls_of_keptCallsB {o : Ops} {e₀ : SmtTerm} (h : keptCallsB o e₀ = true) : KeptCalls o e₀ := by
  intro L s hs hc
  have := allSub_sound h s (subIn_of_within hs)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨fun a ha fs => keep_of_keepOpB fs (this.1 a ha), unmarked_of_unmarkedB this.2⟩

/-- The check that no condition of a body is deeper than the facts that the generator reads (`Deep`). -/
def deepB (e₀ : SmtTerm) : Bool := allSub (fun s => decide (condDepth s < 999)) e₀

theorem deep_of_deepB {e₀ : SmtTerm} (h : deepB e₀ = true) : Deep e₀ := fun s hs => by
  simpa using allSub_sound h s hs

/-- The literals that a place below `t` is under, that `t` gives (`WithinU`): its condition, where it is an `ite`
without a mark, both ways, and the left operand of a conjunction, a disjunction or an implication. -/
def condLits (t : SmtTerm) : List (SmtTerm × Bool) :=
  match t with
  | .ite c a b => if (markOf (.ite c a b)).isNone then [(c, true), (c, false)] else []
  | .and x _ => [(x, true)]
  | .or x _ => [(x, false)]
  | .imp x _ => [(x, true)]
  | _ => []

theorem condLits_of_withinU {U : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : WithinU U top e s) :
    ∀ l ∈ U, ∃ t, SubIn e t ∧ l ∈ condLits t := by
  induction h with
  | here => intro l hl; cases hl
  | fn _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | arg _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | mark hm _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (markOf_mem_argsOf hm) ht, hl⟩
  | iteCond _ _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | iteThen hm _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .refl, by simp [condLits, hm]⟩
    · obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | iteElse hm _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .refl, by simp [condLits, hm]⟩
    · obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | andL _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | andR _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .refl, by simp [condLits]⟩
    · obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | orL _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | orR _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .refl, by simp [condLits]⟩
    · obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | impL _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | impR _ ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .refl, by simp [condLits]⟩
    · obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (by simp [argsOf]) ht, hl⟩
  | op ha _ ih => intro l hl; obtain ⟨t, ht, hl⟩ := ih l hl; exact ⟨t, .arg (entered_sub_argsOf ha) ht, hl⟩

/-- What `KeptConds` asks of a literal (`KeptLit`), as a check. -/
def litOkB (o : Ops) (l : SmtTerm × Bool) : Bool :=
  keepOpB o l.1 && unmarkedB l.1 && (!l.2 || keepOpB o (andC [l.1])) &&
    (l.2 || (negClear 1000 l.1 && (orFlat l.1).all (fun x => negClear 1000 x && negClear 999 x &&
      (orFlat x).all fun z => negClear 1000 z && negClear 999 z) &&
      keepOpB o (orC [l.1])))

/-- Whether the conditions of `e₀` are kept (`KeptConds`). -/
def keptCondsB (o : Ops) (e₀ : SmtTerm) : Bool :=
  allSub (fun t => (condLits t).all (litOkB o)) e₀

theorem keptLit_of_litOkB {o : Ops} {l : SmtTerm × Bool} (hok : litOkB o l = true) :
    KeptLit o (negClear 1000) l := by
  unfold litOkB at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  obtain ⟨⟨⟨hk, hu'⟩, ha⟩, ho⟩ := hok
  refine ⟨fun fs => keep_of_keepOpB fs hk, unmarked_of_unmarkedB hu', fun h2 fs => ?_, fun h2 => ?_⟩
  · rcases ha with ha | ha
    · rw [h2] at ha; cases ha
    · exact keep_of_keepOpB fs ha
  · rcases ho with ho | ⟨⟨hn, hf⟩, hko⟩
    · rw [h2] at ho; cases ho
    · refine ⟨hn, fun x hx => ?_, fun fs => keep_of_keepOpB fs hko⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hf x hx
      exact ⟨⟨h1, h2⟩, fun z hz => h3 z hz⟩

theorem keptConds_of_keptCondsB {o : Ops} {e₀ : SmtTerm} (h : keptCondsB o e₀ = true) : KeptConds o e₀ := by
  intro U s hu l hl
  obtain ⟨t, ht, hlt⟩ := condLits_of_withinU hu l hl
  exact keptLit_of_litOkB (List.all_eq_true.mp (allSub_sound h t ht) l hlt)

/-- The literals that a place in the operand `a` of `t` is under, that `t` gives (`WithinU`): the condition of an
`ite` without a mark, the way of the branch `a` is, and the left operand of a conjunction, a disjunction or an
implication, where `a` is the right one. -/
def litsTo (t a : SmtTerm) : List (SmtTerm × Bool) :=
  match t with
  | .ite c x y =>
    if (markOf (.ite c x y)).isNone then (if a == x then [(c, true)] else []) ++ (if a == y then [(c, false)] else [])
    else []
  | .and x y => if a == y then [(x, true)] else []
  | .or x y => if a == y then [(x, false)] else []
  | .imp x y => if a == y then [(x, true)] else []
  | _ => []

/-- Whether the ways to the calls of `t` are kept (`KeptWay`), where those to `t` are if `ok`: at each call, the
literals of the way to it (`litOkB`) and the call itself (its arguments kept, no marks). Only the literals on the
way to a call are read: a condition below which there is no call can be anything. -/
def waysB (o : Ops) (ok : Bool) (t : SmtTerm) : Bool :=
  (!o.call t || (ok && (argsOf t).all (keepOpB o) && unmarkedB t)) &&
    (argsOf t).attach.all fun a => waysB o (ok && (litsTo t a.1).all (litOkB o)) a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

theorem waysB_arg {o : Ops} {ok : Bool} {t a : SmtTerm} (h : waysB o ok t = true) (ha : a ∈ argsOf t) :
    waysB o (ok && (litsTo t a).all (litOkB o)) a = true := by
  unfold waysB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
  exact h.2 a ha

theorem ok_of_and {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true _ _ ▸ h).1

theorem waysB_sound {o : Ops} {U : List (SmtTerm × Bool)} {top : Bool} {t s : SmtTerm} (h : WithinU U top t s) :
    ∀ {ok}, waysB o ok t = true → o.call s = true →
      ok = true ∧ (∀ l ∈ U, litOkB o l = true) ∧ (argsOf s).all (keepOpB o) = true ∧ unmarkedB s = true := by
  induction h with
  | here =>
    intro ok hw hc
    unfold waysB at hw
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hw
    exact ⟨hw.1.1.1, by simp, hw.1.1.2, hw.1.2⟩
  | fn _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | arg _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | mark hm _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (markOf_mem_argsOf hm)) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | iteCond _ _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | iteThen hm _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun l hl => ?_, h3⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h1.2 _ (by simp [litsTo, hm])
    · exact h2 l hl
  | iteElse hm _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun l hl => ?_, h3⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h1.2 _ (by simp [litsTo, hm])
    · exact h2 l hl
  | andL _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | andR _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun l hl => ?_, h3⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h1.2 _ (by simp [litsTo])
    · exact h2 l hl
  | orL _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | orR _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun l hl => ?_, h3⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h1.2 _ (by simp [litsTo])
    · exact h2 l hl
  | impL _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    exact ⟨ok_of_and h1, h2, h3⟩
  | impR _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (by simp [argsOf])) hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    refine ⟨h1.1, fun l hl => ?_, h3⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h1.2 _ (by simp [litsTo])
    · exact h2 l hl
  | op ha _ ih =>
    intro ok hw hc
    obtain ⟨h1, h2, h3⟩ := ih (waysB_arg hw (entered_sub_argsOf ha)) hc
    exact ⟨ok_of_and h1, h2, h3⟩

/-- Whether the ways to the calls of `e₀` are kept (`KeptWays`). -/
def keptWaysB (o : Ops) (e₀ : SmtTerm) : Bool := waysB o true e₀

theorem keptWays_of_keptWaysB {o : Ops} {e₀ : SmtTerm} (h : keptWaysB o e₀ = true) : KeptWays o e₀ := by
  intro L s hw hc
  obtain ⟨U₀, -, hwu₀⟩ := Within.used hw
  obtain ⟨-, -, hk, hu⟩ := waysB_sound hwu₀ h hc
  simp only [List.all_eq_true] at hk
  refine ⟨fun U hwu l hl => keptLit_of_litOkB ((waysB_sound hwu h hc).2.1 l hl),
    fun a ha fs => keep_of_keepOpB fs (hk a ha), unmarked_of_unmarkedB hu⟩

/-- **The check of `PrintedThroughViews`** on the instances `Fs`, and of the depth of their conditions. -/
def printedCheckOn (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) (nm : native_String → Bool) (fu : SmtTerm → Nat)
    (Fs : List Found) : Bool :=
  Fs.all (okB r o hd nm fu) && enablesB r o fu Fs && Fs.all (deepB ·.e₀)

theorem printedThroughViews_of_checkOn {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {nm : native_String → Bool} {Fs : List Found}
    {fu : SmtTerm → Nat} (h : printedCheckOn r o hd nm fu Fs = true) (hfu : ∀ F ∈ Fs, FuelOk o F.e₀ (fu F.e₀)) :
    PrintedThroughViews r (Fs.map (Found.inst r o fu)) := by
  unfold printedCheckOn at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hok, hen⟩, -⟩ := h
  refine ⟨fun I hI => ?_, fun pre c bs post hfr hc b hb q hq hqc => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact ok_of_okB hO hhd (hok F hF) (hfu F hF)
  · have hi : pre.length < r.fresh.length := by rw [hfr]; simp
    have hget : r.fresh[pre.length]? = some (.enables c bs) := by rw [hfr]; simp
    have hpre : r.fresh.take pre.length = pre := by rw [hfr]; simp
    unfold enablesB at hen
    simp only [List.all_eq_true, List.mem_range] at hen
    have h1 := hen pre.length hi
    rw [hget] at h1
    simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 b hb q hq
    simp only [hqc, decide_true, Bool.not_true, Bool.false_or] at h2
    rw [hpre] at h2
    unfold siteB at h2
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | ⟨F, hF, hk, s, hs, hbs, j, hj, ⟨⟨⟨⟨hj1, hh⟩, hpb⟩, hσ⟩, hq2⟩⟩
    · exact .inl h2
    refine .inr ⟨F.inst r o fu, List.mem_map_of_mem hF, s.1, s.2, hs, fun st hst => ?_, hbs, j, hj, hj1, hh, hpb,
      fun x hx => of_decide_eq_true (allSub_sound hσ x hx), hq2⟩
    rw [← hpre]
    exact List.take_subset_take_left _ hk hst

/-- **The `Enables` steps of the calls hold of a certificate that the check accepts**, where the merged sites of
its instances are accepted (`MergedSitesOk`). -/
theorem enablesSemBP_of_checkOn {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {nm : native_String → Bool}
    (hnm : ∀ j pfx T s U, o.fresh j pfx T = .UConst s U → nm s = true) {Fs : List Found}
    {fu : SmtTerm → Nat} (h : printedCheckOn r o hd nm fu Fs = true) (hfu : ∀ F ∈ Fs, FuelOk o F.e₀ (fu F.e₀))
    (hm : MergedSitesOk r (Fs.map (Found.inst r o fu))) (hR : ArgRunHyp o)
    (hRp : LetsTame.ReplHyp o) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true :=
  enablesSemBP_of_printed (printedThroughViews_of_checkOn hO hhd h hfu) hm (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hR) (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hRp) (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    unfold printedCheckOn at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact freshBelow_of_okB hnm (h.1.1 F hF)) fun I hI _ => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    unfold printedCheckOn at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact deep_of_deepB (h.2 F hF)

/-- `enablesSemBP_of_checkOn` for a program of `CallHyp`, whose merged arguments rerun the calls of their
branches (`CallHyp.argRunHyp`). -/
theorem CallHyp.enablesSemBP_of_checkOn {r : TermSteps} {o : Ops} (hO : CallHyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {nm : native_String → Bool}
    (hnm : ∀ j pfx T s U, o.fresh j pfx T = .UConst s U → nm s = true) {Fs : List Found}
    {fu : SmtTerm → Nat} (h : printedCheckOn r o hd nm fu Fs = true) (hfu : ∀ F ∈ Fs, FuelOk o F.e₀ (fu F.e₀))
    (hm : MergedSitesOk r (Fs.map (Found.inst r o fu))) (hRp : LetsTame.ReplHyp o) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true :=
  Sites.enablesSemBP_of_checkOn hO.toHyp hhd hnm h hfu hm (hO.argRunHyp hRp) hRp

/-! ## The search for the instances

What the proof doesn't read: it finds, for each call that a start activates and each equation of its function,
the views that print the rows of the template as `define` steps, by matching the template's rows against the
steps, the fresh symbols and the parameters being the variables of the patterns. -/

/-- A binding of the variables of the patterns: a name and a sort, and a term. -/
abbrev Binding := List (native_String × SmtType × SmtTerm)

/-- Matches the pattern `p` against `t`, where the constants that `pv` says are variables. -/
partial def matchT (pv : native_String → Bool) (σ : Binding) : SmtTerm → SmtTerm → Option Binding
  | .UConst s T, t =>
    if pv s then
      match σ.find? (fun e => e.1 == s && e.2.1 == T) with
      | some e => if e.2.2 == t then some σ else none
      | none => some ((s, T, t) :: σ)
    else if t == .UConst s T then some σ else none
  | p, t =>
    let ps := argsOf p
    let ts := argsOf t
    if ps.isEmpty then (if p == t then some σ else none)
    else if ps.length != ts.length || withArgsOf p ts != t then none
    else (ps.zip ts).foldlM (fun σ (x, y) => matchT pv σ x y) σ

/-- The names of the constants of `t`. -/
def constNames (t : SmtTerm) : List native_String :=
  (match t with | .UConst s _ => [s] | _ => []) ++ (argsOf t).attach.flatMap fun a => constNames a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

/-- The left side and the body with its marks of an equation: that of the equations `ls` with every let marked
(`letEquations`) of the same left side and of the same body once unmarked, if there is one, and otherwise that of
its `source`, whose lets are marked only around assumptions. -/
def bodyOf (ls : List SmtTerm) (e : Equation) : Option (SmtTerm × SmtTerm) :=
  match __eo_to_smt e.term with
  | .eq lhs rhs =>
    let lets := ls.findSome? fun l => match l with
      | .eq l' src => if l' == lhs && plainOf src == rhs then some src else none
      | _ => none
    match lets with
    | some src => some (lhs, src)
    | none =>
      match e.source.map __eo_to_smt with
      | some (.eq _ src) => if plainOf src == rhs then some (lhs, src) else none
      | some _ => none
      | none => some (lhs, rhs)
  | _ => none

/-- The instance of the equation `e` (the `ei`-th) for the start `st` of the call `call`, if the rows of its
template are printed: each row is matched against the first `define` step that prints it, with the blockers
that the row mentions seen as their own rows. -/
def findOne (r : TermSteps) (o : Ops) (ls : List SmtTerm) (ei : Nat) (e : Equation) (st call : SmtTerm) :
    Option Found := do
  let (lhs, e₀) ← bodyOf ls e
  let params := e.params.map (·.1)
  let fixed := (constNames e₀ ++ constNames lhs).filter fun s => !params.contains s
  let mstart := SmtTerm.UConst (native_string_lit "m.start") .Bool
  let mcall := SmtTerm.UConst (native_string_lit "m.call") (__smtx_typeof lhs)
  let cl := (genBody o mstart mcall e₀ true 0).1
  -- the symbols that the template defines: the blockers of its rows and the symbols of its meanings. Those of
  -- the meanings that the checker defines (`mergedMeanings`) must be printed; the others, such as those of the
  -- lets that Inox keeps, are matched where the certificate defines them, and otherwise are variables
  let ms := mergedMeanings cl
  let extras := cl.meanings.filter fun m => !ms.contains m
  let own0 := cl.paths.flatMap (fun (b, _, _, _) => constNames b) ++ cl.meanings.flatMap fun m => constNames m.1
  let made := [native_string_lit "m.start", native_string_lit "m.call"] ++ own0 ++
    cl.paths.flatMap fun (_, g, c, _) => constNames g ++ constNames c
  -- a symbol that the template defines is a variable only where it is defined (`h`): elsewhere it is in place of
  -- its definition, once that is matched
  let pvAt (own : List native_String) (h : native_String) (s : native_String) : Bool :=
    params.contains s || (made.contains s && !fixed.contains s && (!own.contains s || s == h))
  let σ0 ← matchT (pvAt own0 (native_string_lit "m.start")) [(native_string_lit "m.start", .Bool, st)] lhs call
  let defs : List (Nat × SmtTerm × SmtTerm) := r.fresh.zipIdx.filterMap fun (s, i) => match s with
    | .define c rhs => some (i, __eo_to_smt c, __eo_to_smt rhs)
    | _ => none
  -- the rows and the meanings, each symbol bound to the certificate's constant (`w`) and to its expanded
  -- definition (`v`), each once the symbols that its definition mentions are; with whether it must be printed
  let items : List ((SmtTerm × SmtTerm) × Bool) :=
    (cl.paths.map fun (b, g, c, _) => ((b, andC [g, c]), true)) ++ ms.map (·, true) ++ extras.map (·, false)
  let step (own : List native_String) (acc : Binding × Binding × Nat) (x : SmtTerm × SmtTerm) :
      Option (Binding × Binding × Nat) := do
    let (σw, σx, k) := acc
    let .UConst s T := x.1 | none
    let row := substSmt (σx ++ σw) x.2
    defs.findSome? fun (i, B, R) => do
      let σw' ← matchT (pvAt own s) σw x.1 B
      let σw'' ← matchT (pvAt own s) σw' row R
      some (σw'', (s, T, R) :: σx, max k (i + 1))
  let rec pass : Nat → List native_String → Binding × Binding × Nat → List ((SmtTerm × SmtTerm) × Bool) →
      Option (Binding × Binding × Nat)
    | _, _, acc, [] => some acc
    | 0, _, _, _ => none
    | n + 1, own, acc, xs =>
      let (acc', rest) := xs.foldl (fun (acc, rest) x => match step own acc x.1 with
        | some acc' => (acc', rest)
        | none => (acc, rest ++ [x])) (acc, [])
      if rest.length != xs.length then pass n own acc' rest
      else
        -- stuck: the meanings that needn't be printed and aren't become variables
        let opt := rest.filter (!·.2)
        if opt.isEmpty then none
        else pass n (own.filter fun s => !(opt.flatMap fun x => constNames x.1.1).contains s) acc'
          (rest.filter (·.2))
  let (σw, σx, k) ← pass (items.length + 1) own0 (σ0, [], 0) items
  some { ei, e₀, lhs, start := mstart, call := mcall, σw, σv := σx ++ σw, failing := true, next := 0, k }

/-- The instances of the certificate that the search finds, with the bodies of the equations `ls` with every let
marked (`letEquations`). -/
def findAll (r : TermSteps) (o : Ops) (ls : List SmtTerm := []) : List Found :=
  (pathsOf r).eqs.zipIdx.flatMap fun (e, ei) =>
    (startCands r).filterMap fun (st, call) =>
      match bodyOf ls e with
      | some (lhs, _) => if smtHead lhs == smtHead call then findOne r o ls ei e st call else none
      | none => none

/-- **The check of `PrintedThroughViews`** on a certificate, with the generator's operations `o`, where `hd` tells
the symbols that may be the functions of calls, and the equations `ls` with every let marked (`letEquations`,
read through `__eo_to_smt`). -/
def printedCheck (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) (nm : native_String → Bool) (ls : List SmtTerm := []) :
    Bool :=
  printedCheckOn r o hd nm genFuel (findAll r o ls)

/-- At the model's fuel, where the refinements have no calls (`Hyp.truthPlain`). -/
theorem printedThroughViews_of_check {r : TermSteps} {o : Ops} {ls : List SmtTerm} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {nm : native_String → Bool} (h : printedCheck r o hd nm ls = true) :
    PrintedThroughViews r ((findAll r o ls).map (Found.inst r o genFuel)) :=
  printedThroughViews_of_checkOn hO hhd h fun _ _ => fuelOk_plain hO (Nat.le_refl _)

end Sites

end Inox.Rules.Coverage.Gen
