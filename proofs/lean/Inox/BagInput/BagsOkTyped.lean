/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncodes
public import Inox.BagInput.AnnBag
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
# Typed expressions check the elements of their bags

`bagsOk_of_typed`: an expression that type checks (`type_of`), without propositions, passes
`bagsOk` at a configuration that takes the bags of every type with an equality and without the
datatype of the encoder. Every operation on bags that `type_of` accepts asks the rule of typing on
the elements of bags (`bag_elem_type`) of the type of its elements, and that type doesn't mention
the datatype of the encoder (`noBag_type_of`) when the types that the expression starts from don't:
those of its context, of its annotations, of the substitution, of the fields of the constructors
and of the results of the instances. `bagsOk_K_of_typed` gives it at `K_of C`, where the rule gives
the kind that `okTy` asks (`foKind_eq_type`).

The propositions are left out: `type_of` doesn't type their subterms, which `bagsOk` reads.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

/-- The propositions: the expressions whose subterms `type_of` doesn't type (all of them, or the
assumption of `PropAssume`). -/
def propE : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .PropAssume _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

theorem gapE_of_propE (K : EncCfg) (hq : K.quant = false) : ∀ e : Expr, propE e = true → gapE K e = true := by
  intro e h; cases e <;> simp_all [propE, gapE]

/-- The types of the variables of a context don't mention the datatype of the encoder. -/
def CtxNoBag (N : Names) (ctx : List Param) : Prop := ∀ x u, ctx_type ctx x = some u → noBag N u = true

/-- What `bagsOk` needs past typing: `p` holds of the propositions, and the configuration takes the
bags of the types with an equality without the datatype of the encoder. -/
def BagHyps (N : Names) (p : Expr → Bool) (K : EncCfg) (P : Program) : Prop :=
  (∀ e, propE e = true → p e = true) ∧
    ∀ t, noBag N t = true → bag_elem_type P t = true → K.elemOk t = true

theorem p_of_anyE {p : Expr → Bool} {q : Ty → Bool} {e : Expr} (h : anyE p q e = false) :
    p e = false := by
  unfold anyE at h
  cases hp : p e
  · rfl
  · simp [hp] at h

/-! ## Lemmas on the program -/

theorem mem_of_lookup_ctor : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fl :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_ctor h)

theorem mem_of_ctor_sort {cs : List Constructor} {c s : Id} (h : ctor_sort cs c = some s) :
    ∃ c' fl, Constructor.Constructor c' s fl ∈ cs := by
  unfold ctor_sort at h
  split at h
  · cases h; rename_i c' fl hl; exact ⟨c', fl, mem_of_lookup_ctor hl⟩
  · cases h

theorem mem_of_find_instance : ∀ {gt : List Inst} {g : Id} {tps : List Ty} {i : Inst},
    find_instance gt g tps = some i → i ∈ gt
  | [], _, _, _, h => by simp [find_instance] at h
  | .Instance h us ts u :: gt, g, tps, i, hf => by
    simp only [find_instance] at hf
    split at hf
    · cases hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_find_instance hf)
  | .Interp .. :: gt, g, tps, i, hf
  | .Assumption .. :: gt, g, tps, i, hf => by
    simp only [find_instance] at hf
    exact List.mem_cons_of_mem _ (mem_of_find_instance hf)

theorem mem_of_find_interp : ∀ {gt : List Inst} {f : Id} {tps : List Ty} {i : Inst},
    find_interp gt f tps = some i → i ∈ gt
  | [], _, _, _, h => by simp [find_interp] at h
  | .Interp h us ts u :: gt, f, tps, i, hf => by
    simp only [find_interp] at hf
    split at hf
    · cases hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_find_interp hf)
  | .Instance .. :: gt, f, tps, i, hf
  | .Assumption .. :: gt, f, tps, i, hf => by
    simp only [find_interp] at hf
    exact List.mem_cons_of_mem _ (mem_of_find_interp hf)

theorem field_type_mem : ∀ {fs : List Param} {sel : Id} {t : Ty},
    field_type sel fs = some t → t ∈ param_types fs
  | [], _, _, h => by simp [field_type] at h
  | .Param f u :: fs, sel, t, h => by
    simp only [field_type] at h
    simp only [param_types]
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (field_type_mem h)

section
variable {N : Names}

theorem ctxNoBag_zip {ids : List Id} {ts : List Ty} (h : noBags N ts = true) :
    CtxNoBag N (zip_params ids ts) := fun _ u hx => noBags_mem h u (ctx_type_zip_mem hx)

theorem ctxNoBag_cons {ctx : List Param} {y : Id} {t : Ty} (ht : noBag N t = true)
    (h : CtxNoBag N ctx) : CtxNoBag N (.Param y t :: ctx) := fun x u hx => by
  simp only [ctx_type] at hx
  split at hx
  · cases hx; exact ht
  · exact h x u hx

theorem noBag_selector_types {s : Id} {s' : List Param} {sel : Id} (hs' : CtxNoBag N s') :
    ∀ {l : List Constructor}, (∀ c srt fl, Constructor.Constructor c srt fl ∈ l → noBagPs N fl = true) →
      ∀ t ∈ selector_types l s s' sel, noBag N t = true
  | [], _, t, ht => by simp [selector_types] at ht
  | .Constructor c s2 fl :: l, hl, t, ht => by
    have hl' : ∀ c srt fl, Constructor.Constructor c srt fl ∈ l → noBagPs N fl = true :=
      fun c srt fl h => hl c srt fl (List.mem_cons_of_mem _ h)
    simp only [selector_types] at ht
    split at ht
    · split at ht
      · rename_i u hu
        rcases List.mem_cons.1 ht with rfl | ht
        · exact noBag_erase N _ (noBag_subst hs' _ (noBags_mem
            (noBags_param_types (hl c s2 fl List.mem_cons_self)) u (field_type_mem hu)))
        · exact noBag_selector_types hs' hl' t ht
      · exact noBag_selector_types hs' hl' t ht
    · exact noBag_selector_types hs' hl' t ht

theorem noBag_selector_type {cs : List Constructor} {ss : List ADTSort} {s sel : Id} {tps : List Ty}
    {T : Ty} (hcs : ∀ c srt fl, Constructor.Constructor c srt fl ∈ cs → noBagPs N fl = true)
    (htps : noBags N tps = true) (h : selector_type cs ss s tps sel = some T) : noBag N T = true := by
  unfold selector_type at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          exact noBag_selector_types (ctxNoBag_zip htps) hcs _ (by rename_i h _; rw [h]; exact List.mem_cons_self)
        · cases h
      · cases h
    · cases h
  · cases h

theorem noBag_type_at : ∀ {ts : List Ty} {i : Int} {T : Ty}, noBags N ts = true →
    type_at ts i = some T → noBag N T = true
  | [], _, _, _, h => by simp [type_at] at h
  | t :: ts, i, T, hn, h => by
    simp only [noBags, Bool.and_eq_true] at hn
    unfold type_at at h
    split at h
    · cases h; exact hn.1
    · exact noBag_type_at hn.2 h

theorem bag_op_type_inv' {P : Program} {a b : Option Ty} {T : Ty} (h : bag_op_type P a b = some T) :
    ∃ t, a = some (.BagType t) ∧ b = some (.BagType t) ∧ T = .BagType t ∧ bag_elem_type P t = true := by
  unfold bag_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; obtain ⟨h, h'⟩ := h; subst h; exact ⟨_, rfl, rfl, rfl, h'⟩
      · cases h
    · cases h
  · cases h

end

/-! ## The induction -/

section Main
variable {N : Names} {K : EncCfg} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
  {sub : List Param} {p : Expr → Bool}

set_option hygiene false in
/-- The hypothesis of induction at a subexpression in the same context. -/
local macro "ihc" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) _ _ hctx
  (by simp only [anyE, Bool.or_eq_false_iff] at hg; simp [hg]) $h)

set_option hygiene false in
/-- The hypothesis of induction at a list of subexpressions. -/
local macro "ihl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _ $h
  (by simp only [anyE, Bool.or_eq_false_iff] at hg; simp [hg]))

set_option hygiene false in
/-- The hypothesis of induction at a list of pairs. -/
local macro "ihp" a:term:max h:term:max : term => `(IHP $a (by simp at hs; omega) _ _ $h
  (by simp only [anyE, Bool.or_eq_false_iff] at hg; simp [hg]))

set_option maxHeartbeats 4000000 in
/-- Both lemmas at once, by induction on the size of the expression. -/
theorem typed_lt
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → (s != N.wbag) = true ∧ noBagPs N fl = true)
    (hgt : InstResults (noBag N) gt)
    (hsub : CtxNoBag N sub) : ∀ n (e : Expr), sizeOf e < n → ∀ (ctx : List Param) (T : Ty),
    CtxNoBag N ctx → anyE p (nbq N) e = false →
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T →
    noBag N T = true ∧ (BagHyps N p K (.Program fs cs ss is' eqv ft) →
      bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx e = true) := by
  have hfl : ∀ c srt fl, Constructor.Constructor c srt fl ∈ cs → noBagPs N fl = true :=
    fun c srt fl h => (hcs c srt fl h).2
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T hctx hg hT
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty),
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts → anyL p (nbq N) es = false →
      noBags N ts = true ∧ (BagHyps N p K (.Program fs cs ss is' eqv ft) →
        bagsOkL K (.Program fs cs ss is' eqv ft) gt sub ctx es = true) := by
    intro es
    induction es with
    | nil =>
      intro _ ts h _
      simp only [type_of_list, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ => rfl⟩
    | cons a es ih =>
      intro hs' ts h hg'
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [anyL, Bool.or_eq_false_iff] at hg'
          simp only [List.cons.sizeOf_spec] at hs'
          have ea := IH a (by omega) ctx t hctx hg'.1 ht
          have er := ih (by omega) us hus hg'.2
          refine ⟨by simp [noBags, ea.1, er.1], fun hb => ?_⟩
          simp only [bagsOkL, Bool.and_eq_true]
          exact ⟨ea.2 hb, er.2 hb⟩
  have IHP : ∀ (es : List ExprPair), sizeOf es < n → ∀ (k v : Ty),
      type_of_pairs (.Program fs cs ss is' eqv ft) gt sub ctx k v es = true →
      anyPairs p (nbq N) es = false → BagHyps N p K (.Program fs cs ss is' eqv ft) →
        bagsOkP K (.Program fs cs ss is' eqv ft) gt sub ctx es = true := by
    intro es
    induction es with
    | nil => intro _ _ _ _ _ _; rfl
    | cons q es ih =>
      obtain ⟨a, b⟩ := q
      intro hs' k v h hg' hb
      simp only [type_of_pairs, Bool.and_eq_true] at h
      simp only [anyPairs, Bool.or_eq_false_iff] at hg'
      simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs'
      have ea := IH a (by omega) ctx k hctx hg'.1.1 (is_type_inv h.1.1)
      have eb := IH b (by omega) ctx v hctx hg'.1.2 (is_type_inv h.1.2)
      simp only [bagsOkP, Bool.and_eq_true]
      exact ⟨⟨ea.2 hb, eb.2 hb⟩, ih (by omega) k v h.2 hg'.2 hb⟩
  -- The propositions: `p` holds of them.
  have hprop : propE e = true → BagHyps N p K (.Program fs cs ss is' eqv ft) → False := fun he hb => by
    have := hb.1 e he
    rw [p_of_anyE hg] at this; cases this
  cases e with
  | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b | BVAnd a b
  | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b | FPMax a b
  | FPMin a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, -⟩ := scalar_2_inv hT
    have ea := ihc a ha; have eb := ihc b hb
    exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
  | LessThan a b | LessEquals a b | GreaterThan a b | GreaterEquals a b | FPEquals a b
  | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, -⟩ := scalar_2_inv ht
    have ea := ihc a ha; have eb := ihc b hb
    exact ⟨rfl, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
  | UMinus a | BVNot a | FPUMinus a | FPAbs a =>
    simp only [type_of] at hT
    obtain ⟨ha, -⟩ := scalar_1_inv hT
    have ea := ihc a ha
    exact ⟨ea.1, fun h => by simp only [bagsOk]; exact ea.2 h⟩
  | FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
  | FPIsSubnormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, -⟩ := scalar_1_inv ht
    have ea := ihc a ha
    exact ⟨rfl, fun h => by simp only [bagsOk]; exact ea.2 h⟩
  | FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, -⟩ := scalar_2_inv hT
      have er := ihc r (is_type_inv hr); have ea := ihc a ha; have eb := ihc b hb
      exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨er.2 h, ea.2 h⟩, eb.2 h⟩⟩
    · cases hT
  | FPFMA r a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, -⟩ := scalar_2_inv hT
      obtain ⟨t, htc⟩ := is_some_type_inv hr.2
      obtain ⟨-, hc, -⟩ := scalar_2_inv htc
      have er := ihc r (is_type_inv hr.1); have ea := ihc a ha; have eb := ihc b hb
      have ec := ihc c hc
      exact ⟨ea.1, fun h => by
        simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨⟨er.2 h, ea.2 h⟩, eb.2 h⟩, ec.2 h⟩⟩
    · cases hT
  | FPRound r a | Sqrt r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, -⟩ := scalar_1_inv hT
      have er := ihc r (is_type_inv hr); have ea := ihc a ha
      exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨er.2 h, ea.2 h⟩⟩
    · cases hT
  | FPCast ex m r a | FPToBV ex m r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr; cases hT; replace hr := hr.2
      obtain ⟨t, hta⟩ := is_some_type_inv hr.2
      obtain ⟨ha, -⟩ := scalar_1_inv hta
      have er := ihc r (is_type_inv hr.1); have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨er.2 h, ea.2 h⟩⟩
    · cases hT
  | FPFromBinary ex m a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr; cases hT
      obtain ⟨t, hta⟩ := is_some_type_inv hr.2
      obtain ⟨ha, -⟩ := scalar_1_inv hta
      have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | FPToReal a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr; cases hT
      obtain ⟨t, hta⟩ := is_some_type_inv hr
      obtain ⟨ha, -⟩ := scalar_1_inv hta
      have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | BVNarrowingCast a w | BVWideningCast a w =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha
      split at hT
      · cases hT
        have ea := ihc a ha
        exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
      · cases hT
    · cases hT
  | BVUnsignedToSigned a | BVSignedToUnsigned a
  | BVToInt a =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha; cases hT
      have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | IntToBV w sg a =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha; cases hT
      have ea := ihc a (is_type_inv ha.2)
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | StringLength a =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha; cases hT
      have ea := ihc a (is_type_inv ha)
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | StringConcat a b | Implies a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hab; cases hT
      have ea := ihc a (is_type_inv hab.1); have eb := ihc b (is_type_inv hab.2)
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
    · cases hT
  | SubString a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i habc; cases hT
      have ea := ihc a (is_type_inv habc.1.1); have eb := ihc b (is_type_inv habc.1.2)
      have ec := ihc c (is_type_inv habc.2)
      exact ⟨by simp [noBag], fun h => by
        simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨ea.2 h, eb.2 h⟩, ec.2 h⟩⟩
    · cases hT
  | IntegerLiteral _ | BooleanLiteral _ | UnitLiteral | FractionLiteral _ _ | RoundNearestTiesToEven
  | RoundNearestTiesToAway | RoundTowardPositive | RoundTowardNegative | RoundTowardZero =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    exact ⟨by simp [noBag], fun _ => by simp [bagsOk]⟩
  | CharLiteral _ | BVLiteral _ _ _ | FPLiteral _ _ _ | StringLiteral _ =>
    simp only [type_of] at hT
    split at hT
    · cases hT; exact ⟨by simp [noBag], fun _ => by simp [bagsOk]⟩
    · cases hT
  | Error => simp [type_of] at hT
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      exact ⟨noBag_erase N t (hctx x t h), fun _ => by simp [bagsOk]⟩
  | Let y v b =>
    simp only [type_of] at hT
    cases hv : type_of (.Program fs cs ss is' eqv ft) gt sub ctx v with
    | none => simp [hv] at hT
    | some t =>
      simp only [hv] at hT
      have ev := ihc v hv
      have eb := IH b (by simp at hs; omega) _ _ (ctxNoBag_cons ev.1 hctx)
        (by simp only [anyE, Bool.or_eq_false_iff] at hg; simp [hg]) hT
      exact ⟨eb.1, fun h => by simp only [bagsOk, hv, Bool.and_eq_true]; exact ⟨ev.2 h, eb.2 h⟩⟩
  | Lambda ps b =>
    simp only [type_of] at hT
    cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
    | none => simp [hb] at hT
    | some u =>
      simp only [hb] at hT
      split at hT
      case isFalse => cases hT
      simp only [Option.some.injEq] at hT; subst hT
      have hnb : noBagPs N ps = true := noBagPs_of_any (by
        simp only [anyE, Bool.or_eq_false_iff] at hg; exact hg.2.1)
      have hts : noBags N (erase_all (subst_types sub (param_types ps))) = true :=
        noBags_erase N _ (noBags_subst hsub _ (noBags_param_types hnb))
      have hctx' : CtxNoBag N (append_params (zip_params (param_ids ps)
          (erase_all (subst_types sub (param_types ps)))) ctx) := fun x u hx => by
        rw [Inox.Encoded.ctx_type_zip x _ _ ctx (param_tys_length sub ps)] at hx
        split at hx
        · exact ctxNoBag_zip hts x u hx
        · exact hctx x u hx
      have eb := IH b (by simp at hs; omega) _ _ hctx'
        (by simp only [anyE, Bool.or_eq_false_iff] at hg; simp [hg]) hb
      exact ⟨by simp [noBag, hts, eb.1], fun h => by simp only [bagsOk]; exact eb.2 h⟩
  | Assume a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha
      have ea := ihc a (is_type_inv ha); have eb := ihc b hT
      exact ⟨eb.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
    · cases hT
  | IfExpr c a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hc
      have ec := ihc c (is_type_inv hc)
      split at hT
      · rename_i he
        cases a <;> simp [is_error] at he
        have eb := ihc b hT
        exact ⟨eb.1, fun h => by simp [bagsOk, ec.2 h, eb.2 h]⟩
      · split at hT
        · rename_i _ he
          cases b <;> simp [is_error] at he
          have ea := ihc a hT
          exact ⟨ea.1, fun h => by simp [bagsOk, ec.2 h, ea.2 h]⟩
        · cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
          | none => simp [ha] at hT
          | some t =>
            cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
            | none => simp [ha, hb] at hT
            | some u =>
              simp only [ha, hb] at hT
              split at hT
              · cases hT
                have ea := ihc a ha; have eb := ihc b hb
                exact ⟨ea.1, fun h => by
                  simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨ec.2 h, ea.2 h⟩, eb.2 h⟩⟩
              · cases hT
    · cases hT
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · obtain rfl := comparing_inv hT
          have ea := ihc a ha; have eb := ihc b hb
          exact ⟨by simp [noBag], fun h => by
            simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
        · cases hT
  | Not a =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha; cases hT
      have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | And es | Or es =>
    simp only [type_of] at hT
    split at hT
    · rename_i ts hts
      split at hT
      · cases hT
        have el := ihl es hts
        exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact el.2 h⟩
      · cases hT
    · cases hT
  | Tuple es =>
    simp only [type_of] at hT
    unfold map_tuple_type at hT
    split at hT
    · rename_i ts hts; cases hT
      have el := ihl es hts
      exact ⟨by simp [noBag, el.1], fun h => by simp only [bagsOk]; exact el.2 h⟩
    · cases hT
  | TupleSelect a i =>
    simp only [type_of] at hT
    split at hT
    · rename_i ts ha
      split at hT
      · have ea := ihc a ha
        exact ⟨noBag_type_at (by simpa [noBag] using ea.1) hT, fun h => by
          simp only [bagsOk]; exact ea.2 h⟩
      · cases hT
    · cases hT
  | IsConstructor a _ =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha; cases hT
      have ea := ihc a ha
      exact ⟨by simp [noBag], fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | ADTSelector a sel =>
    simp only [type_of] at hT
    split at hT
    · rename_i s tps ha
      have ea := ihc a ha
      have htps : noBags N tps = true := by
        have := ea.1; simp only [noBag, Bool.and_eq_true] at this; exact this.2
      exact ⟨noBag_selector_type hfl htps hT, fun h => by simp only [bagsOk]; exact ea.2 h⟩
    · cases hT
  | ADT c tps args =>
    simp only [type_of] at hT
    cases hcs' : ctor_sort cs c with
    | none => simp [hcs'] at hT
    | some s =>
      cases hfs : field_types cs ss s (erase_all (subst_types sub tps)) c with
      | none => simp [hcs', hfs] at hT
      | some fts =>
        cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
        | none => simp [hcs', hfs, hats] at hT
        | some ats =>
          simp only [hcs', hfs, hats] at hT
          split at hT
          · cases hT
            have el := ihl args hats
            have hnb : noBags N tps = true := noBags_of_any (by
              simp only [anyE, Bool.or_eq_false_iff] at hg; exact hg.2.1)
            obtain ⟨c', fl, hm⟩ := mem_of_ctor_sort hcs'
            have hsw := (hcs c' s fl hm).1
            refine ⟨?_, fun h => by simp only [bagsOk]; exact el.2 h⟩
            simp only [noBag, Bool.and_eq_true]
            exact ⟨hsw, noBags_erase N _ (noBags_subst hsub _ hnb)⟩
          · cases hT
  | FunctionInvocation g tps args =>
    simp only [type_of] at hT
    cases hfi : find_instance gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨nm, itps, ts, u⟩ | ⟨_, _, _, _⟩ | _ := inst
      rotate_left
      · simp [hfi] at hT
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT
          have el := ihl args hats
          exact ⟨noBag_erase N u (hgt.1 _ _ _ _ (mem_of_find_instance hfi)), fun h => by
            simp only [bagsOk]; exact el.2 h⟩
        · cases hT
  | UninterpretedCall g tps args =>
    simp only [type_of] at hT
    cases hfi : find_interp gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨_, _, _, _⟩ | ⟨nm, itps, ts, u⟩ | _ := inst
      · simp [hfi] at hT
      rotate_left
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT
          have el := ihl args hats
          exact ⟨noBag_erase N u (hgt.2 _ _ _ _ (mem_of_find_interp hfi)), fun h => by
            simp only [bagsOk]; exact el.2 h⟩
        · cases hT
  | Application f args =>
    simp only [type_of] at hT
    split at hT
    · rename_i ts u hf
      split at hT
      · rename_i ats hats
        split at hT
        · cases hT
          have ef := ihc f hf; have el := ihl args hats
          refine ⟨?_, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ef.2 h, el.2 h⟩⟩
          have := ef.1; simp only [noBag, Bool.and_eq_true] at this; exact this.2
        · cases hT
      · cases hT
    · cases hT
  | FiniteSet es base =>
    simp only [type_of] at hT
    split at hT
    · rename_i ats hats
      split at hT
      · cases hT
        have el := ihl es hats
        have hbase : noBag N base = true := by
          simp only [anyE, Bool.or_eq_false_iff] at hg; simpa [nbq] using hg.2.2
        exact ⟨by simpa [noBag] using noBag_erase N _ (noBag_subst hsub _ hbase), fun h => by
          simp only [bagsOk]; exact el.2 h⟩
      · cases hT
    · cases hT
  | SetAdd a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i t ha
      split at hT
      · rename_i u hb
        split at hT
        · cases hT
          have ea := ihc a ha; have eb := ihc b hb
          exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
        · cases hT
      · cases hT
    · cases hT
  | ElementOfSet a b | SubsetOf a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i ha
      split at hT
      · rename_i hb
        split at hT
        · obtain rfl := comparing_inv hT
          have ea := ihc a ha; have eb := ihc b hb
          exact ⟨by simp [noBag], fun h => by
            simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
        · cases hT
      · cases hT
    · cases hT
  | SetUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    have ea := ihc a ha; have eb := ihc b hb
    exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
  | SetIntersection a b | SetDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv (comparing_set_inv hT)
    have ea := ihc a ha; have eb := ihc b hb
    exact ⟨ea.1, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
  | FiniteBag es base =>
    simp only [type_of] at hT
    split at hT
    · rename_i hc; cases hT
      have hbase : noBag N base = true := by
        simp only [anyE, Bool.or_eq_false_iff] at hg; simpa [nbq] using hg.2.2
      have ht := noBag_erase N _ (noBag_subst hsub _ hbase)
      refine ⟨by simpa [noBag] using ht, fun h => ?_⟩
      simp only [bagsOk, Bool.and_eq_true]
      exact ⟨h.2 _ ht hc.1, (ihp es hc.2) h⟩
    · cases hT
  | BagAdd a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i t ha
      split at hT
      · rename_i u hb
        split at hT
        · rename_i hc; cases hT
          have ea := ihc a ha; have eb := ihc b hb
          refine ⟨ea.1, fun h => ?_⟩
          simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true]
          exact ⟨⟨h.2 t (by simpa [noBag] using ea.1) hc.2, ea.2 h⟩, eb.2 h⟩
        · cases hT
      · cases hT
    · cases hT
  | MultiplicityInBag a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i u ha
      split at hT
      · rename_i t hb
        split at hT
        · rename_i hc; cases hT
          have ea := ihc a ha; have eb := ihc b hb
          refine ⟨by simp [noBag], fun h => ?_⟩
          simp only [bagsOk, bagOkAt, hb, Bool.and_eq_true]
          exact ⟨⟨h.2 t (by simpa [noBag] using eb.1) hc.2, ea.2 h⟩, eb.2 h⟩
        · cases hT
      · cases hT
    · cases hT
  | BagIntersection a b | BagUnion a b | BagDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl, hc⟩ := bag_op_type_inv' hT
    have ea := ihc a ha; have eb := ihc b hb
    refine ⟨ea.1, fun h => ?_⟩
    simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true]
    exact ⟨⟨h.2 t (by simpa [noBag] using ea.1) hc, ea.2 h⟩, eb.2 h⟩
  | FiniteMap es d kt vt =>
    simp only [type_of] at hT
    split at hT
    · rename_i v2 hd
      split at hT
      · rename_i hc; obtain rfl := comparing_inv hT
        have ed := ihc d hd
        have hk : noBag N kt = true ∧ noBag N vt = true := by
          simp only [anyE, Bool.or_eq_false_iff] at hg; simp only [nbq] at hg
          exact ⟨by simpa using hg.2.1.2, by simpa using hg.2.2⟩
        refine ⟨?_, fun h => by
          simp only [bagsOk, Bool.and_eq_true]; exact ⟨(ihp es hc.1) h, ed.2 h⟩⟩
        simp only [noBag, Bool.and_eq_true]
        exact ⟨noBag_erase N _ (noBag_subst hsub _ hk.1), noBag_erase N _ (noBag_subst hsub _ hk.2)⟩
      · cases hT
    · cases hT
  | MapApply a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i k v ha
      split at hT
      · rename_i k2 hb
        split at hT
        · obtain rfl := comparing_inv hT
          have ea := ihc a ha; have eb := ihc b hb
          refine ⟨?_, fun h => by simp only [bagsOk, Bool.and_eq_true]; exact ⟨ea.2 h, eb.2 h⟩⟩
          have := ea.1; simp only [noBag, Bool.and_eq_true] at this; exact this.2
        · cases hT
      · cases hT
    · cases hT
  | MapUpdated a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i k v ha
      split at hT
      · rename_i k2 hb
        split at hT
        · rename_i v2 hc
          split at hT
          · obtain rfl := comparing_inv hT
            have ea := ihc a ha; have eb := ihc b hb; have ec := ihc c hc
            exact ⟨ea.1, fun h => by
              simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨ea.2 h, eb.2 h⟩, ec.2 h⟩⟩
          · cases hT
        · cases hT
      · cases hT
    · cases hT
  | MapMerge a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i k0 ha
      split at hT
      · rename_i k v hb
        split at hT
        · rename_i k2 v2 hc
          split at hT
          · cases hT
            have ea := ihc a ha; have eb := ihc b hb; have ec := ihc c hc
            exact ⟨eb.1, fun h => by
              simp only [bagsOk, Bool.and_eq_true]; exact ⟨⟨ea.2 h, eb.2 h⟩, ec.2 h⟩⟩
          · cases hT
        · cases hT
      · cases hT
    · cases hT
  | PropAssume a b =>
    simp only [type_of] at hT
    split at hT
    · have eb := ihc b hT
      exact ⟨eb.1, fun h => (hprop rfl h).elim⟩
    · cases hT
  | Forall _ _ | PropAnd _ | PropOr _ | PropImplies _ _ | PropNot _ | PropEquals _ _
  | PropIf _ _ _ | ExtEquals _ _ | ExtElementOfSet _ _ | ExtSubsetOf _ _ =>
    simp only [type_of] at hT
    split at hT
    · cases hT; exact ⟨by simp [noBag], fun h => (hprop rfl h).elim⟩
    · cases hT

end Main

/-! ## The lemmas -/

section
variable {N : Names} {K : EncCfg} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
  {sub ctx : List Param} {e : Expr} {T : Ty}

/-- A configuration, for the part of `typed_lt` that doesn't read it. -/
def anyCfg : EncCfg where
  bag _ := 0
  elemTy t := t
  tparam _ := .int
  gen _ := false
  fresh _ := ""
  elemBag := fun u A h => ⟨A, by cases (show u = .BagType A from h); rfl, rfl⟩

/-- The types that `type_of` gives don't mention the datatype of the encoder, where those of the
context, the annotations of the expression (`anyE`, at any `p`), the substitution, the sorts and
fields of the constructors and the results of the instances don't. -/
theorem noBag_type_of {p : Expr → Bool}
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → (s != N.wbag) = true ∧ noBagPs N fl = true)
    (hgt : InstResults (noBag N) gt)
    (hsub : ∀ x u, ctx_type sub x = some u → noBag N u = true)
    (hctx : ∀ x u, ctx_type ctx x = some u → noBag N u = true)
    (hg : anyE p (nbq N) e = false)
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) : noBag N T = true :=
  (typed_lt (K := anyCfg) hcs hgt hsub _ e (Nat.lt_succ_self _) ctx T hctx hg hT).1

/-- An expression that type checks, without propositions (`gapFree`, at any configuration `K'`),
passes `bagsOk` at a configuration `K` that takes the bags of the types with an equality without the
datatype of the encoder, under the hypotheses of `noBag_type_of`. -/
theorem bagsOk_of_typed {K' : EncCfg} (hq : K'.quant = false)
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → (s != N.wbag) = true ∧ noBagPs N fl = true)
    (hgt : InstResults (noBag N) gt)
    (hsub : ∀ x u, ctx_type sub x = some u → noBag N u = true)
    (hK : ∀ t, noBag N t = true → bag_elem_type (.Program fs cs ss is' eqv ft) t = true →
      K.elemOk t = true)
    (hctx : ∀ x u, ctx_type ctx x = some u → noBag N u = true)
    (hg : gapFree N K' e = true)
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) :
    bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx e = true := by
  have hg' : anyE (gapE K') (nbq N) e = false := by simpa [gapFree] using hg
  exact (typed_lt (K := K) hcs hgt hsub _ e (Nat.lt_succ_self _) ctx T hctx hg' hT).2
    ⟨gapE_of_propE K' hq, hK⟩

/-- `bagsOk_of_typed` at the configuration of a coverage, where the sorts of the program satisfy
`EqSorts` (`fitCheck_eqSorts`). -/
theorem bagsOk_K_of_typed {C : Coverage} {K' : EncCfg} (hq : K'.quant = false)
    (hgen : EqSorts C ss (eq_sorts cs ss true))
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    (hgt : InstResults (noBag C.names) gt)
    (hsub : ∀ x u, ctx_type sub x = some u → noBag C.names u = true)
    (hctx : ∀ x u, ctx_type ctx x = some u → noBag C.names u = true)
    (hg : gapFree C.names K' e = true)
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) :
    bagsOk (K_of C) (.Program fs cs ss is' eqv ft) gt sub ctx e = true := by
  refine bagsOk_of_typed hq hcs hgt hsub (fun t hn hb => ?_) hctx hg hT
  simp only [bag_elem_type] at hb
  show okTy C (erase t) = true
  exact okTy_eq_type hgen hn hb

end

end Inox.BagInput
