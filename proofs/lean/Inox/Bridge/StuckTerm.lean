/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.FailBody
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Where an expression gets stuck

`failT` gives a term that is false exactly where an expression has a value, so it has none for the
calls of recursive functions, which may diverge. An instance of a quantifier is skipped only where
its body gets stuck, for which a term that is true there is enough: `stuckT` is the disjunction, over
the operations of the expression that may get stuck, of what makes each do so, under the facts of
the path to it. `noStuckP` proves that the expression doesn't get stuck where none of them holds.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

mutual
/-- The operations of an expression that may get stuck, each with the facts of the path to it, as
`safeE` asks for them. Nothing is proved of them: `stuckT` checks with `safeE` that they are all. -/
def risksOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Expr × Bool) → Expr → List (List (Expr × Bool) × Expr)
  | Φ, .Equals a b | Φ, .Plus a b | Φ, .Minus a b | Φ, .Times a b | Φ, .LessThan a b
  | Φ, .GreaterThan a b | Φ, .LessEquals a b | Φ, .GreaterEquals a b | Φ, .StringConcat a b
  | Φ, .BVAnd a b | Φ, .BVOr a b | Φ, .BVXor a b | Φ, .BVShiftLeft a b | Φ, .BVAShiftRight a b
  | Φ, .BVLShiftRight a b | Φ, .ElementOfSet a b | Φ, .SetAdd a b | Φ, .SubsetOf a b
  | Φ, .SetUnion a b | Φ, .SetIntersection a b | Φ, .SetDifference a b | Φ, .MapApply a b =>
    risksOf D S Γ Φ a ++ risksOf D S Γ Φ b
  | Φ, .Division a b => risksOf D S Γ Φ a ++ risksOf D S Γ Φ b ++
      if nonzero (tyE D S Γ a) Φ b then [] else [(Φ, .Division a b)]
  | Φ, .Remainder a b => risksOf D S Γ Φ a ++ risksOf D S Γ Φ b ++
      if nonzero (tyE D S Γ a) Φ b then [] else [(Φ, .Remainder a b)]
  | Φ, .Modulo a b => risksOf D S Γ Φ a ++ risksOf D S Γ Φ b ++
      if nonzero (tyE D S Γ a) Φ b then [] else [(Φ, .Modulo a b)]
  | Φ, .SubString a b c | Φ, .MapUpdated a b c =>
    risksOf D S Γ Φ a ++ risksOf D S Γ Φ b ++ risksOf D S Γ Φ c
  | Φ, .Not a | Φ, .UMinus a | Φ, .BVNot a | Φ, .StringLength a | Φ, .IsConstructor a _
  | Φ, .TupleSelect a _ | Φ, .BVNarrowingCast a _ | Φ, .BVWideningCast a _
  | Φ, .BVUnsignedToSigned a | Φ, .BVSignedToUnsigned a | Φ, .BVToInt a | Φ, .IntToBV _ _ a =>
    risksOf D S Γ Φ a
  | Φ, .Let _ v _ => risksOf D S Γ Φ v
  | Φ, .Implies a b => risksOf D S Γ Φ a ++ risksOf D S Γ (boolFacts a true ++ Φ) b
  | Φ, .IfExpr c a b => risksOf D S Γ Φ c ++ risksOf D S Γ (boolFacts c true ++ Φ) a ++
      risksOf D S Γ (boolFacts c false ++ Φ) b
  | Φ, .ADTSelector a x => risksOf D S Γ Φ a ++
      if selSafe D Φ a x then [] else [(Φ, .ADTSelector a x)]
  | Φ, .Assume p b => risksOf D S Γ Φ p ++ risksOf D S Γ (boolFacts p true ++ Φ) b ++
      if Φ.any fun q => exprBeq q.1 p && q.2 then [] else [(Φ, .Assume p (.BooleanLiteral true))]
  | Φ, .And es => risksSeq D S Γ true Φ es
  | Φ, .Or es => risksSeq D S Γ false Φ es
  | Φ, .Tuple es | Φ, .ADT _ _ es | Φ, .FiniteSet es _ => risksAll D S Γ Φ es
  | Φ, .Application f es => risksOf D S Γ Φ f ++ risksAll D S Γ Φ es ++ [(Φ, .Application f es)]
  | Φ, .FunctionInvocation f tps es => risksAll D S Γ Φ es ++
      if (match findSig S f with | some s => s.safe | none => false) then []
      else [(Φ, .FunctionInvocation f tps es)]
  | _, _ => []
/-- `risksOf` of the operands of a conjunction (`r` is `true`) or of a disjunction (`false`). -/
def risksSeq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : Bool) :
    List (Expr × Bool) → List Expr → List (List (Expr × Bool) × Expr)
  | _, [] => []
  | Φ, e :: es => risksOf D S Γ Φ e ++ risksSeq D S Γ r (boolFacts e r ++ Φ) es
/-- `risksOf` of each of the expressions. -/
def risksAll (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Expr × Bool) → List Expr → List (List (Expr × Bool) × Expr)
  | _, [] => []
  | Φ, e :: es => risksOf D S Γ Φ e ++ risksAll D S Γ Φ es
end

/-- The term of what makes an operation get stuck whose operands don't. -/
def riskT (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) : Expr → Option SmtTerm
  | .Assume p (.BooleanLiteral _) => some (.not (tr D S Γ p))
  | .Division a b | .Remainder a b | .Modulo a b => match tyE D S Γ a with
    | .IntegerType => some (.eq (tr D S Γ b) (.Numeral 0))
    | .RealType => some (.eq (tr D S Γ b) (.qdiv (.Numeral 0) (.Numeral 1)))
    | _ => none
  | .ADTSelector a s => match findSel D s with
    | some (d, i, _, _) => (d.ctors[i]?).map fun c => .not (tr D S Γ (.IsConstructor a c.1))
    | none => none
  | .FunctionInvocation f [] args => call f (trs D S Γ args)
  | e => failT D S call (fun _ _ => none) Γ e

/-- What the facts that are Booleans of the fragment say, as terms. -/
def factTerms (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (Φ : List (Expr × Bool)) :
    List SmtTerm :=
  (Φ.filter fun f => decide (infer D S Γ f.1 = some .bool)).map fun f =>
    if f.2 then tr D S Γ f.1 else .not (tr D S Γ f.1)

/-- The operations of `risksOf` that have a term, each with the term of where it gets stuck. -/
def stuckTs (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (e : Expr) : List ((List (Expr × Bool) × Expr) × SmtTerm) :=
  (risksOf D S Γ [] e).filterMap fun q => (riskT D S call Γ q.2).bind fun r =>
    let t := (factTerms D S Γ q.1).foldr .and r
    if __smtx_typeof t = .Bool then some (q, t) else none

/-- An operation is one of `L`, with no fact that isn't one of the path. -/
def stuckE (L : List ((List (Expr × Bool) × Expr) × SmtTerm)) : Risks := fun Φ _ e =>
  L.any fun q => exprBeq q.1.2 e && q.1.1.all fun f => Φ.any fun g => exprBeq f.1 g.1 && f.2 == g.2

/-- The term of where an expression gets stuck, where its operations that may have one. -/
def stuckT (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (e : Expr) : Option SmtTerm :=
  let L := stuckTs D S call Γ e
  if safeE D S (stuckE L) [] Γ e then some (orAll (L.map (·.2))) else none

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}

omit [FunTyping] [FunCodes] in
/-- An expression that gets stuck has no value with any fuel. -/
theorem not_val_of_stuck (hO : O.Sound) {n : Int} {e : Expr} (h : feval G O P n env e = .Stuck) :
    ¬ Val G O P env e := by
  rintro ⟨m, v, hv⟩
  have h1 := (Inox.FMono.feval_mono_all hO (le_max_left m n) e env).ok hv
  have h2 := (Inox.FMono.feval_mono_all hO (le_max_right m n) e env).stuck h
  rw [h1] at h2
  cases h2

variable (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
  (hE : EnvTy D Γ env)
  (hV : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
  (hwf : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hVars : VarsOk D Γ env M)

/-- Where the terms of a conjunction hold, it does. -/
theorem foldr_and_true {r : SmtTerm} (hr : __smtx_model_eval M r = .Boolean true) :
    ∀ {gs : List SmtTerm}, (∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      __smtx_model_eval M (gs.foldr .and r) = .Boolean true
  | [], _ => hr
  | g :: gs, h => by
    simp only [List.foldr_cons, __smtx_model_eval, h g List.mem_cons_self,
      foldr_and_true hr fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

include hO hty hS hP hE hwf hC hVars in
/-- The facts that hold have terms that do. -/
theorem factTerms_true [G.Reads] (hF : FoData D) {n : Int} {Φ : List (Expr × Bool)}
    (hΦ : FactsHold G O P n env Φ) :
    ∀ g ∈ factTerms D S Γ Φ, __smtx_model_eval M g = .Boolean true := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hf, hi⟩ := List.mem_filter.mp hf
  have hT : HasTy D S Γ f.1 .BooleanType := infer_sound hS.data hF S Γ _ _ (of_decide_eq_true hi)
  obtain ⟨b, hb, he⟩ := val_bool hO hty hS hP hE hwf hC hVars hT (hΦ f hf)
  cases hb
  split
  · next h => rw [he, h]
  · next h =>
    rw [__smtx_model_eval, he, Bool.eq_false_iff.mpr h]
    rfl

include hO hty hS hP hE hV hwf hC hVars in
/-- The term of an operation that gets stuck whose operands don't is true. -/
theorem riskT_true [G.Reads] {call : Id → List SmtTerm → Option SmtTerm}
    (hcall : CallSpec G O P D S call) {n : Int} {e : Expr} {T : Ty} (h : HasTy D S Γ e T)
    (hop : ∀ a ∈ operands e, feval G O P n env a ≠ .Stuck) (hst : feval G O P n env e = .Stuck)
    {r : SmtTerm} (hr : riskT D S call Γ e = some r) :
    __smtx_model_eval M r = .Boolean true := by
  have hfail : ∀ {t}, failT D S call (fun _ _ => none) Γ e = some t →
      __smtx_model_eval M t = .Boolean true := by
    intro t ht
    obtain ⟨b, hb, hbp⟩ := failT_spec hO hty hS hP hcall h hE hV hwf hC hVars appSpec_none ht
    cases b
    · exact absurd (hbp.mp rfl) (not_val_of_stuck hO hst)
    · exact hb
  have hnot : ∀ {c : Expr}, HasTy D S Γ c .BooleanType →
      __smtx_model_eval M (tr D S Γ c) ≠ .Boolean true →
      __smtx_model_eval M (.not (tr D S Γ c)) = .Boolean true := by
    intro c hc hne
    obtain ⟨b, hb⟩ := tr_bool hty hS hwf (M := M) hc
    cases b
    · rw [__smtx_model_eval, hb]
      rfl
    · exact absurd hb hne
  cases h with
  | @assume _ c b _ hc ha =>
    cases b with
    | BooleanLiteral w =>
      cases hr
      refine hnot hc fun hb => ?_
      rw [fevalA] at hst
      split at hst
      · next b h1 =>
        have := val_tr hO hty hS hP hE hwf hC hVars hc (eval_bool_ok h1) hb
        cases this
        rw [dite_eq_left_of_eq_true (eq_true rfl), fevalA] at hst
        cases hst
      · exact bool_ns (hop _ List.mem_cons_self)
          (fun v hv => (val_ty hO hty hS hP hE hwf hC hVars hc hv).1) ‹_›
      · cases hst
    | _ => exact hfail hr
  | @sel _ a x d i j T hs ha =>
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hs
    have hc := findCtor_of hS.data hd hi
    simp only [riskT, hs, hi, Option.map_some, Option.some.injEq] at hr
    subst hr
    have hcons : HasTy D S Γ (.IsConstructor a c) .BooleanType := .isCons hc ha
    refine hnot hcons fun hb => ?_
    rw [fevalA] at hst
    split at hst
    · next va hva =>
      obtain ⟨c', vs, d', i', fs', rfl, hc', -, hvs⟩ :=
        hasV_data (val_ty hO hty hS hP hE hwf hC hVars ha hva).1
      have hcc := val_tr hO hty hS hP hE hwf hC hVars hcons (n := n)
        (v := .BoolV (decide (c = c'))) (by rw [fevalA, hva]) hb
      obtain rfl : c = c' := by simpa using hcc
      rw [hc] at hc'
      cases hc'
      obtain ⟨v, hv⟩ := select_field_ok (by simpa using hvs.length_eq) hj
      have hPD := hP.data
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c d i fs hc
      simp only [hlc, Graph.Reads.sel] at hst
      rw [select_field_params hps, hv] at hst
      cases hst
    · exact absurd ‹_› (hop _ List.mem_cons_self)
    · cases hst
  | @invoke _ s args hs hl hargs =>
    obtain ⟨hmem, -⟩ := findSig_spec hs
    simp only [riskT] at hr
    rw [fevalA] at hst
    split at hst
    · next vs hvs =>
      obtain ⟨hvT, hvM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
        (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n) (hargs p hp)) hvs
      have hts : (trs D S Γ args).map (__smtx_model_eval M) = vs.map (trV D) := by
        rw [trs_eq]
        exact hvM M hwf (hC n) hVars
      obtain ⟨b, hb, hbp⟩ := hcall s hmem hwf hC vs _ hvT hts (env_types env) hr
      cases b
      swap
      · exact hb
      obtain ⟨m, v, hv⟩ := hbp.mp rfl
      have h1 := (Inox.FMono.fcall_mono_all hO (le_max_left m n) _ _ _ _).ok hv
      have h2 := (Inox.FMono.fcall_mono_all hO (le_max_right m n) _ _ _ _).stuck hst
      rw [h1] at h2
      cases h2
    · exact absurd ‹_› (list_ns fun e he => hop e he)
    · cases hst
  | div ha hb =>
    simp only [riskT, tyE_eq ha, Option.some.injEq] at hr
    subst hr
    obtain ⟨bz, hbz⟩ := eq_zero_isBool (M := M) (tr D S Γ _)
    cases bz
    swap
    · exact hbz
    rw [fevalA] at hst
    split at hst
    · next va h1 =>
      split at hst
      · next vb h2 =>
        obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars ha h1
        obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars hb h2
        have hj : j ≠ 0 :=
          (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mp rfl
        simp [arith_div, hj] at hst
      · exact absurd ‹_› (hop _ (by simp [operands]))
      · cases hst
    · exact absurd ‹_› (hop _ (by simp [operands]))
    · cases hst
  | rem ha hb =>
    simp only [riskT, tyE_eq ha, Option.some.injEq] at hr
    subst hr
    obtain ⟨bz, hbz⟩ := eq_zero_isBool (M := M) (tr D S Γ _)
    cases bz
    swap
    · exact hbz
    rw [fevalA] at hst
    split at hst
    · next va h1 =>
      split at hst
      · next vb h2 =>
        obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars ha h1
        obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars hb h2
        have hj : j ≠ 0 :=
          (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mp rfl
        simp [arith_rem, hj] at hst
      · exact absurd ‹_› (hop _ (by simp [operands]))
      · cases hst
    · exact absurd ‹_› (hop _ (by simp [operands]))
    · cases hst
  | mod ha hb =>
    simp only [riskT, tyE_eq ha, Option.some.injEq] at hr
    subst hr
    obtain ⟨bz, hbz⟩ := eq_zero_isBool (M := M) (tr D S Γ _)
    cases bz
    swap
    · exact hbz
    rw [fevalA] at hst
    split at hst
    · next va h1 =>
      split at hst
      · next vb h2 =>
        obtain ⟨i, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars ha h1
        obtain ⟨j, rfl⟩ := val_int hO hty hS hP hE hwf hC hVars hb h2
        have hj : j ≠ 0 :=
          (eq_zero_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mp rfl
        simp [arith_mod, hj] at hst
      · exact absurd ‹_› (hop _ (by simp [operands]))
      · cases hst
    · exact absurd ‹_› (hop _ (by simp [operands]))
    · cases hst
  | rDiv ha hb =>
    simp only [riskT, tyE_eq ha, Option.some.injEq] at hr
    subst hr
    obtain ⟨bz, hbz⟩ := eq_isBool (M := M) (tr D S Γ _) (.qdiv (.Numeral 0) (.Numeral 1))
    cases bz
    swap
    · exact hbz
    rw [fevalA] at hst
    split at hst
    · next va h1 =>
      split at hst
      · next vb h2 =>
        obtain ⟨p, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars ha h1).1
        obtain ⟨q, rfl⟩ := hasV_real (val_ty hO hty hS hP hE hwf hC hVars hb h2).1
        have hq := (eq_zero_real_iff (val_ty hO hty hS hP hE hwf hC hVars hb h2).2 hbz).mp rfl
        simp only [arith_div, Rat.num_eq_zero, hq, dite_false] at hst
        obtain ⟨w, hw⟩ := real_ok (p.num * q.den) (d := p.den * q.num)
          (Int.mul_ne_zero (by simp) (by simpa using hq))
        rw [hw] at hst
        cases hst
      · exact absurd ‹_› (hop _ (by simp [operands]))
      · cases hst
    · exact absurd ‹_› (hop _ (by simp [operands]))
    · cases hst
  | bvDiv ha hb => simp [riskT, tyE_eq ha] at hr
  | bvRem ha hb => simp [riskT, tyE_eq ha] at hr
  | bvMod ha hb => simp [riskT, tyE_eq ha] at hr
  | sDiv ha hb => simp [riskT, tyE_eq ha] at hr
  | sRem ha hb => simp [riskT, tyE_eq ha] at hr
  | sMod ha hb => simp [riskT, tyE_eq ha] at hr
  | _ => exact hfail hr

include hO hty hS hP hE hV hwf hC hVars in
/-- The term of an expression that gets stuck is true. -/
theorem stuckT_true [G.Reads] (hF : FoData D) {call : Id → List SmtTerm → Option SmtTerm}
    (hcall : CallSpec G O P D S call) (hBd : EnvBd Γ env) {n : Int} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) (hst : feval G O P n env e = .Stuck) {t : SmtTerm}
    (ht : stuckT D S call Γ e = some t) : __smtx_model_eval M t = .Boolean true := by
  unfold stuckT at ht
  dsimp only at ht
  split at ht
  swap
  · cases ht
  next hs =>
  cases ht
  have hL : ∀ q ∈ stuckTs D S call Γ e, ∃ r, riskT D S call Γ q.1.2 = some r ∧
      q.2 = (factTerms D S Γ q.1.1).foldr .and r ∧ __smtx_typeof q.2 = .Bool := by
    intro q hq
    obtain ⟨q', -, hq⟩ := List.mem_filterMap.mp hq
    obtain ⟨r, hr, hq⟩ := Option.bind_eq_some_iff.mp hq
    dsimp only at hq
    split at hq
    · next hb => cases hq; exact ⟨r, hr, rfl, hb⟩
    · cases hq
  obtain ⟨b, hb, hbt⟩ := eval_orAll (M := M) ((stuckTs D S call Γ e).map (·.2)) (by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨-, -, -, hq⟩ := hL q hq
    exact eval_bool hty hwf hq)
  rw [hb, hbt ?_]
  by_contra hno
  refine noStuckP hO hty hS hP.data (call_ty' hO hty hS hP n) h hs env hE hBd ?_
    (fun _ hq => nomatch hq) hst
  intro Φ o T' ho ho' hΦ hop hst'
  obtain ⟨q, hq, hqo⟩ := List.any_eq_true.mp ho'
  obtain ⟨hqe, hqf⟩ := (Bool.and_eq_true _ _).mp hqo
  obtain ⟨r, hr, hqt, -⟩ := hL q hq
  rw [exprBeq_eq _ _ hqe] at hr
  refine hno ⟨q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
  rw [hqt]
  refine foldr_and_true (riskT_true hO hty hS hP hE hV hwf hC hVars hcall ho hop hst' hr)
    (factTerms_true hO hty hS hP hE hwf hC hVars hF (n := n) fun f hf => ?_)
  obtain ⟨g, hg, hfg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hqf f hf)
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hfg
  rw [exprBeq_eq _ _ h1, eq_of_beq h2]
  exact hΦ g hg

/-- `eval_allsInst_or_failsP` where the body gets stuck: any term `ft` that is true there, with the
bound variables at the values of the instance. -/
theorem eval_allsInst_or_stuck [G.Reads] (hO : O.Sound) (hTW : O.TypingWF P)
    (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hBd : EnvBd Γ env)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : stuckT D S call (ps ++ Γ) b = some ft)
    (hsub : (noBinder ft || (quantOnly ft && us.all noVarB)) = true)
    (havoid : ∀ k ∈ ptys D ps, avoidK k ft = true) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
        SmtValue.Boolean true ∨
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) ft) = SmtValue.Boolean true := by
  by_cases hst : ∃ m, finstance G O P m env (ps.map fun p => .Param p.1 p.2) vs b = .Stuck
  swap
  · exact .inl (eval_allsInst_of hO hTW hty hS hP hE hw hc hV hB hn hb ha hp hvs hv
      fun _ _ => hst)
  right
  cases env with
  | Env tys vars =>
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  obtain ⟨m, hst⟩ := hst
  simp only [finstanceA, params_map_ids, hbs] at hst
  refine Eq.trans ?_ (stuckT_true hO hty hS hP
    (envTy_bounds hE hus hbs) (envBd_bounds hBd hus hbs) (wf_bounds hw (typedAll_trV hS.data M hus))
    (fun m => callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs) hF hcall
    (envBd_bounds hBd hus hbs) hb hst hft)
  rw [eval_subst_params hty hw hp hsub, ← hv, boundModels, triples_eq_bindValues,
    eval_pushAll_avoid _ _ _ havoid]

/-- An instance of a quantifier holds, or the term of the failure of its body does, or of where it
gets stuck. -/
theorem eval_allsInst_or [G.Reads] (hO : O.Sound) (hTW : O.TypingWF P)
    (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hBd : EnvBd Γ env)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : (failBodyP D S call (ps ++ Γ) b <|> stuckT D S call (ps ++ Γ) b) = some ft)
    (hsub : (noBinder ft || (quantOnly ft && us.all noVarB)) = true)
    (havoid : ∀ k ∈ ptys D ps, avoidK k ft = true) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
        SmtValue.Boolean true ∨
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) ft) = SmtValue.Boolean true := by
  cases h : failBodyP D S call (ps ++ Γ) b with
  | some f =>
    rw [h] at hft
    cases hft
    exact eval_allsInst_or_failsP hO hTW hty hS hF hP hE hw hc hV hB hn hb hBd ha hp hvs hv hcall h
      hsub havoid
  | none =>
    rw [h] at hft
    exact eval_allsInst_or_stuck hO hTW hty hS hF hP hE hw hc hV hB hn hb hBd ha hp hvs hv hcall hft
      hsub havoid

end Spec

end Inox.Bridge
