/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.EqualityCheck
public import Inox.Rules.Model
public import Inox.Extensional
public import Inox.ExprEq
public import Inox.ExprIds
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
# What the checks of the rules about lambdas read

Computed readings of terms and of the bodies of lambdas, with what they say in a model: the
conjuncts of a term, the terms that are true or equal under what is known, the free variables of
a lambda's body, the match of the bodies of two lambdas (`pairExprIsNone`), the equation that an
unfolding states (`unfoldConc`), and the failures of calls (`failCall`). The rules themselves are in
`Inox/Rules/LamRule.lean`.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics
open Inox.Classes

section LamCheck

/-! ## Term decomposers and free variables -/

/-- Decomposes a negation `.not x` into `x`. -/
def asNot : SmtTerm → Option SmtTerm
  | .not x => some x
  | _ => none

theorem asNot_eq {t x : SmtTerm} (h : asNot t = some x) : t = .not x := by
  unfold asNot at h
  split at h <;> cases h
  rfl

/-- Flattens a conjunction `.and` (with `.Boolean true` empty) into its conjuncts. -/
def conjuncts : SmtTerm → List SmtTerm
  | .and a b => conjuncts a ++ conjuncts b
  | .Boolean true => []
  | t => [t]

private theorem conjuncts_ne {t : SmtTerm}
    (hand : ∀ a b, t ≠ .and a b) (htrue : t ≠ .Boolean true) :
    conjuncts t = [t] := by
  unfold conjuncts
  split
  · exact absurd rfl (hand _ _)
  · exact absurd rfl htrue
  · rfl

private theorem typeof_and_bool {a b : SmtTerm}
    (ht : __smtx_typeof (.and a b) = SmtType.Bool) :
    __smtx_typeof a = SmtType.Bool ∧ __smtx_typeof b = SmtType.Bool := by
  by_cases ha : __smtx_typeof a = SmtType.Bool <;>
    by_cases hb : __smtx_typeof b = SmtType.Bool <;>
    simp [__smtx_typeof, ha, hb, native_Teq, native_ite] at ht ⊢

theorem eval_of_conjuncts {M : SmtModel} : ∀ {t : SmtTerm},
    __smtx_model_eval M t = SmtValue.Boolean true →
    ∀ c ∈ conjuncts t, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro t h c hc
  by_cases hand : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hand
    simp only [conjuncts, List.mem_append] at hc
    simp only [__smtx_model_eval, __smtx_model_eval_and] at h
    cases ha : __smtx_model_eval M a <;> rw [ha] at h <;>
      cases hb : __smtx_model_eval M b <;> rw [hb] at h <;>
      simp at h
    rename_i ba bb
    cases ba <;> cases bb <;> simp [native_and] at h
    rcases hc with hc | hc
    · exact eval_of_conjuncts ha c hc
    · exact eval_of_conjuncts hb c hc
  · by_cases htrue : t = .Boolean true
    · subst htrue
      simp [conjuncts] at hc
    · rw [conjuncts_ne (fun a b h => hand ⟨a, b, h⟩) htrue] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact h
termination_by t => sizeOf t

theorem conjuncts_eval (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) :
    ∀ {t : SmtTerm}, __smtx_typeof t = SmtType.Bool →
      (∀ c ∈ conjuncts t, __smtx_model_eval M c = SmtValue.Boolean true) →
      __smtx_model_eval M t = SmtValue.Boolean true := by
  intro t ht h
  by_cases hand : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hand
    simp only [conjuncts, List.mem_append] at h
    obtain ⟨ha, hb⟩ := typeof_and_bool ht
    have iha := conjuncts_eval hty hwf ha (fun c hc => h c (.inl hc))
    have ihb := conjuncts_eval hty hwf hb (fun c hc => h c (.inr hc))
    simp [__smtx_model_eval, iha, ihb, __smtx_model_eval_and, native_and]
  · by_cases htrue : t = .Boolean true
    · subst htrue
      simp [__smtx_model_eval]
    · have h0 := h t (by rw [conjuncts_ne (fun a b h => hand ⟨a, b, h⟩) htrue]; simp)
      exact h0
termination_by t => sizeOf t

/-- Checks that `t` is immediately true under `(K, prem)`. -/
def termTrueIn (K : List (SmtTerm × Bool)) (prem t : SmtTerm) : Bool :=
  decide (t = .Boolean true) || decide (t = prem) || K.contains (t, true)

theorem eval_of_termTrueIn {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem t : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : termTrueIn K prem t = true) :
    __smtx_model_eval M t = SmtValue.Boolean true := by
  simp only [termTrueIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | rfl) | hmem
  · simp [__smtx_model_eval]
  · exact hprem
  · exact hK _ hmem

/-- Checks that `g` is Boolean and every conjunct of `g` holds under `(K, prem)`. -/
def conjunctsTrueIn (K : List (SmtTerm × Bool)) (prem g : SmtTerm) : Bool :=
  decide (__smtx_typeof g = SmtType.Bool) && (conjuncts g).all (termTrueIn K prem)

theorem eval_of_conjunctsTrueIn (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {prem g : SmtTerm}
    (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : conjunctsTrueIn K prem g = true) :
    __smtx_model_eval M g = SmtValue.Boolean true := by
  simp only [conjunctsTrueIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine conjuncts_eval hty hwf h.1 fun c hc => ?_
  exact eval_of_termTrueIn hK hprem (h.2 c hc)

/-- Checks that `a` and `b` are equated syntactically or in `K`. -/
def termEqIn (K : List (SmtTerm × Bool)) (a b : SmtTerm) : Bool :=
  decide (a = b) || K.contains (.eq a b, true) || K.contains (.eq b a, true)

/-- Decomposes `(sigOf e).params` when it begins with a closure parameter `(c, C)`. -/
def lamSigSplit (e : Equation) : Option (Id × Ty × List (Id × Ty)) :=
  match (sigOf e).params with
  | (c, C) :: xs => some (c, C, xs)
  | _ => none

/-- The free variable identifiers of `.Lambda (lamParams xs) b`. -/
def lamFVs (xs : List (Id × Ty)) (b : Expr) : List Id :=
  (exprIds b ++ paramsIds (lamParams xs)).filter fun z =>
    occurs_free z (.Lambda (lamParams xs) b)

/-- Computable equality on `(Id × Ty)` parameter lists whose types are in `tyBeq`. -/
def paramsTyBeq : List (Id × Ty) → List (Id × Ty) → Bool
  | [], [] => true
  | (x, T) :: xs, (y, U) :: ys => x == y && tyBeq T U && paramsTyBeq xs ys
  | _, _ => false

theorem paramsTyBeq_eq : ∀ xs ys : List (Id × Ty), paramsTyBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (x, T) :: xs, (y, U) :: ys, h => by
    simp only [paramsTyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyBeq_eq T U h.1.2, paramsTyBeq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsTyBeq] at h

/-- Computable `append_pairs`. -/
def appendPairs : List IdPair → List IdPair → List IdPair
  | [], ys => ys
  | x :: rest, ys => x :: appendPairs rest ys

theorem appendPairs_eq : ∀ xs ys, appendPairs xs ys = append_pairs xs ys
  | [], ys => rfl
  | x :: rest, ys => by simp only [appendPairs, append_pairs, appendPairs_eq rest ys]

/-- Three-valued `join_pairs` (`none` = out of fuel, `some none` = mismatch). -/
def joinPairsM : Option (Option (List IdPair)) → Option (Option (List IdPair)) → Option (Option (List IdPair))
  | some none, _ => some none
  | _, some none => some none
  | some (some xs), some (some ys) => some (some (appendPairs xs ys))
  | _, _ => none

private theorem joinPairsM_eq {a b : Option (Option (List IdPair))} {A B : Option (List IdPair)}
    (ha : ∀ r, a = some r → A = r) (hb : ∀ r, b = some r → B = r)
    {res : Option (List IdPair)} (h : joinPairsM a b = some res) : join_pairs A B = res := by
  cases a with
  | none =>
    cases b with
    | none => simp [joinPairsM] at h
    | some ob =>
      cases ob
      · cases h; simp [hb none rfl, join_pairs]; cases A <;> rfl
      · simp [joinPairsM] at h
  | some oa =>
    cases oa with
    | none => cases h; simp [ha none rfl, join_pairs]
    | some xs =>
      cases b with
      | none => simp [joinPairsM] at h
      | some ob =>
        cases ob with
        | none => cases h; simp [hb none rfl, join_pairs]; cases A <;> rfl
        | some ys =>
          cases h
          simp [ha (some xs) rfl, hb (some ys) rfl, join_pairs, appendPairs_eq]

section PairEnv
/-! The computable match is that of types and expressions read in the type environments `T` and `T'`. -/
variable {T T' : List TypeBinding}

/-- Computes `pairs_if` lifted to `Option (Option (List IdPair))`. -/
def pairsIfB (c : Bool) : Option (Option (List IdPair)) :=
  some (if c then some [] else none)

private theorem pairsIfB_eq {c : Bool} {P : Prop} {d : Decidable P}
    (hc : c = true ↔ P) {res : Option (List IdPair)} (h : pairsIfB c = some res) :
    pairs_if (@decide P d) = res := by
  cases h
  cases b : c with
  | false =>
    have hnp : ¬ P := fun hp => Bool.false_ne_true (b ▸ hc.mpr hp)
    simp [pairs_if, decide_eq_false hnp]
  | true =>
    have hp : P := hc.mp b
    simp [pairs_if, decide_eq_true hp]

/-- Computable `pair_var`. -/
def pairVarB : List IdPair → Id → Id → Option (List IdPair)
  | [], x, y => some [.IdPair x y]
  | .IdPair a b :: rest, x, y =>
    if x == a then (if y == b then some [] else none)
    else if y == b then none
    else pairVarB rest x y

theorem pairVarB_eq : ∀ rho x y, pairVarB rho x y = pair_var rho x y
  | [], x, y => rfl
  | .IdPair a b :: rest, x, y => by
    unfold pairVarB pair_var
    by_cases hx : x = a
    · simp only [hx, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
      by_cases hy : y = b
      · simp [hy, pairs_if]
      · simp [hy, pairs_if, beq_false_of_ne hy]
    · simp only [hx, beq_false_of_ne hx, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      by_cases hy : y = b
      · simp [hy]
      · simp only [hy, beq_false_of_ne hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact pairVarB_eq rest x y

/-- Computable `bind_pairs`. -/
def bindPairs : List Param → List Param → List IdPair → List IdPair
  | [], _, rho => rho
  | .Param _ _ :: _, [], rho => rho
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => .IdPair x y :: bindPairs ps2 qs2 rho

theorem bindPairs_eq : ∀ ps qs rho, bindPairs ps qs rho = bind_pairs ps qs rho
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => by
    simp only [bindPairs, bind_pairs, bindPairs_eq ps2 qs2 rho]

/-- Computable `bind_pairs_seq`. -/
def bindPairsSeq : List Param → List Param → List IdPair → List IdPair
  | [], _, rho => rho
  | .Param _ _ :: _, [], rho => rho
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => bindPairsSeq ps2 qs2 (.IdPair x y :: rho)

theorem bindPairsSeq_eq : ∀ ps qs rho, bindPairsSeq ps qs rho = bind_pairs_seq ps qs rho
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => by
    simp only [bindPairsSeq, bind_pairs_seq, bindPairsSeq_eq ps2 qs2 (.IdPair x y :: rho)]

/-- Helper for `pair_types` given a `Ty` matcher. -/
def pairTypesWith (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (rho : List IdPair) : List Ty → List Ty → Option (Option (List IdPair))
  | [], [] => some (some [])
  | t :: ts2, u :: us2 => joinPairsM (tyP rho t u) (pairTypesWith tyP rho ts2 us2)
  | _, _ => some none

private theorem pairTypesWith_eq {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho t u res, tyP rho t u = some res → pair_type T T' rho t u = res)
    (rho : List IdPair) : ∀ ts us res, pairTypesWith tyP rho ts us = some res → pair_types T T' rho ts us = res
  | [], [], res, h => by rw [pair_types.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_types.eq_def]; cases h; rfl
  | _ :: _, [], res, h => by rw [pair_types.eq_def]; cases h; rfl
  | t :: ts2, u :: us2, res, h => by
    rw [pair_types.eq_def]
    exact joinPairsM_eq (fun r hr => hty rho t u r hr) (fun r hr => pairTypesWith_eq hty rho ts2 us2 r hr) h

/-- Helper for `pair_params` given a `Ty` matcher. -/
def pairParamsWith (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (rho : List IdPair) : List Param → List Param → Option (Option (List IdPair))
  | [], [] => some (some [])
  | .Param x t :: ps2, .Param y u :: qs2 =>
    joinPairsM (tyP rho t u) (pairParamsWith tyP (.IdPair x y :: rho) ps2 qs2)
  | _, _ => some none

private theorem pairParamsWith_eq {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho t u res, tyP rho t u = some res → pair_type T T' rho t u = res) :
    ∀ rho ps qs res, pairParamsWith tyP rho ps qs = some res → pair_params T T' rho ps qs = res
  | _, [], [], res, h => by rw [pair_params.eq_def]; cases h; rfl
  | _, [], _ :: _, res, h => by rw [pair_params.eq_def]; cases h; rfl
  | _, .Param _ _ :: _, [], res, h => by rw [pair_params.eq_def]; cases h; rfl
  | rho, .Param x t :: ps2, .Param y u :: qs2, res, h => by
    rw [pair_params.eq_def]
    exact joinPairsM_eq (fun r hr => hty rho t u r hr)
      (fun r hr => pairParamsWith_eq hty (.IdPair x y :: rho) ps2 qs2 r hr) h

/-- Helper for `pair_exprs` given an `Expr` matcher. -/
def pairExprsWith (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) : List Expr → List Expr → Option (Option (List IdPair))
  | [], [] => some (some [])
  | e :: es2, f :: fs2 => joinPairsM (exP rho e f) (pairExprsWith exP rho es2 fs2)
  | _, _ => some none

private theorem pairExprsWith_eq {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho e f res, exP rho e f = some res → pair_expr T T' rho e f = res)
    (rho : List IdPair) : ∀ es fs res, pairExprsWith exP rho es fs = some res → pair_exprs T T' rho es fs = res
  | [], [], res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | _ :: _, [], res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | e :: es2, f :: fs2, res, h => by
    rw [pair_exprs.eq_def]
    exact joinPairsM_eq (fun r hr => hex rho e f r hr) (fun r hr => pairExprsWith_eq hex rho es2 fs2 r hr) h

/-- Helper for `pair_entries` given an `Expr` matcher. -/
def pairEntriesWith (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) : List ExprPair → List ExprPair → Option (Option (List IdPair))
  | [], [] => some (some [])
  | .ExprPair a b :: es2, .ExprPair c d :: fs2 =>
    joinPairsM (joinPairsM (exP rho a c) (exP rho b d)) (pairEntriesWith exP rho es2 fs2)
  | _, _ => some none

private theorem pairEntriesWith_eq {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho e f res, exP rho e f = some res → pair_expr T T' rho e f = res)
    (rho : List IdPair) : ∀ es fs res, pairEntriesWith exP rho es fs = some res → pair_entries T T' rho es fs = res
  | [], [], res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | .ExprPair _ _ :: _, [], res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | .ExprPair a b :: es2, .ExprPair c d :: fs2, res, h => by
    rw [pair_entries.eq_def]
    exact joinPairsM_eq
      (fun _ hr => joinPairsM_eq (fun r1 hr1 => hex rho a c r1 hr1) (fun r2 hr2 => hex rho b d r2 hr2) hr)
      (fun r hr => pairEntriesWith_eq hex rho es2 fs2 r hr) h

/-- One step of computable `pair_shape`. -/
def pairShapeStep (_tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (t u : Ty) : Option (Option (List IdPair)) :=
  match t with
  | .IntegerType => match u with | .IntegerType => some (some []) | _ => some none
  | .BooleanType => match u with | .BooleanType => some (some []) | _ => some none
  | .UnitType => match u with | .UnitType => some (some []) | _ => some none
  | .CharType => match u with | .CharType => some (some []) | _ => some none
  | .RealType => match u with | .RealType => some (some []) | _ => some none
  | .StringType => match u with | .StringType => some (some []) | _ => some none
  | .BVType s1 w1 => match u with | .BVType s2 w2 => joinPairsM (pairsIfB (s1 == s2)) (pairsIfB (w1 == w2)) | _ => some none
  | .FPType e1 s1 => match u with | .FPType e2 s2 => joinPairsM (pairsIfB (e1 == e2)) (pairsIfB (s1 == s2)) | _ => some none
  | .RoundingModeType => match u with | .RoundingModeType => some (some []) | _ => some none
  | .TypeParameter x1 => match u with | .TypeParameter x2 => pairsIfB (x1 == x2) | _ => some none
  | .TupleType ts1 => match u with | .TupleType ts2 => pairTypesWith tyP rho ts1 ts2 | _ => some none
  | .SetType t1 => match u with | .SetType t2 => tyP rho t1 t2 | _ => some none
  | .BagType t1 => match u with | .BagType t2 => tyP rho t1 t2 | _ => some none
  | .MapType f1 t1 => match u with | .MapType f2 t2 => joinPairsM (tyP rho f1 f2) (tyP rho t1 t2) | _ => some none
  | .FunctionType f1 t1 => match u with | .FunctionType f2 t2 => joinPairsM (pairTypesWith tyP rho f1 f2) (tyP rho t1 t2) | _ => some none
  | .ADTType s1 ts1 => match u with | .ADTType s2 ts2 => joinPairsM (pairsIfB (s1 == s2)) (pairTypesWith tyP rho ts1 ts2) | _ => some none
  | .RefinementType x1 b1 p1 => match u with | .RefinementType x2 b2 p2 => joinPairsM (tyP rho b1 b2) (exP (.IdPair x1 x2 :: rho) p1 p2) | _ => some none
  | .PropType => match u with | .PropType => some (some []) | _ => some none
  | .PiType ps1 t1 => match u with | .PiType ps2 t2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (tyP (bindPairs ps1 ps2 rho) t1 t2) | _ => some none
  | .SigmaType ps1 t1 => match u with | .SigmaType ps2 t2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (tyP (bindPairsSeq ps1 ps2 rho) t1 t2) | _ => some none

theorem pairShapeStep_eq {tyEq : Ty → Ty → Option Bool}
    (_htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T' rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T' rho a b = res)
    (rho : List IdPair) (t u : Ty) {res : Option (List IdPair)}
    (h : pairShapeStep tyEq tyP exP rho t u = some res) : pair_shape T T' rho t u = res := by
  cases t
  · -- IntegerType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- BooleanType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- UnitType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- CharType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- RealType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- StringType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- BVType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- FPType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- RoundingModeType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- TypeParameter
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  · -- TupleType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact pairTypesWith_eq hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  · -- SetType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  · -- BagType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  · -- MapType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hty rho _ _ _ hb) (fun _ hb => hty rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- FunctionType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairTypesWith_eq hty rho _ _ _ hb) (fun _ hb => hty rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- ADTType
    rename_i s1 ts1
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · next s2 ts2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => pairTypesWith_eq hty rho ts1 ts2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- RefinementType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hty rho _ _ _ hb) (fun _ hb => hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  · -- PropType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  · -- PiType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hty _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  · -- SigmaType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairsSeq_eq] at hb; exact hty _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))

/-- Whether a type is a type parameter. -/
def isTyParam : Ty → Bool
  | .TypeParameter _ => true
  | _ => false

/-- One step of computable `pair_type`: type parameters, which the environment may bind, are left
undecided. -/
def pairTypeStep (tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (t u : Ty) : Option (Option (List IdPair)) :=
  if isTyParam t || isTyParam u then none else pairShapeStep tyEq tyP exP rho t u

private theorem pairTypeStep_eq {tyEq : Ty → Ty → Option Bool}
    (htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T' rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T' rho a b = res)
    (rho : List IdPair) (t u : Ty) {res : Option (List IdPair)}
    (h : pairTypeStep tyEq tyP exP rho t u = some res) : pair_type T T' rho t u = res := by
  unfold pairTypeStep at h
  split at h
  · cases h
  · rename_i hc
    have ht : ∀ x, t ≠ .TypeParameter x := by rintro x rfl; simp [isTyParam] at hc
    have hu : ∀ x, u ≠ .TypeParameter x := by rintro x rfl; simp [isTyParam] at hc
    rw [Inox.Equivalent.pair_type_shape ht (Inox.Equivalent.not_bound hu)]
    exact pairShapeStep_eq htEq hty hex rho t u h

/-- One step of computable `pair_expr`. -/
def pairExprStep (_tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (e f : Expr) : Option (Option (List IdPair)) :=
  match e with
  | .Assume p1 b1 => match f with | .Assume p2 b2 => joinPairsM (exP rho p1 p2) (exP rho b1 b2) | _ => some none
  | .Variable x1 => match f with | .Variable x2 => some (pairVarB rho x1 x2) | _ => some none
  | .Let x1 v1 b1 => match f with | .Let x2 v2 b2 => joinPairsM (exP rho v1 v2) (exP (.IdPair x1 x2 :: rho) b1 b2) | _ => some none
  | .Application fn1 as1 => match f with | .Application fn2 as2 => joinPairsM (exP rho fn1 fn2) (pairExprsWith exP rho as1 as2) | _ => some none
  | .Lambda ps1 b1 => match f with | .Lambda ps2 b2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (exP (bindPairs ps1 ps2 rho) b1 b2) | _ => some none
  | .Forall ps1 b1 => match f with | .Forall ps2 b2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (exP (bindPairs ps1 ps2 rho) b1 b2) | _ => some none
  | .UninterpretedCall x1 ts1 as1 => match f with | .UninterpretedCall x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .Error => match f with | .Error => some (some []) | _ => some none
  | .FunctionInvocation x1 ts1 as1 => match f with | .FunctionInvocation x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .IfExpr c1 t1 e1 => match f with | .IfExpr c2 t2 e2 => joinPairsM (exP rho c1 c2) (joinPairsM (exP rho t1 t2) (exP rho e1 e2)) | _ => some none
  | .CharLiteral c1 => match f with | .CharLiteral c2 => pairsIfB (c1 == c2) | _ => some none
  | .BVLiteral s1 w1 b1 => match f with | .BVLiteral s2 w2 b2 => joinPairsM (pairsIfB (s1 == s2)) (joinPairsM (pairsIfB (w1 == w2)) (pairsIfB (b1 == b2))) | _ => some none
  | .IntegerLiteral v1 => match f with | .IntegerLiteral v2 => pairsIfB (v1 == v2) | _ => some none
  | .FractionLiteral n1 d1 => match f with | .FractionLiteral n2 d2 => joinPairsM (pairsIfB (n1 == n2)) (pairsIfB (d1 == d2)) | _ => some none
  | .FPLiteral ex1 s1 b1 => match f with | .FPLiteral ex2 s2 b2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (s1 == s2)) (pairsIfB (b1 == b2))) | _ => some none
  | .BooleanLiteral v1 => match f with | .BooleanLiteral v2 => pairsIfB (v1 == v2) | _ => some none
  | .StringLiteral cs1 => match f with | .StringLiteral cs2 => pairsIfB (intsBeq cs1 cs2) | _ => some none
  | .UnitLiteral => match f with | .UnitLiteral => some (some []) | _ => some none
  | .RoundNearestTiesToEven => match f with | .RoundNearestTiesToEven => some (some []) | _ => some none
  | .RoundNearestTiesToAway => match f with | .RoundNearestTiesToAway => some (some []) | _ => some none
  | .RoundTowardPositive => match f with | .RoundTowardPositive => some (some []) | _ => some none
  | .RoundTowardNegative => match f with | .RoundTowardNegative => some (some []) | _ => some none
  | .RoundTowardZero => match f with | .RoundTowardZero => some (some []) | _ => some none
  | .ADT x1 ts1 as1 => match f with | .ADT x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .IsConstructor e1 x1 => match f with | .IsConstructor e2 x2 => joinPairsM (exP rho e1 e2) (pairsIfB (x1 == x2)) | _ => some none
  | .ADTSelector e1 x1 => match f with | .ADTSelector e2 x2 => joinPairsM (exP rho e1 e2) (pairsIfB (x1 == x2)) | _ => some none
  | .Equals l1 r1 => match f with | .Equals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .And es1 => match f with | .And es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .Or es1 => match f with | .Or es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .Implies l1 r1 => match f with | .Implies l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Not e1 => match f with | .Not e2 => exP rho e1 e2 | _ => some none
  | .StringConcat l1 r1 => match f with | .StringConcat l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SubString e1 s1 t1 => match f with | .SubString e2 s2 t2 => joinPairsM (exP rho e1 e2) (joinPairsM (exP rho s1 s2) (exP rho t1 t2)) | _ => some none
  | .StringLength e1 => match f with | .StringLength e2 => exP rho e1 e2 | _ => some none
  | .Plus l1 r1 => match f with | .Plus l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Minus l1 r1 => match f with | .Minus l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .UMinus e1 => match f with | .UMinus e2 => exP rho e1 e2 | _ => some none
  | .Times l1 r1 => match f with | .Times l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Division l1 r1 => match f with | .Division l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Remainder l1 r1 => match f with | .Remainder l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Modulo l1 r1 => match f with | .Modulo l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .LessThan l1 r1 => match f with | .LessThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .GreaterThan l1 r1 => match f with | .GreaterThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .LessEquals l1 r1 => match f with | .LessEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .GreaterEquals l1 r1 => match f with | .GreaterEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVNot e1 => match f with | .BVNot e2 => exP rho e1 e2 | _ => some none
  | .BVAnd l1 r1 => match f with | .BVAnd l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVOr l1 r1 => match f with | .BVOr l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVXor l1 r1 => match f with | .BVXor l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVShiftLeft l1 r1 => match f with | .BVShiftLeft l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVAShiftRight l1 r1 => match f with | .BVAShiftRight l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVLShiftRight l1 r1 => match f with | .BVLShiftRight l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVNarrowingCast e1 w1 => match f with | .BVNarrowingCast e2 w2 => joinPairsM (exP rho e1 e2) (pairsIfB (w1 == w2)) | _ => some none
  | .BVWideningCast e1 w1 => match f with | .BVWideningCast e2 w2 => joinPairsM (exP rho e1 e2) (pairsIfB (w1 == w2)) | _ => some none
  | .BVUnsignedToSigned e1 => match f with | .BVUnsignedToSigned e2 => exP rho e1 e2 | _ => some none
  | .BVSignedToUnsigned e1 => match f with | .BVSignedToUnsigned e2 => exP rho e1 e2 | _ => some none
  | .BVToInt e1 => match f with | .BVToInt e2 => exP rho e1 e2 | _ => some none
  | .IntToBV w1 s1 e1 => match f with | .IntToBV w2 s2 e2 => joinPairsM (pairsIfB (w1 == w2)) (joinPairsM (pairsIfB (s1 == s2)) (exP rho e1 e2)) | _ => some none
  | .FPEquals l1 r1 => match f with | .FPEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPAdd rm1 l1 r1 => match f with | .FPAdd rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPSub rm1 l1 r1 => match f with | .FPSub rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPUMinus e1 => match f with | .FPUMinus e2 => exP rho e1 e2 | _ => some none
  | .FPFMA rm1 a1 b1 c1 => match f with | .FPFMA rm2 a2 b2 c2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho a1 a2) (joinPairsM (exP rho b1 b2) (exP rho c1 c2))) | _ => some none
  | .FPMul rm1 l1 r1 => match f with | .FPMul rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPDiv rm1 l1 r1 => match f with | .FPDiv rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPAbs e1 => match f with | .FPAbs e2 => exP rho e1 e2 | _ => some none
  | .FPMax l1 r1 => match f with | .FPMax l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPMin l1 r1 => match f with | .FPMin l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPRound rm1 e1 => match f with | .FPRound rm2 e2 => joinPairsM (exP rho rm1 rm2) (exP rho e1 e2) | _ => some none
  | .Sqrt rm1 e1 => match f with | .Sqrt rm2 e2 => joinPairsM (exP rho rm1 rm2) (exP rho e1 e2) | _ => some none
  | .FPCast ex1 sg1 rm1 e1 => match f with | .FPCast ex2 sg2 rm2 e2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (sg1 == sg2)) (joinPairsM (exP rho rm1 rm2) (exP rho e1 e2))) | _ => some none
  | .FPFromBinary ex1 sg1 e1 => match f with | .FPFromBinary ex2 sg2 e2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (sg1 == sg2)) (exP rho e1 e2)) | _ => some none
  | .FPToBV w1 s1 rm1 e1 => match f with | .FPToBV w2 s2 rm2 e2 => joinPairsM (pairsIfB (w1 == w2)) (joinPairsM (pairsIfB (s1 == s2)) (joinPairsM (exP rho rm1 rm2) (exP rho e1 e2))) | _ => some none
  | .FPToReal e1 => match f with | .FPToReal e2 => exP rho e1 e2 | _ => some none
  | .FPLessThan l1 r1 => match f with | .FPLessThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPGreaterThan l1 r1 => match f with | .FPGreaterThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPLessEquals l1 r1 => match f with | .FPLessEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPGreaterEquals l1 r1 => match f with | .FPGreaterEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPIsZero e1 => match f with | .FPIsZero e2 => exP rho e1 e2 | _ => some none
  | .FPIsInfinite e1 => match f with | .FPIsInfinite e2 => exP rho e1 e2 | _ => some none
  | .FPIsNaN e1 => match f with | .FPIsNaN e2 => exP rho e1 e2 | _ => some none
  | .FPIsNegative e1 => match f with | .FPIsNegative e2 => exP rho e1 e2 | _ => some none
  | .FPIsPositive e1 => match f with | .FPIsPositive e2 => exP rho e1 e2 | _ => some none
  | .FPIsNormal e1 => match f with | .FPIsNormal e2 => exP rho e1 e2 | _ => some none
  | .FPIsSubnormal e1 => match f with | .FPIsSubnormal e2 => exP rho e1 e2 | _ => some none
  | .Tuple es1 => match f with | .Tuple es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .TupleSelect e1 i1 => match f with | .TupleSelect e2 i2 => joinPairsM (exP rho e1 e2) (pairsIfB (i1 == i2)) | _ => some none
  | .FiniteSet es1 t1 => match f with | .FiniteSet es2 t2 => joinPairsM (pairExprsWith exP rho es1 es2) (tyP rho t1 t2) | _ => some none
  | .SetAdd s1 e1 => match f with | .SetAdd s2 e2 => joinPairsM (exP rho s1 s2) (exP rho e1 e2) | _ => some none
  | .ElementOfSet e1 s1 => match f with | .ElementOfSet e2 s2 => joinPairsM (exP rho e1 e2) (exP rho s1 s2) | _ => some none
  | .SubsetOf l1 r1 => match f with | .SubsetOf l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetIntersection l1 r1 => match f with | .SetIntersection l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetUnion l1 r1 => match f with | .SetUnion l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetDifference l1 r1 => match f with | .SetDifference l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FiniteBag ps1 t1 => match f with | .FiniteBag ps2 t2 => joinPairsM (pairEntriesWith exP rho ps1 ps2) (tyP rho t1 t2) | _ => some none
  | .BagAdd b1 e1 => match f with | .BagAdd b2 e2 => joinPairsM (exP rho b1 b2) (exP rho e1 e2) | _ => some none
  | .MultiplicityInBag e1 b1 => match f with | .MultiplicityInBag e2 b2 => joinPairsM (exP rho e1 e2) (exP rho b1 b2) | _ => some none
  | .BagIntersection l1 r1 => match f with | .BagIntersection l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BagUnion l1 r1 => match f with | .BagUnion l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BagDifference l1 r1 => match f with | .BagDifference l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FiniteMap ps1 d1 k1 v1 => match f with | .FiniteMap ps2 d2 k2 v2 => joinPairsM (pairEntriesWith exP rho ps1 ps2) (joinPairsM (exP rho d1 d2) (joinPairsM (tyP rho k1 k2) (tyP rho v1 v2))) | _ => some none
  | .MapApply m1 k1 => match f with | .MapApply m2 k2 => joinPairsM (exP rho m1 m2) (exP rho k1 k2) | _ => some none
  | .MapUpdated m1 k1 v1 => match f with | .MapUpdated m2 k2 v2 => joinPairsM (exP rho m1 m2) (joinPairsM (exP rho k1 k2) (exP rho v1 v2)) | _ => some none
  | .MapMerge m1 a1 b1 => match f with | .MapMerge m2 a2 b2 => joinPairsM (exP rho m1 m2) (joinPairsM (exP rho a1 a2) (exP rho b1 b2)) | _ => some none
  | .PropAnd es1 => match f with | .PropAnd es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .PropOr es1 => match f with | .PropOr es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .PropImplies l1 r1 => match f with | .PropImplies l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .PropNot e1 => match f with | .PropNot e2 => exP rho e1 e2 | _ => some none
  | .PropEquals l1 r1 => match f with | .PropEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .PropIf c1 t1 e1 => match f with | .PropIf c2 t2 e2 => joinPairsM (exP rho c1 c2) (joinPairsM (exP rho t1 t2) (exP rho e1 e2)) | _ => some none
  | .PropAssume p1 b1 => match f with | .PropAssume p2 b2 => joinPairsM (exP rho p1 p2) (exP rho b1 b2) | _ => some none
  | .ExtEquals l1 r1 => match f with | .ExtEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .ExtElementOfSet e1 s1 => match f with | .ExtElementOfSet e2 s2 => joinPairsM (exP rho e1 e2) (exP rho s1 s2) | _ => some none
  | .ExtSubsetOf l1 r1 => match f with | .ExtSubsetOf l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none

theorem pairExprStep_eq {tyEq : Ty → Ty → Option Bool}
    (_htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T' rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T' rho a b = res)
    (rho : List IdPair) (e f : Expr) {res : Option (List IdPair)}
    (h : pairExprStep tyEq tyP exP rho e f = some res) : pair_expr T T' rho e f = res := by
  cases e with
  | Assume p1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Variable x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; dsimp only; exact (pairVarB_eq rho _ _).symm
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Let x1 v1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | Application fn1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairExprsWith_eq hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Lambda ps1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Forall ps1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | UninterpretedCall x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | Error =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | FunctionInvocation x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | IfExpr c1 t1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | CharLiteral c1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | BVLiteral s1 w1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => pairsIfB_eq beq_iff_eq hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | IntegerLiteral v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FractionLiteral n1 d1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPLiteral ex1 s1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => pairsIfB_eq beq_iff_eq hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | BooleanLiteral v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | StringLiteral cs1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next cs2 => exact pairsIfB_eq (intsBeq_spec cs1 cs2 _ rfl) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | UnitLiteral =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | RoundNearestTiesToEven =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | RoundNearestTiesToAway =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | RoundTowardPositive =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | RoundTowardNegative =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | RoundTowardZero =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne)
  | ADT x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | IsConstructor e1 x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | ADTSelector e1 x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Equals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | And es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Or es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Implies l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Not e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | StringConcat l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SubString e1 s1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | StringLength e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Plus l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Minus l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | UMinus e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Times l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Division l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Remainder l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Modulo l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | LessThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | GreaterThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | LessEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | GreaterEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVNot e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | BVAnd l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVOr l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVXor l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVShiftLeft l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVAShiftRight l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVLShiftRight l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVNarrowingCast e1 w1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVWideningCast e1 w1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BVUnsignedToSigned e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | BVSignedToUnsigned e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | BVToInt e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | IntToBV w1 s1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPAdd rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPSub rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPUMinus e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPFMA rm1 a1 b1 c1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _))
  | FPMul rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPDiv rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPAbs e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPMax l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPMin l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPRound rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | Sqrt rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPCast ex1 sg1 rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _))
  | FPFromBinary ex1 sg1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | FPToBV w1 s1 rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _))
  | FPToReal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPLessThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPGreaterThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPLessEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPGreaterEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FPIsZero e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsInfinite e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsNaN e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsNegative e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsPositive e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsNormal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | FPIsSubnormal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | Tuple es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | TupleSelect e1 i1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FiniteSet es1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next es2 t2 =>
      exact joinPairsM_eq (fun _ hb => pairExprsWith_eq hex rho es1 es2 _ hb)
        (fun _ hb => hty rho t1 t2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SetAdd s1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | ElementOfSet e1 s1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SubsetOf l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SetIntersection l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SetUnion l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | SetDifference l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FiniteBag ps1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next ps2 t2 =>
      exact joinPairsM_eq (fun _ hb => pairEntriesWith_eq hex rho ps1 ps2 _ hb)
        (fun _ hb => hty rho t1 t2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BagAdd b1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | MultiplicityInBag e1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BagIntersection l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BagUnion l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | BagDifference l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | FiniteMap ps1 d1 k1 v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next ps2 d2 k2 v2 =>
      exact joinPairsM_eq (fun _ hb => pairEntriesWith_eq hex rho ps1 ps2 _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho d1 d2 _ hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hty rho k1 k2 _ hd)
            (fun _ hd => hty rho v1 v2 _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _))
  | MapApply m1 k1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | MapUpdated m1 k1 v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | MapMerge m1 a1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | PropAnd es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | PropOr es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | PropImplies l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | PropNot e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _))
  | PropEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | PropIf c1 t1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _))
  | PropAssume p1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | ExtEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | ExtElementOfSet e1 s1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))
  | ExtSubsetOf l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _))

mutual
/-- Fuel-bounded computable `pair_type`. -/
def pairTypeFuel : Nat → List IdPair → Ty → Ty → Option (Option (List IdPair))
  | 0, _, _, _ => none
  | n + 1, rho, t, u => pairTypeStep (tyFullEqFuel n) (pairTypeFuel n) (pairExprFuel n) rho t u

/-- Fuel-bounded computable `pair_expr`. -/
def pairExprFuel : Nat → List IdPair → Expr → Expr → Option (Option (List IdPair))
  | 0, _, _, _ => none
  | n + 1, rho, e, f => pairExprStep (tyFullEqFuel n) (pairTypeFuel n) (pairExprFuel n) rho e f
end

private theorem pairFuel_eq : ∀ n : Nat,
    (∀ rho t u res, pairTypeFuel n rho t u = some res → pair_type T T' rho t u = res) ∧
    (∀ rho e f res, pairExprFuel n rho e f = some res → pair_expr T T' rho e f = res)
  | 0 => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | n + 1 =>
    let ⟨ht, he⟩ := pairFuel_eq n
    ⟨fun rho t u _ h => pairTypeStep_eq (fullEqFuel_spec n).1 ht he rho t u h,
     fun rho e f _ h => pairExprStep_eq (fullEqFuel_spec n).1 ht he rho e f h⟩

/-- A match of types that `pairTypeFuel` computes is `pair_type`'s. -/
theorem pairTypeFuel_eq {n : Nat} {rho : List IdPair} {t u : Ty} {res : Option (List IdPair)}
    (h : pairTypeFuel n rho t u = some res) : pair_type T T' rho t u = res :=
  (pairFuel_eq n).1 rho t u res h

/-- A match of expressions that `pairExprFuel` computes is `pair_expr`'s. -/
theorem pairExprFuel_eq {n : Nat} {rho : List IdPair} {e f : Expr} {res : Option (List IdPair)}
    (h : pairExprFuel n rho e f = some res) : pair_expr T T' rho e f = res :=
  (pairFuel_eq n).2 rho e f res h

/-- Computable test that `pair_expr T T' rho e f = none`. -/
def pairExprIsNone (rho : List IdPair) (e f : Expr) : Bool :=
  match pairExprFuel (exprDepth e + 1) rho e f with
  | some none => true
  | _ => false

theorem pairExprIsNone_eq (rho : List IdPair) (e f : Expr)
    (h : pairExprIsNone rho e f = true) : pair_expr T T' rho e f = none := by
  unfold pairExprIsNone at h
  split at h
  · next heq => exact (pairFuel_eq (exprDepth e + 1)).2 rho e f none heq
  · cases h

end PairEnv

/-! ## Decidable recognizers -/

/-- The equation that the conclusion of an `Unfold` clause states: `(= lhs rhs)` itself, or under
a further guard, `(=> g (= lhs rhs))`, as Inox states it where bodies may fail. -/
def unfoldConc (conc : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  match asEq conc with
  | some lr => some lr
  | none =>
    match asImp conc with
    | some (_, c) => asEq c
    | none => none

/-- The failure-call specification from the defining equations `funEqs r`. -/
def failCall (r : TermSteps) (D : List Data) (S : List Sig) :
    Id → List SmtTerm → Option SmtTerm :=
  failK D S (failBodies r) ((funEqs r).length + 1)

/-! ## Soundness in the intended model -/

section GenericSoundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem eval_imp_of (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hbool : __smtx_typeof (.imp p q) = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  have ⟨hp, hq⟩ := typeof_imp_bool hbool
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
  cases bp
  · obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bq <;> simp [__smtx_model_eval, hbp, hbq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]
  · rw [__smtx_model_eval, hpq hbp]
    exact eval_imp_true hty hwf hp

theorem kSound_under_prem (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {p : Paths}
    {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {q : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true) :
    KSound M (p.under q) :=
  kSound_under hty hctx.wf
    (kSound_append (kSound_closeK hctx.close (p.defs.length + p.ones.length) (lits_sound q true hq))
      hctx.known)

theorem called_of_callReached [G.Reads] (hO : O.Sound) (hTW : O.Answered)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J) {q call : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true)
    (h : callReached p J q call = true) :
    Called G O P D S M call := by
  simp only [callReached, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact hJ (q, call) h hq
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hctx hJ (kSound_under_prem hty hctx hq) h

theorem eval_eq_of_termEqIn_left {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {a b : SmtTerm} (h : termEqIn K a b = true)
    (hne : ∀ r, __smtx_model_eval M b ≠ .RegLan r) :
    __smtx_model_eval M a = __smtx_model_eval M b := by
  simp only [termEqIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | hmem) | hmem
  · rfl
  · exact eval_eq_true_eq (hK _ hmem) hne
  · exact (eval_eq_true_eq (hK _ hmem) (fun r hr => by
      have heq : __smtx_model_eval M (.eq b a) = SmtValue.Boolean true := hK _ hmem
      simp only [__smtx_model_eval, hr] at heq
      cases hb : __smtx_model_eval M b <;> simp [hb, __smtx_model_eval_eq] at heq
      all_goals first
        | exact hne _ hb
        | (unfold native_veq at heq; simp at heq))).symm

theorem eval_not_eq_of {M : SmtModel} {a b : SmtTerm}
    (hneR : ∀ r, __smtx_model_eval M b ≠ .RegLan r)
    (hne : __smtx_model_eval M a ≠ __smtx_model_eval M b) :
    __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true := by
  cases h : __smtx_model_eval M (.eq a b) with
  | Boolean b0 =>
    cases b0
    · change __smtx_model_eval_not (__smtx_model_eval M (.eq a b)) = SmtValue.Boolean true
      rw [h]
      rfl
    · exact absurd (eval_eq_true_eq h hneR) hne
  | _ =>
    have : ∃ x, __smtx_model_eval M (.eq a b) = .Boolean x := by
      simp only [__smtx_model_eval]
      exact eval_eq_isBool _ _
    obtain ⟨x, hx⟩ := this
    rw [hx] at h
    cases h

theorem eval_eq_symm_of {M : SmtModel} {a b : SmtTerm}
    (hne : ∀ r, __smtx_model_eval M b ≠ .RegLan r)
    (h : __smtx_model_eval M (.eq a b) = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq b a) = SmtValue.Boolean true := by
  have hab := eval_eq_true_eq h hne
  simp only [__smtx_model_eval, hab]
  exact eval_eq_refl _

theorem eval_iff_of (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {p q : SmtTerm} (hpB : __smtx_typeof p = SmtType.Bool) (hqB : __smtx_typeof q = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true ↔
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq p q) = SmtValue.Boolean true := by
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hpB
  obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqB
  have hbb : bp = bq := by
    cases bp <;> cases bq
    · rfl
    · have h1 := hpq.mpr hbq
      rw [hbp] at h1
      cases h1
    · have h1 := hpq.mp hbp
      rw [hbq] at h1
      cases h1
    · rfl
  subst hbb
  simp [__smtx_model_eval, hbp, hbq, eval_eq_refl]

end GenericSoundness

theorem unfoldConc_eq {conc lhs rhs : SmtTerm} (h : unfoldConc conc = some (lhs, rhs)) :
    conc = .eq lhs rhs ∨ ∃ g, conc = .imp g (.eq lhs rhs) := by
  unfold unfoldConc at h
  cases he : asEq conc with
  | some lr =>
    rw [he] at h
    cases h
    exact .inl (asEq_eq he)
  | none =>
    rw [he] at h
    cases hi : asImp conc with
    | none => rw [hi] at h; cases h
    | some gc =>
      rcases gc with ⟨g, c⟩
      rw [hi] at h
      exact .inr ⟨g, by rw [asImp_eq hi, asEq_eq h]⟩

end LamCheck

end Inox.Rules
