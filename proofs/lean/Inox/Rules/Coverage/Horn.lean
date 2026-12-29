/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Entailed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Chains of clauses that make a literal true where a blocker holds

`Derives C b c` is the chains along which the Boolean `c` is true in every model of the clauses `C`
where `b` is true: `b` itself, a conjunct of `b`, `true`, or what a clause of `C` gives (`Yields`):
the clause itself, a conjunct of it, the conclusion of an implication whose premise holds where `b`
does, the branch of a conditional whose condition does, one side of an equality whose other side
does, or the disjunct of a disjunction whose other side is `false` or refuted (`isFalseP`: either
`.not y` holds, or `y = .not k` and `k` holds), as the targets of `Enables` rules with one
blocker mean (`Inox.Certify.blockClauses`) and guarded `DispatchFailure` clauses (`orAll`).
These are the chains along which Inox defines its typings and blockers
(see `Inox/Rules/Coverage/Typed.lean`).

`Derives`/`Yields` retain the original `.Boolean false` disjunction rules for backwards
compatibility; `DerivesG`/`YieldsG` extend them with `orNotL`, `orNotR`, `orNegL`, and `orNegR`
for arbitrary non-`false` guards refuted in `saturate`.

`saturate C b` computes the terms that such chains make true under `b`, round after round of what
the clauses give (`give`), until a round adds nothing. Each round that adds something adds a
subterm of a clause that it did not have (`subs`), so that the number of these subterms bounds the
rounds and the check needs no bound on the length of the chains. `saturate_sound` proves its terms
true, and `saturate_complete` / `saturate_completeG` that it has every term that a chain makes
true, however long.
`hornFact` checks a fact `(=> b c)` with it; `Inox.Rules.clausesIT` tries it on the clauses of
`clausesOfIT` once its other checks fail.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-! ## Evaluation -/


theorem eval_true_eq : ∀ {M : SmtModel}, __smtx_model_eval M (.Boolean true) = .Boolean true := by
  intro M; simp [__smtx_model_eval]

theorem eval_ite_true {M : SmtModel} {k x y : SmtTerm}
    (hk : __smtx_model_eval M k = .Boolean true) :
    __smtx_model_eval M (.ite k x y) = __smtx_model_eval M x := by
  simp [__smtx_model_eval, hk, __smtx_model_eval_ite]

/-- An equality that is true, with a side that is true, has its other side true. -/
theorem eval_eq_true_left {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true)
    (hx : __smtx_model_eval M x = .Boolean true) :
    __smtx_model_eval M y = .Boolean true := by
  simp only [__smtx_model_eval, hx] at h
  cases hy : __smtx_model_eval M y <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem eval_and_true {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.and a b) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval] at h
  cases ha : __smtx_model_eval M a <;> cases hb : __smtx_model_eval M b <;>
    simp_all [__smtx_model_eval_and, native_and]

theorem eval_not_true_eq_false {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.not a) = .Boolean true) :
    __smtx_model_eval M a = .Boolean false := by
  simp only [__smtx_model_eval] at h
  cases ha : __smtx_model_eval M a <;> simp_all [__smtx_model_eval_not, native_not]

theorem eval_not_true_of_false {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M (.not a) = .Boolean false := by
  simp [__smtx_model_eval, h, __smtx_model_eval_not, native_not]

theorem eval_or_false_right_of {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.or a b) = .Boolean true)
    (hb : __smtx_model_eval M b = .Boolean false) :
    __smtx_model_eval M a = .Boolean true := by
  simp only [__smtx_model_eval, hb] at h
  cases ha : __smtx_model_eval M a <;> simp_all [__smtx_model_eval_or, native_or]

theorem eval_or_false_left_of {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.or a b) = .Boolean true)
    (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval, ha] at h
  cases hb : __smtx_model_eval M b <;> simp_all [__smtx_model_eval_or, native_or]

theorem eval_or_false_right {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.or a (.Boolean false)) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true :=
  eval_or_false_right_of h rfl

theorem eval_or_false_left {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.or (.Boolean false) a) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true :=
  eval_or_false_left_of h rfl

theorem eval_imp_mp {M : SmtModel} {a b : SmtTerm}
    (himp : __smtx_model_eval M (.imp a b) = .Boolean true)
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval, ha] at himp
  cases hb : __smtx_model_eval M b <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_not, __smtx_model_eval_or, native_not, native_or]

theorem eval_eq_true_right {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true)
    (hy : __smtx_model_eval M y = .Boolean true) :
    __smtx_model_eval M x = .Boolean true :=
  Inox.eval_eq_bool h hy


/-! ## The chains -/

mutual
/-- The chains of the clauses `C` along which `c` is true where `b` is. -/
inductive Derives (C : List SmtTerm) : SmtTerm → SmtTerm → Prop
  | tru {b : SmtTerm} : Derives C b (.Boolean true)
  | refl {b : SmtTerm} : Derives C b b
  | andL {x y c : SmtTerm} : Derives C x c → Derives C (.and x y) c
  | andR {x y c : SmtTerm} : Derives C y c → Derives C (.and x y) c
  | clause {b φ c : SmtTerm} : φ ∈ C → Yields C b φ c → Derives C b c

/-- Where `b` is true, the clause `φ` makes `c` true. -/
inductive Yields (C : List SmtTerm) : SmtTerm → SmtTerm → SmtTerm → Prop
  | self {b c : SmtTerm} : Yields C b c c
  | andL {b x y c : SmtTerm} : Yields C b x c → Yields C b (.and x y) c
  | andR {b x y c : SmtTerm} : Yields C b y c → Yields C b (.and x y) c
  | imp {b k ψ c : SmtTerm} : Yields C b ψ c → Derives C b k → Yields C b (.imp k ψ) c
  | ite {b k ψ χ c : SmtTerm} : Yields C b ψ c → Derives C b k → Yields C b (.ite k ψ χ) c
  | eqL {b p ψ c : SmtTerm} : Yields C b ψ c → Derives C b p → Yields C b (.eq p ψ) c
  | eqR {b p ψ c : SmtTerm} : Yields C b p c → Derives C b ψ → Yields C b (.eq p ψ) c
  | orL {b x c : SmtTerm} : Yields C b x c → Yields C b (.or x (.Boolean false)) c
  | orR {b y c : SmtTerm} : Yields C b y c → Yields C b (.or (.Boolean false) y) c
end

mutual
/-- Extended chains of the clauses `C` along which `c` is true where `b` is, allowing
disjunctions to peel arbitrary non-`false` guards refuted by `DerivesG` (`orNotL`, `orNotR`,
`orNegL`, `orNegR`). -/
inductive DerivesG (C : List SmtTerm) : SmtTerm → SmtTerm → Prop
  | tru {b : SmtTerm} : DerivesG C b (.Boolean true)
  | refl {b : SmtTerm} : DerivesG C b b
  | andL {x y c : SmtTerm} : DerivesG C x c → DerivesG C (.and x y) c
  | andR {x y c : SmtTerm} : DerivesG C y c → DerivesG C (.and x y) c
  | clause {b φ c : SmtTerm} : φ ∈ C → YieldsG C b φ c → DerivesG C b c

/-- Where `b` is true, the clause `φ` makes `c` true (including peeling arbitrary non-`false`
guards refuted by `DerivesG`). -/
inductive YieldsG (C : List SmtTerm) : SmtTerm → SmtTerm → SmtTerm → Prop
  | self {b c : SmtTerm} : YieldsG C b c c
  | andL {b x y c : SmtTerm} : YieldsG C b x c → YieldsG C b (.and x y) c
  | andR {b x y c : SmtTerm} : YieldsG C b y c → YieldsG C b (.and x y) c
  | imp {b k ψ c : SmtTerm} : YieldsG C b ψ c → DerivesG C b k → YieldsG C b (.imp k ψ) c
  | ite {b k ψ χ c : SmtTerm} : YieldsG C b ψ c → DerivesG C b k → YieldsG C b (.ite k ψ χ) c
  | eqL {b p ψ c : SmtTerm} : YieldsG C b ψ c → DerivesG C b p → YieldsG C b (.eq p ψ) c
  | eqR {b p ψ c : SmtTerm} : YieldsG C b p c → DerivesG C b ψ → YieldsG C b (.eq p ψ) c
  | orL {b x c : SmtTerm} : YieldsG C b x c → YieldsG C b (.or x (.Boolean false)) c
  | orR {b y c : SmtTerm} : YieldsG C b y c → YieldsG C b (.or (.Boolean false) y) c
  | orNotL {b x y c : SmtTerm} : YieldsG C b x c → DerivesG C b (.not y) →
      YieldsG C b (.or x y) c
  | orNotR {b x y c : SmtTerm} : YieldsG C b y c → DerivesG C b (.not x) →
      YieldsG C b (.or x y) c
  | orNegL {b x k c : SmtTerm} : YieldsG C b x c → DerivesG C b k →
      YieldsG C b (.or x (.not k)) c
  | orNegR {b k y c : SmtTerm} : YieldsG C b y c → DerivesG C b k →
      YieldsG C b (.or (.not k) y) c
end

mutual
theorem Derives.toG {C : List SmtTerm} : ∀ {b c : SmtTerm}, Derives C b c → DerivesG C b c
  | _, _, .tru => .tru
  | _, _, .refl => .refl
  | _, _, .andL h => .andL (Derives.toG h)
  | _, _, .andR h => .andR (Derives.toG h)
  | _, _, .clause hφ hy => .clause hφ (Yields.toG hy)

theorem Yields.toG {C : List SmtTerm} : ∀ {b φ c : SmtTerm}, Yields C b φ c → YieldsG C b φ c
  | _, _, _, .self => .self
  | _, _, _, .andL h => .andL (Yields.toG h)
  | _, _, _, .andR h => .andR (Yields.toG h)
  | _, _, _, .imp h hk => .imp (Yields.toG h) (Derives.toG hk)
  | _, _, _, .ite h hk => .ite (Yields.toG h) (Derives.toG hk)
  | _, _, _, .eqL h hp => .eqL (Yields.toG h) (Derives.toG hp)
  | _, _, _, .eqR h hψ => .eqR (Yields.toG h) (Derives.toG hψ)
  | _, _, _, .orL h => .orL (Yields.toG h)
  | _, _, _, .orR h => .orR (Yields.toG h)
end

mutual
theorem YieldsG.projL {C : List SmtTerm} :
    ∀ {b φ x y : SmtTerm}, YieldsG C b φ (.and x y) → YieldsG C b φ x
  | _, _, _, _, .self => .andL .self
  | _, _, _, _, .andL h => .andL (YieldsG.projL h)
  | _, _, _, _, .andR h => .andR (YieldsG.projL h)
  | _, _, _, _, .imp h hk => .imp (YieldsG.projL h) hk
  | _, _, _, _, .ite h hk => .ite (YieldsG.projL h) hk
  | _, _, _, _, .eqL h hp => .eqL (YieldsG.projL h) hp
  | _, _, _, _, .eqR h hψ => .eqR (YieldsG.projL h) hψ
  | _, _, _, _, .orL h => .orL (YieldsG.projL h)
  | _, _, _, _, .orR h => .orR (YieldsG.projL h)
  | _, _, _, _, .orNotL h hk => .orNotL (YieldsG.projL h) hk
  | _, _, _, _, .orNotR h hk => .orNotR (YieldsG.projL h) hk
  | _, _, _, _, .orNegL h hk => .orNegL (YieldsG.projL h) hk
  | _, _, _, _, .orNegR h hk => .orNegR (YieldsG.projL h) hk

theorem YieldsG.projR {C : List SmtTerm} :
    ∀ {b φ x y : SmtTerm}, YieldsG C b φ (.and x y) → YieldsG C b φ y
  | _, _, _, _, .self => .andR .self
  | _, _, _, _, .andL h => .andL (YieldsG.projR h)
  | _, _, _, _, .andR h => .andR (YieldsG.projR h)
  | _, _, _, _, .imp h hk => .imp (YieldsG.projR h) hk
  | _, _, _, _, .ite h hk => .ite (YieldsG.projR h) hk
  | _, _, _, _, .eqL h hp => .eqL (YieldsG.projR h) hp
  | _, _, _, _, .eqR h hψ => .eqR (YieldsG.projR h) hψ
  | _, _, _, _, .orL h => .orL (YieldsG.projR h)
  | _, _, _, _, .orR h => .orR (YieldsG.projR h)
  | _, _, _, _, .orNotL h hk => .orNotL (YieldsG.projR h) hk
  | _, _, _, _, .orNotR h hk => .orNotR (YieldsG.projR h) hk
  | _, _, _, _, .orNegL h hk => .orNegL (YieldsG.projR h) hk
  | _, _, _, _, .orNegR h hk => .orNegR (YieldsG.projR h) hk

theorem DerivesG.projL {C : List SmtTerm} :
    ∀ {b x y : SmtTerm}, DerivesG C b (.and x y) → DerivesG C b x
  | _, _, _, .refl => .andL .refl
  | _, _, _, .andL h => .andL (DerivesG.projL h)
  | _, _, _, .andR h => .andR (DerivesG.projL h)
  | _, _, _, .clause hφ hy => .clause hφ (YieldsG.projL hy)

theorem DerivesG.projR {C : List SmtTerm} :
    ∀ {b x y : SmtTerm}, DerivesG C b (.and x y) → DerivesG C b y
  | _, _, _, .refl => .andR .refl
  | _, _, _, .andL h => .andL (DerivesG.projR h)
  | _, _, _, .andR h => .andR (DerivesG.projR h)
  | _, _, _, .clause hφ hy => .clause hφ (YieldsG.projR hy)
end

mutual
theorem DerivesG.trans {C : List SmtTerm} {a : SmtTerm} :
    ∀ {b c : SmtTerm}, DerivesG C a b → DerivesG C b c → DerivesG C a c
  | _, _, _, .tru => .tru
  | _, _, hab, .refl => hab
  | _, _, hab, .andL h => DerivesG.trans (DerivesG.projL hab) h
  | _, _, hab, .andR h => DerivesG.trans (DerivesG.projR hab) h
  | _, _, hab, .clause hφ hy => .clause hφ (YieldsG.trans hab hy)

theorem YieldsG.trans {C : List SmtTerm} {a : SmtTerm} :
    ∀ {b φ c : SmtTerm}, DerivesG C a b → YieldsG C b φ c → YieldsG C a φ c
  | _, _, _, _, .self => .self
  | _, _, _, hab, .andL h => .andL (YieldsG.trans hab h)
  | _, _, _, hab, .andR h => .andR (YieldsG.trans hab h)
  | _, _, _, hab, .imp h hk => .imp (YieldsG.trans hab h) (DerivesG.trans hab hk)
  | _, _, _, hab, .ite h hk => .ite (YieldsG.trans hab h) (DerivesG.trans hab hk)
  | _, _, _, hab, .eqL h hp => .eqL (YieldsG.trans hab h) (DerivesG.trans hab hp)
  | _, _, _, hab, .eqR h hψ => .eqR (YieldsG.trans hab h) (DerivesG.trans hab hψ)
  | _, _, _, hab, .orL h => .orL (YieldsG.trans hab h)
  | _, _, _, hab, .orR h => .orR (YieldsG.trans hab h)
  | _, _, _, hab, .orNotL h hk => .orNotL (YieldsG.trans hab h) (DerivesG.trans hab hk)
  | _, _, _, hab, .orNotR h hk => .orNotR (YieldsG.trans hab h) (DerivesG.trans hab hk)
  | _, _, _, hab, .orNegL h hk => .orNegL (YieldsG.trans hab h) (DerivesG.trans hab hk)
  | _, _, _, hab, .orNegR h hk => .orNegR (YieldsG.trans hab h) (DerivesG.trans hab hk)
end

/-! ## Saturation -/

/-- Whether `t` is syntactically `false`, or refuted by `p` (`p (.not t)`, or `p k` when
`t = .not k`). -/
def isFalseP (p : SmtTerm → Bool) : SmtTerm → Bool
  | .Boolean false => true
  | .not k => p k || p (.not (.not k))
  | t => p (.not t)

theorem isFalseP_sound {M : SmtModel} {S : List SmtTerm}
    (hS : ∀ s ∈ S, __smtx_model_eval M s = .Boolean true) {t : SmtTerm}
    (h : isFalseP S.contains t = true) :
    __smtx_model_eval M t = .Boolean false := by
  cases t with
  | Boolean v =>
    cases v with
    | false => rfl
    | true =>
      simp only [isFalseP] at h
      exact eval_not_true_eq_false (hS _ (by simpa using h))
  | not k =>
    simp only [isFalseP, Bool.or_eq_true] at h
    rcases h with hk | hk
    · exact eval_not_true_of_false (hS k (by simpa using hk))
    · exact eval_not_true_eq_false (hS _ (by simpa using hk))
  | _ =>
    simp only [isFalseP] at h
    exact eval_not_true_eq_false (hS _ (by simpa using h))

theorem isFalseP_of_not_mem {S : List SmtTerm} {t : SmtTerm} (h : SmtTerm.not t ∈ S) :
    isFalseP S.contains t = true := by
  cases t with
  | Boolean v =>
    cases v with
    | false => rfl
    | true => simp [isFalseP, h]
  | not k => simp [isFalseP, h]
  | _ => simp [isFalseP, h]

theorem isFalseP_not_of_mem {S : List SmtTerm} {k : SmtTerm} (h : k ∈ S) :
    isFalseP S.contains (.not k) = true := by
  simp [isFalseP, h]

/-- The terms that the clause `φ` gives where the terms of `S` hold. -/
def give (S : List SmtTerm) : SmtTerm → List SmtTerm
  | φ@(.and x y) => φ :: (give S x ++ give S y)
  | φ@(.imp k ψ) => φ :: (if S.contains k then give S ψ else [])
  | φ@(.ite k ψ _) => φ :: (if S.contains k then give S ψ else [])
  | φ@(.eq p ψ) => φ :: ((if S.contains p then give S ψ else []) ++
      (if S.contains ψ then give S p else []))
  | φ@(.or x y) => φ :: ((if isFalseP S.contains y then give S x else []) ++
      (if isFalseP S.contains x then give S y else []))
  | φ => [φ]

/-- The subterms of `φ` that `give` can give. -/
def subs : SmtTerm → List SmtTerm
  | φ@(.and x y) => φ :: (subs x ++ subs y)
  | φ@(.imp _ ψ) => φ :: subs ψ
  | φ@(.ite _ ψ _) => φ :: subs ψ
  | φ@(.eq p ψ) => φ :: (subs ψ ++ subs p)
  | φ@(.or x y) => φ :: (subs x ++ subs y)
  | φ => [φ]

/-- The blocker, its conjuncts, and `true`. -/
def seeds : SmtTerm → List SmtTerm
  | t@(.and x y) => t :: (seeds x ++ seeds y)
  | t => [t]

/-- The new terms of a round. -/
def round (C S : List SmtTerm) : List SmtTerm :=
  (C.flatMap (give S)).filter fun t => !S.contains t

/-- Rounds of `round` until one adds nothing, or the fuel runs out. -/
def sat (C : List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, S => S
  | n + 1, S =>
    let N := round C S
    if N.isEmpty then S else sat C n (S ++ N)

/-- The terms that the chains of `C` make true where `b` is. -/
def saturate (C : List SmtTerm) (b : SmtTerm) : List SmtTerm :=
  sat C (C.flatMap subs).length (.Boolean true :: seeds b)

/-! ## Soundness -/

theorem give_sound {M : SmtModel} {S : List SmtTerm}
    (hS : ∀ s ∈ S, __smtx_model_eval M s = .Boolean true) (φ : SmtTerm) :
    __smtx_model_eval M φ = .Boolean true →
      ∀ t ∈ give S φ, __smtx_model_eval M t = .Boolean true := by
  cases φ with
  | and x y =>
    have ihx := give_sound hS x
    have ihy := give_sound hS y
    intro hφ t ht
    simp only [give, List.mem_cons, List.mem_append] at ht
    obtain ⟨hx, hy⟩ := eval_and_true hφ
    rcases ht with rfl | ht | ht
    · exact hφ
    · exact ihx hx t ht
    · exact ihy hy t ht
  | imp k ψ =>
    have ihψ := give_sound hS ψ
    intro hφ t ht
    simp only [give, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hφ
    · split at ht
      · next hk => exact ihψ (eval_imp_mp hφ (hS k (by simpa using hk))) t ht
      · cases ht
  | ite k ψ χ =>
    have ihψ := give_sound hS ψ
    intro hφ t ht
    simp only [give, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hφ
    · split at ht
      · next hk =>
        have hk' := hS k (by simpa using hk)
        exact ihψ (by rw [← eval_ite_true (y := χ) hk']; exact hφ) t ht
      · cases ht
  | eq p ψ =>
    have ihp := give_sound hS p
    have ihψ := give_sound hS ψ
    intro hφ t ht
    simp only [give, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · exact hφ
    · split at ht
      · next hp => exact ihψ (eval_eq_true_left hφ (hS p (by simpa using hp))) t ht
      · cases ht
    · split at ht
      · next hψ => exact ihp (eval_eq_true_right hφ (hS ψ (by simpa using hψ))) t ht
      · cases ht
  | or x y =>
    have ihx := give_sound hS x
    have ihy := give_sound hS y
    intro hφ t ht
    simp only [give, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · exact hφ
    · split at ht
      · next hy => exact ihx (eval_or_false_right_of hφ (isFalseP_sound hS hy)) t ht
      · cases ht
    · split at ht
      · next hx => exact ihy (eval_or_false_left_of hφ (isFalseP_sound hS hx)) t ht
      · cases ht
  | _ =>
    intro hφ t ht
    simp only [give, List.mem_singleton] at ht
    subst ht; exact hφ

theorem round_sound {M : SmtModel} {C S : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true)
    (hS : ∀ s ∈ S, __smtx_model_eval M s = .Boolean true) :
    ∀ t ∈ round C S, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  simp only [round, List.mem_filter, List.mem_flatMap] at ht
  obtain ⟨⟨φ, hφ, ht⟩, _⟩ := ht
  exact give_sound hS φ (hC φ hφ) t ht

theorem sat_sound {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) :
    ∀ (n : Nat) (S : List SmtTerm), (∀ s ∈ S, __smtx_model_eval M s = .Boolean true) →
      ∀ t ∈ sat C n S, __smtx_model_eval M t = .Boolean true
  | 0, _, hS => hS
  | n + 1, S, hS => by
    simp only [sat]
    split
    · exact hS
    · refine sat_sound hC n _ ?_
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hS s hs
      · exact round_sound hC hS s hs

theorem seeds_sound {M : SmtModel} (b : SmtTerm) :
    __smtx_model_eval M b = .Boolean true →
      ∀ s ∈ seeds b, __smtx_model_eval M s = .Boolean true := by
  cases b with
  | and x y =>
    have ihx := seeds_sound (M := M) x
    have ihy := seeds_sound (M := M) y
    intro hb s hs
    simp only [seeds, List.mem_cons, List.mem_append] at hs
    obtain ⟨hx, hy⟩ := eval_and_true hb
    rcases hs with rfl | hs | hs
    · exact hb
    · exact ihx hx s hs
    · exact ihy hy s hs
  | _ =>
    intro hb s hs
    simp only [seeds, List.mem_singleton] at hs
    subst hs; exact hb

/-- The terms of `saturate C b` are true in the models of `C` where `b` is. -/
theorem saturate_sound {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {b : SmtTerm}
    (hb : __smtx_model_eval M b = .Boolean true) :
    ∀ t ∈ saturate C b, __smtx_model_eval M t = .Boolean true := by
  refine sat_sound hC _ _ ?_
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact eval_true_eq
  · exact seeds_sound b hb s hs

/-! ## Completeness -/

/-- `S` has every term that the clauses of `C` give where its terms hold. -/
def Closed (C S : List SmtTerm) : Prop := ∀ φ ∈ C, ∀ t ∈ give S φ, t ∈ S

theorem give_subs (S : List SmtTerm) (φ : SmtTerm) : ∀ t ∈ give S φ, t ∈ subs φ := by
  cases φ with
  | and x y =>
    have ihx := give_subs S x
    have ihy := give_subs S y
    intro t ht
    simp only [give, subs, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (ihx t h))
    · exact Or.inr (Or.inr (ihy t h))
  | imp k ψ =>
    have ihψ := give_subs S ψ
    intro t ht
    simp only [give, subs, List.mem_cons] at ht ⊢
    rcases ht with h | h
    · exact Or.inl h
    · split at h
      · exact Or.inr (ihψ t h)
      · cases h
  | ite k ψ χ =>
    have ihψ := give_subs S ψ
    intro t ht
    simp only [give, subs, List.mem_cons] at ht ⊢
    rcases ht with h | h
    · exact Or.inl h
    · split at h
      · exact Or.inr (ihψ t h)
      · cases h
  | eq p ψ =>
    have ihp := give_subs S p
    have ihψ := give_subs S ψ
    intro t ht
    simp only [give, subs, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with h | h | h
    · exact Or.inl h
    · split at h
      · exact Or.inr (Or.inl (ihψ t h))
      · cases h
    · split at h
      · exact Or.inr (Or.inr (ihp t h))
      · cases h
  | or x y =>
    have ihx := give_subs S x
    have ihy := give_subs S y
    intro t ht
    simp only [give, subs, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with h | h | h
    · exact Or.inl h
    · split at h
      · exact Or.inr (Or.inl (ihx t h))
      · cases h
    · split at h
      · exact Or.inr (Or.inr (ihy t h))
      · cases h
  | _ =>
    intro t ht
    simpa [give, subs] using ht

/-- Fewer terms of `U` are missing from a list than from a smaller one that misses one of them. -/
theorem countP_lt {U : List SmtTerm} {p q : SmtTerm → Bool} (hpq : ∀ x ∈ U, q x = true → p x = true)
    {t : SmtTerm} (ht : t ∈ U) (hp : p t = true) (hq : q t = false) :
    U.countP q < U.countP p := by
  induction U with
  | nil => cases ht
  | cons u U ih =>
    have hpq' : ∀ x ∈ U, q x = true → p x = true := fun x hx => hpq x (List.mem_cons_of_mem u hx)
    have hle : U.countP q ≤ U.countP p :=
      List.countP_mono_left (fun x hx hqx => hpq' x hx hqx)
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [List.countP_cons_of_neg (by simp [hq]), List.countP_cons_of_pos hp]; omega
    · have := ih hpq' ht
      by_cases hqu : q u = true
      · rw [List.countP_cons_of_pos hqu, List.countP_cons_of_pos (hpq u List.mem_cons_self hqu)]
        omega
      · rw [List.countP_cons_of_neg hqu]
        by_cases hpu : p u = true
        · rw [List.countP_cons_of_pos hpu]; omega
        · rw [List.countP_cons_of_neg hpu]; omega

theorem sat_closed (C : List SmtTerm) :
    ∀ (n : Nat) (S : List SmtTerm),
      (C.flatMap subs).countP (fun t => !S.contains t) ≤ n → Closed C (sat C n S) ∧ S ⊆ sat C n S
  | 0, S, h => by
    simp only [sat]
    refine ⟨fun φ hφ t ht => ?_, fun _ h => h⟩
    have hU : t ∈ C.flatMap subs := List.mem_flatMap.mpr ⟨φ, hφ, give_subs S φ t ht⟩
    have h0 : (C.flatMap subs).countP (fun t => !S.contains t) = 0 := by omega
    have := (List.countP_eq_zero.mp h0) t hU
    simpa using this
  | n + 1, S, h => by
    simp only [sat]
    split
    · next hN =>
      refine ⟨fun φ hφ t ht => ?_, fun _ h => h⟩
      by_contra hn
      have : t ∈ round C S := by
        simp only [round, List.mem_filter, List.mem_flatMap]
        exact ⟨⟨φ, hφ, ht⟩, by simpa using hn⟩
      simp [List.isEmpty_iff] at hN
      rw [hN] at this; cases this
    · next hN =>
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hN)
      have ht' := ht
      simp only [round, List.mem_filter, List.mem_flatMap] at ht'
      obtain ⟨⟨φ, hφ, htφ⟩, hnS⟩ := ht'
      have hU : t ∈ C.flatMap subs := List.mem_flatMap.mpr ⟨φ, hφ, give_subs S φ t htφ⟩
      have hlt := countP_lt (U := C.flatMap subs) (p := fun t => !S.contains t)
        (q := fun t' => !(S ++ round C S).contains t')
        (fun x _ hx => by
          simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at hx ⊢
          exact hx.1)
        hU hnS (by simp [ht])
      obtain ⟨hcl, hsub⟩ := sat_closed C n (S ++ round C S) (by omega)
      exact ⟨hcl, fun x hx => hsub (List.mem_append_left _ hx)⟩

theorem self_mem_give (S : List SmtTerm) (φ : SmtTerm) : φ ∈ give S φ := by
  cases φ <;> simp [give]

theorem seeds_self (b : SmtTerm) : b ∈ seeds b := by
  cases b <;> simp [seeds]

mutual
theorem derives_mem {C R : List SmtTerm} (hR : Closed C R) (htrue : SmtTerm.Boolean true ∈ R) :
    ∀ {b c : SmtTerm}, Derives C b c → (∀ s ∈ seeds b, s ∈ R) → c ∈ R
  | _, _, .tru, _ => htrue
  | _, _, .refl, hs => hs _ (seeds_self _)
  | _, _, .andL h, hs => derives_mem hR htrue h fun s h' => hs s (by simp [seeds, h'])
  | _, _, .andR h, hs => derives_mem hR htrue h fun s h' => hs s (by simp [seeds, h'])
  | _, _, .clause hφ hy, hs => hR _ hφ _ (yields_mem hR htrue hy hs)

theorem yields_mem {C R : List SmtTerm} (hR : Closed C R) (htrue : SmtTerm.Boolean true ∈ R) :
    ∀ {b φ c : SmtTerm}, Yields C b φ c → (∀ s ∈ seeds b, s ∈ R) → c ∈ give R φ
  | _, _, _, .self, _ => self_mem_give _ _
  | _, _, _, .andL h, hs => by simp [give, yields_mem hR htrue h hs]
  | _, _, _, .andR h, hs => by simp [give, yields_mem hR htrue h hs]
  | _, _, _, .imp h hk, hs => by
    simp [give, derives_mem hR htrue hk hs, yields_mem hR htrue h hs]
  | _, _, _, .ite h hk, hs => by
    simp [give, derives_mem hR htrue hk hs, yields_mem hR htrue h hs]
  | _, _, _, .eqL h hk, hs => by
    simp [give, derives_mem hR htrue hk hs, yields_mem hR htrue h hs]
  | _, _, _, .eqR h hk, hs => by
    simp [give, derives_mem hR htrue hk hs, yields_mem hR htrue h hs]
  | _, _, _, .orL h, hs => by simp [give, isFalseP, yields_mem hR htrue h hs]
  | _, _, _, .orR h, hs => by simp [give, isFalseP, yields_mem hR htrue h hs]
end

mutual
theorem derivesG_mem {C R : List SmtTerm} (hR : Closed C R) (htrue : SmtTerm.Boolean true ∈ R) :
    ∀ {b c : SmtTerm}, DerivesG C b c → (∀ s ∈ seeds b, s ∈ R) → c ∈ R
  | _, _, .tru, _ => htrue
  | _, _, .refl, hs => hs _ (seeds_self _)
  | _, _, .andL h, hs => derivesG_mem hR htrue h fun s h' => hs s (by simp [seeds, h'])
  | _, _, .andR h, hs => derivesG_mem hR htrue h fun s h' => hs s (by simp [seeds, h'])
  | _, _, .clause hφ hy, hs => hR _ hφ _ (yieldsG_mem hR htrue hy hs)

theorem yieldsG_mem {C R : List SmtTerm} (hR : Closed C R) (htrue : SmtTerm.Boolean true ∈ R) :
    ∀ {b φ c : SmtTerm}, YieldsG C b φ c → (∀ s ∈ seeds b, s ∈ R) → c ∈ give R φ
  | _, _, _, .self, _ => self_mem_give _ _
  | _, _, _, .andL h, hs => by simp [give, yieldsG_mem hR htrue h hs]
  | _, _, _, .andR h, hs => by simp [give, yieldsG_mem hR htrue h hs]
  | _, _, _, .imp h hk, hs => by
    simp [give, derivesG_mem hR htrue hk hs, yieldsG_mem hR htrue h hs]
  | _, _, _, .ite h hk, hs => by
    simp [give, derivesG_mem hR htrue hk hs, yieldsG_mem hR htrue h hs]
  | _, _, _, .eqL h hk, hs => by
    simp [give, derivesG_mem hR htrue hk hs, yieldsG_mem hR htrue h hs]
  | _, _, _, .eqR h hk, hs => by
    simp [give, derivesG_mem hR htrue hk hs, yieldsG_mem hR htrue h hs]
  | _, _, _, .orL h, hs => by simp [give, isFalseP, yieldsG_mem hR htrue h hs]
  | _, _, _, .orR h, hs => by simp [give, isFalseP, yieldsG_mem hR htrue h hs]
  | _, _, _, .orNotL h hk, hs => by
    have hF := isFalseP_of_not_mem (derivesG_mem hR htrue hk hs)
    simp [give, hF, yieldsG_mem hR htrue h hs]
  | _, _, _, .orNotR h hk, hs => by
    have hF := isFalseP_of_not_mem (derivesG_mem hR htrue hk hs)
    simp [give, hF, yieldsG_mem hR htrue h hs]
  | _, _, _, .orNegL h hk, hs => by
    have hF := isFalseP_not_of_mem (derivesG_mem hR htrue hk hs)
    simp [give, hF, yieldsG_mem hR htrue h hs]
  | _, _, _, .orNegR h hk, hs => by
    have hF := isFalseP_not_of_mem (derivesG_mem hR htrue hk hs)
    simp [give, hF, yieldsG_mem hR htrue h hs]
end

/-- `saturate C b` has every term that a chain of `C` makes true where `b` is, however long. -/
theorem saturate_complete {C : List SmtTerm} {b c : SmtTerm} (h : Derives C b c) :
    c ∈ saturate C b := by
  obtain ⟨hcl, hsub⟩ := sat_closed C (C.flatMap subs).length (.Boolean true :: seeds b)
    (List.countP_le_length)
  exact derives_mem hcl (hsub (List.mem_cons_self)) h
    fun s hs => hsub (List.mem_cons_of_mem _ hs)

/-- `saturate C b` has every term that an extended chain (`DerivesG`, peeling arbitrary refuted
non-`false` guards in disjunctions) makes true where `b` is. -/
theorem saturate_completeG {C : List SmtTerm} {b c : SmtTerm} (h : DerivesG C b c) :
    c ∈ saturate C b := by
  obtain ⟨hcl, hsub⟩ := sat_closed C (C.flatMap subs).length (.Boolean true :: seeds b)
    (List.countP_le_length)
  exact derivesG_mem hcl (hsub (List.mem_cons_self)) h
    fun s hs => hsub (List.mem_cons_of_mem _ hs)

/-! ## Facts -/

/-- The fact `(=> b φ)` holds in the models of `C`: `φ`, or `c` when `φ` is `(= c true)`, is among
the terms that the chains of `C` make true where `b` is (`saturate`), or `φ` is an equality of a
Boolean term with itself, as the failures of two applications of the same function to the same
arguments are once their definitions are in place (`hornSubst`). -/
def hornFact (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      let R := saturate C b
      (R.contains φ || match φ with
        | .eq c (.Boolean true) => R.contains c
        | .eq x y => decide (x = y) && decide (__smtx_typeof x = .Bool)
        | _ => false)
  | _ => false

/-! ## The compiled check

A fact that nothing else covers is asked of all the clauses. `hornFactM`, which `hornFact` is
    compiled to,
keeps the terms that the chains make true in a table. -/

/-- A table of terms. -/
abbrev TermSet := @Std.HashSet SmtTerm smtBEq _

/-- `give`, where `p` says which terms hold. -/
def giveP (p : SmtTerm → Bool) : SmtTerm → List SmtTerm
  | φ@(.and x y) => φ :: (giveP p x ++ giveP p y)
  | φ@(.imp k ψ) => φ :: (if p k then giveP p ψ else [])
  | φ@(.ite k ψ _) => φ :: (if p k then giveP p ψ else [])
  | φ@(.eq q ψ) => φ :: ((if p q then giveP p ψ else []) ++ (if p ψ then giveP p q else []))
  | φ@(.or x y) => φ :: ((if isFalseP p y then giveP p x else []) ++
      (if isFalseP p x then giveP p y else []))
  | φ => [φ]

theorem giveP_eq (S : List SmtTerm) (φ : SmtTerm) : giveP S.contains φ = give S φ := by
  fun_induction give S φ <;> simp only [giveP, *]

/-- The number of the terms `subs`. -/
def subsN : SmtTerm → Nat
  | .and x y => subsN x + subsN y + 1
  | .imp _ ψ => subsN ψ + 1
  | .ite _ ψ _ => subsN ψ + 1
  | .eq p ψ => subsN ψ + subsN p + 1
  | .or x y => subsN x + subsN y + 1
  | _ => 1

theorem subsN_eq (φ : SmtTerm) : subsN φ = (subs φ).length := by
  fun_induction subs φ <;> simp only [subsN, List.length_cons, List.length_append, List.length_nil, *]

/-- `sat`, with the terms that hold in a table. -/
def satM (C : List SmtTerm) : Nat → TermSet → TermSet
  | 0, s => s
  | n + 1, s =>
    let N := (C.flatMap (giveP s.contains)).filter fun t => !s.contains t
    if N.isEmpty then s else satM C n (N.foldl (fun s t => s.insert t) s)

theorem contains_foldl (x : SmtTerm) : ∀ (N : List SmtTerm) (s : TermSet),
    (N.foldl (fun s t => s.insert t) s).contains x = (s.contains x || N.contains x)
  | [], s => by simp
  | t :: N, s => by
    rw [List.foldl_cons, contains_foldl x N, @Std.HashSet.contains_insert _ smtBEq _ _
      (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
      (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful), List.contains_cons]
    have : (@BEq.beq _ smtBEq t x) = (@BEq.beq _ instBEqOfDecidableEq x t) :=
      Bool.eq_iff_iff.mpr ((smtBEq_iff t x).trans (eq_comm.trans (decide_eq_true_iff (p := x =
          t)).symm))
    rw [this]
    ac_rfl

theorem satM_eq (C : List SmtTerm) : ∀ (n : Nat) (s : TermSet) (S : List SmtTerm),
    s.contains = S.contains → (satM C n s).contains = (sat C n S).contains
  | 0, _, _, h => h
  | n + 1, s, S, h => by
    have hN : ((C.flatMap (giveP s.contains)).filter fun t => !s.contains t) = round C S := by
      rw [h, round, show giveP S.contains = give S from funext (giveP_eq S)]
    simp only [satM, sat, hN]
    by_cases hE : (round C S).isEmpty = true
    · rw [ite_eq_left hE, ite_eq_left hE]
      exact h
    · rw [ite_eq_right hE, ite_eq_right hE]
      refine satM_eq C n _ _ (funext fun x => ?_)
      rw [contains_foldl, h, List.contains_append]

/-- The table of `saturate`. -/
def saturateM (C : List SmtTerm) (b : SmtTerm) : TermSet :=
  satM C (C.foldl (fun n φ => n + subsN φ) 0) ((SmtTerm.Boolean true :: seeds b).foldl (fun s t =>
      s.insert t) ∅)

theorem saturateM_eq (C : List SmtTerm) (b : SmtTerm) :
    (saturateM C b).contains = (saturate C b).contains := by
  have hn : ∀ (C : List SmtTerm) (n : Nat),
      C.foldl (fun n φ => n + subsN φ) n = n + (C.flatMap subs).length := by
    intro C
    induction C with
    | nil => simp
    | cons φ C ih => intro n; rw [List.foldl_cons, ih, subsN_eq, List.flatMap_cons,
        List.length_append]; omega
  rw [saturateM, saturate, hn, Nat.zero_add]
  refine satM_eq C _ _ _ (funext fun x => ?_)
  rw [contains_foldl]
  simp

/-- `hornFact`, with `saturateM`. -/
def hornFactM (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      let R := saturateM C b
      (R.contains φ || match φ with
        | .eq c (.Boolean true) => R.contains c
        | .eq x y => decide (x = y) && decide (__smtx_typeof x = .Bool)
        | _ => false)
  | _ => false

@[csimp] theorem hornFact_eqM : @hornFact = @hornFactM := by
  funext C t
  unfold hornFact hornFactM
  simp only [saturateM_eq]

theorem eval_eq_true_of {M : SmtModel} {c : SmtTerm} (h : __smtx_model_eval M c = .Boolean true) :
    __smtx_model_eval M (.eq c (.Boolean true)) = .Boolean true := by
  simp [__smtx_model_eval, h, __smtx_model_eval_eq, native_veq]

theorem hornFact_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {t : SmtTerm}
    (h : hornFact C t = true) : __smtx_model_eval M t = .Boolean true := by
  cases t with
  | imp b φ =>
    simp only [hornFact, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hb, hφ⟩, h⟩ := h
    obtain ⟨vb, hvb⟩ := eval_bool hty hwf hb
    cases vb with
    | false =>
      obtain ⟨vφ, hvφ⟩ := eval_bool hty hwf hφ
      simp only [__smtx_model_eval, hvb, hvφ, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      cases vφ <;> rfl
    | true =>
      have hR := saturate_sound hC hvb
      have hgoal : __smtx_model_eval M φ = .Boolean true := by
        rcases h with h | h
        · exact hR φ (by simpa using h)
        · split at h
          · next c => exact eval_eq_true_of (hR c (by simpa using h))
          · next x y _ =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨rfl, hx⟩ := h
            obtain ⟨vx, hvx⟩ := eval_bool hty hwf hx
            simp [__smtx_model_eval, hvx, __smtx_model_eval_eq, native_veq]
          · cases h
      simp only [__smtx_model_eval, hvb, hgoal, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      rfl
  | _ => simp [hornFact] at h

/-- `hornFact` accepts the fact `(=> b (= c true))` of every chain of `C` from `b` to `c`. -/
theorem hornFact_complete {C : List SmtTerm} {b c : SmtTerm} (h : Derives C b c)
    (hb : __smtx_typeof b = .Bool) (hc : __smtx_typeof (.eq c (.Boolean true)) = .Bool) :
    hornFact C (.imp b (.eq c (.Boolean true))) = true := by
  have hm := saturate_complete h
  simp [hornFact, hb, hc, hm]

/-- `hornFact` accepts the equality of any Boolean term with itself. -/
theorem hornFact_refl {C : List SmtTerm} {b x : SmtTerm} (hb : __smtx_typeof b = .Bool)
    (hx : __smtx_typeof x = .Bool) (hxx : __smtx_typeof (.eq x x) = .Bool) :
    hornFact C (.imp b (.eq x x)) = true := by
  have ht : SmtTerm.Boolean true ∈ saturate C b := saturate_complete .tru
  simp only [hornFact, hb, hxx, decide_true, Bool.true_and, Bool.or_eq_true]
  right
  split
  · next c hc =>
    simp only [SmtTerm.eq.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simpa using ht
  · next x' y' _ heq =>
    simp only [SmtTerm.eq.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp [hx]
  · next hn => exact absurd rfl (hn x x)

/-- `hornFact` accepts `(=> b φ)` for every extended chain `DerivesG C b φ` (including peeling
arbitrary non-`false` guards refuted by `isFalseP`). -/
theorem hornFact_of_derivesG {C : List SmtTerm} {b φ : SmtTerm} (h : DerivesG C b φ)
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool) :
    hornFact C (.imp b φ) = true := by
  have hm := saturate_completeG h
  simp [hornFact, hb, hφ, hm]

/-- `hornFact` accepts `(=> b (= c true))` for every extended chain `DerivesG C b c`. -/
theorem hornFact_completeG {C : List SmtTerm} {b c : SmtTerm} (h : DerivesG C b c)
    (hb : __smtx_typeof b = .Bool) (hc : __smtx_typeof (.eq c (.Boolean true)) = .Bool) :
    hornFact C (.imp b (.eq c (.Boolean true))) = true := by
  have hm := saturate_completeG h
  simp [hornFact, hb, hc, hm]

end Inox.Rules.Coverage
