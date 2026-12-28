/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamBodies
public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance theorems for lambda-body, `OpLams`, and `Exact` simplification steps

Converse acceptance theorems showing that the checks in `Inox.LamBodies`, `Inox.Steps.OpLams`,
and `Inox.Steps.Exact` accept the intended simplification steps:

- `LamBodies`: `ffragF` membership helpers (`Lambda`, `FunctionInvocation` in `ffragFns`, `Let`,
  `IfExpr`, `Assume`, arithmetic), `bodyStep` / `bodyRw` / `bodyRwF` acceptance (via both
  `Exact.exactCheck` and `ruleCheck`/`stepCheck` + `revCheck`), `stepL` / `stepLF` acceptance for
  `lamEq` and propositional traversal (`PropNot`, `PropAnd`, `PropOr`, `PropImplies`, `PropEquals`,
  `PropIf`, left/right `ExtEquals` lambda bodies), `lamEq` / `ibResD` helpers, and `stepXL`
  dispatch.
- `OpLams`: `inOrder` constructors, `opStep_of_refines`, `opCheck_accepts`, and
  `stepO_accepts_root`.
- `Exact`: `exactCheck` acceptance for `letInline`, `tester`, `trueAssume`, `litIte`, `assumeAnd`,
  and `boolEquiv`, plus end-to-end `bodyRw` / `bodyRwF` theorems combining them inside lambda
  bodies.
-/

namespace Inox.Steps.AcceptsLam

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Closures
open Inox.LamBodies Inox.Steps.OpLams Inox.Steps.Exact Inox.Steps.Accepts
open Inox.Joined (capsOf refinedBy opsIn betaB)

/-! ## `ffragF` helpers -/

theorem ffragF_mono {cs : List Constructor} {ss : List ADTSort} {B B' : List Id}
    (hsub : ∀ f ∈ B, f ∈ B') :
    ∀ (n : Nat) (e : Expr), ffragF cs ss B n e = true → ffragF cs ss B' n e = true
  | 0, _, h => by simp [ffragF] at h
  | n + 1, e, h => by
    simp only [ffragF] at h ⊢
    split at h
    all_goals first
      | exact h
      | exact ffragF_mono hsub n _ h
      | (simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
         first
         | exact ⟨ffragF_mono hsub n _ h.1, ffragF_mono hsub n _ h.2⟩
         | exact ⟨⟨ffragF_mono hsub n _ h.1.1, ffragF_mono hsub n _ h.1.2⟩,
             ffragF_mono hsub n _ h.2⟩
         | exact fun a ha => ffragF_mono hsub n a (h a ha)
         | exact ⟨h.1, fun a ha => ffragF_mono hsub n a (h.2 a ha)⟩
         | exact ⟨List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp h.1)),
             fun a ha => ffragF_mono hsub n a (h.2 a ha)⟩)

theorem ffragF_of_ffrag {cs : List Constructor} {ss : List ADTSort} {B : List Id}
    {n : Nat} {e : Expr} (h : ffrag cs ss n e = true) : ffragF cs ss B n e = true :=
  ffragF_mono (fun _ hm => False.elim (List.not_mem_nil hm)) n e h

theorem ffragF_depth_mono {cs : List Constructor} {ss : List ADTSort} {B : List Id} :
    ∀ {n m : Nat} {e : Expr}, n ≤ m → ffragF cs ss B n e = true → ffragF cs ss B m e = true
  | 0, _, _, _, h => by simp [ffragF] at h
  | _ + 1, 0, _, hle, _ => by omega
  | n + 1, m + 1, e, hle, h => by
    have ih : ∀ a, ffragF cs ss B n a = true → ffragF cs ss B m a = true :=
      fun a ha => ffragF_depth_mono (Nat.le_of_succ_le_succ hle) ha
    simp only [ffragF] at h ⊢
    split at h
    all_goals first
      | exact h
      | exact ih _ h
      | (simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
         first
         | exact ⟨ih _ h.1, ih _ h.2⟩
         | exact ⟨⟨ih _ h.1.1, ih _ h.1.2⟩, ih _ h.2⟩
         | exact fun a ha => ih a (h a ha)
         | exact ⟨h.1, fun a ha => ih a (h.2 a ha)⟩)

theorem ffragF_lambda (cs : List Constructor) (ss : List ADTSort) (B : List Id) (n : Nat)
    (ps : List Param) (b : Expr) : ffragF cs ss B (n + 1) (.Lambda ps b) = true := rfl

theorem ffragF_call {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {f : Id} {tps : List Ty} {es : List Expr} (hf : f ∈ B)
    (hes : ∀ e ∈ es, ffragF cs ss B n e = true) :
    ffragF cs ss B (n + 1) (.FunctionInvocation f tps es) = true := by
  simpa [ffragF, hf] using hes

theorem ffragF_let {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {x : Id} {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Let x a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_if {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {c a b : Expr} (hc : ffragF cs ss B n c = true) (ha : ffragF cs ss B n a = true)
    (hb : ffragF cs ss B n b = true) : ffragF cs ss B (n + 1) (.IfExpr c a b) = true := by
  simp [ffragF, hc, ha, hb]

theorem ffragF_assume {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {p a : Expr} (hp : ffragF cs ss B n p = true) (ha : ffragF cs ss B n a = true) :
    ffragF cs ss B (n + 1) (.Assume p a) = true := by
  simp [ffragF, hp, ha]

theorem ffragF_div {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Division a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_rem {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Remainder a b) = true := by
  simp [ffragF, ha, hb]

theorem ffragF_mod {cs : List Constructor} {ss : List ADTSort} {B : List Id} {n : Nat}
    {a b : Expr} (ha : ffragF cs ss B n a = true) (hb : ffragF cs ss B n b = true) :
    ffragF cs ss B (n + 1) (.Modulo a b) = true := by
  simp [ffragF, ha, hb]

/-! ## `ibResD` and `lamEq` acceptance -/

theorem ibResD_var {n : Nat} {xs : List Id} {x : Id} (hx : x ∈ xs) :
    ibResD (n + 1) xs (.Variable x) = true := by
  simp [ibResD, hx]

theorem ibResD_if {n : Nat} {xs : List Id} {c a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.IfExpr c a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_assume {n : Nat} {xs : List Id} {p a : Expr} (ha : ibResD n xs a = true) :
    ibResD (n + 1) xs (.Assume p a) = true := by
  simp [ibResD, ha]

theorem ibResD_let {n : Nat} {xs : List Id} {x : Id} {v b : Expr}
    (hv : ibResD n xs v = true) (hb : ibResD n (x :: xs) b = true) :
    ibResD (n + 1) xs (.Let x v b) = true := by
  simp [ibResD, hv, hb]

theorem ibResD_plus {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Plus a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_minus {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Minus a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_times {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Times a b) = true := by
  simp [ibResD, ha, hb]

theorem ibResD_div {n : Nat} {xs : List Id} {a b : Expr}
    (ha : ibResD n xs a = true) (hb : ibResD n xs b = true) :
    ibResD (n + 1) xs (.Division a b) = true := by
  simp [ibResD, ha, hb]

theorem lamEq_of {ps ps' : List Param} {b b' : Expr}
    (hR : Inox.Steps.RenameLam.lamRenS [] ps b ps' b' = true)
    (hT : ∀ T ∈ param_types ps, ibT T = true)
    (hb : ibResD 100 (param_ids ps) b = true) :
    lamEq ps b ps' b' = true := by
  simp [lamEq, hR, List.all_eq_true.mpr hT, ibRes, hb]

/-! ## `bodyStep`, `bodyRw`, `bodyRwF`, `stepL`, `stepLF`, and `stepXL` acceptance -/

theorem bodyStep_of_exact {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {Fs : List Fact} {t : Expr} (h : exactCheck cs Fs t s.result = true) :
    bodyStep cs ss s Fs t = some s.result := by
  simp [bodyStep, h]

theorem bodyStep_of_rev {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {Fs : List Fact} {t : Expr}
    (h : ruleCheck cs ss s.rule Fs t s.result = true ∨
      Inox.Steps.stepCheck s.rule Fs t s.result = true)
    (hrev : revCheck cs ss s.rule Fs t s.result = true) :
    bodyStep cs ss s Fs t = some s.result := by
  unfold bodyStep
  split
  · rfl
  · rcases h with h | h <;> simp [h, hrev]

/-- Conditions ensuring `b` and `b'` are well-scoped and closed over their captured variables. -/
def BodyScoped (ps : List Param) (b b' : Expr) : Prop :=
  Inox.Scoped.inScope (param_ids ps ++ capsOf ps b) b = true ∧
  Inox.Scoped.inScope (param_ids ps ++ capsOf ps b') b' = true ∧
  (∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true) ∧
  (∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true)

theorem bodyRw_root {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hs : bodyStep cs ss s (lamFacts cs ss ps b Fs) b = some s.result)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result := by
  obtain ⟨hsc, hsc', ho, ho'⟩ := hS
  simp [bodyRw, rewriteAt, hs, hf, hf', hsc, hsc', List.all_eq_true.mpr ho,
    List.all_eq_true.mpr ho']

theorem bodyRwF_root {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hs : bodyStep cs ss s (lamFacts cs ss ps b Fs) b = some s.result)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result := by
  obtain ⟨hsc, hsc', ho, ho'⟩ := hS
  simp [bodyRwF, rewriteAt, hs, hf, hf', hsc, hsc', List.all_eq_true.mpr ho,
    List.all_eq_true.mpr ho']

theorem bodyRw_exact {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (he : exactCheck cs (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result :=
  bodyRw_root (bodyStep_of_exact he) hf hf' hS

theorem bodyRwF_exact {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (he : exactCheck cs (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result :=
  bodyRwF_root (bodyStep_of_exact he) hf hf' hS

theorem bodyRw_rev {cs : List Constructor} {ss : List ADTSort} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hr : ruleCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true ∨
      Inox.Steps.stepCheck s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hrev : revCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffrag cs ss 1000 b = true) (hf' : ffrag cs ss 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRw cs ss s ps Fs [] b = some s.result :=
  bodyRw_root (bodyStep_of_rev hr hrev) hf hf' hS

theorem bodyRwF_rev {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {s : Step}
    {ps : List Param} {Fs : List Fact} {b : Expr}
    (hr : ruleCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true ∨
      Inox.Steps.stepCheck s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hrev : revCheck cs ss s.rule (lamFacts cs ss ps b Fs) b s.result = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 b = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 s.result = true)
    (hS : BodyScoped ps b s.result) :
    bodyRwF cs ss fns s ps Fs [] b = some s.result :=
  bodyRwF_root (bodyStep_of_rev hr hrev) hf hf' hS

theorem stepL_lamEq (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {ps ps' : List Param} {b b' : Expr} (h : lamEq ps b ps' b' = true) :
    stepL cs ss true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepL, LamBodies.isTrue, h]

theorem stepLF_lamEq (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef)
    (Fs : List Fact) {ps ps' : List Param} {b b' : Expr} (h : lamEq ps b ps' b' = true) :
    stepLF cs ss fns true ⟨"evaluate", [], .BooleanLiteral true⟩ Fs []
      (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) = some (.BooleanLiteral true) := by
  simp [stepLF, LamBodies.isTrue, h]

theorem stepL_body_left {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {s : Step}
    {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRw cs ss s ps Fs p b = some b') :
    stepL cs ss fe s Fs (1 :: 2 :: p) (.ExtEquals (.Lambda ps b) c) =
      some (.ExtEquals (.Lambda ps b') c) := by
  simp [stepL, h]

theorem stepL_body_right {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {s : Step}
    {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRw cs ss s ps Fs p b = some b') :
    stepL cs ss fe s Fs (2 :: 2 :: p) (.ExtEquals c (.Lambda ps b)) =
      some (.ExtEquals c (.Lambda ps b')) := by
  simp [stepL, h]

theorem stepLF_body_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRwF cs ss fns s ps Fs p b = some b') :
    stepLF cs ss fns fe s Fs (1 :: 2 :: p) (.ExtEquals (.Lambda ps b) c) =
      some (.ExtEquals (.Lambda ps b') c) := by
  simp [stepLF, h]

theorem stepLF_body_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {ps : List Param} {b b' c : Expr}
    (h : bodyRwF cs ss fns s ps Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: 2 :: p) (.ExtEquals c (.Lambda ps b)) =
      some (.ExtEquals c (.Lambda ps b')) := by
  simp [stepLF, h]

theorem stepLF_prop_not {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropNot a) = some (.PropNot a') := by
  simp [stepLF, h]

theorem stepLF_prop_implies_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropImplies a b) = some (.PropImplies a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_implies_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropImplies a b) = some (.PropImplies a b') := by
  simp [stepLF, h]

theorem stepLF_prop_equals_left {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropEquals a b) = some (.PropEquals a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_equals_right {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropEquals a b) = some (.PropEquals a b') := by
  simp [stepLF, h]

theorem stepLF_prop_if_cond {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c c' a b : Expr}
    (h : stepLF cs ss fns fe s Fs p c = some c') :
    stepLF cs ss fns fe s Fs (1 :: p) (.PropIf c a b) = some (.PropIf c' a b) := by
  simp [stepLF, h]

theorem stepLF_prop_if_then {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c a a' b : Expr}
    (h : stepLF cs ss fns fe s Fs p a = some a') :
    stepLF cs ss fns fe s Fs (2 :: p) (.PropIf c a b) = some (.PropIf c a' b) := by
  simp [stepLF, h]

theorem stepLF_prop_if_else {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {s : Step} {Fs : List Fact} {p : List Nat} {c a b b' : Expr}
    (h : stepLF cs ss fns fe s Fs p b = some b') :
    stepLF cs ss fns fe s Fs (3 :: p) (.PropIf c a b) = some (.PropIf c a b') := by
  simp [stepLF, h]

theorem stepXL_of_stepLF {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {e e' : Expr} {s0 : Step}
    (hX : stepX cs ss fns fe Fs e s0 = none)
    (hL : stepLF cs ss fns fe s0 Fs s0.pos e = some e') :
    stepXL cs ss fns fe Fs e s0 = some e' := by
  simp [stepXL, hX, hL]

theorem stepXL_of_stepO {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {e e' : Expr} {s0 : Step}
    (hX : stepX cs ss fns fe Fs e s0 = none)
    (hL : stepLF cs ss fns fe s0 Fs s0.pos e = none)
    (hC : Inox.PropContext.stepC cs ss fns fe Fs e s0 = none)
    (hO : stepO cs ss fe s0 s0.pos e = some e') :
    stepXL cs ss fns fe Fs e s0 = some e' := by
  simp [stepXL, hX, hL, hC, hO]

/-! ## `OpLams` converse acceptance -/

theorem inOrder_nil (cs : List Constructor) (nc : Id → Bool) (B ids : List Id) :
    inOrder cs nc B ids [] = true := rfl

theorem inOrder_cons_param {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (hp : isParam ids z.2 = true) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  simp [inOrder, hp, hzs]

theorem inOrder_cons_noStuck {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (hns : noStuck [] cs nc B 100 z.1 = true) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  simp [inOrder, hns, hzs]

theorem inOrder_cons_tail {cs : List Constructor} {nc : Id → Bool} {B ids : List Id}
    {z : Expr × Expr} {zs : List (Expr × Expr)}
    (ht : ∀ w ∈ zs, isParam ids w.2 = false) (hzs : inOrder cs nc B ids zs = true) :
    inOrder cs nc B ids (z :: zs) = true := by
  have hall : zs.all (fun w => !isParam ids w.2) = true :=
    List.all_eq_true.mpr fun w hw => by rw [ht w hw]; rfl
  simp [inOrder, hall, hzs]

theorem opStep_of_refines {cs : List Constructor} {nc : Id → Bool} {B : List Id} {u u' : Expr}
    (hb : betaB u u' = true) (hs : stuckB cs nc B u u' = true) :
    opStep cs nc [.refines u u'] B u = some u' := by
  simp [opStep, refinedBy, exprEq_self, hb, hs]

theorem opCheck_accepts {cs : List Constructor} {ss : List ADTSort} {fe : Bool}
    {ps : List Param} {b b' u u' : Expr} {p : List Nat}
    (hne : noEq ss = true) (hmem : (p, u') ∈ opsIn 1000 b')
    (hlk : (opsIn 1000 b).lookup p = some u) (hb : betaB u u' = true)
    (hat : opAt cs (noInvCtor cs ss) fe u u' (param_ids ps) p b = some b') :
    opCheck cs ss fe (.Forall ps b) (.Forall ps b') = true := by
  simp only [opCheck, hne, Bool.true_and, List.any_eq_true]
  exact ⟨(p, u'), hmem, by simp [hlk, hb, hat, exprEq_self]⟩

theorem stepO_accepts_root {cs : List Constructor} {ss : List ADTSort} {fe : Bool} {t t' : Expr}
    (h : opCheck cs ss fe t t' = true) :
    stepO cs ss fe ⟨"operation", [], t'⟩ [] t = some t' := by
  simp [stepO, rewriteT, rewriteH, h]

/-! ## `Exact` converse acceptance -/

theorem exactCheck_letInline {cs : List Constructor} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs Fs 1000 v).isSome = true) (hs : subst x v 1000 b = some b') :
    exactCheck cs Fs (.Let x v b) b' = true := by
  simp [exactCheck, letInline, hk, hs, exprEq_self]

theorem exactCheck_tester {cs : List Constructor} {Fs : List Fact} {a : Expr} {c : Id} {b : Bool}
    (h : tester cs Fs (.IsConstructor a c) (.BooleanLiteral b) = true) :
    exactCheck cs Fs (.IsConstructor a c) (.BooleanLiteral b) = true := by
  simp [exactCheck, h]

theorem exactCheck_trueAssume (cs : List Constructor) (Fs : List Fact) (b : Expr) :
    exactCheck cs Fs (.Assume (.BooleanLiteral true) b) b = true := by
  simp [exactCheck, Inox.Steps.Logic.trueAssume, exprEq_self]

theorem exactCheck_litIte_true (cs : List Constructor) (Fs : List Fact) (a b : Expr) :
    exactCheck cs Fs (.IfExpr (.BooleanLiteral true) a b) a = true := by
  simp [exactCheck, Inox.Steps.Logic.litIte, exprEq_self]

theorem exactCheck_litIte_false (cs : List Constructor) (Fs : List Fact) (a b : Expr) :
    exactCheck cs Fs (.IfExpr (.BooleanLiteral false) a b) b = true := by
  simp [exactCheck, Inox.Steps.Logic.litIte, exprEq_self]

theorem conjuncts_not_and {n : Nat} {e : Expr} (h : ∀ es, e ≠ .And es) :
    conjuncts n e = [e] := by
  cases n with
  | zero => rfl
  | succ n => cases e <;> first | rfl | exact absurd rfl (h _)

theorem exactCheck_assumeAnd (cs : List Constructor) (Fs : List Fact) {p q : Expr} (b : Expr)
    (hp : ∀ es, p ≠ .And es) (hq : ∀ es, q ≠ .And es) :
    exactCheck cs Fs (.Assume p (.Assume q b)) (.Assume (.And [p, q]) b) = true := by
  have haz : ∀ es : List Expr, (es.zip es).all (fun (x, y) => exprEq 1000 x y) = true := by
    intro es
    induction es with
    | nil => rfl
    | cons x xs ih => simp [exprEq_self, ih]
  have h1 : assumed (.Assume p (.Assume q b)) = (p :: q :: (assumed b).1, (assumed b).2) := by
    simp [assumed, conjuncts_not_and hp, conjuncts_not_and hq]
  have h2 : assumed (.Assume (.And [p, q]) b) = (p :: q :: (assumed b).1, (assumed b).2) := by
    simp [assumed, conjuncts, conjuncts_not_and hp, conjuncts_not_and hq]
  simp only [exactCheck, assumeAnd, h1, h2, exprEq_self, beq_self_eq_true, haz, Bool.and_self,
    Bool.true_or, Bool.or_true]

theorem exactCheck_boolEquiv {cs : List Constructor} {Fs : List Fact} {t t' : Expr}
    (ht : boolVal cs Fs 1000 t = true) (ht' : boolVal cs Fs 1000 t' = true)
    (he : equivCheck (Fs.filterMap Fact.expr?) (.Not (.Not t)) (.Not (.Not t')) = true) :
    exactCheck cs Fs t t' = true := by
  simp [exactCheck, boolEquiv, ht, ht', he]

/-! ## Combining `Exact` inside lambda bodies -/

theorem bodyRw_letInline {cs : List Constructor} {ss : List ADTSort} {pos : List Nat}
    {ps : List Param} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs (lamFacts cs ss ps (.Let x v b) Fs) 1000 v).isSome = true)
    (hs : subst x v 1000 b = some b')
    (hf : ffrag cs ss 1000 (.Let x v b) = true) (hf' : ffrag cs ss 1000 b' = true)
    (hS : BodyScoped ps (.Let x v b) b') :
    bodyRw cs ss ⟨"logic", pos, b'⟩ ps Fs [] (.Let x v b) = some b' :=
  bodyRw_exact (exactCheck_letInline hk hs) hf hf' hS

theorem bodyRwF_letInline {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {x : Id} {v b b' : Expr}
    (hk : (kindOf cs (lamFacts cs ss ps (.Let x v b) Fs) 1000 v).isSome = true)
    (hs : subst x v 1000 b = some b')
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 (.Let x v b) = true)
    (hf' : ffragF cs ss (ffragFns fns cs ss) 1000 b' = true)
    (hS : BodyScoped ps (.Let x v b) b') :
    bodyRwF cs ss fns ⟨"logic", pos, b'⟩ ps Fs [] (.Let x v b) = some b' :=
  bodyRwF_exact (exactCheck_letInline hk hs) hf hf' hS

theorem bodyRwF_tester {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {a : Expr} {c : Id} {b : Bool}
    (ht : tester cs (lamFacts cs ss ps (.IsConstructor a c) Fs) (.IsConstructor a c)
      (.BooleanLiteral b) = true)
    (hf : ffragF cs ss (ffragFns fns cs ss) 1000 (.IsConstructor a c) = true)
    (hS : BodyScoped ps (.IsConstructor a c) (.BooleanLiteral b)) :
    bodyRwF cs ss fns ⟨"logic", pos, .BooleanLiteral b⟩ ps Fs [] (.IsConstructor a c) =
      some (.BooleanLiteral b) :=
  bodyRwF_exact (exactCheck_tester ht) hf rfl hS

theorem bodyRwF_trueAssume {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {pos : List Nat} {ps : List Param} {Fs : List Fact} {b : Expr}
    (hf : ffragF cs ss (ffragFns fns cs ss) 999 b = true)
    (hS : BodyScoped ps (.Assume (.BooleanLiteral true) b) b) :
    bodyRwF cs ss fns ⟨"logic", pos, b⟩ ps Fs [] (.Assume (.BooleanLiteral true) b) = some b :=
  bodyRwF_exact (exactCheck_trueAssume cs _ b) (ffragF_assume rfl hf)
    (ffragF_depth_mono (by omega) hf) hS

end Inox.Steps.AcceptsLam
