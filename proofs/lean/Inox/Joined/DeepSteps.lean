/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Levels
public import Inox.Steps.Both
import all Inox.FEval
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
# Steps in assumed propositions

A body may assume a proposition, `(passume p b)`, as the precondition of a function with
quantifiers. `Simplified.rewriteAt` takes the steps of an expression by its value, and a
proposition is a value whatever its truth: it goes neither into `p` nor into `b`. The steps are
taken here in both: in `b`, with the facts that `p` gives (`propFs`), and in `p`, where a step has
to keep the truth of the proposition only (`Sim`), through the connectives, the quantifiers and the
expressions of Boolean values (`deep`, `prop`).

Whether an assumption holds is read at levels of the truth of quantifiers and of assumptions
(`FMono.Lv`): two propositions that have the same truth at each level give the assumptions the
same truth at each level, and so do two bodies the quantifiers over them (`steps_ok`). The facts
that hold around an assumption are about a higher level than that of the proposition. The ones that
are used in it are the ones whose truth doesn't depend on the level (`keepIn`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.FMono

/-- `b1` has the value of `b` where the facts hold, and if `part`, its results are those of `b`,
which may take more fuel. -/
def Keeps (As : Asm) (O : Oracle) (P : Program) (part : Bool) (Fs : List Fact) (b b1 : Expr) :
    Prop :=
  Refines (A := As) O P Fs b b1 ∧ (part = true → Inox.Steps.Both As O P Fs b b1)

/-! ## Expressions that need no fuel -/

mutual
/-- Whether the value of the expression depends on its variables only, and neither on the fuel nor
on the truth of quantifiers: it calls and applies no function, and constructs and compares no
values of data types. -/
def flatE : Expr → Bool
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .CharLiteral _ | .BVLiteral _ _ _
  | .FractionLiteral _ _ | .FPLiteral _ _ _ | .StringLiteral _ | .UnitLiteral => true
  | .ADTSelector a _ | .IsConstructor a _ | .Not a | .UMinus a => flatE a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Implies a b => flatE a && flatE b
  | .IfExpr c a b => flatE c && flatE a && flatE b
  | .And es | .Or es => flatL es
  | _ => false

/-- `flatE` of each expression. -/
def flatL : List Expr → Bool
  | [] => true
  | e :: es => flatE e && flatL es
end

section
variable {A B : Asm} {O : Oracle} {P : Program} {n m : Int} {tys : List TypeBinding}
  {v1 v2 : List Binding}

mutual
theorem flatE_eval : ∀ (e : Expr), flatE e = true →
    (∀ z, occurs_free z e = true → lookup_var v1 z = lookup_var v2 z) →
    fevalA A noGraph O P n (.Env tys v1) e = fevalA B noGraph O P m (.Env tys v2) e
  | .Variable x, _, h => by
    simp only [fevalA, env_vars]; exact h x (by simp [occurs_free])
  | .IntegerLiteral _, _, _ | .BooleanLiteral _, _, _ | .CharLiteral _, _, _ | .BVLiteral _ _ _, _, _
  | .FractionLiteral _ _, _, _ | .FPLiteral _ _ _, _, _ | .StringLiteral _, _, _
  | .UnitLiteral, _, _ => by simp only [fevalA]
  | .ADTSelector a _, h, hz | .IsConstructor a _, h, hz | .UMinus a, h, hz | .Not a, h, hz => by
    have ha := flatE_eval a (by simpa only [flatE] using h)
      (fun z ho => hz z (by simpa only [occurs_free] using ho))
    simp only [fevalA, feval_boolA, ha]
  | .Plus a b, h, hz | .Minus a b, h, hz | .Times a b, h, hz | .LessThan a b, h, hz
  | .GreaterThan a b, h, hz | .LessEquals a b, h, hz | .GreaterEquals a b, h, hz
  | .Implies a b, h, hz => by
    simp only [flatE, Bool.and_eq_true] at h
    have ha := flatE_eval a h.1 (fun z ho => hz z (by simp only [occurs_free, ho, Bool.true_or]))
    have hb := flatE_eval b h.2 (fun z ho => hz z (by simp only [occurs_free, ho, Bool.or_true]))
    simp only [fevalA, feval_boolA, ha, hb]
  | .IfExpr c a b, h, hz => by
    simp only [flatE, Bool.and_eq_true] at h
    have hc := flatE_eval c h.1.1 (fun z ho => hz z (by simp only [occurs_free, ho, Bool.true_or]))
    have ha := flatE_eval a h.1.2
      (fun z ho => hz z (by simp only [occurs_free, ho, Bool.true_or, Bool.or_true]))
    have hb := flatE_eval b h.2 (fun z ho => hz z (by simp only [occurs_free, ho, Bool.or_true]))
    simp only [fevalA, feval_boolA, hc, ha, hb]
  | .And es, h, hz => by
    simp only [fevalA]
    exact (flatL_eval es (by simpa only [flatE] using h)
      (fun z ho => hz z (by simpa only [occurs_free] using ho))).1
  | .Or es, h, hz => by
    simp only [fevalA]
    exact (flatL_eval es (by simpa only [flatE] using h)
      (fun z ho => hz z (by simpa only [occurs_free] using ho))).2

theorem flatL_eval : ∀ (es : List Expr), flatL es = true →
    (∀ z, occurs_free_exprs z es = true → lookup_var v1 z = lookup_var v2 z) →
    feval_andA A noGraph O P n (.Env tys v1) es = feval_andA B noGraph O P m (.Env tys v2) es ∧
      feval_orA A noGraph O P n (.Env tys v1) es = feval_orA B noGraph O P m (.Env tys v2) es
  | [], _, _ => by simp only [feval_andA, feval_orA, and_self]
  | e :: es, h, hz => by
    simp only [flatL, Bool.and_eq_true] at h
    have he := flatE_eval e h.1
      (fun z ho => hz z (by simp only [occurs_free_exprs, ho, Bool.true_or]))
    have hs := flatL_eval es h.2
      (fun z ho => hz z (by simp only [occurs_free_exprs, ho, Bool.or_true]))
    simp only [feval_andA, feval_orA, feval_boolA, he, hs.1, hs.2, and_self]
end

end

/-- Whether the expression is a lambda. -/
def isLambdaE : Expr → Bool
  | .Lambda _ _ => true
  | _ => false

/-- Whether the fact remains where the variables `xs` are bound, with any fuel and at the levels
below: it says what a variable that isn't one of them is, or what an expression of these is that
needs no fuel (`flatE`). -/
def keepIn (xs : List Id) : Fact → Bool
  | .noTys | .tyArgs _ | .boolFn _ => true
  | .typed x _ | .prim x | .self x | .arg x _ => !xs.contains x
  | .kinded _ ys => ys.all fun p => !xs.contains p.1
  | .holds e | .outer e => flatE e && xs.all fun x => !occurs_free x e
  | .binds x v => !xs.contains x && (flatE v || isLambdaE v) && xs.all fun x => !occurs_free x v
  | .refines _ _ => false

theorem keepIn_hold {A B : Asm} {O : Oracle} {P : Program} (hO : O.Sound) (hBA : B.Le A)
    {xs : List Id} {f : Fact} (h : keepIn xs f = true) {tys : List TypeBinding}
    {vars E : List Binding} {n : Int} (hE : ∀ y, y ∉ xs → lookup_var E y = lookup_var vars y)
    (hf : f.Holds (A := A) O P n (.Env tys vars)) (m : Int) : f.Holds (A := B) O P m (.Env tys E) := by
  have hx : ∀ {e : Expr}, (xs.all fun x => !occurs_free x e) = true →
      ∀ z, occurs_free z e = true → lookup_var E z = lookup_var vars z := fun ha z hz =>
    hE z fun hm => by have := List.all_eq_true.mp ha z hm; simp [hz] at this
  cases f <;> simp only [keepIn, Bool.false_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true] at h
  case holds e => exact (flatE_eval e h.1 (hx h.2)).trans hf
  case outer e => exact (flatE_eval e h.1 (hx h.2)).trans hf
  case binds x v =>
    obtain ⟨w, hw, hv⟩ := hf
    refine ⟨w, (hE _ h.1.1).trans hw, ?_⟩
    rcases h.1.2 with hl | hl
    · exact (flatE_eval v hl (hx h.2)).trans hv
    · cases v <;> simp only [isLambdaE, Bool.false_eq_true] at hl
      rw [fevalA] at hv ⊢
      rw [← hv, Inox.Local.Agree.capture_eq (hx h.2) tys]
  case prim x => obtain ⟨w, hw, hp⟩ := hf; exact ⟨w, (hE _ h).trans hw, hp⟩
  case typed x T => obtain ⟨w, hw, hp⟩ := hf; exact ⟨w, (hE _ h).trans hw, hp⟩
  case arg x T => obtain ⟨w, hw, hp⟩ := hf; exact ⟨w, (hE _ h).trans hw, hp⟩
  case kinded K ys =>
    obtain ⟨Cd, hk, hp, hc⟩ := hf
    refine ⟨Cd, fun p hm => ?_, hp.le hO hBA, hc⟩
    obtain ⟨w, hw, hh⟩ := hk p hm
    exact ⟨w, (hE _ (by simpa using List.all_eq_true.mp h p hm)).trans hw, hh⟩
  case self x => obtain ⟨w, hw, hp⟩ := hf; exact ⟨w, (hE _ h).trans hw, hp⟩
  case noTys => exact hf
  case tyArgs Θ => exact hf
  case boolFn f =>
    exact fun k tps tenv vs v hv => hf k tps tenv vs v
      ((Inox.FMono.fcall_mono_allA hO hBA (Int.le_refl k) _ _ _ _).ok hv)

/-- The facts among `Fs` that hold at the levels below, with any fuel. -/
def lowFacts (Fs : List Fact) : List Fact := Fs.filter (keepIn [])

/-- The facts in the body of a quantifier over `ps`, where the facts `Fs` hold around it. -/
def underFacts (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (ps : List Param) :
    List Fact :=
  Fs.filter (keepIn (param_ids ps)) ++ parFacts cs ss (Fs.any isNoTys) ps

/-- The facts hold in the environment with any fuel. -/
def FHolds (A : Asm) (O : Oracle) (P : Program) (Fs : List Fact) (env : Env) : Prop :=
  ∀ f ∈ Fs, ∀ m, f.Holds (A := A) O P m env

theorem lowFacts_hold {A B : Asm} {O : Oracle} {P : Program} (hO : O.Sound) (hBA : B.Le A)
    {Fs : List Fact} {n : Int} {env : Env} (h : ∀ f ∈ Fs, f.Holds (A := A) O P n env) :
    FHolds B O P (lowFacts Fs) env := by
  intro f hf m
  obtain ⟨hf, hk⟩ := List.mem_filter.mp hf
  cases env
  exact keepIn_hold hO hBA hk (fun _ _ => rfl) (h f hf) m

theorem underFacts_hold {A B : Asm} {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.Answered)
    (hBA : B.Le A) {Fs : List Fact} {tys : List TypeBinding} {vars bs : List Binding}
    (h : FHolds A O P Fs (.Env tys vars)) {ps : List Param} {vs : List Value}
    (hvs : MayHave O P (.Env tys vars) ps vs) (hb : bind_all (param_ids ps) vs = .Ok bs) :
    FHolds B O P (underFacts (pCs P) (pSs P) Fs ps) (.Env tys (append_env bs vars)) := by
  intro f hf m
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨hf, hk⟩ := List.mem_filter.mp hf
    exact keepIn_hold hO hBA hk (fun y hy => Inox.Bridge.lookup_bind_not vars hb hy) (h f hf m) m
  · have hp : f.Holds O P m (.Env tys (append_env bs vars)) := by
      refine bodyFacts_hold hO hTW (Fs.filter isNoTys) ps m tys vars
        (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) vs bs m ?_ (Int.le_refl m) hvs hb f ?_
      · intro g hg
        obtain ⟨hg, hn⟩ := List.mem_filter.mp hg
        have := h g hg m
        cases g <;> simp only [isNoTys, Bool.false_eq_true] at hn
        exact this
      · refine List.mem_append_right _ ?_
        rwa [List.any_filter, show (Fs.any fun a => isNoTys a && isNoTys a) = Fs.any isNoTys by simp]
    -- the facts of the parameters say nothing of the truth of quantifiers
    have hpf : ∀ {nt : Bool} {ps : List Param} {f : Fact}, f ∈ parFacts (pCs P) (pSs P) nt ps →
        (∃ x T, f = .typed x T) ∨ (∃ x T, f = .arg x T) ∨ ∃ x, f = .prim x := by
      intro nt ps
      induction ps with
      | nil => intro f hf; simp [parFacts] at hf
      | cons p ps ih =>
        intro f hf
        obtain ⟨x, T⟩ := p
        rw [parFacts] at hf
        rcases List.mem_append.mp hf with hf | hf
        · unfold tyFacts at hf
          split at hf
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact .inl ⟨_, _, rfl⟩
            · rcases List.mem_append.mp hf with hf | hf <;> split at hf
              · cases List.mem_singleton.mp hf; exact .inr (.inr ⟨_, rfl⟩)
              · cases hf
              · cases List.mem_singleton.mp hf; exact .inr (.inl ⟨_, _, rfl⟩)
              · cases hf
          · cases hf
        · exact ih (List.mem_filter.mp hf).1
    rcases hpf hf with ⟨x, T, rfl⟩ | ⟨x, T, rfl⟩ | ⟨x, rfl⟩
    · exact hp
    · exact hp
    · exact hp

/-! ## The truth of propositions -/

/-- The proposition `e` holds, or fails, as `r` says, with some fuel. -/
def Tr (A : Asm) (O : Oracle) (P : Program) (env : Env) (e : Expr) (r : Bool) : Prop :=
  ∃ m, ftruthA A noGraph O P m env e = .Ok r

section
variable {A : Asm} {O : Oracle} {P : Program} {env : Env}

theorem tr_det (hO : O.Sound) {e : Expr} {r r' : Bool} (h : Tr A O P env e r) (h' : Tr A O P env e r') :
    r = r' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ftruth_detA hO h h'

theorem ftruth_upA (hO : O.Sound) {e : Expr} {r : Bool} {m m' : Int} (hm : m ≤ m')
    (h : ftruthA A noGraph O P m env e = .Ok r) : ftruthA A noGraph O P m' env e = .Ok r :=
  (ftruth_mono_allA hO (Asm.Le.refl A) hm e env).ok h

/-- The truth of two propositions, with the same fuel. -/
theorem tr_both (hO : O.Sound) {a b : Expr} {r s : Bool} (h : Tr A O P env a r) (h' : Tr A O P env b s) :
    ∃ m, ftruthA A noGraph O P m env a = .Ok r ∧ ftruthA A noGraph O P m env b = .Ok s := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨max m m', ftruth_upA hO (Int.le_max_left ..) h, ftruth_upA hO (Int.le_max_right ..) h'⟩

theorem tr_not {a : Expr} {r : Bool} : Tr A O P env (.PropNot a) r ↔ Tr A O P env a !r := by
  refine exists_congr fun m => ?_
  rw [ftruthA]
  cases ftruthA A noGraph O P m env a with
  | Ok b => cases b <;> cases r <;> simp
  | Stuck => simp
  | OutOfFuel => simp

theorem tr_and_nil {r : Bool} : Tr A O P env (.PropAnd []) r ↔ r = true := by
  simp only [Tr, ftruthA, ftruth_allA, Result.Ok.injEq, exists_const, eq_comm]

theorem tr_or_nil {r : Bool} : Tr A O P env (.PropOr []) r ↔ r = false := by
  simp only [Tr, ftruthA, ftruth_anyA, Result.Ok.injEq, exists_const, eq_comm]

theorem tr_and_cons (hO : O.Sound) {a : Expr} {es : List Expr} {r : Bool} :
    Tr A O P env (.PropAnd (a :: es)) r ↔
      (Tr A O P env a true ∧ Tr A O P env (.PropAnd es) r) ∨ (Tr A O P env a false ∧ r = false) := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA, ftruth_allA] at h
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h
        exact .inr ⟨⟨m, hb⟩, h.symm⟩
      · simp only [↓reduceDIte] at h
        exact .inl ⟨⟨m, hb⟩, m, by rw [ftruthA]; exact h⟩
    · cases h
    · cases h
  · rintro (⟨h, h'⟩ | ⟨⟨m, h⟩, rfl⟩)
    · obtain ⟨m, h, h'⟩ := tr_both hO h h'
      rw [ftruthA] at h'
      exact ⟨m, by rw [ftruthA, ftruth_allA, h]; simpa using h'⟩
    · exact ⟨m, by rw [ftruthA, ftruth_allA, h]; simp⟩

theorem tr_or_cons (hO : O.Sound) {a : Expr} {es : List Expr} {r : Bool} :
    Tr A O P env (.PropOr (a :: es)) r ↔
      (Tr A O P env a true ∧ r = true) ∨ (Tr A O P env a false ∧ Tr A O P env (.PropOr es) r) := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA, ftruth_anyA] at h
    split at h
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        exact .inr ⟨⟨m, hb⟩, m, by rw [ftruthA]; exact h⟩
      · simp only [↓reduceDIte, Result.Ok.injEq] at h
        exact .inl ⟨⟨m, hb⟩, h.symm⟩
    · cases h
    · cases h
  · rintro (⟨⟨m, h⟩, rfl⟩ | ⟨h, h'⟩)
    · exact ⟨m, by rw [ftruthA, ftruth_anyA, h]; simp⟩
    · obtain ⟨m, h, h'⟩ := tr_both hO h h'
      rw [ftruthA] at h'
      exact ⟨m, by rw [ftruthA, ftruth_anyA, h]; simpa using h'⟩

theorem tr_implies (hO : O.Sound) {a b : Expr} {r : Bool} :
    Tr A O P env (.PropImplies a b) r ↔
      (Tr A O P env a true ∧ Tr A O P env b r) ∨ (Tr A O P env a false ∧ r = true) := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA] at h
    split at h
    · next x hx =>
      cases x
      · simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h
        exact .inr ⟨⟨m, hx⟩, h.symm⟩
      · simp only [↓reduceDIte] at h
        exact .inl ⟨⟨m, hx⟩, m, h⟩
    · cases h
    · cases h
  · rintro (⟨h, h'⟩ | ⟨⟨m, h⟩, rfl⟩)
    · obtain ⟨m, h, h'⟩ := tr_both hO h h'
      exact ⟨m, by rw [ftruthA, h]; simpa using h'⟩
    · exact ⟨m, by rw [ftruthA, h]; simp⟩

theorem tr_if (hO : O.Sound) {c a b : Expr} {r : Bool} :
    Tr A O P env (.PropIf c a b) r ↔
      (Tr A O P env c true ∧ Tr A O P env a r) ∨ (Tr A O P env c false ∧ Tr A O P env b r) := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA] at h
    split at h
    · next x hx =>
      cases x
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        exact .inr ⟨⟨m, hx⟩, m, h⟩
      · simp only [↓reduceDIte] at h
        exact .inl ⟨⟨m, hx⟩, m, h⟩
    · cases h
    · cases h
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · obtain ⟨m, h, h'⟩ := tr_both hO h h'
      exact ⟨m, by rw [ftruthA, h]; simpa using h'⟩
    · obtain ⟨m, h, h'⟩ := tr_both hO h h'
      exact ⟨m, by rw [ftruthA, h]; simpa using h'⟩

theorem tr_equals (hO : O.Sound) {a b : Expr} {r : Bool} :
    Tr A O P env (.PropEquals a b) r ↔
      ∃ x y, Tr A O P env a x ∧ Tr A O P env b y ∧ r = (x == y) := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA] at h
    split at h
    · next x hx =>
      split at h
      · next y hy => cases h; exact ⟨x, y, ⟨m, hx⟩, ⟨m, hy⟩, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · rintro ⟨x, y, h, h', rfl⟩
    obtain ⟨m, h, h'⟩ := tr_both hO h h'
    exact ⟨m, by rw [ftruthA, h, h']⟩

theorem tr_forall {ps : List Param} {b : Expr} {r : Bool} :
    Tr A O P env (.Forall ps b) r ↔ A env ps b = some r := by
  constructor
  · rintro ⟨m, h⟩
    rw [ftruthA] at h
    split at h
    · next x hx => cases h; exact hx
    · cases h
  · intro h; exact ⟨0, by rw [ftruthA, h]⟩

/-- What the value of a proposition says of its truth. -/
def ValTr (A : Asm) (O : Oracle) (P : Program) (v : Value) (r : Bool) : Prop :=
  match v with
  | .BoolV b => b = r
  | .PropV t penv => propForm t = true ∧ Tr A O P penv t r
  | _ => False

/-- An expression holds or fails as its value does. -/
theorem tr_iff_val (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {n : Int} {e : Expr} {v : Value}
    (hv : fevalA A noGraph O P n env e = .Ok v) {r : Bool} :
    Tr A O P env e r ↔ ValTr A O P v r := by
  by_cases hp : propForm e = true
  · rw [feval_propForm hp] at hv
    cases hv
    simp only [ValTr, hp, true_and, Tr, Inox.FLocal.ftruth_capture hA]
  · have hp : propForm e = false := by simpa using hp
    have key : ∀ m, n ≤ m → fevalA A noGraph O P m env e = .Ok v := fun m hm =>
      (feval_mono_allA hO (Asm.Le.refl A) hm e env).ok hv
    constructor
    · rintro ⟨m, h⟩
      have h := ftruth_upA hO (Int.le_max_right n m) h
      rw [ftruthA_leaf _ _ _ _ _ _ hp, key _ (Int.le_max_left n m)] at h
      cases v <;> simp only [leafT, reduceCtorEq] at h
      · cases h; rfl
      · split at h
        · cases h
        · split at h
          · next ht => exact ⟨ht, _, h⟩
          · cases h
    · intro h
      cases v <;> simp only [ValTr] at h
      · subst h
        exact ⟨n, by rw [ftruthA_leaf _ _ _ _ _ _ hp, hv]; rfl⟩
      · obtain ⟨ht, m, hm⟩ := h
        refine ⟨max (max n (m + 1)) 1, ?_⟩
        rw [ftruthA_leaf _ _ _ _ _ _ hp, key _ (by omega)]
        simp only [leafT, ht, ite_true]
        rw [ite_eq_right (by omega)]
        exact ftruth_upA hO (by omega) hm

/-- What holds or fails has a value. -/
theorem tr_val {E : Env} {t : Expr} {r : Bool} (h : Tr A O P E t r) :
    ∃ n v, fevalA A noGraph O P n E t = .Ok v := by
  obtain ⟨n, h⟩ := h
  cases hp : propForm t with
  | true => exact ⟨n, _, feval_propForm hp⟩
  | false =>
    rw [ftruthA_leaf _ _ _ _ _ _ hp] at h
    cases hv : fevalA A noGraph O P n E t with
    | Ok v => exact ⟨n, v, hv⟩
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h

/-- What has the values of a term holds or fails as the term does. -/
theorem tr_of_vals (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {E E' : Env} {t t' : Expr} {r : Bool}
    (hv : ∀ n v, fevalA A noGraph O P n E t = .Ok v → ∃ m, fevalA A noGraph O P m E' t' = .Ok v)
    (ht : Tr A O P E t r) : Tr A O P E' t' r := by
  obtain ⟨n, v, h⟩ := tr_val ht
  obtain ⟨m, hm⟩ := hv n v h
  exact (tr_iff_val hO hA hm).2 ((tr_iff_val hO hA h).1 ht)

/-- `e'` holds where `e` does and fails where it does, where the facts hold with any fuel, and only
there if `part`. -/
def Sim (A : Asm) (O : Oracle) (P : Program) (part : Bool) (Fs : List Fact) (e e' : Expr) : Prop :=
  ∀ env, FHolds A O P Fs env → ∀ r, (Tr A O P env e r → Tr A O P env e' r) ∧
    (part = true → Tr A O P env e' r → Tr A O P env e r)

/-- An expression that has the value of another one holds or fails as it does. -/
theorem sim_of_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {part : Bool} {Fs : List Fact}
    {e e' : Expr} (h : Keeps A O P part Fs e e') : Sim A O P part Fs e e' := by
  intro env hF r
  refine ⟨fun ht => ?_, fun hp ht => ?_⟩
  · obtain ⟨m, hm⟩ := ht
    obtain ⟨v, hv⟩ := ftruth_feval hm
    exact (tr_iff_val hO hA (h.1 m env v (fun f hf => hF f hf m) hv)).2
      ((tr_iff_val hO hA hv).1 ⟨m, hm⟩)
  · obtain ⟨m, hm⟩ := ht
    obtain ⟨v, hv⟩ := ftruth_feval hm
    obtain ⟨-, k, -, hk⟩ := h.2 hp m env fun f hf => hF f hf m
    exact (tr_iff_val hO hA (hk.ok hv)).2 ((tr_iff_val hO hA hv).1 ⟨m, hm⟩)

end

/-! ## The facts of a proposition -/

mutual
/-- The facts that the truth `b` of the proposition `e` gives, where the facts `Fs` hold: what the
Boolean expressions in it that need no fuel evaluate to. -/
def propFs (cs : List Constructor) (Fs : List Fact) : Expr → Bool → List Fact
  | .PropNot a, b => propFs cs Fs a !b
  | .PropAnd es, true => propFsL cs Fs es true
  | .PropOr es, false => propFsL cs Fs es false
  | .PropImplies a b, false => propFs cs Fs a true ++ propFs cs Fs b false
  | e, b => if flatE e && Inox.Steps.Exact.boolVal cs Fs 1000 e then
      [.holds (if b then e else .Not e)] else []

/-- The facts that the same truth of each of the propositions gives. -/
def propFsL (cs : List Constructor) (Fs : List Fact) : List Expr → Bool → List Fact
  | [], _ => []
  | e :: es, b => propFs cs Fs e b ++ propFsL cs Fs es b
end

section
variable {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {env : Env}

theorem propFs_flat {Fs : List Fact} (hO : O.Sound) (hA : Inox.FLocal.ALocal A)
    (hF : FHolds A O (.Program fns cs ss is eqm ft) Fs env) {e : Expr} {b : Bool}
    (h : Tr A O (.Program fns cs ss is eqm ft) env e b) (B : Asm) :
    FHolds B O (.Program fns cs ss is eqm ft)
      (if flatE e && Inox.Steps.Exact.boolVal cs Fs 1000 e then
        [.holds (if b then e else .Not e)] else []) env := by
  intro f hf m
  split at hf
  · next hc =>
    rw [Bool.and_eq_true] at hc
    cases List.mem_singleton.mp hf
    obtain ⟨n, hn⟩ := h
    obtain ⟨v, hv⟩ := ftruth_feval hn
    obtain ⟨x, rfl⟩ := Inox.Steps.Exact.boolVal_eval (fun f hf => hF f hf n) 1000 e hc.2 hv
    have hx : x = b := (tr_iff_val hO hA hv).1 ⟨n, hn⟩
    subst hx
    cases env with
    | Env tys vars =>
    have he : fevalA B noGraph O (.Program fns cs ss is eqm ft) m (.Env tys vars) e = .Ok (.BoolV x) :=
      (flatE_eval e hc.1 fun _ _ => rfl).trans hv
    cases x
    · simp only [Fact.Holds, Bool.false_eq_true, ite_false, fevalA, feval_boolA, he, Bool.not_false]
    · simpa only [Fact.Holds, ite_true] using he
  · cases hf

mutual
theorem propFs_hold {Fs : List Fact} (hO : O.Sound) (hA : Inox.FLocal.ALocal A)
    (hF : FHolds A O (.Program fns cs ss is eqm ft) Fs env) (B : Asm) :
    ∀ (e : Expr) (b : Bool), Tr A O (.Program fns cs ss is eqm ft) env e b →
      FHolds B O (.Program fns cs ss is eqm ft) (propFs cs Fs e b) env
  | e, b, h => by
    unfold propFs
    split
    · next a => exact propFs_hold hO hA hF B a _ (tr_not.1 h)
    · next es => exact (propFsL_hold hO hA hF B es).1 h
    · next es => exact (propFsL_hold hO hA hF B es).2 h
    · next a c =>
      rcases (tr_implies hO).1 h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact propFs_hold hO hA hF B a _ h1 f hf
        · exact propFs_hold hO hA hF B c _ h2 f hf
      · cases h2
    · exact propFs_flat hO hA hF h B

theorem propFsL_hold {Fs : List Fact} (hO : O.Sound) (hA : Inox.FLocal.ALocal A)
    (hF : FHolds A O (.Program fns cs ss is eqm ft) Fs env) (B : Asm) :
    ∀ (es : List Expr),
      (Tr A O (.Program fns cs ss is eqm ft) env (.PropAnd es) true →
        FHolds B O (.Program fns cs ss is eqm ft) (propFsL cs Fs es true) env) ∧
      (Tr A O (.Program fns cs ss is eqm ft) env (.PropOr es) false →
        FHolds B O (.Program fns cs ss is eqm ft) (propFsL cs Fs es false) env)
  | [] => ⟨fun _ _ h => by simp [propFsL] at h, fun _ _ h => by simp [propFsL] at h⟩
  | e :: es => by
    obtain ⟨i1, i2⟩ := propFsL_hold hO hA hF B es
    refine ⟨fun h f hf => ?_, fun h f hf => ?_⟩ <;> rw [propFsL] at hf
    · rcases (tr_and_cons hO).1 h with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rcases List.mem_append.mp hf with hf | hf
        · exact propFs_hold hO hA hF B e _ h1 f hf
        · exact i1 h2 f hf
      · cases h2
    · rcases (tr_or_cons hO).1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
      · cases h2
      · rcases List.mem_append.mp hf with hf | hf
        · exact propFs_hold hO hA hF B e _ h1 f hf
        · exact i2 h2 f hf
end

end

/-! ## Logic over propositions -/

/-- What `propLogic` asks of the results `vals` of the atoms `A`, of which `B` says which have Boolean
values. -/
def simOk (part : Bool) (A : List Expr) (B : List Bool) (t t' : Expr) (vals : List (Res4 × Res4)) :
    Bool :=
  let ρ := fun a => lookupP (A.zip vals) a
  (B.zip vals).any (fun (b, p) => b && decide (p.1 ≠ p.2)) ||
  match teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t,
    teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t' with
  | some (.val b), some r => decide (r = .val b)
  | some _, some (.val _) => !part
  | some _, some _ => true
  | _, _ => false

/-- A conjunction of atoms, whatever its nesting. -/
def conjF : Formula → Bool
  | .lit _ | .atom _ _ => true
  | .cond c a (.lit (some (.val false))) => conjF c && conjF a
  | _ => false

/-- `logic` over propositions: wherever the atoms of `t` and `t'` have results that `PairOk` allows
and `t` holds or fails, `t'` does the same, and only there if `part`, where the atoms whose values
are Booleans, by the facts `Fs`, hold or fail as these say. At most 6 atoms are told apart, unless
both are conjunctions of atoms, where the first one that doesn't hold gives the result. -/
def propLogic (cs : List Constructor) (part : Bool) (Fs : List Fact) (t t' : Expr) : Bool :=
  let all := tatoms 1000 t ++ tatoms 1000 t'
  let A := dedup all
  let B := A.map (Inox.Steps.Exact.boolVal cs Fs 1000)
  let ix := fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a
  decide (A.length ≤ 6 ∨ A.length ≤ 100 ∧ (conjF (.ofProp ix 1000 t) && conjF (.ofProp ix 1000 t')) = true) &&
  all.all (fun a => A.any fun b => Inox.Lowered.exprEq 1000 b a) &&
  (assignsP A.length).all (simOk part A B t t')

/-- The results `vs` of the first atoms settle that `simOk` holds, where `F` and `F'` are the
formulas of the propositions. -/
def simSure (part : Bool) (B : List Bool) (F F' : Formula) (vs : Array (Res4 × Res4)) : Bool :=
  (B.zip vs.toList).any (fun (b, p) => b && decide (p.1 ≠ p.2)) ||
  match F.eval vs, F'.eval vs with
  | some (some (.val b)), some (some r) => decide (r = .val b)
  | some (some _), some (some (.val _)) => !part
  | some (some _), some (some _) => true
  | _, _ => false

/-- `propLogic`, where the propositions are read once, and the results of the atoms given one by
one, up to where they settle those of the propositions. -/
def propLogicSearch (cs : List Constructor) (part : Bool) (Fs : List Fact) (t t' : Expr) : Bool :=
  let all := tatoms 1000 t ++ tatoms 1000 t'
  let A := dedup all
  let B := A.map (Inox.Steps.Exact.boolVal cs Fs 1000)
  let ix := fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a
  let F := Formula.ofProp ix 1000 t
  let F' := Formula.ofProp ix 1000 t'
  decide (A.length ≤ 6 ∨ A.length ≤ 100 ∧ (conjF F && conjF F') = true) &&
  all.all (fun a => A.any fun b => Inox.Lowered.exprEq 1000 b a) &&
  searchP (simSure part B F F') (simOk part A B t t') A.length #[]

theorem simSure_ok {part : Bool} {A : List Expr} {B : List Bool} {t t' : Expr} {vs : Array (Res4 × Res4)}
    (h : simSure part B
      (.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) 1000 t)
      (.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) 1000 t') vs = true)
    (us : List (Res4 × Res4)) : simOk part A B t t' (vs.toList ++ us) = true := by
  have hat : ∀ (a : Expr) (q : Bool), (Formula.atom
      (A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) q).Gives vs
      (some (if q then (lookupP (A.zip (vs.toList ++ us)) a).2
        else (lookupP (A.zip (vs.toList ++ us)) a).1)) := fun a q r hr => by
    simp only [Formula.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
    obtain ⟨p, ⟨i, hi, hp⟩, rfl⟩ := hr
    rw [lookupP_findIdx hi (by simpa using hp)]
  have hg := fun e => Formula.gives_ofProp (fun a => hat a false) (fun a => hat a true) 1000 e
  simp only [Bool.false_eq_true, ite_false, ite_true] at hg
  unfold simSure at h
  unfold simOk
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · refine .inl ?_
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨x, ?_, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_zip_eq_some] at hi ⊢
    exact ⟨hi.1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi.2).1 ▸ hi.2⟩
  · refine .inr ?_
    cases hF : (Formula.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) 1000 t).eval vs with
    | none => rw [hF] at h; cases h
    | some r =>
    cases hF' : (Formula.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) 1000 t').eval vs with
    | none => rw [hF, hF'] at h; cases r with | none => cases h | some r => cases r <;> cases h
    | some r' =>
      rw [hF, hF'] at h
      simp only [hg t _ hF, hg t' _ hF']
      cases r with
      | none => cases h
      | some r => cases r' with
        | none => cases r <;> cases h
        | some r' => cases r <;> cases r' <;> exact h

@[csimp] theorem propLogic_eq_search : @propLogic = @propLogicSearch := by
  funext cs part Fs t t'
  unfold propLogic propLogicSearch
  simp only
  rw [searchP_eq fun vs h us => simSure_ok h us]
  rfl

/-- `propLogic` keeps the results with the same fuel. -/
theorem propLogic_fuel {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {part : Bool} {Fs : List Fact} {t t' : Expr} (h : propLogic cs part Fs t t' = true) {env : Env}
    (hF : FHolds A O (.Program fns cs ss is eqm ft) Fs env) :
    ∀ fuel r, (ftruthA A noGraph O (.Program fns cs ss is eqm ft) fuel env t = .Ok r →
      ftruthA A noGraph O (.Program fns cs ss is eqm ft) fuel env t' = .Ok r) ∧ (part = true →
      ftruthA A noGraph O (.Program fns cs ss is eqm ft) fuel env t' = .Ok r →
      ftruthA A noGraph O (.Program fns cs ss is eqm ft) fuel env t = .Ok r) := by
  intro fuel r
  generalize hP : Program.Program fns cs ss is eqm ft = P at hF
  unfold propLogic at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, hall⟩, hvals⟩ := h
  generalize hL : tatoms 1000 t ++ tatoms 1000 t' = L at hall hvals
  generalize hA : dedup L = As at hall hvals
  let val : Expr → Res4 × Res4 := fun a =>
    (res4 (fevalA A noGraph O P fuel env a), truth4 (ftruthA A noGraph O P fuel env a))
  have hρ : ∀ a ∈ L, lookupP (As.zip (As.map val)) a = val a := fun a ha =>
    lookupP_zip (hall _ ha)
  have hc := hvals (As.map val) (by
    have := mem_assignsP (As.map val) (fun v hv => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact pairOk_val)
    rwa [List.length_map] at this)
  unfold simOk at hc
  rw [Bool.or_eq_true] at hc
  replace hc := hc.resolve_left fun hb => by
    obtain ⟨⟨b, p⟩, hm, hb⟩ := List.any_eq_true.mp hb
    rw [List.zip_map', List.mem_map] at hm
    obtain ⟨a, -, ha⟩ := hm
    cases ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    subst hP
    exact hb.2 (truth4_of_bool fun v hv =>
      Inox.Steps.Exact.boolVal_eval (fun f hf => hF f hf fuel) 1000 a hb.1 hv).symm
  have hcongr : ∀ e, (∀ a ∈ tatoms 1000 e, a ∈ L) →
      teval (fun a => (lookupP (As.zip (As.map val)) a).1)
        (fun a => (lookupP (As.zip (As.map val)) a).2) 1000 e =
      teval (fun a => res4 (fevalA A noGraph O P fuel env a))
        (fun a => truth4 (ftruthA A noGraph O P fuel env a)) 1000 e :=
    fun e he => teval_congr 1000 e fun a ha => by rw [hρ a (he a ha)]; exact ⟨rfl, rfl⟩
  rw [hcongr t (fun a ha => by rw [← hL]; exact List.mem_append_left _ ha),
    hcongr t' (fun a ha => by rw [← hL]; exact List.mem_append_right _ ha)] at hc
  have htr : ∀ {e : Expr} {b : Bool}, ftruthA A noGraph O P fuel env e = .Ok b ↔
      truth4 (ftruthA A noGraph O P fuel env e) = .val b := fun {e b} => by
    cases ftruthA A noGraph O P fuel env e <;> simp [truth4]
  have hs := fun e r => teval_sound (As := A) (O := O) (P := P) fuel env 1000 e r
  rw [htr, htr]
  split at hc
  · next b r' h1 h2 =>
    simp only [decide_eq_true_eq] at hc
    subst hc
    rw [hs _ _ h1, hs _ _ h2]
    exact ⟨id, fun _ => id⟩
  · next r1 b hr h1 h2 =>
    rw [hs _ _ h1, hs _ _ h2]
    refine ⟨fun he => (hr _ he).elim, fun hp => ?_⟩
    rw [hp] at hc; cases hc
  · next r1 r2 hr hr' h1 h2 =>
    rw [hs _ _ h1, hs _ _ h2]
    exact ⟨fun he => (hr _ he).elim, fun _ he => (hr' _ he).elim⟩
  · cases hc

theorem propLogic_sim {A : Asm} {O : Oracle} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {part : Bool} {Fs : List Fact} {t t' : Expr} (h : propLogic cs part Fs t t' = true) :
    Sim A O (.Program fns cs ss is eqm ft) part Fs t t' := fun _ hF r =>
  ⟨fun ⟨m, hm⟩ => ⟨m, (propLogic_fuel h hF m r).1 hm⟩,
    fun hp ⟨m, hm⟩ => ⟨m, (propLogic_fuel h hF m r).2 hp hm⟩⟩

/-! ## Rewriting at a position -/

/-- What takes a step at a position: `part` asks that the term keeps its result both ways, and the
facts are those that hold there. -/
abbrev StepRule := Bool → List Fact → Expr → Option Expr

/-- What a step makes of `e`, if it is a proposition where `e` is one: a proposition is its own value,
and is read with the fuel around it, where any other expression is read with less than its value takes. -/
def staysProp (e : Expr) (o : Option Expr) : Option Expr := o.filter fun e' => !propForm e || propForm e'

theorem staysProp_some {e e' : Expr} {o : Option Expr} (h : staysProp e o = some e') :
    o = some e' ∧ (propForm e = true → propForm e' = true) := by
  obtain ⟨h, h'⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨h, fun hp => by simpa [hp] using h'⟩

mutual
/-- `e` after the step that `r` takes at the position `p`, where the facts `Fs` hold: through the
operands of `rewriteAt`, and in the propositions and the bodies of `PropAssume`. In a proposition,
`rt` takes the steps that keep its truth. Under a quantifier, a step keeps the failures of the body
unless the functions are total (`tot`): the instances that get stuck don't count, and a body that is
a proposition, which never gets stuck, stays one. -/
def deep (cs : List Constructor) (ss : List ADTSort) (r rt : StepRule) (tot : Bool) :
    Nat → Bool → List Fact → List Nat → Expr → Option Expr
  | 0, _, _, _, _ => none
  | n + 1, part, Fs, p, e =>
    (rewriteAt (r part) (fun _ _ _ => part) Fs p e).or <|
      (List.range p.length).findSome? fun k =>
        rewriteAt (fun Fs t =>
          match p.drop k, t with
          | 1 :: p, .PropAssume q a =>
            (prop cs ss r rt tot n part (lowFacts Fs) p q).map (.PropAssume · a)
          | 2 :: p, .PropAssume q a =>
            (deep cs ss r rt tot n part (Fs ++ propFs cs (lowFacts Fs) q true) p a).map (.PropAssume q ·)
          | _, _ => none) (fun _ _ _ => part) Fs (p.take k) e

/-- `deep` in a proposition, where the step keeps its truth. -/
def prop (cs : List Constructor) (ss : List ADTSort) (r rt : StepRule) (tot : Bool) :
    Nat → Bool → List Fact → List Nat → Expr → Option Expr
  | 0, _, _, _, _ => none
  | n + 1, part, Fs, p, e =>
    match p, e with
    | 1 :: p, .PropNot a => (prop cs ss r rt tot n part Fs p a).map .PropNot
    | 2 :: p, .PropNot (.Forall ps (.PropNot b)) =>
      (prop cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b).map fun b' =>
        .PropNot (.Forall ps (.PropNot b'))
    | 2 :: p, .PropNot (.Forall ps (.Not b)) =>
      (deep cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b).map fun b' =>
        .PropNot (.Forall ps (.Not b'))
    | 2 :: p, .Forall ps b =>
      (if propForm b then
          (prop cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b).filter (tot || propForm ·)
        else deep cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b).map (.Forall ps ·)
    | (i + 1) :: p, .PropAnd es =>
      match es.drop i with
      | t :: post =>
        (prop cs ss r rt tot n part (Fs ++ propFsL cs Fs (es.take i) true) p t).map fun t' =>
          .PropAnd (es.take i ++ t' :: post)
      | [] => none
    | (i + 1) :: p, .PropOr es =>
      match es.drop i with
      | t :: post =>
        (prop cs ss r rt tot n part (Fs ++ propFsL cs Fs (es.take i) false) p t).map fun t' =>
          .PropOr (es.take i ++ t' :: post)
      | [] => none
    | 1 :: p, .PropImplies a b => (prop cs ss r rt tot n part Fs p a).map (.PropImplies · b)
    | 2 :: p, .PropImplies a b =>
      (prop cs ss r rt tot n part (Fs ++ propFs cs Fs a true) p b).map (.PropImplies a ·)
    | 1 :: p, .PropIf c a b => (prop cs ss r rt tot n part Fs p c).map (.PropIf · a b)
    | 2 :: p, .PropIf c a b =>
      (prop cs ss r rt tot n part (Fs ++ propFs cs Fs c true) p a).map (.PropIf c · b)
    | 3 :: p, .PropIf c a b =>
      (prop cs ss r rt tot n part (Fs ++ propFs cs Fs c false) p b).map (.PropIf c a ·)
    | 1 :: p, .PropEquals a b => (prop cs ss r rt tot n part Fs p a).map (.PropEquals · b)
    | 2 :: p, .PropEquals a b => (prop cs ss r rt tot n part Fs p b).map (.PropEquals a ·)
    | [], e => (rt part Fs e).or (staysProp e (deep cs ss r rt tot n part Fs [] e))
    | p, e => staysProp e (deep cs ss r rt tot n part Fs p e)
end

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fns cs ss is eqm ft

theorem Sim.not {A : Asm} {P : Program} {part : Bool} {Fs : List Fact} {a a' : Expr}
    (h : Sim A O P part Fs a a') : Sim A O P part Fs (.PropNot a) (.PropNot a') :=
  fun env hF r => by rw [tr_not, tr_not]; exact h env hF _

theorem FHolds.append {A : Asm} {P : Program} {Fs Fs' : List Fact} {env : Env}
    (h : FHolds A O P Fs env) (h' : FHolds A O P Fs' env) : FHolds A O P (Fs ++ Fs') env :=
  fun f hf => (List.mem_append.mp hf).elim (h f) (h' f)

theorem sim_and (hO : O.Sound) {A : Asm} (hA : Inox.FLocal.ALocal A) {part : Bool} {t t' : Expr}
    {post : List Expr} : ∀ (pre : List Expr) {Fs : List Fact},
      Sim A O PP part (Fs ++ propFsL cs Fs pre true) t t' →
      Sim A O PP part Fs (.PropAnd (pre ++ t :: post)) (.PropAnd (pre ++ t' :: post)) := by
  intro pre Fs h env hF r
  suffices H : ∀ pre', (Tr A O PP env (.PropAnd pre') true → ∀ r, (Tr A O PP env t r → Tr A O PP env t' r) ∧
      (part = true → Tr A O PP env t' r → Tr A O PP env t r)) →
      (Tr A O PP env (.PropAnd (pre' ++ t :: post)) r → Tr A O PP env (.PropAnd (pre' ++ t' :: post)) r) ∧
      (part = true → Tr A O PP env (.PropAnd (pre' ++ t' :: post)) r →
        Tr A O PP env (.PropAnd (pre' ++ t :: post)) r) from
    H pre fun hp => h env (hF.append ((propFsL_hold hO hA hF A pre).1 hp))
  intro pre' ht
  induction pre' with
  | nil =>
    have ht := ht (tr_and_nil.2 rfl)
    simp only [List.nil_append, tr_and_cons hO]
    exact ⟨.imp (.imp_left (ht true).1) (.imp_left (ht false).1),
      fun hp => .imp (.imp_left ((ht true).2 hp)) (.imp_left ((ht false).2 hp))⟩
  | cons a pre' ih =>
    simp only [List.cons_append, tr_and_cons hO]
    exact ⟨.imp_left fun h1 => ⟨h1.1, (ih fun h2 => ht ((tr_and_cons hO).2 (.inl ⟨h1.1, h2⟩))).1 h1.2⟩,
      fun hp => .imp_left fun h1 =>
        ⟨h1.1, (ih fun h2 => ht ((tr_and_cons hO).2 (.inl ⟨h1.1, h2⟩))).2 hp h1.2⟩⟩

theorem sim_or (hO : O.Sound) {A : Asm} (hA : Inox.FLocal.ALocal A) {part : Bool} {t t' : Expr}
    {post : List Expr} : ∀ (pre : List Expr) {Fs : List Fact},
      Sim A O PP part (Fs ++ propFsL cs Fs pre false) t t' →
      Sim A O PP part Fs (.PropOr (pre ++ t :: post)) (.PropOr (pre ++ t' :: post)) := by
  intro pre Fs h env hF r
  suffices H : ∀ pre', (Tr A O PP env (.PropOr pre') false → ∀ r, (Tr A O PP env t r → Tr A O PP env t' r) ∧
      (part = true → Tr A O PP env t' r → Tr A O PP env t r)) →
      (Tr A O PP env (.PropOr (pre' ++ t :: post)) r → Tr A O PP env (.PropOr (pre' ++ t' :: post)) r) ∧
      (part = true → Tr A O PP env (.PropOr (pre' ++ t' :: post)) r →
        Tr A O PP env (.PropOr (pre' ++ t :: post)) r) from
    H pre fun hp => h env (hF.append ((propFsL_hold hO hA hF A pre).2 hp))
  intro pre' ht
  induction pre' with
  | nil =>
    have ht := ht (tr_or_nil.2 rfl)
    simp only [List.nil_append, tr_or_cons hO]
    exact ⟨.imp (.imp_left (ht true).1) (.imp_left (ht false).1),
      fun hp => .imp (.imp_left ((ht true).2 hp)) (.imp_left ((ht false).2 hp))⟩
  | cons a pre' ih =>
    simp only [List.cons_append, tr_or_cons hO]
    exact ⟨.imp_right fun h1 => ⟨h1.1, (ih fun h2 => ht ((tr_or_cons hO).2 (.inr ⟨h1.1, h2⟩))).1 h1.2⟩,
      fun hp => .imp_right fun h1 =>
        ⟨h1.1, (ih fun h2 => ht ((tr_or_cons hO).2 (.inr ⟨h1.1, h2⟩))).2 hp h1.2⟩⟩

theorem sim_bin (hO : O.Sound) {A : Asm} (hA : Inox.FLocal.ALocal A) {part : Bool} {Fs : List Fact}
    {a a' b b' c c' : Expr} :
    (Sim A O PP part Fs a a' → Sim A O PP part Fs (.PropImplies a b) (.PropImplies a' b)) ∧
    (Sim A O PP part (Fs ++ propFs cs Fs a true) b b' →
      Sim A O PP part Fs (.PropImplies a b) (.PropImplies a b')) ∧
    (Sim A O PP part Fs c c' → Sim A O PP part Fs (.PropIf c a b) (.PropIf c' a b)) ∧
    (Sim A O PP part (Fs ++ propFs cs Fs c true) a a' →
      Sim A O PP part Fs (.PropIf c a b) (.PropIf c a' b)) ∧
    (Sim A O PP part (Fs ++ propFs cs Fs c false) b b' →
      Sim A O PP part Fs (.PropIf c a b) (.PropIf c a b')) ∧
    (Sim A O PP part Fs a a' → Sim A O PP part Fs (.PropEquals a b) (.PropEquals a' b)) ∧
    (Sim A O PP part Fs b b' → Sim A O PP part Fs (.PropEquals a b) (.PropEquals a b')) := by
  have hf : ∀ {env e x}, FHolds A O PP Fs env → Tr A O PP env e x →
      FHolds A O PP (Fs ++ propFs cs Fs e x) env := fun hF h =>
    hF.append (propFs_hold hO hA hF A _ _ h)
  refine ⟨fun h env hF r => ?_, fun h env hF r => ?_, fun h env hF r => ?_, fun h env hF r => ?_,
    fun h env hF r => ?_, fun h env hF r => ?_, fun h env hF r => ?_⟩
  · simp only [tr_implies hO]
    have h := h env hF
    exact ⟨.imp (.imp_left (h true).1) (.imp_left (h false).1),
      fun hp => .imp (.imp_left ((h true).2 hp)) (.imp_left ((h false).2 hp))⟩
  · simp only [tr_implies hO]
    exact ⟨.imp_left fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).1 h1.2⟩,
      fun hp => .imp_left fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).2 hp h1.2⟩⟩
  · simp only [tr_if hO]
    have h := h env hF
    exact ⟨.imp (.imp_left (h true).1) (.imp_left (h false).1),
      fun hp => .imp (.imp_left ((h true).2 hp)) (.imp_left ((h false).2 hp))⟩
  · simp only [tr_if hO]
    exact ⟨.imp_left fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).1 h1.2⟩,
      fun hp => .imp_left fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).2 hp h1.2⟩⟩
  · simp only [tr_if hO]
    exact ⟨.imp_right fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).1 h1.2⟩,
      fun hp => .imp_right fun h1 => ⟨h1.1, (h env (hf hF h1.1) r).2 hp h1.2⟩⟩
  · simp only [tr_equals hO]
    have h := h env hF
    exact ⟨fun ⟨x, y, h1, h2⟩ => ⟨x, y, (h x).1 h1, h2⟩,
      fun hp ⟨x, y, h1, h2⟩ => ⟨x, y, (h x).2 hp h1, h2⟩⟩
  · simp only [tr_equals hO]
    have h := h env hF
    exact ⟨fun ⟨x, y, h1, h2, h3⟩ => ⟨x, y, h1, (h y).1 h2, h3⟩,
      fun hp ⟨x, y, h1, h2, h3⟩ => ⟨x, y, h1, (h y).2 hp h2, h3⟩⟩

/-- A quantifier at a level holds, or fails, as one whose body has the same truth, and gets stuck
where its body does, at the levels below. -/
theorem sim_forall (hO : O.Sound) (hTW : O.Answered) {P : Program} {L : Asm → Prop}
    (hle : ∀ B, L B → B.Le (asmC noGraph O P)) (hbe : ∀ B, L B → B.Le (asmL noGraph O P L))
    {part : Bool} {Fs : List Fact} {ps : List Param} {b b' : Expr}
    (h : ∀ B, L B → Sim B O P part (underFacts (pCs P) (pSs P) Fs ps) b b')
    (hs : ∀ B, L B → partialFns P = true → ∀ env, FHolds B O P (underFacts (pCs P) (pSs P) Fs ps) env →
      ((∃ m, fevalA B noGraph O P m env b = .Stuck) ↔ ∃ m, fevalA B noGraph O P m env b' = .Stuck)) :
    Sim (asmL noGraph O P L) O P part Fs (.Forall ps b) (.Forall ps b') := by
  rintro ⟨tys, vars⟩ hF r
  -- the instances, one way
  have inst : ∀ {c c' : Expr}, (∀ B, L B → ∀ env, FHolds B O P (underFacts (pCs P) (pSs P) Fs ps) env →
      (∀ r, Tr B O P env c r → Tr B O P env c' r) ∧ (partialFns P = true →
        (∃ m, fevalA B noGraph O P m env c = .Stuck) → ∃ m, fevalA B noGraph O P m env c' = .Stuck)) →
      asmL noGraph O P L (.Env tys vars) ps c = some r →
        asmL noGraph O P L (.Env tys vars) ps c' = some r := by
    intro c c' hc hr
    have hi : ∀ B, L B → ∀ vs, MayHave O P (.Env tys vars) ps vs → ∀ r m,
        ftinstanceA B noGraph O P m (.Env tys vars) ps vs c = .Ok r →
        ∃ m, ftinstanceA B noGraph O P m (.Env tys vars) ps vs c' = .Ok r := by
      intro B hB vs hvs r m hm
      simp only [ftinstanceA] at hm ⊢
      split at hm
      · next bs hbs =>
        exact (hc B hB _ (underFacts_hold hO hTW (hbe B hB) hF hvs hbs)).1 r ⟨m, hm⟩
      · cases hm
      · cases hm
    cases r with
    | false =>
      obtain ⟨vs, hvs, B, hB, m, hm⟩ := asmL_false_iff.1 hr
      exact asmL_false_iff.2 ⟨vs, hvs, B, hB, hi B hB vs (fun _ => hvs.2) _ m hm⟩
    | true =>
      refine (asmL_true_iff hO hle).2 fun vs hvs => ?_
      obtain ⟨B, hB, ⟨h1, ⟨bs, hbs⟩, m, hm⟩ | ⟨m, hm⟩⟩ := (asmL_true_iff hO hle).1 hr vs hvs
      · simp only [finstanceA, hbs] at hm
        obtain ⟨m, hm⟩ := (hc B hB _ (underFacts_hold hO hTW (hbe B hB) hF hvs hbs)).2 h1 ⟨m, hm⟩
        exact ⟨B, hB, .inl ⟨h1, ⟨bs, hbs⟩, m, by simpa only [finstanceA, hbs] using hm⟩⟩
      · exact ⟨B, hB, .inr (hi B hB vs hvs _ m hm)⟩
  rw [tr_forall, tr_forall]
  exact ⟨inst fun B hB env hf => ⟨fun r => (h B hB env hf r).1, fun h1 => (hs B hB h1 env hf).1⟩,
    fun h0 => inst fun B hB env hf => ⟨fun r => (h B hB env hf r).2 h0, fun h1 => (hs B hB h1 env hf).2⟩⟩

/-- Where a step keeps the results both ways, the term gets stuck where the new one does. -/
theorem Keeps.stuck {A : Asm} {P : Program} {Fs : List Fact} {a a' : Expr} (h : Keeps A O P true Fs a a')
    {env : Env} (hF : FHolds A O P Fs env) :
    (∃ m, fevalA A noGraph O P m env a = .Stuck) ↔ ∃ m, fevalA A noGraph O P m env a' = .Stuck := by
  refine ⟨fun ⟨m, hm⟩ => ⟨m, ?_⟩, fun ⟨m, hm⟩ => ?_⟩
  · have := (h.2 rfl m env fun f hf => hF f hf m).1
    rw [hm] at this
    exact this.resolve_left (by simp)
  · obtain ⟨-, k, -, hk⟩ := h.2 rfl m env fun f hf => hF f hf m
    rw [hm] at hk
    exact ⟨k, hk.resolve_left (by simp)⟩

theorem Keeps.not (hO : O.Sound) {A : Asm} {P : Program} {part : Bool} {Fs : List Fact} {a a' : Expr}
    (h : Keeps A O P part Fs a a') : Keeps A O P part Fs (.Not a) (.Not a') :=
  ⟨refines_Not h.1, fun hp => (h.2 hp).hole hO (by hole_1)⟩

/-- What the steps at a level `A` need of it: the steps in an assumed proposition keep what it says
of the assumption, those in the body of a quantifier the truth of the quantifier, and an assumption
that holds gives the facts of its proposition. -/
structure StepLevel (O : Oracle) (P : Program) (cs : List Constructor) (ss : List ADTSort)
    (r rt : StepRule) (tot : Bool) (A : Asm) : Prop where
  as : ∀ {n part Fs p q q' m env}, prop cs ss r rt tot n part (lowFacts Fs) p q = some q' →
    (∀ f ∈ Fs, f.Holds (A := A) O P m env) → (A.as env q = some true → A.as env q' = some true) ∧
      (part = true → A.as env q = A.as env q')
  facts : ∀ {Fs q m env}, (∀ f ∈ Fs, f.Holds (A := A) O P m env) → A.as env q = some true →
    FHolds A O P (propFs cs (lowFacts Fs) q true) env
  all : ∀ {n part Fs p ps b b'},
    deep cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b = some b' →
      Sim A O P part Fs (.Forall ps b) (.Forall ps b') ∧
        Sim A O P part Fs (.Forall ps (.Not b)) (.Forall ps (.Not b'))
  allP : ∀ {n part Fs p ps b b'},
    prop cs ss r rt tot n (part || !tot) (underFacts cs ss Fs ps) p b = some b' →
      (propForm b = true → (tot || propForm b') = true →
        Sim A O P part Fs (.Forall ps b) (.Forall ps b')) ∧
        Sim A O P part Fs (.Forall ps (.PropNot b)) (.Forall ps (.PropNot b'))

theorem opt_eq {x y : Option Bool} (h : ∀ r, x = some r ↔ y = some r) : x = y := by
  cases x with
  | some r => exact ((h r).1 rfl).symm
  | none => cases y with
    | none => rfl
    | some r => exact (h r).2 rfl

theorem steps_at (hO : O.Sound) {r rt : StepRule} {tot : Bool} {A : Asm} (hA : Inox.FLocal.ALocal A)
    (hr : ∀ part Fs t t', r part Fs t = some t' → Keeps A O PP part Fs t t')
    (hrt : ∀ part Fs t t', rt part Fs t = some t' → Sim A O PP part Fs t t')
    (hL : StepLevel O PP cs ss r rt tot A) : ∀ (n : Nat) (part : Bool) (Fs : List Fact) (p : List Nat)
      (e e' : Expr), (deep cs ss r rt tot n part Fs p e = some e' → Keeps A O PP part Fs e e') ∧
        (prop cs ss r rt tot n part Fs p e = some e' → Sim A O PP part Fs e e')
  | 0, _, _, _, _, _ => ⟨fun h => by simp [deep] at h, fun h => by simp [prop] at h⟩
  | n + 1, part, Fs, p, e, e' => by
    have ih := steps_at hO hA hr hrt hL n
    have hrw : ∀ {f : List Fact → Expr → Option Expr} {Fs p e e'},
        (∀ Fs t t', f Fs t = some t' → Keeps A O PP part Fs t t') →
        rewriteAt f (fun _ _ _ => part) Fs p e = some e' → Keeps A O PP part Fs e e' :=
      fun {f Fs p e e'} hf h => by
        cases part with
        | false => exact ⟨rewriteAt_refines hO hA (fun Fs t t' ht => (hf Fs t t' ht).1)
            (fun Fs t t' ht hq => by cases hq) _ _ _ _ h, fun hp => by cases hp⟩
        | true =>
          have h := Inox.Steps.rewriteAt_both hO hA (fun Fs t t' ht => (hf Fs t t' ht).2 rfl) _ _ _ _ h
          exact ⟨h.refines, fun _ => h⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [deep] at h
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact hrw (hr part) h
      · obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
        refine hrw (fun Fs t t' ht => ?_) h
        split at ht
        · next p q a _ =>
          obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp ht
          refine ⟨fun m env v hF hv => ?_, fun hp => Inox.Steps.both_of_equiv fun m env hF => ?_⟩
          · rw [fevalA] at hv ⊢
            split at hv
            · next hs => rw [(hL.as hq hF).1 hs]; exact hv
            · cases hv
            · cases hv
          · rw [fevalA, fevalA, (hL.as hq hF).2 hp]
        · next p q a _ =>
          obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp ht
          have ha := (ih _ _ _ _ _).1 ha
          have hF' : ∀ {m env}, (∀ f ∈ Fs, f.Holds (A := A) O PP m env) → A.as env q = some true →
              ∀ f ∈ Fs ++ propFs cs (lowFacts Fs) q true, f.Holds (A := A) O PP m env :=
            fun hF hs f hf => (List.mem_append.mp hf).elim (hF f) fun hf => hL.facts hF hs f hf _
          refine ⟨fun m env v hF hv => ?_, fun hp m env hF => ?_⟩
          · rw [fevalA] at hv ⊢
            split at hv
            · next hs => exact ha.1 m env v (hF' hF hs) hv
            · cases hv
            · cases hv
          · simp only [fevalA]
            split
            · next hs => exact ha.2 hp m env (hF' hF hs)
            · exact ⟨.inr rfl, m, Int.le_refl _, .inr rfl⟩
            · exact ⟨.inr rfl, m, Int.le_refl _, .inr rfl⟩
        · cases ht
    · have hbin := fun a a' b b' c c' => sim_bin (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm)
        (ft := ft) hO hA (part := part) (Fs := Fs) (a := a) (a' := a') (b := b) (b' := b') (c := c) (c' := c')
      unfold prop at h
      split at h
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ((ih _ _ _ _ _).2 ha).not
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hL.allP ha).2.not
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hL.all ha).2.not
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        split at ha
        · next hb =>
          obtain ⟨ha, hc⟩ := Option.filter_eq_some_iff.mp ha
          exact (hL.allP ha).1 hb hc
        · exact (hL.all ha).1
      · next i p es =>
        split at h
        · next t post hd =>
          obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
          have := sim_and hO hA (post := post) (es.take i) ((ih _ _ _ _ _).2 ha)
          rwa [← hd, List.take_append_drop] at this
        · cases h
      · next i p es =>
        split at h
        · next t post hd =>
          obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
          have := sim_or hO hA (post := post) (es.take i) ((ih _ _ _ _ _).2 ha)
          rwa [← hd, List.take_append_drop] at this
        · cases h
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ _ _ .Error .Error .Error).1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ .Error _ _ .Error .Error).2.1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ .Error _ .Error _ _).2.2.1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ _ _ .Error _ .Error).2.2.2.1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ .Error _ _ _ .Error).2.2.2.2.1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ _ _ .Error .Error .Error).2.2.2.2.2.1 ((ih _ _ _ _ _).2 ha)
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbin _ .Error _ _ .Error .Error).2.2.2.2.2.2 ((ih _ _ _ _ _).2 ha)
      · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
        · exact hrt _ _ _ _ h
        · exact sim_of_keeps hO hA ((ih _ _ _ _ _).1 (staysProp_some h).1)
      · exact sim_of_keeps hO hA ((ih _ _ _ _ _).1 (staysProp_some h).1)

/-- **The steps of `deep` keep the value, and the results if `part`, and those of `prop` the truth**,
at each level. -/
theorem steps_ok (hO : O.Sound) (hTW : O.Answered) {r rt : StepRule} {tot : Bool}
    (ht : tot = true → ft = .TotalFunctions)
    (hr : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', r part Fs t = some t' → Keeps A O PP part Fs t t')
    (hrt : ∀ A, Lv noGraph O PP A → ∀ part Fs t t', rt part Fs t = some t' → Sim A O PP part Fs t t')
    {A : Asm} (hL : Lv noGraph O PP A) : ∀ (n : Nat) (part : Bool) (Fs : List Fact) (p : List Nat)
      (e e' : Expr), (deep cs ss r rt tot n part Fs p e = some e' → Keeps A O PP part Fs e e') ∧
        (prop cs ss r rt tot n part Fs p e = some e' → Sim A O PP part Fs e e') := by
  have hpt : partialFns PP = true → tot = false := by
    intro h
    cases tot with
    | false => rfl
    | true => rw [ht rfl] at h; cases h
  refine steps_at hO (hL.local hO) (hr A hL) (hrt A hL) ?_
  induction hL with
  | zero =>
    have hf : ∀ {part Fs ps b b'}, Sim ⟨fun _ _ _ => none, fun _ _ => none⟩ O PP part Fs
        (.Forall ps b) (.Forall ps b') := fun {part Fs ps b b'} env _ r => by
      rw [tr_forall, tr_forall]; exact ⟨id, fun _ => id⟩
    exact ⟨fun _ _ => ⟨id, fun _ => rfl⟩, fun _ h => (by cases h), fun _ => ⟨hf, hf⟩,
      fun _ => ⟨fun _ _ => hf, hf⟩⟩
  | mk L hL hbe _ ih =>
    have hle : ∀ B, L B → B.Le (asmC noGraph O PP) := fun B hB => (hL B hB).le hO
    have hloc : ∀ B, L B → Inox.FLocal.ALocal B := fun B hB => (hL B hB).local hO
    have hst := fun B hB => steps_at hO (hloc B hB) (hr B (hL B hB)) (hrt B (hL B hB)) (ih B hB)
    have hP : ∀ part : Bool, partialFns PP = true → (part || !tot) = true := fun part h => by
      simp [hpt h]
    have weak : ∀ {part : Bool} {B Fs a a'}, Sim B O PP (part || !tot) Fs a a' → Sim B O PP part Fs a a' :=
      fun h env hF r => ⟨(h env hF r).1, fun hp => (h env hF r).2 (by simp [hp])⟩
    have nstuck : ∀ {B m env c}, propForm c = true → fevalA B noGraph O PP m env c ≠ .Stuck :=
      fun hc h => by rw [feval_propForm hc] at h; cases h
    refine ⟨fun {n part Fs p q q' m env} hq hF => ?_, fun {Fs q m env} hF hs => ?_,
      fun {n part Fs p ps b b'} hb => ⟨?_, ?_⟩, fun {n part Fs p ps b b'} hb => ⟨fun h1 h2 => ?_, ?_⟩⟩
    · have key : ∀ r, ((asmL noGraph O PP L).as env q = some r → (asmL noGraph O PP L).as env q' = some r) ∧
          (part = true → (asmL noGraph O PP L).as env q' = some r →
            (asmL noGraph O PP L).as env q = some r) := by
        intro r
        rw [asmL_as_iff hO hle, asmL_as_iff hO hle]
        exact ⟨fun ⟨B, hB, h⟩ => ⟨B, hB, ((hst B hB n part _ p q q').2 hq env
            (lowFacts_hold hO (hbe B hB) hF) r).1 h⟩,
          fun hp ⟨B, hB, h⟩ => ⟨B, hB, ((hst B hB n part _ p q q').2 hq env
            (lowFacts_hold hO (hbe B hB) hF) r).2 hp h⟩⟩
      exact ⟨(key true).1, fun hp => opt_eq fun r => ⟨(key r).1, (key r).2 hp⟩⟩
    · obtain ⟨B, hB, h⟩ := (asmL_as_iff hO hle).1 hs
      exact propFs_hold hO (hloc B hB) (lowFacts_hold hO (hbe B hB) hF) _ q true h
    · exact sim_forall hO hTW hle hbe
        (fun B hB => weak (sim_of_keeps hO (hloc B hB) ((hst B hB n _ _ p b b').1 hb)))
        fun B hB h1 env hF => by
          have hk := (hst B hB n _ _ p b b').1 hb
          rw [hP part h1] at hk
          exact hk.stuck hF
    · exact sim_forall hO hTW hle hbe
        (fun B hB => weak (sim_of_keeps hO (hloc B hB) (((hst B hB n _ _ p b b').1 hb).not hO)))
        fun B hB h1 env hF => by
          have hk := ((hst B hB n _ _ p b b').1 hb).not hO
          rw [hP part h1] at hk
          exact hk.stuck hF
    · refine sim_forall hO hTW hle hbe (fun B hB => weak ((hst B hB n _ _ p b b').2 hb))
        fun B hB hp env hF => ⟨fun ⟨_, h⟩ => absurd h (nstuck h1), fun ⟨_, h⟩ => absurd h (nstuck ?_)⟩
      simpa [hpt hp] using h2
    · exact sim_forall hO hTW hle hbe (fun B hB => weak ((hst B hB n _ _ p b b').2 hb).not)
        fun B hB hp env hF => ⟨fun ⟨_, h⟩ => absurd h (nstuck rfl), fun ⟨_, h⟩ => absurd h (nstuck rfl)⟩

end

end Inox.Joined
