/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.ClosedEval
public import Inox.Joined.Inhabited
public import Inox.Joined.Truth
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
# Propositions that never hold

A proposition of `neverIs` at `b` never evaluates to `b` (`neverIs_sound`), whatever the variables
are: it is the other literal, a term that can only evaluate to the other Boolean, also through
function values (`ClosedEval.evalsTo`), or a connective, a binding, an assumption or a quantifier
whose parts don't evaluate to what `b` needs. A universal quantifier over types that have values
(`inhabited`) doesn't hold where its body never does, and, where functions are partial, the body
can't get stuck (`neverStuck`), as the instances that do don't count there.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The functions of the program. -/
def pFs : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- Whether the body `e` of a quantifier over the parameters `ps` never gets stuck: a term of
`noStuck` where the parameters have values, or a ground term that has a value. -/
def neverStuck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (ps : List Param) (e : Expr) : Bool :=
  Inox.Closures.noStuck fns cs (Inox.Closures.noInvCtor cs ss) (param_ids ps) 100 e ||
    (Inox.Simplified.geval 1000 e).isSome

/-- Whether the proposition or Boolean expression never evaluates to `b`, as found within `n` of
its connectives, where no type argument binds type parameters, and `tot` says that the functions
are total. -/
def neverIs (tot : Bool) (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Nat → Bool → Expr → Bool
  | 0, _, _ => false
  | n + 1, b, e => match e with
    | .BooleanLiteral c => c != b
    | .Not a | .PropNot a => neverIs tot fns cs ss n (!b) a
    | .Assume _ a | .PropAssume _ a => neverIs tot fns cs ss n b a
    | .Let _ _ a => neverIs tot fns cs ss n b a || Inox.ClosedEval.evalsTo fns cs (!b) e
    | .IfExpr _ t f | .PropIf _ t f => neverIs tot fns cs ss n b t && neverIs tot fns cs ss n b f
    | .And es | .PropAnd es =>
      if b then es.any (neverIs tot fns cs ss n true) else es.all (neverIs tot fns cs ss n false)
    | .Or es | .PropOr es =>
      if b then es.all (neverIs tot fns cs ss n true) else es.any (neverIs tot fns cs ss n false)
    | .Implies l r | .PropImplies l r =>
      if b then neverIs tot fns cs ss n false l && neverIs tot fns cs ss n true r
      else neverIs tot fns cs ss n true l || neverIs tot fns cs ss n false r
    | .Forall ps body =>
      if b then (ps.all fun | .Param _ T => inhabited (!tot) cs ss 100 T) &&
        (tot || neverStuck fns cs ss ps body) && neverIs tot fns cs ss n true body
      else neverIs tot fns cs ss n false body
    | e => Inox.ClosedEval.evalsTo fns cs (!b) e

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}

theorem feval_boolA_ftruth {e : Expr} {b : Bool} (h : feval_boolA A G O P f env e = .Ok b) :
    ftruthA A G O P f env e = .Ok b := ftruth_of_boolA h

theorem feval_andA_bool : ∀ {es : List Expr} {v : Value}, feval_andA A G O P f env es = .Ok v →
    ∃ c, v = .BoolV c ∧ if c then ∀ e ∈ es, ftruthA A G O P f env e = .Ok true
      else ∃ e ∈ es, ftruthA A G O P f env e = .Ok false
  | [], v, h => by
    rw [feval_andA] at h; cases h; exact ⟨true, rfl, by simp⟩
  | e :: es, v, h => by
    rw [feval_andA] at h
    split at h
    · next c hc =>
      have ht := feval_boolA_ftruth hc
      cases c
      · simp only [Bool.false_eq_true, dite_false] at h
        cases h; exact ⟨false, rfl, by simpa using .inl ht⟩
      · simp only [dite_true] at h
        obtain ⟨c, rfl, h2⟩ := feval_andA_bool h
        refine ⟨c, rfl, ?_⟩
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          obtain ⟨x, hx, h2⟩ := h2; exact ⟨x, .tail _ hx, h2⟩
        · simp only [↓reduceIte] at h2 ⊢
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact h2 x hx
    · cases h
    · cases h

theorem feval_orA_bool : ∀ {es : List Expr} {v : Value}, feval_orA A G O P f env es = .Ok v →
    ∃ c, v = .BoolV c ∧ if c then ∃ e ∈ es, ftruthA A G O P f env e = .Ok true
      else ∀ e ∈ es, ftruthA A G O P f env e = .Ok false
  | [], v, h => by
    rw [feval_orA] at h; cases h; exact ⟨false, rfl, by simp⟩
  | e :: es, v, h => by
    rw [feval_orA] at h
    split at h
    · next c hc =>
      have ht := feval_boolA_ftruth hc
      cases c
      · simp only [Bool.false_eq_true, dite_false] at h
        obtain ⟨c, rfl, h2⟩ := feval_orA_bool h
        refine ⟨c, rfl, ?_⟩
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact h2 x hx
        · simp only [↓reduceIte] at h2 ⊢
          obtain ⟨x, hx, h2⟩ := h2; exact ⟨x, .tail _ hx, h2⟩
      · simp only [dite_true] at h
        cases h; exact ⟨true, rfl, by simpa using .inl ht⟩
    · cases h
    · cases h

theorem ftruth_allA_parts : ∀ {es : List Expr} {c : Bool}, ftruth_allA A G O P f env es = .Ok c →
    if c then ∀ e ∈ es, ftruthA A G O P f env e = .Ok true
      else ∃ e ∈ es, ftruthA A G O P f env e = .Ok false
  | [], c, h => by rw [ftruth_allA] at h; cases h; simp
  | e :: es, c, h => by
    rw [ftruth_allA] at h
    split at h
    · next d ht =>
      cases d
      · simp only [Bool.false_eq_true, dite_false] at h
        cases h; simpa using .inl ht
      · simp only [dite_true] at h
        have h2 := ftruth_allA_parts h
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          obtain ⟨x, hx, h2⟩ := h2; exact ⟨x, .tail _ hx, h2⟩
        · simp only [↓reduceIte] at h2 ⊢
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact h2 x hx
    · cases h
    · cases h

theorem ftruth_anyA_parts : ∀ {es : List Expr} {c : Bool}, ftruth_anyA A G O P f env es = .Ok c →
    if c then ∃ e ∈ es, ftruthA A G O P f env e = .Ok true
      else ∀ e ∈ es, ftruthA A G O P f env e = .Ok false
  | [], c, h => by rw [ftruth_anyA] at h; cases h; simp
  | e :: es, c, h => by
    rw [ftruth_anyA] at h
    split at h
    · next d ht =>
      cases d
      · simp only [Bool.false_eq_true, dite_false] at h
        have h2 := ftruth_anyA_parts h
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact h2 x hx
        · simp only [↓reduceIte] at h2 ⊢
          obtain ⟨x, hx, h2⟩ := h2; exact ⟨x, .tail _ hx, h2⟩
      · simp only [dite_true] at h
        cases h; simpa using .inl ht
    · cases h
    · cases h

/-- The truth of an expression whose values are Booleans is its value. -/
theorem leaf_bool {e : Expr} {b : Bool} (hf : Inox.FMono.propForm e = false)
    (h : ftruthA A G O P f env e = .Ok b)
    (hb : ∀ v, fevalA A G O P f env e = .Ok v → ∃ c, v = .BoolV c) :
    fevalA A G O P f env e = .Ok (.BoolV b) :=
  have _ := hf
  Inox.FMono.ftruth_bool h hb

theorem ftruth_not {a : Expr} {b : Bool} (h : ftruthA A G O P f env (.Not a) = .Ok b) :
    ftruthA A G O P f env a = .Ok (!b) := by
  have hv := leaf_bool rfl h fun v hv => by
    rw [fevalA] at hv
    split at hv <;> first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  rw [fevalA] at hv
  split at hv
  · next c hc => cases hv; rw [Bool.not_not]; exact feval_boolA_ftruth hc
  · cases hv
  · cases hv

theorem ftruth_implies {l r : Expr} {b : Bool}
    (h : ftruthA A G O P f env (.Implies l r) = .Ok b) :
    (b = true ∧ ftruthA A G O P f env l = .Ok false) ∨
      (ftruthA A G O P f env l = .Ok true ∧ ftruthA A G O P f env r = .Ok b) := by
  have hv := leaf_bool rfl h fun v hv => by
    rw [fevalA] at hv
    repeat' (first | split at hv | (cases hv; exact ⟨_, rfl⟩) | (cases hv))
  rw [fevalA] at hv
  split at hv
  · next c hc =>
    have hl := feval_boolA_ftruth hc
    cases c
    · simp at hv; exact .inl ⟨hv, hl⟩
    · simp only [dite_true] at hv
      split at hv
      · next d hd => cases hv; exact .inr ⟨hl, feval_boolA_ftruth hd⟩
      · cases hv
      · cases hv
  · cases hv
  · cases hv

theorem ftruth_propImplies {l r : Expr} {b : Bool}
    (h : ftruthA A G O P f env (.PropImplies l r) = .Ok b) :
    (b = true ∧ ftruthA A G O P f env l = .Ok false) ∨
      (ftruthA A G O P f env l = .Ok true ∧ ftruthA A G O P f env r = .Ok b) := by
  rw [ftruthA] at h
  split at h
  · next c hc =>
    cases c
    · simp at h; exact .inl ⟨h, hc⟩
    · simp only [dite_true] at h; exact .inr ⟨hc, h⟩
  · cases h
  · cases h

end

/-- An instance of the quantifier over `ps` of a body of `neverStuck` doesn't get stuck. -/
theorem neverStuck_sound {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param} {e : Expr}
    (h : neverStuck (pFs P) (pCs P) (pSs P) ps e = true) {vs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (fuel : Int) (env : Env) :
    finstance noGraph O P fuel env ps vs e ≠ .Stuck := by
  obtain ⟨tys, vars⟩ := env
  simp only [finstanceA, hbs]
  unfold neverStuck at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨fns, cs, ss, is, eqm, ft⟩ := P
    exact Inox.Closures.noStuck_never rfl (fun _ _ h => h)
      (fun c hc tps => Inox.Closures.construct_noinv' hO rfl hc) 100 _ e fuel _ h
      (Inox.Closures.boundIn_params hbs _ _)
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    rw [Inox.Simplified.geval_eval hO 1000 e hv]
    exact fun h => by cases h

/-- A term that has no value but the other Boolean never evaluates to `b`. -/
theorem evalsTo_never {O : Oracle} (hO : O.Sound) {P : Program} {b : Bool} {e : Expr}
    (h : Inox.ClosedEval.evalsTo (pFs P) (pCs P) (!b) e = true) (fuel : Int)
    (vars : List Binding) : ftruth noGraph O P fuel (.Env [] vars) e ≠ .Ok b := by
  obtain ⟨fns, cs, ss, is, eqm, ft⟩ := P
  exact Inox.ClosedEval.evalsTo_never hO h fuel _

/-- A proposition of `neverIs` at `b` never evaluates to `b`. -/
theorem neverIs_sound {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered)
    (hC : O.AdmitsConsts P) {tot : Bool}
    (hT : tot = !partialFns P) :
    ∀ (n : Nat) (b : Bool) (e : Expr), neverIs tot (pFs P) (pCs P) (pSs P) n b e = true →
      ∀ fuel vars, ftruth noGraph O P fuel (.Env [] vars) e ≠ .Ok b
  | 0, _, _, h => by simp [neverIs] at h
  | n + 1, b, e, h => by
    intro fuel vars hv
    have ih := neverIs_sound hO hTW hC hT n
    have hA := Inox.FLocal.asmC_local (G := noGraph) (O := O) (P := P)
    have all : ∀ {c : Bool} {es : List Expr}, es.all (neverIs tot (pFs P) (pCs P) (pSs P) n c) = true →
        ¬ ∃ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok c := fun hn ⟨x, hx, hv⟩ =>
      ih _ x (List.all_eq_true.mp hn x hx) fuel vars hv
    have any : ∀ {c : Bool} {es : List Expr}, es.any (neverIs tot (pFs P) (pCs P) (pSs P) n c) = true →
        ¬ ∀ e ∈ es, ftruth noGraph O P fuel (.Env [] vars) e = .Ok c := fun hn hv =>
      let ⟨x, hx, hn⟩ := List.any_eq_true.mp hn
      ih _ x hn fuel vars (hv x hx)
    have imp : ∀ {l r : Expr}, (if b = true then neverIs tot (pFs P) (pCs P) (pSs P) n false l &&
          neverIs tot (pFs P) (pCs P) (pSs P) n true r
        else neverIs tot (pFs P) (pCs P) (pSs P) n true l || neverIs tot (pFs P) (pCs P) (pSs P) n false r) = true →
        ¬ ((b = true ∧ ftruth noGraph O P fuel (.Env [] vars) l = .Ok false) ∨
          (ftruth noGraph O P fuel (.Env [] vars) l = .Ok true ∧
            ftruth noGraph O P fuel (.Env [] vars) r = .Ok b)) := by
      intro l r h hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
        rcases hv with ⟨h0, -⟩ | ⟨h1, h2⟩
        · cases h0
        · exact h.elim (fun h => ih _ _ h _ _ h1) fun h => ih _ _ h _ _ h2
      · simp only [↓reduceIte, Bool.and_eq_true] at h
        rcases hv with ⟨-, h1⟩ | ⟨-, h2⟩
        · exact ih _ _ h.1 _ _ h1
        · exact ih _ _ h.2 _ _ h2
    unfold neverIs at h
    split at h
    · next c =>
      have := Inox.FMono.ftruth_bool hv fun v hv => by
        rw [fevalA] at hv; cases hv; exact ⟨_, rfl⟩
      rw [fevalA] at this
      cases this; simp at h
    · exact ih _ _ h _ _ (ftruth_not hv)
    · next a =>
      rw [ftruthA] at hv
      split at hv
      · next c hc => cases hv; rw [Bool.not_not] at h; exact ih _ _ h _ _ hc
      · cases hv
      · cases hv
    · exact ih _ _ h _ _ (ftruth_assume hO hA hv).2
    · exact ih _ _ h _ _ (ftruth_propAssume hO hA hv).2
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨w, -, hv⟩ := ftruth_let hO hA hv
        exact ih _ _ h _ _ hv
      · exact evalsTo_never hO h fuel vars hv
    · obtain ⟨t, -, hv⟩ := ftruth_ite hO hA hv
      rw [Bool.and_eq_true] at h
      cases t
      · exact ih _ _ h.2 _ _ hv
      · exact ih _ _ h.1 _ _ hv
    · obtain ⟨t, -, hv⟩ := ftruth_propIf hv
      rw [Bool.and_eq_true] at h
      cases t
      · exact ih _ _ h.2 _ _ hv
      · exact ih _ _ h.1 _ _ hv
    · have hw := Inox.FMono.ftruth_bool hv fun v hv => by
        rw [fevalA] at hv; exact (feval_andA_bool hv).imp fun _ h => h.1
      rw [fevalA] at hw
      obtain ⟨c, hc, h2⟩ := feval_andA_bool hw
      cases hc
      cases b
      · exact all h h2
      · exact any h h2
    · rw [ftruthA] at hv
      have h2 := ftruth_allA_parts hv
      cases b
      · exact all h h2
      · exact any h h2
    · have hw := Inox.FMono.ftruth_bool hv fun v hv => by
        rw [fevalA] at hv; exact (feval_orA_bool hv).imp fun _ h => h.1
      rw [fevalA] at hw
      obtain ⟨c, hc, h2⟩ := feval_orA_bool hw
      cases hc
      cases b
      · exact any h h2
      · exact all h h2
    · rw [ftruthA] at hv
      have h2 := ftruth_anyA_parts hv
      cases b
      · exact any h h2
      · exact all h h2
    · exact imp h (ftruth_implies hv)
    · exact imp h (ftruth_propImplies hv)
    · next ps body =>
      rw [Inox.FMono.ftruth_forall] at hv
      cases b
      · obtain ⟨vs, -, -, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hv
        simp only [ftinstanceA] at hm
        split at hm
        · exact ih _ _ h _ _ hm
        · cases hm
        · cases hm
      · simp only [↓reduceIte, Bool.and_eq_true] at h
        obtain ⟨vs, hvs⟩ := inhabited_params hO hTW hC (fun h => by simpa [hT] using h) ps h.1.1
        have hw := (Inox.FLocal.asmC_true_iff hO).1 hv vs (fun _ => by
          simpa only [capture] using hvs _)
          fun hp ⟨bs, hbs⟩ ⟨k, hk⟩ => by
            rcases Bool.or_eq_true _ _ ▸ h.1.2 with ht | hs
            · rw [hT] at ht; simp [hp] at ht
            · exact neverStuck_sound hO hs hbs k _ hk
        obtain ⟨m, hm⟩ := hw
        simp only [ftinstanceA] at hm
        split at hm
        · exact ih _ _ h.2 _ _ hm
        · cases hm
        · cases hm
    · exact evalsTo_never hO h fuel vars hv

end Inox.Joined
