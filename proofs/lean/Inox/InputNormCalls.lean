/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormCtrl
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormCtrl

@[expose] public section

/-!
# The simulation of applications and calls

A closure, a function or an interpretation runs its body with one unit of fuel less. Where the
bodies are good and good bodies are simulated with that fuel, applications, calls and
uninterpreted calls are simulated.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable {f : Expr → Expr} {Good : Expr → Prop}

theorem wf_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding}, WFVs Good vs →
    bind_all ids vs = .Ok bs → WFBinds Good bs
  | [], [], _, _, h => by simp only [bind_all] at h; cases h; trivial
  | [], _ :: _, _, _, h => by simp only [bind_all] at h; cases h
  | _ :: _, [], _, _, h => by simp only [bind_all] at h; cases h
  | x :: xs, v :: vs, bs, hv, h => by
    simp only [bind_all] at h
    rcases e : bind_all xs vs with cs | _ | _ <;> simp only [e] at h <;> cases h
    exact ⟨hv.1, wf_bind_all hv.2 e⟩

theorem wf_append : ∀ {bs cs : List Binding}, WFBinds Good bs → WFBinds Good cs →
    WFBinds Good (append_env bs cs)
  | [], _, _, h => h
  | .Binding _ _ :: _, _, hb, hc => ⟨hb.1, wf_append hb.2 hc⟩

theorem bind_all_ok {ids : List Id} {vs : List Value} {bs : List Binding}
    (h : bind_all ids vs = .Ok bs) : bind_all ids (normVs f vs) = .Ok (normBinds f bs) := by
  rw [bind_all_norm, h]

/-- Every body of a function or an interpretation of the program is good. -/
def GoodP (Good : Expr → Prop) : Program → Prop
  | .Program fs _ _ is _ _ =>
    (∀ fd ∈ fs, match fd with | .FunDef _ _ _ _ _ b => Good b) ∧
    (∀ i ∈ is, match i with | .Interpretation _ _ _ _ _ b => Good b)

theorem lookup_fun_norm {g : Id} : ∀ {fs : List FunDef} {fd : FunDef}, lookup_fun fs g = .Ok fd →
    lookup_fun (fs.map (normFD f)) g = .Ok (normFD f fd) ∧ fd ∈ fs
  | [], _, h => by simp only [lookup_fun] at h; cases h
  | .FunDef g' _ _ _ _ _ :: fs, fd, h => by
    simp only [lookup_fun, List.map_cons, normFD] at h ⊢
    by_cases e : g = g'
    · simp only [e, ↓reduceDIte] at h ⊢; cases h; exact ⟨rfl, List.mem_cons_self⟩
    · simp only [e, ↓reduceDIte] at h ⊢
      obtain ⟨h1, h2⟩ := lookup_fun_norm h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem lookup_interpretation_norm {g : Id} {tps : List Ty} : ∀ {is : List Interpretation}
    {i : Interpretation}, lookup_interpretation is g tps = .Ok i →
    lookup_interpretation (is.map (normI f)) g tps = .Ok (normI f i) ∧ i ∈ is
  | [], _, h => by simp only [lookup_interpretation] at h; cases h
  | .Interpretation g' us _ _ _ _ :: is, i, h => by
    simp only [lookup_interpretation, List.map_cons, normI] at h ⊢
    by_cases e : g = g' ∧ tps = us
    · simp only [e, and_self, ↓reduceDIte] at h ⊢; cases h; exact ⟨rfl, List.mem_cons_self⟩
    · simp only [e, ↓reduceDIte] at h ⊢
      obtain ⟨h1, h2⟩ := lookup_interpretation_norm h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

variable {As As' : Asm} {O : Oracle} {P : Program} {fuel : Int}

/-- Good bodies are simulated, into their rewriting, at the fuel `fuel`. -/
def BodiesAt (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)
    (fuel : Int) : Prop :=
  ∀ b, Good b → SimAt f Good As As' O P fuel b (f b)

theorem app_at (hb : 0 < fuel → BodiesAt f Good As As' O P (fuel - 1)) : AppAt f Good As As' O P fuel := by
  intro g vs r hg hvs h
  cases g with
  | ClosureV ps b env =>
    cases env with
    | Env tys vars =>
      obtain ⟨gb, ge⟩ := hg
      simp only [fapplyA] at h ⊢
      by_cases hf : fuel ≤ 0
      · simp only [hf, ↓reduceDIte] at h; cases h
      simp only [hf, ↓reduceDIte] at h ⊢
      rcases e : bind_all (param_ids ps) vs with bs | _ | _ <;> simp only [e] at h <;> try cases h
      have he : WFEnv Good (Env.Env tys (append_env bs vars)) := wf_append (wf_bind_all hvs e) ge
      obtain ⟨w, e2⟩ := hb (by omega) b gb _ r he h
      refine ⟨w, ?_⟩
      simp only [normV, normEnv, fapplyA, hf, ↓reduceDIte, bind_all_ok e]
      simpa only [normEnv, normBinds_append] using e2
  | _ => simp only [fapplyA] at h; cases h

theorem call_at (hP : GoodP Good P) (hb : 0 < fuel → BodiesAt f Good As As' O P (fuel - 1)) :
    CallAt f Good As As' O P fuel := by
  intro g tps tenv vs r hvs h
  cases P with
  | Program fs cs ss is eq ft =>
    simp only [fcallA] at h ⊢
    by_cases hf : fuel ≤ 0
    · simp only [hf, ↓reduceDIte] at h; cases h
    simp only [hf, ↓reduceDIte] at h ⊢
    rcases e : lookup_fun fs g with fd | _ | _ <;> simp only [e] at h <;> try cases h
    obtain ⟨e1, hm⟩ := lookup_fun_norm (f := f) e
    simp only [normP, fcallA, hf, ↓reduceDIte, e1]
    cases fd with
    | FunDef _ tparams params _ _ body =>
      simp only [normFD] at h ⊢
      rcases e2 : bind_all params vs with bs | _ | _ <;> simp only [e2] at h <;> try cases h
      have gb : Good body := hP.1 _ hm
      obtain ⟨w, e3⟩ := hb (by omega) body gb (.Env _ bs) r (wf_bind_all hvs e2) h
      refine ⟨w, ?_⟩
      simp only [bind_all_ok e2]
      simpa only [normEnv, normP] using e3

theorem scong_UninterpretedCall {g : Id} {tps : List Ty} {as as' : List Expr} (hP : GoodP Good P)
    (hb : 0 < fuel → BodiesAt f Good As As' O P (fuel - 1)) (hs : SimsAt f Good As As' O P fuel as as') :
    SimAt f Good As As' O P fuel (.UninterpretedCall g tps as) (.UninterpretedCall g tps as') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨w, e⟩ := hs env ws he hw
  rw [e]
  have ht : env_types (normEnv f env) = env_types env := by cases env; rfl
  rw [ht]
  by_cases hf : fuel ≤ 0
  · simp only [hf, ↓reduceDIte] at h; cases h
  simp only [hf, ↓reduceDIte] at h ⊢
  cases P with
  | Program fs cs ss is eq ft =>
    simp only at h
    rcases e1 : lookup_interpretation is g (erase_all (O.resolve_all (env_types env) tps))
      with i | _ | _ <;> simp only [e1] at h <;> try cases h
    obtain ⟨e2, hm⟩ := lookup_interpretation_norm (f := f) e1
    simp only [normP, e2]
    cases i with
    | Interpretation _ _ params _ _ body =>
      simp only [normI] at h ⊢
      rcases e3 : bind_all params ws with bs | _ | _ <;> simp only [e3] at h <;> try cases h
      have gb : Good body := hP.2 _ hm
      obtain ⟨w', e4⟩ := hb (by omega) body gb (.Env [] bs) v (wf_bind_all w e3) h
      refine ⟨w', ?_⟩
      simp only [bind_all_ok e3]
      simpa only [normEnv, normP] using e4

/-- A proposition in value position, which evaluates to itself in its captured environment, is
simulated by its rewriting where that also evaluates to itself. -/
theorem scong_prop {e : Expr}
    (hp : ∀ B Q env, fevalA B noGraph O Q fuel env e = .Ok (.PropV e (capture env e)))
    (hp' : ∀ B Q env, fevalA B noGraph O Q fuel env (f e) = .Ok (.PropV (f e) (capture env (f e))))
    (hg : Good e) (hfv : ∀ x, occurs_free x (f e) = occurs_free x e) :
    SimAt f Good As As' O P fuel e (f e) := by
  intro env v he h
  rw [hp] at h
  cases h
  refine ⟨⟨hg, wf_capture Good _ he⟩, ?_⟩
  rw [hp', normV, capture_norm f hfv]

/-- The constructs of propositions, which evaluate to themselves in their captured environments. -/
def PropForm : Expr → Prop
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => True
  | _ => False

theorem eval_propForm {e : Expr} (h : PropForm e) (B : Asm) (Q : Program) (env : Env) :
    fevalA B noGraph O Q fuel env e = .Ok (.PropV e (capture env e)) := by
  cases e <;> simp only [PropForm] at h <;> rw [fevalA]

theorem scong_propForm {e : Expr} (h : PropForm e) (h' : PropForm (f e)) (hg : Good e)
    (hfv : ∀ x, occurs_free x (f e) = occurs_free x e) :
    SimAt f Good As As' O P fuel e (f e) :=
  scong_prop (eval_propForm h) (eval_propForm h') hg hfv

end

/-- Good bodies are simulated at every fuel, where at each fuel they are simulated when they are
at the fuels below. -/
theorem bodies_all {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle}
    {P : Program}
    (step : ∀ n : Int, (0 < n → BodiesAt f Good As As' O P (n - 1)) → BodiesAt f Good As As' O P n) :
    ∀ n, BodiesAt f Good As As' O P n := by
  suffices h : ∀ k : Nat, ∀ n : Int, n.toNat = k → BodiesAt f Good As As' O P n from
    fun n => h _ n rfl
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun n hn => step n fun hp => ih _ (by omega) _ rfl

end Inox.InputNorm
