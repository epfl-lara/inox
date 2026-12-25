/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics

/-! ## Lowered lets of arguments

The lowered expressions of the constructions with invariants and of the calls with refinements
bind their arguments first, in order (`lets`), and then check the invariant or the refinement
of the variables: they evaluate the arguments where the input does, before what reads them. The
variables are not free in the arguments, which evaluate alike under the lets before them. -/

variable {G : Graph} {O : Oracle} {P : Program}

/-- The bindings of the variables `xs` to the values `vs` in order, the last first, before `l`. -/
def letEnv : List Id → List Value → List Binding → List Binding
  | x :: xs, v :: vs, l => letEnv xs vs (.Binding x v :: l)
  | _, _, l => l

theorem feval_list_bind_off {z : Id} (tys : List TypeBinding) (l : List Binding) (w : Value)
    (n : Int) : ∀ {es : List Expr}, occurs_free_exprs z es = false →
      feval_listA (asmC G O P) G O P n (.Env tys (.Binding z w :: l)) es =
        feval_listA (asmC G O P) G O P n (.Env tys l) es
  | [], _ => by simp only [feval_listA]
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at h
    simp only [feval_listA]
    rw [feval_bind_off h.1, feval_list_bind_off tys l w n h.2]

/-- The lowered lets of arguments that have values: the expression in them, where the variables
have these values. -/
theorem lets_ok {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {vs : List Value} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA (asmC G O P) G O P n (.Env tys l) es = .Ok vs →
      feval G O P n (.Env tys l) (lets xs es b) = feval G O P n (.Env tys (letEnv xs vs l)) b
  | [], [], vs, l, _, _, h => by
    simp only [feval_listA, Result.Ok.injEq] at h
    subst h; rfl
  | x :: xs, e :: es, vs, l, hf, hl, h => by
    simp only [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        have hfx := hf x (.head _)
        simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
        have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
          have := hf y (.tail _ hy)
          simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
          exact this.2
        simp only [lets, fevalA, hv, env_bind, letEnv]
        exact lets_ok hf' (by simpa using hl)
          (by rw [feval_list_bind_off tys l v n hfx.2]; exact hws)
      all_goals cases h
    all_goals cases h
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- The lowered lets of arguments of which one gets stuck get stuck. -/
theorem lets_stuck {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA (asmC G O P) G O P n (.Env tys l) es = .Stuck →
      feval G O P n (.Env tys l) (lets xs es b) = .Stuck
  | [], [], l, _, _, h => by simp [feval_listA] at h
  | x :: xs, e :: es, l, hf, hl, h => by
    simp only [feval_listA] at h
    have hfx := hf x (.head _)
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
    have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
      have := hf y (.tail _ hy)
      simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
      exact this.2
    split at h
    · next v hv =>
      simp only [lets, fevalA, hv, env_bind]
      split at h
      · cases h
      · next hws =>
        exact lets_stuck hf' (by simpa using hl)
          (by rw [feval_list_bind_off tys l v n hfx.2]; exact hws)
      · cases h
    · next hv => simp only [lets, fevalA, hv]
    · cases h
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

theorem letEnv_off {z : Id} : ∀ {xs : List Id} {vs : List Value} {l : List Binding}, z ∉ xs →
    lookup_var (letEnv xs vs l) z = lookup_var l z
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, v :: vs, l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [letEnv]
    rw [letEnv_off h.2, lookup_var, dite_eq_right h.1]

/-- The variables of distinct names that lets bind to the arguments of the kinds `ks`, which
have values of these kinds that are lowered to the values that the lowered variables have. -/
theorem envOk_vars {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {B : Int} {tys tys' : List TypeBinding} {CT : DCodes} :
    ∀ {xs : List Id} {ks : List LK} {vs vs' : List Value} {l l' : List Binding},
      xs.Nodup → xs.length = ks.length → Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
      EnvOk G O P K C T Cd B (varsCtx xs ks) (.Env tys (letEnv xs vs l))
        (.Env tys' (letEnv xs vs' l')) CT
  | [], _, _, _, _, _, _, _, _, _ => fun z y k h => by simp [varsCtx] at h
  | x :: xs, k :: ks, v :: vs, v' :: vs', l, l', hn, hl, .tupleCons hv hr, ⟨h1, h2⟩ => by
    intro z y kz hz
    simp only [List.nodup_cons] at hn
    by_cases hzx : z = x
    · subst hzx
      simp only [varsCtx, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      refine ⟨v, ?_, hv, v', h1, fun _ _ => ?_⟩
      · simp only [env_vars, letEnv]; rw [letEnv_off hn.1, lookup_var, dite_eq_left rfl]
      · simp only [fevalA, env_vars, letEnv]; rw [letEnv_off hn.1, lookup_var, dite_eq_left rfl]
    · have hz' : varsCtx xs ks z = some (y, kz) := by
        have hb : (z == x) = false := by simpa using hzx
        simpa [varsCtx, List.lookup_cons, hb] using hz
      exact envOk_vars (l := .Binding x v :: l) (l' := .Binding x v' :: l') hn.2
        (by simpa using hl) hr h2 z y kz hz'
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h => by simp [VKs] at h

/-- The variables that the lets bind have the values that they bind them to. -/
theorem letEnv_lookups : ∀ {xs : List Id} {vs : List Value} {l : List Binding}, xs.Nodup →
    xs.length = vs.length → List.Forall₂ (fun x v => lookup_var (letEnv xs vs l) x = .Ok v) xs vs
  | [], [], _, _, _ => .nil
  | x :: xs, v :: vs, l, hn, hl => by
    simp only [List.nodup_cons] at hn
    refine .cons ?_ (letEnv_lookups (l := .Binding x v :: l) hn.2 (by simpa using hl))
    simp only [letEnv]; rw [letEnv_off hn.1, lookup_var, dite_eq_left rfl]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

/-- The variables of values `vs` evaluate to them. -/
theorem vars_eval {A : Asm} {n : Int} {tys : List TypeBinding} {V : List Binding} :
    ∀ {xs : List Id} {vs : List Value}, List.Forall₂ (fun x v => lookup_var V x = .Ok v) xs vs →
      feval_listA A G O P n (.Env tys V) (xs.map .Variable) = .Ok vs
  | [], [], .nil => by simp only [List.map_nil, feval_listA]
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.map_cons, feval_listA, fevalA, env_vars, h, vars_eval hr]

/-- A binding of a variable that isn't one of `xs` keeps their values. -/
theorem lookups_bind {V : List Binding} {z : Id} {w : Value} :
    ∀ {xs : List Id} {vs : List Value}, z ∉ xs →
      List.Forall₂ (fun x v => lookup_var V x = .Ok v) xs vs →
      List.Forall₂ (fun x v => lookup_var (.Binding z w :: V) x = .Ok v) xs vs
  | [], [], _, .nil => .nil
  | x :: xs, _ :: _, hz, .cons h hr => by
    simp only [List.mem_cons, not_or] at hz
    refine .cons ?_ (lookups_bind hz.2 hr)
    rw [lookup_var, dite_eq_right (fun e => hz.1 e.symm)]; exact h

theorem list_length {A : Asm} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
      vs.length = es.length
  | [], vs, h => by rw [feval_listA] at h; cases h; rfl
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · next ws hws => cases h; simp [list_length hws]
      · cases h
      · cases h
    · cases h
    · cases h

/-! ## Finite maps of variables

A finite map evaluates its keys, values and default in the order of `pairArgs` and then its
default; where these evaluate, the map evaluates as the map of variables bound to their values. -/

section Maps

variable {A : Asm} {fuel : Int}

theorem list_append_ok {env : Env} : ∀ {es1 es2 : List Expr} {vs : List Value},
    feval_listA A G O P fuel env (es1 ++ es2) = .Ok vs →
    ∃ vs1 vs2, vs = vs1 ++ vs2 ∧ feval_listA A G O P fuel env es1 = .Ok vs1 ∧
      feval_listA A G O P fuel env es2 = .Ok vs2
  | [], _, vs, h => ⟨[], vs, rfl, by simp only [feval_listA], by simpa using h⟩
  | e :: es1, es2, vs, h => by
    simp only [List.cons_append, feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next vs' hvs =>
        cases h
        obtain ⟨vs1, vs2, rfl, h1, h2⟩ := list_append_ok hvs
        exact ⟨v :: vs1, vs2, rfl, by simp only [feval_listA, hv, h1], h2⟩
      all_goals cases h
    all_goals cases h

theorem entries_vars {env env' : Env} : ∀ {ps : List ExprPair} {acc : List MapEntry}
    {ws : List Id} {vs : List Value},
    feval_listA A G O P fuel env (pairArgs ps) = .Ok vs →
    List.Forall₂ (fun x v => lookup_var (env_vars env') x = .Ok v) ws vs →
    feval_map_entriesA A G O P fuel env acc ps =
      feval_map_entriesA A G O P fuel env' acc (pairVars ws)
  | [], acc, ws, vs, h, hw => by
    simp only [pairArgs, feval_listA, Result.Ok.injEq] at h
    subst h; cases hw
    simp only [feval_map_entriesA, pairVars]
  | .ExprPair x y :: ps, acc, ws, vs, h, hw => by
    simp only [pairArgs, feval_listA] at h
    split at h
    · next a ha =>
      split at h
      · next r hr =>
        split at hr
        · next b hb =>
          split at hr
          · next vs' hvs =>
            cases hr; cases h
            cases hw with
            | cons h1 hw =>
            cases hw with
            | cons h2 hw =>
            simp only [pairVars]
            rw [feval_map_entriesA, feval_map_entriesA]
            simp only [fevalA, ha, hb, h1, h2]
            split <;> simp only [entries_vars hvs hw]
          all_goals cases hr
        all_goals cases hr
      all_goals cases h
    all_goals cases h

theorem entries_ok_list {env : Env} : ∀ {ps : List ExprPair} {acc xs : List MapEntry},
    feval_map_entriesA A G O P fuel env acc ps = .Ok xs →
    ∃ vs, feval_listA A G O P fuel env (pairArgs ps) = .Ok vs
  | [], _, _, _ => ⟨[], by simp only [pairArgs, feval_listA]⟩
  | .ExprPair x y :: ps, acc, xs, h => by
    rw [feval_map_entriesA] at h
    split at h
    · next a ha =>
      split at h
      · next b hb =>
        split at h
        · obtain ⟨vs, hvs⟩ := entries_ok_list h
          exact ⟨a :: b :: vs, by simp only [pairArgs, feval_listA, ha, hb, hvs]⟩
        all_goals cases h
      all_goals cases h
    all_goals cases h

/-- A result that isn't stuck, with a value of `Q` where it has one: comparisons of values that have
a result with enough fuel run so with any fuel. -/
def Ran {α : Type} (r : Result α) (Q : α → Prop) : Prop :=
  r = .OutOfFuel ∨ ∃ v, r = .Ok v ∧ Q v

theorem Ran.ok {α : Type} {r : Result α} {Q : α → Prop} {v : α} (h : r = .Ok v) (hv : Q v) :
    Ran r Q := .inr ⟨v, h, hv⟩

theorem entries_stuck_list {env : Env} {D : Value → Prop}
    (hput : ∀ acc k v, (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → D k →
      Ran (map_put O P fuel acc k v) fun ys => ∀ a b, MapEntry.MapEntry a b ∈ ys → D a) :
    ∀ {ps : List ExprPair} {acc : List MapEntry},
      (∀ x y, ExprPair.ExprPair x y ∈ ps → ∀ v, fevalA A G O P fuel env x = .Ok v → D v) →
      (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) →
      feval_map_entriesA A G O P fuel env acc ps = .Stuck →
      feval_listA A G O P fuel env (pairArgs ps) = .Stuck
  | [], _, _, _, h => by simp [feval_map_entriesA] at h
  | .ExprPair x y :: ps, acc, hk, hacc, h => by
    rw [feval_map_entriesA] at h
    simp only [pairArgs, feval_listA]
    split at h
    · next a ha =>
      split at h
      · next b hb =>
        rcases hput acc a b hacc (hk x y (by simp) a ha) with hys | ⟨ys, hys, hD⟩ <;>
          rw [hys] at h
        · cases h
        simp only [
          entries_stuck_list hput (fun x' y' hm => hk x' y' (List.mem_cons_of_mem _ hm)) hD h]
      · next hb => simp only []
      · cases h
    · next ha => simp only []
    · cases h

theorem f2_length {R : Id → Value → Prop} : ∀ {ws : List Id} {vs : List Value},
    List.Forall₂ R ws vs → ws.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [f2_length h]

theorem forall2_snoc {R : Id → Value → Prop} {z : Id} {v : Value} : ∀ {ws : List Id}
    {vs : List Value}, List.Forall₂ R (ws ++ [z]) (vs ++ [v]) → List.Forall₂ R ws vs ∧ R z v
  | [], [], h => by cases h with | cons h _ => exact ⟨.nil, h⟩
  | [], _ :: vs, h => by
    cases h with | cons _ h => have := f2_length h; simp at this
  | _ :: ws, [], h => by
    cases h with | cons _ h => have := f2_length h; simp at this
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h1 h =>
    obtain ⟨h2, h3⟩ := forall2_snoc h
    exact ⟨.cons h1 h2, h3⟩

theorem map_vars {env env' : Env} {ps : List ExprPair} {d : Expr} {K V : Ty} {ws : List Id}
    {z : Id} {vs : List Value} (ht : env_types env = env_types env')
    (h : feval_listA A G O P fuel env (pairArgs ps ++ [d]) = .Ok vs)
    (hw : List.Forall₂ (fun x v => lookup_var (env_vars env') x = .Ok v) (ws ++ [z]) vs) :
    fevalA A G O P fuel env (.FiniteMap ps d K V) =
      fevalA A G O P fuel env' (.FiniteMap (pairVars ws) (.Variable z) K V) := by
  obtain ⟨vs1, vs2, rfl, h1, h2⟩ := list_append_ok h
  simp only [feval_listA] at h2
  split at h2
  · next dv hdv =>
    simp only [Result.Ok.injEq] at h2
    subst h2
    obtain ⟨hw1, hz⟩ := forall2_snoc hw
    simp only [fevalA, entries_vars h1 hw1, hdv, hz, ht]
  all_goals simp at h2

theorem feval_list_append {env : Env} {e : Expr} {v : Value} : ∀ {es : List Expr}
    {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
    fevalA A G O P fuel env e = .Ok v → feval_listA A G O P fuel env (es ++ [e]) = .Ok (vs ++ [v])
  | [], vs, h, he => by
    simp only [feval_listA, Result.Ok.injEq] at h; subst h
    simp only [List.nil_append, feval_listA, he, List.nil_append]
  | e1 :: es, vs, h, he => by
    simp only [feval_listA] at h
    split at h
    · next v1 hv1 =>
      split at h
      · next vs1 hvs1 =>
        cases h
        simp only [List.cons_append, feval_listA, hv1, feval_list_append hvs1 he]
      all_goals cases h
    all_goals cases h

theorem list_append_stuck {env : Env} {e : Expr} : ∀ {es : List Expr},
    feval_listA A G O P fuel env es = .Stuck →
    feval_listA A G O P fuel env (es ++ [e]) = .Stuck
  | [], h => by simp [feval_listA] at h
  | e1 :: es, h => by
    simp only [feval_listA] at h
    simp only [List.cons_append, feval_listA]
    split at h
    · next v1 hv1 =>
      split at h
      · cases h
      · next hs => simp only [list_append_stuck hs]
      · cases h
    · next hs => simp only []
    · cases h

theorem list_snoc_stuck {env : Env} {e : Expr} : ∀ {es : List Expr} {vs : List Value},
    feval_listA A G O P fuel env es = .Ok vs → fevalA A G O P fuel env e = .Stuck →
    feval_listA A G O P fuel env (es ++ [e]) = .Stuck
  | [], vs, h, he => by simp only [List.nil_append, feval_listA, he]
  | e1 :: es, vs, h, he => by
    simp only [feval_listA] at h
    split at h
    · next v1 hv1 =>
      split at h
      · next vs1 hvs1 => simp only [List.cons_append, feval_listA, hv1, list_snoc_stuck hvs1 he]
      all_goals cases h
    all_goals cases h

theorem map_stuck_list {env : Env} {ps : List ExprPair} {d : Expr} {K V : Ty} {D : Value → Prop}
    (hput : ∀ acc k v, (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → D k →
      Ran (map_put O P fuel acc k v) fun ys => ∀ a b, MapEntry.MapEntry a b ∈ ys → D a)
    (hk : ∀ x y, ExprPair.ExprPair x y ∈ ps → ∀ v, fevalA A G O P fuel env x = .Ok v → D v)
    (h : fevalA A G O P fuel env (.FiniteMap ps d K V) = .Stuck) :
    feval_listA A G O P fuel env (pairArgs ps ++ [d]) = .Stuck := by
  simp only [fevalA] at h
  split at h
  · next xs hxs =>
    obtain ⟨vs, hvs⟩ := entries_ok_list hxs
    split at h
    · cases h
    · next hd => exact list_snoc_stuck hvs hd
    · cases h
  · next hst =>
    exact list_append_stuck (entries_stuck_list hput hk (by simp) hst)
  · cases h

theorem map_ok_list {env : Env} {ps : List ExprPair} {d : Expr} {K V : Ty} {v : Value}
    (h : fevalA A G O P fuel env (.FiniteMap ps d K V) = .Ok v) :
    ∃ vs, feval_listA A G O P fuel env (pairArgs ps ++ [d]) = .Ok vs := by
  simp only [fevalA] at h
  split at h
  · next xs hxs =>
    split at h
    · next dv hdv =>
      obtain ⟨vs, hvs⟩ := entries_ok_list hxs
      exact ⟨vs ++ [dv], feval_list_append hvs hdv⟩
    all_goals cases h
  all_goals cases h

end Maps

/-! ## Sets of variables

A set of elements evaluates its elements in the order of `setArgs`; where they evaluate, the set
evaluates as the set of variables bound to their values (`setFillR`). -/

section Sets

variable {A : Asm} {fuel : Int} {D : Value → Prop}

theorem insert_all_D
    (hins : ∀ xs v, (∀ x ∈ xs, D x) → D v →
      Ran (set_insert O P fuel xs v) fun ys => ∀ y ∈ ys, D y) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, D x) → (∀ v ∈ vs, D v) →
      Ran (set_insert_all O P fuel xs vs) fun ys => ∀ y ∈ ys, D y
  | [], xs, hx, _ => .ok (by rw [set_insert_all]) hx
  | v :: vs, xs, hx, hv => by
    rcases hins xs v hx (hv v List.mem_cons_self) with h1 | ⟨ys, h1, h2⟩
    · exact .inl (by simp only [set_insert_all, h1])
    · have h3 := insert_all_D hins h2 (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      simpa only [set_insert_all, h1] using h3

theorem list_ok_mem {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_listA A G O P fuel env es = .Ok vs → ∀ v ∈ vs, ∃ x ∈ es, fevalA A G O P fuel env x = .Ok v
  | [], vs, h => by simp only [feval_listA, Result.Ok.injEq] at h; subst h; simp
  | e :: es, vs, h => by
    simp only [feval_listA] at h
    split at h
    · next v1 hv1 =>
      split at h
      · next vs1 hvs1 =>
        cases h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨e, by simp, hv1⟩
        · obtain ⟨x, hx, h⟩ := list_ok_mem hvs1 v hv
          exact ⟨x, by simp [hx], h⟩
      all_goals cases h
    all_goals cases h

theorem list_all_ok {env : Env} : ∀ {es : List Expr},
    (∀ x ∈ es, ∃ v, fevalA A G O P fuel env x = .Ok v) →
    ∃ vs, feval_listA A G O P fuel env es = .Ok vs
  | [], _ => ⟨[], by simp only [feval_listA]⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := h e (by simp)
    obtain ⟨vs, hvs⟩ := list_all_ok (es := es) (fun x hx => h x (by simp [hx]))
    exact ⟨v :: vs, by simp only [feval_listA, hv, hvs]⟩

theorem setA_ok' {env : Env} {t : Expr} {v : Value}
    (h : feval_setA A G O P fuel env t = .Ok v) :
    fevalA A G O P fuel env t = .Ok v ∧ ∃ B xs, v = .SetV B xs := by
  simp only [feval_setA] at h
  split at h
  · next w hw =>
    split at h
    · cases h; exact ⟨hw, _, _, rfl⟩
    · cases h
  all_goals cases h

theorem set_ok_list {env : Env} : ∀ {t : Expr} {es : List Expr} {w : Value},
    setArgs t = some es → fevalA A G O P fuel env t = .Ok w →
    ∃ vs, feval_listA A G O P fuel env es = .Ok vs
  | .FiniteSet es0 T, es, w, hs, h => by
    simp only [setArgs, Option.some.injEq] at hs
    subst hs
    simp only [fevalA] at h
    split at h
    · next vs hvs => exact ⟨vs, hvs⟩
    all_goals cases h
  | .SetAdd t a, es, w, hs, h => by
    simp only [setArgs, Option.map_eq_some_iff] at hs
    obtain ⟨es1, hs1, rfl⟩ := hs
    simp only [fevalA] at h
    split at h
    · next sv hsv =>
      split at h
      · next va hva =>
        obtain ⟨vs, hvs⟩ := set_ok_list hs1 (setA_ok' hsv).1
        exact ⟨vs ++ [va], feval_list_append hvs hva⟩
      all_goals cases h
    all_goals cases h
  | .Variable _, _, _, hs, _ => by simp [setArgs] at hs

theorem set_ok_D
    (hins : ∀ xs v, (∀ x ∈ xs, D x) → D v →
      Ran (set_insert O P fuel xs v) fun ys => ∀ y ∈ ys, D y) {env : Env} :
    ∀ {t : Expr} {es : List Expr} {w : Value}, setArgs t = some es →
      (∀ x ∈ es, ∀ v, fevalA A G O P fuel env x = .Ok v → D v) →
      fevalA A G O P fuel env t = .Ok w → ∃ B xs, w = .SetV B xs ∧ ∀ x ∈ xs, D x
  | .FiniteSet es0 T, es, w, hs, hd, h => by
    simp only [setArgs, Option.some.injEq] at hs
    subst hs
    simp only [fevalA] at h
    split at h
    · next vs hvs =>
      rcases insert_all_D hins (xs := []) (vs := vs) (by simp)
        (fun v hv => by
          obtain ⟨x, hx, hxv⟩ := list_ok_mem hvs v hv
          exact hd x hx v hxv) with hys | ⟨ys, hys, hD⟩ <;> rw [hys] at h <;> cases h
      exact ⟨_, _, rfl, hD⟩
    all_goals cases h
  | .SetAdd t a, es, w, hs, hd, h => by
    simp only [setArgs, Option.map_eq_some_iff] at hs
    obtain ⟨es1, hs1, rfl⟩ := hs
    simp only [fevalA] at h
    split at h
    · next sv hsv =>
      obtain ⟨ht, -⟩ := setA_ok' hsv
      obtain ⟨B, xs, rfl, hxs⟩ :=
        set_ok_D hins hs1 (fun x hx v hv => hd x (by simp [hx]) v hv) ht
      split at h
      · next va hva =>
        rcases hins xs va hxs (hd a (by simp) va hva) with hys | ⟨ys, hys, hD⟩ <;>
          simp only [set_elems, hys] at h <;> cases h
        exact ⟨B, ys, rfl, hD⟩
      all_goals cases h
    all_goals cases h
  | .Variable _, _, _, hs, _, _ => by simp [setArgs] at hs

theorem set_stuck_list
    (hins : ∀ xs v, (∀ x ∈ xs, D x) → D v →
      Ran (set_insert O P fuel xs v) fun ys => ∀ y ∈ ys, D y) {env : Env} :
    ∀ {t : Expr} {es : List Expr}, setArgs t = some es →
      (∀ x ∈ es, ∀ v, fevalA A G O P fuel env x = .Ok v → D v) →
      fevalA A G O P fuel env t = .Stuck → feval_listA A G O P fuel env es = .Stuck
  | .FiniteSet es0 T, es, hs, hd, h => by
    simp only [setArgs, Option.some.injEq] at hs
    subst hs
    simp only [fevalA] at h
    split at h
    · next vs hvs =>
      rcases insert_all_D hins (xs := []) (vs := vs) (by simp)
        (fun v hv => by
          obtain ⟨x, hx, hxv⟩ := list_ok_mem hvs v hv
          exact hd x hx v hxv) with hys | ⟨ys, hys, -⟩ <;> rw [hys] at h <;> cases h
    · next hst => exact hst
    · cases h
  | .SetAdd t a, es, hs, hd, h => by
    simp only [setArgs, Option.map_eq_some_iff] at hs
    obtain ⟨es1, hs1, rfl⟩ := hs
    have hd1 : ∀ x ∈ es1, ∀ v, fevalA A G O P fuel env x = .Ok v → D v :=
      fun x hx v hv => hd x (by simp [hx]) v hv
    simp only [fevalA] at h
    split at h
    · next sv hsv =>
      obtain ⟨ht, -⟩ := setA_ok' hsv
      obtain ⟨B, xs, rfl, hxs⟩ := set_ok_D hins hs1 hd1 ht
      obtain ⟨vs1, hvs1⟩ := set_ok_list hs1 ht
      split at h
      · next va hva =>
        rcases hins xs va hxs (hd a (by simp) va hva) with hys | ⟨ys, hys, -⟩ <;>
          simp only [set_elems, hys] at h <;> cases h
      · next hst => exact list_snoc_stuck hvs1 hst
      · cases h
    · next hst =>
      simp only [feval_setA] at hst
      split at hst
      · next w hw =>
        obtain ⟨B, xs, rfl, -⟩ := set_ok_D hins hs1 hd1 hw
        simp at hst
      · next hw => exact list_append_stuck (set_stuck_list hins hs1 hd1 hw)
      · cases hst
    · cases h
  | .Variable _, _, hs, _, _ => by simp [setArgs] at hs

theorem forall2_snoc_inv {R : Id → Value → Prop} {v : Value} : ∀ {xs : List Id}
    {vs : List Value}, List.Forall₂ R xs (vs ++ [v]) →
    ∃ xs1 x, xs = xs1 ++ [x] ∧ List.Forall₂ R xs1 vs ∧ R x v
  | [], vs, h => by have := f2_length h; simp at this
  | x :: xs, [], h => by
    cases h with
    | cons h hr =>
    cases hr
    exact ⟨[], x, rfl, .nil, h⟩
  | x :: xs, w :: vs, h => by
    cases h with
    | cons h hr =>
    obtain ⟨xs1, y, rfl, h1, h2⟩ := forall2_snoc_inv hr
    exact ⟨x :: xs1, y, rfl, .cons h h1, h2⟩

theorem set_vars {tys : List TypeBinding} {l : List Binding} {tys' : List TypeBinding}
    {V : List Binding} (ht : tys = tys') :
    ∀ {t : Expr} {es : List Expr} {xs : List Id} {vs : List Value}, setArgs t = some es →
      feval_listA A G O P fuel (.Env tys l) es = .Ok vs →
      List.Forall₂ (fun x v => lookup_var V x = .Ok v) xs vs →
      fevalA A G O P fuel (.Env tys l) t = fevalA A G O P fuel (.Env tys' V) (setFillR t xs.reverse)
  | .FiniteSet es0 T, es, xs, vs, hs, h, hw => by
    simp only [setArgs, Option.some.injEq] at hs
    subst hs ht
    simp only [setFillR, List.reverse_reverse, fevalA, h, vars_eval hw, env_types]
  | .SetAdd t a, es, xs, vs, hs, h, hw => by
    simp only [setArgs, Option.map_eq_some_iff] at hs
    obtain ⟨es1, hs1, rfl⟩ := hs
    obtain ⟨vs1, vs2, rfl, h1, h2⟩ := list_append_ok h
    simp only [feval_listA] at h2
    split at h2
    · next va hva =>
      simp only [Result.Ok.injEq] at h2
      subst h2
      obtain ⟨xs1, xa, rfl, hw1, hxa⟩ := forall2_snoc_inv hw
      have ih := set_vars ht hs1 h1 hw1
      have hset : feval_setA A G O P fuel (.Env tys l) t =
          feval_setA A G O P fuel (.Env tys' V) (setFillR t xs1.reverse) := by
        simp only [feval_setA, ih]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, setFillR]
      simp only [fevalA, hset, hva, env_vars, hxa]
    all_goals simp at h2
  | .Variable _, _, _, _, hs, _, _ => by simp [setArgs] at hs

end Sets

end Inox.Lowered
