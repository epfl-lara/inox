/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.QEquiv
public import Inox.Quotient.Derive
import all Inox.Semantics

@[expose] public section


/-!
# Equivalent code has the same types

The semantics identifies closures that are the same up to the names of their variables, with
equivalent values for those that they capture (`equiv_value`). `J` gives the expressions that match
in this way the same types (`j_pair`), in contexts that give the variables that the match pairs the
same types. A variable may be paired with several, whose types it then has all, by `ST.both`.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.QEquiv (cv_expr pairs_if_iff join_iff)

theorem ST.Proj.trans {T U V : ST} (h : T.Proj U) (h' : U.Proj V) : T.Proj V := by
  induction h with
  | refl => exact h'
  | left _ ih => exact .left (ih h')
  | right _ ih => exact .right (ih h')

/-- The variables that `rho` pairs have the types of `Γ` in `Γ'`, as do those that it leaves free
that are among `ps`. -/
def CtxP (rho ps : List IdPair) (Γ Γ' : List (Id × ST)) : Prop :=
  ∀ x y qs, pair_var rho x y = some qs → (∀ q ∈ qs, q ∈ ps) → ∀ T, look Γ x = some T →
    ∃ S, look Γ' y = some S ∧ S.Proj T

section
variable {rho ps : List IdPair} {Γ Γ' : List (Id × ST)}

theorem CtxP.mono {ps' : List IdPair} (h : CtxP rho ps Γ Γ') (hs : ∀ q ∈ ps', q ∈ ps) :
    CtxP rho ps' Γ Γ' :=
  fun x y qs hq hm => h x y qs hq fun q hq => hs q (hm q hq)

theorem CtxP.cons (h : CtxP rho ps Γ Γ') (x y : Id) (T : ST) :
    CtxP (.IdPair x y :: rho) ps ((x, T) :: Γ) ((y, T) :: Γ') := by
  intro x' y' qs hq hm U hU
  simp only [pair_var] at hq
  simp only [look] at hU ⊢
  split at hq
  · next hx =>
    obtain ⟨hy, -⟩ := pairs_if_iff.1 hq
    simp only [decide_eq_true_eq] at hy
    simp only [hx, ite_true] at hU
    exact ⟨T, by simp [hy], by cases hU; exact .refl⟩
  · next hx =>
    simp only [hx, ite_false] at hU
    split at hq
    · cases hq
    · next hy => simp only [hy, ite_false]; exact h x' y' qs hq hm U hU

theorem CtxP.binds : ∀ {as bs : List Param} {Ts : List ST}, as.length = bs.length →
    Ts.length = as.length → CtxP rho ps Γ Γ' →
      CtxP (bind_pairs as bs rho) ps ((param_ids as).zip Ts ++ Γ) ((param_ids bs).zip Ts ++ Γ')
  | [], [], _, _, _, h => by simpa [bind_pairs, param_ids] using h
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | .Param x _ :: as, .Param y _ :: bs, [], _, ht, _ => by simp at ht
  | .Param x _ :: as, .Param y _ :: bs, T :: Ts, hl, ht, h => by
    simp only [bind_pairs, param_ids, List.zip_cons_cons, List.cons_append]
    exact (CtxP.binds (by simpa using hl) (by simpa using ht) h).cons x y T
end

/-- The rules give the functions the same types at type arguments that match, and quantifiers that
match the same types of parameters. -/
structure Rules.Stable (D : Rules) (P : Program) : Prop where
  body : ∀ {f g xs params ptypes r body tys tys' rho ps tps tps' Ts U},
    lookup_fun (funs P) f = .Ok (.FunDef g xs params ptypes r body) →
      pair_types tys tys' rho tps tps' = some ps → D.Body f (bind_types xs tps tys) Ts U →
        D.Body f (bind_types xs tps' tys') Ts U
  law : ∀ {f g xs params ptypes r body tys tys' rho ps tps tps' Ts U},
    lookup_fun (funs P) f = .Ok (.FunDef g xs params ptypes r body) →
      pair_types tys tys' rho tps tps' = some ps → D.Law f (bind_types xs tps tys) Ts U →
        D.Law f (bind_types xs tps' tys') Ts U
  bnd : ∀ {tys tys' rho ps as bs Γ Γ' Ts}, pair_params tys tys' rho as bs = some ps →
    CtxP rho ps Γ Γ' → D.Bnd tys Γ as Ts → D.Bnd tys' Γ' bs Ts
  /-- No template satisfies a law. Two variables that match the same one hold equivalent values, but
  have types on their own, and a template may need that they hold the same representation. -/
  exp : ∀ {t Ts U}, ¬ D.Exp t Ts U
  /-- The function values that are related to themselves whatever their code are so as their
  class. -/
  fn : ∀ {Ts U v w}, D.Fn Ts U v → equiv_value v w = true → D.Fn Ts U w

section
variable {ta tb : List TypeBinding} {rho : List IdPair}

/-- The expressions of lists that match do, position by position. -/
theorem pair_exprs_at : ∀ {es fs : List Expr} {ps : List IdPair},
    pair_exprs ta tb rho es fs = some ps → es.length = fs.length ∧
      ∀ (i : Nat) f, fs[i]? = some f → ∃ e qs, es[i]? = some e ∧
        pair_expr ta tb rho e f = some qs ∧ ∀ q ∈ qs, q ∈ ps
  | [], [], _, _ => ⟨rfl, fun i f h => by simp at h⟩
  | [], _ :: _, _, h => by simp [pair_exprs] at h
  | _ :: _, [], _, h => by simp [pair_exprs] at h
  | a :: es, b :: fs, ps, h => by
    simp only [pair_exprs, join_iff] at h
    obtain ⟨xs, ys, h1, h2, rfl⟩ := h
    obtain ⟨hl, h3⟩ := pair_exprs_at h2
    refine ⟨by simp [hl], fun i f hi => ?_⟩
    cases i with
    | zero => simp at hi; subst hi; exact ⟨a, xs, rfl, h1, fun q hq => by simp [hq]⟩
    | succ i =>
      obtain ⟨e, qs, e1, e2, e3⟩ := h3 i f (by simpa using hi)
      exact ⟨e, qs, by simpa using e1, e2, fun q hq => by simp [e3 q hq]⟩

theorem pair_entries_mem : ∀ {es fs : List ExprPair} {ps : List IdPair},
    pair_entries ta tb rho es fs = some ps → ∀ c d, ExprPair.ExprPair c d ∈ fs →
      ∃ a b xs ys, ExprPair.ExprPair a b ∈ es ∧ pair_expr ta tb rho a c = some xs ∧
        pair_expr ta tb rho b d = some ys ∧ (∀ q ∈ xs, q ∈ ps) ∧ ∀ q ∈ ys, q ∈ ps
  | [], [], _, _, _, _, hm => by cases hm
  | [], _ :: _, _, h, _, _, _ => by simp [pair_entries] at h
  | .ExprPair _ _ :: _, [], _, h, _, _, _ => by simp [pair_entries] at h
  | .ExprPair a b :: es, .ExprPair a' b' :: fs, ps, h, c, d, hm => by
    simp only [pair_entries, join_iff] at h
    obtain ⟨zs, ws, ⟨xs, ys, h1, h2, rfl⟩, h3, rfl⟩ := h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      exact ⟨a, b, xs, ys, .head _, h1, h2, fun q hq => by simp [hq], fun q hq => by simp [hq]⟩
    · obtain ⟨a, b, xs, ys, e1, e2, e3, e4, e5⟩ := pair_entries_mem h3 c d hm
      exact ⟨a, b, xs, ys, .tail _ e1, e2, e3, fun q hq => by simp [e4 q hq],
        fun q hq => by simp [e5 q hq]⟩
end

section
variable {D : Rules} {O : Oracle} {P : Program} {ta tb : List TypeBinding} {rho ps : List IdPair}
  {Γ Γ' : List (Id × ST)}

theorem CtxP.captures {e f : Expr} (h : pair_expr ta tb rho e f = some ps)
    (hc : CtxP rho ps Γ Γ') (H : Captures D Γ e) : Captures D Γ' f := by
  intro y hy
  obtain ⟨x, qs, h1, h2, h3⟩ := (cv_expr h).2 y hy
  obtain ⟨T, U, hT, hU, hC⟩ := H x h3
  obtain ⟨S, hS, hP⟩ := hc x y qs h1 h2 T hT
  exact ⟨S, U, hS, hP.trans hU, hC⟩

variable (hO : O.SoundRest)

include hO in
theorem tag_pair {tps tps' : List Ty} (h : pair_types ta tb rho tps tps' = some ps) :
    tag O ta tps = tag O tb tps' := QEquiv.resolve_all_pair hO h

theorem sigAt_pair (hS : D.Stable P) {f : Id} {tps tps' : List Ty} {Ts : List ST} {U : ST}
    (h : pair_types ta tb rho tps tps' = some ps) :
    SigAt D P ta f tps Ts U → SigAt D P tb f tps' Ts U
  | ⟨_, _, _, _, _, _, hf, hB⟩ => ⟨_, _, _, _, _, _, hf, hB.imp (hS.body hf h) (hS.law hf h)⟩

theorem invOk_pair (hS : D.Stable P) {c : Id} {tps tps' : List Ty} {T : ST}
    (h : pair_types ta tb rho tps tps' = some ps) (H : InvOk D P ta c tps T) :
    InvOk D P tb c tps' T :=
  fun k s fs n tparams inv eq hk hs =>
    let ⟨U, h1, h2⟩ := H k s fs n tparams inv eq hk hs
    ⟨U, sigAt_pair hS h h1, h2⟩

/-- The parts of an expression that matches, from the match `h`. -/
macro "match_inv " h:ident : tactic => `(tactic| (
  unfold pair_expr at $h:ident
  split at $h:ident
  all_goals try (cases $h:ident; done)
  all_goals try simp only [join_iff, pairs_if_iff, decide_eq_true_eq] at $h:ident
  all_goals (try casesm* ∃ _, _, _ ∧ _)
  all_goals subst_vars))

theorem lit_pair {e f : Expr} {k : Kind} (h : pair_expr ta tb rho e f = some ps)
    (hk : litKind e = some k) : litKind f = some k := by
  cases e <;> simp only [litKind, reduceCtorEq] at hk <;> match_inv h <;> exact hk

/-- Some match of `a` and `b` is part of `ps`. -/
def Part1 (ta tb : List TypeBinding) (rho ps : List IdPair) (a b : Expr) : Prop :=
  ∃ qs, pair_expr ta tb rho a b = some qs ∧ ∀ q ∈ qs, q ∈ ps

theorem op1_pair {op : Expr → Expr} {k : Kind → Kind} (h : SOp1 op k) {a f : Expr}
    (hp : pair_expr ta tb rho (op a) f = some ps) : ∃ b, f = op b ∧ Part1 ta tb rho ps a b := by
  cases h <;> match_inv hp <;> exact ⟨_, rfl, _, by assumption, by simp_all⟩

theorem op2_pair {op : Expr → Expr → Expr} {k : Kind → Kind → Kind} (h : SOp2 op k) {a b f : Expr}
    (hp : pair_expr ta tb rho (op a b) f = some ps) :
    ∃ a' b', f = op a' b' ∧ Part1 ta tb rho ps a a' ∧ Part1 ta tb rho ps b b' := by
  cases h <;> match_inv hp <;>
    exact ⟨_, _, rfl, ⟨_, by assumption, by simp_all⟩, _, by assumption, by simp_all⟩

theorem op3_pair {op : Expr → Expr → Expr → Expr} {k : Kind → Kind → Kind → Kind} (h : SOp3 op k)
    {a b c f : Expr} (hp : pair_expr ta tb rho (op a b c) f = some ps) :
    ∃ a' b' c', f = op a' b' c' ∧ Part1 ta tb rho ps a a' ∧ Part1 ta tb rho ps b b' ∧
      Part1 ta tb rho ps c c' := by
  cases h <;> match_inv hp <;>
    exact ⟨_, _, _, rfl, ⟨_, by assumption, by simp_all⟩, ⟨_, by assumption, by simp_all⟩,
      _, by assumption, by simp_all⟩

/-- What the induction gives of an expression of the type `T`. -/
def PairJ (D : Rules) (O : Oracle) (P : Program) (ta tb : List TypeBinding) (Γ : List (Id × ST))
    (e : Expr) (T : ST) : Prop :=
  ∀ {f : Expr} {rho ps : List IdPair} {Γ' : List (Id × ST)},
    pair_expr ta tb rho e f = some ps → CtxP rho ps Γ Γ' → J D O P tb Γ' f T

theorem jl_pair {es fs : List Expr} {Ts : List ST} (h : pair_exprs ta tb rho es fs = some ps)
    (hc : CtxP rho ps Γ Γ') (hl : es.length = Ts.length)
    (H : ∀ p ∈ es.zip Ts, PairJ D O P ta tb Γ p.1 p.2) :
    fs.length = Ts.length ∧ ∀ p ∈ fs.zip Ts, J D O P tb Γ' p.1 p.2 := by
  obtain ⟨h1, h2⟩ := pair_exprs_at h
  refine ⟨h1.symm.trans hl, fun p hp => ?_⟩
  obtain ⟨i, a, b⟩ := mem_zip_iff.1 hp
  obtain ⟨e, qs, c, d, m⟩ := h2 i _ a
  exact H (e, p.2) (mem_zip_iff.2 ⟨i, c, b⟩) d (hc.mono m)

theorem jm_pair {es fs : List Expr} {T : Expr → ST} (h : pair_exprs ta tb rho es fs = some ps)
    (hc : CtxP rho ps Γ Γ') (H : ∀ e ∈ es, PairJ D O P ta tb Γ e (T e)) :
    ∀ f ∈ fs, ∃ e ∈ es, J D O P tb Γ' f (T e) := by
  intro f hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  obtain ⟨e, qs, c, d, m⟩ := (pair_exprs_at h).2 i f hi
  have hm := List.mem_iff_getElem?.2 ⟨i, c⟩
  exact ⟨e, hm, H e hm d (hc.mono m)⟩

/-- The types of propositions that match. -/
theorem jt_pair {es fs : List Expr} {T : Expr → ST} (h : pair_exprs ta tb rho es fs = some ps)
    (hc : CtxP rho ps Γ Γ') (hT : ∀ e ∈ es, (T e).Truthy)
    (H : ∀ e ∈ es, PairJ D O P ta tb Γ e (T e)) :
    ∃ U : Expr → ST, (∀ f ∈ fs, (U f).Truthy) ∧ ∀ f ∈ fs, J D O P tb Γ' f (U f) := by
  classical
  have key : ∀ f, ∃ U : ST, f ∈ fs → U.Truthy ∧ J D O P tb Γ' f U := fun f => by
    by_cases hf : f ∈ fs
    · obtain ⟨e, he, h⟩ := jm_pair h hc H f hf
      exact ⟨T e, fun _ => ⟨hT e he, h⟩⟩
    · exact ⟨.bool, fun h => absurd h hf⟩
  exact ⟨fun f => (key f).choose, fun f hf => ((key f).choose_spec hf).1,
    fun f hf => ((key f).choose_spec hf).2⟩

theorem j1_pair {e : Expr} {fs : List Expr} (h : pair_exprs ta tb rho [e] fs = some ps) :
    ∃ b, fs = [b] ∧ Part1 ta tb rho ps e b := by
  obtain ⟨h1, h2⟩ := pair_exprs_at h
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h1.symm
  obtain ⟨a, qs, e1, e2, e3⟩ := h2 0 b rfl
  simp at e1; subst e1
  exact ⟨b, rfl, qs, e2, e3⟩

theorem jk_pair {es fs : List ExprPair} {T U : ST} (h : pair_entries ta tb rho es fs = some ps)
    (hc : CtxP rho ps Γ Γ') (H : ∀ k v, ExprPair.ExprPair k v ∈ es → PairJ D O P ta tb Γ k T)
    (H' : ∀ k v, ExprPair.ExprPair k v ∈ es → PairJ D O P ta tb Γ v U) :
    (∀ k v, ExprPair.ExprPair k v ∈ fs → J D O P tb Γ' k T) ∧
      ∀ k v, ExprPair.ExprPair k v ∈ fs → J D O P tb Γ' v U := by
  constructor <;> intro k v m <;>
    obtain ⟨a, b, xs, ys, h1, h2, h3, m1, m2⟩ := pair_entries_mem h k v m
  · exact H a b h1 h2 (hc.mono m1)
  · exact H' a b h1 h3 (hc.mono m2)

/-- The parts of the match `ps` are those of `hc`. -/
macro "parts " hc:ident : term => `(CtxP.mono $hc fun q hq => by simp_all)

/-- Expressions that match have the same types, in contexts that give the variables that the match
pairs the same types. -/
theorem j_pair (hO : O.SoundRest) (hS : D.Stable P) {e : Expr} {T : ST} (hj : J D O P ta Γ e T) :
    PairJ D O P ta tb Γ e T := by
  induction hj with
  | lit h => intro f rho ps Γ' hp _; exact .lit (lit_pair hp h)
  | tupS _ ih => intro f rho ps Γ' hp hc; exact .tupS (ih hp hc)
  | tupU _ ih => intro f rho ps Γ' hp hc; exact .tupU (ih hp hc)
  | adtW _ ih => intro f rho ps Γ' hp hc; exact .adtW (ih hp hc)
  | adtS _ h ih => intro f rho ps Γ' hp hc; exact .adtS (ih hp hc) h
  | adtU _ h ih => intro f rho ps Γ' hp hc; exact .adtU (ih hp hc) h
  | same _ h ih => intro f rho ps Γ' hp hc; exact .same (ih hp hc) h
  | mapS _ ih => intro f rho ps Γ' hp hc; exact .mapS (ih hp hc)
  | mapU _ ih => intro f rho ps Γ' hp hc; exact .mapU (ih hp hc)
  | op1 h _ ih =>
    intro f rho ps Γ' hp hc
    obtain ⟨_, rfl, _, h1, m1⟩ := op1_pair h hp
    exact .op1 h (ih h1 (hc.mono m1))
  | op2 h _ _ iha ihb =>
    intro f rho ps Γ' hp hc
    obtain ⟨_, _, rfl, ⟨_, h1, m1⟩, _, h2, m2⟩ := op2_pair h hp
    exact .op2 h (iha h1 (hc.mono m1)) (ihb h2 (hc.mono m2))
  | op3 h _ _ _ iha ihb ihc =>
    intro f rho ps Γ' hp hc
    obtain ⟨_, _, _, rfl, ⟨_, h1, m1⟩, ⟨_, h2, m2⟩, _, h3, m3⟩ := op3_pair h hp
    exact .op3 h (iha h1 (hc.mono m1)) (ihb h2 (hc.mono m2)) (ihc h3 (hc.mono m3))
  | var hx hP =>
    intro f rho ps Γ' hp hc
    match_inv hp
    obtain ⟨S, hS, h⟩ := hc _ _ _ hp (fun q hq => hq) _ hx
    exact .var hS (h.trans hP)
  | err => intro f rho ps Γ' hp hc; match_inv hp; exact .err
  | let_ _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .let_ (iha (by assumption) (parts hc)) (ihb (by assumption) (CtxP.cons (parts hc) _ _ _))
  | ite _ _ _ iha ihb ihc =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .ite (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
      (ihc (by assumption) (parts hc))
  | mapPut _ _ _ iha ihb ihc =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .mapPut (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
      (ihc (by assumption) (parts hc))
  | mapMerge _ _ _ iha ihb ihc =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .mapMerge (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
      (ihc (by assumption) (parts hc))
  | assume _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .assume (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | implies _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .implies (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | eq _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .eq (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setAdd _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setAdd (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setMem _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setMem (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setSub _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setSub (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setInter _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setInter (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setUnion _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setUnion (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | setDiff _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .setDiff (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | bagAdd _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .bagAdd (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | bagMul _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .bagMul (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | bagInter _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .bagInter (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | bagUnion _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .bagUnion (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | bagDiff _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .bagDiff (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | mapGet _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .mapGet (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
  | and _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .and fun f hf => (jm_pair (T := fun _ => .bool) hp hc ih f hf).elim fun _ h => h.2
  | or _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .or fun f hf => (jm_pair (T := fun _ => .bool) hp hc ih f hf).elim fun _ h => h.2
  | fma _ _ _ _ iha ihb ihc ihd =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .fma (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))
      (ihc (by assumption) (parts hc)) (ihd (by assumption) (parts hc))
  | tuple hl _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h1, h2⟩ := jl_pair hp hc hl ih
    exact .tuple h1 h2
  | proj _ h1 h2 ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .proj (ih (by assumption) (parts hc)) h1 h2
  | isCtor _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .isCtor (ih (by assumption) (parts hc))
  | field _ h ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .field (ih (by assumption) (parts hc)) h
  | sel _ h ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .sel (ih (by assumption) (parts hc)) h
  | ctor h1 h2 h3 hl _ hi ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    have ht := tag_pair hO ‹pair_types _ _ _ _ _ = some _›
    obtain ⟨h4, h5⟩ := jl_pair ‹pair_exprs _ _ _ _ _ = some _› (parts hc) hl ih
    rw [ht] at h3 hi ⊢
    exact .ctor h1 h2 h3 h4 h5 (invOk_pair hS ‹pair_types _ _ _ _ _ = some _› hi)
  | abs h1 h2 _ hi ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    have ht := tag_pair hO ‹pair_types _ _ _ _ _ = some _›
    obtain ⟨b, rfl, qs, h3, m⟩ := j1_pair ‹pair_exprs _ _ _ _ _ = some _›
    have hb := ih h3 (hc.mono fun q hq => by have := m q hq; simp_all)
    rw [ht] at hb hi ⊢
    exact .abs h1 h2 hb (invOk_pair hS ‹pair_types _ _ _ _ _ = some _› hi)
  | ctorR h3 hl _ hi ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    have ht := tag_pair hO ‹pair_types _ _ _ _ _ = some _›
    obtain ⟨h4, h5⟩ := jl_pair ‹pair_exprs _ _ _ _ _ = some _› (parts hc) hl ih
    rw [ht] at h3 hi ⊢
    exact .ctorR h3 h4 h5 (invOk_pair hS ‹pair_types _ _ _ _ _ = some _› hi)
  | read h1 _ h2 ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨b, rfl, qs, h3, m⟩ := j1_pair ‹pair_exprs _ _ _ _ _ = some _›
    exact .read h1 (ih h3 (hc.mono fun q hq => by have := m q hq; simp_all)) h2
  | call hs hl _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h4, h5⟩ := jl_pair ‹pair_exprs _ _ _ _ _ = some _› (parts hc) hl ih
    exact .call (sigAt_pair hS ‹pair_types _ _ _ _ _ = some _› hs) h4 h5
  | uninterp hI hl _ ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h4, h5⟩ := jl_pair ‹pair_exprs _ _ _ _ _ = some _› (parts hc) hl ih
    rw [tag_pair hO ‹pair_types _ _ _ _ _ = some _›] at hI
    exact .uninterp hI h4 h5
  | app hn _ hl _ ihf ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h4, h5⟩ := jl_pair ‹pair_exprs _ _ _ _ _ = some _› (parts hc) hl ih
    exact .app hn (ihf ‹pair_expr _ _ _ _ _ = some _› (parts hc)) h4 h5
  | lam hx hl _ ih =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    have hq := Equivalent.pair_params_length ‹pair_params _ _ _ _ _ = some _›
    exact .lam (hc.captures h0 hx) (hl.trans hq)
      (ih ‹pair_expr _ _ _ _ _ = some _› (CtxP.binds hq hl (parts hc)))
  | forall_ hx hB hl hU _ ih =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    have hq := Equivalent.pair_params_length ‹pair_params _ _ _ _ _ = some _›
    exact .forall_ (hc.captures h0 hx)
      (hS.bnd ‹pair_params _ _ _ _ _ = some _› (parts hc) hB) (hl.trans hq) hU
      (ih ‹pair_expr _ _ _ _ _ = some _› (CtxP.binds hq hl (parts hc)))
  | exp hE => exact absurd hE hS.exp
  | setLit _ hk ih =>
    intro f rho ps Γ' hp hc; match_inv hp
    refine .setLit ?_ (by
      rw [tag_single hO] at hk ⊢
      simp only [List.mem_singleton, forall_eq] at hk ⊢
      rw [← QEquiv.resolve_pair hO ‹pair_type _ _ _ _ _ = some _›]; exact hk)
    exact fun f hf => (jm_pair (T := fun _ => _) ‹pair_exprs _ _ _ _ _ = some _›
      (parts hc) ih f hf).elim fun _ h => h.2
  | bagLit _ _ ihk ihv =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h1, h2⟩ := jk_pair ‹pair_entries _ _ _ _ _ = some _› (parts hc) ihk ihv
    exact .bagLit h1 h2
  | mapLit _ _ _ hk ihk ihv ihd =>
    intro f rho ps Γ' hp hc; match_inv hp
    obtain ⟨h1, h2⟩ := jk_pair ‹pair_entries _ _ _ _ _ = some _› (parts hc) ihk ihv
    refine .mapLit h1 h2 (ihd ‹pair_expr _ _ _ _ _ = some _› (parts hc)) ?_
    rw [tag_single hO] at hk ⊢
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hk ⊢
    rw [← QEquiv.resolve_pair hO ‹pair_type _ _ _ _ _ = some _›]
    exact hk
  | all T hx hT _ ih =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    obtain ⟨U, h1, h2⟩ := jt_pair hp hc hT ih
    exact .all U (hc.captures h0 hx) h1 h2
  | any T hx hT _ ih =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    obtain ⟨U, h1, h2⟩ := jt_pair hp hc hT ih
    exact .any U (hc.captures h0 hx) h1 h2
  | pnot hx hT _ ih =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    exact .pnot (hc.captures h0 hx) hT (ih hp hc)
  | pimp hx hT hU _ _ iha ihb =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    exact .pimp (hc.captures h0 hx) hT hU (iha (by assumption) (parts hc))
      (ihb (by assumption) (parts hc))
  | peq hx hT hU _ _ iha ihb =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    exact .peq (hc.captures h0 hx) hT hU (iha (by assumption) (parts hc))
      (ihb (by assumption) (parts hc))
  | pif hx hT hU hV _ _ _ iha ihb ihc =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    exact .pif (hc.captures h0 hx) hT hU hV (iha (by assumption) (parts hc))
      (ihb (by assumption) (parts hc)) (ihc (by assumption) (parts hc))
  | ext hx hE _ _ iha ihb =>
    intro f rho ps Γ' hp hc
    have h0 := hp
    match_inv hp
    exact .ext (hc.captures h0 hx) hE (iha (by assumption) (parts hc))
      (ihb (by assumption) (parts hc))
  | passume hT _ _ iha ihb =>
    intro f rho ps Γ' hp hc; match_inv hp
    exact .passume hT (iha (by assumption) (parts hc)) (ihb (by assumption) (parts hc))

end

/-! ## The variables of matching closures -/

/-- The types that the variables paired with `y` have in `Γ`, all at once. -/
def pairedT (Γ : List (Id × ST)) (y : Id) : List IdPair → Option ST
  | [] => none
  | .IdPair a b :: r => if b = y then
      match look Γ a, pairedT Γ y r with
      | some T, some U => some (.both T U)
      | some T, none => some T
      | none, o => o
    else pairedT Γ y r

theorem pairedT_proj {Γ : List (Id × ST)} {x y : Id} {T : ST} (hx : look Γ x = some T) :
    ∀ {ps : List IdPair}, IdPair.IdPair x y ∈ ps → ∃ S, pairedT Γ y ps = some S ∧ S.Proj T
  | .IdPair a b :: r, h => by
    rw [pairedT]
    rcases List.mem_cons.1 h with e | h
    · cases e
      simp only [ite_true, hx]
      split
      · next e _ => cases e; exact ⟨_, rfl, .left .refl⟩
      · next e _ => cases e; exact ⟨_, rfl, .refl⟩
      · next e => cases e
    · obtain ⟨S, hS, hP⟩ := pairedT_proj hx h
      split
      · rw [hS]
        split
        · next e => cases e; exact ⟨_, rfl, .right hP⟩
        · next e => cases e
        · exact ⟨S, rfl, hP⟩
      · exact ⟨S, hS, hP⟩

/-- The context of a closure that matches one that has the context `Γ`, by the pairs `ps`. -/
def pairedΓ (Γ : List (Id × ST)) (ps : List IdPair) : List IdPair → List (Id × ST)
  | [] => []
  | .IdPair _ b :: r => match pairedT Γ b ps with
    | some S => (b, S) :: pairedΓ Γ ps r
    | none => pairedΓ Γ ps r

theorem look_pairedΓ {Γ : List (Id × ST)} {ps : List IdPair} {y : Id} {S : ST} :
    ∀ {r : List IdPair}, look (pairedΓ Γ ps r) y = some S → pairedT Γ y ps = some S
  | [], h => by simp [pairedΓ, look] at h
  | .IdPair _ b :: r, h => by
    rw [pairedΓ] at h
    split at h
    · next e =>
      rw [look] at h
      split at h
      · next h1 => cases h; rw [h1]; exact e
      · exact look_pairedΓ h
    · exact look_pairedΓ h

theorem pairedΓ_look {Γ : List (Id × ST)} {ps : List IdPair} {x y : Id} {S : ST}
    (hS : pairedT Γ y ps = some S) :
    ∀ {r : List IdPair}, IdPair.IdPair x y ∈ r → look (pairedΓ Γ ps r) y = some S
  | .IdPair _ b :: r, h => by
    rw [pairedΓ]
    rcases List.mem_cons.1 h with e | h
    · cases e; rw [hS]; simp [look]
    · split
      · next e =>
        rw [look]
        split
        · next h1 => rw [← h1, hS] at e; cases e; rfl
        · exact pairedΓ_look hS h
      · exact pairedΓ_look hS h

theorem ctxP_paired (Γ : List (Id × ST)) (ps : List IdPair) :
    CtxP [] ps Γ (pairedΓ Γ ps ps) := by
  intro x y qs hq hm T hT
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have hxy := hm _ List.mem_cons_self
  obtain ⟨S, hS, hP⟩ := pairedT_proj hT hxy
  exact ⟨S, pairedΓ_look hS hxy, hP⟩

/-! ## Equivalent values are related to themselves alike -/

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop}

section
variable (hR : O.Respects)
include hR

omit hR in
/-- Values of the types that `Γ` gives to the variables that are paired with `y`. -/
theorem r_paired {Γ : List (Id × ST)} {y : Id} {w : Value} : ∀ {ps : List IdPair} {S : ST},
    (∀ x T, IdPair.IdPair x y ∈ ps → look Γ x = some T → R D O P Rep Te T w w) →
      pairedT Γ y ps = some S → R D O P Rep Te S w w
  | [], _, _, h => by simp [pairedT] at h
  | .IdPair a b :: r, S, H, h => by
    have ih : ∀ {S}, pairedT Γ y r = some S → R D O P Rep Te S w w :=
      fun h => r_paired (fun x T m => H x T (List.mem_cons_of_mem _ m)) h
    rw [pairedT] at h
    split at h
    · next e =>
      subst e
      split at h
      · next e1 e2 => cases h; exact .both (H a _ (.head _) e1) (ih e2)
      · next e1 _ => cases h; exact H a _ (.head _) e1
      · exact ih h
    · exact ih h

/-- A value equivalent to one that is related to another is related to itself. -/
theorem r_ev (hO : O.Sound) (hL : Laws O P Rep) (hs : RespRep P Rep) (hr : ∀ tys, Te tys tys)
    (hS : D.Stable P) {T : ST} {a b w : Value} (h : R D O P Rep Te T a b)
    (hw : equiv_value a w = true) : R D O P Rep Te T w w := by
  have fields : ∀ {Ts : List ST} {xs ys ws : List Value}, equiv_values xs ws = true →
      ys.length = Ts.length → (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a →
        ys[i]? = some b → ∀ {w}, equiv_value a w = true → R D O P Rep Te T w w) →
      ∀ (i : Nat) T a b, Ts[i]? = some T → ws[i]? = some a → ws[i]? = some b →
        R D O P Rep Te T a b := by
    intro Ts xs ys ws hw hy ih i T a b e1 e2 e3
    rw [e2] at e3; cases e3
    obtain ⟨x, hx, e⟩ := (values_at hw).2 i a e2
    have hi := (List.getElem?_eq_some_iff.1 e1).1
    exact ih i T x _ e1 hx (List.getElem?_eq_getElem (by omega)) e
  have env : ∀ {Γ : List (Id × ST)} {vs vs' us : List Binding} {ps : List IdPair},
      vs.map Canon.key = vs'.map Canon.key → equiv_captures ps vs us = true →
      (∀ x T v w, look Γ x = some T → lookup_var vs x = .Ok v → lookup_var vs' x = .Ok w →
        ∀ {u}, equiv_value v u = true → R D O P Rep Te T u u) →
      EnvR D O P Rep Te (pairedΓ Γ ps ps) us us := by
    intro Γ vs vs' us ps hk hc ih
    refine ⟨CapR.refl (D := D) (O := O) (P := P) (Rep := Rep) (Te := Te) |>.binds,
      fun y S u u' hy hu hu' => ?_⟩
    rw [hu] at hu'; cases hu'
    refine r_paired (fun x T hm hx => ?_) (look_pairedΓ hy)
    have h := (Equivalent.captures_iff _ _ _).1 hc x y hm
    rw [Equivalent.lookup_eq, hu] at h
    cases hv : lookup_var vs x with
    | Ok v =>
      rw [hv] at h
      obtain ⟨v', hv'⟩ := (bindR_of hk).lookup hv
      exact ih x T v v' hx hv hv' h
    | _ => rw [hv] at h; simp [Equivalent.lk] at h
  induction h generalizing w with
  | sh h => exact .sh (alike_refl hO hL ⟨hasS_ev hR hs h.1.1 hw, pos_ev hR h.1.2 hw⟩)
  | tup h1 h2 _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    have hl := (values_at h).1.symm.trans h1
    exact .tup hl hl (fields h h2 fun i T a b e1 e2 e3 => @ih i T a b e1 e2 e3)
  | adt h0 h1 h2 h3 h4 _ v1 _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    have hl := (values_at h).1.symm.trans h3
    exact .adt h0 h1 h2 hl hl (fields h h4 fun i T a b e1 e2 e3 => @ih i T a b e1 e2 e3)
      (v1.equiv h) (v1.equiv h)
  | raw h0 h1 h2 h3 h4 _ ih =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 hw
    have hl := (values_at h).1.symm.trans h3
    exact .raw h0 h1 h2 hl hl (fields h h4 fun i T a b e1 e2 e3 => @ih i T a b e1 e2 e3)
  | map l r h1 _ _ _ _ _ _ _ i1 _ ih3 _ _ ih5l _ ih6 =>
    obtain ⟨k2, t2, ys, e, rfl, ek, -, h, hd⟩ := (Equivalent.eqv_iff _ _).1 hw
    have g : ∀ k v, MapEntry.MapEntry k v ∈ ys →
        (Good O P D.F Rep _ k ∧ KeyTyped P _ k) ∧ R D O P Rep Te _ v v :=
      fun k v m => by
        obtain ⟨k', v', m, e1, e2⟩ := map_ev_mem h k v m
        have := h1 k' v' m
        exact ⟨⟨⟨hasS_ev hR hs this.1.1 e1, pos_ev hR this.1.2 e1⟩,
          this.2.imp id fun t => typed_ev t e1⟩, ih3 k' v' m e2⟩
    exact .map id id (fun k v m => (g k v m).1) (fun k v m => (g k v m).1)
      (fun k v m => (g k v m).2) (fun k v m => (g k v m).2) (fun _ => ih5l hd) (ih5l hd) (ih5l hd)
      (fun k hk => ih6 k hk (mapGetB_ev hR hd h)) ((countIs_congr ek).1 i1) ((countIs_congr ek).1 i1)
  | @clo ps b tys tys' vs vs' Ts U Γ τ hl hj _ hk _ _ _ _ ih =>
    obtain ⟨qs, c, tys2, us, pairs, rfl, hp, hc⟩ := (Equivalent.eqv_iff _ _).1 hw
    obtain ⟨p1, p2, e1, e2, rfl⟩ := join_iff.1 hp
    have hq : ps.length = qs.length := Equivalent.pair_params_length e1
    exact r_clo (hl.trans hq)
      (j_pair hO.toSoundRest hS hj e2 (CtxP.binds hq hl ((ctxP_paired Γ _).mono fun q m =>
        List.mem_append_right _ m)))
      (hr _) .refl (env hk hc fun x T v w a b c => @ih x T v w a b c)
  | opq h => exact .opq (h.imp id fun h => hS.fn h hw)
  | @prop e tys tys' vs vs' Γ τ hj _ hk _ _ _ _ ih =>
    obtain ⟨c, tys2, us, pairs, rfl, hp, hc⟩ := (Equivalent.eqv_iff _ _).1 hw
    exact r_prop (j_pair hO.toSoundRest hS hj hp (ctxP_paired Γ _))
      (hr _) .refl (env hk hc fun x T v w a b c => @ih x T v w a b c)
  | rep h =>
    obtain ⟨c, hc⟩ := hs.sort h.1
    exact .rep ⟨hs.rep hw h.1, hs.rep hw h.1, hL.refl c _ _ _ hc (hs.rep hw h.1)⟩
  | both _ _ iha ihb => exact .both (iha hw) (ihb hw)

end
end

end Inox.Quotient
