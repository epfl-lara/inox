/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamCut
public import Inox.Joined.ClassClo
public import Inox.Joined.OneType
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
# Closures of one template with lifted subterms of the same values

Two closures of one template `e0` whose holes are filled with terms of the same values (`CutOk`)
evaluate alike when applied to the same arguments (`cut_apply`): the holes are where evaluation
goes with the fuel that the application gives the body, and nothing in between binds their keys.
They are the leaf relation `cutLeaf` of the typed relation: applications keep it, as the results
are the same (`cutLeaf_ok`), and values related with it are related the other way around
(`cutLeaf_symm`), since the variables that the terms read have values that the typed relation
relates only to themselves (`rigidV`). So both closures have one code (`cut_code_eq`), also where
the other free variables of the template have values of one class (`cut_code`), and so does a
closure equivalent to the second up to names (`cut_code_ev`), where the classes don't go by results
and whether the program compares functions by their values or not.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## Evaluation with any oracle -/

section
variable {W : Oracle} {P : Program} {σ : List (Id × Expr × Expr)}

/-- `cut_eval_all`, with the oracle's answers. -/
theorem cut_eval {e : Expr} {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}
    (hnb : noBind (fun x => decide (x ∈ cutKeys σ)) e = true)
    (hag : ∀ z, occurs_free z e = true → z ∉ cutHs σ → lookup_var v1 z = lookup_var v2 z)
    (hH : ∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) e) = false)
    (hfill : ∀ p ∈ σ, eval W P true n (.Env tys v1) p.2.1 = eval W P true n (.Env tys v2) p.2.2) :
    eval W P true n (.Env tys v1) (cutE (cut1 σ) e) =
      eval W P true n (.Env tys v2) (cutE (cut2 σ) e) := by
  rw [← eval_with_answer, ← eval_with_answer]
  exact cut_eval_all _ e (Nat.lt_succ_self _) n tys v1 v2 hnb hag hH
    (fun p hp => by rw [eval_with_answer, eval_with_answer]; exact hfill p hp)

/-- An expression that doesn't read the variables of `bs` evaluates after them as without them. -/
theorem eval_append_free {e : Expr} {n : Int} {tys : List TypeBinding} {bs vs : List Binding}
    (h : ∀ b ∈ bs, occurs_free (Inox.Canon.key b) e = false) :
    eval W P true n (.Env tys (bs ++ vs)) e = eval W P true n (.Env tys vs) e := by
  refine Inox.Local.eval_local (fun z hz => ?_) n
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨y, v⟩ := b
    show lookup_var (.Binding y v :: (bs ++ vs)) z = lookup_var vs z
    rw [lookup_var]
    split
    · next hzy =>
      subst hzy
      have := h (.Binding z v) List.mem_cons_self
      simp only [Inox.Canon.key] at this
      rw [this] at hz; cases hz
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

end

/-! ## The closures -/

/-- What makes `cutE (cut1 σ) e0` in `V` and `cutE (cut2 σ) e0` in `V'` closures of the
parameters `ps` that evaluate alike, but for the values of the other free variables of the
template: nothing binds the holes and the variables that their terms read, which the template
doesn't read itself; no hole is left after the cut; each hole is in the template; the cut keeps the other
the variables of the terms free; the terms read variables of values that the typed
relation relates only to themselves, and have the same values with enough fuel, with each oracle of
the world of `O`. -/
structure CutPre [ByResults] (O : Oracle) (P : Program) (ps : List Param) (e0 : Expr)
    (σ : List (Id × Expr × Expr)) (tys : List TypeBinding) (V V' : List Binding) : Prop where
  nb : noBind (fun x => decide (x ∈ cutKeys σ)) e0 = true
  par : ∀ x ∈ param_ids ps, x ∉ cutKeys σ
  xs : ∀ x ∈ cutXs σ, occurs_free x (.Lambda ps e0) = false
  holes1 : ∀ x ∈ cutHs σ, occurs_free x (cutE (cut1 σ) e0) = false
  holes2 : ∀ x ∈ cutHs σ, occurs_free x (cutE (cut2 σ) e0) = false
  occ : ∀ p ∈ σ, occurs_free p.1 e0 = true
  xfree1 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.1 = true → occurs_free x (.Lambda ps (cutE (cut1 σ) e0)) = true
  xfree2 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.2 = true → occurs_free x (.Lambda ps (cutE (cut2 σ) e0)) = true
  rig1 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.1 = true → ∃ w, lookup_var V x = .Ok w ∧ rigidV w = true
  rig2 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.2 = true → ∃ w, lookup_var V' x = .Ok w ∧ rigidV w = true
  fill : ∀ W, World O P W → ∃ N, ∀ m, N ≤ m → ∀ p ∈ σ,
    eval W P true m (.Env tys V) p.2.1 = eval W P true m (.Env tys V') p.2.2

/-- `CutPre`, where the other free variables of the template have the same values. -/
structure CutOk [ByResults] (O : Oracle) (P : Program) (ps : List Param) (e0 : Expr)
    (σ : List (Id × Expr × Expr)) (tys : List TypeBinding) (V V' : List Binding) : Prop
    extends CutPre O P ps e0 σ tys V V' where
  ag : ∀ z, occurs_free z (.Lambda ps e0) = true → z ∉ cutHs σ → lookup_var V z = lookup_var V' z

section
variable {O W : Oracle} {P : Program} [ByResults]

omit [ByResults] in
/-- A variable that a term of a hole reads is a key. -/
theorem free_key {σ : List (Id × Expr × Expr)} {p : Id × Expr × Expr} (hp : p ∈ σ) {y : Id}
    (hy : y ∉ cutKeys σ) : occurs_free y p.2.1 = false ∧ occurs_free y p.2.2 = false := by
  refine ⟨?_, ?_⟩
  · cases h : occurs_free y p.2.1
    · rfl
    · exact absurd (mem_cutKeys_fv hp (.inl (fvE_sound _ h))) hy
  · cases h : occurs_free y p.2.2
    · rfl
    · exact absurd (mem_cutKeys_fv hp (.inr (fvE_sound _ h))) hy

omit [ByResults] in
/-- The cut keeps the free variables of the template that aren't holes, on either side. -/
theorem cut_keep {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)}
    (hxs : ∀ x ∈ cutXs σ, occurs_free x (.Lambda ps e0) = false) {τ : List (Id × Expr)}
    (hτ : τ = cut1 σ ∨ τ = cut2 σ) {z : Id} (hz : occurs_free z (.Lambda ps e0) = true)
    (hn : z ∉ cutHs σ) : occurs_free z (.Lambda ps (cutE τ e0)) = true := by
  have hz1 : τ.lookup z = none := by
    cases h : τ.lookup z with
    | none => rfl
    | some t =>
      have hm := List.mem_map_of_mem (f := Prod.fst) (lookup_mem h)
      rcases hτ with rfl | rfl <;> simp [cut1, cut2, cutHs] at hm hn <;>
        obtain ⟨_, _, hq⟩ := hm <;> exact absurd hq (hn _ _)
  have hz2 : ∀ p ∈ τ, occurs_free z p.2 = false := by
    intro p hp
    cases h : occurs_free z p.2
    · rfl
    · have hx : z ∈ cutXs σ := by
        rcases hτ with rfl | rfl <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp <;>
          exact List.mem_flatMap.2 ⟨q, hq, by simp [fvE_sound _ h]⟩
      rw [hxs z hx] at hz; cases hz
  simp only [occurs_free] at hz ⊢
  rw [cutE_free_eq hz1 hz2]; exact hz

/-- The two closures, applied to the same arguments with enough fuel, have the same results. -/
theorem cut_apply {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)}
    {tys : List TypeBinding} {V V' : List Binding} (h : CutOk O P ps e0 σ tys V V') (hW : World O P W) :
    ∃ N, ∀ m, N ≤ m → ∀ ys, apply W P true m (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V)) ys =
      apply W P true m (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys V')) ys := by
  obtain ⟨N, hN⟩ := h.fill W hW
  refine ⟨N + 1, fun m hm ys => ?_⟩
  simp only [apply]
  split
  · rfl
  · split
    · next bs hbs =>
      have hk := Inox.Closures.bind_all_keys_eq hbs
      have hkey : ∀ b ∈ bs, Inox.Canon.key b ∈ param_ids ps := fun b hb => by
        rw [← hk]; exact List.mem_map_of_mem hb
      rw [append_env_list, append_env_list]
      refine cut_eval h.nb (fun z hz hzH => ?_) h.holes1 (fun p hp => ?_)
      · refine Inox.Local.lookup_append_of bs fun hb => h.ag z ?_ hzH
        have hzp : z ∉ param_ids ps := fun hm => by
          rw [← hk] at hm
          obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hm
          exact hb b hb' rfl
        simp only [occurs_free, hz, Bool.and_true, Bool.or_eq_true, Bool.not_eq_true']
        right
        cases hm : mem_id z (param_ids ps)
        · rfl
        · exact absurd (Inox.Canon.mem_id_iff.1 hm) hzp
      · have hb : ∀ b ∈ bs, Inox.Canon.key b ∉ cutKeys σ := fun b hb => h.par _ (hkey b hb)
        rw [eval_append_free fun b hb' => (free_key hp (hb b hb')).1,
          eval_append_free fun b hb' => (free_key hp (hb b hb')).2]
        exact hN (m - 1) (by omega) p hp
    · rfl
    · rfl

end

/-! ## The two sides swapped -/

/-- The terms of the holes of `σ`, each side in place of the other. -/
def cutSwap (σ : List (Id × Expr × Expr)) : List (Id × Expr × Expr) :=
  σ.map fun p => (p.1, p.2.2, p.2.1)

theorem cut1_swap (σ : List (Id × Expr × Expr)) : cut1 (cutSwap σ) = cut2 σ := by
  simp [cut1, cut2, cutSwap]

theorem cut2_swap (σ : List (Id × Expr × Expr)) : cut2 (cutSwap σ) = cut1 σ := by
  simp [cut1, cut2, cutSwap]

theorem cutHs_swap (σ : List (Id × Expr × Expr)) : cutHs (cutSwap σ) = cutHs σ := by
  simp [cutHs, cutSwap]

theorem mem_cutXs_swap {σ : List (Id × Expr × Expr)} {x : Id} : x ∈ cutXs (cutSwap σ) ↔ x ∈ cutXs σ := by
  simp only [cutXs, cutSwap, List.mem_flatMap, List.mem_map, List.mem_append]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, h.symm⟩
  · rintro ⟨p, hp, h⟩; exact ⟨_, ⟨p, hp, rfl⟩, h.symm⟩

theorem mem_cutKeys_swap {σ : List (Id × Expr × Expr)} {x : Id} :
    x ∈ cutKeys (cutSwap σ) ↔ x ∈ cutKeys σ := by
  have h := mem_cutXs_swap (σ := σ) (x := x)
  simp only [cutXs] at h
  simp only [cutKeys, List.mem_append, h]
  rw [show (cutSwap σ).map Prod.fst = cutHs (cutSwap σ) from rfl, cutHs_swap]; rfl

theorem keys_swap (σ : List (Id × Expr × Expr)) :
    (fun x => decide (x ∈ cutKeys (cutSwap σ))) = fun x => decide (x ∈ cutKeys σ) := by
  funext x; simp only [mem_cutKeys_swap]

section
variable {O : Oracle} {P : Program} [ByResults]

/-- `CutOk`, each side in place of the other. -/
theorem CutOk.swap {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)} {tys : List TypeBinding}
    {V V' : List Binding} (h : CutOk O P ps e0 σ tys V V') : CutOk O P ps e0 (cutSwap σ) tys V' V where
  nb := by rw [keys_swap]; exact h.nb
  par x hx hk := h.par x hx (mem_cutKeys_swap.1 hk)
  xs x hx := h.xs x (mem_cutXs_swap.1 hx)
  ag z hz hn := (h.ag z hz (by rwa [cutHs_swap] at hn)).symm
  holes1 x hx := by rw [cut1_swap]; exact h.holes2 x (by rwa [cutHs_swap] at hx)
  holes2 x hx := by rw [cut2_swap]; exact h.holes1 x (by rwa [cutHs_swap] at hx)
  occ p hp := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.occ q hq
  xfree1 p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [cut1_swap]; exact h.xfree2 q hq x hx
  xfree2 p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rw [cut2_swap]; exact h.xfree1 q hq x hx
  rig1 p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.rig2 q hq x hx
  rig2 p hp x hx := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h.rig1 q hq x hx
  fill W hW := by
    obtain ⟨N, hN⟩ := h.fill W hW
    refine ⟨N, fun m hm p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hN m hm q hq).symm

end

/-! ## The leaf relation -/

/-- Closures of one template whose holes have terms of the same values (`CutOk`), of type-checked
closures of their type. -/
def cutRel [ByResults] (O : Oracle) (P : Program) : LeafRel where
  rel Ts U b c := (∃ ps e0 σ tys V V', b = .ClosureV ps (cutE (cut1 σ) e0) (.Env tys V) ∧
      c = .ClosureV ps (cutE (cut2 σ) e0) (.Env tys V') ∧ CutOk O P ps e0 σ tys V V') ∧
    (∀ W, TCV W P (.FunctionType Ts U) b) ∧ (∀ W, TCV W P (.FunctionType Ts U) c)
  syn := True

instance [ByResults] {O : Oracle} {P : Program} : Syn (some (cutRel O P)) := ⟨fun _ h => by cases h; trivial⟩

section
variable {O : Oracle} {P : Program} [ByResults]

theorem cutRel_symm {Ts : List Ty} {U : Ty} {b c : Value} (h : cutRel O P Ts U b c) :
    cutRel O P Ts U c b := by
  obtain ⟨⟨ps, e0, σ, tys, V, V', rfl, rfl, hok⟩, h1, h2⟩ := h
  refine ⟨⟨ps, e0, cutSwap σ, tys, V', V, ?_, ?_, hok.swap⟩, h2, h1⟩
  · rw [cut1_swap]
  · rw [cut2_swap]

/-- An oracle of the world of a sound one keeps what the steps ask. -/
theorem evalOk_world (hO : O.Sound) {W : Oracle} (hW : World O P W) : EvalOk W P := by
  rcases hW with rfl | ⟨-, qa, -, rfl⟩
  · exact evalOk_of_sound hO
  · exact evalOk_withAnswers hO qa

/-- Applications keep the leaf relation: related closures applied to the same arguments have the
same results. -/
theorem cutLeaf_ok (hO : O.Sound) {V : Oracle → Prop} (hV : ∀ W, V W → World O P W) :
    LeafOk V P (some (cutRel O P)) := by
  intro L hL
  cases hL
  refine ⟨trivial, fun Ts U b c hbc xs ys _ W hW n r hr => ?_⟩
  obtain ⟨⟨ps, e0, σ, tys, V1, V2, rfl, rfl, hok⟩, -, -⟩ := hbc
  obtain ⟨N, hN⟩ := cut_apply hok (hV W hW)
  have hE := evalOk_world hO (hV W hW)
  refine ⟨max n N, r, fun m hm => ?_, fun _ h => h⟩
  rw [← hN m (by omega) ys]
  exact (hE.apply (by omega) _ ys).ok hr

end

/-! ## Values related only to themselves -/

theorem rigid_noColl : ∀ v : Value, rigidV v = true → Inox.Joined.NoColl v
  | .TupleV xs, h => by simp only [rigidV] at h; simp only [Inox.Joined.NoColl]; exact rigidL_noColls xs h
  | .ADTV _ _ xs, h => by simp only [rigidV] at h; simp only [Inox.Joined.NoColl]; exact rigidL_noColls xs h
  | .SetV _ _, h | .BagV _ _, h | .MapV _ _ _ _, h | .ClosureV _ _ _, h | .PropV _ _, h => by
    simp [rigidV] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .RoundingModeV _, _ | .GenericV _ _, _ | .BVV _ _ _, _ | .FPV _ _ _, _ => by
    simp [Inox.Joined.NoColl]
where
  rigidL_noColls : ∀ xs : List Value, rigidL xs = true → Inox.Joined.NoColls xs
  | [], _ => by simp [Inox.Joined.NoColls]
  | x :: xs, h => by
    simp only [rigidL, Bool.and_eq_true] at h
    exact ⟨rigid_noColl x h.1, rigidL_noColls xs h.2⟩

section
variable {Ws : Oracle → Prop} {P : Program}

mutual
/-- A value without collections and closures is related only to itself. -/
theorem trq_rigid : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → rigidV a = true → b = a
  | _, _, _, _, .base _, _ => rfl
  | _, _, _, _, .tuple h, hr => by simp only [rigidV] at hr; rw [trlq_rigid h hr]
  | _, _, _, _, .adt _ h _ _, hr => by simp only [rigidV] at hr; rw [trlq_rigid h hr]
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ ⟨_, _, _, hf⟩ _, hr => by subst hf; simp [rigidV] at hr
  | _, _, _, _, .comp _ _ ⟨_, _, _, ha⟩ _, hr => by subst ha; simp [rigidV] at hr
  | _, _, _, _, .sem _ ⟨_, _, _, ha⟩ _, hr => by subst ha; simp [rigidV] at hr
  | _, _, _, _, .prop (hsd := _) .., hr => by simp [rigidV] at hr
  | _, _, _, _, .set _ _, hr => by simp [rigidV] at hr
  | _, _, _, _, .bag (hsd := _) _, hr => by simp [rigidV] at hr
  | _, _, _, _, .map _ _ _, hr => by simp [rigidV] at hr
  | _, _, _, _, .refine h, hr => trq_rigid h hr
  | _, _, a, b, .perm _ ha hb h, hr => (eq_of_canonD_noColl a b _ (rigid_noColl a hr) ha hb h).symm
  | _, _, _, _, .mapS .., hr => by simp [rigidV] at hr
  | _, _, _, _, .setS .., hr => by simp [rigidV] at hr
  | _, _, _, _, .clo (hsd := _) .., hr => by simp [rigidV] at hr
/-- `trq_rigid` position by position. -/
theorem trlq_rigid : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    rigidL xs = true → ys = xs
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hr => by
    simp only [rigidL, Bool.and_eq_true] at hr
    rw [trq_rigid h hr.1, trlq_rigid t hr.2]
end

end

/-- The bindings of `A` for the variables of `p` and those of `B` for the others. -/
theorem lookup_keepB (p : Id → Bool) (A B : List Binding) (z : Id) :
    lookup_var (A.filter (fun b => p (Inox.Canon.key b)) ++ B.filter (fun b => !p (Inox.Canon.key b))) z =
      if p z = true then lookup_var A z else lookup_var B z := by
  have hf : ∀ (q : Id → Bool) (L : List Binding), lookup_var (L.filter fun b => q (Inox.Canon.key b)) z =
      if q z = true then lookup_var L z else .Stuck := by
    intro q L
    induction L with
    | nil => simp [lookup_var]
    | cons b L ih =>
      obtain ⟨y, v⟩ := b
      by_cases hq : q y = true
      · rw [List.filter_cons_of_pos (by simpa [Inox.Canon.key] using hq)]
        by_cases hzy : z = y
        · subst hzy; simp [lookup_var, hq]
        · simp only [lookup_var, hzy, dite_false]; exact ih
      · rw [List.filter_cons_of_neg (by simpa [Inox.Canon.key] using hq), ih]
        by_cases hzy : z = y
        · subst hzy; simp [hq]
        · simp [lookup_var, hzy]
  have happ : ∀ (L M : List Binding), lookup_var (L ++ M) z =
      match lookup_var L z with | .Ok v => .Ok v | _ => lookup_var M z := by
    intro L M
    induction L with
    | nil => simp only [List.nil_append, lookup_var]
    | cons b L ih =>
      obtain ⟨y, v⟩ := b
      simp only [List.cons_append, lookup_var]
      split
      · rfl
      · exact ih
  rw [happ, hf p A, hf (fun x => !p x) B]
  by_cases hp : p z = true
  · simp only [hp, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rcases Inox.Canon.lookup_cases A z with ⟨v, hv⟩ | hv <;> rw [hv]
  · simp only [hp, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]

section
variable {O : Oracle} {P : Program} [ByResults] (hO : O.SoundRest)
include hO

/-- Closures of the leaf relation take the place of the first of related values: the first of two
closures of the leaf relation is related to a value, so is the second, through the closure of its
body in the environment of the value at the variables of the template. -/
theorem cut_left : ∀ {V : Oracle → Prop} {l : Leaf} {T : Ty} {b a : Value},
    TRq V P l T b a → l = some (cutRel O P) → ∀ {Ts : List Ty} {U : Ty} {c : Value}, T = .FunctionType Ts U →
    cutRel O P Ts U b c → TRq V P (some (cutRel O P)) (.FunctionType Ts U) c a
  | _, _, _, _, _, .base h, hl0, _, _, _, hT, _ => by subst hT; simp [baseV] at h
  | _, _, _, _, _, .tuple _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .adt _ _ _ _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .sem (hs := hs) _ _ _, hl0, _, _, _, _, _ => by cases hl0; exact absurd trivial hs
  | _, _, _, _, _, .prop (hsd := _) .., hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .set _ _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .bag (hsd := _) _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .map _ _ _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .refine _, hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .perm hT' _ _ _, hl0, _, _, _, hT, _ => by subst hT; simp [foTy] at hT'
  | _, _, _, _, _, .mapS .., hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .setS .., hl0, _, _, _, hT, _ => by cases hT
  | _, _, _, _, _, .comp h hl _ hc, hl0, _, _, c, hT, hL => by
    have ih := fun {c'} hc' => cut_left h hl0 rfl (c := c') hc'
    cases hl0
    cases hT
    obtain ⟨_, _, _, _, _, _, -, rfl, -⟩ := hL.1
    exact .comp (hs := trivial) (ih hL) hl ⟨_, _, _, rfl⟩ hc
  | V, _, _, _, _, .clo (hsd := _) (ps := ps) (b := B) (tys := tys) (vs1 := vs1) (vs2 := vs2)
      GT hGT σT Γ (U := U') hb hdom hval hstk hag, hl0, Ts, U, c, hT, hL => by
    cases hl0
    have hsd : SideC (some (cutRel O P)) (CtxBound Γ vs1 (.Lambda ps B) ∧ CtxBound Γ vs2 (.Lambda ps B)) :=
      ‹_›
    obtain ⟨⟨ps0, e0, σ, tys0, V1, V2, hb1, rfl, hok⟩, hTb, hTc⟩ := hL
    simp only [Value.ClosureV.injEq, Env.Env.injEq] at hb1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb1
    have hbd := (hsd.out _ rfl).2
    have leafTcv : ∀ W, ∃ L, some (cutRel O P) = some L ∧ ∀ Ts U b c, L Ts U b c →
        TCV W P (.FunctionType Ts U) b ∧ TCV W P (.FunctionType Ts U) c :=
      fun W => ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1 W, h.2.2 W⟩⟩
    have hTa : ∀ W, TCV W P (.FunctionType Ts U) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys vs2)) :=
      fun W => hT ▸ (trq_tcv (O := W) (TRi.clo (hsd := hsd) GT hGT σT Γ hb hdom hval hstk hag)
        (leafTcv W)).2
    have hc := hTc O
    cases hc with
    | base h => simp [baseV] at h
    | clo GTc hGTc σc Γc hbc hbdc hvalc hagc =>
    -- the variables of the template take the values of `vs2`, the others those of `V2`
    let R : Id → Bool := fun z => occurs_free z (.Lambda ps e0) && !decide (z ∈ cutHs σ)
    let Va := vs2.filter (fun b => R (Inox.Canon.key b)) ++ V2.filter (fun b => !R (Inox.Canon.key b))
    have hlk : ∀ z, lookup_var Va z = if R z = true then lookup_var vs2 z else lookup_var V2 z :=
      lookup_keepB R vs2 V2
    -- at a variable of the template, `vs1` and `vs2` bind it alike, and `V2` as `vs1`
    have hR : ∀ z, R z = true → lookup_var vs1 z = lookup_var V2 z ∧
        ((∃ a, lookup_var vs1 z = .Ok a) ↔ ∃ a, lookup_var vs2 z = .Ok a) := by
      intro z hz
      simp only [R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz
      have hf := cut_keep hok.xs (.inl rfl) hz.1 hz.2
      exact ⟨hok.ag z hz.1 hz.2, (hbd.1 z hf).symm.trans (hbd.2 z hf)⟩
    -- the closure of the second body in the environment `Va`
    have hbdA : CtxBound Γc Va (.Lambda ps (cutE (cut2 σ) e0)) := fun x hx => by
      rw [hbdc x hx, hlk]
      split
      · next h => rw [← (hR x h).2, (hR x h).1]
      · rfl
    have hd1 : ∀ x T a, ibVarTy Γc x = some T → lookup_var V2 x = .Ok a → lookup_var Va x ≠ .Stuck := by
      intro x T a hx ha
      rw [hlk]
      split
      · next h =>
        obtain ⟨a', ha'⟩ := (hR x h).2.1 ⟨a, (hR x h).1.trans ha⟩
        rw [ha']; exact fun h => by cases h
      · rw [ha]; exact fun h => by cases h
    have hv1 : ∀ x T a a', ibVarTy Γc x = some T → lookup_var V2 x = .Ok a → lookup_var Va x = .Ok a' →
        TRq V P (some (cutRel O P)) (erase T) a a' := by
      intro x T a a' hx ha ha'
      rw [hlk] at ha'
      split at ha'
      · next h =>
        have ha1 := (hR x h).1.trans ha
        have hf := cut_keep hok.xs (.inl rfl) (by simp only [R, Bool.and_eq_true] at h; exact h.1)
          (by simp only [R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h.2)
        obtain ⟨Tb, hTb⟩ := Option.isSome_iff_exists.1 ((hbd.1 x hf).2 ⟨a, ha1⟩)
        have hr := hval x Tb a a' hTb ha1 ha'
        have e := tcv_uniq hO (trq_tcv (O := O) hr (leafTcv O)).1 (hvalc x T a hx ha)
          (erase_erase _) (erase_erase _)
        rw [← e]; exact hr
      · rw [ha] at ha'; cases ha'
        exact tcv_tr (hvalc x T a hx ha)
    have hs1 : ∀ x T, ibVarTy Γc x = some T → lookup_var V2 x = .Stuck → lookup_var Va x = .Stuck := by
      intro x T hx hs
      rw [hlk]
      split
      · next h =>
        rcases Inox.Canon.lookup_cases vs2 x with ⟨a, ha⟩ | ha
        · obtain ⟨a', ha'⟩ := (hR x h).2.2 ⟨a, ha⟩
          rw [(hR x h).1, hs] at ha'; cases ha'
        · exact ha
      · exact hs
    have h1 := TRi.clo (P := P) (Ws := V) (l := some (cutRel O P)) (ps := ps) (b := cutE (cut2 σ) e0)
        (tys := tys) (vs1 := V2) (vs2 := Va)
        (hsd := ⟨fun L hL => by cases hL; exact ⟨trivial, hbdc, hbdA⟩⟩) GTc hGTc σc Γc hbc hd1 hv1 hs1 hagc
    -- the values of the variables of the terms of the first side are the same in `vs2`
    have hX1 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.1 = true → lookup_var vs2 x = lookup_var vs1 x ∧
        ∃ w, lookup_var vs1 x = .Ok w ∧ rigidV w = true := by
      intro p hp x hx
      obtain ⟨w, hw, hrw⟩ := hok.rig1 p hp x hx
      have hf := hok.xfree1 p hp x hx
      obtain ⟨Tb, hTb⟩ := Option.isSome_iff_exists.1 ((hbd.1 x hf).2 ⟨w, hw⟩)
      rcases Inox.Canon.lookup_cases vs2 x with ⟨w', hw'⟩ | hw'
      · rw [hw', hw, trq_rigid (hval x Tb w w' hTb hw hw') hrw]
        exact ⟨rfl, w, rfl, hrw⟩
      · exact absurd hw' (hdom x Tb w hTb hw)
    -- the variables of the terms of the second side are not those of the template
    have hX2 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.2 = true → R x = false := by
      intro p hp x hx
      have hxs : x ∈ cutXs σ := List.mem_flatMap.2 ⟨p, hp, List.mem_append_right _ (fvE_sound _ hx)⟩
      simp [R, hok.xs x hxs]
    have hokA : CutOk O P ps e0 (cutSwap σ) tys Va vs2 :=
      { hok.swap with
        ag := fun z hz hn => by
          rw [cutHs_swap] at hn
          rw [hlk, ite_eq_left_of_eq_true _ _ (eq_true (by simp [R, hz, hn]))]
        rig1 := fun p hp x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          rw [hlk, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hX2 q hq x hx]; simp))]
          exact hok.rig2 q hq x hx
        rig2 := fun p hp x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          obtain ⟨e, w, hw, hrw⟩ := hX1 q hq x hx
          exact ⟨w, e.trans hw, hrw⟩
        fill := fun W hW => by
          obtain ⟨N, hN⟩ := hok.fill W hW
          refine ⟨N, fun m hm p hp => ?_⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          dsimp only
          rw [Inox.Local.eval_local (v2 := V2) (fun z hz => by rw [hlk, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hX2 q hq z hz]; simp))]),
            Inox.Local.eval_local (v1 := vs2) (v2 := vs1) (fun z hz => (hX1 q hq z hz).1)]
          exact (hN m hm q hq).symm }
    have hLA : cutRel O P _ _ (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys Va))
        (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys vs2)) :=
      ⟨⟨ps, e0, cutSwap σ, tys, Va, vs2, by rw [cut1_swap], by rw [cut2_swap], hokA⟩,
        fun W => (trq_tcv (O := W) h1 (leafTcv W)).2, hTa⟩
    exact .comp (hs := trivial) h1 hLA ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩

end

section
variable {O : Oracle} {P : Program} [ByResults] (hO : O.Sound)
include hO

/-- Closures of the leaf relation are related the other way around. -/
theorem cutLeaf_symmAt {V : Oracle → Prop} : SymmAt V P (some (cutRel O P)) := fun L hL => by
  cases hL
  exact ⟨fun _ _ _ _ _ _ hba hbc => cut_left hO.toSoundRest hba rfl rfl hbc, fun h => absurd trivial h⟩

/-- What the classes need of the leaf relation: applications keep it, and values related with it are
related the other way around. -/
theorem cutLeaf_oks : LeafOks (World O P) P (some (cutRel O P)) := fun _ _ hs =>
  ⟨cutLeaf_ok hO hs, fun _ _ _ h => trq_symm_of h (cutLeaf_symmAt hO)⟩

/-- Closures of the leaf relation are one step of a class at their type, where the classes don't go
by results. -/
theorem cut_cstep (off : ¬ByResults.on) {Ts : List Ty} {U : Ty} {b c : Value}
    (h : cutRel O P Ts U b c) : CStep O P (.FunctionType Ts U) b c := by
  have hb := h.2.1 O
  have hc := h.2.2 O
  obtain ⟨_, _, _, _, _, _, rfl, rfl, -⟩ := h.1
  refine ⟨selfT_of_tcv hb fun on => (off on).elim, selfT_of_tcv hc fun on => (off on).elim,
    .inl (.tr _ (cutLeaf_oks hO) ?_ ?_)⟩
  · exact .comp (hs := trivial) (tcv_tr hb) h ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
  · exact .comp (hs := trivial) (tcv_tr hc) (cutRel_symm h) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩

/-- Two closures of one template whose holes have terms of the same values, and whose other free
variables have the same values (`CutOk`), have one code at their type, where the classes don't go
by results. -/
theorem cut_code_eq (off : ¬ByResults.on) {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)}
    {tys : List TypeBinding} {V1 V2 : List Binding} (h : CutOk O P ps e0 σ tys V1 V2) {Ts : List Ty}
    {U : Ty} (h1 : TCV O P (.FunctionType Ts U) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)))
    (h2 : TCV O P (.FunctionType Ts U) (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys V2))) :
    chainCodeT O P (.FunctionType Ts U) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)) =
      chainCodeT O P (.FunctionType Ts U) (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys V2)) :=
  chainCodeT_eq (.step (cut_cstep hO off
    ⟨⟨ps, e0, σ, tys, V1, V2, rfl, rfl, h⟩, fun _ => tcv_oracle h1, fun _ => tcv_oracle h2⟩))

end

/-! ## The other captured values of one class -/

/-- The free variables of the template `e0` of the parameters `ps` that aren't holes of `σ`. -/
def cutVar (ps : List Param) (e0 : Expr) (σ : List (Id × Expr × Expr)) (z : Id) : Bool :=
  occurs_free z (.Lambda ps e0) && !decide (z ∈ cutHs σ)

section
variable {O : Oracle} {P : Program} [ByResults] (hO : O.Sound)
include hO

/-- Two closures of one template whose holes have terms of the same values, and whose other free
variables have values of one class, have one code at their type, where the classes don't go by
results: the first is of the class of the closure of the second body in the environment of the
first at the variables of the template (`cut_code_eq`), and this of that of the second
(`clo_csame`). -/
theorem cut_code (off : ¬ByResults.on) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σT Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)}
    {tys : List TypeBinding} {V1 V2 : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σT ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σT.lookup x))) ++ Γ) (cutE (cut2 σ) e0) = some U)
    (htag : TyAgree σT tys) (h : CutPre O P ps e0 σ tys V1 V2)
    (h1 : TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)))
    (hbd : CtxBound Γ V2 (.Lambda ps (cutE (cut2 σ) e0))) (hval : CtxV O P Γ V2)
    (hsame : ∀ z, cutVar ps e0 σ z = true →
      (lookup_var V1 z = .Stuck ∧ lookup_var V2 z = .Stuck) ∨
        ∃ T a a', ibVarTy Γ z = some T ∧ lookup_var V1 z = .Ok a ∧ lookup_var V2 z = .Ok a' ∧
          CSame O P (erase T) a a') :
    chainCodeT O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)) =
    chainCodeT O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys V2)) := by
  let R := cutVar ps e0 σ
  let VM := V1.filter (fun b => R (Inox.Canon.key b)) ++ V2.filter (fun b => !R (Inox.Canon.key b))
  have hlk : ∀ z, lookup_var VM z = if R z = true then lookup_var V1 z else lookup_var V2 z :=
    lookup_keepB R V1 V2
  have hX2 : ∀ p ∈ σ, ∀ x, occurs_free x p.2.2 = true → R x = false := by
    intro p hp x hx
    have hxs : x ∈ cutXs σ := List.mem_flatMap.2 ⟨p, hp, List.mem_append_right _ (fvE_sound _ hx)⟩
    simp [R, cutVar, h.xs x hxs]
  have hok : CutOk O P ps e0 σ tys V1 VM :=
    { h with
      rig2 := fun p hp x hx => by
        rw [hlk, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hX2 p hp x hx]; simp))]
        exact h.rig2 p hp x hx
      fill := fun W hW => by
        obtain ⟨N, hN⟩ := h.fill W hW
        refine ⟨N, fun m hm p hp => ?_⟩
        rw [Inox.Local.eval_local (v1 := VM) (v2 := V2)
          (fun z hz => by rw [hlk, ite_eq_right_of_eq_false _ _ (eq_false (by rw [hX2 p hp z hz]; simp))])]
        exact hN m hm p hp
      ag := fun z hz hn => by
        rw [hlk, ite_eq_left_of_eq_true _ _ (eq_true (by simp [R, cutVar, hz, hn]))] }
  -- `V1` and `V2` bind the variables of the template alike
  have hbind : ∀ z, R z = true → ((∃ a, lookup_var V1 z = .Ok a) ↔ ∃ a, lookup_var V2 z = .Ok a) := by
    intro z hz
    rcases hsame z hz with ⟨h1, h2⟩ | ⟨T, a, a', -, h1, h2, -⟩
    · rw [h1, h2]
    · rw [h1, h2]; simp
  have hbdM : CtxBound Γ VM (.Lambda ps (cutE (cut2 σ) e0)) := fun x hx => by
    rw [hbd x hx, hlk]
    split
    · next hr => exact (hbind x hr).symm
    · rfl
  have hvalM : CtxV O P Γ VM := fun x T a hx ha => by
    rw [hlk] at ha
    split at ha
    · next hr =>
      rcases hsame x hr with ⟨h1, -⟩ | ⟨T', b, b', hT', h1, -, hc⟩
      · rw [h1] at ha; cases ha
      · rw [hx] at hT'; cases hT'
        rw [h1] at ha; cases ha
        exact (csame_self hc).1.tcv
    · exact hval x T a hx ha
  have hTM := TCV.clo GT hGT σT Γ hb hbdM hvalM htag
  have hS : EnvSame O P Γ VM V2 := by
    intro x T hx
    rw [hlk]
    split
    · next hr =>
      rcases hsame x hr with ⟨h1, h2⟩ | ⟨T', a, a', hT', h1, h2, hc⟩
      · exact .inr ⟨h1, h2⟩
      · rw [hx] at hT'; cases hT'
        exact .inl ⟨a, a', h1, h2, hc⟩
    · rcases Inox.Canon.lookup_cases V2 x with ⟨a, ha⟩ | ha
      · exact .inl ⟨a, a, ha, ha, .step (cstep_self
          (selfT_of_tcv (hval x T a hx ha) fun on => (off on).elim))⟩
      · exact .inr ⟨ha, ha⟩
  exact (cut_code_eq hO off hok h1 hTM).trans
    ((clo_csame GT hGT σT Γ tys hb htag off).code hbdM hbd hS rfl)


/-- `cut_code`, up to the names of the parameters and of the captured variables of the second
closure: one equivalent to it (`EV`, as `ev_closure` gives for lambdas that pair up) of the same
type has the same code too. -/
theorem cut_code_ev (off : ¬ByResults.on) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σT Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {e0 : Expr} {σ : List (Id × Expr × Expr)}
    {tys : List TypeBinding} {V1 V2 : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σT ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σT.lookup x))) ++ Γ) (cutE (cut2 σ) e0) = some U)
    (htag : TyAgree σT tys) (h : CutPre O P ps e0 σ tys V1 V2)
    (h1 : TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)))
    (hbd : CtxBound Γ V2 (.Lambda ps (cutE (cut2 σ) e0))) (hval : CtxV O P Γ V2)
    (hsame : ∀ z, cutVar ps e0 σ z = true →
      (lookup_var V1 z = .Stuck ∧ lookup_var V2 z = .Stuck) ∨
        ∃ T a a', ibVarTy Γ z = some T ∧ lookup_var V1 z = .Ok a ∧ lookup_var V2 z = .Ok a' ∧
          CSame O P (erase T) a a')
    {c : Value} (hc : TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) c)
    (he : Inox.Equivalent.EV (.ClosureV ps (cutE (cut2 σ) e0) (.Env tys V2)) c) :
    chainCodeT O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) (.ClosureV ps (cutE (cut1 σ) e0) (.Env tys V1)) =
    chainCodeT O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σT.lookup x)))
      (erase U)) c :=
  (cut_code hO off hGT hb htag h h1 hbd hval hsame).trans (chainCodeT_eq (.step
    ⟨selfT_of_tcv (TCV.clo GT hGT σT Γ hb hbd hval htag) fun on => (off on).elim,
      selfT_of_tcv hc fun on => (off on).elim, .inr he⟩))

end

end Inox.Joined
