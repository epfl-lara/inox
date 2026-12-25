/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CollPos
public import Inox.FnEncDet
public import Inox.Joined.GTCombine
public import Inox.RefTypes
public import Inox.SortClos
public import Inox.ValueChecksEnc
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Sets, maps and dependent tuples of values of types with refinements

The elements of sets and maps may be of types with refinements, which may mention the variables in scope, and so
may the components of dependent tuples, which are in scope of those after them. The sets, maps and dependent tuples of
the input have encodings where their parts do (`set_refEnc`, `map_refEnc`, `sigmaCons_refEnc`), and whether a value
is one is determined where this is so for the parts (`wfc_setType`, `wfc_mapType`, `wfc_sigmaCons`). With these,
the values of all types of `RefTy` have encodings (`refTy_enc`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-! ## Lists of values -/

theorem values_of_each {xs ws : List Value} (h : Each (fun x w => equiv_value x w = true) xs ws) :
    equiv_values xs ws = true := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [equiv_values, h, ih, Bool.and_self]

/-- Values that have encodings, up to equivalence, have a list of these. -/
theorem each_encode {k : Kind} {G : Value → Prop} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ w x', equiv_value x w = true ∧ Rel O P N R E T0 S k w x' ∧ G x') →
      ∃ ws xs', equiv_values xs ws = true ∧ Each (Rel O P N R E T0 S k) ws xs' ∧ ∀ x' ∈ xs', G x'
  | [], _ => ⟨[], [], by simp, .nil, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨w, x', q, r, g⟩ := h x List.mem_cons_self
    obtain ⟨ws, xs', q2, r2, g2⟩ := each_encode fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨w :: ws, x' :: xs', by simp [q, q2], .cons r r2, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact g
      · exact g2 y hy⟩

/-- Values that encode values of the input, up to equivalence, encode a list of these. -/
theorem each_decode {k : Kind} {G : Value → Prop} : ∀ {xs' : List Value},
    (∀ x' ∈ xs', ∃ x, RelE O P N R E T0 S k x x' ∧ G x) →
      ∃ xs ys', Each (Rel O P N R E T0 S k) xs ys' ∧ equiv_values ys' xs' = true ∧ ∀ x ∈ xs, G x
  | [], _ => ⟨[], [], .nil, by simp, fun _ h => by cases h⟩
  | x' :: xs', h => by
    obtain ⟨x, ⟨y', r, q⟩, g⟩ := h x' List.mem_cons_self
    obtain ⟨xs, ys', r2, q2, g2⟩ := each_decode fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨x :: xs, y' :: ys', .cons r r2, by simp [q, q2], fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact g
      · exact g2 y hy⟩

theorem entries_encode {kk kv : Kind} {G G' : Value → Prop} : ∀ {xs : List MapEntry},
    (∀ k w, .MapEntry k w ∈ xs → (∃ a a', equiv_value k a = true ∧ Rel O P N R E T0 S kk a a' ∧ G a') ∧
      ∃ b b', equiv_value w b = true ∧ Rel O P N R E T0 S kv b b' ∧ G' b') →
      ∃ ws xs', equiv_map xs ws = true ∧
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) ws xs' ∧
        ∀ k w, .MapEntry k w ∈ xs' → G k ∧ G' w
  | [], _ => ⟨[], [], by simp, .nil, fun _ _ h => by cases h⟩
  | .MapEntry k w :: xs, h => by
    obtain ⟨⟨a, a', q, r, g⟩, b, b', q', r', g'⟩ := h k w List.mem_cons_self
    obtain ⟨ws, xs', q2, r2, g2⟩ := entries_encode fun k w hy => h k w (List.mem_cons_of_mem _ hy)
    exact ⟨.MapEntry a b :: ws, .MapEntry a' b' :: xs', by simp [q, q', q2], .cons ⟨r, r'⟩ r2, fun k w hy => by
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact ⟨g, g'⟩
      · exact g2 k w hy⟩

theorem entries_decode {kk kv : Kind} {G G' : Value → Prop} : ∀ {xs' : List MapEntry},
    (∀ k' w', .MapEntry k' w' ∈ xs' → (∃ a, RelE O P N R E T0 S kk a k' ∧ G a) ∧
      ∃ b, RelE O P N R E T0 S kv b w' ∧ G' b) →
      ∃ xs ys', Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs ys' ∧
        equiv_map ys' xs' = true ∧ ∀ k w, .MapEntry k w ∈ xs → G k ∧ G' w
  | [], _ => ⟨[], [], .nil, by simp, fun _ _ h => by cases h⟩
  | .MapEntry k' w' :: xs', h => by
    obtain ⟨⟨a, ⟨a', r, q⟩, g⟩, b, ⟨b', r', q'⟩, g'⟩ := h k' w' List.mem_cons_self
    obtain ⟨xs, ys', r2, q2, g2⟩ := entries_decode fun k w hy => h k w (List.mem_cons_of_mem _ hy)
    exact ⟨.MapEntry a b :: xs, .MapEntry a' b' :: ys', .cons ⟨r, r'⟩ r2, by simp [q, q', q2], fun k w hy => by
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact ⟨g, g'⟩
      · exact g2 k w hy⟩

/-! ## Values that check -/

section Admissible
variable {L : List LambdaEntry} {gt : List Inst}

open Classical in
/-- The type in a set that checks. -/
theorem admissible_set_type {A t : Ty} {xs : List Value} (h : admissible O P L (.SetType A) (.SetV t xs) = true) :
    erase t = erase A := by
  unfold admissible at h
  obtain ⟨w, gt, h⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, -, h⟩ := h
  obtain ⟨u, ys, rfl, e, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [erase, value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact e.trans (by simpa only [erase_erase] using h.1.1)

open Classical in
/-- The types in a map that checks. -/
theorem admissible_map_type {A B t u : Ty} {xs : List MapEntry} {d : Value}
    (h : admissible O P L (.MapType A B) (.MapV t u xs d) = true) : erase t = erase A ∧ erase u = erase B := by
  unfold admissible at h
  obtain ⟨w, gt, h⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, -, h⟩ := h
  obtain ⟨k2, t2, ys, e, rfl, e1, e2, -, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [erase, value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨e1.trans (by simpa only [erase_erase] using h.1.1.1), e2.trans (by simpa only [erase_erase] using h.1.1.2)⟩

/-- A set checks where its elements do. -/
theorem admissible_set_of (hO : O.Sound) (hR : O.Respects) {A t : Ty} {xs : List Value} (ht : erase t = erase A)
    (hd : ∃ fuel, distinct_values O P fuel xs = .Ok true)
    (h : ∀ x ∈ xs, admissible O P L A x = true) : admissible O P L (.SetType A) (.SetV t xs) = true := by
  obtain ⟨ws, hE, hw⟩ := Each.exists (R := fun x w => equiv_value x w = true)
    (Q := fun w => ∃ gt, instances_ok P gt gt = true ∧ value_checks O P gt L (erase A) w = true) fun x hx =>
      let ⟨w, gt, h1, h2, h3⟩ := admissible_iff.1 (h x hx)
      ⟨w, ⟨gt, h2, h3⟩, h1⟩
  obtain ⟨g, h1, -, h2⟩ := Inox.Joined.combine_checks (O := O) (P := P) (L := L) (ws.map fun w => (A, w)) fun p hp => by
    obtain ⟨w, hm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨gt, g1, g2⟩ := hw w hm
    exact ⟨gt, g1, Inox.Joined.funsOk_of_ok g1, g2⟩
  refine admissible_iff.2 ⟨.SetV t ws, g, Inox.Equivalent.ev_set (values_of_each hE), h1, ?_⟩
  obtain ⟨fuel, hd⟩ := hd
  rw [Inox.QEquiv.distinct_eq hR (values_of_each hE)] at hd
  simp only [erase, value_checks, erase_erase, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ht, prims_distinct_of_values hO.toSoundRest hd, fuel, hd⟩,
    all_check_of fun w hm => h2 (A, w) (List.mem_map_of_mem hm)⟩

/-- A map checks where its default, keys and values do. -/
theorem admissible_map_of (hO : O.Sound) (hR : O.Respects) {A B t u : Ty} {xs : List MapEntry} {d : Value}
    (ht : erase t = erase A) (hu : erase u = erase B)
    (hn : ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true) (hd : admissible O P L B d = true)
    (h : ∀ k w, .MapEntry k w ∈ xs → admissible O P L A k = true ∧ admissible O P L B w = true) :
    admissible O P L (.MapType A B) (.MapV t u xs d) = true := by
  let Q := fun (T : Ty) w => ∃ gt, instances_ok P gt gt = true ∧ value_checks O P gt L (erase T) w = true
  obtain ⟨d1, gd, q, gd1, gd2⟩ := admissible_iff.1 hd
  have : ∀ {xs : List MapEntry}, (∀ k w, .MapEntry k w ∈ xs → admissible O P L A k = true ∧
      admissible O P L B w = true) → ∃ ws, equiv_map xs ws = true ∧ ∀ k w, .MapEntry k w ∈ ws → Q A k ∧ Q B w := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨[], by simp, fun _ _ h => by cases h⟩
    | cons e xs ih =>
      intro h
      obtain ⟨k, w⟩ := e
      obtain ⟨ws, q, hw⟩ := ih fun k w hm => h k w (List.mem_cons_of_mem _ hm)
      obtain ⟨a, g1, q1, i1, c1⟩ := admissible_iff.1 (h k w List.mem_cons_self).1
      obtain ⟨b, g2, q2, i2, c2⟩ := admissible_iff.1 (h k w List.mem_cons_self).2
      exact ⟨.MapEntry a b :: ws, by simp [q, q1, q2], fun k w hm => by
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact ⟨⟨g1, i1, c1⟩, g2, i2, c2⟩
        · exact hw k w hm⟩
  obtain ⟨ws, q2, hw⟩ := this h
  obtain ⟨g, h1, -, h2⟩ := Inox.Joined.combine_checks (O := O) (P := P) (L := L)
      ((B, d1) :: ws.flatMap fun | .MapEntry k w => [(A, k), (B, w)]) fun p hp => by
    have : Q p.1 p.2 := by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨gd, gd1, gd2⟩
      · obtain ⟨⟨k, w⟩, hm, hp⟩ := List.mem_flatMap.1 hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact (hw k w hm).1
        · exact (hw k w hm).2
    obtain ⟨gt, g1, g2⟩ := this
    exact ⟨gt, g1, Inox.Joined.funsOk_of_ok g1, g2⟩
  refine admissible_iff.2 ⟨.MapV t u ws d1, g, Inox.Equivalent.ev_map q2 q, h1, ?_⟩
  obtain ⟨fuel, hn⟩ := hn
  rw [Inox.QEquiv.distinct_eq hR (Inox.QEquiv.map_keys_ev q2)] at hn
  simp only [erase, value_checks, erase_erase, Bool.and_eq_true, decide_eq_true_eq]
  have c := map_check_of (O := O) (P0 := P) (gt0 := g) (L0 := L) (k := erase A) (w := erase B) (xs := ws) fun k w hm =>
    ⟨h2 (A, k) (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hm, by simp⟩)),
      h2 (B, w) (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hm, by simp⟩))⟩
  exact ⟨⟨⟨ht, hu⟩, prims_distinct_of_values hO.toSoundRest hn, fuel, hn⟩, c, h2 (B, d1) List.mem_cons_self⟩

end Admissible

/-! ## Typing -/

/-- Values are typed alike in environments of equivalent values. -/
theorem sq_envEV {vars vars' : List Binding} (h : EnvEV vars vars') (Q : Program) (tys : List TypeBinding) (v : Value)
    (t : Ty) : QEquiv.SQ (.has_type Q (.Env tys vars) v t) (.has_type Q (.Env tys vars') v t) := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil t
  exact .inr (.step (.has_type (Inox.Equivalent.eqv_refl v)
    ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps, Inox.Equivalent.Rel.same hd h⟩))

theorem has_type_envEV (hT : O.Answered) {vars vars' : List Binding} (h : EnvEV vars vars') (Q : Program)
    (tys : List TypeBinding) (v : Value) (t : Ty) :
    O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env tys vars') v t :=
  hT.respecting _ _ (sq_envEV h Q tys v t)

/-- A variable whose values relate, up to equivalence, extends `VarsRel`. -/
theorem VarsRel.cons {Γ : List (Id × Kind)} {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars')
    (x : Id) {k : Kind} {v v' : Value} (h : RelE O P N R E T0 S k v v') :
    VarsRel O P N R E T0 S ((x, k) :: Γ) (.Binding x v :: vars) (.Binding x v' :: vars') := by
  obtain ⟨V, hE, hL⟩ := hΓ
  obtain ⟨w, hr, q⟩ := h
  refine ⟨.Binding x w :: V, envEV_cons hE x q, fun y ky hy => ?_⟩
  simp only [List.lookup_cons] at hy
  by_cases e : y = x
  · subst e
    simp only [beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    exact ⟨v, w, by simp [lookup_var], by simp [lookup_var], hr⟩
  · have e' : (y == x) = false := by simpa using e
    simp only [e'] at hy
    obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
    exact ⟨a, a', by simpa [lookup_var, e] using h3, by simpa [lookup_var, e] using h4, h5⟩

section Wfc
variable (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env}

section
include hT

theorem wfc_all_have {A : Ty} : ∀ xs, (∀ x ∈ xs, O.WFC (.has_type Q env x A)) → O.WFC (.all_have_type Q env xs A)
  | [], _ => Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
  | x :: xs, h => wfc_of hT fun qa1 qa2 h1 h2 e => by
    have w1 := h x List.mem_cons_self
    have w2 := wfc_all_have xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 w1, wfc_answer hT h1 w2] at e
    rwa [wfc_answer hT h2 w1, wfc_answer hT h2 w2]

/-- Whether a value is a set of a type is determined where this is so for the elements. -/
theorem wfc_setType {A : Ty} {v : Value} (h : ∀ t xs, v = .SetV t xs → ∀ x ∈ xs, O.WFC (.has_type Q env x A)) :
    O.WFC (.has_type Q env v (.SetType A)) := by
  cases v with
  | SetV b xs =>
    have w := wfc_all_have hT xs (h b xs rfl)
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 w] at e
    rwa [wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

theorem wfc_map_has {A B : Ty} : ∀ xs, (∀ k w, .MapEntry k w ∈ xs → O.WFC (.has_type Q env k A) ∧
    O.WFC (.has_type Q env w B)) → O.WFC (.map_has_type Q env xs A B)
  | [], _ => Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
  | .MapEntry k w :: xs, h => wfc_of hT fun qa1 qa2 h1 h2 e => by
    obtain ⟨hA, hB⟩ := h k w List.mem_cons_self
    have hr := wfc_map_has xs fun k w hm => h k w (List.mem_cons_of_mem _ hm)
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 hA, wfc_answer hT h1 hB, wfc_answer hT h1 hr] at e
    rwa [wfc_answer hT h2 hA, wfc_answer hT h2 hB, wfc_answer hT h2 hr]

/-- Whether a value is a map of a type is determined where this is so for the keys and values. -/
theorem wfc_mapType {A B : Ty} {v : Value} (h : ∀ t u xs d, v = .MapV t u xs d → O.WFC (.has_type Q env d B) ∧
    ∀ k w, .MapEntry k w ∈ xs → O.WFC (.has_type Q env k A) ∧ O.WFC (.has_type Q env w B)) : O.WFC (.has_type Q env v (.MapType A B)) := by
  cases v with
  | MapV kt vt xs d =>
    obtain ⟨hd, h⟩ := h kt vt xs d rfl
    have w := wfc_map_has hT xs h
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 hd, wfc_answer hT h1 w] at e
    rwa [wfc_answer hT h2 hd, wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- Whether a value is a dependent tuple of one component is determined where this is so for it. -/
theorem wfc_sigmaNil {U : Ty} {v : Value} (h : ∀ u us, v = .TupleV (u :: us) → O.WFC (.has_type Q env u U)) :
    O.WFC (.has_type Q env v (.SigmaType [] U)) := by
  cases v with
  | TupleV vs =>
    have w : O.WFC (.sigma_has_type Q env vs [] U) := by
      match vs with
      | [u] =>
        have h := h u [] rfl
        refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
        simp only [Oracle.rhsWith] at e ⊢
        rw [wfc_answer hT h1 h] at e
        rwa [wfc_answer hT h2 h]
      | [] => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
      | _ :: _ :: _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 w] at e
    rwa [wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- Whether a value is a dependent tuple is determined where this is so for its first component, and for the
others where the first is of its type. -/
theorem wfc_sigmaCons {x : Id} {A U : Ty} {ps : List Param} {v : Value} (h : ∀ u us, v = .TupleV (u :: us) →
    O.WFC (.has_type Q env u A) ∧ (O.has_type Q env u A = true →
      O.WFC (.has_type Q (env_bind env x u) (.TupleV us) (.SigmaType ps U)))) : O.WFC (.has_type Q env v (.SigmaType (.Param x A :: ps) U)) := by
  cases v with
  | TupleV vs =>
    have w : O.WFC (.sigma_has_type Q env vs (.Param x A :: ps) U) := by
      cases vs with
      | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
      | cons v vs =>
        obtain ⟨hA, h⟩ := h v vs rfl
        refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
        simp only [Oracle.rhsWith, Bool.and_eq_true] at e ⊢
        obtain ⟨e1, e2⟩ := e
        rw [wfc_answer hT h1 hA] at e1
        have w := hT.wfc_asked (r := .sigma_has_type Q (env_bind env x v) vs ps U)
          (fun qa => by simp only [Oracle.rhsWith]) (h e1)
        rw [wfc_answer hT h1 w] at e2
        rw [wfc_answer hT h2 hA, wfc_answer hT h2 w]
        exact ⟨e1, e2⟩
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 w] at e
    rwa [wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

end

include hO hT

/-- The components of a dependent tuple are typed in turn. -/
theorem sigma_cons_typed_iff {v : Value} {x : Id} {A U : Ty} {ps : List Param} :
    O.has_type Q env v (.SigmaType (.Param x A :: ps) U) = true ↔ ∃ w ws, v = .TupleV (w :: ws) ∧
      O.has_type Q env w A = true ∧ O.has_type Q (env_bind env x w) (.TupleV ws) (.SigmaType ps U) = true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rw [(hT.so hO).sigma_has_type _ _ _ _ _ (hT.wf (q := .sigma_has_type ..) h)] at h
    rename_i vs
    cases vs with
    | nil => simp at h
    | cons w ws =>
      simp only [Bool.and_eq_true] at h
      exact ⟨w, ws, rfl, h.1, hT.has_type_up hO (by simpa only [Oracle.rhsWith, Oracle.answer] using h.2)⟩
  · rintro ⟨w, ws, rfl, h1, h2⟩
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h2)] at h2
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, Oracle.answer]
    refine hT.up_pos hO (q := .sigma_has_type Q env (w :: ws) (.Param x A :: ps) U) (fun qa qa' hm h => ?_)
      (by simp only [Oracle.rhsWith, Oracle.answer, h1, h2, Bool.and_self])
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
    exact ⟨hm _ (by simp [Question.IsExt]) h.1, hm _ (by simp [Question.IsExt]) h.2⟩

theorem sigma_nil_typed_iff {v : Value} {U : Ty} :
    O.has_type Q env v (.SigmaType [] U) = true ↔ ∃ u, v = .TupleV [u] ∧ O.has_type Q env u U = true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rw [(hT.so hO).sigma_has_type _ _ _ _ _ (hT.wf (q := .sigma_has_type ..) h)] at h
    rename_i vs
    match vs with
    | [] => simp at h
    | [u] => exact ⟨u, rfl, h⟩
    | _ :: _ :: _ => simp at h
  · rintro ⟨u, rfl, h⟩
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, Oracle.answer]
    refine hT.up_pos hO (q := .sigma_has_type Q env [u] [] U) (fun qa qa' hm h => ?_)
      (by simp only [Oracle.rhsWith, Oracle.answer, h])
    simp only [Oracle.rhsWith] at h ⊢
    exact hm _ (by simp [Question.IsExt]) h

end Wfc

/-! ## Encodings -/

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- Whether a value is of the encoder's bags doesn't depend on the variables: the type of their elements isn't in
their scope. -/
theorem wrap_typed_vars {A' : Ty} (hw : ∀ x, O.WF (.has_type P (.Env [] []) x A')) {vars : List Binding} {v' : Value}
    (h : O.has_type P (.Env [] vars) v' (.ADTType N.wbag [A']) = true) (vars' : List Binding) :
    O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨c, args, rfl, -, ht, hto⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap hB.onlyWrap h
  have eP : erase_all (O.resolve_all [] [A']) = [erase A'] := by
    rw [Inox.Bridge.resolve_all_empty hO]; simp only [erase_all]
  have hto := hto _ eP
  rw [eP] at ht hto ⊢
  obtain ⟨d, ks, sh⟩ := ht.shape
  exact hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP hto (shape_of sh fun k' hk' =>
    hO.det_true (hw k') (shape_keys sh k' hk')) vars')

/-- A tidy tree that relates to a typed bag of refined elements is of the encoded type, where the equality of the
encoded program keeps the typing of the encoded elements (`heq`): its keys are equal to keys of the encoding of the bag
that `hA` gives, as they have positive multiplicities. -/
theorem sumTree_typed {A A' : Ty} {i : Nat}
    (hA : TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i))
    (hw : ∀ x, O.WF (.has_type P (.Env [] []) x A'))
    (heq : ∀ fuel x y, O.has_type P (.Env [] []) x A' = true → O.value_eq P fuel x y = .Ok true →
      O.has_type P (.Env [] []) y A' = true)
    {vars : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S (.bag i) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.BagType A) = true)
    {tps : List Ty} {t : Value} (he : v' = .ADTV N.wrap tps [t]) (ht : SumTree N t) (vars' : List Binding) :
    O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨v'', t1, hr''⟩ := hA.fwd vars [] v hv
  cases hr with
  | bag _ b xs c args _ henc _ _ hto hfo =>
  simp only [Value.ADTV.injEq, List.cons.injEq] at he
  obtain ⟨-, -, rfl, -⟩ := he
  cases hr'' with
  | bag _ _ _ c2 args2 _ henc2 _ _ hto2 =>
  obtain ⟨c3, args3, e3, -, ht3, -⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
    hB.onlyWrap t1
  simp only [Value.ADTV.injEq, List.cons.injEq] at e3
  obtain ⟨-, eP, ⟨rfl, -, rfl⟩, -⟩ := e3
  rw [← eP] at ht3
  obtain ⟨d2, ks2, sh2⟩ := ht3.shape
  obtain ⟨⟨d, ks, sh⟩, hm⟩ := henc
  have keys : ∀ k' ∈ ks, O.has_type P (.Env [] []) k' A' = true := by
    intro k' hk
    obtain ⟨w, hwk⟩ := shape_keys sh k' hk
    obtain ⟨D, hD⟩ := (hB.key i hfo).eq w k' w k' hwk hwk
    rw [(hB.keyS i hfo).refl w ⟨k', hwk⟩] at hD
    obtain ⟨d1, m1⟩ := hm w k' hwk
    have pos := (sumTree_mult_pos m1 ht sh).2 k' hk D hD
    obtain ⟨d3, m3⟩ := henc2.2 w k' hwk
    obtain ⟨k, hk2, hv⟩ := mult_pos_key m3 hto2 pos sh2
    exact heq d3 k k' (shape_keys sh2 k hk2) (hv d3 (Int.le_refl _))
  exact hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP.symm hto
    (shape_of sh fun k' hk' => hO.det_true (hw k') (keys k' hk')) vars')

omit hB in
/-- The elements of a set are below its size. -/
theorem SizeBelow.set {m : Option Nat} {t : Ty} {xs : List Value} (h : SizeBelow m (.SetV t xs)) {x : Value} (hx : x ∈ xs) :
    SizeBelow m x :=
  h.of_lt (by have := List.sizeOf_lt_of_mem hx; simp only [Value.SetV.sizeOf_spec]; omega)

omit hB in
/-- The default, keys and values of a map are below its size. -/
theorem SizeBelow.map {m : Option Nat} {t u : Ty} {xs : List MapEntry} {d : Value} (h : SizeBelow m (.MapV t u xs d)) :
    SizeBelow m d ∧ ∀ k w, .MapEntry k w ∈ xs → SizeBelow m k ∧ SizeBelow m w := by
  refine ⟨h.of_lt (by simp only [Value.MapV.sizeOf_spec]; omega), fun k w hx => ?_⟩
  have := List.sizeOf_lt_of_mem hx
  simp only [MapEntry.MapEntry.sizeOf_spec] at this
  constructor <;> exact h.of_lt (by simp only [Value.MapV.sizeOf_spec]; omega)

/-- Sets have encodings where their elements do. -/
theorem set_refEnc {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (hn : noBag N (erase A) = true)
    (h : RefEncAt O Ps P N R E T0 S m a Γ A A' k) :
    RefEncAt O Ps P N R E T0 S m a Γ (.SetType A) (.SetType A') (.set k) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨by simp only [erase, encTy, h.erased], fun ha0 vars vars' v v' hm hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_,
    fun vars vars0 v hm hΓ0 hv => ?_⟩
  · rw [← has_type_ev hT hE]
    rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
    simp only [erase, encTy] at hc
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    obtain ⟨_, _, e, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    simp only [env_types, res] at hb
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_, (distinct_rel hB hx).1 hd⟩
    · simp only [env_types, res]
      rw [ht.1, hb, h.erased]
    · obtain ⟨x, hx1, hr⟩ := hx.symm.left' x' hx'
      exact h.pair ha0 vars vars' x x' (hm.set hx1) hΓ ⟨hr.toE, admissible_set hc x' hx'⟩ (htv.set_inv x') (ha x hx1)
  · obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_typed_iff hO hT).1 hv
    obtain ⟨ws, xs', q, hr, hx'⟩ := each_encode fun x hx1 => h.fwd vars vars0 x (hm.set hx1) hΓ0 (hx x hx1)
    simp only [env_types, res] at hb
    obtain ⟨b', eb, ht⟩ := tyEnc_right (N := N) b (by rw [hb]; exact hn)
    have q' : equiv_value (.SetV b xs) (.SetV b ws) = true := Inox.Equivalent.ev_set q
    refine ⟨_, _, q', rel_set hr ht, fun vars' hΓ => ?_⟩
    rw [has_type_ev hT q'] at hv
    obtain ⟨_, _, e, -, -, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hm => hx' x' hm vars' hΓ, (distinct_rel hB hr).1 hd⟩
    simp only [env_types, res]
    rw [ht.1, hb, h.erased]

/-- Maps have encodings where their keys and values do. -/
theorem map_refEnc {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (hn : noBag N (erase A) = true)
    (hn' : noBag N (erase B) = true) (hkk : S.keyTy (fun i T => T = T0 i) kk (erase A)) (hA : RefEncAt O Ps P N R E T0 S m a Γ A A' kk)
    (hV : RefEncAt O Ps P N R E T0 S m a Γ B B' kv) :
    RefEncAt O Ps P N R E T0 S m a Γ (.MapType A B) (.MapType A' B') (.map kk kv) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  refine ⟨by simp only [erase, encTy, hA.erased, hV.erased], fun ha0 vars vars' v v' hm hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_,
    fun vars vars0 v hm hΓ0 hv => ?_⟩
  · rw [← has_type_ev hT hE]
    rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
    simp only [erase, encTy] at hc
    obtain ⟨t, t', u, u', xs, xs', d, d', rfl, rfl, hx, hd, ht, hu⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, hb, hb', td, ha, hn⟩ := (map_typed_iff hO hT).1 hv
    cases e
    simp only [env_types, res] at hb hb'
    obtain ⟨cd, cx⟩ := admissible_map hc
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
      hV.pair ha0 vars vars' d d' hm.map.1 hΓ ⟨hd.toE, cd⟩ (htv.map_inv d' d').2 td,
      fun k' w' hm2 => ?_, (distinct_rel hB hx.keys).1 hn⟩
    · simp only [env_types, res]; rw [ht.1, hb, hA.erased]
    · simp only [env_types, res]; rw [hu.1, hb', hV.erased]
    · obtain ⟨⟨k, w⟩, hm1, hr⟩ := hx.symm.left' _ hm2
      exact ⟨hA.pair ha0 vars vars' k k' (hm.map.2 k w hm1).1 hΓ ⟨hr.1.toE, (cx k' w' hm2).1⟩ (htv.map_inv k' w').1 (ha k w hm1).1,
        hV.pair ha0 vars vars' w w' (hm.map.2 k w hm1).2 hΓ ⟨hr.2.toE, (cx k' w' hm2).2⟩ (htv.map_inv k' w').2 (ha k w hm1).2⟩
  · obtain ⟨b, c, xs, d, rfl, hb, hc, hd, hx, -⟩ := (map_typed_iff hO hT).1 hv
    obtain ⟨d1, d', q1, r1, h1⟩ := hV.fwd vars vars0 d hm.map.1 hΓ0 hd
    obtain ⟨ws, xs', q, hr, hx'⟩ := entries_encode fun k w h1 =>
      ⟨hA.fwd vars vars0 k (hm.map.2 k w h1).1 hΓ0 (hx k w h1).1,
        hV.fwd vars vars0 w (hm.map.2 k w h1).2 hΓ0 (hx k w h1).2⟩
    simp only [env_types, res] at hb hc
    obtain ⟨b', eb, ht⟩ := tyEnc_right (N := N) b (by rw [hb]; exact hn)
    obtain ⟨c', ec, ht'⟩ := tyEnc_right (N := N) c (by rw [hc]; exact hn')
    have q' : equiv_value (.MapV b c xs d) (.MapV b c ws d1) = true := Inox.Equivalent.ev_map q q1
    refine ⟨_, _, q', rel_map hr r1 ht ht' (by rw [hb]; exact hkk), fun vars' hΓ => ?_⟩
    rw [has_type_ev hT q'] at hv
    obtain ⟨_, _, _, _, e, -, -, -, -, hu⟩ := (map_typed_iff hO hT).1 hv
    cases e
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_, h1 vars' hΓ,
      fun k w hm => ⟨(hx' k w hm).1 vars' hΓ, (hx' k w hm).2 vars' hΓ⟩, (distinct_rel hB hr.keys).1 hu⟩
    · simp only [env_types, res]; rw [ht.1, hb, hA.erased]
    · simp only [env_types, res]; rw [ht'.1, hc, hV.erased]

/-- The last component of a dependent tuple has encodings, and so do tuples of it alone. -/
theorem sigmaLast_refEnc {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefEncAt O Ps P N R E T0 S m a Γ U U' k) :
    RefEncAt O Ps P N R E T0 S m a Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k]) := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨by simp only [erase, erase_params, append_types, encTy, encTys, h.erased],
    fun ha0 vars vars' v v' hm hΓ ⟨⟨w', hr, hE⟩, hc⟩ htv hv => ?_, fun vars vars0 v hm hΓ0 hv => ?_⟩
  · simp only [erase, erase_params, append_types, encTy, encTys] at hc
    obtain ⟨u, rfl, hu⟩ := (sigma_nil_typed_iff hO hT).1 hv
    cases hr with
    | tupleCons r1 r2 =>
      cases r2
      obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases ys with
      | nil => simp at q
      | cons y ys =>
      cases ys with
      | cons _ _ => simp at q
      | nil =>
      simp only [equiv_values, Bool.and_true] at q
      exact (sigma_nil_typed_iff hO hT).2 ⟨_, rfl,
        h.pair ha0 vars vars' _ _ hm.cons.1 hΓ ⟨⟨_, r1, q⟩, (admissible_cons hc).1⟩ htv.sigmaLast_inv hu⟩
  · obtain ⟨u, rfl, hu⟩ := (sigma_nil_typed_iff hO hT).1 hv
    obtain ⟨w, v', q, r, t⟩ := h.fwd vars vars0 u hm.cons.1 hΓ0 hu
    exact ⟨.TupleV [w], .TupleV [v'], Inox.Equivalent.ev_tuple
      (show equiv_values [u] [w] = true by simp [q]), .tupleCons r .tupleNil, fun vars' hΓ =>
      (sigma_nil_typed_iff hO hT).2 ⟨v', rfl, t vars' hΓ⟩⟩

/-- Dependent tuples have encodings where their first component does, and the others in its scope. -/
theorem sigmaCons_refEnc {m : Option Nat} {a : Bool} {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
    {ks : List Kind} (h : RefEncAt O Ps P N R E T0 S m a Γ A A' k)
    (hr : RefEncAt O Ps P N R E T0 S m a ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
    RefEncAt O Ps P N R E T0 S m a Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U')
      (.tuple (k :: ks)) := by
  have hO := hB.sound
  have hT := hB.typing
  have er := hr.erased
  simp only [erase, encTy, Ty.TupleType.injEq] at er
  refine ⟨by simp only [erase, erase_params, append_types, encTy, encTys, h.erased, er],
    fun ha0 vars vars' v v' hm hΓ ⟨⟨w', hr0, hE⟩, hc⟩ htv hv => ?_, fun vars vars0 v hm hΓ0 hv => ?_⟩
  · simp only [erase, erase_params, append_types, encTy, encTys] at hc
    obtain ⟨a, as, rfl, h1, h2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    cases hr0 with
    | tupleCons r1 r2 =>
      obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases ys with
      | nil => simp at q
      | cons y ys =>
      simp only [equiv_values, Bool.and_eq_true] at q
      have c := admissible_cons hc
      have ht := htv.sigmaCons_inv
      exact (sigma_cons_typed_iff hO hT).2 ⟨_, _, rfl, h.pair ha0 vars vars' _ _ hm.cons.1 hΓ
          ⟨⟨_, r1, q.1⟩, c.1⟩ ht.1 h1, hr.pair ha0 _ _ _ _ hm.cons.2 (hΓ.cons x ⟨_, r1, q.1⟩) ⟨⟨_, r2, Inox.Equivalent.ev_tuple q.2⟩,
          by simpa only [erase, encTy] using c.2⟩ ht.2 h2⟩
  · obtain ⟨a, as, rfl, h1, h2⟩ := (sigma_cons_typed_iff hO hT).1 hv
    obtain ⟨w1, v1, q1, r1, t1⟩ := h.fwd vars vars0 a hm.cons.1 hΓ0 h1
    -- the other components, where the first has the equivalent value that has an encoding
    simp only [env_bind] at h2
    rw [has_type_envEV hT (envEV_cons (envEV_refl vars) x q1)] at h2
    obtain ⟨W, w1', q2, r2, t2⟩ := hr.fwd _ _ _ hm.cons.2 (hΓ0.cons x r1.toE) h2
    obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
    obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
    cases e
    exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
      (show equiv_values (a :: as) (w1 :: ws) = true by simp [q1, q2]), .tupleCons r1 r2,
      fun vars' hΓ => (sigma_cons_typed_iff hO hT).2 ⟨_, _, rfl, t1 vars' hΓ, t2 _ (hΓ.cons x r1.toE)⟩⟩

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- **The values of the types of `RefTy` have encodings**, of what the encoder makes of the type, where the
variables in scope have values that relate; of those below a size `m`, where this holds of the sorts of `inst`, but
for those in the results of functions, where it holds of any size. -/
theorem refTy_encAt {pos : Bool → Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List (Id × Kind) → List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List (Id × Kind) → List Param → List Param → Ty → List Kind → Kind → Prop} {bag : Ty → Ty → Nat → Prop}
    {srt : Id → List Id → Prop} {inst : Bool → Bool → Id → List Ty → List Ty → Kind → Prop}
    {key : Kind → Ty → Prop} (hkey : ∀ k t, key k t → S.keyTy (fun i T => T = T0 i) k t)
    (hpos : ∀ a t k, pos a t k → erase t = t ∧
      (a = false → PosPair O Ps P N R E T0 S t k) ∧ ∀ n, FwdBelow O Ps P N R E T0 S t (encTy N t) k n)
    (hpred : ∀ Γ k x p p', pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.holds Ps (.Env [] (.Binding x v :: vars)) p = true →
        O.holds P (.Env [] (.Binding x v' :: vars')) p' = true)
    (hfn : ∀ Γ ts ts' u ks k, fn Γ ts ts' u ks k → FnEnc O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts)
      (erase_all ts') (HaveQ Ps ts) (HaveQ P ts') u ks k)
    (hpi : ∀ Γ ps ps' u ks k, pi Γ ps ps' u ks k → param_ids ps' = param_ids ps ∧ FnEnc O Ps P N R E T0 S Γ
      (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps') u ks k)
    (hbag : ∀ A A' i, bag A A' i → erase A' = encTy N (erase A) ∧
      (∀ x, O.WF (.has_type P (.Env [] []) x A')) ∧
        TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i))
    {m0 : Option Nat} (hinst : ∀ a d s args args' k, inst a d s args args' k → ∀ Γ m, (d = true → m = none) →
      (d = false → m = m0) → RefEncAt O Ps P N R E T0 S m a Γ (.ADTType s args) (.ADTType s args') k)
    {fld : Ty → Kind → Prop} (hFB : FieldBase N fld) (hD : FieldSorts S N fld srt)
    (hfld : ∀ a t k, fld t k → ClosedTy O t ∧ pos a t k) {a d : Bool} {Γ : List (Id × Kind)}
    {T T' : Ty} {k : Kind} (h : RefTy N pos pred fn pi bag srt inst key a d Γ T T' k) : ∀ m, (d = true → m = none) →
      (d = false → m = m0) → RefEncAt O Ps P N R E T0 S m a Γ T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  have base : ∀ (a : Bool) (Γ : List (Id × Kind)) (t : Ty) (k : Kind), pos a t k →
      RefEnc O Ps P N R E T0 S a Γ t (encTy N t) k := by
    intro a Γ t k h
    obtain ⟨e, h, hf⟩ := hpos a t k h
    refine .of (by rw [erase_enc]) (fun ha vars vars' v v' _ hr htv hv => h ha vars vars' v v' (by rwa [e] at hr) htv hv)
      fun vars vars0 v hΓ0 hv => ?_
    rw [has_type_vars hO hT e Ps vars []] at hv
    obtain ⟨w, v', q, t1, hr⟩ := hf _ v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, hr, fun vars' _ => by
      rw [has_type_vars hO hT (by rw [erase_enc, e]) P vars' []]; exact t1⟩
  induction h with
  | base h => exact fun m _ _ => (base _ _ _ _ h).below m
  | @bag d Γ A A' i h =>
    refine fun m _ _ => RefEnc.below ?_ m
    obtain ⟨e, hw, h⟩ := hbag A A' i h
    refine .of (by simp only [erase, erase_all, encTy, e]) (fun h => (by cases h)) fun vars vars0 v _ hv => ?_
    obtain ⟨v', t1, hr⟩ := h.fwd vars vars0 v hv
    exact ⟨v, v', Inox.Equivalent.eqv_refl v, hr, fun vars' _ => wrap_typed_vars hB.toBaseCore hw t1 vars'⟩
  | @resBag d Γ A A' i h hrf hb =>
    refine fun m _ _ => RefEnc.below ?_ m
    obtain ⟨e, hw, h⟩ := hbag A A' i h
    refine .of (by simp only [erase, erase_all, encTy, e]) (fun _ vars vars' v v' _ hr htv hv => ?_)
      fun vars vars0 v _ hv => ?_
    · obtain ⟨⟨w', hw', hE⟩, -⟩ := hr
      cases htv with
      | free hf => simp only [tidyFree, hrf] at hf; cases hf
      | @bag _ tps t ht =>
        obtain ⟨ws, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hE)
        match ws, q with
        | [t2], q =>
          simp only [equiv_values, Bool.and_eq_true] at q
          rw [← has_type_ev hT hE]
          exact sumTree_typed hB.toBaseCore h hw (fun fuel x y hx he => baseRef_eq hO hT hb fuel x y hx he) hw' hv rfl
            (ht.ev q.1) vars'
        | [], q | _ :: _ :: _, q => simp at q
    · obtain ⟨v', t1, hr⟩ := h.fwd vars vars0 v hv
      exact ⟨v, v', Inox.Equivalent.eqv_refl v, hr, fun vars' _ => wrap_typed_vars hB.toBaseCore hw t1 vars'⟩
  | @refine a d Γ t t' k x p p' _ hp ih =>
    intro m hd hm0
    have ih := ih m hd hm0
    refine ⟨by simpa only [erase] using ih.erased, fun ha0 vars vars' v v' hm hΓ hr htv hv => ?_,
      fun vars vars0 v hm hΓ0 hv => ?_⟩
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      have t1 := ih.pair ha0 vars vars' v v' hm hΓ (by simpa only [erase] using hr) htv.refine_inv h1
      obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
      rw [← has_type_ev hT hE] at t1 ⊢
      exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, hpred _ _ _ _ _ hp vars vars' v w' hΓ hw h2⟩
    · obtain ⟨w, v', q, hr, t1⟩ := ih.fwd vars vars0 v hm hΓ0 ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
      rw [has_type_ev hT q] at hv
      exact ⟨w, v', q, hr, fun vars' hΓ => (refine_iff hO hT _ _ _ _ _ _ _).2
        ⟨t1 vars' hΓ, hpred _ _ _ _ _ hp vars vars' w v' hΓ hr ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).2⟩⟩
  | fn hf _ ih =>
    exact fun m _ _ => (fn_refEnc hB hR hK hSo hF htot hFt hs ha (hfn _ _ _ _ _ _ hf)
      (ih none (fun _ => rfl) (fun h => by cases h))).below m
  | pi hf _ ih =>
    obtain ⟨h1, h2⟩ := hpi _ _ _ _ _ _ hf
    exact fun m _ _ => (pi_refEnc hB hR hK hSo hF htot hFt hs ha h2 h1 (ih none (fun _ => rfl) (fun h => by cases h))).below m
  | @tupleCons a d Γ t t' ts ts' k ks _ _ ih ihr =>
    intro m hd hm0
    have ih := ih m hd hm0
    have ihr := ihr m hd hm0
    have er := ihr.erased
    simp only [erase, encTy, Ty.TupleType.injEq] at er
    refine ⟨by simp only [erase, erase_all, encTy, encTys, ih.erased, er], fun ha0 vars vars' v v' hm hΓ hr htv hv => ?_,
      fun vars vars0 v hm hΓ0 hv => ?_⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hr
      cases hw with
      | tupleCons r1 r2 =>
        obtain ⟨ys, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
        cases ys with
        | nil => simp at q
        | cons y ys =>
        simp only [equiv_values, Bool.and_eq_true] at q
        simp only [erase, erase_all, encTy, encTys] at hc
        have c := admissible_cons hc
        have ht := htv.tuple_inv
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.pair ha0 vars vars' _ _ hm.cons.1 hΓ ⟨⟨_, r1, q.1⟩, c.1⟩ ht.1 h1,
          ihr.pair ha0 vars vars' _ _ hm.cons.2 hΓ ⟨⟨_, r2, Inox.Equivalent.ev_tuple q.2⟩,
            by simpa only [erase, encTy] using c.2⟩ ht.2 h2⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨w1, v1, q1, r1, t1⟩ := ih.fwd vars vars0 a hm.cons.1 hΓ0 h1
      obtain ⟨W, w1', q2, r2, t2⟩ := ihr.fwd vars vars0 _ hm.cons.2 hΓ0 h2
      obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
      obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
      cases e
      exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
        (show equiv_values (a :: as) (w1 :: ws) = true by simp [q1, q2]), .tupleCons r1 r2,
        fun vars' hΓ => (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1 vars' hΓ, t2 vars' hΓ⟩⟩
  | inst h => exact fun m hd hm0 => hinst _ _ _ _ _ _ h _ m hd hm0
  | set _ hn ih => exact fun m hd hm => set_refEnc hB.toBaseCore hn (ih m hd hm)
  | map _ _ hn hn' hkk ih ih' => exact fun m hd hm => map_refEnc hB.toBaseCore hn hn' (hkey _ _ hkk) (ih m hd hm) (ih' m hd hm)
  | sigmaLast _ ih => exact fun m hd hm => sigmaLast_refEnc hB.toBaseCore (ih m hd hm)
  | sigmaCons _ _ ih ihr => exact fun m hd hm => sigmaCons_refEnc hB.toBaseCore (ih m hd hm) (ihr m hd hm)
  | @sort a _ _ _ _ _ _ _ hs hl hl' hk hn _ ih =>
    refine fun m _ _ => RefEnc.below (sort_refEnc hB.toBaseCore hFB hD (fun t k h => ?_) hs hl hl' hk hn
      (fun j A A' k h1 h2 h3 => ih j A A' k h1 h2 h3 none (fun _ => rfl) (fun h => by cases h)) _) m
    have := base a [] t k (hfld a t k h).2
    rw [(hFB t k h).2.2.2.2.1] at this
    exact ⟨(hfld a t k h).1, this⟩

end

end Inox.Encoded
