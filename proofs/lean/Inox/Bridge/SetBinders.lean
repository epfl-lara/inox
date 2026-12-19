/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Binders

/-!
# Quantifiers over sets and maps

The parameter of a quantifier may be of a type of `QBindTy`: a type of `QBaseTy`, or a set or a
map of such types, nested. Its values for the bridge (`HasV`) are those whose elements, keys and
values have their types; the program also asks that the elements of a set and the keys of a map be
distinct, which the SMT values of the bridge are where the values are (`NodupV`).
Where they are, the program gives the value the type, whatever the environment
(`has_type_iff`), and each canonical SMT value of the sort of the type is the value of such a
value (`value_of_typeof`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-! ## Distinct values -/

/-- A list of values that the equality of the semantics compares by `κ` is of distinct values
when their values of `κ` are. -/
theorem distinct_of_eq {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {β : Type} [DecidableEq β]
    {κ : Value → β} :
    ∀ {xs : List Value}, (∀ a ∈ xs, has_closure a = false) →
      (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq P fuel a b = .Ok (decide (κ a = κ b))) →
      distinct_values O P fuel xs = .Ok (decide ((xs.map κ).Nodup))
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hnc, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains P fuel ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy, this]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hnc x (.head _), Bool.false_eq_true, dite_false, hc xs (fun _ h => h),
      distinct_of_eq hO (fun a ha => hnc a (.tail _ ha))
        (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

open Classical in
/-- A list without duplicates of the members of a list. -/
theorem exists_nodup {α : Type} (l : List α) : ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases ha : a ∈ l'
    · refine ⟨l', h1, fun b => ?_⟩
      rw [h2, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact (h2 _).mp ha
        · exact h
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨ha, h1⟩, fun b => by simp [h2]⟩

mutual
/-- The SMT values of the elements of a set are distinct, and so are those of the keys of a map;
and so, to any depth, are those of the elements, keys and values of these. -/
def NodupV (D : List Data) : Value → Prop
  | .SetV _ xs => (xs.map (trV D)).Nodup ∧ NodupVs D xs
  | .MapV _ _ es d => ((map_keys es).map (trV D)).Nodup ∧ NodupV D d ∧ NodupEs D es
  | _ => True
/-- `NodupV` of each value. -/
def NodupVs (D : List Data) : List Value → Prop
  | [] => True
  | x :: xs => NodupV D x ∧ NodupVs D xs
/-- `NodupV` of the key and of the value of each entry. -/
def NodupEs (D : List Data) : List MapEntry → Prop
  | [] => True
  | .MapEntry k v :: es => NodupV D k ∧ NodupV D v ∧ NodupEs D es
end

theorem nodupVs_iff {D : List Data} : ∀ {xs : List Value}, NodupVs D xs ↔ ∀ x ∈ xs, NodupV D x
  | [] => by simp [NodupVs]
  | x :: xs => by simp [NodupVs, nodupVs_iff]

theorem nodupEs_iff {D : List Data} : ∀ {es : List MapEntry},
    NodupEs D es ↔ ∀ e ∈ es, NodupV D (entKey e) ∧ NodupV D (entVal e)
  | [] => by simp [NodupEs]
  | .MapEntry k v :: es => by
    rw [NodupEs, nodupEs_iff (es := es), List.forall_mem_cons]
    simp only [entKey, entVal, and_assoc]

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map entKey
  | [] => by simp [map_keys]
  | .MapEntry k v :: es => by simp [map_keys, map_keys_eq es, entKey]

theorem lookupE_filter (d x y : SmtValue) (hxy : x ≠ y) : ∀ ws : List (SmtValue × SmtValue),
    lookupE d x (ws.filter fun q => decide (q.1 ≠ y)) = lookupE d x ws
  | [] => rfl
  | q :: ws => by
    by_cases hq : q.1 = y
    · have hyx : ¬ y = x := fun h => hxy h.symm
      simp only [List.filter_cons, hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, lookupE, hyx]
      have := lookupE_filter d x y hxy ws
      simp only [ne_eq] at this
      exact this
    · simp only [List.filter_cons, hq, ne_eq, not_false_eq_true, decide_true, ite_true, lookupE]
      have := lookupE_filter d x y hxy ws
      simp only [ne_eq] at this
      rw [this]

/-- The entries of a list, without those of keys an earlier entry has: their keys are distinct,
and each key has the same value in them. -/
theorem exists_dedupE : ∀ ps : List (SmtValue × SmtValue), ∃ ws : List (SmtValue × SmtValue),
    (ws.map Prod.fst).Nodup ∧ (∀ p ∈ ws, p ∈ ps) ∧ ∀ d x, lookupE d x ws = lookupE d x ps
  | [] => ⟨[], .nil, fun _ h => h, fun _ _ => rfl⟩
  | p :: ps => by
    obtain ⟨ws, hn, hm, hl⟩ := exists_dedupE ps
    refine ⟨p :: ws.filter fun q => decide (q.1 ≠ p.1), ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, (List.filter_sublist.map _).nodup hn⟩
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp h
      simp only [List.mem_filter, ne_eq, decide_eq_true_eq] at hq
      exact hq.2 hqp
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .head _
      · exact .tail _ (hm q (List.mem_filter.mp hq).1)
    · intro d x
      simp only [lookupE]
      by_cases hpx : p.1 = x
      · simp [hpx]
      · simp only [hpx, ite_false]
        rw [lookupE_filter d x p.1 (Ne.symm hpx), hl]

/-- A list of values whose members are those of the values that a predicate gives, with the same
images. -/
theorem exists_allP {α β : Type} {f : α → β} {Q : α → Prop} : ∀ {ws : List β},
    (∀ w ∈ ws, ∃ v, Q v ∧ w = f v) → ∃ xs : List α, (∀ x ∈ xs, Q x) ∧ ws = xs.map f
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl⟩
  | w :: ws, h => by
    obtain ⟨v, hv, rfl⟩ := h w (.head _)
    obtain ⟨xs, hxs, rfl⟩ := exists_allP fun x hx => h x (.tail _ hx)
    exact ⟨v :: xs, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hxs x hx, rfl⟩

/-! ## Well-foundedness -/

section WF
variable {O : Oracle} {P : Program} {env : Env}

theorem wf_all_have_type {t : Ty} (h : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.WF (.all_have_type P env xs t)
  | [] => by wf_leaf
  | v :: xs => by wf_of [h v, wf_all_have_type h xs]

theorem wf_has_type_set {A : Ty} (h : ∀ xs, O.WF (.all_have_type P env xs A)) (v : Value) :
    O.WF (.has_type P env v (.SetType A)) := by
  cases v
  case SetV B xs => wf_of [h xs]
  all_goals wf_leaf

theorem wf_set_all (hO : O.Sound) {A B : Ty} {xs : List Value}
    (hw : O.WF (.has_type P env (.SetV B xs) (.SetType A)))
    (h : O.has_type P env (.SetV B xs) (.SetType A) = true) :
    O.WF (.all_have_type P env xs A) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2.1, h'.2.2, h])

theorem wf_all_cons (hO : O.Sound) {t : Ty} {v : Value} {xs : List Value}
    (hw : O.WF (.all_have_type P env (v :: xs) t)) (h : O.all_have_type P env (v :: xs) t = true) :
    O.WF (.has_type P env v t) ∧ O.WF (.all_have_type P env xs t) := by
  have h' := h
  rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])⟩

/-- The elements of a list that the program gives a type, where that is well-founded, have it,
well-foundedly. -/
theorem all_have_type_mem_w (hO : O.Sound) {t : Ty} :
    ∀ {xs : List Value}, O.WF (.all_have_type P env xs t) → O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.WF (.has_type P env x t) ∧ O.has_type P env x t = true
  | [], _, _, _, hx => nomatch hx
  | v :: xs, hw, h, x, hx => by
    obtain ⟨hw1, hw2⟩ := wf_all_cons hO hw h
    have h' := h
    rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hw1, h'.1⟩
    · exact all_have_type_mem_w hO hw2 h'.2 x hx

theorem wf_map_has_type {t u : Ty} (ht : ∀ v, O.WF (.has_type P env v t))
    (hu : ∀ v, O.WF (.has_type P env v u)) : ∀ xs, O.WF (.map_has_type P env xs t u)
  | [] => by wf_leaf
  | .MapEntry k v :: xs => by wf_of [ht k, hu v, wf_map_has_type ht hu xs]

theorem wf_has_type_map {A B : Ty} (hd : ∀ v, O.WF (.has_type P env v B))
    (h : ∀ xs, O.WF (.map_has_type P env xs A B)) (v : Value) :
    O.WF (.has_type P env v (.MapType A B)) := by
  cases v
  case MapV A' B' xs d => wf_of [hd d, h xs]
  all_goals wf_leaf

theorem wf_map_parts (hO : O.Sound) {A B A' B' : Ty} {xs : List MapEntry} {d : Value}
    (hw : O.WF (.has_type P env (.MapV A' B' xs d) (.MapType A B)))
    (h : O.has_type P env (.MapV A' B' xs d) (.MapType A B) = true) :
    O.WF (.has_type P env d B) ∧ O.WF (.map_has_type P env xs A B) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h4, h5, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h4, h5, h])⟩

theorem wf_map_cons (hO : O.Sound) {t u : Ty} {k v : Value} {xs : List MapEntry}
    (hw : O.WF (.map_has_type P env (.MapEntry k v :: xs) t u))
    (h : O.map_has_type P env (.MapEntry k v :: xs) t u = true) :
    O.WF (.has_type P env k t) ∧ O.WF (.has_type P env v u) ∧
      O.WF (.map_has_type P env xs t u) := by
  have h' := h
  rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h])⟩

/-- The keys and the values of the entries that the program gives types, where that is
well-founded, have them, well-foundedly. -/
theorem map_has_type_mem_w (hO : O.Sound) {t u : Ty} :
    ∀ {xs : List MapEntry}, O.WF (.map_has_type P env xs t u) → O.map_has_type P env xs t u = true →
      ∀ e ∈ xs, (O.WF (.has_type P env (entKey e) t) ∧ O.has_type P env (entKey e) t = true) ∧
        (O.WF (.has_type P env (entVal e) u) ∧ O.has_type P env (entVal e) u = true)
  | [], _, _, _, he => nomatch he
  | .MapEntry k v :: xs, hw, h, e, he => by
    obtain ⟨hw1, hw2, hw3⟩ := wf_map_cons hO hw h
    have h' := h
    rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨hw1, h'.1.1⟩, ⟨hw2, h'.1.2⟩⟩
    · exact map_has_type_mem_w hO hw3 h'.2 e he

theorem map_has_type_iff (hO : O.Sound) {t u : Ty} (ht : ∀ v, O.WF (.has_type P env v t))
    (hu : ∀ v, O.WF (.has_type P env v u)) : ∀ xs, O.map_has_type P env xs t u = true ↔
      ∀ e ∈ xs, O.has_type P env (entKey e) t = true ∧ O.has_type P env (entVal e) u = true
  | [] => by rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type ht hu [])]; simp
  | .MapEntry k v :: xs => by
    rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type ht hu _), Bool.and_eq_true, Bool.and_eq_true,
      map_has_type_iff hO ht hu xs]
    simp [entKey, entVal]

theorem all_have_type_iff (hO : O.Sound) {t : Ty} (hw : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.all_have_type P env xs t = true ↔ ∀ x ∈ xs, O.has_type P env x t = true
  | [] => by rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw [])]; simp
  | v :: xs => by
    rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw _), Bool.and_eq_true,
      all_have_type_iff hO hw xs]
    simp

end WF

/-! ## Sets of values of base types -/

section Agree
variable {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem eqTy_base {A : Ty} (hE : SetEl D A) (hb : QBaseTy D A) : EqTy D A := by
  rcases hE with h | h
  · exact h
  · cases A <;> simp_all [IsFn, QBaseTy, simpleTyN]

theorem eqTy_qty {A : Ty} (hE : SetEl D A) (hq : QBindTy D A) : EqTy D A := by
  cases hq with
  | base hb => exact eqTy_base hE hb
  | set _ => rcases hE with h | h
             · exact h
             · exact absurd h (by simp [IsFn])
  | map _ _ => rcases hE with h | h
               · exact h
               · exact absurd h (by simp [IsFn])
  | real => rcases hE with h | h
            · exact h
            · exact absurd h (by simp [IsFn])

/-- The values of a type of `QBaseTy` aren't sets. -/
theorem nodupV_base {T : Ty} (hb : QBaseTy D T) {u : Value} (h : HasV D u T) : NodupV D u := by
  cases u
  case SetV B xs =>
    rcases hb with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨ns, hs, -⟩
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · cases T <;> simp_all [HasV, simpleTyN]
  case MapV A B es d =>
    rcases hb with rfl | rfl | ⟨sg, w, rfl⟩ | rfl | ⟨ns, hs, -⟩
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · exact absurd h (by simp [HasV])
    · cases T <;> simp_all [HasV, simpleTyN]
  all_goals simp [NodupV]

/-- The typing of values of a type of `QPrimTy` is well-founded, whatever the program. -/
theorem has_type_wf_prim {T : Ty} (hT : QPrimTy T) (u : Value) {env : Env} :
    O.WF (.has_type P env u T) := by
  rcases hT with rfl | rfl | ⟨sg, w, rfl⟩ | rfl <;> wf_leaf

/-- The keys of the entries of a map of the bridge are values of the type of its keys. -/
theorem keys_hasV {A B : Ty} {es : List MapEntry}
    (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) : ∀ k ∈ map_keys es, HasV D k A := by
  rw [map_keys_eq]
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact (h e he).1

/-- The program gives the values of a type of `QPrimTy` for the bridge their type, whatever the
program and the environment: their typing reads only their kind. -/
theorem has_type_of_hasV_prim (hO : O.Sound) {T : Ty} (hT : QPrimTy T) {u : Value}
    (h : HasV D u T) (env : Env) : O.has_type P env u T = true := by
  rcases hT with rfl | rfl | ⟨sg, w, rfl⟩ | rfl
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · exact has_type_bv_of_hasV hO h
  · exact (str_has_type_iff hO).mpr h

/-- The elements of a list that the program gives a type have it, for an oracle of
`Oracle.TypingWF`. -/
theorem all_have_type_memC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.has_type P env x t = true
  | [], _, _, hx => nomatch hx
  | v :: xs, h, x, hx => by
    rw [(hTW.so hO).all_have_type _ _ _ _ (hTW.wf (q := .all_have_type _ _ _ _) h),
      Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_memC hO hTW h.2 x hx

/-- The keys and the values of the entries that the program gives types have them, for an
oracle of `Oracle.TypingWF`. -/
theorem map_has_type_memC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {t u : Ty} :
    ∀ {xs : List MapEntry}, O.map_has_type P env xs t u = true →
      ∀ e ∈ xs, O.has_type P env (entKey e) t = true ∧ O.has_type P env (entVal e) u = true
  | [], _, _, he => nomatch he
  | .MapEntry k v :: xs, h, e, he => by
    rw [(hTW.so hO).map_has_type _ _ _ _ _ (hTW.wf (q := .map_has_type _ _ _ _ _) h),
      Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact map_has_type_memC hO hTW h.2 e he

/-! ## The types of the parameters of quantifiers -/

/-- The typing of values of a type of `QBindTy` is well-founded. -/
theorem QBindTy.wf (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P) {env : Env} :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → ∀ u, O.WF (.has_type P env u T)
  | _, .base hb, hT, u => has_type_wf_base hD hPD hpl hT hb u
  | _, .set hq, hT, u => wf_has_type_set (wf_all_have_type (QBindTy.wf hD hPD hpl hq hT.1)) u
  | _, .real, _, u => by wf_leaf
  | _, .map ha hb, hT, u => wf_has_type_map (QBindTy.wf hD hPD hpl hb hT.2.1)
      (wf_map_has_type (QBindTy.wf hD hPD hpl ha hT.1) (QBindTy.wf hD hPD hpl hb hT.2.1)) u

/-- The typing of values of a type of `QBindTy` whose typing reads no constructor is well-founded,
whatever the program. -/
theorem QBindTy.wf_free {env : Env} :
    ∀ {T : Ty}, QBindTy D T → dataFree T = true → ∀ u, O.WF (.has_type P env u T)
  | _, .base hb, hf, u => has_type_wf_prim (hb.prim hf) u
  | _, .set hq, hf, u => wf_has_type_set (wf_all_have_type (QBindTy.wf_free hq (by simpa [dataFree] using hf))) u
  | _, .real, _, u => by wf_leaf
  | _, .map ha hb, hf, u => by
    simp only [dataFree, Bool.and_eq_true] at hf
    exact wf_has_type_map (QBindTy.wf_free hb hf.2)
      (wf_map_has_type (QBindTy.wf_free ha hf.1) (QBindTy.wf_free hb hf.2)) u

/-- The program gives a value of a type of `QBindTy` the type, whatever the environment, where it is
a value of the type for the bridge whose elements' SMT values, at any depth, are distinct. -/
theorem QBindTy.has_type_iff (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    (hpl : ProgPlain D P) :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → ∀ env u,
      O.has_type P env u T = true ↔ HasV D u T ∧ NodupV D u
  | _, .base hb, hT, env, u =>
    ⟨fun h => let hv := hasV_of_has_type_base hO hD hPD hpl hT hb h; ⟨hv, nodupV_base hb hv⟩,
      fun h => has_type_of_hasV_base hO hD hPD hpl hT hb h.1 env⟩
  | .SetType A, .set hq, hT, env, u => by
    have ih := QBindTy.has_type_iff hO hD hPD hpl hq hT.1 env
    have hwA : ∀ v, O.WF (.has_type P env v A) := QBindTy.wf hD hPD hpl hq hT.1
    rw [hO.has_type _ _ _ _ (wf_has_type_set (wf_all_have_type hwA) u)]
    cases u
    case SetV B xs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, NodupV]
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1, all_have_type_iff hO hwA xs]
      simp only [ih, nodupVs_iff]
      constructor
      · rintro ⟨hB, hxs, fuel, hd⟩
        have hd' := distinct_of_eq (fuel := fuel) (κ := trV D) hO (P := P)
          (fun a ha => no_closure_hasV (eqTy_qty hT.2 hq) (hxs a ha).1)
          fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_qty hT.2 hq) (hxs a ha).1 (hxs b hb').1
        rw [hd'] at hd
        simp only [Result.Ok.injEq, decide_eq_true_eq] at hd
        exact ⟨hasV_set_of' hB hT.1 hT.2 fun x hx => (hxs x hx).1, hd, fun x hx => (hxs x hx).2⟩
      · rintro ⟨hv, hn, hns⟩
        obtain ⟨B', xs', he, hB, -, hxs⟩ := hasV_set hv
        cases he
        refine ⟨hB, fun x hx => ⟨hxs x hx, hns x hx⟩, 0, ?_⟩
        rw [distinct_of_eq (κ := trV D) hO
          (fun a ha => no_closure_hasV (eqTy_qty hT.2 hq) (hxs a ha))
          fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_qty hT.2 hq) (hxs a ha) (hxs b hb')]
        exact congrArg _ (decide_eq_true (p := ((xs.map (trV D)).Nodup)) hn)
    all_goals simp [HasV]
  | _, .real, _, env, u => by
    rw [real_has_type_iff hO]
    exact ⟨fun h => ⟨h, by obtain ⟨q, rfl⟩ := hasV_real h; simp [NodupV]⟩, And.left⟩
  | .MapType A B, .map ha hb, hT, env, u => by
    have ihA := QBindTy.has_type_iff hO hD hPD hpl ha hT.1 env
    have ihB := QBindTy.has_type_iff hO hD hPD hpl hb hT.2.1 env
    have hwA : ∀ v, O.WF (.has_type P env v A) := QBindTy.wf hD hPD hpl ha hT.1
    have hwB : ∀ v, O.WF (.has_type P env v B) := QBindTy.wf hD hPD hpl hb hT.2.1
    rw [hO.has_type _ _ _ _ (wf_has_type_map hwB (wf_map_has_type hwA hwB) u)]
    cases u
    case MapV A' B' es d =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1, erase_frag hT.2.1,
        map_has_type_iff hO hwA hwB es]
      simp only [ihA, ihB, NodupV, nodupEs_iff]
      constructor
      · rintro ⟨⟨hA', hB'⟩, ⟨hd, hdn⟩, hes, fuel, hdist⟩
        have hes' : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B :=
          fun e he => ⟨(hes e he).1.1, (hes e he).2.1⟩
        have hk := keys_hasV hes'
        rw [distinct_of_eq (fuel := fuel) (κ := trV D) hO (P := P)
          (fun a ha' => no_closure_hasV hT.2.2.2.1 (hk a ha'))
          fun a ha' b hb' => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hk a ha') (hk b hb')] at hdist
        simp only [Result.Ok.injEq, decide_eq_true_eq] at hdist
        exact ⟨hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2 hd hes', hdist, hdn,
          fun e he => ⟨(hes e he).1.2, (hes e he).2.2⟩⟩
      · rintro ⟨hv, hn, hdn, hns⟩
        obtain ⟨A'', B'', es', d', he, hA', hB', -, -, -, hd, hes⟩ := hasV_map hv
        cases he
        have hk := keys_hasV hes
        refine ⟨⟨hA', hB'⟩, ⟨hd, hdn⟩, fun e he => ⟨⟨(hes e he).1, (hns e he).1⟩,
          ⟨(hes e he).2, (hns e he).2⟩⟩, 0, ?_⟩
        rw [distinct_of_eq (κ := trV D) hO
          (fun a ha' => no_closure_hasV hT.2.2.2.1 (hk a ha'))
          fun a ha' b hb' => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hk a ha') (hk b hb')]
        exact congrArg _ (decide_eq_true hn)
    all_goals simp [HasV]

/-- In any program, the values of a type of `QBindTy` whose typing reads no constructor
(`dataFree`) have the type where they are values of it for the bridge whose elements' SMT values
are distinct. -/
theorem QBindTy.typed_free (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → dataFree T = true → ∀ env u,
      HasV D u T → NodupV D u → O.has_type P env u T = true
  | _, .base hb, _, hf, env, _, hv, _ => has_type_of_hasV_prim hO (hb.prim hf) hv env
  | .SetType A, .set hq, hT, hf, env, u, hv, hn => by
    have hfA : dataFree A = true := by simpa [dataFree] using hf
    have hwA : ∀ v, O.WF (.has_type P env v A) := QBindTy.wf_free hq hfA
    rw [hO.has_type _ _ _ _ (wf_has_type_set (wf_all_have_type hwA) u)]
    obtain ⟨B', xs', he, hB, -, hxs⟩ := hasV_set hv
    cases he
    simp only [NodupV, nodupVs_iff] at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [resolve_frag hO _ A hT.1, erase_frag hT.1, all_have_type_iff hO hwA xs']
    refine ⟨hB, fun x hx => QBindTy.typed_free hO hD hPD hq hT.1 hfA env x (hxs x hx) (hn.2 x hx), 0, ?_⟩
    rw [distinct_of_eq (κ := trV D) hO
      (fun a ha => no_closure_hasV (eqTy_qty hT.2 hq) (hxs a ha))
      fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_qty hT.2 hq) (hxs a ha) (hxs b hb')]
    exact congrArg _ (decide_eq_true (p := ((xs'.map (trV D)).Nodup)) hn.1)
  | _, .real, _, _, env, _, hv, _ => (real_has_type_iff hO).mpr hv
  | .MapType A B, .map ha hb, hT, hf, env, u, hv, hn => by
    simp only [dataFree, Bool.and_eq_true] at hf
    have hwA : ∀ v, O.WF (.has_type P env v A) := QBindTy.wf_free ha hf.1
    have hwB : ∀ v, O.WF (.has_type P env v B) := QBindTy.wf_free hb hf.2
    rw [hO.has_type _ _ _ _ (wf_has_type_map hwB (wf_map_has_type hwA hwB) u)]
    obtain ⟨A', B', es, d, rfl, hA', hB', -, -, -, hd, hes⟩ := hasV_map hv
    simp only [NodupV, nodupEs_iff] at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1, erase_frag hT.2.1,
      map_has_type_iff hO hwA hwB es]
    have hk := keys_hasV hes
    refine ⟨⟨hA', hB'⟩, QBindTy.typed_free hO hD hPD hb hT.2.1 hf.2 env d hd hn.2.1,
      fun e he => ⟨QBindTy.typed_free hO hD hPD ha hT.1 hf.1 env _ (hes e he).1 (hn.2.2 e he).1,
        QBindTy.typed_free hO hD hPD hb hT.2.1 hf.2 env _ (hes e he).2 (hn.2.2 e he).2⟩, 0, ?_⟩
    rw [distinct_of_eq (κ := trV D) hO
      (fun a ha' => no_closure_hasV hT.2.2.2.1 (hk a ha'))
      fun a ha' b hb' => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hk a ha') (hk b hb')]
    exact congrArg _ (decide_eq_true hn.1)

/-- The value of Inox of a type of `QBindTy` that the program gives it, in datatypes whose fields may
be refined, is a value of the type for the bridge. -/
theorem QBindTy.hasV_w (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {env : Env} :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → ∀ {u : Value},
      O.WF (.has_type P env u T) → O.has_type P env u T = true → HasV D u T
  | _, .base hb, hT, _, hw, h => hasV_of_has_type_w_base hO hD hPD hT hb hw h
  | .SetType A, .set hq, hT, u, hw, h => by
    cases u
    case SetV B xs =>
      have hwA := wf_set_all hO hw h
      have h' := h
      rw [hO.has_type _ _ _ _ hw] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1] at h'
      have hall := all_have_type_mem_w hO hwA h'.2.1
      exact hasV_set_of' h'.1 hT.1 hT.2 fun x hx =>
        QBindTy.hasV_w hO hD hPD hq hT.1 (hall x hx).1 (hall x hx).2
    all_goals (rw [hO.has_type _ _ _ _ hw] at h; simp at h)
  | _, .real, _, _, _, h => (real_has_type_iff hO).mp h
  | .MapType A B, .map ha hb, hT, u, hw, h => by
    cases u
    case MapV A' B' es d =>
      obtain ⟨hwd, hwes⟩ := wf_map_parts hO hw h
      have h' := h
      rw [hO.has_type _ _ _ _ hw] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1,
        erase_frag hT.2.1] at h'
      obtain ⟨⟨hA', hB'⟩, hd, hes, -⟩ := h'
      have hall := map_has_type_mem_w hO hwes hes
      exact hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
        (QBindTy.hasV_w hO hD hPD hb hT.2.1 hwd hd) fun e he =>
          ⟨QBindTy.hasV_w hO hD hPD ha hT.1 (hall e he).1.1 (hall e he).1.2,
            QBindTy.hasV_w hO hD hPD hb hT.2.1 (hall e he).2.1 (hall e he).2.2⟩
    all_goals (rw [hO.has_type _ _ _ _ hw] at h; simp at h)

/-- `QBindTy.hasV_w`, for an oracle of `Oracle.TypingWF`. -/
theorem QBindTy.hasV_C (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    (hPD : ProgData D P) {env : Env} :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → ∀ {u : Value}, O.has_type P env u T = true → HasV D u T
  | _, .base hb, hT, _, h => hasV_of_has_type_w_baseC hO hTW hD hPD hT hb h
  | .SetType A, .set hq, hT, u, h => by
    cases u
    case SetV B xs =>
      have h' := h
      rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1] at h'
      have hall := all_have_type_memC hO hTW h'.2.1
      exact hasV_set_of' h'.1 hT.1 hT.2 fun x hx => QBindTy.hasV_C hO hTW hD hPD hq hT.1 (hall x hx)
    all_goals (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h)
  | _, .real, _, _, h => (real_has_type_iff hO).mp h
  | .MapType A B, .map ha hb, hT, u, h => by
    cases u
    case MapV A' B' es d =>
      have h' := h
      rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1,
        erase_frag hT.2.1] at h'
      obtain ⟨⟨hA', hB'⟩, hd, hes, -⟩ := h'
      have hall := map_has_type_memC hO hTW hes
      exact hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
        (QBindTy.hasV_C hO hTW hD hPD hb hT.2.1 hd) fun e he =>
          ⟨QBindTy.hasV_C hO hTW hD hPD ha hT.1 (hall e he).1,
            QBindTy.hasV_C hO hTW hD hPD hb hT.2.1 (hall e he).2⟩
    all_goals (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h)

/-- A canonical value of Logos of the sort of a type of `QBindTy` is that of a value of Inox of the
type whose elements' SMT values, at any depth, are distinct. -/
theorem QBindTy.value_of_typeof (hD : DataOk D) {uc : SmtUSortDom} :
    ∀ {T : Ty}, QBindTy D T → FragTy D T → smtNoReal (trT D T) = true → ∀ {w : SmtValue},
      __smtx_typeof_value w = trT D T →
      __smtx_value_canonical uc w = true → ∃ u, trV D u = w ∧ HasV D u T ∧ NodupV D u
  | _, .real, _, hR, _, _, _ => absurd hR (by simp [trT, smtNoReal])
  | _, .base hb, hT, _, _, h, _ => by
    obtain ⟨u, hu, hv⟩ := value_of_typeof_base hD hT hb h
    exact ⟨u, hu, hv, nodupV_base hb hv⟩
  | .SetType A, .set hq, hT, hR, w, h, hc => by
    simp only [trT] at h
    obtain ⟨m, rfl⟩ := set_value_canonical h
    obtain ⟨hm, hks⟩ := set_inv uc h hc
    have hex : ∀ l : List SmtValue, (∀ j ∈ l, j ∈ keys m) →
        ∀ j ∈ l, ∃ v, (HasV D v A ∧ NodupV D v) ∧ j = trV D v :=
      fun l hl j hj => by
        obtain ⟨v, hv, hvT, hvn⟩ :=
          QBindTy.value_of_typeof hD hq hT.1 (by simpa [trT, smtNoReal] using hR) (hks j (hl j hj)).1 (hks j (hl j hj)).2.1
        exact ⟨v, ⟨hvT, hvn⟩, hv.symm⟩
    obtain ⟨ws, hws, hmem⟩ := exists_nodup (keys m)
    obtain ⟨xs, hxs, rfl⟩ := exists_allP (hex ws fun j hj => (hmem j).mp hj)
    obtain ⟨ys, hys, hkeys⟩ := exists_allP (hex (keys m) fun _ h => h)
    refine ⟨.SetV A xs, ?_, hasV_set_of hT.1 hT.2 fun x hx => (hxs x hx).1,
      ⟨hws, nodupVs_iff.mpr fun x hx => (hxs x hx).2⟩⟩
    rw [(trV_set_eq hD hT.1 (fun x hx => (hxs x hx).1) (fun y hy => (hys y hy).1)).mpr
      fun v => by rw [hmem v, hkeys]]
    simp only [trV, trVl_eq, erase_frag hT.1]
    rw [← hkeys]
    exact congrArg SmtValue.Set hm.symm
  | .MapType A B, .map ha hb, hT, hR, w, h, hc => by
    simp only [trT, smtNoReal, Bool.and_eq_true] at hR
    simp only [trT] at h
    obtain ⟨m, rfl⟩ := map_value_canonical h
    obtain ⟨hm, hdc, hdt, hks⟩ := map_inv uc h hc
    have hdcan : __smtx_value_canonical uc (__smtx_map_get_default m) = true := by
      simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hdc
      exact hdc.2
    obtain ⟨dv, hdv, hdT, hdn⟩ := QBindTy.value_of_typeof hD hb hT.2.1 hR.2 hdt hdcan
    obtain ⟨ws, hwsN, hwsS, hwsL⟩ := exists_dedupE (entries m)
    have hex : ∀ p ∈ ws, ∃ e : MapEntry, (HasV D (entKey e) A ∧ NodupV D (entKey e) ∧
        HasV D (entVal e) B ∧ NodupV D (entVal e)) ∧
        p = (trV D (entKey e), trV D (entVal e)) := fun p hp => by
      obtain ⟨h1, h2, h3, h4, -, -⟩ := hks p (hwsS p hp)
      obtain ⟨k, hk, hkA, hkn⟩ := QBindTy.value_of_typeof hD ha hT.1 hR.1 h1 h3
      obtain ⟨v, hv, hvB, hvn⟩ := QBindTy.value_of_typeof hD hb hT.2.1 hR.2 h2 h4
      exact ⟨.MapEntry k v, ⟨hkA, hkn, hvB, hvn⟩, by simp [entKey, entVal, hk, hv]⟩
    obtain ⟨es, hes, rfl⟩ := exists_allP hex
    have hes' : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B :=
      fun e he => ⟨(hes e he).1, (hes e he).2.2.1⟩
    refine ⟨.MapV A B es dv, ?_, hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2 hdT hes',
      ⟨?_, hdn, nodupEs_iff.mpr fun e he => ⟨(hes e he).2.1, (hes e he).2.2.2⟩⟩⟩
    · have : trV D (.MapV A B es dv) =
          .Map (mapOf (trT D A) (__smtx_map_get_default m) (entries m)) := by
        simp only [trV, erase_frag hT.1, hdv]
        congr 1
        apply mapOf_ext uc _ _ hdc (entries_canonical hD uc hes')
          (fun e he => ⟨(hks e he).2.2.1, (hks e he).2.2.2.1⟩)
        intro x
        rw [trEs_eq, ← hwsL]
      rw [this, ← hm]
    · rw [map_keys_eq]
      simpa [List.map_map, Function.comp_def] using hwsN

/-! ## The parameters of quantifiers -/

/-- The typing of values of the type of the parameter of a quantifier is well-founded. -/
theorem qbinder_wf (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) (u : Value) :
    O.WF (.has_type P env u T) :=
  hB.data.wf hD hPD hpl hB.ty u

/-- The program gives a value the type of the parameter of a quantifier, whatever the
environment, where it is a value of the type for the bridge whose elements' SMT values, for a
set, are distinct. -/
theorem has_type_iff (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) (env : Env) (u : Value) :
    O.has_type P env u T = true ↔ HasV D u T ∧ NodupV D u :=
  hB.data.has_type_iff hO hD hPD hpl hB.ty env u

/-- The program gives a type each of its values for the bridge whose elements' SMT values, for a
set, are distinct, whatever the environment: what instantiating a universal quantifier over the
type at a value of a model takes. -/
def QTyped (O : Oracle) (P : Program) (D : List Data) (T : Ty) : Prop :=
  ∀ env u, HasV D u T → NodupV D u → O.has_type P env u T = true

/-- In a program whose fields are not refined, the type of the parameter of a quantifier is
`QTyped`. -/
theorem QBinder.typed (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) (hpl : ProgPlain D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) : QTyped O P D T :=
  fun env u hv hn => (has_type_iff hO hD hPD hpl hB env u).mpr ⟨hv, hn⟩

/-- In any program, refined fields or not, the type of the parameter of a quantifier whose typing
reads no constructor (`dataFree`) is `QTyped`. -/
theorem QBinder.typed_dataFree (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) (hf : dataFree T = true) : QTyped O P D T :=
  fun env u hv hn => hB.data.typed_free hO hD hPD hB.ty hf env u hv hn

theorem hasV_of_has_type (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T :=
  ((has_type_iff hO hD hPD hpl hB env u).mp h).1

/-- The value of Inox of the type of the parameter of a quantifier that the program gives it, in
datatypes whose fields may be refined, is a value of the type for the bridge. -/
theorem hasV_of_has_type_w (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (hw : O.WF (.has_type P env u T)) (h : O.has_type P env u T = true) : HasV D u T :=
  hB.data.hasV_w hO hD hPD hB.ty hw h

/-- `hasV_of_has_type_w`, for an oracle of `Oracle.TypingWF`. -/
theorem hasV_of_has_typeC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    (hPD : ProgData D P) {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T :=
  hB.data.hasV_C hO hTW hD hPD hB.ty h

/-- A canonical value of Logos of the sort of the type of the parameter of a quantifier is that of
a value of Inox of its type, which the program gives the type, where no real is involved: an SMT
real needn't be a fraction. -/
theorem value_of_typeof (hD : DataOk D) {x : Id} {T : Ty} (hB : QBinder D S x T)
    (hR : smtNoReal (trT D T) = true)
    {uc : SmtUSortDom} {w : SmtValue} (h : __smtx_typeof_value w = trT D T)
    (hc : __smtx_value_canonical uc w = true) :
    ∃ u, trV D u = w ∧ HasV D u T ∧ NodupV D u :=
  hB.data.value_of_typeof hD hB.ty hR h hc

end Agree

end Inox.Bridge
