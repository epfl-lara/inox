import Inox.Joined.PiDep
import Inox.Founded

namespace Inox.Joined

/-!
# Soundness of `piNamesD`

The parameters that `piNamesD` accepts are integers, under their refinements (`piNamesD_tys`), and
integers are of them where the predicate of the refined one holds in the environments that give
the parameters it may mention their arguments (`piNamesD_spec`).
-/

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge

theorem lookup_zip_none {xs : List Id} {as : List Value} {x : Id} (h : x ∉ xs) :
    (xs.zip as).lookup x = none := by
  induction xs generalizing as with
  | nil => simp
  | cons y xs ih =>
    cases as with
    | nil => simp
    | cons a as =>
      simp only [List.mem_cons, not_or] at h
      simp only [List.zip_cons_cons, List.lookup_cons, show (x == y) = false from by simpa using h.1]
      exact ih h.2

theorem lookup_zip_mem : ∀ {xs : List Id} {as : List Value} {x : Id} {w : Value},
    (xs.zip as).lookup x = some w → x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, a :: as, x, w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · next hx => simp only [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

theorem all_int {l : List Ty} (h : l.all (· matches .IntegerType) = true) :
    ∀ T ∈ l, T = .IntegerType := by
  intro T hT
  have := List.all_eq_true.mp h T hT
  revert this; cases T <;> simp

/-- The bindings of the pairs `l` before `E` give a variable its value in `l`. -/
theorem lookup_binds_some : ∀ {l : List (Id × Value)} {E : List Binding} {x : Id} {w : Value},
    l.lookup x = some w →
      lookup_var (append_env (l.map fun xv => .Binding xv.1 xv.2) E) x = .Ok w
  | [], _, _, _, h => by simp at h
  | (y, v) :: l, E, x, w, h => by
    simp only [List.map_cons, append_env]
    rw [lookup_var]
    by_cases hx : x = y
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp
    · simp only [List.lookup_cons, show (x == y) = false from by simpa using hx] at h
      simp only [hx, Ne.symm hx, ↓reduceDIte, dite_false]
      exact lookup_binds_some h

/-- The bindings of the pairs `l` before `E` give a variable that `l` doesn't have its value in
`E`. -/
theorem lookup_binds_none : ∀ {l : List (Id × Value)} {E : List Binding} {x : Id},
    l.lookup x = none →
      lookup_var (append_env (l.map fun xv => .Binding xv.1 xv.2) E) x = lookup_var E x
  | [], _, _, _ => by simp [append_env]
  | (y, v) :: l, E, x, h => by
    simp only [List.map_cons, append_env]
    rw [lookup_var]
    have hx : x ≠ y := by
      rintro rfl
      simp at h
    simp only [List.lookup_cons, show (x == y) = false from by simpa using hx] at h
    simp only [hx, Ne.symm hx, ↓reduceDIte, dite_false]
    exact lookup_binds_none h

/-- The parameters of `piNamesD` are integers, under their refinements. -/
theorem piNamesD_tys {ok : List Id → Expr → Bool} : ∀ {pre : List Id} {ps : List Param}
    {d : Option (Id × Expr)}, piNamesD ok pre ps = some d → ∀ T ∈ param_types ps,
      baseTy T = .IntegerType
  | _, [], _, _ => fun _ h => by simp [param_types] at h
  | pre, .Param z T :: ps, d, h => by
    unfold piNamesD at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      intro T hT
      simp only [param_types, List.mem_cons] at hT
      rcases hT with rfl | hT
      · rfl
      · exact piNamesD_tys h T hT
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        intro T hT
        simp only [param_types, List.mem_cons] at hT
        rcases hT with rfl | hT
        · rfl
        · rw [all_int hc.1.2 T hT]; rfl
      · cases h
    · cases h

/-- Integers are of the parameters of `piNamesD` where the predicate of the refined one holds in
the environments that give the parameters of its variables `ys` their arguments and the variables
other than the parameters the values of the environment of the typing. Its variables are among
`pre` and the parameters, and `ok` accepts it. -/
theorem piNamesD_spec {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {ok : List Id → Expr → Bool} :
    ∀ {pre : List Id} {ps : List Param} {d : Option (Id × Expr)} {as : List Value},
    piNamesD ok pre ps = some d → (∀ a ∈ as, ∃ i, a = .IntV i) → as.length = ps.length →
    (param_ids ps).Nodup → (∀ y ∈ pre, y ∉ param_ids ps) →
      (d = none → ∀ env, O.params_have_types P env as ps = true) ∧
      ∀ x q, d = some (x, q) → ∃ ys, ok ys q = true ∧
        (∀ y ∈ ys, y ∈ pre ∨ ∃ i, ((param_ids ps).zip as).lookup y = some (.IntV i)) ∧
        ∀ env, (∀ env', (∀ y w, y ∈ ys → ((param_ids ps).zip as).lookup y = some w →
                lookup_var (env_vars env') y = .Ok w) →
              (∀ o, o ∉ param_ids ps →
                lookup_var (env_vars env') o = lookup_var (env_vars env) o) →
              ∃ fuel, eval O P true fuel env' q = .Ok (.BoolV true)) →
            O.params_have_types P env as ps = true
  | _, [], d, as, h, _, hl, _, _ => by
    simp only [piNamesD, Option.some.injEq] at h
    subst h
    cases as with
    | nil =>
      exact ⟨fun _ _ => (by (rw [(hTW.so hO).params_have_types] <;> try (first | twf | rfl))),
        fun _ _ h => (by cases h)⟩
    | cons _ _ => simp at hl
  | _, .Param z T :: ps, d, [], h, _, hl, _, _ => by simp at hl
  | pre, .Param z T :: ps, d, a :: as, h, ha, hl, hnd, hpre => by
    obtain ⟨i, rfl⟩ := ha _ List.mem_cons_self
    have ha' : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hl' : as.length = ps.length := by simpa using hl
    simp only [param_ids, List.nodup_cons] at hnd
    have hpre' : ∀ y ∈ pre, y ∉ param_ids ps := fun y hy hm =>
      hpre y hy (by simp only [param_ids, List.mem_cons]; exact .inr hm)
    unfold piNamesD at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      obtain ⟨h1, h2⟩ := piNamesD_spec hO hTW (P := P) h ha' hl' hnd.2 (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hnd.1
        · exact hpre' y hy)
      refine ⟨fun hd env => ?_, fun x q hd => ?_⟩
      · (up_typing <;> try rfl)
        simp only [Bool.and_eq_true]
        exact ⟨by (up_typing <;> try rfl), h1 hd _⟩
      obtain ⟨ys, hq, hys, hh⟩ := h2 x q hd
      -- the lookups of the parameters after `z` skip it
      have hskip : ∀ y w, ((param_ids ps).zip as).lookup y = some w →
          ((param_ids (.Param z .IntegerType :: ps)).zip (.IntV i :: as)).lookup y = some w := by
        intro y w hw
        have hyz : (y == z) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          rintro rfl
          exact hnd.1 (lookup_zip_mem hw)
        simp only [param_ids, List.zip_cons_cons, List.lookup_cons, hyz]
        exact hw
      refine ⟨ys, hq, fun y hy => ?_, fun env hex => ?_⟩
      · rcases hys y hy with hy' | ⟨j, hj⟩
        · rcases List.mem_cons.mp hy' with rfl | hy'
          · exact .inr ⟨i, by simp [param_ids]⟩
          · exact .inl hy'
        · exact .inr ⟨j, hskip y _ hj⟩
      (up_typing <;> try rfl)
      simp only [Bool.and_eq_true]
      refine ⟨by (up_typing <;> try rfl), hh _ fun env' hy' hag => hex env' (fun y w hy hw => ?_)
        fun o ho => ?_⟩
      · simp only [param_ids, List.zip_cons_cons, List.lookup_cons] at hw
        split at hw
        · next hyz =>
          simp only [beq_iff_eq] at hyz
          subst hyz
          simp only [Option.some.injEq] at hw
          subst hw
          rw [hag y hnd.1]
          cases env
          simp [env_bind, env_vars, lookup_var]
        · exact hy' y w hy hw
      · simp only [param_ids, List.mem_cons, not_or] at ho
        rw [hag o ho.2]
        cases env
        simp [env_bind, env_vars, lookup_var, ho.1]
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hints⟩, hq⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨fun h => (by cases h), fun x' q' hd => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨z :: pre, hq, fun y hy => ?_, fun env hex => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact .inr ⟨i, by simp [param_ids]⟩
          · exact .inl hy
        (up_typing <;> try rfl)
        simp only [Bool.and_eq_true]
        refine ⟨?_, params_have_types_ints hO hTW ps as _ (all_int hints) ha' hl'⟩
        (up_typing <;> try rfl)
        simp only [Bool.and_eq_true]
        refine ⟨by (up_typing <;> try rfl), ?_⟩
        (up_typing <;> try rfl)
        obtain ⟨fuel, hf⟩ := hex (env_bind env z (.IntV i))
          (fun y w hy hw => by
            rcases List.mem_cons.mp hy with rfl | hy
            · simp only [param_ids, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
                Option.some.injEq] at hw
              subst hw
              cases env; simp [env_bind, env_vars, lookup_var]
            · exact absurd (lookup_zip_mem hw) (hpre y hy))
          (fun o ho => by
            simp only [param_ids, List.mem_cons, not_or] at ho
            cases env
            simp [env_bind, env_vars, lookup_var, ho.1])
        simp only [decide_eq_true_eq]
        exact ⟨fuel, .BoolV true, by simp [hf, value_holds]⟩
      · cases h
    · cases h

end Inox.Joined
