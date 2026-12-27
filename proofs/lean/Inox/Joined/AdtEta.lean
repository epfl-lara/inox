/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
import all Inox.Semantics

@[expose] public section

/-!
# The construction of the fields of a value of its constructor

`SimplifierWithPC.simplifyData` rewrites `C(e.f_1, ..., e.f_n)`, the construction of the fields of
`e` in the order of those of `C`, into `e`, where `e` is of the type of the construction and of the
constructor `C`, whatever `e` is and for any type arguments.

Where the sort of `C` has no invariant, the fields have distinct names and some field is a
field of no other constructor, a value of the construction is the construction of the fields of a
value of `e` of the constructor `C` (`adtOfSels_ok`): selecting that field only has a value on a
value of `C`. Where every value of `e` is of `C`, the construction gets stuck only where `e` does
(`adtOfSels_stuck`). The typed steps compare the stored type arguments by the types of the two
terms (`Joined.StepCtx`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures

/-- `es` selects the fields `fs` of `e`, in order. -/
def selsAdt (e : Expr) : List Param → List Expr → Bool
  | [], [] => true
  | p :: fs, a :: as => Inox.Lowered.exprEq 1000 a (.ADTSelector e (fieldName p)) && selsAdt e fs as
  | _, _ => false

/-- The field `p` of the constructor `c` is a field of no other constructor. -/
def fieldOnly (cs : List Constructor) (c : Id) (p : Param) : Bool :=
  cs.all fun
    | .Constructor d _ gs => d == c || !(gs.map fieldName).contains (fieldName p)

/-- The first of the fields `fs` of the constructor `c` is a field of no other constructor. -/
def firstOnly (cs : List Constructor) (c : Id) : List Param → Bool
  | p :: _ => fieldOnly cs c p
  | [] => false

/-- Some field among `fs` of the constructor `c` is a field of no other constructor. -/
def someOnly (cs : List Constructor) (c : Id) (fs : List Param) : Bool :=
  fs.any (fieldOnly cs c)

theorem firstOnly_someOnly {cs : List Constructor} {c : Id} {fs : List Param}
    (h : firstOnly cs c fs = true) : someOnly cs c fs = true := by
  cases fs with
  | nil => simp [firstOnly] at h
  | cons p _ => exact List.any_eq_true.mpr ⟨p, List.mem_cons_self, h⟩

/-- `eta`: `t` constructs the fields of `e`, of distinct names, in the order of those of its
constructor, with some field that is a field of no other constructor. -/
def adtOfSels (cs : List Constructor) (t e : Expr) : Bool :=
  match t with
  | .ADT c _ es =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ fs) =>
      decide (fs.map fieldName).Nodup && selsAdt e fs es && someOnly cs c fs
    | _ => false
  | _ => false

theorem select_field_mem : ∀ {fs : List Param} {xs : List Value} {f : Id} {v : Value},
    select_field fs xs f = .Ok v → f ∈ fs.map fieldName
  | [], _, _, _, h => by simp [select_field] at h
  | .Param g _ :: fs, [], _, _, h => by simp [select_field] at h
  | .Param g _ :: fs, x :: xs, f, v, h => by
    rw [select_field] at h
    by_cases hg : g = f
    · subst hg; simp [fieldName]
    · simp only [hg, dite_false] at h
      exact List.mem_cons_of_mem _ (select_field_mem h)

theorem select_field_at : ∀ (pre : List Param) (pre' : List Value) {p : Param} {rest : List Param}
    {y : Value} {ys : List Value}, pre.length = pre'.length → fieldName p ∉ pre.map fieldName →
    select_field (pre ++ p :: rest) (pre' ++ y :: ys) (fieldName p) = .Ok y
  | [], [], .Param f _, _, _, _, _, _ => by simp [select_field, fieldName]
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | .Param g _ :: pre, x :: pre', p, rest, y, ys, hl, hn => by
    simp only [List.map_cons, List.mem_cons, not_or, fieldName] at hn
    show select_field (.Param g _ :: (pre ++ p :: rest)) (x :: (pre' ++ y :: ys)) (fieldName p) = _
    rw [select_field]
    have hg : g ≠ fieldName p := fun h => hn.1 h.symm
    simp only [hg, dite_false]
    exact select_field_at pre pre' (by simpa using hl) hn.2

section
variable {O : Oracle} {P : Program} {g : Bool} {m : Int} {env : Env}

theorem selsAdt_eval {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {e : Expr} {c c0 s : Id} {fs : List Param}
    {T : List Ty} {xs : List Value} (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hd : (fs.map fieldName).Nodup) (he : eval O P g m env e = .Ok (.ADTV c T xs)) :
    ∀ (pre rest : List Param) (pre' ys : List Value) (as : List Expr), fs = pre ++ rest →
      xs = pre' ++ ys → pre.length = pre'.length → rest.length = ys.length →
      selsAdt e rest as = true → eval_list O P g m env as = .Ok ys
  | _, [], _, [], [], _, _, _, _, _ => by rw [eval_list]
  | _, [], _, _ :: _, _, _, _, _, h, _ => by simp at h
  | _, _ :: _, _, [], _, _, _, _, h, _ => by simp at h
  | _, [], _, [], _ :: _, _, _, _, _, h => by simp [selsAdt] at h
  | _, _ :: _, _, _ :: _, [], _, _, _, _, h => by simp [selsAdt] at h
  | pre, p :: rest, pre', y :: ys, a :: as, hf, hx, hl, hr, h => by
    simp only [selsAdt, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    rw [Inox.Lowered.exprEq_eq _ _ _ ha]
    have hn : fieldName p ∉ pre.map fieldName := by
      rw [hf, List.map_append, List.map_cons] at hd
      exact fun hm => (List.nodup_append.1 hd).2.2 _ hm _ List.mem_cons_self rfl
    have ih := selsAdt_eval hP hc hd he (pre ++ [p]) rest (pre' ++ [y]) ys as (by simp [hf])
      (by simp [hx]) (by simp [hl]) (by simpa using hr) h
    subst hP
    rw [eval_list, eval, he]
    simp only [hc]
    rw [hf, hx, select_field_at pre pre' hl hn]
    simp only [ih]

/-- Where the selection of the first field of `e` has a value, `e` has a value of a constructor
with that field. -/
theorem first_sel {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {e : Expr} {f : Id} {as : List Expr} {vs : List Value}
    (h : eval_list O P g m env (.ADTSelector e f :: as) = .Ok vs) :
    ∃ c' T xs c0 s gs, eval O P g m env e = .Ok (.ADTV c' T xs) ∧
      lookup_ctor cs c' = .Ok (.Constructor c0 s gs) ∧ f ∈ gs.map fieldName := by
  subst hP
  rw [eval_list] at h
  split at h
  · next u hu =>
    rw [eval] at hu
    split at hu
    · next w hw =>
      split at hu
      · next c' T xs =>
        simp only at hu
        split at hu
        · next k hk =>
          cases k with
          | Constructor c0 s gs => exact ⟨c', T, xs, c0, s, gs, hw, hk, select_field_mem hu⟩
        · cases hu
        · cases hu
      · cases hu
    · cases hu
    · cases hu
  · cases h
  · cases h

/-- Where the evaluation of the selections of the fields `fs` of `e` succeeds, and `p ∈ fs`, `e`
has a value of a constructor with that field. -/
theorem selsAdt_mem_sel {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {e : Expr} :
    ∀ {fs : List Param} {as : List Expr} {vs : List Value} {p : Param},
      selsAdt e fs as = true → eval_list O P g m env as = .Ok vs → p ∈ fs →
      ∃ c' T xs c0 s gs, eval O P g m env e = .Ok (.ADTV c' T xs) ∧
        lookup_ctor cs c' = .Ok (.Constructor c0 s gs) ∧ fieldName p ∈ gs.map fieldName
  | [], _, _, _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, h, _, _ => by simp [selsAdt] at h
  | q :: fs, a :: as, _, p, h, hv, hp => by
    simp only [selsAdt, Bool.and_eq_true] at h
    obtain ⟨ha, hrest⟩ := h
    rw [Inox.Lowered.exprEq_eq _ _ _ ha] at hv
    rcases List.mem_cons.mp hp with rfl | hp
    · exact first_sel hP hv
    · rw [eval_list] at hv
      cases hu : eval O P g m env (.ADTSelector e (fieldName q)) with
      | Stuck => rw [hu] at hv; cases hv
      | OutOfFuel => rw [hu] at hv; cases hv
      | Ok _ =>
        rw [hu] at hv
        cases hvs : eval_list O P g m env as with
        | Stuck => rw [hvs] at hv; cases hv
        | OutOfFuel => rw [hvs] at hv; cases hv
        | Ok _ => exact selsAdt_mem_sel hP hrest hvs hp

theorem construct_noInv {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (hi : noInvCtor cs ss c = true)
    (tps : List Ty) (vs : List Value) :
    construct O P g m env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  subst hP
  unfold noInvCtor at hi
  rw [construct]
  split at hi
  · next c0 s fs hc =>
    simp only [hc]
    split at hi
    · next tp eq hs => simp only [hs]
    · cases hi
  · cases hi

/-- A value of the construction of the fields of `e` is the construction of the fields of a value
of `e` of its constructor, where the values of `e` of that constructor have its fields. -/
theorem adtOfSels_ok {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} {tps : List Ty} {es : List Expr} {e : Expr}
    (h : adtOfSels cs (.ADT c tps es) e = true) (hi : noInvCtor cs ss c = true)
    (hlen : ∀ c0 s fs T xs, lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
      eval O P g m env e = .Ok (.ADTV c T xs) → xs.length = fs.length)
    {v : Value} (hv : eval O P g m env (.ADT c tps es) = .Ok v) :
    ∃ T xs, eval O P g m env e = .Ok (.ADTV c T xs) ∧
      v = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) xs := by
  cases hc : lookup_ctor cs c with
  | Stuck => simp [adtOfSels, hc] at h
  | OutOfFuel => simp [adtOfSels, hc] at h
  | Ok k =>
    obtain ⟨c0, s, fs⟩ := k
    simp only [adtOfSels, hc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hs⟩, hso⟩ := h
    obtain ⟨p, hp, hpo⟩ := List.any_eq_true.mp hso
    rw [eval] at hv
    cases hl : eval_list O P g m env es with
    | Ok vs =>
      rw [hl] at hv
      simp only at hv
      obtain ⟨c', T, xs, c1, s1, gs, he, hk, hm⟩ := selsAdt_mem_sel hP hs hl hp
      obtain ⟨hmem, s2, fs2, hkc⟩ := lookup_ctor_mem hk
      cases hkc
      have hcc : c' = c := by
        simp only [fieldOnly, List.all_eq_true] at hpo
        have := hpo _ hmem
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at this
        rcases this with h1 | h1
        · exact h1
        · simp [hm] at h1
      subst hcc
      have hxl := hlen c0 s _ T xs hc he
      have hall := selsAdt_eval (O := O) (g := g) (m := m) (env := env) hP hc hd he
        [] fs [] xs es rfl rfl rfl hxl.symm hs
      rw [hall] at hl
      cases hl
      rw [construct_noInv hP hi] at hv
      exact ⟨T, vs, he, (Result.Ok.inj hv).symm⟩
    | Stuck => rw [hl] at hv; cases hv
    | OutOfFuel => rw [hl] at hv; cases hv

/-- Where every value of `e` is of the constructor, with its fields, the construction of the fields
of `e` gets stuck only where `e` does. -/
theorem adtOfSels_stuck {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : _}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} {tps : List Ty} {es : List Expr} {e : Expr}
    (h : adtOfSels cs (.ADT c tps es) e = true) (hi : noInvCtor cs ss c = true)
    (hall : ∀ w, eval O P g m env e = .Ok w → ∃ c0 s fs T xs,
      lookup_ctor cs c = .Ok (.Constructor c0 s fs) ∧ w = .ADTV c T xs ∧ xs.length = fs.length)
    (hst : eval O P g m env (.ADT c tps es) = .Stuck) : eval O P g m env e = .Stuck := by
  cases hc : lookup_ctor cs c with
  | Stuck => simp [adtOfSels, hc] at h
  | OutOfFuel => simp [adtOfSels, hc] at h
  | Ok k =>
    obtain ⟨c0, s, fs⟩ := k
    simp only [adtOfSels, hc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hs⟩, hso⟩ := h
    obtain ⟨p, fs', rfl⟩ : ∃ p fs', fs = p :: fs' := by
      cases fs with
      | nil => simp [someOnly] at hso
      | cons p fs' => exact ⟨p, fs', rfl⟩
    obtain ⟨a, as, rfl⟩ : ∃ a as, es = a :: as := by
      cases es with
      | nil => simp [selsAdt] at hs
      | cons a as => exact ⟨a, as, rfl⟩
    have ha : a = .ADTSelector e (fieldName p) := by
      simp only [selsAdt, Bool.and_eq_true] at hs
      exact Inox.Lowered.exprEq_eq _ _ _ hs.1
    cases he : eval O P g m env e with
    | Ok w =>
      obtain ⟨c1, s1, fs1, T, xs, hc1, rfl, hxl⟩ := hall w he
      rw [hc] at hc1
      cases hc1
      have hl := selsAdt_eval (O := O) (g := g) (m := m) (env := env) hP hc hd he
        [] (p :: fs') [] xs (a :: as) rfl rfl rfl hxl.symm hs
      rw [eval, hl] at hst
      simp only at hst
      rw [construct_noInv hP hi] at hst
      cases hst
    | Stuck => rfl
    | OutOfFuel =>
      rw [eval, eval_list, ha, eval, he] at hst
      cases hst

end

end Inox.Joined
