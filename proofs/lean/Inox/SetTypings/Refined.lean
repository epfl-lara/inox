/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTypings.Check

/-!
# The refined sorts that the source types: nested sets and dependent tuples

`SetOk` is about the sets of refined integers, `(Set (! Int :var y :restrict p))`. The source
types its variables with refined sorts that nest these sets, `(Set (Set (! Int …)))`, or put them
in tuples whose later components depend on the earlier ones,
`(Tuple (! Int :var n) (Set (! Int :var y :restrict (> y n))))`. `RefOk ρ T v` says that the
refinements of such a type `T` hold of the value `v`, as `pevalE` evaluates their predicates,
where the names bound around them have the values `ρ`; `RefsOk env qs` says it of the values of
the query's variables `qs` in the environment `env`, as `SetOk` (`refsOk_iff_setOk` relates them
on the sets of refined integers).

The refinements hold of the values that Inox gives these types (`refOk_of_has_type`), where the
predicates are of `pShape` and of the names bound to integers around them (`refScoped`).
-/

namespace Inox.SetTypings
open Inox.Semantics Inox.Joined Inox.Bridge Logos

/-- `T` is a type of integers, possibly refined. -/
def intTy : Ty → Bool
  | .IntegerType => true
  | .RefinementType _ B _ => intTy B
  | _ => false

/-- The names bound to integers under a binder `y` of the type `T`, where those of `Δ` are
around it: `y` too where `T` is of integers, and not `y` otherwise. -/
def bindΔ (Δ : List Id) (y : Id) (T : Ty) : List Id :=
  if intTy T then y :: Δ else Δ.filter (· != y)

mutual
/-- `T` is a type of integers, booleans, sets, tuples and dependent tuples, possibly refined, whose
predicates are of `pShape` and of the names bound to integers: the names `Δ` around `T`, the
variable of a refinement of integers, and the components of integers before them in a dependent
tuple. -/
def refScoped (Δ : List Id) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .RefinementType y B p =>
    refScoped Δ B && pShape p && (pVars p).all fun x => (bindΔ Δ y B).contains x
  | .SetType A => refScoped Δ A
  | .TupleType Ts => refScopedL Δ Ts
  | .SigmaType ps U => refScopedP Δ ps U
  | _ => false
termination_by T => sizeOf T
/-- `refScoped` of each type. -/
def refScopedL (Δ : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => refScoped Δ T && refScopedL Δ Ts
termination_by Ts => sizeOf Ts
/-- `refScoped` of the components of a dependent tuple, each under the names before it. -/
def refScopedP (Δ : List Id) : List Param → Ty → Bool
  | [], U => refScoped Δ U
  | .Param y T :: ps, U => refScoped Δ T && refScopedP (bindΔ Δ y T) ps U
termination_by ps U => sizeOf ps + sizeOf U
end

mutual
/-- The refinements of `T` hold of `v`, as `pevalE` evaluates their predicates where the names
around them have the values `ρ`: `v` is an integer or a boolean of these types, a set whose
members are of the type of its elements, or a tuple whose components are of the types of the
components, those of a dependent tuple where the components before them have their values. -/
inductive RefOk : List (Id × Value) → Ty → Value → Prop where
  | int (ρ : List (Id × Value)) (i : Int) : RefOk ρ .IntegerType (.IntV i)
  | bool (ρ : List (Id × Value)) (b : Bool) : RefOk ρ .BooleanType (.BoolV b)
  | refine {ρ : List (Id × Value)} {y : Id} {B : Ty} {p : Expr} {v : Value} (h : RefOk ρ B v)
      (hp : pevalE ((y, v) :: ρ) p = some (.BoolV true)) : RefOk ρ (.RefinementType y B p) v
  | set {ρ : List (Id × Value)} {A A' : Ty} {ws : List Value} (h : ∀ w ∈ ws, RefOk ρ A w) :
      RefOk ρ (.SetType A) (.SetV A' ws)
  | tuple {ρ : List (Id × Value)} {Ts : List Ty} {vs : List Value} (h : RefOkL ρ Ts vs) :
      RefOk ρ (.TupleType Ts) (.TupleV vs)
  | sigma {ρ : List (Id × Value)} {ps : List Param} {U : Ty} {vs : List Value}
      (h : RefOkP ρ ps U vs) : RefOk ρ (.SigmaType ps U) (.TupleV vs)
/-- `RefOk` of each value, position by position. -/
inductive RefOkL : List (Id × Value) → List Ty → List Value → Prop where
  | nil (ρ : List (Id × Value)) : RefOkL ρ [] []
  | cons {ρ : List (Id × Value)} {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value}
      (h : RefOk ρ T v) (hr : RefOkL ρ Ts vs) : RefOkL ρ (T :: Ts) (v :: vs)
/-- `RefOk` of the components of a dependent tuple, each where the components before it have
their values. -/
inductive RefOkP : List (Id × Value) → List Param → Ty → List Value → Prop where
  | last {ρ : List (Id × Value)} {U : Ty} {v : Value} (h : RefOk ρ U v) : RefOkP ρ [] U [v]
  | cons {ρ : List (Id × Value)} {y : Id} {T : Ty} {ps : List Param} {U : Ty} {v : Value}
      {vs : List Value} (h : RefOk ρ T v) (hr : RefOkP ((y, v) :: ρ) ps U vs) :
      RefOkP ρ (.Param y T :: ps) U (v :: vs)
end

/-- A value of a type of integers is an integer. -/
theorem int_of_refOk : ∀ {ρ : List (Id × Value)} {T : Ty} {v : Value}, intTy T = true →
    RefOk ρ T v → ∃ i, v = .IntV i
  | _, _, _, _, .int _ i => ⟨i, rfl⟩
  | _, _, _, h, .refine hB _ => int_of_refOk (by simpa [intTy] using h) hB
  | _, _, _, h, .bool _ _ => by simp [intTy] at h
  | _, _, _, h, .set _ => by simp [intTy] at h
  | _, _, _, h, .tuple _ => by simp [intTy] at h
  | _, _, _, h, .sigma _ => by simp [intTy] at h

/-- The names `Δ` have in the environment `env` the values that `ρ` gives them, integers. -/
def Mirror (env : Env) (ρ : List (Id × Value)) (Δ : List Id) : Prop :=
  ∀ x ∈ Δ, ∀ w, lookup_var (env_vars env) x = .Ok w → ρ.lookup x = some w ∧ ∃ i, w = .IntV i

theorem mirror_nil (env : Env) (ρ : List (Id × Value)) : Mirror env ρ [] := fun _ h => by
  cases h

theorem mirror_bind {env : Env} {ρ : List (Id × Value)} {Δ : List Id} {y : Id} {T : Ty}
    {v : Value} (h : Mirror env ρ Δ) (hv : intTy T = true → ∃ i, v = .IntV i) :
    Mirror (env_bind env y v) ((y, v) :: ρ) (bindΔ Δ y T) := by
  intro x hx w hw
  obtain ⟨tys, bs⟩ := env
  simp only [env_bind, env_vars, lookup_var] at hw
  by_cases hxy : x = y
  · subst hxy
    simp only [dite_true, Result.Ok.injEq] at hw
    subst hw
    unfold bindΔ at hx
    split at hx
    · next hT => exact ⟨by simp, hv hT⟩
    · simp at hx
  · simp only [hxy, dite_false] at hw
    have hx' : x ∈ Δ := by
      unfold bindΔ at hx
      split at hx
      · exact (List.mem_cons.mp hx).resolve_left hxy
      · exact (List.mem_filter.mp hx).1
    have := h x hx' w (by simpa [env_vars] using hw)
    simp only [List.lookup, show (x == y) = false from by simpa using hxy]
    exact this

section
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
include hO hTW

mutual
/-- The refinements of a type of `refScoped` that Inox gives a value hold of it. -/
theorem refOk_of_has_type : ∀ (T : Ty) {Δ : List Id} {env : Env} {ρ : List (Id × Value)}
    {v : Value}, refScoped Δ T = true → Mirror env ρ Δ → O.has_type P env v T = true →
    RefOk ρ T v
  | .IntegerType, _, _, _, v, _, _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> first | exact .int _ _ | simp at h
  | .BooleanType, _, _, _, v, _, _, h => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> first | exact .bool _ _ | simp at h
  | .RefinementType y B p, Δ, env, ρ, v, hs, hm, h => by
    simp only [refScoped, Bool.and_eq_true, List.all_eq_true] at hs
    obtain ⟨⟨hsB, hp⟩, hvars⟩ := hs
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    have hB := refOk_of_has_type B hsB hm h.1
    have hh := h.2
    (rw [(hTW.so hO).holds] at hh <;> try twf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨fuel, w, hev, hw⟩ := hh
    refine .refine hB (eval_pevalV_holds p hp (fun x hx w' hw' => ?_) hev hw)
    exact mirror_bind (T := B) hm (fun hi => int_of_refOk hi hB) x
      (List.contains_iff_mem.mp (hvars x hx)) w' hw'
  | .SetType A, Δ, env, ρ, v, hs, hm, h => by
    simp only [refScoped] at hs
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | SetV base xs =>
      simp only [Bool.and_eq_true] at h
      exact .set fun w hw =>
        refOk_of_has_type A hs hm (all_have_type_mem hO hTW h.2.1 w hw)
    | _ => simp at h
  | .TupleType Ts, Δ, env, ρ, v, hs, hm, h => by
    simp only [refScoped] at hs
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | TupleV vs => exact .tuple (refOkL_of_have_types Ts hs hm h)
    | _ => simp at h
  | .SigmaType ps U, Δ, env, ρ, v, hs, hm, h => by
    simp only [refScoped] at hs
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | TupleV vs => exact .sigma (refOkP_of_sigma ps U hs hm h)
    | _ => simp at h
  | .UnitType, _, _, _, _, hs, _, _ | .CharType, _, _, _, _, hs, _, _
  | .RealType, _, _, _, _, hs, _, _ | .StringType, _, _, _, _, hs, _, _
  | .BVType _ _, _, _, _, _, hs, _, _ | .FPType _ _, _, _, _, _, hs, _, _
  | .RoundingModeType, _, _, _, _, hs, _, _ | .TypeParameter _, _, _, _, _, hs, _, _
  | .BagType _, _, _, _, _, hs, _, _ | .MapType _ _, _, _, _, _, hs, _, _
  | .FunctionType _ _, _, _, _, _, hs, _, _ | .ADTType _ _, _, _, _, _, hs, _, _
  | .PropType, _, _, _, _, hs, _, _ | .PiType _ _, _, _, _, _, hs, _, _ => by
    simp [refScoped] at hs
termination_by T _ _ _ _ _ _ _ => sizeOf T

/-- `refOk_of_has_type` of each value. -/
theorem refOkL_of_have_types : ∀ (Ts : List Ty) {Δ : List Id} {env : Env}
    {ρ : List (Id × Value)} {vs : List Value}, refScopedL Δ Ts = true → Mirror env ρ Δ →
    O.have_types P env vs Ts = true → RefOkL ρ Ts vs
  | [], _, _, _, vs, _, _, h => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    cases vs with
    | nil => exact .nil _
    | cons _ _ => simp at h
  | T :: Ts, _, _, _, vs, hs, hm, h => by
    simp only [refScopedL, Bool.and_eq_true] at hs
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [Bool.and_eq_true] at h
      exact .cons (refOk_of_has_type T hs.1 hm h.1) (refOkL_of_have_types Ts hs.2 hm h.2)
termination_by Ts _ _ _ _ _ _ _ => sizeOf Ts

/-- `refOk_of_has_type` of the components of a dependent tuple. -/
theorem refOkP_of_sigma : ∀ (ps : List Param) (U : Ty) {Δ : List Id} {env : Env}
    {ρ : List (Id × Value)} {vs : List Value}, refScopedP Δ ps U = true → Mirror env ρ Δ →
    O.sigma_has_type P env vs ps U = true → RefOkP ρ ps U vs
  | [], U, _, _, _, vs, hs, hm, h => by
    simp only [refScopedP] at hs
    (rw [(hTW.so hO).sigma_has_type] at h <;> try twf)
    match vs, h with
    | [v], h => exact .last (refOk_of_has_type U hs hm h)
  | .Param y T :: ps, U, _, _, _, vs, hs, hm, h => by
    simp only [refScopedP, Bool.and_eq_true] at hs
    (rw [(hTW.so hO).sigma_has_type] at h <;> try twf)
    match vs, h with
    | v :: vs, h =>
      simp only [Bool.and_eq_true] at h
      have hT := refOk_of_has_type T hs.1 hm h.1
      exact .cons hT (refOkP_of_sigma ps U hs.2
        (mirror_bind hm fun hi => int_of_refOk hi hT) h.2)
termination_by ps U _ _ _ _ _ _ _ => sizeOf ps + sizeOf U
end

end

/-- The values of the variables `qs` of the query, in the environment `env` of these variables
(as `SetOk`), are of their refined types: `RefOk` of no names around. -/
def RefsOk (env : Env) (qs : List (Id × Ty)) : Prop :=
  ∀ q T, (q, T) ∈ qs → ∃ v, lookup_var (env_vars env) q = .Ok v ∧ RefOk [] T v

theorem refsOk_nil (env : Env) : RefsOk env [] := fun _ _ h => by cases h

/-- The sets of refined integers of `qs`, as `RefsOk` reads them. -/
def setTys (qs : List (Id × Id × Expr)) : List (Id × Ty) :=
  qs.map fun (q, y, e) => (q, .SetType (.RefinementType y .IntegerType e))

/-- `RefsOk` holds of the sets of refined integers that `SetOk` reads. -/
theorem refsOk_of_setOk {env : Env} {qs : List (Id × Id × Expr)} (h : SetOk env qs) :
    RefsOk env (setTys qs) := by
  intro q T hm
  obtain ⟨⟨q', y, e⟩, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨ws, hv, hws⟩ := h q' y e hm'
  refine ⟨_, hv, .set fun w hw => ?_⟩
  obtain ⟨⟨i, rfl⟩, hp⟩ := hws w hw
  exact .refine (.int _ i) hp

end Inox.SetTypings
