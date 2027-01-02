/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DomainContracts
public import Inox.ErasedCheck
import all Inox.Semantics

@[expose] public section

/-!
# Typings at refined type arguments that aren't determined to be false

A typing at a type of `NoFunTy`, such as `Set[{x : Int | 0 < x}]` or a datatype at type arguments with
refinements, that isn't determined to be false is one at the erased type (`open_noFun`), as `open_erase` says of
other types. The arguments that the typings of function values speak of are typed this way, so a function value
of a function type is of the one with contracts on its parameters (`typed_of_widerFn`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Typing Inox.Encoded Inox.TypeFree

variable {O : Oracle} {Q : Program}

/-- Typings that aren't determined to be false are those whose definitions hold with such typings. -/
theorem open_type_iff (hT : O.Answered) {env : Env} {v : Value} {T : Ty} :
    openAns O (.has_type Q env v T) = true ↔ O.rhsWith (openAns O) (.has_type Q env v T) = true :=
  ⟨open_type hT, open_of_rhs hT⟩

/-- Questions of the same definition are determined to be false alike. -/
theorem open_of_rhs_eq (hT : O.Answered) {q q' : Question} (e : ∀ qa, O.rhsWith qa q = O.rhsWith qa q')
    (h : openAns O q = true) : openAns O q' = true := by
  obtain ⟨qa, hqa, h⟩ := (open_iff hT).1 h
  exact (open_iff hT).2 ⟨qa, hqa, (e qa).symm.trans h⟩

section
variable (hT : O.Answered)
include hT

theorem open_tuple_cons {env : Env} {w : Value} {t : Ty} {ts : List Ty} :
    openAns O (.has_type Q env w (.TupleType (t :: ts))) = true ↔ ∃ v vs, w = .TupleV (v :: vs) ∧
      openAns O (.has_type Q env v t) = true ∧ openAns O (.has_type Q env (.TupleV vs) (.TupleType ts)) = true := by
  have tup : ∀ {vs : List Value} {ts : List Ty},
      openAns O (.has_type Q env (.TupleV vs) (.TupleType ts)) = true ↔ openAns O (.have_types Q env vs ts) = true := by
    intro vs ts
    rw [open_type_iff hT]
    simp only [Oracle.rhsWith]
  constructor
  · intro h
    replace h := open_type hT h
    cases w <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    rename_i vs
    replace h := open_types hT h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    exact ⟨_, _, rfl, h.1, tup.2 h.2⟩
  · rintro ⟨v, vs, rfl, h1, h2⟩
    refine tup.2 (open_of_rhs hT ?_)
    simp only [Oracle.rhsWith, Bool.and_eq_true]
    exact ⟨h1, tup.1 h2⟩

theorem open_refine {tys : List TypeBinding} {vars : List Binding} {v : Value} {x : Id} {F : Ty} {p : Expr} :
    openAns O (.has_type Q (.Env tys vars) v (.RefinementType x F p)) = true ↔
      openAns O (.has_type Q (.Env tys vars) v F) = true ∧
        openAns O (.holds Q (.Env tys (.Binding x v :: vars)) p) = true := by
  rw [open_type_iff hT]
  simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true]

theorem open_all_have {env : Env} {A : Ty} : ∀ {xs : List Value},
    openAns O (.all_have_type Q env xs A) = true ↔ ∀ x ∈ xs, openAns O (.has_type Q env x A) = true
  | [] => ⟨fun _ _ h => (by cases h), fun _ => open_of_rhs hT (by simp only [Oracle.rhsWith])⟩
  | x :: xs => by
    have e : openAns O (.all_have_type Q env (x :: xs) A) = true ↔
        O.rhsWith (openAns O) (.all_have_type Q env (x :: xs) A) = true :=
      ⟨openAns_rhs hT fun _ _ hm => Oracle.rhs_list_mono (fun r _ => hm r) (by simp), open_of_rhs hT⟩
    rw [e]
    simp only [Oracle.rhsWith, Bool.and_eq_true, open_all_have, List.forall_mem_cons]

theorem open_set {env : Env} {A : Ty} {v : Value} :
    openAns O (.has_type Q env v (.SetType A)) = true ↔ ∃ b xs, v = .SetV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧ (∀ x ∈ xs, openAns O (.has_type Q env x A) = true) ∧
      ∃ fuel, distinct_values O Q fuel xs = .Ok true := by
  rw [open_type_iff hT]
  constructor
  · intro h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, open_all_have hT] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    simpa only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq, open_all_have hT] using h

theorem open_bag_entries {env : Env} {A : Ty} : ∀ {xs : List BagEntry},
    openAns O (.bag_has_type Q env xs A) = true ↔ ∀ x n, BagEntry.BagEntry x n ∈ xs →
      0 < n ∧ openAns O (.has_type Q env x A) = true
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ => open_of_rhs hT (by simp only [Oracle.rhsWith])⟩
  | .BagEntry a m :: xs => by
    have e : openAns O (.bag_has_type Q env (.BagEntry a m :: xs) A) = true ↔
        O.rhsWith (openAns O) (.bag_has_type Q env (.BagEntry a m :: xs) A) = true :=
      ⟨openAns_rhs hT fun _ _ hm => Oracle.rhs_list_mono (fun r _ => hm r) (by simp), open_of_rhs hT⟩
    rw [e]
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq, open_bag_entries, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ x n (hx | hx)
      · cases hx; exact h1
      · exact h2 x n hx
    · exact fun h => ⟨h _ _ (.inl rfl), fun x n hx => h x n (.inr hx)⟩

theorem open_bag_type {env : Env} {A : Ty} {v : Value} :
    openAns O (.has_type Q env v (.BagType A)) = true ↔ ∃ b xs, v = .BagV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ openAns O (.has_type Q env x A) = true) ∧
      ∃ fuel, distinct_values O Q fuel (bag_elems xs) = .Ok true := by
  rw [open_type_iff hT]
  constructor
  · intro h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, open_bag_entries hT] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    simpa only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq, open_bag_entries hT] using h

theorem open_map_entries {env : Env} {A B : Ty} : ∀ {xs : List MapEntry},
    openAns O (.map_has_type Q env xs A B) = true ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs →
      openAns O (.has_type Q env k A) = true ∧ openAns O (.has_type Q env w B) = true
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ => open_of_rhs hT (by simp only [Oracle.rhsWith])⟩
  | .MapEntry a b :: xs => by
    have e : openAns O (.map_has_type Q env (.MapEntry a b :: xs) A B) = true ↔
        O.rhsWith (openAns O) (.map_has_type Q env (.MapEntry a b :: xs) A B) = true :=
      ⟨openAns_rhs hT fun _ _ hm => Oracle.rhs_list_mono (fun r _ => hm r) (by simp), open_of_rhs hT⟩
    rw [e]
    simp only [Oracle.rhsWith, Bool.and_eq_true, open_map_entries, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ x n (hx | hx)
      · cases hx; exact h1
      · exact h2 x n hx
    · exact fun h => ⟨h _ _ (.inl rfl), fun x n hx => h x n (.inr hx)⟩

theorem open_map {env : Env} {A B : Ty} {v : Value} :
    openAns O (.has_type Q env v (.MapType A B)) = true ↔ ∃ kt vt xs d, v = .MapV kt vt xs d ∧
      erase kt = erase (O.resolve (env_types env) A) ∧
      erase vt = erase (O.resolve (env_types env) B) ∧ openAns O (.has_type Q env d B) = true ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs →
        openAns O (.has_type Q env k A) = true ∧ openAns O (.has_type Q env w B) = true) ∧
      ∃ fuel, distinct_values O Q fuel (map_keys xs) = .Ok true := by
  rw [open_type_iff hT]
  constructor
  · intro h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, open_map_entries hT, and_assoc] at h
    exact ⟨_, _, _, _, rfl, h⟩
  · rintro ⟨kt, vt, xs, d, rfl, h⟩
    simpa only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq, open_map_entries hT, and_assoc] using h

theorem open_params_iff {env : Env} {vs : List Value} {ps : List Param} :
    openAns O (.params_have_types Q env vs ps) = true ↔
      O.rhsWith (openAns O) (.params_have_types Q env vs ps) = true := ⟨open_params hT, open_of_rhs hT⟩

theorem open_params_cons {env : Env} {x : Id} {t : Ty} {ps : List Param} {vs : List Value} :
    openAns O (.params_have_types Q env vs (.Param x t :: ps)) = true ↔ ∃ u us, vs = u :: us ∧
      openAns O (.has_type Q env u t) = true ∧
        openAns O (.params_have_types Q (env_bind env x u) us ps) = true := by
  rw [open_params_iff hT]
  cases vs with
  | nil => simp [Oracle.rhsWith]
  | cons u us =>
    simp only [Oracle.rhsWith, Bool.and_eq_true, List.cons.injEq]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, e'⟩, h⟩ => by subst e e'; exact h⟩

theorem open_sort {s : Id} {tps : List Id} {I : Option Id} (hs : SortDef Q s tps I)
    {tys : List TypeBinding} {vars : List Binding} {args : List Ty} {v : Value} :
    openAns O (.has_type Q (.Env tys vars) v (.ADTType s args)) = true ↔ ∃ c ps vs,
      v = .ADTV c (erase_all (O.resolve_all tys args)) vs ∧ CtorDef Q c s ps ∧
        openAns O (.params_have_types Q (.Env (bind_types tps args tys) []) vs ps) = true ∧
          ∀ g, I = some g → openAns O (.invariant_holds Q g args tys v) = true := by
  rw [open_type_iff hT]
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  constructor
  · intro hv
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at hv
    simp only [hss, env_types] at hv
    split at hv
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨h1, h2⟩, hpar, hi⟩ := hv
      obtain rfl := dec_true h1
      obtain rfl := dec_true h2
      exact ⟨_, fields, _, rfl, ⟨c1, hc⟩, hpar, fun g hg => by subst hg; exact hi⟩
    · cases hv
  · rintro ⟨c, ps, vs, rfl, ⟨c1, hc⟩, hv, hi⟩
    simp only [Oracle.rhsWith, hc, hss, env_types, decide_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨hv, ?_⟩
    cases I with
    | none => rfl
    | some g => exact hi g rfl

theorem open_tparam {tys u : List TypeBinding} {a y : Id} {T : Ty}
    (hl : lookup_type tys a = some (.TypeBinding y T u)) (vars : List Binding) (v : Value) :
    openAns O (.has_type Q (.Env tys vars) v (.TypeParameter a)) = true ↔
      openAns O (.has_type Q (.Env u []) v T) = true := by
  have e := fun qa => Oracle.rhsWith_tparam (O := O) (P := Q) (env := .Env tys vars) (v := v) qa hl
  exact ⟨open_of_rhs_eq hT e, open_of_rhs_eq hT fun qa => (e qa).symm⟩

theorem open_sigma_iff {env : Env} {vs : List Value} {ps : List Param} {U : Ty} :
    openAns O (.sigma_has_type Q env vs ps U) = true ↔
      O.rhsWith (openAns O) (.sigma_has_type Q env vs ps U) = true := ⟨open_sigma hT, open_of_rhs hT⟩

end

/-- The open typings at the type `T` in the types `e1` are, below the size `n`, ones at `T'` in the types `e2`, and
the types are the same without their refinements. -/
def OpenSub (O : Oracle) (Q : Program) (n : Nat) (e1 e2 : List TypeBinding) (T T' : Ty) : Prop :=
  erase (O.resolve e1 T) = erase (O.resolve e2 T') ∧ ∀ vars v, sizeOf v < n →
    openAns O (.has_type Q (.Env e1 vars) v T) = true → openAns O (.has_type Q (.Env e2 vars) v T') = true

/-- The type parameters are bound to types of more open typings, below the size `n`. -/
def OpenEnv (O : Oracle) (Q : Program) (n : Nat) (e1 e2 : List TypeBinding) : Prop :=
  ∀ x, (lookup_type e1 x = none ∧ lookup_type e2 x = none) ∨
    ∃ y t u y' t' u', lookup_type e1 x = some (.TypeBinding y t u) ∧
      lookup_type e2 x = some (.TypeBinding y' t' u') ∧ OpenSub O Q n u u' t t'

theorem OpenEnv.erased {n : Nat} {e1 e2 : List TypeBinding} (h : OpenEnv O Q n e1 e2) : ErasedAlike O e1 e2 := fun x =>
  (h x).imp id fun ⟨y, t, u, y', t', u', h1, h2, h3⟩ => ⟨y, t, u, y', t', u', h1, h2, h3.1⟩

theorem openEnv_bind {n : Nat} {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (OpenSub O Q n e1 e2) ts1 ts2) : ∀ ps : List Id,
      OpenEnv O Q n (bind_types ps ts1 e1) (bind_types ps ts2 e2) := by
  induction h with
  | nil => intro ps x; cases ps <;> exact .inl (by simp [bind_types, lookup_type])
  | cons h _ ih =>
    intro ps
    cases ps with
    | nil => exact fun x => .inl (by simp [bind_types, lookup_type])
    | cons p ps =>
      intro x
      simp only [bind_types, lookup_type]
      split
      · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h⟩
      · exact ih ps x

theorem openSub_all (hO : O.Sound) {n : Nat} {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (OpenSub O Q n e1 e2) ts1 ts2) :
    erase_all (O.resolve_all e1 ts1) = erase_all (O.resolve_all e2 ts2) := by
  induction h with
  | nil => rw [hO.resolve_all, hO.resolve_all]
  | cons h _ ih => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, h.1, ih]

section
variable (hO : O.Sound) (hT : O.Answered) {ok : Id → Prop} (hM : Inox.Encoded.MonoSorts O Q ok)
include hO hT hM

/-- An open typing at a sort at type arguments is one at type arguments of more open typings. -/
theorem open_adt_step {n : Nat} (ih : ∀ {T e1 e2}, MonoTy O Q ok T → OpenEnv O Q n e1 e2 → OpenSub O Q n e1 e2 T T)
    {s : Id} (hs : ok s) {e1 e2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : List.Forall₂ (OpenSub O Q n e1 e2) ts1 ts2) :
    OpenSub O Q (n + 1) e1 e2 (.ADTType s ts1) (.ADTType s ts2) := by
  have e := openSub_all hO h
  obtain ⟨tps, I, hd, hI, hc⟩ := hM s hs
  refine ⟨by rw [hO.resolve, hO.resolve]; simp only [erase, e], fun vars v hv t => ?_⟩
  obtain ⟨c, ps, vs, rfl, hcd, hp, hi⟩ := (open_sort hT hd).1 t
  refine (open_sort hT hd).2 ⟨c, ps, vs, by rw [e], hcd, ?_, fun g hg => ?_⟩
  · have hE := openEnv_bind h tps
    have sz : ∀ v ∈ vs, sizeOf v < n := fun v hv' => by
      have := List.sizeOf_lt_of_mem hv'
      simp at hv
      omega
    have hc := hc c ps hcd
    clear hcd t hv hi
    generalize ([] : List Binding) = w at hp ⊢
    induction ps generalizing vs w with
    | nil =>
      refine (open_params_iff hT).2 ?_
      have := (open_params_iff hT).1 hp
      cases vs <;> simp only [Oracle.rhsWith] at this ⊢
      exact this
    | cons p ps ihp =>
      obtain ⟨x, F⟩ := p
      obtain ⟨u, us, rfl, h1, h2⟩ := (open_params_cons hT).1 hp
      exact (open_params_cons hT).2 ⟨_, _, rfl,
        (ih (hc _ List.mem_cons_self) hE).2 _ _ (sz _ List.mem_cons_self) h1,
        ihp us (fun v hv => sz v (List.mem_cons_of_mem _ hv)) (fun p hp => hc p (List.mem_cons_of_mem _ hp)) _ h2⟩
  · exact open_of_rhs_eq hT (fun qa => hI g hg e _ qa) (hi g hg)

/-- The open typings at a type of `MonoTy` are ones in environments whose type parameters have more. -/
theorem open_mono : ∀ (n : Nat) {T : Ty} {e1 e2 : List TypeBinding}, MonoTy O Q ok T → OpenEnv O Q n e1 e2 →
    OpenSub O Q n e1 e2 T T := by
  intro n
  induction n with
  | zero => exact fun _ hE => ⟨hE.erased.resolve hO _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ihn =>
  intro T e1 e2 h hE
  refine ⟨hE.erased.resolve hO _, ?_⟩
  have low : ∀ {T e1 e2}, OpenSub O Q (n + 1) e1 e2 T T → OpenSub O Q n e1 e2 T T := fun h =>
    ⟨h.1, fun vars v hv => h.2 vars v (by omega)⟩
  induction h with
  | param x =>
    intro vars v hv t
    rcases hE x with ⟨h1, h2⟩ | ⟨_, _, _, _, _, _, h1, h2, h3⟩
    · exact open_of_rhs_eq hT
        (fun qa => by cases v <;> (simp only [Oracle.rhsWith, env_types]; split <;> split <;> simp_all)) t
    · exact (open_tparam hT h2 vars v).2 (h3.2 [] v hv ((open_tparam hT h1 vars v).1 t))
  | closed h =>
    intro vars v _ t
    have r := (openAns_consistent hT).1
    exact (r _ _ (h.2 Q e2 vars v)).trans ((r _ _ (h.2 Q e1 vars v)).symm.trans t)
  | tupleNil =>
    intro vars v _ t
    replace t := open_type hT t
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at t
    refine open_of_rhs hT ?_
    simp only [Oracle.rhsWith]
    exact open_of_rhs_eq hT (fun qa => by simp only [Oracle.rhsWith]) t
  | tupleCons _ _ ih ihr =>
    intro vars v hv t
    obtain ⟨u, us, rfl, t1, t2⟩ := (open_tuple_cons hT).1 t
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hv
    exact (open_tuple_cons hT).2 ⟨_, _, rfl, ih vars u (by omega) t1,
      ihr vars (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2⟩
  | set _ ih =>
    intro vars v hv t
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (open_set hT).1 t
    refine (open_set hT).2 ⟨b, xs, rfl, ?_, fun x hm => ih vars x ?_ (h2 x hm), h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · have := SetOps.set_size b hm; omega
  | bag _ ih =>
    intro vars v hv t
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (open_bag_type hT).1 t
    refine (open_bag_type hT).2 ⟨b, xs, rfl, ?_, fun x m hm => ⟨(h2 x m hm).1, ih vars x ?_ (h2 x m hm).2⟩, h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · have := List.sizeOf_lt_of_mem hm
      simp at this hv
      omega
  | map _ _ ih ih' =>
    intro vars v hv t
    obtain ⟨kt, vt, xs, d, rfl, h1, h1', hd, h2, h3⟩ := (open_map hT).1 t
    refine (open_map hT).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, ih' vars d ?_ hd,
      fun k w hm => ⟨ih vars k ?_ (h2 k w hm).1, ih' vars w ?_ (h2 k w hm).2⟩, h3⟩
    · simp only [env_types] at h1 ⊢
      rw [h1, hE.erased.resolve hO]
    · simp only [env_types] at h1' ⊢
      rw [h1', hE.erased.resolve hO]
    · have := SetOps.default_size d xs kt vt; omega
    · have := SetOps.map_size (d := d) kt vt hm; omega
    · have := SetOps.map_size (d := d) kt vt hm; omega
  | @refine x t p _ hp ih =>
    intro vars v hv t
    obtain ⟨t1, t2⟩ := (open_refine hT).1 t
    exact (open_refine hT).2 ⟨ih vars v hv t1, open_of_rhs_eq hT (fun qa => hp _ _ hE.erased _ qa) t2⟩
  | @sort s ts hs _ ih =>
    refine (open_adt_step hO hT hM (fun h hE => ihn h hE) hs ?_).2
    clear hs
    induction ts with
    | nil => exact .nil
    | cons t ts ihs2 =>
      exact .cons (low ⟨hE.erased.resolve hO _, ih t List.mem_cons_self⟩)
        (ihs2 (fun t h => ‹∀ t' ∈ _, MonoTy O Q ok t'› t (List.mem_cons_of_mem _ h)) fun t h => ih t (List.mem_cons_of_mem _ h))

end

/-- **An open typing at a type of `NoFunTy` is one at the erased type**, in every environment without types. -/
theorem open_noFun (hO : O.Sound) (hT : O.Answered) {ok : Id → Bool} (hS : ErasedSorts O Q ok) {T : Ty}
    (h : NoFunTy ok T) : ∀ vars vars' v, openAns O (.has_type Q (.Env [] vars) v T) = true →
      openAns O (.has_type Q (.Env [] vars') v (erase T)) = true := by
  have r0 := Inox.Bridge.resolve_empty hO
  have envs : ∀ {T : Ty}, erase T = T → ∀ vars vars' v, openAns O (.has_type Q (.Env [] vars) v T) = true →
      openAns O (.has_type Q (.Env [] vars') v T) = true := fun h vars vars' v ho => by
    rw [← (openAns_consistent hT).1 _ _ (sq_erased h vars vars' v)]; exact ho
  suffices h : ∀ vars v, openAns O (.has_type Q (.Env [] vars) v T) = true →
      openAns O (.has_type Q (.Env [] vars) v (erase T)) = true from
    fun vars vars' v hv => envs (erase_erase _) vars vars' v (h vars v hv)
  induction h with
  | base he => intro vars v hv; rwa [he]
  | refine _ ih => intro vars v hv; exact ih vars v ((open_refine hT).1 hv).1
  | tupleNil => intro vars v hv; exact hv
  | tupleCons _ _ ih ihr =>
    intro vars v hv
    obtain ⟨_, _, rfl, h1, h2⟩ := (open_tuple_cons hT).1 hv
    exact (open_tuple_cons hT).2 ⟨_, _, rfl, ih vars _ h1, ihr vars _ h2⟩
  | bag _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (open_bag_type hT).1 hv
    refine (open_bag_type hT).2 ⟨b, xs, rfl, ?_, fun x n hm => ⟨(h2 x n hm).1, ih vars x (h2 x n hm).2⟩, h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | set _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (open_set hT).1 hv
    refine (open_set hT).2 ⟨b, xs, rfl, ?_, fun x hm => ih vars x (h2 x hm), h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | map _ _ ih ih' =>
    intro vars v hv
    obtain ⟨kt, vt, xs, d, rfl, h1, h1', hd, h2, h3⟩ := (open_map hT).1 hv
    refine (open_map hT).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, ih' vars d hd,
      fun k w hm => ⟨ih vars k (h2 k w hm).1, ih' vars w (h2 k w hm).2⟩, h3⟩
    all_goals simp only [env_types, r0] at h1 h1' ⊢
    · rw [h1, erase_erase]
    · rw [h1', erase_erase]
  | sigmaLast _ ih =>
    intro vars v hv
    replace hv := open_type hT hv
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at hv
    rename_i vs
    replace hv := open_sigma hT hv
    rcases vs with _ | ⟨u, _ | ⟨w, vs⟩⟩ <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at hv
    simp only [erase, erase_params, append_types]
    refine (open_tuple_cons hT).2 ⟨_, _, rfl, ih vars u hv, open_of_rhs hT ?_⟩
    simp only [Oracle.rhsWith]
    exact open_of_rhs hT (by simp only [Oracle.rhsWith])
  | @sigmaCons x t u ps _ _ ih ihr =>
    intro vars v hv
    replace hv := open_type hT hv
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at hv
    rename_i vs
    replace hv := open_sigma hT hv
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at hv
    next w ws =>
    have h2 := envs (erase_erase _) _ vars _
      (ihr _ (.TupleV ws) (open_of_rhs hT (by simp only [Oracle.rhsWith]; exact hv.2)))
    simp only [erase, erase_params, append_types] at h2 ⊢
    exact (open_tuple_cons hT).2 ⟨_, _, rfl, ih vars w hv.1, h2⟩
  | @sort s ts hs _ ih =>
    intro vars v hv
    simp only [erase]
    refine (open_adt_step hO hT (hS.mono hO) (n := sizeOf v) (fun h hE => open_mono hO hT (hS.mono hO) _ h hE) hs
      (e1 := []) (e2 := []) (ts1 := ts) (ts2 := erase_all ts) ?_).2 vars v (Nat.lt_succ_self _) hv
    clear hv hs
    induction ts with
    | nil => exact .nil
    | cons t ts ihs2 =>
      exact .cons ⟨by rw [r0, r0, erase_erase], fun vars v _ hv => ih t List.mem_cons_self vars v hv⟩
        (ihs2 (fun t h => ‹∀ t' ∈ _, NoFunTy ok t'› t (List.mem_cons_of_mem _ h)) fun t h => ih t (List.mem_cons_of_mem _ h))

/-- Open typings of arguments are ones at erased types that satisfy one each of `open_erase` and `open_noFun`. -/
theorem open_wider (hO : O.Sound) (hTW : O.TypingWF Q) {ok : Id → Bool} (hS : ErasedSorts O Q ok) :
    ∀ {As : List Ty}, (∀ A ∈ As, domOk (totalFns Q) A ∨ NoFunTy ok A) → ∀ {E E' : List Binding} {vs : List Value},
      openAns O (.have_types Q (.Env [] E) vs As) = true →
        openAns O (.have_types Q (.Env [] E') vs (erase_all As)) = true
  | [], _, E, E', vs, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [erase_all, Oracle.rhsWith] at h ⊢; exact h
  | A :: As, hA, E, E', vs, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [erase_all, Oracle.rhsWith, Bool.and_eq_true] at h ⊢
      exact ⟨(hA A (.head _)).elim (fun hA => open_erase hO hTW A hA h.1)
          fun hA => open_noFun hO hTW hS hA _ _ _ h.1,
        open_wider hO hTW hS (fun A h => hA A (.tail _ h)) h.2⟩

/-- **Contracts on the parameters of a function type ask nothing** of the function values of the type without
them, where the arguments of the parameters are ones of the erased types. -/
theorem fn_typed_of_wider (hO : O.Sound) (hTW : O.TypingWF Q) {ok : Id → Bool} (hS : ErasedSorts O Q ok)
    {As : List Ty} {U : Ty} (hA : ∀ A ∈ As, domOk (totalFns Q) A ∨ NoFunTy ok A) (hU : FreeTy (totalFns Q) U)
    {E : List Binding} {v : Value} (hv : O.has_type Q (.Env [] E) v (erase (.FunctionType As U)) = true) :
    O.has_type Q (.Env [] E) v (.FunctionType As U) = true := by
  simp only [erase] at hv
  obtain ⟨_, _, _, _, -, hf, ht, -⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
  exact fn_intro hO hTW (admittedFn_of_typed hO hTW hv)
    (fun qa hqa vs n r ho ha => fn_result hTW hqa hf ha ho)
    (fun qa hqa vs n r ho ha => typed_of_free hO hTW U hU
      (fn_result hTW hqa hf ha (open_wider hO hTW hS hA ho)))
    fun hP qa hqa vs ho => fn_terminates_open hTW hqa hP ht (open_wider hO hTW hS hA ho)

end Inox.Joined
