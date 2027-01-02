/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Table
public import Inox.Steps.DropPart
public import Inox.Steps.PrenexPart
public import Inox.Steps.LiftAssumptions
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Program-aware type inhabitation and quantifier simplification checks

`Steps.Drop.inhabTy` runs without program constructors or sorts, so it cannot verify that an
`ADTType` has a value. This module provides a fuel-bounded, program-aware inhabitedness checker
`inhabTyP cs ss tvs n T` (and `inhabP cs ss tvs n ps`) that accepts every type accepted by
`Drop.inhabTy`, the type parameters `tvs`, which are taken to have values, plus any `ADTType s
args` whose sort has no invariant (`inv = none`) and has at least one constructor in `cs` whose
fields are recursively inhabited at depth `n` (including recursive ADTs, polymorphic ADTs, ADTs
with custom equality, and ADTs containing `FunctionType`, `PiType`, `SigmaType`, `MapType`,
`SetType`, `BagType`, `PropType`, and `trivTrue`-refined fields). The fields are checked with the
type parameters of the sort whose arguments have values (`okParams`), so that `Box[Int]` has a
value where `box(val: A)` is a constructor of `Box[A]`. Its soundness (`inhabTyP_det_at`) holds
in the type environments where the type parameters `tvs` have values (`TvsOk`), which every one
does for `tvs = []` (`inhabTyP_det`).

It also provides:
- Admissibility-conditional constant-closure witnesses (`fn_inhabP_det_of_admits`,
  `pi_inhabP_det_of_admits`) for `FunctionType`/`PiType` returning **any** `inhabTyP` type when
  `O.admits` holds.
- Program-aware step checkers (`dropCheckP`, `dropSomeP`, `prenexAndP`, `prenexBareAndP`,
  `truthCheckP`) with full soundness and converse acceptance theorems, leaving `Steps.truthCheck`
  and `Simplified.Fact` completely backward-compatible.
-/

namespace Inox.Steps.InhabProg

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.DropPart
open Inox.Merged Inox.Steps.Quant Inox.Steps.Prenex Inox.Steps.RenameLam

variable {Gs : Graph}

/-! ## Program-aware inhabitedness predicates -/

/-- The type parameters among `ids` that `ts` binds to types that `f` accepts, as `bind_types ids
ts` binds them: a parameter is bound by its first occurrence in `ids`. -/
def okParams (f : Ty → Bool) : List Id → List Ty → List Id
  | x :: xs, t :: ts => if f t then x :: okParams f xs ts else (okParams f xs ts).filter (· != x)
  | _, _ => []

theorem okParams_lookup {f : Ty → Bool} {env : List TypeBinding} :
    ∀ {ids : List Id} {ts : List Ty} {x : Id}, x ∈ okParams f ids ts →
      ∃ y t, lookup_type (bind_types ids ts env) x = some (.TypeBinding y t env) ∧ f t = true
  | [], _, _, h | _ :: _, [], _, h => by simp [okParams] at h
  | y :: ids, t :: ts, x, h => by
    simp only [okParams] at h
    simp only [bind_types, lookup_type]
    split at h
    · next hf =>
      by_cases hx : x = y
      · subst hx; exact ⟨x, t, by simp, hf⟩
      · rw [dite_eq_right hx]
        exact okParams_lookup ((List.mem_cons.mp h).resolve_left hx)
    · obtain ⟨h, hx⟩ := List.mem_filter.mp h
      have hx : ¬x = y := by simpa using hx
      rw [dite_eq_right hx]; exact okParams_lookup h

theorem okParams_mono {f g : Ty → Bool} (hfg : ∀ t, f t = true → g t = true) :
    ∀ {ids : List Id} {ts : List Ty} {x : Id}, x ∈ okParams f ids ts → x ∈ okParams g ids ts
  | [], _, _, h | _ :: _, [], _, h => by simp [okParams] at h
  | y :: ids, t :: ts, x, h => by
    simp only [okParams] at h ⊢
    by_cases hf : f t = true
    · rw [ite_eq_left hf] at h; rw [ite_eq_left (hfg t hf)]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (okParams_mono hfg h)
    · rw [ite_eq_right hf] at h
      obtain ⟨h, hx⟩ := List.mem_filter.mp h
      split
      · exact List.mem_cons_of_mem _ (okParams_mono hfg h)
      · exact List.mem_filter.mpr ⟨okParams_mono hfg h, hx⟩

mutual
/-- Fuel-bounded program-aware inhabitedness check for a single type, extending `Drop.inhabTy`
with `ADTType s args` whose sort in `ss` has no invariant and has a constructor in `cs` whose
fields are recursively inhabited, where the type parameters `tvs` are taken to have values: in
the fields of a sort, those of its parameters whose arguments have values (`okParams`). -/
def inhabTyP (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T =>
    match T with
    | .PropType | .UnitType | .CharType | .RealType | .StringType | .RoundingModeType
    | .BVType _ _ | .FPType _ _ | .SetType _ | .BagType _ => true
    | .RefinementType _ u p => if trivTrue p then inhabTyP cs ss tvs n u else false
    | .FunctionType _ u => (Drop.inertWit u).isSome
    | .PiType _ u => (Drop.inertWit u).isSome
    | .MapType _ w => inhabTyP cs ss tvs n w
    | .TupleType ts => inhabTysP cs ss tvs n ts
    | .SigmaType ps tb => inhabP cs ss tvs n ps && inhabTyP cs ss tvs n tb
    | .TypeParameter x => tvs.contains x || (witness (.TypeParameter x)).isSome
    | .ADTType s args =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tps none _) =>
        cs.any fun
          | .Constructor c s' _ =>
            s' == s &&
              match lookup_ctor cs c with
              | .Ok (.Constructor _ s2 fs) =>
                s2 == s && inhabP cs ss (okParams (fun t => inhabTyP cs ss tvs n t) tps args) n fs
              | _ => false
      | _ => false
    | T => (witness T).isSome
termination_by n T => (n, sizeOf T)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-- Fuel-bounded program-aware inhabitedness check for a list of types. -/
def inhabTysP (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) : Nat → List Ty → Bool
  | _, [] => true
  | n, t :: ts => inhabTyP cs ss tvs n t && inhabTysP cs ss tvs n ts
termination_by n ts => (n, sizeOf ts)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))

/-- Fuel-bounded program-aware inhabitedness check for a list of parameters. -/
def inhabP (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) : Nat → List Param → Bool
  | _, [] => true
  | n, .Param _ T :: ps => inhabTyP cs ss tvs n T && inhabP cs ss tvs n ps
termination_by n ps => (n, sizeOf ps)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))
end

/-! ## Fuel monotonicity and embedding of `Drop.inhabTy` -/

mutual
/-- `inhabTyP` accepts more types with more fuel and more type parameters that have values. -/
theorem inhabTyP_mono {cs : List Constructor} {ss : List ADTSort} :
    ∀ (tvs tvs' : List Id) (n m : Nat) (T : Ty), n ≤ m → (∀ x ∈ tvs, x ∈ tvs') →
      inhabTyP cs ss tvs n T = true → inhabTyP cs ss tvs' m T = true
  | _, _, 0, _, _, _, _, h => by simp [inhabTyP] at h
  | _, _, _ + 1, 0, _, hnm, _, _ => by omega
  | _, _, _ + 1, _ + 1, .PropType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .UnitType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .CharType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .RealType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .StringType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .RoundingModeType, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .BVType _ _, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .FPType _ _, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .SetType _, _, _, _ => by simp [inhabTyP]
  | _, _, _ + 1, _ + 1, .BagType _, _, _, _ => by simp [inhabTyP]
  | tvs, tvs', n + 1, m + 1, .RefinementType _ u p, hnm, hs, h => by
    have hlt : n ≤ m := Nat.le_of_succ_le_succ hnm
    simp only [inhabTyP] at h ⊢
    split at h
    · next hp => rw [ite_eq_left hp]; exact inhabTyP_mono tvs tvs' n m u hlt hs h
    · cases h
  | _, _, _ + 1, _ + 1, .FunctionType _ _, _, _, h => by simp only [inhabTyP] at h ⊢; exact h
  | _, _, _ + 1, _ + 1, .PiType _ _, _, _, h => by simp only [inhabTyP] at h ⊢; exact h
  | _, _, _ + 1, _ + 1, .IntegerType, _, _, h => by simp only [inhabTyP] at h ⊢; exact h
  | _, _, _ + 1, _ + 1, .BooleanType, _, _, h => by simp only [inhabTyP] at h ⊢; exact h
  | _, _, _ + 1, _ + 1, .TypeParameter x, _, hs, h => by
    simp only [inhabTyP, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
    exact h.imp (hs x) id
  | tvs, tvs', n + 1, m + 1, .MapType _ w, hnm, hs, h => by
    have hlt : n ≤ m := Nat.le_of_succ_le_succ hnm
    simp only [inhabTyP] at h ⊢
    exact inhabTyP_mono tvs tvs' n m w hlt hs h
  | tvs, tvs', n + 1, m + 1, .TupleType ts, hnm, hs, h => by
    have hlt : n ≤ m := Nat.le_of_succ_le_succ hnm
    simp only [inhabTyP] at h ⊢
    exact inhabTysP_mono tvs tvs' n m ts hlt hs h
  | tvs, tvs', n + 1, m + 1, .SigmaType ps tb, hnm, hs, h => by
    have hlt : n ≤ m := Nat.le_of_succ_le_succ hnm
    simp only [inhabTyP, Bool.and_eq_true] at h ⊢
    exact ⟨inhabP_mono tvs tvs' n m ps hlt hs h.1, inhabTyP_mono tvs tvs' n m tb hlt hs h.2⟩
  | tvs, tvs', n + 1, m + 1, .ADTType s args, hnm, hs, h => by
    have hlt : n ≤ m := Nat.le_of_succ_le_succ hnm
    simp only [inhabTyP] at h ⊢
    cases hsrt : lookup_sort ss s with
    | Stuck | OutOfFuel => simp [hsrt] at h
    | Ok srt =>
      rcases srt with ⟨_, tps, inv, _⟩
      cases inv with
      | some _ => simp [hsrt] at h
      | none =>
        simp only [hsrt, List.any_eq_true] at h ⊢
        obtain ⟨ctor, hmem, hc⟩ := h
        refine ⟨ctor, hmem, ?_⟩
        rcases ctor with ⟨c, s', _⟩
        dsimp only at hc ⊢
        cases hl : lookup_ctor cs c with
        | Stuck | OutOfFuel => simp [hl] at hc
        | Ok k =>
          rcases k with ⟨_, s2, fs⟩
          simp only [hl, Bool.and_eq_true] at hc ⊢
          refine ⟨hc.1, hc.2.1, inhabP_mono _ _ n m fs hlt ?_ hc.2.2⟩
          exact fun x hx => okParams_mono
            (fun t ht => inhabTyP_mono tvs tvs' n m t hlt hs ht) hx
termination_by _ _ n _ T _ _ _ => (n, sizeOf T)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem inhabTysP_mono {cs : List Constructor} {ss : List ADTSort} :
    ∀ (tvs tvs' : List Id) (n m : Nat) (ts : List Ty), n ≤ m → (∀ x ∈ tvs, x ∈ tvs') →
      inhabTysP cs ss tvs n ts = true → inhabTysP cs ss tvs' m ts = true
  | _, _, _, _, [], _, _, _ => by simp [inhabTysP]
  | tvs, tvs', n, m, t :: ts, hnm, hs, h => by
    simp only [inhabTysP, Bool.and_eq_true] at h ⊢
    exact ⟨inhabTyP_mono tvs tvs' n m t hnm hs h.1, inhabTysP_mono tvs tvs' n m ts hnm hs h.2⟩
termination_by _ _ n _ ts _ _ _ => (n, sizeOf ts)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))

theorem inhabP_mono {cs : List Constructor} {ss : List ADTSort} :
    ∀ (tvs tvs' : List Id) (n m : Nat) (ps : List Param), n ≤ m → (∀ x ∈ tvs, x ∈ tvs') →
      inhabP cs ss tvs n ps = true → inhabP cs ss tvs' m ps = true
  | _, _, _, _, [], _, _, _ => by simp [inhabP]
  | tvs, tvs', n, m, .Param _ T :: ps, hnm, hs, h => by
    simp only [inhabP, Bool.and_eq_true] at h ⊢
    exact ⟨inhabTyP_mono tvs tvs' n m T hnm hs h.1, inhabP_mono tvs tvs' n m ps hnm hs h.2⟩
termination_by _ _ n _ ps _ _ _ => (n, sizeOf ps)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))
end

mutual
theorem inhabTyP_of_inhabTy (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) :
    ∀ (T : Ty), inhabTy T = true → ∃ n, inhabTyP cs ss tvs n T = true
  | .PropType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ | .SetType _, _ | .BagType _, _ =>
    ⟨1, by simp [inhabTyP]⟩
  | .RefinementType _ u p, h => by
    simp only [inhabTy] at h
    split at h
    · next hp =>
      obtain ⟨n, hn⟩ := inhabTyP_of_inhabTy cs ss tvs u h
      exact ⟨n + 1, by simp [inhabTyP, hp, hn]⟩
    · cases h
  | .FunctionType _ _, h | .PiType _ _, h | .IntegerType, h | .BooleanType, h =>
    ⟨1, by simpa [inhabTyP, inhabTy] using h⟩
  | .TypeParameter _, h =>
    ⟨1, by
      simp only [inhabTyP, Bool.or_eq_true, List.contains_iff_mem]
      exact .inr (by simpa [inhabTy] using h)⟩
  | .MapType _ w, h => by
    simp only [inhabTy] at h
    obtain ⟨n, hn⟩ := inhabTyP_of_inhabTy cs ss tvs w h
    exact ⟨n + 1, by simp [inhabTyP, hn]⟩
  | .TupleType ts, h => by
    simp only [inhabTy] at h
    obtain ⟨n, hn⟩ := inhabTysP_of_inhabTys cs ss tvs ts h
    exact ⟨n + 1, by simp [inhabTyP, hn]⟩
  | .SigmaType ps tb, h => by
    simp only [inhabTy, Bool.and_eq_true] at h
    obtain ⟨n1, hn1⟩ := inhabP_of_inhab cs ss tvs ps h.1
    obtain ⟨n2, hn2⟩ := inhabTyP_of_inhabTy cs ss tvs tb h.2
    exact ⟨max n1 n2 + 1, by
      simp [inhabTyP, inhabP_mono tvs tvs n1 (max n1 n2) ps (Nat.le_max_left _ _) (fun _ h => h) hn1,
        inhabTyP_mono tvs tvs n2 (max n1 n2) tb (Nat.le_max_right _ _) (fun _ h => h) hn2]⟩
  | .ADTType _ _, h => by simp [inhabTy, witness, baseWitness] at h
termination_by T _ => sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem inhabTysP_of_inhabTys (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) :
    ∀ (ts : List Ty), inhabTys ts = true → ∃ n, inhabTysP cs ss tvs n ts = true
  | [], _ => ⟨0, by simp [inhabTysP]⟩
  | t :: ts, h => by
    simp only [inhabTys, Bool.and_eq_true] at h
    obtain ⟨n1, hn1⟩ := inhabTyP_of_inhabTy cs ss tvs t h.1
    obtain ⟨n2, hn2⟩ := inhabTysP_of_inhabTys cs ss tvs ts h.2
    exact ⟨max n1 n2, by
      simp [inhabTysP, inhabTyP_mono tvs tvs n1 (max n1 n2) t (Nat.le_max_left _ _) (fun _ h => h) hn1,
        inhabTysP_mono tvs tvs n2 (max n1 n2) ts (Nat.le_max_right _ _) (fun _ h => h) hn2]⟩
termination_by ts _ => sizeOf ts
decreasing_by
  all_goals first | (simp_wf; done) | (simp_wf; omega)

theorem inhabP_of_inhab (cs : List Constructor) (ss : List ADTSort) (tvs : List Id) :
    ∀ (ps : List Param), inhab ps = true → ∃ n, inhabP cs ss tvs n ps = true
  | [], _ => ⟨0, by simp [inhabP]⟩
  | .Param _ T :: ps, h => by
    simp only [inhab, Bool.and_eq_true] at h
    obtain ⟨n1, hn1⟩ := inhabTyP_of_inhabTy cs ss tvs T h.1
    obtain ⟨n2, hn2⟩ := inhabP_of_inhab cs ss tvs ps h.2
    exact ⟨max n1 n2, by
      simp [inhabP, inhabTyP_mono tvs tvs n1 (max n1 n2) T (Nat.le_max_left _ _) (fun _ h => h) hn1,
        inhabP_mono tvs tvs n2 (max n1 n2) ps (Nat.le_max_right _ _) (fun _ h => h) hn2]⟩
termination_by ps _ => sizeOf ps
decreasing_by
  all_goals first | (simp_wf; done) | (simp_wf; omega)
end

/-- Direct converse rule for `ADTType s args`: any sort without invariant that has a constructor
in `cs` (first matching entry via `lookup_ctor`) with `inhabP`-inhabited fields is inhabited at
depth `n + 1`. -/
theorem inhabTyP_adt_of_ctor {cs : List Constructor} {ss : List ADTSort} {tvs : List Id} {n : Nat}
    {s : Id} {args : List Ty} {tparams : List Id} {eq : Option Id}
    {c : Id} {fields : List Param}
    (hs : lookup_sort ss s = .Ok (.Sort s tparams none eq))
    (hc : Constructor.Constructor c s fields ∈ cs)
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hf : inhabP cs ss (okParams (fun t => inhabTyP cs ss tvs n t) tparams args) n fields = true) :
    inhabTyP cs ss tvs (n + 1) (.ADTType s args) = true := by
  simp only [inhabTyP, hs, List.any_eq_true]
  exact ⟨.Constructor c s fields, hc, by simp [hl, hf]⟩

/-! ## Soundness of `inhabTyP` and `inhabP` -/

/-- The type parameters `tvs` have values in the type environment `tys`: each is bound to a type
that has a value in the environment of its binding. -/
def TvsOk (O : Oracle) (P : Program) (tys : List TypeBinding) (tvs : List Id) : Prop :=
  ∀ x ∈ tvs, ∃ y u uenv v, lookup_type tys x = some (.TypeBinding y u uenv) ∧
    O.Det (.has_type P (.Env uenv []) v u) true

theorem TvsOk.nil {O : Oracle} {P : Program} {tys : List TypeBinding} : TvsOk O P tys [] :=
  fun _ h => nomatch h

section
variable {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}

mutual
theorem inhabTyP_det_at (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) :
    ∀ (tvs : List Id) (n : Nat) (T : Ty), inhabTyP cs ss tvs n T = true →
      ∀ env, TvsOk O P (env_types env) tvs → ∃ v, O.Det (.has_type P env v T) true
  | _, 0, _, h, _, _ => by simp [inhabTyP] at h
  | _, _ + 1, .PropType, _, _, _ => ⟨.BoolV true, Oracle.Det.leaf fun _ _ => rfl⟩
  | _, _ + 1, .UnitType, _, _, _ => ⟨.UnitV, Oracle.Det.leaf fun _ _ => rfl⟩
  | _, _ + 1, .CharType, _, _, _ =>
    ⟨.CharV 0, Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]⟩
  | _, _ + 1, .RealType, _, env, _ => ⟨.RealV 0 1, real_typed hO env⟩
  | _, _ + 1, .StringType, _, _, _ => ⟨.StringV [], Oracle.Det.leaf fun _ _ => rfl⟩
  | _, _ + 1, .RoundingModeType, _, _, _ => ⟨.RoundingModeV .RNE, Oracle.Det.leaf fun _ _ => rfl⟩
  | _, _ + 1, .BVType s w, _, env, _ => ⟨.BVV s w 0, bv_typed hO s w env⟩
  | _, _ + 1, .FPType e s, _, env, _ => ⟨.FPV e s 0, fp_typed hO e s env⟩
  | _, _ + 1, .SetType u, _, env, _ => ⟨_, set_typed hO u env⟩
  | _, _ + 1, .BagType u, _, env, _ => ⟨_, bag_typed hO u env⟩
  | tvs, n + 1, .RefinementType _ u p, h, env, htv => by
    simp only [inhabTyP] at h
    split at h
    · next hp =>
      obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n u h env htv
      exact ⟨v, Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ (holds_trivTrue_det hO _ hp),
          Bool.and_self]⟩
    · cases h
  | _, _ + 1, .FunctionType Ts U, h, env, _ => by
    simp only [inhabTyP, Option.isSome_iff_exists] at h
    obtain ⟨wu, hu⟩ := h
    exact Drop.fn_inertWit_det hO Ts hu env
  | _, _ + 1, .PiType ps U, h, env, _ => by
    simp only [inhabTyP, Option.isSome_iff_exists] at h
    obtain ⟨wu, hu⟩ := h
    exact Drop.pi_inertWit_det hO ps hu env
  | tvs, n + 1, .MapType u w, h, env, htv => by
    simp only [inhabTyP] at h
    obtain ⟨d, hd⟩ := inhabTyP_det_at hO hcs hss tvs n w h env htv
    exact ⟨_, map_typed hO u w d env hd⟩
  | tvs, n + 1, .TupleType ts, h, env, htv => by
    simp only [inhabTyP] at h
    obtain ⟨vs, hvs⟩ := inhabTysP_det_at hO hcs hss tvs n ts h env htv
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | tvs, n + 1, .SigmaType ps tb, h, env, htv => by
    simp only [inhabTyP, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := inhabSigmaP_det_at hO hcs hss tvs n ps tb h.1 h.2 env htv
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | tvs, n + 1, .ADTType s args, h, env, htv => by
    simp only [inhabTyP] at h
    cases hs : lookup_sort ss s with
    | Stuck | OutOfFuel => simp [hs] at h
    | Ok srt =>
      rcases srt with ⟨_, tparams, inv, _⟩
      cases inv with
      | some _ => simp [hs] at h
      | none =>
        simp only [hs, List.any_eq_true] at h
        obtain ⟨ctor, -, hctor⟩ := h
        rcases ctor with ⟨c, _, _⟩
        dsimp only at hctor
        cases hl : lookup_ctor cs c with
        | Stuck | OutOfFuel => simp [hl] at hctor
        | Ok k =>
          rcases k with ⟨_, s2, fields⟩
          simp only [hl, Bool.and_eq_true, beq_iff_eq] at hctor
          obtain ⟨_, rfl, hf⟩ := hctor
          have htv' : TvsOk O P (env_types (.Env (bind_types tparams args (env_types env)) []))
              (okParams (fun t => inhabTyP cs ss tvs n t) tparams args) := by
            intro x hx
            obtain ⟨y, t, hlk, ht⟩ := okParams_lookup (env := env_types env) hx
            obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n t ht (.Env (env_types env) []) htv
            exact ⟨y, t, env_types env, v, hlk, hv⟩
          obtain ⟨vs, hvs⟩ := inhabP_vals_det_at hO hcs hss _ n fields hf
            (.Env (bind_types tparams args (env_types env)) []) htv'
          refine ⟨.ADTV c (erase_all (O.resolve_all (env_types env) args)) vs, ?_⟩
          rcases P with ⟨fs, cs', ss', is, eqm, ft⟩
          cases hcs; cases hss
          dsimp only [ctorsOf, sortsOf] at hl hs
          apply Oracle.Det.step; intro qa hqa
          simp only [Oracle.rhsWith, hl, hs, hqa _ _ hvs, decide_true, Bool.and_self]
  | tvs, _ + 1, .TypeParameter x, h, env, htv => by
    simp only [inhabTyP, Bool.or_eq_true, List.contains_iff_mem] at h
    rcases h with hx | h
    · obtain ⟨y, u, uenv, v, hlk, hv⟩ := htv x hx
      refine ⟨v, Oracle.Det.step fun qa hqa => ?_⟩
      rw [Oracle.rhsWith_tparam qa hlk]
      exact hv.rhs hqa
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv⟩ := witness_typed (P := P) hO hw (env_types env)
      exact ⟨v, hv env rfl⟩
  | _, _ + 1, .IntegerType, h, env, _ | _, _ + 1, .BooleanType, h, env, _ => by
    simp only [inhabTyP] at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, hv⟩ := witness_typed (P := P) hO hw (env_types env)
    exact ⟨v, hv env rfl⟩
termination_by _ n T _ _ _ => (n, sizeOf T)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem inhabTysP_det_at (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) :
    ∀ (tvs : List Id) (n : Nat) (ts : List Ty), inhabTysP cs ss tvs n ts = true →
      ∀ env, TvsOk O P (env_types env) tvs → ∃ vs, O.Det (.have_types P env vs ts) true
  | _, _, [], _, _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | tvs, n, t :: ts, h, env, htv => by
    simp only [inhabTysP, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n t h.1 env htv
    obtain ⟨vs, hvs⟩ := inhabTysP_det_at hO hcs hss tvs n ts h.2 env htv
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by _ n ts _ _ _ => (n, sizeOf ts)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))

theorem inhabSigmaP_det_at (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) :
    ∀ (tvs : List Id) (n : Nat) (ps : List Param) (tb : Ty), inhabP cs ss tvs n ps = true →
      inhabTyP cs ss tvs n tb = true → ∀ env, TvsOk O P (env_types env) tvs →
        ∃ vs, O.Det (.sigma_has_type P env vs ps tb) true
  | tvs, n, [], tb, _, hto, env, htv => by
    obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n tb hto env htv
    exact ⟨[v], Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hv]⟩
  | tvs, n, .Param x T :: ps, tb, hps, hto, env, htv => by
    simp only [inhabP, Bool.and_eq_true] at hps
    obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n T hps.1 env htv
    obtain ⟨vs, hvs⟩ := inhabSigmaP_det_at hO hcs hss tvs n ps tb hps.2 hto (env_bind env x v)
      (by cases env; exact htv)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by _ n ps tb _ _ _ _ => (n, sizeOf ps + sizeOf tb)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))

theorem inhabP_vals_det_at (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) :
    ∀ (tvs : List Id) (n : Nat) (ps : List Param), inhabP cs ss tvs n ps = true →
      ∀ env, TvsOk O P (env_types env) tvs → ∃ vs, O.Det (.params_have_types P env vs ps) true
  | _, _, [], _, _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | tvs, n, .Param x T :: ps, h, env, htv => by
    simp only [inhabP, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTyP_det_at hO hcs hss tvs n T h.1 env htv
    obtain ⟨vs, hvs⟩ := inhabP_vals_det_at hO hcs hss tvs n ps h.2 (env_bind env x v)
      (by cases env; exact htv)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by _ n ps _ _ _ => (n, sizeOf ps)
decreasing_by
  all_goals exact Prod.Lex.right _ (by first | (simp; done) | (simp; omega))
end

/-- `inhabTyP_det_at` where no type parameter is taken to have a value. -/
theorem inhabTyP_det (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (n : Nat) (T : Ty) (h : inhabTyP cs ss [] n T = true) (env : Env) :
    ∃ v, O.Det (.has_type P env v T) true :=
  inhabTyP_det_at hO hcs hss [] n T h env TvsOk.nil

theorem inhabP_vals (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (n : Nat) (ps : List Param) (h : inhabP cs ss [] n ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhabP_vals_det_at (P := P) hO hcs hss [] n ps h env TvsOk.nil
  ⟨vs, hO.det hvs⟩

/-! ## Constant-closure witnesses for arbitrary `inhabTyP` return types under `admitted` -/

def constVar : Id := "$c"

private theorem lookup_append_const {v : Value} : ∀ (ids : List Id) (vs : List Value)
    (bs : List Binding), mem_id constVar ids = false → bind_all ids vs = .Ok bs →
      lookup_var (append_env bs [.Binding constVar v]) constVar = .Ok v
  | [], [], bs, _, h => by
    simp only [bind_all, Result.Ok.injEq] at h; subst h; simp [append_env, lookup_var]
  | [], _ :: _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, h => by simp [bind_all] at h
  | y :: ids, w :: vs, bs, hx, h => by
    simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      simp only [Result.Ok.injEq] at h; subst h
      simp only [append_env, lookup_var]
      rw [dite_eq_right hx.1]
      exact lookup_append_const ids vs bs' hx.2 hbs
    · cases h
    · cases h

private theorem witParams_fresh : ∀ Ts : List Ty, mem_id constVar (param_ids (witParams Ts)) = false
  | [] => rfl
  | _ :: Ts => by
    simp only [witParams, param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by simp [constVar], witParams_fresh Ts⟩

private theorem resolve_all_length (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length
  | [] => by rw [hO.resolve_all]
  | _ :: ts => by rw [hO.resolve_all]; simp [resolve_all_length hO tys ts]

private theorem erase_all_length : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, erase_all_length ts]

open Classical in
/-- For **any** inhabited return type `U` (`inhabTyP cs ss [] n U = true`), if the constant closure
returning a witness `r` of type `U` is admitted and congruent (and `r` has type `erase (O.resolve
(env_types env) U)` in the erased environment), then `FunctionType Ts U` is inhabited. -/
theorem fn_inhabP_det_of_admits (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (Ts : List Ty) {n : Nat} {U : Ty} (hu : inhabTyP cs ss [] n U = true) (env : Env)
    (hadm_wit : ∀ (r : Value), O.Det (.has_type P env r U) true →
      let Ts' := erase_all (O.resolve_all (env_types env) Ts)
      let f := Value.ClosureV (witParams Ts') (.Variable constVar) (.Env [] [.Binding constVar r])
      O.Det (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true ∧
      O.Det (.congruent P f) true ∧
      admitted O P (O.resolve (env_types env) (.FunctionType Ts U)) f = true) :
    ∃ v, O.Det (.has_type P env v (.FunctionType Ts U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', hrt⟩ := inhabTyP_det (P := P) hO hcs hss n U hu (.Env tys vars)
  obtain ⟨hrte, hcg, hadm⟩ := hadm_wit r' hrt
  dsimp only [env_types, env_vars] at hrte hcg hadm
  let Ts' := erase_all (O.resolve_all tys Ts)
  let f := Value.ClosureV (witParams Ts') (.Variable constVar) (.Env [] [.Binding constVar r'])
  have hlen : Ts'.length = Ts.length := by
    simp only [Ts', erase_all_length, resolve_all_length hO tys Ts]
  refine ⟨f, ?_⟩
  have happly : ∀ qa vs fuel' r,
      apply_with O qa P true fuel' f vs = .Ok r → r = r' := by
    intro qa vs fuel' r ha
    simp only [apply_with, f] at ha
    split at ha
    · cases ha
    · split at ha
      · next bs hbs =>
        have hl := lookup_append_const (v := r') (param_ids (witParams Ts')) vs bs (witParams_fresh Ts') hbs
        simp only [eval_with, env_vars, hl, Result.Ok.injEq] at ha
        exact ha.symm
      · cases ha
      · cases ha
  have hft : O.Det (.function_terminates P (.Env tys vars) f Ts) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    split
    · rfl
    · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      by_cases hl : vs.length = Ts.length
      · right
        obtain ⟨bs, hbs⟩ := bind_of_length (param_ids (witParams Ts')) vs
          (by rw [param_ids_length, witParams_length, hlen, hl])
        refine ⟨1, r', ?_⟩
        simp only [apply_with, f, show ¬(1 : Int) ≤ 0 by decide, ↓reduceDIte, hbs, eval_with,
          env_vars, lookup_append_const (v := r') (param_ids (witParams Ts')) vs bs (witParams_fresh Ts') hbs]
      · exact .inl (hqa _ _ (Inox.Typing.have_types_len_det vs Ts hl))
  have hfh : O.Det (.function_has_type P (.Env tys vars) f Ts U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs fuel' r => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases ha : apply_with O qa P true fuel' f vs = .Ok r
    · right
      have hr := happly qa vs fuel' r ha; subst hr
      exact ⟨.inr (hqa _ _ hrte), .inr (hqa _ _ hrt)⟩
    · left; exact ha
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_all (O.resolve_all tys Ts) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_all]
  simp only [Oracle.rhsWith, f, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hfh, hqa _ _ hft]
  have hc' : qa (.congruent P (.ClosureV (witParams Ts') (.Variable constVar)
      (.Env [] [.Binding constVar r']))) = true := hqa _ _ hcg
  have ha' : admitted O P (O.resolve tys (.FunctionType Ts U))
      (.ClosureV (witParams Ts') (.Variable constVar)
        (.Env [] [.Binding constVar r'])) = true := hadm
  rw [hc', ha']; rfl

open Classical in
/-- For **any** inhabited return type `U` (`inhabTyP cs ss [] n U = true`), if the constant closure
returning a witness `r` of type `U` is admitted and congruent (and `r` has type `U` under every
parameter binding `bs`), then `PiType ps U` is inhabited. -/
theorem pi_inhabP_det_of_admits (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (ps : List Param) {n : Nat} {U : Ty} (hu : inhabTyP cs ss [] n U = true) (env : Env)
    (hadm_wit : ∀ (r : Value), O.Det (.has_type P env r U) true →
      let Ts' := erase_params (O.resolve_params (env_types env) ps)
      let f := Value.ClosureV (witParams Ts') (.Variable constVar) (.Env [] [.Binding constVar r])
      O.Det (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true ∧
      (∀ bs : List Binding, O.Det (.has_type P (.Env (env_types env) (append_env bs (env_vars env))) r U) true) ∧
      O.Det (.congruent P f) true ∧
      admitted O P (O.resolve (env_types env) (.PiType ps U)) f = true) :
    ∃ v, O.Det (.has_type P env v (.PiType ps U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', hrt⟩ := inhabTyP_det (P := P) hO hcs hss n U hu (.Env tys vars)
  obtain ⟨hrte, hrtb, hcg, hadm⟩ := hadm_wit r' hrt
  dsimp only [env_types, env_vars] at hrte hrtb hcg hadm
  let Ts' := erase_params (O.resolve_params tys ps)
  let f := Value.ClosureV (witParams Ts') (.Variable constVar) (.Env [] [.Binding constVar r'])
  have hlen : Ts'.length = ps.length := by
    simp only [Ts', Drop.erase_params_length, Drop.resolve_params_length hO tys ps]
  refine ⟨f, ?_⟩
  have happly : ∀ qa vs fuel' r,
      apply_with O qa P true fuel' f vs = .Ok r → r = r' := by
    intro qa vs fuel' r ha
    simp only [apply_with, f] at ha
    split at ha
    · cases ha
    · split at ha
      · next bs hbs =>
        have hl := lookup_append_const (v := r') (param_ids (witParams Ts')) vs bs (witParams_fresh Ts') hbs
        simp only [eval_with, env_vars, hl, Result.Ok.injEq] at ha
        exact ha.symm
      · cases ha
      · cases ha
  have hpt : O.Det (.pi_terminates P (.Env tys vars) f ps) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    split
    · rfl
    · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      by_cases hl : vs.length = ps.length
      · right
        obtain ⟨bs, hbs⟩ := bind_of_length (param_ids (witParams Ts')) vs
          (by rw [param_ids_length, witParams_length, hlen, hl])
        refine ⟨1, r', ?_⟩
        simp only [apply_with, f, show ¬(1 : Int) ≤ 0 by decide, ↓reduceDIte, hbs, eval_with,
          env_vars, lookup_append_const (v := r') (param_ids (witParams Ts')) vs bs (witParams_fresh Ts') hbs]
      · exact .inl (hqa _ _ (Inox.Typing.params_have_types_len_det vs ps hl))
  have hph : O.Det (.pi_has_type P (.Env tys vars) f ps U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true fun vs fuel' r bs => ?_
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases ha : bind_all (param_ids ps) vs = .Ok bs ∧
        apply_with O qa P true fuel' f vs = .Ok r
    · right
      have hr := happly qa vs fuel' r ha.2; subst hr
      exact ⟨.inr (hqa _ _ hrte), .inr (hqa _ _ (hrtb bs))⟩
    · left
      by_cases hb : bind_all (param_ids ps) vs = .Ok bs
      · have hne : apply_with O qa P true fuel' f vs ≠ .Ok r := fun hf => ha ⟨hb, hf⟩
        simp [hb, hne]
      · simp [hb]
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_params (O.resolve_params tys ps) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_params]
  simp only [Oracle.rhsWith, f, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hph, hqa _ _ hpt]
  have hc' : qa (.congruent P (.ClosureV (witParams Ts') (.Variable constVar)
      (.Env [] [.Binding constVar r']))) = true := hqa _ _ hcg
  have ha' : admitted O P (O.resolve tys (.PiType ps U))
      (.ClosureV (witParams Ts') (.Variable constVar)
        (.Env [] [.Binding constVar r'])) = true := hadm
  rw [hc', ha']; rfl

/-! ## Program-aware Drop / DropPart / Prenex / TruthCheck -/

/-- Program-aware `drop-variables` / `unused`: drops all `inhabP` parameters when `b` avoids or
does not contain them free. -/
def dropCheckP (cs : List Constructor) (ss : List ADTSort) (n : Nat)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b => exprEq 1000 b t' && (avoids (param_ids ps) b || offX (param_ids ps) b) &&
    inhabP cs ss [] n ps
  | _ => false

theorem dropCheckP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) (hpf : partialFns P = false)
    {n : Nat} {Fs : List Fact} {t t' : Expr} (h : dropCheckP cs ss n Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropCheckP at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hb]
    rw [Inox.FMono.ftruth_forall] at ht
    have key : ∀ vs m, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps
        = true → ftinstance Gs O P m env ps vs b = ftruth Gs O P m env b := by
      intro vs m hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      cases env with
      | Env tys vars =>
      simp only [ftinstanceA, hbs]
      rcases Bool.or_eq_true_iff.mp hav with hav | hav
      · exact ftruth_avoids (fun x hx => lookup_append_out bs vars x
          (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) hav
      · exact ftruth_off hav bs vars (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx) m
    cases r with
    | false =>
      obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
      exact ⟨m, (key vs m hvs) ▸ hm⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 ht
      obtain ⟨vs, hvs⟩ := inhabP_vals hO hcs hss n ps hin (capture env (.Forall ps (.BooleanLiteral true)))
      obtain ⟨m, hm⟩ := hall vs fun _ => hvs
      exact ⟨m, (key vs m hvs) ▸ hm⟩
  · cases h

/-- Program-aware single-parameter drop using `inhabTyP`, allowing either `b` not to read `z` or
`z` to be shadowed by an earlier parameter in `pre`. -/
theorem drop1P_ext_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) (hTW : O.Answered)
    {n : Nat} {pre post : List Param} {z : Id} {U : Ty} {b : Expr}
    (hz : occurs_free_params z post = false) (hin : inhabTyP cs ss [] n U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true)
    {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hcase := Inox.FLocal.asmC_inv hO ht
  have hsqz : ∀ (V : List Binding) (w : Value) (us2 : List Value),
      QEquiv.SQ (.params_have_types P (.Env tys (.Binding z w :: V)) us2 post)
        (.params_have_types P (.Env tys V) us2 post) := fun V w us2 =>
    Inox.Local.sq_pht_agree fun y hy => by
      have hyz : y ≠ z := fun e => by subst e; rw [hz] at hy; cases hy
      simp [lookup_var, hyz]
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        simp only [append_env] at hi
        rw [ftruth_shadow_mid B1 _ w m hzm] at hi
        exact hi
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        rw [ftruth_avoids hag havb] at hi
        exact hi
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env] at hi
      rw [ftruth_off_mid hz0] at hi
      exact hi
  have hinstF : ∀ us1 w us2 m, us1.length = pre.length → us2.length = post.length →
      finstance Gs O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        finstance Gs O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b ∧
      ∃ bs, bind_all (param_ids (pre ++ post)) (us1 ++ us2) = .Ok bs := by
    intro us1 w us2 m hl1 hl2
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hzb : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hzb
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    refine ⟨?_, _, hs2⟩
    simp only [finstanceA, hs1, hs2]
    rw [append_env_append, append_env_append]
    rcases Bool.or_eq_true_iff.mp hav with hav1 | hav2
    · rcases Bool.or_eq_true_iff.mp hav1 with hsh | havb
      · have hzm : z ∈ Inox.Scoped.bkeys B1 := by
          rw [Inox.Scoped.bind_all_keys hB1]
          simpa [List.contains_eq_mem] using hsh
        exact feval_shadow_mid B1 _ w m hzm
      · have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
            lookup_var (append_env B1 (append_env B2 vars)) y := by
          intro y hy
          have hyz : y ≠ z := by simpa using hy
          exact lookup_append_skip y z w _ hyz B1
        exact feval_avoids hag _ havb
    · have hz0 : occurs_free z b = false := by simpa [offX] using hav2
      simp only [append_env]
      exact feval_off_mid hz0 _ _ _ _
  rcases hcase with ⟨rfl, us, -, hus, m, hm⟩ | ⟨rfl, hall⟩
  · rw [pht_capture hO hTW] at hus
    have hl := params_length hO hus
    simp only [List.length_append, List.length_cons] at hl
    rw [← List.take_append_drop pre.length us] at hus hm
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    cases hd : us.drop pre.length with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this; omega
    | cons w us2 =>
      rw [hd] at hus hm
      have hl2 : us2.length = post.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this; omega
      obtain ⟨h1, h2⟩ := pht_true_split hO hTW hl1 hus
      rw [pht_cons_true_iff hO hTW] at h2
      have hall := pht_true_mid hO hTW h1 ((answer_sq hTW (hsqz _ w us2)).symm.trans h2.2)
      rw [← pht_capture hO hTW] at hall
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨_, hTW.wf (q := .params_have_types _ _ _ _) hall,
        hall, m, hinst _ _ _ m false hl1 hl2 hm⟩
  · refine (Inox.FLocal.asmC_true_iff hO).2 fun us hus hns => ?_
    have hl := hTW.length_of_open hus
    have hus := (openVals_iff hTW).1 hus
    simp only [List.length_append] at hl
    rw [← List.take_append_drop pre.length us] at hus hns ⊢
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    have hl2 : (us.drop pre.length).length = post.length := by rw [List.length_drop]; omega
    obtain ⟨ws, hws⟩ := inhabP_vals (P := P) hO hcs hss n [.Param z U] (by simp [inhabP, hin])
      (.Env tys (bindSeq vars pre (us.take pre.length)))
    have hlw := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlw
    rw [pht_cons_true_iff hO hTW] at hws
    have hsrc : Open O P (.Env tys vars) (us.take pre.length ++ w :: us.drop pre.length)
        (pre ++ .Param z U :: post) := by
      intro hf
      rcases pht_false_split hTW hl1 hf with hf | hf
      · exact hus (pht_false_left hO hTW hl1 hf)
      · rcases (pht_cons_false_iff hTW).1 hf with hf | hf
        · exact Bool.noConfusion (hTW.detC_functional
            (hTW.true_detC (.has_type _ _ _ _) (by simp [Question.IsExt]) hws.1) hf)
        · exact hus (pht_false_mid hTW hl1 (hf.inv hTW.rhs_sq (hsqz _ w _)))
    obtain ⟨m, hm⟩ := hall _ ((openVals_iff hTW).2 hsrc)
      fun hp _ ⟨k, hk⟩ => hns hp (hinstF _ w _ k hl1 hl2).2 ⟨k, (hinstF _ w _ k hl1 hl2).1 ▸ hk⟩
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

/-- Program-aware subsequence drop (`DropPart.dropSubseq` generalized to `inhabTyP`). -/
def dropSubseqP (cs : List Constructor) (ss : List ADTSort) (n : Nat)
    (b : Expr) : List Param → List Param → List Param → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | pre, .Param z U :: ps, [] =>
    !occurs_free_params z ps && inhabTyP cs ss [] n U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
    dropSubseqP cs ss n b pre ps []
  | pre, .Param z U :: ps, .Param y V :: ps' =>
    (!occurs_free_params z ps && inhabTyP cs ss [] n U &&
      ((param_ids pre).contains z || avoids [z] b || offX [z] b) &&
      dropSubseqP cs ss n b pre ps (.Param y V :: ps')) ||
    (decide (z = y) && Inox.tyBeq U V && dropSubseqP cs ss n b (pre ++ [.Param z U]) ps ps')

theorem dropSubseqP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) (hTW : O.Answered)
    {n : Nat} {b : Expr} :
    ∀ (ps ps' pre : List Param), dropSubseqP cs ss n b pre ps ps' = true →
      ∀ (fuel : Int) (env : Env) (r : Bool),
        ftruth Gs O P fuel env (.Forall (pre ++ ps) b) = .Ok r →
        ∃ m, ftruth Gs O P m env (.Forall (pre ++ ps') b) = .Ok r
  | [], [], _, _, fuel, _, _, ht => ⟨fuel, ht⟩
  | [], _ :: _, _, h, _, _, _, _ => by simp [dropSubseqP] at h
  | .Param z U :: ps, [], pre, h, fuel, env, r, ht => by
    simp only [dropSubseqP, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ := h
    obtain ⟨m, hm⟩ := drop1P_ext_sound hO hcs hss hTW hz hin hav ht
    exact dropSubseqP_sound hO hcs hss hTW ps [] pre hrest m env r hm
  | .Param z U :: ps, .Param y V :: ps', pre, h, fuel, env, r, ht => by
    simp only [dropSubseqP, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hz, hin⟩, hav⟩, hrest⟩ | ⟨⟨rfl, hUV⟩, hrest⟩
    · obtain ⟨m, hm⟩ := drop1P_ext_sound hO hcs hss hTW hz hin (by simpa using hav) ht
      exact dropSubseqP_sound hO hcs hss hTW ps (.Param y V :: ps') pre hrest m env r hm
    · have hUVeq : U = V := Inox.tyBeq_eq U V hUV
      subst hUVeq
      rw [show pre ++ .Param z U :: ps = (pre ++ [.Param z U]) ++ ps by simp] at ht
      obtain ⟨m, hm⟩ := dropSubseqP_sound hO hcs hss hTW ps ps' (pre ++ [.Param z U]) hrest fuel env r ht
      exact ⟨m, by simpa [List.append_assoc] using hm⟩

/-- A quantifier whose body is `false` over `inhabP` parameters (including ADTs) is `false`, even
under partial functions. -/
theorem dropFalseP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) (hTW : O.Answered)
    {n : Nat} {ps : List Param} (hin : inhabP cs ss [] n ps = true)
    {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth Gs O P fuel env (.Forall ps (.BooleanLiteral false)) = .Ok r) :
    ∃ m, ftruth Gs O P m env (.BooleanLiteral false) = .Ok r := by
  rw [Inox.FMono.ftruth_forall] at ht
  rcases Inox.FLocal.asmC_inv hO ht with ⟨rfl, _, _, _, _, _⟩ | ⟨rfl, hall⟩
  · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases env with
    | Env tys vars =>
    obtain ⟨vs, hvs⟩ := inhabP_vals (P := P) hO hcs hss n ps hin (.Env tys vars)
    have hopen : Open O P (.Env tys vars) vs ps := fun hf =>
      Bool.noConfusion (hTW.detC_functional
        (hTW.true_detC (.params_have_types _ _ _ _) (by simp [Question.IsExt]) hvs) hf)
    obtain ⟨m, hm⟩ := hall vs ((openVals_iff hTW).2 hopen) fun _ _ ⟨k, hk⟩ => by
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      simp [finstanceA, hbs, fevalA] at hk
    obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
      (by rw [param_ids_length]; exact params_length hO hvs)
    simp only [ftinstanceA, hbs] at hm
    have h0 : ftruth Gs O P m (.Env tys (append_env bs vars)) (.BooleanLiteral false) =
        .Ok false := Inox.FMono.ftruth_of_bool (by simp [fevalA])
    rw [h0] at hm
    cases hm

/-- Program-aware `dropSome`: accepts dropping any `inhabP` parameters (including ADTs) via
`dropSubseqP` or `Forall ps false → false` over `inhabP` parameters. -/
def dropSomeP (cs : List Constructor) (ss : List ADTSort) (n : Nat)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall ps' b' => exprEq 1000 b b' && dropSubseqP cs ss n b [] ps ps'
  | .Forall ps (.BooleanLiteral false), .BooleanLiteral false => inhabP cs ss [] n ps
  | _, _ => false

theorem dropSomeP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) (hTW : O.Answered)
    {n : Nat} {Fs : List Fact} {t t' : Expr} (h : dropSomeP cs ss n Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropSomeP at h
  split at h
  · next ps b ps' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hbe, hs⟩ := h
    obtain ⟨m, hm⟩ := dropSubseqP_sound hO hcs hss hTW ps ps' [] hs fuel env r ht
    exact ⟨m, by rw [← exprEq_eq _ _ _ hbe]; exact hm⟩
  · next ps => exact dropFalseP_sound hO hcs hss hTW h ht
  · cases h

/-! ## Program-aware `prenex` for conjunctions (including ADTs) -/

/-- The first quantifier among `es` whose parameter types satisfy `inhabP cs ss [] n`, with the
operands before and after it. -/
def splitInhabForallP (cs : List Constructor) (ss : List ADTSort) (n : Nat) :
    List Expr → Option (List Expr × List Param × Expr × List Expr)
  | [] => none
  | e :: es =>
    match e with
    | .Forall zs b =>
      if inhabP cs ss [] n zs then some ([], zs, b, es)
      else (splitInhabForallP cs ss n es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)
    | _ => (splitInhabForallP cs ss n es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2)

theorem splitInhabForallP_eq {cs : List Constructor} {ss : List ADTSort} {n : Nat} :
    ∀ {es pre : List Expr} {zs : List Param} {b : Expr} {post : List Expr},
    splitInhabForallP cs ss n es = some (pre, zs, b, post) →
      es = pre ++ .Forall zs b :: post ∧ inhabP cs ss [] n zs = true
  | [], _, _, _, _, h => by simp [splitInhabForallP] at h
  | e :: es, pre, zs, b, post, h => by
    unfold splitInhabForallP at h
    split at h
    · split at h
      · next hin =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hin⟩
      · cases hs : splitInhabForallP cs ss n es with
        | none => simp [hs] at h
        | some r =>
          obtain ⟨pre', zs', b', post'⟩ := r
          simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨heq, hin⟩ := splitInhabForallP_eq hs
          exact ⟨by rw [heq]; rfl, hin⟩
    · cases hs : splitInhabForallP cs ss n es with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', zs', b', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨heq, hin⟩ := splitInhabForallP_eq hs
        exact ⟨by rw [heq]; rfl, hin⟩

/-- Program-aware generalization of `Prenex.and_lift` using `inhabP`. -/
theorem and_liftP {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (hpf : partialFns P = false) (hTW : O.Answered) {n : Nat}
    {pre post : List Expr} {zs : List Param} {ys : List Id}
    {b b' : Expr} (hn : renStep zs ys b b' = true) (hrt : rnTys zs ys = true)
    (hin : inhabP cs ss [] n zs = true) (hpp : ∀ a ∈ pre ++ post, tav ys a = true) :
    (∀ m E, ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok true → ∀ ws,
      Open O P E ws (rn zs ys) →
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok true) ∧
    (∀ m E, ftruth noGraph O P m E (.PropAnd (pre ++ .Forall zs b :: post)) = .Ok false → ∃ ws,
      O.params_have_types P E ws (rn zs ys) = true ∧
        ∃ m', ftinstance noGraph O P m' E (rn zs ys) ws (.PropAnd (pre ++ b' :: post)) = .Ok false) := by
  have hly := renStep_len hn
  constructor
  · intro m E h ws hws
    have hws0 : Open O P E ws zs := (pht_rnT hO hTW hrt hly E ws).2.1 hws
    have hl := open_length hTW hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    rw [ftruthA] at h
    have hq := allA_true_mem h (.Forall zs b) (by simp)
    have hq' := hq
    rw [Inox.FMono.ftruth_forall] at hq'
    obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
      ((open_iff hTW).2 hws0)
    have hb' := inst_renStep hO hTW hn hl hm1
    rw [hE] at hb'
    refine ⟨max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        rw [hq] at hc
        cases hc
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h
  · intro m E h
    rw [ftruthA] at h
    have key : ∃ ws, O.params_have_types P E ws zs = true ∧ ∃ m1, ∀ c,
        ftruth noGraph O P m E (.Forall zs b) = .Ok c →
          ftinstance noGraph O P m1 E zs ws b = .Ok c := by
      cases hq : ftruth noGraph O P m E (.Forall zs b) with
      | Ok d =>
        have hq' := hq
        rw [Inox.FMono.ftruth_forall] at hq'
        cases d with
        | true =>
          obtain ⟨ws, hws⟩ := inhabP_vals (P := P) hO hcs hss n zs hin E
          obtain ⟨m1, hm1⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).1 hq' ws
            (fun _ => (pht_capture hO hTW).trans hws)
          exact ⟨ws, hws, m1, fun c hc => by cases hc; exact hm1⟩
        | false =>
          obtain ⟨ws, -, hws, m1, hm1⟩ := (Inox.FLocal.asmC_false_iff hO).1 hq'
          exact ⟨ws, (pht_capture hO hTW).symm.trans hws, m1, fun c hc => by cases hc; exact hm1⟩
      | Stuck =>
        obtain ⟨ws, hws⟩ := inhabP_vals (P := P) hO hcs hss n zs hin E
        exact ⟨ws, hws, 0, fun _ hc => by cases hc⟩
      | OutOfFuel =>
        obtain ⟨ws, hws⟩ := inhabP_vals (P := P) hO hcs hss n zs hin E
        exact ⟨ws, hws, 0, fun _ hc => by cases hc⟩
    obtain ⟨ws, hws0, m1, hrel⟩ := key
    have hl := params_length hO hws0
    obtain ⟨E'', hE, htr⟩ := inst_env (P := P) hO hTW hly E hl
    refine ⟨ws, by rw [(pht_rnT hO hTW hrt hly E ws).1]; exact hws0, max m m1, ?_⟩
    rw [hE, ftruthA]
    exact allA_rel (f2_mid (fun a ha c hc => tmono hO (show m ≤ max m m1 by omega)
        (htr a m c (hpp a ha) hc))
      (fun c hc => by
        have hb' := inst_renStep hO hTW hn hl (hrel c hc)
        rw [hE] at hb'
        exact tmono hO (show m1 ≤ max m m1 by omega) hb')) h

/-- Program-aware single-step lift of an `inhabP` quantifier out of a conjunction under an outer
quantifier `Forall ps`. -/
def prenexAndP (cs : List Constructor) (ss : List ADTSort) (n : Nat)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps (.PropAnd es), .Forall ps' (.PropAnd es') =>
    match splitInhabForallP cs ss n es with
    | some (pre, zs, b, post) =>
      let ys := (param_ids ps').drop ps.length |>.take zs.length
      match substBody zs ys b with
      | some b' =>
        liftOK_check ps zs ys b b' &&
        (pre ++ post).all (tav ys) &&
        exprEq 1000 (.Forall (ps ++ rn zs ys) (.PropAnd (pre ++ b' :: post)))
          (.Forall ps' (.PropAnd es'))
      | none => false
    | none => false
  | _, _ => false
where
  liftOK_check (ps zs : List Param) (ys : List Id) (b b' : Expr) : Bool :=
    match ps with
    | [] => false
    | .Param x T :: xr => liftOK x T xr zs ys b b'

theorem prenexAndP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (hpf : partialFns P = false) (hTW : O.Answered) {n : Nat} {Fs : List Fact} {t t' : Expr}
    (h : prenexAndP cs ss n Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold prenexAndP at h
  split at h
  · next ps es ps' es' =>
    cases hsp : splitInhabForallP cs ss n es with
    | none => simp [hsp] at h
    | some sp =>
      obtain ⟨pre, zs, b, post⟩ := sp
      simp only [hsp] at h
      set ys := ((param_ids ps').drop ps.length).take zs.length
      cases hsb : substBody zs ys b with
      | none => simp [hsb] at h
      | some b' =>
        simp only [hsb, Bool.and_eq_true] at h
        obtain ⟨⟨hok, hpp⟩, he⟩ := h
        obtain ⟨hes, hin⟩ := splitInhabForallP_eq hsp
        cases ps with
        | nil => simp [prenexAndP.liftOK_check] at hok
        | cons p xr =>
          cases p with
          | Param x T =>
            obtain ⟨hs, hrt, hdis, hren⟩ := liftOK_spec hok
            have hly := renStep_len hren
            have hdis' : ∀ y ∈ param_ids (.Param x T :: xr), y ∉ param_ids (rn zs ys) := by
              rwa [rn_ids zs ys hly]
            have hlift := and_liftP hO hcs hss hpf hTW hren hrt hin (List.all_eq_true.mp hpp)
            rw [hes] at ht
            rw [← exprEq_eq _ _ _ he]
            exact qext hO hTW hs hdis' (envInv _) (fun m E hm ws hws _ => hlift.1 m E hm ws hws)
              (fun _ _ _ hS => by simp only [fevalA] at hS; cases hS) hlift.2 ht
  · cases h

/-- Program-aware single-step lift of a non-empty `inhabP` quantifier out of a bare conjunction
`PropAnd es`. -/
def prenexBareAndP (cs : List Constructor) (ss : List ADTSort) (n : Nat)
    (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .PropAnd es, .Forall ps' (.PropAnd es') =>
    match splitInhabForallP cs ss n es with
    | some (pre, zs, b, post) =>
      let ys := (param_ids ps').take zs.length
      match substBody zs ys b with
      | some b' =>
        !zs.isEmpty && rnTys zs ys && renStep zs ys b b' &&
        (pre ++ post).all (tav ys) &&
        exprEq 1000 (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post)))
          (.Forall ps' (.PropAnd es'))
      | none => false
    | none => false
  | _, _ => false

theorem prenexBareAndP_sound {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss)
    (hpf : partialFns P = false) (hTW : O.Answered) {n : Nat} {Fs : List Fact} {t t' : Expr}
    (h : prenexBareAndP cs ss n Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold prenexBareAndP at h
  split at h
  · next es ps' es' =>
    cases hsp : splitInhabForallP cs ss n es with
    | none => simp [hsp] at h
    | some sp =>
      obtain ⟨pre, zs, b, post⟩ := sp
      simp only [hsp] at h
      set ys := (param_ids ps').take zs.length
      cases hsb : substBody zs ys b with
      | none => simp [hsb] at h
      | some b' =>
        simp only [hsb, Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨_, hrt⟩, hren⟩, hpp⟩, he⟩ := h
        obtain ⟨hes, hin⟩ := splitInhabForallP_eq hsp
        have hlift := and_liftP hO hcs hss hpf hTW hren hrt hin (List.all_eq_true.mp hpp)
        rw [hes] at ht
        rw [← exprEq_eq _ _ _ he]
        refine ⟨0, ?_⟩
        rw [Inox.FMono.ftruth_forall]
        cases r with
        | true =>
          exact (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun ws hws =>
            hlift.1 fuel env ht ws ((open_iff hTW).1 hws)
        | false =>
          obtain ⟨ws, hws, m', hm'⟩ := hlift.2 fuel env ht
          exact (Inox.FLocal.asmC_false_iff hO).2
            ⟨ws, hTW.wf (q := .params_have_types _ _ _ _) ((pht_capture hO hTW).trans hws),
             (pht_capture hO hTW).trans hws, m', hm'⟩
  · cases h

/-- Unified program-aware `truthCheckP`: accepts everything accepted by `Steps.truthCheck` plus
program-aware `dropCheckP`, `dropSomeP`, `prenexAndP`, and `prenexBareAndP` (supporting all
non-invariant ADTs and nested types). -/
def truthCheckP (cs : List Constructor) (ss : List ADTSort) (n : Nat) (tot : Bool)
    (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  Steps.truthCheck tot rule Fs t t' ||
    ((rule == "drop-variables" || rule == "unused") &&
      (dropSomeP cs ss n Fs t t' || (tot && dropCheckP cs ss n Fs t t'))) ||
    (rule == "prenex" && tot &&
      (prenexAndP cs ss n Fs t t' || prenexBareAndP cs ss n Fs t t'))

theorem truthCheckP_refines {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hcs : ctorsOf P = cs) (hss : sortsOf P = ss) {n : Nat} {tot : Bool}
    (htot : tot = true → partialFns P = false) (hTW : O.Answered) {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : truthCheckP cs ss n tot rule Fs t t' = true) :
    Steps.TruthRefines O P Fs t t' := by
  unfold truthCheckP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨_, h | ⟨ht, h⟩⟩) | ⟨⟨_, ht⟩, h | h⟩
  · exact Steps.truthCheck_refines hO htot hTW h
  · exact dropSomeP_sound hO hcs hss hTW h
  · exact dropCheckP_sound hO hcs hss (htot ht) h
  · exact prenexAndP_sound hO hcs hss (htot ht) hTW h
  · exact prenexBareAndP_sound hO hcs hss (htot ht) hTW h

theorem truthCheckP_of_truthCheck {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {tot : Bool} {rule : String} {Fs : List Fact} {t t' : Expr}
    (h : Steps.truthCheck tot rule Fs t t' = true) :
    truthCheckP cs ss n tot rule Fs t t' = true := by
  simp [truthCheckP, h]

/-! ## Converse acceptance theorems for `InhabProg` -/

private theorem exprEq_self (e : Expr) : exprEq 1000 e e = true := Inox.exprBeq_refl e

theorem dropCheckP_accepts (cs : List Constructor) (ss : List ADTSort) (n : Nat) (Fs : List Fact)
    (ps : List Param) (b : Expr)
    (hread : (avoids (param_ids ps) b || offX (param_ids ps) b) = true)
    (hin : inhabP cs ss [] n ps = true) :
    dropCheckP cs ss n Fs (.Forall ps b) b = true := by
  simp [dropCheckP, exprEq_self, hread, hin]

theorem dropSubseqP_refl (cs : List Constructor) (ss : List ADTSort) (n : Nat) (b : Expr) :
    ∀ (ps pre : List Param), dropSubseqP cs ss n b pre ps ps = true
  | [], _ => rfl
  | .Param z U :: ps, pre => by
    simp only [dropSubseqP, decide_true, Inox.tyBeq_refl, Bool.true_and,
      dropSubseqP_refl cs ss n b ps (pre ++ [.Param z U]), Bool.or_true]

theorem dropSubseqP_drop_one (cs : List Constructor) (ss : List ADTSort) (n : Nat) (b : Expr) :
    ∀ (pre : List Param) (z : Id) (U : Ty) (post pre0 : List Param),
      occurs_free_params z post = false →
      inhabTyP cs ss [] n U = true →
      ((param_ids (pre0 ++ pre)).contains z || avoids [z] b || offX [z] b) = true →
      dropSubseqP cs ss n b pre0 (pre ++ .Param z U :: post) (pre ++ post) = true
  | [], z, U, post, pre0, hz, hin, hav => by
    cases post with
    | nil =>
      simp only [List.nil_append, dropSubseqP, hz, Bool.not_false, hin, Bool.true_and]
      simpa using hav
    | cons p ps =>
      cases p with
      | Param y V =>
        rw [List.append_nil] at hav
        change ((!occurs_free_params z (.Param y V :: ps) && inhabTyP cs ss [] n U &&
            ((param_ids pre0).contains z || avoids [z] b || offX [z] b) &&
            dropSubseqP cs ss n b pre0 (.Param y V :: ps) (.Param y V :: ps)) ||
          (decide (z = y) && Inox.tyBeq U V &&
            dropSubseqP cs ss n b (pre0 ++ [.Param z U]) (.Param y V :: ps) ps)) = true
        rw [hz, Bool.not_false, hin, hav, dropSubseqP_refl]
        simp only [Bool.true_and, Bool.true_or]
  | .Param y V :: pre, z, U, post, pre0, hz, hin, hav => by
    have ih := dropSubseqP_drop_one cs ss n b pre z U post (pre0 ++ [.Param y V]) hz hin
      (by simpa [List.append_assoc] using hav)
    simp only [List.cons_append, dropSubseqP, decide_true, Inox.tyBeq_refl, Bool.true_and, ih,
      Bool.or_true]

theorem dropSomeP_drop_one (cs : List Constructor) (ss : List ADTSort) (n : Nat) (Fs : List Fact)
    (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hin : inhabTyP cs ss [] n U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    dropSomeP cs ss n Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b) =
      true := by
  simp [dropSomeP, exprEq_self, dropSubseqP_drop_one cs ss n b pre z U post [] hz hin (by simpa using hav)]

theorem dropSomeP_false (cs : List Constructor) (ss : List ADTSort) (n : Nat) (Fs : List Fact)
    (ps : List Param) (hin : inhabP cs ss [] n ps = true) :
    dropSomeP cs ss n Fs (.Forall ps (.BooleanLiteral false)) (.BooleanLiteral false) = true := by
  simp [dropSomeP, hin]

theorem truthCheckP_drop_adt {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Fact)
    {s : Id} {args : List Ty} {tparams : List Id} {eq : Option Id}
    {c : Id} {fields : List Param} (x : Id) (b : Expr)
    (hs : lookup_sort ss s = .Ok (.Sort s tparams none eq))
    (hc : Constructor.Constructor c s fields ∈ cs)
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hf : inhabP cs ss (okParams (fun t => inhabTyP cs ss [] n t) tparams args) n fields = true)
    (hread : (avoids [x] b || offX [x] b) = true) :
    truthCheckP cs ss (n + 1) true rule Fs (.Forall [.Param x (.ADTType s args)] b) b = true := by
  have hadt := inhabTyP_adt_of_ctor (args := args) hs hc hl hf
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  have hdc : dropCheckP cs ss (n + 1) Fs (.Forall [.Param x (.ADTType s args)] b) b = true :=
    dropCheckP_accepts cs ss (n + 1) Fs [.Param x (.ADTType s args)] b
      (by simpa [param_ids] using hread) (by simp [inhabP, hadt])
  simp [truthCheckP, hrule, hdc]

theorem truthCheckP_dropSome_adt {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (tot : Bool) {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Fact)
    {s : Id} {args : List Ty} {tparams : List Id} {eq : Option Id}
    {c : Id} {fields : List Param} (pre : List Param) (x : Id) (post : List Param) (b : Expr)
    (hs : lookup_sort ss s = .Ok (.Sort s tparams none eq))
    (hc : Constructor.Constructor c s fields ∈ cs)
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hf : inhabP cs ss (okParams (fun t => inhabTyP cs ss [] n t) tparams args) n fields = true)
    (hz : occurs_free_params x post = false)
    (hav : ((param_ids pre).contains x || avoids [x] b || offX [x] b) = true) :
    truthCheckP cs ss (n + 1) tot rule Fs
      (.Forall (pre ++ .Param x (.ADTType s args) :: post) b) (.Forall (pre ++ post) b) = true := by
  have hadt := inhabTyP_adt_of_ctor (args := args) hs hc hl hf
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  have hds := dropSomeP_drop_one cs ss (n + 1) Fs pre x (.ADTType s args) post b hz hadt hav
  simp [truthCheckP, hrule, hds]

theorem truthCheckP_dropFalse_adt {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (tot : Bool) {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Fact)
    {s : Id} {args : List Ty} {tparams : List Id} {eq : Option Id}
    {c : Id} {fields : List Param} (x : Id)
    (hs : lookup_sort ss s = .Ok (.Sort s tparams none eq))
    (hc : Constructor.Constructor c s fields ∈ cs)
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hf : inhabP cs ss (okParams (fun t => inhabTyP cs ss [] n t) tparams args) n fields = true) :
    truthCheckP cs ss (n + 1) tot rule Fs
      (.Forall [.Param x (.ADTType s args)] (.BooleanLiteral false)) (.BooleanLiteral false) = true := by
  have hadt := inhabTyP_adt_of_ctor (args := args) hs hc hl hf
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  have hds := dropSomeP_false cs ss (n + 1) Fs [.Param x (.ADTType s args)] (by simp [inhabP, hadt])
  simp [truthCheckP, hrule, hds]

/-- No element of `es` is a quantifier whose parameters satisfy `inhabP cs ss [] n`. -/
def NoInhabForallP (cs : List Constructor) (ss : List ADTSort) (n : Nat) (es : List Expr) : Prop :=
  ∀ e ∈ es, ∀ qs c, e = .Forall qs c → inhabP cs ss [] n qs = false

theorem splitInhabForallP_cons_skip {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {e : Expr} {es : List Expr} (he : ∀ qs c, e = .Forall qs c → inhabP cs ss [] n qs = false) :
    splitInhabForallP cs ss n (e :: es) =
      (splitInhabForallP cs ss n es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  conv_lhs => rw [splitInhabForallP.eq_def]
  simp only
  split
  · next qs c => simp [he qs c rfl]
  · rfl

theorem splitInhabForallP_at {cs : List Constructor} {ss : List ADTSort} {n : Nat} :
    ∀ {pre : List Expr} (zs : List Param) (b : Expr) (post : List Expr),
      NoInhabForallP cs ss n pre → inhabP cs ss [] n zs = true →
      splitInhabForallP cs ss n (pre ++ .Forall zs b :: post) = some (pre, zs, b, post)
  | [], zs, b, post, _, hin => by simp [splitInhabForallP, hin]
  | e :: pre, zs, b, post, h, hin => by
    rw [List.cons_append, splitInhabForallP_cons_skip (h e List.mem_cons_self),
      splitInhabForallP_at zs b post (fun e' he' => h e' (List.mem_cons_of_mem _ he')) hin]
    rfl

theorem prenexAndP_accepts {cs : List Constructor} {ss : List ADTSort} {n : Nat} (Fs : List Fact)
    (x : Id) (T : Ty) (xr : List Param) (pre post : List Expr) (zs : List Param) (ys : List Id)
    (b b' : Expr) (hpre : NoInhabForallP cs ss n pre) (hin : inhabP cs ss [] n zs = true)
    (hly : ys.length = zs.length) (hsb : substBody zs ys b = some b')
    (hok : liftOK x T xr zs ys b b' = true)
    (hpp : (pre ++ post).all (tav ys) = true) :
    prenexAndP cs ss n Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  have htake : ((param_ids (.Param x T :: (xr ++ rn zs ys))).drop
      (Param.Param x T :: xr).length).take zs.length = ys := by
    simp only [param_ids, param_ids_append, List.length_cons, rn_ids zs ys hly]
    rw [show xr.length + 1 = (x :: param_ids xr).length by simp [param_ids_length],
      ← List.cons_append, List.drop_left, ← hly, List.take_length]
  simp only [prenexAndP, splitInhabForallP_at zs b post hpre hin, htake, hsb,
    prenexAndP.liftOK_check, hok, hpp, List.cons_append, exprEq_self, Bool.and_self]

theorem prenexBareAndP_accepts {cs : List Constructor} {ss : List ADTSort} {n : Nat} (Fs : List Fact)
    (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hne : zs.isEmpty = false) (hpre : NoInhabForallP cs ss n pre) (hin : inhabP cs ss [] n zs = true)
    (hly : ys.length = zs.length) (hsb : substBody zs ys b = some b')
    (hrt : rnTys zs ys = true) (hren : renStep zs ys b b' = true)
    (hpp : (pre ++ post).all (tav ys) = true) :
    prenexBareAndP cs ss n Fs
      (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
  have htake : (param_ids (rn zs ys)).take zs.length = ys := by
    rw [rn_ids zs ys hly, ← hly, List.take_length]
  simp only [prenexBareAndP, splitInhabForallP_at zs b post hpre hin, htake, hsb,
    hne, Bool.not_false, hrt, hren, hpp, exprEq_self, Bool.and_self]

theorem truthCheckP_prenexAnd_adt {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param) (pre post : List Expr)
    {s : Id} {args : List Ty} {tparams : List Id} {eq : Option Id}
    {c : Id} {fields : List Param} (z y : Id) (b b' : Expr)
    (hs : lookup_sort ss s = .Ok (.Sort s tparams none eq))
    (hc : Constructor.Constructor c s fields ∈ cs)
    (hl : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hf : inhabP cs ss (okParams (fun t => inhabTyP cs ss [] n t) tparams args) n fields = true)
    (hpre : NoInhabForallP cs ss (n + 1) pre)
    (hsb : substBody [.Param z (.ADTType s args)] [y] b = some b')
    (hok : liftOK x T xr [.Param z (.ADTType s args)] [y] b b' = true)
    (hpp : (pre ++ post).all (tav [y]) = true) :
    truthCheckP cs ss (n + 1) true "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z (.ADTType s args)] b :: post)))
      (.Forall (.Param x T :: (xr ++ rn [.Param z (.ADTType s args)] [y]))
        (.PropAnd (pre ++ b' :: post))) = true := by
  have hadt := inhabTyP_adt_of_ctor (args := args) hs hc hl hf
  have hpa := prenexAndP_accepts Fs x T xr pre post [.Param z (.ADTType s args)] [y] b b'
    hpre (by simp [inhabP, hadt]) rfl hsb hok hpp
  simp [truthCheckP, hpa]

end

end Inox.Steps.InhabProg
