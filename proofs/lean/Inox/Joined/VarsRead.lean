/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.FunTysTyped
import all Inox.Joined.Read
public import Inox.Mathlib.Forall2
import all Inox.Reading
import all Inox.Semantics

@[expose] public section

/-!
# The reader reads the variables whose types it records at the types without refinements

`ReadsVars` ([`FunTysTyped.lean`](FunTysTyped.lean)) asks of the input as the reader gives it that each
variable whose declared type it records is read at the type `varTy` of that type. This file proves it
of `readInput`, where the names of the variables and of the uninterpreted functions of the printed
input are distinct.

- `readSortTy_erase`: the types that `readSortTy` reads a sort as at two fuels have the same erasure, and
  `readPiSort_erase`: so do the types that `readPiSort` and `readSortTy` read of a sort.
- `readsVars_lists`: `ReadsVars` over the lists of the types of the variables that
  `readInputKindsRaw` reads, where the names are distinct.
- `readInput_readsVars`: `ReadsVars` of `readInput`, where the names of the variables that the symbols
  of the printed input declare and of its uninterpreted functions are distinct (`inputDeclared`,
  `inputUnints`).
-/

namespace Inox.Input

open Inox.Semantics Logos

theorem mapM_forall₂' {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    exact .cons hy (mapM_forall₂' hzs)

theorem erase_all_of_forall₂ : ∀ {Ts Us : List Ty},
    List.Forall₂ (fun T U => erase T = erase U) Ts Us → erase_all Ts = erase_all Us
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [erase_all, h, erase_all_of_forall₂ hs]

theorem mapM_rel {α α' β β' : Type} {f : α → Option β} {g : α' → Option β'} {Rin : α → α' → Prop}
    {Rout : β → β' → Prop} (hR : ∀ x x' y y', Rin x x' → f x = some y → g x' = some y' → Rout y y') :
    ∀ {xs xs' ys ys'}, List.Forall₂ Rin xs xs' → xs.mapM f = some ys → xs'.mapM g = some ys' →
      List.Forall₂ Rout ys ys'
  | [], [], ys, ys', .nil, h, h' => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h h'; subst h h'; exact .nil
  | _ :: _, _ :: _, ys, ys', .cons hx hxs, h, h' => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    obtain ⟨y', hy', zs', hzs', rfl⟩ := h'
    exact .cons (hR _ _ _ _ hx hy hy') (mapM_rel hR hxs hzs hzs')

theorem forall₂_self {α : Type} : ∀ (xs : List α), List.Forall₂ (· = ·) xs xs
  | [] => .nil
  | _ :: xs => .cons rfl (forall₂_self xs)

theorem erase_params_of_forall₂ : ∀ {ps qs : List Param},
    List.Forall₂ (fun p q => match p, q with | .Param _ a, .Param _ b => erase a = erase b) ps qs →
      erase_params ps = erase_params qs
  | [], [], _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, .cons h hs => by
    simp only [erase_params] at h ⊢; rw [h, erase_params_of_forall₂ hs]

theorem all_fst_of_forall₂ {α β : Type} {R : α × β → α × β → Prop} (hR : ∀ p q, R p q → p.1 = q.1)
    (g : α → Bool) : ∀ {xs ys : List (α × β)}, List.Forall₂ R xs ys →
      (xs.all fun x => g x.1) = (ys.all fun x => g x.1)
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.all_cons, hR _ _ h, all_fst_of_forall₂ hR g hs]

set_option maxHeartbeats 4000000 in
/-- The types that `readSortTy` and `readElemTy` read a sort as at two fuels have the same erasure: the
fuel only decides whether the reading goes through, and the predicates of refinements, which erasure
drops. -/
theorem readSortTy_erase (c : Ctx) (B : List String) : ∀ n,
    (∀ m s T T', readSortTy c B n s = some T → readSortTy c B m s = some T' → erase T = erase T') ∧
    (∀ m s T T', readElemTy c B n s = some T → readElemTy c B m s = some T' → erase T = erase T')
  | 0 => ⟨fun _ _ _ _ h => by simp [readSortTy] at h, fun _ _ _ _ h => by simp [readElemTy] at h⟩
  | n + 1 => by
    obtain ⟨ihS, ihE⟩ := readSortTy_erase c B n
    refine ⟨fun m s T T' h1 h2 => ?_, fun m s T T' h1 h2 => ?_⟩
    · cases m with
      | zero => simp [readSortTy] at h2
      | succ m =>
        simp only [readSortTy] at h1 h2
        split at h1 <;> simp_all
        all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
        all_goals try first
          | (obtain ⟨a, ha, b, -, rfl⟩ := h1
             obtain ⟨a', ha', b', -, rfl⟩ := h2
             simp only [erase]; exact ihS _ _ _ _ ha ha')
          | (obtain ⟨a, ha, b, hb, rfl⟩ := h1
             obtain ⟨a', ha', b', hb', rfl⟩ := h2
             simp only [erase, ihS _ _ _ _ ha ha', ihS _ _ _ _ hb hb'])
          | (obtain ⟨a, ha, rfl⟩ := h1
             obtain ⟨a', ha', rfl⟩ := h2
             first | (simp only [erase, ihS _ _ _ _ ha ha']) | (simp only [erase, ihE _ _ _ _ ha ha']))
        case h_15 =>
          obtain ⟨cs, hcs, h1⟩ := h1
          obtain ⟨cs', hcs', h2⟩ := h2
          have hR : List.Forall₂ (fun p q : Option String × Ty => p.1 = q.1 ∧ erase p.2 = erase q.2) cs cs' :=
            mapM_rel (fun x x' y y' (hx : x = x') h h' => by
              subst hx
              split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h h'
              all_goals first
                | (obtain ⟨a, ha, rfl⟩ := h; obtain ⟨a', ha', rfl⟩ := h'; exact ⟨rfl, ihS _ _ _ _ ha ha'⟩)
                | (obtain ⟨a, ha, q, -, rfl⟩ := h; obtain ⟨a', ha', q', -, rfl⟩ := h'
                   exact ⟨rfl, by simp only [erase]; exact ihS _ _ _ _ ha ha'⟩)) (forall₂_self _) hcs hcs'
          have hRr := List.forall₂_reverse_iff.2 hR
          generalize cs.reverse = r at h1 hRr
          generalize cs'.reverse = r' at h2 hRr
          cases hRr with
          | nil =>
            simp only [Option.some.injEq] at h1 h2
            subst h1 h2; rfl
          | cons hx hrest =>
            rename_i p q rest rest'
            obtain ⟨o, U⟩ := p
            obtain ⟨o', U'⟩ := q
            obtain ⟨ho, hU⟩ := hx
            simp only at h1 h2 ho hU
            rw [all_fst_of_forall₂ (fun _ _ h => h.1) Option.isNone hrest] at h1
            split at h1
            · next hall =>
              simp only [hall, ite_true, Option.some.injEq] at h1 h2
              subst h1 h2
              simp only [erase]
              congr 1
              exact erase_all_of_forall₂ (List.forall₂_map_left_iff.2
                (List.forall₂_map_right_iff.2 (hR.imp fun _ _ h => h.2)))
            · next hall =>
              simp only [hall, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff,
                Option.some.injEq] at h1 h2
              obtain ⟨ps, hps, rfl⟩ := h1
              obtain ⟨ps', hps', rfl⟩ := h2
              simp only [erase]
              rw [erase_params_of_forall₂ (mapM_rel (fun x x' y y' hxx hy hy' => ?_)
                (List.forall₂_reverse_iff.2 hrest) hps hps'), hU]
              obtain ⟨o1, T1⟩ := x
              obtain ⟨o2, T2⟩ := x'
              obtain ⟨ho, he⟩ := hxx
              simp only at ho he
              subst ho
              cases o1 with
              | none => simp at hy
              | some z =>
                simp only [Option.some.injEq] at hy hy'
                subst hy hy'
                exact he
        case h_16 =>
          split at h1
          · next hn =>
            simp only [hn, ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
            obtain ⟨ps, hps, u, hu, U, hU, rfl⟩ := h1
            obtain ⟨ps', hps', u', hu', U', hU', rfl⟩ := h2
            rw [hu] at hu'
            cases hu'
            simp only [erase]
            rw [erase_params_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => ?_)
              (forall₂_self _) hps hps'), ihS _ _ _ _ hU hU']
            subst hx
            split at hy <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at hy hy'
            all_goals first
              | (obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨a', ha', rfl⟩ := hy'; exact ihS _ _ _ _ ha ha')
              | (obtain ⟨a, ha, q, -, rfl⟩ := hy; obtain ⟨a', ha', q', -, rfl⟩ := hy'
                 exact (by simp only [erase]; exact ihS _ _ _ _ ha ha'))
              | simp at hy
          · next hn =>
            simp only [hn, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h1 h2
            obtain ⟨Ts, hTs, h1⟩ := h1
            obtain ⟨Ts', hTs', h2⟩ := h2
            have hR := mapM_rel (Rout := fun T T' => erase T = erase T')
              (fun x x' y y' (hx : x = x') hy hy' => by subst hx; exact ihS _ _ _ _ hy hy')
              (forall₂_self _) hTs hTs'
            have hRr := List.forall₂_reverse_iff.2 hR
            generalize Ts.reverse = r at h1 hRr
            generalize Ts'.reverse = r' at h2 hRr
            cases hRr with
            | nil => simp at h1
            | cons hx hrest =>
              simp only [Option.some.injEq] at h1 h2
              subst h1 h2
              simp only [erase]
              rw [erase_all_of_forall₂ (List.forall₂_reverse_iff.2 hrest), hx]
        case h_17 =>
          obtain ⟨as, has, rfl⟩ := h1
          obtain ⟨-, as', has', rfl⟩ := h2
          simp only [erase]
          congr 1
          exact erase_all_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => by
            subst hx
            split at hy <;> split at hy' <;>
              first | exact ihE _ _ _ _ hy hy' | exact ihS _ _ _ _ hy hy' | contradiction)
            (forall₂_self _) has has')
    · cases m with
      | zero => simp [readElemTy] at h2
      | succ m =>
        simp only [readElemTy] at h1 h2
        split at h1 <;> simp_all
        · split at h1
          · next ho =>
            simp only [ho, ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
            obtain ⟨as, has, rfl⟩ := h1
            obtain ⟨as', has', rfl⟩ := h2
            simp only [erase]
            exact congrArg _ (erase_all_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => by
              subst hx; exact ihE _ _ _ _ hy hy') (forall₂_self _) has has'))
          · next ho =>
            simp only [ho, Bool.false_eq_true, ite_false] at h2
            exact ihS _ _ _ _ h1 h2
        · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
          obtain ⟨a, ha, q, -, rfl⟩ := h1
          obtain ⟨a', ha', q', -, rfl⟩ := h2
          simp only [erase]
          exact ihE _ _ _ _ ha ha'
        · exact ihS _ _ _ _ h1 h2

theorem zipIdx_forall₂ {α : Type} {P : α × Nat → Prop} : ∀ (l : List α) (k : Nat),
    (∀ x ∈ l.zipIdx k, P x) → List.Forall₂ (fun a b => a.1 = b ∧ P a) (l.zipIdx k) l
  | [], _, _ => .nil
  | x :: l, k, h => by
    simp only [List.zipIdx_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact .cons ⟨rfl, h.1⟩ (zipIdx_forall₂ l (k + 1) h.2)

theorem reverse_eq_cons {α : Type} {xs rest : List α} {u : α} (h : xs.reverse = u :: rest) :
    xs = rest.reverse ++ [u] := by
  rw [← List.reverse_reverse xs, h, List.reverse_cons]

theorem readSortTy_int (c : Ctx) (B : List String) (k : Nat) :
    readSortTy c B (k + 1) (.atom "Int") = some .IntegerType := by
  simp [readSortTy]

theorem readSortTy_ref (c : Ctx) (B : List String) (k : Nat) (base : Sexp) (y : String) (p : Sexp) :
    readSortTy c B (k + 1) (.expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]) =
      (do pure (.RefinementType y (← readSortTy c B k base) (← readPred c (readSortTy c B k) p))) := by
  simp only [readSortTy]

end Inox.Input

namespace Inox.Joined

open Inox.Semantics Logos Inox.Input

theorem erase_all_paramTys : ∀ {ps : List Param} {Ts : List Ty},
    List.Forall₂ (fun p T => match p with | .Param _ a => erase a = erase T) ps Ts →
      erase_params ps = erase_all Ts
  | [], [], _ => rfl
  | .Param _ _ :: _, _ :: _, .cons h hs => by
    simp only [erase_params, erase_all] at h ⊢; rw [h, erase_all_paramTys hs]

theorem piParamTy_eq {a b : Ty} (h : piParamTy a = some b) : b = a := by
  unfold piParamTy at h
  split at h
  · split at h
    · cases h
    · exact (Option.some.inj h).symm
  · exact (Option.some.inj h).symm

/-- The type that `readPiSort` reads a sort of function values as has the erasure of the one that
`readSortTy` reads it as. -/
theorem readPiSort_erase {c : Ctx} {outs : List Id} {s : Sexp} {T T0 : Ty}
    (h : readPiSort c outs s = some T) (h0 : readSortTy c [] 100 s = some T0) : erase T = erase T0 := by
  unfold readPiSort at h
  split at h
  case h_2 => cases h
  rename_i xs
  dsimp only at h
  split at h
  case h_2 => simp at h
  rename_i u rest hxs
  simp only [bind, Option.bind_eq_some_iff, Option.bind_some] at h
  obtain ⟨params, hparams, U, hU, h⟩ := h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  simp only [Option.some.injEq] at h
  subst h
  have hx := reverse_eq_cons hxs
  unfold readSortTy at h0
  simp only at h0
  subst hx
  rw [List.dropLast_concat] at h0
  have hUe := readSortTy_erase c [] 100 |>.1
  split at h0
  · simp only [List.getLast?_concat, bind, Option.bind_eq_some_iff, Option.bind_some, pure,
      Option.some.injEq] at h0
    obtain ⟨ps', hps', U0, hU0, rfl⟩ := h0
    have he := hUe 99 u _ _ hU hU0
    simp only [erase] at he ⊢
    rw [← he]
    congr 1
    refine erase_params_of_forall₂ (mapM_rel (fun x x' y y' hxx hy hy' => ?_)
      ((zipIdx_forall₂ (P := fun _ => True) _ 0 (fun _ _ => trivial)).imp fun _ _ h => h.1) hparams hps')
    obtain ⟨p, i⟩ := x
    simp only at hxx
    subst hxx
    clear hparams hps'
    split at hy
    all_goals simp only [Prod.mk.injEq] at *
    all_goals obtain ⟨rfl, rfl⟩ := ‹p = _ ∧ i = _›
    all_goals (try split at hy) <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at hy hy'
    all_goals first
      | (obtain ⟨a', ha', rfl⟩ := hy'; subst hy; rw [readSortTy_int] at ha'; cases ha'; rfl)
      | (obtain ⟨q', -, hy⟩ := hy; split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
         subst hy; obtain ⟨a', ha', b', -, rfl⟩ := hy'; rw [readSortTy_int] at ha'; cases ha'; rfl)
      | (obtain ⟨a, ha, a1, hpa, q', -, hy⟩ := hy; split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
         subst hy; obtain ⟨a', ha', b', -, rfl⟩ := hy'; rw [piParamTy_eq hpa]
         exact (hUe 99 _ _ _ ha ha' : erase _ = erase _))
      | (obtain ⟨a, ha, a1, hpa, rfl⟩ := hy; obtain ⟨a', ha', rfl⟩ := hy'; rw [piParamTy_eq hpa]
         exact (hUe 99 _ _ _ ha ha' : erase _ = erase _))
      | (obtain ⟨_, _, _, _, h⟩ := hy; exact h.elim)
  · rename_i hn
    simp only [bind, Option.bind_eq_some_iff] at h0
    obtain ⟨Ts, hTs, h0⟩ := h0
    rw [List.mapM_append] at hTs
    simp only [bind, Option.bind_eq_some_iff, List.mapM_cons, List.mapM_nil, pure, Option.some.injEq] at hTs
    obtain ⟨Tps, hTps, _, ⟨U0, hU0, _, rfl, rfl⟩, rfl⟩ := hTs
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.reverse_reverse] at h0
    simp only [pure, Option.some.injEq] at h0
    subst h0
    have he := hUe 99 u _ _ hU hU0
    simp only [erase] at he ⊢
    rw [← he]
    congr 1
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
    refine erase_all_paramTys (mapM_rel (fun x x' y y' hxx hy hy' => ?_) (zipIdx_forall₂ _ 0 hn) hparams hTps)
    obtain ⟨p, i⟩ := x
    obtain ⟨hpp, hnm⟩ := hxx
    simp only at hpp hnm
    subst hpp
    clear hparams hTps
    split at hy
    all_goals simp only [Prod.mk.injEq] at *
    all_goals obtain ⟨rfl, rfl⟩ := ‹p = _ ∧ i = _›
    all_goals (try split at hy) <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at hy hnm
    all_goals first
      | (subst hy; rw [readSortTy_int] at hy'; cases hy'; rfl)
      | (obtain ⟨q', -, hy⟩ := hy; split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
         subst hy
         rw [readSortTy_ref] at hy'
         simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy'
         obtain ⟨a', ha', b', -, rfl⟩ := hy'
         rw [readSortTy_int] at ha'; cases ha'; rfl)
      | (obtain ⟨a, ha, a1, hpa, q', -, hy⟩ := hy; split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
         subst hy
         rw [readSortTy_ref] at hy'
         simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy'
         obtain ⟨a', ha', b', -, rfl⟩ := hy'
         rw [piParamTy_eq hpa]
         exact (hUe 98 _ _ _ ha ha' : erase _ = erase _))
      | (obtain ⟨a, ha, a1, hpa, rfl⟩ := hy; rw [piParamTy_eq hpa]
         exact (hUe 99 _ _ _ ha hy' : erase _ = erase _))

/-- Of a type of function values, `plainTy` is the erasure. -/
def isArrowTy : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | _ => false

theorem plainTy_eq_erase {T : Ty} (h : isArrowTy T = true) : plainTy T = erase T := by
  cases T <;> simp_all [isArrowTy, plainTy, erase]

theorem varTy_arrow {T : Ty} (h : isArrowTy T = true) : varTy T = plainTy T := by
  cases T <;> simp_all [isArrowTy, varTy]

theorem fpSortTy_isArrow {s : Sexp} {T : Ty} (h : fpSortTy s = some T) : isArrowTy T = false := by
  unfold fpSortTy at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- `readSortTy` reads only sorts `(-> ...)` as types of function values. -/
theorem readSortTy_arrow {c : Ctx} {B : List String} {n : Nat} {s : Sexp} {T : Ty}
    (h : readSortTy c B n s = some T) (hT : isArrowTy T = true) :
    ∃ xs, s = .expr (.atom "->" :: xs) := by
  cases n with
  | zero => simp [readSortTy] at h
  | succ n =>
    unfold readSortTy at h
    simp only at h
    split at h
    all_goals first
      | exact ⟨_, rfl⟩
      | (exfalso; revert h hT; cases T <;> simp [isArrowTy, bind, pure, Option.bind_eq_some_iff] <;>
          intros <;> (repeat' split) <;> (try simp_all [Option.bind_eq_some_iff]) <;>
          (intro hh; first
            | (have := fpSortTy_isArrow hh; simp [isArrowTy] at this)
            | (subst hh; have := fpSortTy_isArrow ‹fpSortTy _ = some _›; simp [isArrowTy] at this)))

theorem readPiSort_isArrow {c : Ctx} {outs : List Id} {s : Sexp} {T : Ty}
    (h : readPiSort c outs s = some T) : isArrowTy T = true := by
  unfold readPiSort at h
  split at h
  case h_2 => cases h
  dsimp only at h
  split at h
  case h_2 => simp at h
  simp only [bind, Option.bind_eq_some_iff, Option.bind_some] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  case h_2 => cases h
  split at h
  case isFalse => cases h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- A type that `readPiSort` reads agrees under `varTy` with the one of `readSortTy`. -/
theorem varTy_readPiSort {c : Ctx} {outs : List Id} {s : Sexp} {T R0 : Ty}
    (h : readPiSort c outs s = some T) (h0 : readSortTy c [] 100 s = some R0) (hR : isArrowTy R0 = true) :
    varTy T = plainTy R0 := by
  rw [varTy_arrow (readPiSort_isArrow h), plainTy_eq_erase (readPiSort_isArrow h), plainTy_eq_erase hR]
  exact readPiSort_erase h h0

/-- What `readVarFunTy` reads a variable as: at a type of function values whose `varTy` is `plainTy` of
the type that `readSortTy` reads its sort as, without its refinements. -/
theorem readVarFunTy_some {c : Ctx} {extEqs : Bool} {intVars : List Id} {funTys : List (Id × Ty)}
    {x x' : Id} {s : Sexp} {T' : Ty} (h : readVarFunTy c extEqs intVars funTys (x, s) = some (x', T')) :
    x' = x ∧ ∃ R0, readSortTy c [] 100 (peelRefs 100 s).1 = some R0 ∧ isArrowTy R0 = true ∧
      varTy T' = plainTy R0 := by
  unfold readVarFunTy at h
  simp only at h
  split at h
  · rename_i Ts U _ hr
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, _, hr, rfl, rfl⟩
    · split at h
      · simp only [Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, _, hr, rfl, rfl⟩
      · simp only [Option.orElse_none, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨P, hP, rfl, rfl⟩ := h
        exact ⟨rfl, _, hr, rfl, varTy_readPiSort hP hr rfl⟩
  · rename_i ps U _ hr
    cases hP : readPiSort c intVars (peelRefs 100 s).1 with
    | some P =>
      simp only [hP, Option.map_some, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, _, hr, rfl, varTy_readPiSort hP hr rfl⟩
    | none =>
      simp only [hP, Option.map_none, Option.orElse_none] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, _, hr, rfl, rfl⟩
      · cases h
  · cases h

theorem peelRefs_cases (n : Nat) (s : Sexp) :
    (peelRefs (n + 1) s).1 = s ∨ ∃ base y p, s = .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] ∧
      (peelRefs (n + 1) s).1 = (peelRefs n base).1 := by
  by_cases h : ∃ base y p, s = .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]
  · obtain ⟨base, y, p, rfl⟩ := h
    refine .inr ⟨base, y, p, rfl, ?_⟩
    conv => lhs; unfold peelRefs
    simp only
  · left
    unfold peelRefs
    split
    · exact absurd ⟨_, _, _, rfl⟩ h
    · rfl

theorem readSortTy_ref_cases (c : Ctx) (B : List String) (k : Nat) (base : Sexp) (y : String) (p : Sexp) :
    readSortTy c B (k + 1) (.expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]) = none ∨
      ∃ y' B' p', readSortTy c B (k + 1) (.expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]) =
        some (.RefinementType y' B' p') := by
  rw [readSortTy_ref]
  cases readSortTy c B k base <;> cases readPred c (readSortTy c B k) p <;> simp [bind, pure]

/-- The type at which `readVar` reads a variable whose sort, without its refinements, is read as a type
of function values, where `rv` is the list of `readRefinedVar` at the variable. -/
theorem readVar_arrow {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {extEqs : Bool}
    {outs : List Id} {x x'' : Id} {s : Sexp} {T R0 : Ty}
    (hv : readVar c t rv (x, s) = .ok (x'', T))
    (hrv : rv.lookup x = (readRefinedVar c t extEqs outs (x, s)).map Prod.snd)
    (h0 : readSortTy c [] 100 (peelRefs 100 s).1 = some R0) (hR : isArrowTy R0 = true) :
    T = plainTy R0 := by
  obtain ⟨xs, hxs⟩ := readSortTy_arrow h0 hR
  rcases peelRefs_cases 99 s with hs | ⟨base, y, p, rfl, hs⟩
  · rw [hs] at hxs h0
    subst hxs
    have hn : readRefinedVar c t extEqs outs (x, .expr (.atom "->" :: xs)) = none := by
      simp [readRefinedVar, varRefs]
    rw [hn] at hrv
    unfold readVar at hv
    simp [primTy, hrv, h0] at hv
    cases R0 <;> simp only [isArrowTy, reduceCtorEq] at hR <;>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv <;> exact hv.2.symm
  · have hpb : primTy base = none := by
      rcases peelRefs_cases 98 base with hb | ⟨b2, y2, p2, rfl, -⟩
      · rw [hs, hb] at hxs; subst hxs; simp [primTy]
      · simp [primTy]
    obtain ⟨rs, hpr⟩ : ∃ rs, peelRefs 100 (.expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]) =
        (.expr (.atom "->" :: xs), rs) := ⟨_, Prod.ext hxs rfl⟩
    rw [hpr] at h0
    simp only at h0
    unfold readRefinedVar at hrv
    simp only [varRefs, hpb, hpr] at hrv
    simp [primTy, h0] at hrv
    unfold readVar at hv
    simp [primTy] at hv
    cases R0 <;> simp only [isArrowTy, reduceCtorEq] at hR
    all_goals
      cases hl : rv.lookup x with
      | some q =>
        rw [hl] at hrv hv
        obtain ⟨T0, e0⟩ := q
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨-, rfl⟩ := hv
        simp only [Option.map_some] at hrv
        have h := hrv.symm
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, -, h, -⟩ := h
        exact h.symm
      | none =>
        rw [hl] at hv
        rcases readSortTy_ref_cases c [] 99 base y p with hr | ⟨y', B', p', hr⟩ <;>
          simp [hr, uninterpTy, throw, throwThe, MonadExceptOf.throw] at hv

/-- The types of sorts that `readVar` reads from the list of refined variables or from `readSortTy`. -/
def isCompound : Ty → Bool
  | .SetType _ | .SigmaType _ _ | .RefinementType _ _ _ | .FunctionType _ _ | .PiType _ _ => true
  | _ => false

/-- What `readVar` reads a variable at, where it isn't in the list of refined variables and
`readSortTy` reads its sort `s` as the compound type `R`. -/
def readVarAt (t : Table) (s : Sexp) : Ty → Option Ty
  | .SetType A => some (.SetType A)
  | .FunctionType Ts U => some (plainTy (.FunctionType Ts U))
  | .PiType ps U => some (plainTy (.PiType ps U))
  | .SigmaType ps U => some (sigComp (.SigmaType ps U))
  | _ => uninterpTy t s

theorem primTy_readSortTy {c : Ctx} {B : List String} {k : Nat} {s : Sexp} {T : Ty}
    (h : primTy s = some T) : readSortTy c B (k + 1) s = some T ∧ isCompound T = false := by
  unfold primTy at h
  split at h <;> (try split at h) <;> cases h
  all_goals simp_all [readSortTy, isCompound]

set_option linter.unusedTactic false in
/-- Where `readSortTy` reads the sort of a variable as a compound type, `readVar` reads it at the type
that the list of refined variables gives it, or else at `readVarAt`. -/
theorem readVar_compound {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {x x'' : Id} {s : Sexp}
    {T R : Ty} (hv : readVar c t rv (x, s) = .ok (x'', T)) (h0 : readSortTy c [] 100 s = some R)
    (hc : isCompound R = true) :
    x'' = x ∧ ((∃ e, rv.lookup x = some (T, e)) ∨ (rv.lookup x = none ∧ readVarAt t s R = some T)) := by
  unfold readVar at hv
  simp only at hv
  split at hv
  case h_1 T0 _ hp =>
    obtain ⟨h1, h2⟩ := primTy_readSortTy (c := c) (B := []) (k := 99) hp
    rw [h1, Option.some.injEq] at h0
    subst h0
    rw [h2] at hc
    cases hc
  case h_11 =>
    simp only [pure, Except.pure] at hv
    cases hl : rv.lookup x with
    | some q =>
      obtain ⟨T0, e0⟩ := q
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨rfl, .inl ⟨e0, rfl⟩⟩
    | none =>
      simp only [hl, h0] at hv
      refine ⟨?_, .inr ⟨rfl, ?_⟩⟩ <;>
      cases R <;> simp only [isCompound, reduceCtorEq] at hc <;> (try simp only [readVarAt]) <;>
        (try split at hv) <;> (try simp_all [throw, throwThe, MonadExceptOf.throw]) <;>
        (revert hv; cases uninterpTy t _ <;> simp <;> intro h _ <;> exact h.symm)
  all_goals
    exfalso
    simp [readSortTy, fpSortTy] at h0
  all_goals first
    | (subst h0; simp [isCompound] at hc)
    | (split at h0 <;> (try split at h0) <;> simp only [Option.some.injEq, reduceCtorEq] at h0 <;>
        subst h0 <;> simp [isCompound] at hc)

/-- Where `readSigVarTy` records the dependent tuple of a variable, `readVar` reads the variable at its
`varTy`. -/
theorem readSigVarTy_agree {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {x x' x'' : Id}
    {s : Sexp} {T T' : Ty} (h : readSigVarTy c rv (x, s) = some (x', T'))
    (hv : readVar c t rv (x, s) = .ok (x'', T)) : varTy T' = T := by
  unfold readSigVarTy at h
  simp only at h
  split at h
  · rename_i ps U _ h0
    split at h
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      obtain ⟨-, ⟨e, hl⟩ | ⟨-, hT⟩⟩ := readVar_compound hv h0 rfl
      · rw [hl] at hall
        simp only [Option.all_some] at hall
        exact Inox.Lowered.tyEq_eq _ _ _ hall
      · simp only [readVarAt, Option.some.injEq] at hT
        exact hT
    · cases h
  · cases h

/-- Where `readSetVarTy` records the set type of a variable, `readVar` reads the variable at its
`varTy`. -/
theorem readSetVarTy_agree {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {x x' x'' : Id}
    {s : Sexp} {T T' : Ty} (h : readSetVarTy c rv (x, s) = some (x', T'))
    (hv : readVar c t rv (x, s) = .ok (x'', T)) : varTy T' = T := by
  unfold readSetVarTy at h
  simp only at h
  split at h
  · rename_i T0 _ A hl h0
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨-, ⟨e, hl'⟩ | ⟨hn, -⟩⟩ := readVar_compound hv h0 rfl
      · rw [hl, Option.some.injEq, Prod.mk.injEq] at hl'
        rw [← hl'.1]
        exact Inox.Lowered.tyEq_eq _ _ _ hc.1
      · rw [hl] at hn
        cases hn
    · cases h
  · cases h

/-- Where `readRefVarTy` records the refined type of a variable, `readVar` reads the variable at its
`varTy`. -/
theorem readRefVarTy_agree {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {x x' x'' : Id}
    {s : Sexp} {T T' : Ty} (h : readRefVarTy c rv (x, s) = some (x', T'))
    (hv : readVar c t rv (x, s) = .ok (x'', T)) : varTy T' = T := by
  unfold readRefVarTy at h
  simp only at h
  split at h
  · rename_i T0 _ y B p hl h0
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      have hT0 : T = T0 := by
        unfold readRefSort at h0
        cases hs : readSortTy c [] 100 s with
        | some R =>
          rw [hs, Option.orElse_some, Option.some.injEq] at h0
          subst h0
          obtain ⟨-, ⟨e, hl'⟩ | ⟨hn, -⟩⟩ := readVar_compound hv hs rfl
          · rw [hl, Option.some.injEq, Prod.mk.injEq] at hl'
            exact hl'.1.symm
          · rw [hl] at hn
            cases hn
        | none =>
          rw [hs, Option.orElse_none] at h0
          split at h0
          · unfold readVar at hv
            simp [primTy, hl] at hv
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
            exact hv.2.symm
          · cases h0
      rw [hT0]
      exact Inox.Lowered.tyEq_eq _ _ _ hc.1.1
    · cases h
  · cases h

/-- Where `readVarFunTy` records the type of a variable of function values, `readVar` reads the variable
at its `varTy`, where `rv` is the list of `readRefinedVar` at the variable. -/
theorem readVarFunTy_agree {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {extEqs : Bool}
    {outs : List Id} {intVars : List Id} {funTys : List (Id × Ty)} {x x' x'' : Id} {s : Sexp} {T T' : Ty}
    (h : readVarFunTy c extEqs intVars funTys (x, s) = some (x', T'))
    (hv : readVar c t rv (x, s) = .ok (x'', T))
    (hrv : rv.lookup x = (readRefinedVar c t extEqs outs (x, s)).map Prod.snd) : varTy T' = T := by
  obtain ⟨-, R0, h0, hR, he⟩ := readVarFunTy_some h
  rw [he, readVar_arrow hv hrv h0 hR]

set_option linter.unusedTactic false in
/-- `readUnintFunTy` reads an uninterpreted function with parameters at a type of function values. -/
theorem readUnintFunTy_some {certificate : Sexp} {t : Table} {c : Ctx} {f f' : Id} {ps : List Sexp}
    {ret : Sexp} {T : Ty} (h : readUnintFunTy certificate t c (f, ps, ret) = .ok (some (f', T))) :
    f' = f ∧ ps ≠ [] ∧ isArrowTy T = true := by
  unfold readUnintFunTy at h
  simp only at h
  split at h
  · simp [pure, Except.pure] at h
  · rename_i hps
    refine ⟨?_, fun he => by simp [he] at hps, ?_⟩ <;>
    · simp only [bind, Except.bind, orThrow, pure, Except.pure] at h
      (repeat' split at h) <;> simp_all [throw, throwThe, MonadExceptOf.throw, isArrowTy] <;>
        (obtain ⟨h1, h2⟩ := h; first | exact h1.symm | (subst h2; rfl))

/-! ## Over the lists of the variables -/

theorem except_mapM_forall₂ {ε α β : Type} {f : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → List.Forall₂ (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h
      · rename_i zs hzs
        simp only [Except.ok.injEq] at h
        subst h
        exact .cons hy (except_mapM_forall₂ hzs)

theorem except_filterMapM_loop {ε α β : Type} {f : α → Except ε (Option β)} :
    ∀ {as : List α} {bs r : List β}, List.filterMapM.loop f as bs = .ok r →
      ∀ p ∈ r, p ∈ bs ∨ ∃ a ∈ as, f a = .ok (some p)
  | [], bs, r, h, p, hp => by
    simp only [List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .inl (List.mem_reverse.1 hp)
  | a :: as, bs, r, h, p, hp => by
    simp only [List.filterMapM.loop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      cases o with
      | none =>
        rcases except_filterMapM_loop h p hp with h1 | ⟨a', ha', h2⟩
        · exact .inl h1
        · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h2⟩
      | some b =>
        rcases except_filterMapM_loop h p hp with h1 | ⟨a', ha', h2⟩
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inr ⟨a, List.mem_cons_self, ho⟩
          · exact .inl h1
        · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h2⟩

theorem except_filterMapM_mem {ε α β : Type} {f : α → Except ε (Option β)} {as : List α} {r : List β}
    (h : as.filterMapM f = .ok r) : ∀ p ∈ r, ∃ a ∈ as, f a = .ok (some p) := fun p hp =>
  (except_filterMapM_loop h p hp).resolve_left (by simp)

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem nodup_keys_eq {α β : Type} {l : List (α × β)} (hn : (l.map (·.1)).Nodup) :
    ∀ {a : α} {b b' : β}, (a, b) ∈ l → (a, b') ∈ l → b = b' := by
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons q l ih =>
    intro a b b' h h'
    rw [List.map_cons] at hn
    obtain ⟨hq, hn⟩ := List.nodup_cons.1 hn
    simp only [List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [← h] at h'; cases h'; rfl
    · exact absurd (List.mem_map.2 ⟨_, h', by rw [← h]⟩) hq
    · exact absurd (List.mem_map.2 ⟨_, h, by rw [← h']⟩) hq
    · exact ih hn h h'

theorem readVar_fst {c : Ctx} {t : Table} {rv : List (String × Ty × Expr)} {x x' : Id} {s : Sexp} {T : Ty}
    (h : readVar c t rv (x, s) = .ok (x', T)) : x' = x := by
  unfold readVar at h
  simp only at h
  (repeat' split at h) <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem readRefinedVar_fst {c : Ctx} {t : Table} {extEqs : Bool} {outs : List Id} {x x' : Id} {s : Sexp} {T : Ty}
    {e : Expr} (h : readRefinedVar c t extEqs outs (x, s) = some (x', T, e)) : x' = x := by
  unfold readRefinedVar at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

theorem readSigVarTy_fst {c : Ctx} {rv : List (String × Ty × Expr)} {x x' : Id} {s : Sexp} {T : Ty}
    (h : readSigVarTy c rv (x, s) = some (x', T)) : x' = x := by
  unfold readSigVarTy at h
  simp only at h
  (repeat' split at h) <;> simp_all

theorem readSetVarTy_fst {c : Ctx} {rv : List (String × Ty × Expr)} {x x' : Id} {s : Sexp} {T : Ty}
    (h : readSetVarTy c rv (x, s) = some (x', T)) : x' = x := by
  unfold readSetVarTy at h
  simp only at h
  (repeat' split at h) <;> simp_all

theorem readRefVarTy_fst {c : Ctx} {rv : List (String × Ty × Expr)} {x x' : Id} {s : Sexp} {T : Ty}
    (h : readRefVarTy c rv (x, s) = some (x', T)) : x' = x := by
  unfold readRefVarTy at h
  simp only at h
  (repeat' split at h) <;> simp_all

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hxy h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, h'⟩ := forall₂_mem_right h y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

theorem nodup_keys_inj {α β : Type} {l : List (α × β)} (hn : (l.map (·.1)).Nodup) {p q : α × β}
    (hp : p ∈ l) (hq : q ∈ l) (h : p.1 = q.1) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only at h
  subst h
  rw [nodup_keys_eq hn hp hq]

/-- Of a list of distinct names, the list of the readings `f` that keep the names maps each name to
its reading. -/
theorem lookup_filterMap {α β γ : Type} [BEq α] [LawfulBEq α] {f : α × β → Option (α × γ)}
    (hf : ∀ {a a' b c}, f (a, b) = some (a', c) → a' = a) {l : List (α × β)}
    (hl : ∀ {p q}, p ∈ l → q ∈ l → p.1 = q.1 → p = q) {x : α} {s : β} (hx : (x, s) ∈ l) :
    (l.filterMap f).lookup x = (f (x, s)).map Prod.snd := by
  have key : ∀ b, (l.filterMap f).lookup x = some b → f (x, s) = some (x, b) := by
    intro b hb
    obtain ⟨⟨y, s'⟩, hy, hfy⟩ := List.mem_filterMap.1 (lookup_mem' hb)
    have := hf hfy
    subst this
    rw [hl hx hy rfl]
    exact hfy
  cases h : f (x, s) with
  | none =>
    cases hb : (l.filterMap f).lookup x with
    | none => rfl
    | some b => rw [key b hb] at h; cases h
  | some r =>
    obtain ⟨x', b⟩ := r
    have := hf h
    subst this
    have hm : (x', b) ∈ l.filterMap f := List.mem_filterMap.2 ⟨_, hx, h⟩
    cases hb : (l.filterMap f).lookup x' with
    | none =>
      rw [List.lookup_eq_none_iff] at hb
      have := hb _ hm
      simp at this
    | some b' =>
      have := key b' hb
      rw [h] at this
      cases this
      rfl

theorem mem_readUnintVars {unints : List (String × List Sexp × Sexp)} {x : String} {s : Sexp}
    (h : (x, s) ∈ readUnintVars unints) : (x, [], s) ∈ unints := by
  obtain ⟨⟨f, ps, ret⟩, hq, hf⟩ := List.mem_filterMap.1 h
  unfold readUnintVar at hf
  simp only at hf
  split at hf
  · rename_i he
    simp only [List.isEmpty_iff] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    subst he
    exact hq
  · cases hf

/-- `ReadsVars` over the lists of the types of the variables that `readInputKindsRaw` reads, where the
names of the variables that the input declares and of its uninterpreted functions are distinct. -/
theorem readsVars_lists {certificate : Sexp} {t : Table} {c : Ctx} {extEqs : Bool} {intVars : List Id}
    {declared : List (String × Sexp)} {unints : List (String × List Sexp × Sexp)}
    {funTys vars : List (Id × Ty)}
    (hK : (declared.map (·.1) ++ unints.map (·.1)).Nodup)
    (hu : readUnintFunTys certificate t c unints = .ok funTys)
    (hv : readVars c t (readRefinedVars c t extEqs declared) (declared ++ readUnintVars unints) =
      .ok vars) :
    ∀ x T T', (x, T) ∈ vars ++ funTys.map (fun (f, T) => (f, plainTy T)) →
      ((funTys ++ readVarFunTys c extEqs intVars funTys declared ++
          readSigVarTys c (readRefinedVars c t extEqs declared) (declared ++ readUnintVars unints) ++
          readSetVarTys c (readRefinedVars c t extEqs declared) declared ++
          readRefVarTys c (readRefinedVars c t extEqs declared) declared).filter
        fun (_, T) => !Inox.Lowered.tyEq 100 (varTy T) T).lookup x = some T' → varTy T' = T := by
  rw [List.nodup_append] at hK
  obtain ⟨hD, hU, hDU⟩ := hK
  have P1 : ∀ {p q}, p ∈ declared → q ∈ declared → p.1 = q.1 → p = q := nodup_keys_inj hD
  have P2 : ∀ {p q : String × List Sexp × Sexp}, p ∈ unints → q ∈ unints → p.1 = q.1 → p = q :=
    fun hp hq h => nodup_keys_inj hU hp hq h
  have P3 : ∀ {p q}, p ∈ declared → q ∈ unints → p.1 ≠ q.1 := fun hp hq =>
    hDU _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
  set rv := readRefinedVars c t extEqs declared
  set ds := declared ++ readUnintVars unints
  -- the names of `ds` are distinct, and distinct from those of the uninterpreted functions with
  -- parameters
  have Pds : ∀ {p q}, p ∈ ds → q ∈ ds → p.1 = q.1 → p = q := by
    intro p q hp hq h
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    simp only at h
    subst h
    rcases List.mem_append.1 hp with hp | hp <;> rcases List.mem_append.1 hq with hq | hq
    · exact P1 hp hq rfl
    · exact absurd rfl (P3 hp (mem_readUnintVars hq))
    · exact absurd rfl (P3 hq (mem_readUnintVars hp))
    · have := P2 (mem_readUnintVars hp) (mem_readUnintVars hq) rfl
      simp only [Prod.mk.injEq] at this
      rw [this.2.2]
  have Pfun : ∀ {x s ps ret}, (x, s) ∈ ds → (x, ps, ret) ∈ unints → ps ≠ [] → False := by
    intro x s ps ret hp hq hps
    rcases List.mem_append.1 hp with hp | hp
    · exact P3 hp hq rfl
    · have := P2 (mem_readUnintVars hp) hq rfl
      simp only [Prod.mk.injEq] at this
      exact hps this.2.1.symm
  have hrv : ∀ {x s}, (x, s) ∈ declared →
      rv.lookup x = (readRefinedVar c t extEqs (declared.map Prod.fst) (x, s)).map Prod.snd :=
    fun hx => lookup_filterMap readRefinedVar_fst P1 hx
  have hfun : ∀ {x T}, (x, T) ∈ funTys → ∃ ps ret, (x, ps, ret) ∈ unints ∧ ps ≠ [] ∧
      readUnintFunTy certificate t c (x, ps, ret) = .ok (some (x, T)) := by
    intro x T h
    obtain ⟨⟨f, ps, ret⟩, hq, hf⟩ := except_filterMapM_mem hu _ h
    obtain ⟨rfl, hps, -⟩ := readUnintFunTy_some hf
    exact ⟨ps, ret, hq, hps, hf⟩
  have hds : ∀ {x T}, (x, T) ∈ vars → ∃ s, (x, s) ∈ ds ∧ readVar c t rv (x, s) = .ok (x, T) := by
    intro x T h
    obtain ⟨⟨y, s⟩, hy, hr⟩ := forall₂_mem_right (except_mapM_forall₂ hv) _ h
    have := readVar_fst hr
    subst this
    exact ⟨s, hy, hr⟩
  intro x T T' hx hl
  have hm := (List.mem_filter.1 (lookup_mem' hl)).1
  simp only [List.mem_append] at hm
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨s, hs, hr⟩ := hds hx
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · obtain ⟨ps, ret, hq, hps, -⟩ := hfun hm
      exact (Pfun hs hq hps).elim
    · obtain ⟨⟨y, s'⟩, hy, hf⟩ := List.mem_filterMap.1 hm
      obtain ⟨rfl, -⟩ := readVarFunTy_some hf
      have := Pds hs (List.mem_append_left _ hy) rfl
      simp only [Prod.mk.injEq, true_and] at this
      subst this
      exact readVarFunTy_agree hf hr (hrv hy)
    · obtain ⟨⟨y, s'⟩, hy, hf⟩ := List.mem_filterMap.1 hm
      have := readSigVarTy_fst hf
      subst this
      have := Pds hs hy rfl
      simp only [Prod.mk.injEq, true_and] at this
      subst this
      exact readSigVarTy_agree hf hr
    · obtain ⟨⟨y, s'⟩, hy, hf⟩ := List.mem_filterMap.1 hm
      have := readSetVarTy_fst hf
      subst this
      have := Pds hs (List.mem_append_left _ hy) rfl
      simp only [Prod.mk.injEq, true_and] at this
      subst this
      exact readSetVarTy_agree hf hr
    · obtain ⟨⟨y, s'⟩, hy, hf⟩ := List.mem_filterMap.1 hm
      have := readRefVarTy_fst hf
      subst this
      have := Pds hs (List.mem_append_left _ hy) rfl
      simp only [Prod.mk.injEq, true_and] at this
      subst this
      exact readRefVarTy_agree hf hr
  · obtain ⟨⟨f, T0⟩, h0, he⟩ := List.mem_map.1 hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨ps, ret, hq, hps, hf0⟩ := hfun h0
    rcases hm with (((hm | hm) | hm) | hm) | hm
    · obtain ⟨ps', ret', hq', -, hf⟩ := hfun hm
      have := P2 hq hq' rfl
      simp only [Prod.mk.injEq] at this
      obtain ⟨-, rfl, rfl⟩ := this
      rw [hf0] at hf
      cases hf
      exact varTy_arrow (readUnintFunTy_some hf0).2.2
    all_goals
      obtain ⟨⟨y, s'⟩, hy, hf⟩ := List.mem_filterMap.1 hm
      first
        | (obtain ⟨rfl, -⟩ := readVarFunTy_some hf
           exact (Pfun (List.mem_append_left _ hy) hq hps).elim)
        | (have := readSigVarTy_fst hf; subst this; exact (Pfun hy hq hps).elim)
        | (have := readSetVarTy_fst hf; subst this
           exact (Pfun (List.mem_append_left _ hy) hq hps).elim)
        | (have := readRefVarTy_fst hf; subst this
           exact (Pfun (List.mem_append_left _ hy) hq hps).elim)

/-! ## Of `readInput` -/

theorem except_bind_ok' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem InputRead.withLoose_vars (R : InputRead) : R.withLoose.vars = R.vars := by
  unfold InputRead.withLoose; split <;> rfl

theorem InputRead.withLoose_funTys (R : InputRead) : R.withLoose.funTys = R.funTys := by
  unfold InputRead.withLoose; split <;> rfl

set_option maxHeartbeats 0 in
theorem readInputKindsRaw_vars {certificate0 : Sexp} {R : InputRead} {sigsAt : SigsAt}
    {simps : List (Expr × List Inox.Simplified.Step)} (h : readInputKindsRaw certificate0 = .ok (R, sigsAt, simps)) :
    ∃ t c extEqs intVars funTys vars,
      readUnintFunTys (inputCertificate certificate0) t c (inputUnints certificate0) = .ok funTys ∧
      readVars c t (readRefinedVars c t extEqs (inputDeclared certificate0))
        (inputDeclared certificate0 ++ readUnintVars (inputUnints certificate0)) = .ok vars ∧
      R.vars = vars ++ funTys.map (fun (f, T) => (f, plainTy T)) ∧
      R.funTys = (funTys ++ readVarFunTys c extEqs intVars funTys (inputDeclared certificate0) ++
          readSigVarTys c (readRefinedVars c t extEqs (inputDeclared certificate0))
            (inputDeclared certificate0 ++ readUnintVars (inputUnints certificate0)) ++
          readSetVarTys c (readRefinedVars c t extEqs (inputDeclared certificate0)) (inputDeclared certificate0) ++
          readRefVarTys c (readRefinedVars c t extEqs (inputDeclared certificate0)) (inputDeclared certificate0)).filter
        fun (_, T) => !Inox.Lowered.tyEq 100 (varTy T) T := by
  unfold readInputKindsRaw at h
  simp only [] at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [except_bind_ok'] at h
    obtain ⟨_, h, -⟩ := h
    cases h
  rw [except_bind_ok'] at h
  obtain ⟨read, -, h⟩ := h
  rw [except_bind_ok'] at h
  obtain ⟨sigs, -, h⟩ := h
  rw [except_bind_ok'] at h
  obtain ⟨invFuns, -, h⟩ := h
  rw [except_bind_ok'] at h
  obtain ⟨query, -, h⟩ := h
  rw [except_bind_ok'] at h
  obtain ⟨funTys, hu, h⟩ := h
  rw [except_bind_ok'] at h
  obtain ⟨vars, hv, h⟩ := h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · rw [except_bind_ok'] at h
    obtain ⟨_, h, -⟩ := h
    cases h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  exact ⟨_, _, _, _, funTys, vars, hu, hv, InputRead.withLoose_vars _, InputRead.withLoose_funTys _⟩

/-- `readInputKinds` and `readInput` keep the variables and the types that `readInputKindsRaw` records of
them. -/
theorem readInput_vars {certificate : Sexp} {setKinds genData propSteps : Bool} {R : InputRead}
    (h : readInput certificate setKinds genData propSteps = .ok R) :
    ∃ R0 sigsAt simps, readInputKindsRaw certificate = .ok (R0, sigsAt, simps) ∧
      R.vars = R0.vars ∧ R.funTys = R0.funTys := by
  unfold readInput readInputKinds at h
  cases e : readInputKindsRaw certificate with
  | error _ => rw [e] at h; cases h
  | ok a =>
    obtain ⟨R0, sigsAt, simps⟩ := a
    refine ⟨R0, sigsAt, simps, rfl, ?_⟩
    rw [e] at h
    simp only [Except.map, bind, Except.bind] at h
    split at h
    · split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        split <;> exact ⟨rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      split <;> exact ⟨rfl, rfl⟩

/-- The reader reads each variable whose declared type it records at the type `varTy` of that type,
where the names of the variables that the symbols of the printed input declare and of its
uninterpreted functions are distinct. -/
theorem readInput_readsVars {certificate : Sexp} {setKinds genData propSteps : Bool} {R : InputRead}
    (hK : ((inputDeclared certificate).map (·.1) ++ (inputUnints certificate).map (·.1)).Nodup)
    (h : readInput certificate setKinds genData propSteps = .ok R) : R.ReadsVars := by
  obtain ⟨R0, sigsAt, simps, h0, hv, hf⟩ := readInput_vars h
  obtain ⟨t, c, extEqs, intVars, funTys, vars, hu, hvs, hR0v, hR0f⟩ := readInputKindsRaw_vars h0
  intro x T T' hx hl
  rw [hv, hR0v] at hx
  rw [hf, hR0f] at hl
  exact readsVars_lists hK hu hvs x T T' hx hl

end Inox.Joined
