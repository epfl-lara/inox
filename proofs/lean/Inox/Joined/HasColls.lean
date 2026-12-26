/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Distinct
import all Inox.Semantics

@[expose] public section

/-!
# What holds of the sets and maps that a value consists of
`HasColls C v` holds when `C` holds of the elements of every set and of the keys of every map that
`v` consists of, but for what its function values capture.
-/

namespace Inox.Joined
open Inox.Semantics

/-- What holds of the elements of every set, and of the keys of every map, that a value consists of,
but for what function values capture. -/
inductive HasColls (C : List Value → Prop) : Value → Prop where
  | tuple {xs : List Value} (h : ∀ x ∈ xs, HasColls C x) : HasColls C (.TupleV xs)
  | adt {c : Id} {t : List Ty} {xs : List Value} (h : ∀ x ∈ xs, HasColls C x) : HasColls C (.ADTV c t xs)
  | set {t : Ty} {xs : List Value} (hc : C xs) (h : ∀ x ∈ xs, HasColls C x) : HasColls C (.SetV t xs)
  | map {k t : Ty} {xs : List MapEntry} {d : Value} (hc : C (map_keys xs))
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → HasColls C a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → HasColls C b) (hd : HasColls C d) :
      HasColls C (.MapV k t xs d)
  | other {v : Value} (ht : ∀ xs, v ≠ .TupleV xs) (ha : ∀ c t xs, v ≠ .ADTV c t xs)
      (hs : ∀ t xs, v ≠ .SetV t xs) (hm : ∀ k t xs d, v ≠ .MapV k t xs d) : HasColls C v

/-- `HasColls`, where nothing is asked. -/
theorem hasColls_true : ∀ v : Value, HasColls (fun _ => True) v
  | .TupleV xs => .tuple fun x hx => have := List.sizeOf_lt_of_mem hx; hasColls_true x
  | .ADTV _ _ xs => .adt fun x hx => have := List.sizeOf_lt_of_mem hx; hasColls_true x
  | .SetV _ xs => .set trivial fun x hx => have := List.sizeOf_lt_of_mem hx; hasColls_true x
  | .MapV _ _ xs d => .map trivial (fun a b h => by
      have := List.sizeOf_lt_of_mem h
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact hasColls_true a) (fun a b h => by
      have := List.sizeOf_lt_of_mem h
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact hasColls_true b) (hasColls_true d)
  | .IntV _ | .BoolV _ | .UnitV | .RealV _ _ | .StringV _ | .CharV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .BagV _ _ | .ClosureV _ _ _ | .PropV _ _ =>
    .other (by simp) (by simp) (by simp) (by simp)
termination_by v => sizeOf v
decreasing_by all_goals first
  | decreasing_tactic
  | (simp_wf; simp only [MapEntry.MapEntry.sizeOf_spec] at *; omega)

theorem HasColls.tuple_inv {C : List Value → Prop} {xs : List Value} (h : HasColls C (.TupleV xs)) :
    ∀ x ∈ xs, HasColls C x := by
  cases h with
  | tuple h => exact h
  | other ht => exact absurd rfl (ht _)

theorem HasColls.adt_inv {C : List Value → Prop} {c : Id} {t : List Ty} {xs : List Value}
    (h : HasColls C (.ADTV c t xs)) : ∀ x ∈ xs, HasColls C x := by
  cases h with
  | adt h => exact h
  | other _ ha => exact absurd rfl (ha _ _ _)

theorem HasColls.set_inv {C : List Value → Prop} {t : Ty} {xs : List Value} (h : HasColls C (.SetV t xs)) :
    C xs ∧ ∀ x ∈ xs, HasColls C x := by
  cases h with
  | set hc h => exact ⟨hc, h⟩
  | other _ _ hs => exact absurd rfl (hs _ _)

theorem HasColls.map_inv {C : List Value → Prop} {k t : Ty} {xs : List MapEntry} {d : Value}
    (h : HasColls C (.MapV k t xs d)) : C (map_keys xs) ∧
      (∀ a b, MapEntry.MapEntry a b ∈ xs → HasColls C a ∧ HasColls C b) ∧ HasColls C d := by
  cases h with
  | map hc hk hw hd => exact ⟨hc, fun a b h => ⟨hk a b h, hw a b h⟩, hd⟩
  | other _ _ _ hm => exact absurd rfl (hm _ _ _ _)

open Inox.Lowered in
/-- A value of a kind under `Cd` is of it under `Cd'`, where `Cd'` has the function values and the
data of `Cd`, and `Cd'.coll` holds of the sets and maps that the value consists of. -/
theorem has_of_colls {T : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    (hcode : ∀ g v, Cd g v → Cd' g v) (hdata : ∀ v, Cd.data v → Cd'.data v) {k : LK} {v : Value}
    (h : Has T Cd k v) (hc : HasColls Cd'.coll v) : Has T Cd' k v := by
  induction h with
  | int n => exact .int n
  | prim hp => exact .prim hp
  | any x => exact .any x
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih1 ih2 =>
    exact .tupleCons (ih1 (hc.tuple_inv _ (.head _)))
      (ih2 (.tuple fun y hy => hc.tuple_inv y (.tail _ hy)))
  | data hk _ hv ih => exact .data hk (ih (.tuple hc.adt_inv)) (hdata _ hv)
  | code h => exact .code (hcode _ _ h)
  | wrap i => exact .wrap i
  | tupd _ ih => exact .tupd (ih hc)
  | bool b => exact .bool b
  | truth p env => exact .truth p env
  | mset _ hA hn _ ih =>
    exact .mset (fun x hx => ih x hx (hc.set_inv.2 x hx)) hA hn hc.set_inv.1
  | mmap _ _ _ hA hB hn _ ih1 ih2 ih3 =>
    obtain ⟨hk, hkw, hd⟩ := hc.map_inv
    exact .mmap (fun a b hab => ih1 a b hab (hkw a b hab).1) (fun a b hab => ih2 a b hab (hkw a b hab).2)
      (ih3 hd) hA hB hn hk
  | bv hb => exact .bv hb
  | char h => exact .char h
  | unit => exact .unit
  | real hr => exact .real hr
  | sbv hs => exact .sbv hs
  | fn h => exact .fn (hcode _ _ h)
  | fp hf hf' => exact .fp hf hf'
  | rm m => exact .rm m
  | str hs => exact .str hs

/-- What `Cd.coll` asks of a value, where it holds of the sets and maps that the value consists of. -/
theorem HasColls.collOf {Cd : Inox.Lowered.Vals} {v : Value} (h : HasColls Cd.coll v) : Cd.CollOf v := by
  cases h with
  | set hc => exact hc
  | map hc => exact hc
  | tuple | adt => trivial
  | other _ _ hs hm =>
    unfold Inox.Lowered.Vals.CollOf
    split
    · exact absurd rfl (hs _ _)
    · exact absurd rfl (hm _ _ _ _)
    · trivial

/-- `HasColls` is monotone in what it asks. -/
theorem HasColls.mono {C C' : List Value → Prop} (hC : ∀ xs, C xs → C' xs) {v : Value}
    (h : HasColls C v) : HasColls C' v := by
  induction h with
  | tuple _ ih => exact .tuple ih
  | adt _ ih => exact .adt ih
  | set hc _ ih => exact .set (hC _ hc) ih
  | map hc _ _ _ ihk ihw ihd => exact .map (hC _ hc) ihk ihw ihd
  | other ht ha hs hm => exact .other ht ha hs hm

end Inox.Joined
