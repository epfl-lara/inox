/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollDistinct
public import Inox.Joined.TypedEvalIn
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
# What is asked of collections only

`Ask.colls O P` asks of sets, bags and maps what `Ask.admitted O P` asks of them, that their elements
and keys are distinct and that bags have positive counts, and asks nothing of closures. So the
closures that evaluation makes are as it asks (`EvalAdmits`), and so are the collections that it makes,
also in a program `Pe` whose equality of values is that of `P` (`collsIn_colls`), such as one that
differs from `P` only in its interpretations where the equalities of the sorts call none.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- What `Ask.admitted` asks of sets, bags and maps, and nothing else. -/
def Ask.colls (O : Oracle) (P : Program) : Ask
  | .SetType T, v => Ask.admitted O P (.SetType T) v
  | .BagType T, v => Ask.admitted O P (.BagType T) v
  | .MapType K V, v => Ask.admitted O P (.MapType K V) v
  | _, _ => True

section
variable {O O' : Oracle} {P Pe : Program}

/-- `Ask.colls` asks less than `Ask.admitted`. -/
theorem Ask.colls_of_admitted {T : Ty} {v : Value} (h : Ask.admitted O P T v) : Ask.colls O P T v := by
  cases T <;> first | exact h | trivial

instance {s : Id} {tps : List Ty} {v : Value} : Asked (Ask.colls O P (.ADTType s tps) v) := ⟨trivial⟩

instance {Ts : List Ty} {U : Ty} {f : Value} : Asked (Ask.colls O P (.FunctionType Ts U) f) := ⟨trivial⟩

instance : DataFree (Ask.colls O P) := ⟨fun _ _ _ => trivial⟩

/-- Values that the semantics admits are as `Ask.colls` asks. -/
theorem TCVA.colls {T : Ty} {v : Value} (h : TCV O P T v) : TCVA (Ask.colls O P) P T v :=
  tcva_mono (fun _ _ => Ask.colls_of_admitted) h

/-- Nothing is asked of closures. -/
theorem colls_fn (Ts : List Ty) (U : Ty) (f : Value) : Ask.colls O P (.FunctionType Ts U) f := trivial

/-- Whatever the type bindings. -/
theorem tysInv_colls {σ : List (Id × Ty)} {tys : List TypeBinding} : TysInv (Ask.colls O P) P σ tys :=
  .inl colls_fn

/-- The closures that evaluation makes are as `Ask.colls` asks. -/
theorem lamsOk_colls {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr} :
    LamsOk (Ask.colls O P) P GT σ Γ e :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => .inl trivial, fun _ _ _ _ => .inr (.inl trivial)⟩

instance : EvalAdmits (Ask.colls O P) P where
  apply _ _ _ _ _ _ := lamsOk_colls.root (.inl colls_fn)
  call _ _ _ _ _ _ _ _ _ _ _ _ := lamsOk_colls
  interp _ _ _ _ _ _ _ _ _ _ _ _ := lamsOk_colls

/-- The equality of values of `P` and that of `Pe` agree. -/
def EqAlike (O : Oracle) (P Pe : Program) : Prop :=
  ∀ n x y, O.value_eq P n x y = O.value_eq Pe n x y

theorem EqAlike.refl (O : Oracle) (P : Program) : EqAlike O P P := fun _ _ _ => rfl

/-- The equality of values in `Pe`, with the answers of `O'`, is that of `P`. -/
theorem value_eq_in (hO : O.SoundRest) (hO' : O'.SoundRest) (hEq : EqAlike O P Pe) (n : Int)
    (x y : Value) : O'.value_eq Pe n x y = O.value_eq P n x y := by
  rw [← value_eq_sound hO hO' n x y, hEq n x y]

/-- The results of the operations on collections in `Pe`, with the answers of `O'`, are what
`Ask.colls O P` asks, if those that they take are, where the equality of values in `Pe` is that of
`P`, with the values typed in any program `P'` of the constructors and sorts of `P`. -/
theorem collsIn_colls_at {P' : Program} (hc : pCs P' = pCs P) (hs : pSs P' = pSs P) (hO : O.Sound)
    (hO' : O'.SoundRest) (hEq : EqAlike O P Pe) : CollsIn (Ask.colls O P) O' P' Pe where
  adt _ _ _ _ := trivial
  setNil _ _ := dist_nil
  setInsert {T t n xs ys v} hx hd hv h := by
    change Dist O P xs at hd
    change Dist O P ys
    rw [set_insert] at h
    split at h
    · rename_i hf
      cases h
      exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
    · rename_i hf
      split at h
      · rename_i b hb
        cases b with
        | true => cases h; exact hd
        | false =>
          cases h
          exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, (value_eq_in hO.toSoundRest hO' hEq n y v).symm.trans
            (set_contains_none hO' hb y (mem_without_functions.mpr ⟨hy, hyf⟩))⟩, hd⟩
      · cases h
      · cases h
  setFilter _ hd h := dist_sublist hO (Inox.set_filter_sublist h) hd
  bagNil h := ⟨by rw [← hs, ← hc]; exact h, fun _ _ h => by simp at h, dist_nil⟩
  bagSet {T t n k xs ys v} hx hd hv h := by
    obtain ⟨h1, h2, h3⟩ := hd
    change Dist O P (bag_elems xs) at h3
    rw [bag_set] at h
    split at h
    · rename_i zs hz
      obtain ⟨hs, hn⟩ := bag_remove_sublist hz
      have hdv : Dist O P (v :: bag_elems zs) := (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_bag_elems.mp hy
        ⟨n, (value_eq_in hO.toSoundRest hO' hEq n y v).symm.trans (hn y k hk)⟩,
        dist_sublist hO (bag_elems_sublist hs) h3⟩
      split at h
      · rename_i hk
        cases h
        refine ⟨h1, fun x j hx' => ?_, hdv⟩
        rcases List.mem_cons.mp hx' with hx' | hx'
        · cases hx'; exact hk
        · exact h2 x j (hs.subset hx')
      · cases h
        exact ⟨h1, fun x j hx' => h2 x j (hs.subset hx'), ((dist_cons hO).mp hdv).2⟩
    · cases h
    · cases h
  mapNil _ _ _ _ _ := dist_nil
  mapPut {K V k t n xs ys d x w} hx hd hv _ h := by
    change Dist O P (map_keys xs) at hd
    rw [map_put] at h
    split at h
    · rename_i zs hz
      cases h
      obtain ⟨hs, hn⟩ := map_remove_sublist hz
      exact (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_map_keys_iff.mp hy
        ⟨n, (value_eq_in hO.toSoundRest hO' hEq n y x).symm.trans (hn y k hk)⟩,
        dist_sublist hO (map_keys_sublist hs) hd⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_keys_sublist h) hd

/-- `collsIn_colls_at` in `P` itself. -/
theorem collsIn_colls (hO : O.Sound) (hO' : O'.SoundRest) (hEq : EqAlike O P Pe) :
    CollsIn (Ask.colls O P) O' P Pe :=
  collsIn_colls_at rfl rfl hO hO' hEq

/-- `collsIn_colls`, with any answers. -/
theorem collsIn_colls_with (hO : O.Sound) (hEq : EqAlike O P Pe) (qa : Question → Bool) :
    CollsIn (Ask.colls O P) (O.withAnswers qa) P Pe :=
  collsIn_colls hO (Oracle.soundRest_withAnswers hO.toSoundRest qa) hEq

/-- `collsIn_colls` in `P` itself. -/
theorem collsOk_colls (hO : O.Sound) (hO' : O'.SoundRest) : CollsOk (Ask.colls O P) O' P :=
  let h := collsIn_colls hO hO' (EqAlike.refl O P)
  ⟨h.adt, h.setNil, h.setInsert, h.setFilter, h.bagNil, h.bagSet, h.mapNil, h.mapPut, h.mapWithout⟩

/-- `collsOk_colls`, with any answers. -/
theorem collsOk_colls_with (hO : O.Sound) (qa : Question → Bool) :
    CollsOk (Ask.colls O P) (O.withAnswers qa) P :=
  collsOk_colls hO (Oracle.soundRest_withAnswers hO.toSoundRest qa)

end

end Inox.Joined
