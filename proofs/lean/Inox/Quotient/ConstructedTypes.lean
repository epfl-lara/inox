/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
public import Inox.Quotient.Invariants
import all Inox.Semantics

@[expose] public section


/-!
# The values that are constructed where the chosen members are read have their types

The lowering of a program with quotients reads its input with the graph that reads the chosen members
of the classes and answers the functions `A` (`classGraph`). A value that is constructed there has the
type of its sort at the type arguments that it carries, in the empty environment
(`constructed_type`, and `constructed_checked` of what the checks accept), where

- the invariant of the sort is answered at these type arguments (`Decls.invOk`), so that it holds in
  the program too (`inv_graph`), and its results are the same Booleans whatever is assumed. Or it is
  unfolded, and its body is checked to be the same for values that can't be told apart
  (`Decls.invSig`, `constructed_unfolded`);
- the fields have the types that the constructor declares, which have no refinements: the
  construction doesn't check these.

A field has its declared type where it has any type of the same erasure, if this is of data
(`closed_type`), and where it only is of the erased type (`HasE`), if the collections that it holds
outside of the values of sorts carry the types of their elements, and have these once (`Stored`): the
sets of `HasE` need not (`hasE_closed`).

Limits:

- an invariant whose result is a proposition says nothing of the values that are constructed, as the
  construction takes any proposition to hold, whether it does or not (`Untyped.constructed` and
  `Untyped.not_typed` of `ConstructedUntyped.lean`), so that it has to be assumed to hold;
- a function value in a field has to be known to have the declared type (`constructed_type`), as
  `HasE` only says that it is admitted at some type of the same erasure, which may be refined;
- a function is answered at one instance of its type parameters, so that the values of a sort whose
  invariant is answered are only known to be typed at the type arguments of this instance. An
  invariant that is unfolded may have several.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.FMono
open Inox.Semantics.Intended (resolveT resolveA)

/-! ## The invariant holds in the program -/

section
variable {O : Oracle} {P : Program} {A : Id → Option (List Ty)} {ch : Value → Value}

/-- The invariant `i` is answered at the type arguments `θ` by the graph that answers `A`. -/
def Answered (O : Oracle) (P : Program) (A : Id → Option (List Ty)) (i : Id) (θ : List Ty) : Prop :=
  readFn P i = none ∧ ∃ θ', A i = some θ' ∧ tag O [] θ' = θ

/-- What is constructed where the chosen members are read, whatever is known of what is assumed, is
the value of the constructor, whose invariant holds in the program if the graph answers it. -/
theorem inv_graph (hO : O.Sound) {F : Value → Prop} {X : Asm} (hX : X.Le (asmC (classGraph O P ch A F) O P)) {n : Int}
    {tps : List Ty} {tys : List TypeBinding} {vars : List Binding} {c : Id} {xs : List Value}
    {v : Value}
    (hA : ∀ {k s fs m ys i eq}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq) → Answered O P A i (tag O tys tps))
    (hv : fconstructA X (classGraph O P ch A F) O P n (.Env tys vars) c tps xs = .Ok v) :
    v = .ADTV c (tag O tys tps) xs ∧ InvHolds O P c (tag O tys tps) xs := by
  obtain ⟨h1, h2⟩ : v = .ADTV c (tag O tys tps) xs ∧ ∀ {k s fs m ys i eq},
      lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq) → ∃ r,
        fcallA X (classGraph O P ch A F) O P n i tps tys [.ADTV c (tag O tys tps) xs] = .Ok r ∧
          (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
    cases P with
    | Program fns cs ss is eqm ft =>
    rw [fconstructA] at hv
    simp only [ctors, sorts, env_types] at hv ⊢
    split at hv <;> try cases hv
    next c1 hc =>
    obtain ⟨k, s, fs⟩ := c1
    dsimp only at hv
    split at hv <;> try cases hv
    next d hs =>
    obtain ⟨m, ys, inv, eq⟩ := d
    cases inv with
    | none =>
      cases hv
      refine ⟨rfl, fun h1 h2 => ?_⟩
      rw [hc] at h1; cases h1
      rw [hs] at h2; cases h2
    | some i =>
      dsimp only at hv
      split at hv <;> try cases hv
      next r hr =>
      have e : v = .ADTV c (tag O tys tps) xs ∧ (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
        split at hv
        · cases hv; exact ⟨rfl, .inl rfl⟩
        · cases hv; exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩
        · cases hv
      refine ⟨e.1, fun h1 h2 => ?_⟩
      rw [hc] at h1; cases h1
      rw [hs] at h2; cases h2
      exact ⟨r, hr, e.2⟩
  refine ⟨h1, fun k s fs m ys i eq hc hs => ?_⟩
  obtain ⟨r, h3, h4⟩ := h2 hc hs
  obtain ⟨hr, θ', hθ, ht⟩ := hA hc hs
  obtain ⟨-, m, hm⟩ := (classGraph_answered hr hθ hO).1 h3
  exact ⟨θ', [], m, r, ht, hm, h4⟩

end

/-! ## Fields that are only known to have the erased types -/

/-- The type is not one of tuples nor of collections. -/
def flatB : Ty → Bool
  | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _ => false
  | _ => true

/-- The collections in the value of the erased type, but for those in the values of sorts, carry the
types of their elements, and sets and maps have each element and key once. -/
inductive Stored (O : Oracle) (P : Program) : Ty → Value → Prop where
  | flat {T : Ty} {v : Value} : flatB T = true → Stored O P T v
  | tuple {ts : List Ty} {vs : List Value} : (∀ p ∈ vs.zip ts, Stored O P p.2 p.1) →
      Stored O P (.TupleType ts) (.TupleV vs)
  | set {u b : Ty} {xs : List Value} : erase b = u → (∃ n, distinct_values O P n xs = .Ok true) →
      (∀ x ∈ xs, Stored O P u x) → Stored O P (.SetType u) (.SetV b xs)
  | bag {u b : Ty} {xs : List BagEntry} : erase b = u →
      (∀ x n, BagEntry.BagEntry x n ∈ xs → Stored O P u x) → Stored O P (.BagType u) (.BagV b xs)
  | map {u w kt vt : Ty} {xs : List MapEntry} {d : Value} : erase kt = u → erase vt = w →
      (∃ n, distinct_values O P n (map_keys xs) = .Ok true) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P u x) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Stored O P w v) → Stored O P w d →
      Stored O P (.MapType u w) (.MapV kt vt xs d)

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
include hT hO

/-- The value of a sort has a type of the sort whose erasure is at the type arguments that the value
carries. -/
theorem erase_of_type {env : Env} {c s : Id} {θ args : List Ty} {vs : List Value}
    (h : O.has_type P env (.ADTV c θ vs) (.ADTType s args) = true) :
    erase (resolveT (env_types env) (.ADTType s args)) = .ADTType s θ := by
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  cases P with
  | Program fns cs ss is eqm ft =>
  dsimp only at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT, erase, h.1.2, Intended.soundRest_resolve_all_eq hO.toSoundRest]
    · cases h
  · cases h

variable {W : Id → List Ty → Bool} (hW : DetFields O P W) (hI : InvDet O P W)
include hW hI

/-- A value of an erased type of data has it, in the empty environment, where its collections carry
their types. -/
theorem hasE_closed {T : Ty} {v : Value} (h : HasE O P T v) : detB W T = true → Stored O P T v →
    O.DetC SQ (.has_type P (.Env [] []) v T) true := by
  have er : ∀ {b u : Ty}, detB W u = true → erase b = u →
      erase b = erase (O.resolve (env_types (.Env [] [])) u) := fun h e => by
    rw [show env_types (.Env [] []) = [] from rfl, resolve_nil hO.toSoundRest,
      erase_simple _ (detB_simple h), e]
  induction h with
  | @prim T v h =>
    intro _ _
    refine hT.step fun _ _ => ?_
    cases T <;> first | (simp only [Oracle.rhsWith]; exact h) | simp [prim_has_type] at h
  | generic =>
    intro _ _
    exact hT.step fun _ _ => by simp [Oracle.rhsWith, env_types, lookup_type]
  | tuple hl _ ih =>
    intro hd hs
    simp only [detB] at hd
    cases hs with
    | flat h => cases h
    | tuple hs =>
      have := det_types hT hl fun p m =>
        ih p m (detBs_mem hd _ (List.of_mem_zip (a := p.1) m).2) (hs p m)
      exact hT.step fun qa hq => by simp only [Oracle.rhsWith]; exact hq.2 _ _ this
  | set _ _ _ ih =>
    intro hd hs
    simp only [detB] at hd
    cases hs with
    | flat h => cases h
    | set hb hn hs =>
      have := det_all hT fun x m => ih x m hd (hs x m)
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨by simpa only [decide_eq_true_eq] using er hd hb, hq.2 _ _ this,
        by simpa only [decide_eq_true_eq] using hn⟩
  | bag _ hn hp ih =>
    intro hd hs
    simp only [detB] at hd
    cases hs with
    | flat h => cases h
    | bag hb hs =>
      have := det_bag hT fun x n m => ⟨hp x n m, ih x n m hd (hs x n m)⟩
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨by simpa only [decide_eq_true_eq] using er hd hb, hq.2 _ _ this,
        by simpa only [decide_eq_true_eq] using hn⟩
  | map _ _ _ _ _ _ i1 i2 i3 =>
    intro hd hs
    simp only [detB, Bool.and_eq_true] at hd
    cases hs with
    | flat h => cases h
    | map hb hc hn h1 h2 h3 =>
      have := det_map hT fun x v m => ⟨i1 x v m hd.1 (h1 x v m), i2 x v m hd.2 (h2 x v m)⟩
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨⟨by simpa only [decide_eq_true_eq] using er hd.1 hb,
        by simpa only [decide_eq_true_eq] using er hd.2 hc⟩,
        hq.2 _ _ (i3 hd.2 h3), hq.2 _ _ this, by simpa only [decide_eq_true_eq] using hn⟩
  | adt _ _ _ _ ht _ =>
    intro hd _
    obtain ⟨env, args, h⟩ := ht
    have e := erase_of_type hT hO h
    exact e ▸ closed_type hT hO hW hI h (e ▸ hd)
  | clo => intro hd; simp [detB] at hd
  | prop => intro hd; simp [detB] at hd

omit hO hW hI in
/-- Values of the declared types of the fields, which have no refinements, at type arguments without
refinements. -/
theorem params_closed {ys : List Id} {θ : List Ty} {fs : List Param} {xs : List Value}
    (hθ : simpleA θ = true) (hs : simpleA (param_types fs) = true) (hl : xs.length = fs.length)
    (h : ∀ p ∈ xs.zip (erase_all (resolveA (bind_types ys θ []) (param_types fs))),
      O.DetC SQ (.has_type P (.Env [] []) p.1 p.2) true) :
    O.DetC SQ (.params_have_types P (.Env (bind_types ys θ []) []) xs fs) true := by
  have hb := fun x => bind_simple (x := x) (xs := ys) hθ
  rw [erase_simpleA _ (simple_resolveA hb hs)] at h
  refine det_params hT hl fun p m bs => ?_
  have ht := simpleA_mem hs _ (List.of_mem_zip (a := p.1) m).2
  exact (h _ (zip_resolve m)).inv hT.rhs_sq
    (sq_equivalence.symm (sq_closed (simple_resolve hb ht)))

omit hW hI in
/-- A value of a sort has its type, at type arguments without refinements, if its fields have the
declared types and the invariant holds. -/
theorem adt_closed {c k s m : Id} {fs : List Param} {ys : List Id} {inv eq : Option Id}
    {θ : List Ty} {xs : List Value} (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort m ys inv eq)) (hθ : simpleA θ = true)
    (hx : O.DetC SQ (.params_have_types P (.Env (bind_types ys θ []) []) xs fs) true)
    (hi : ∀ i, inv = some i → O.DetC SQ (.invariant_holds P i θ [] (.ADTV c θ xs)) true) :
    O.DetC SQ (.has_type P (.Env [] []) (.ADTV c θ xs) (.ADTType s θ)) true := by
  cases P with
  | Program fns cs ss is eqm ft =>
  simp only [ctors, sorts] at hc hs
  refine hT.step fun qa hq => ?_
  simp only [Oracle.rhsWith, hc, hs, env_types, Bool.and_eq_true]
  refine ⟨⟨by simp, ?_⟩, hq.2 _ _ hx, ?_⟩
  · simp only [resolveAll_nil hO.toSoundRest, erase_simpleA _ hθ, decide_true]
  cases inv with
  | none => rfl
  | some i => exact hq.2 _ _ (hi i rfl)

omit hW hI in
/-- An invariant whose results are the same Booleans whatever is assumed, and that holds as the
construction of the value asks, holds as its typing asks. -/
theorem inv_closed {c k s m i : Id} {fs : List Param} {ys : List Id} {eq : Option Id} {θ : List Ty}
    {xs : List Value} (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq)) (hθ : simpleA θ = true)
    (h : InvHolds O P c θ xs) (ha : CallsAlike O P i θ (.ADTV c θ xs)) :
    O.DetC SQ (.invariant_holds P i θ [] (.ADTV c θ xs)) true := by
  obtain ⟨tps, tys, n, r, ht, hr, hb⟩ := h _ _ _ _ _ _ _ hc hs
  rw [feq_call fun _ => feval_eq_asmC O P _] at hr
  refine hT.step fun qa _ => ?_
  obtain ⟨b, n', rfl, h2⟩ := ha (qa' := qa) (tps' := θ) (tys' := []) ht
    (by rw [resolveAll_nil hO.toSoundRest, erase_simpleA _ hθ]) hr
  simp only [Value.BoolV.injEq, reduceCtorEq, exists_false, or_false] at hb
  subst hb
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨n', _, h2, rfl⟩

omit hW in
/-- An invariant that holds at some type arguments that resolve to `θ` holds at `θ`, of a value
whose fields have the declared types. -/
theorem inv_moved {c k s m i : Id} {fs : List Param} {ys : List Id} {eq : Option Id} {θ tps : List Ty}
    {tys : List TypeBinding} {xs : List Value}
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq)) (hd : W s θ = true)
    (hθ : simpleA θ = true)
    (hx : O.DetC SQ (.params_have_types P (.Env (bind_types ys θ []) []) xs fs) true)
    (ht : tag O tys tps = θ) (h : O.invariant_holds P i tps tys (.ADTV c θ xs) = true) :
    O.DetC SQ (.invariant_holds P i θ [] (.ADTV c θ xs)) true := by
  have e : erase_all (O.resolve_all [] θ) = θ := by
    rw [resolveAll_nil hO.toSoundRest, erase_simpleA _ hθ]
  obtain ⟨β, b, b'⟩ := hI hd hθ hc hs (FieldsOk.simple hθ) .nil e hx hT hT (.refl O) ht e
  cases (hT.consistentC.2 _ _ b).symm.trans (show O.answer _ = true from h)
  exact b'

end

/-! ## What is constructed -/

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
  {A : Id → Option (List Ty)} {ch : Value → Value}
include hT hO

/-- What is constructed where the chosen members are read has the type of its sort at the type
arguments that it carries, if its fields have the declared types there, and the invariant of the sort
is answered, with the same Booleans as results whatever is assumed, or is known to hold. -/
theorem constructed_type {F : Value → Prop} {X : Asm} (hX : X.Le (asmC (classGraph O P ch A F) O P)) {n : Int}
    {tps : List Ty} {tys : List TypeBinding} {vars : List Binding} {c k s m : Id} {fs : List Param}
    {ys : List Id} {inv eq : Option Id} {xs : List Value} {v : Value}
    (hv : fconstructA X (classGraph O P ch A F) O P n (.Env tys vars) c tps xs = .Ok v)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort m ys inv eq))
    (hx : O.DetC SQ (.params_have_types P (.Env (bind_types ys (tag O tys tps) []) []) xs fs) true)
    (hi : ∀ i, inv = some i → Answered O P A i (tag O tys tps) ∧
      (CallsAlike O P i (tag O tys tps) v ∨
        O.DetC SQ (.invariant_holds P i (tag O tys tps) [] v) true)) :
    O.has_type P (.Env [] []) v (.ADTType s (tag O tys tps)) = true := by
  have hθ : simpleA (tag O tys tps) = true := simple_eraseA _
  obtain ⟨rfl, h⟩ := inv_graph hO hX (fun h1 h2 => by
    rw [hc] at h1; cases h1
    rw [hs] at h2; cases h2
    exact (hi _ rfl).1) hv
  refine hT.detC _ _ (adt_closed hT hO hc hs hθ hx ?_)
  rintro i rfl
  exact (hi i rfl).2.elim (inv_closed hT hO hc hs hθ h) id

omit ch in
/-- A value whose invariant holds in a program that the checks accept has the type of its sort at the
type arguments that it carries. The constructor is of data (`dataSort`), and declares fields without
refinements, whose values are of the erased types, with collections that carry these (`Stored`), or
have any types of these erasures. An invariant whose results may be propositions is assumed to hold,
at any type arguments of the same meaning (`hp`). -/
theorem typed_checked {dc : Decls} {I : InvDecls} {vars : List (Id × Ty)} {qs : List Expr}
    (hC : dc.check P vars qs = true) (hI : checkInvs P dc I = true)
    (hP : checkData dc.E P I = true) {θ ts : List Ty} {c k s : Id} {fs : List Param}
    {xs : List Value} (hh : InvHolds O P c θ xs) (hθ : simpleA θ = true)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs)) (hd : dataSort dc.E s θ = true)
    (hs : simpleA (param_types fs) = true) (hf : fieldTys P c θ = some ts)
    (hl : xs.length = ts.length)
    (hx : ∀ p ∈ xs.zip ts, (HasE O P p.2 p.1 ∧ Stored O P p.2 p.1) ∨ ∃ env' T,
      O.has_type P env' p.1 T = true ∧ erase (resolveT (env_types env') T) = p.2)
    (hp : ∀ {m ys i eq}, lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq) →
      I.bools.contains i = true ∨ ∃ tps' tys', tag O tys' tps' = θ ∧
        O.invariant_holds P i tps' tys' (.ADTV c θ xs) = true) :
    O.has_type P (.Env [] []) (.ADTV c θ xs) (.ADTType s θ) = true := by
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, c1⟩, c2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hC
  have hS := sortsCmp_ok c1 c2
  have hD := checkData_ok hI hO.toSoundRest hP
  have hW := hD.sorts hS
  have hdet : InvDet O P (dataSort dc.E) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact checkInvs_det hI hO.toSoundRest hT hW (checkData_bools hP)
  have hds := dataSort_fields hS s _ c k fs hd hc ts hf
  obtain ⟨m, ys, inv, eq, hl2, rfl⟩ : ∃ m ys inv eq,
      lookup_sort (sorts P) s = .Ok (.Sort m ys inv eq) ∧
      ts = erase_all (resolveA (bind_types ys θ []) (param_types fs)) := by
    cases P
    simp only [ctors, sorts] at hc ⊢
    simp only [fieldTys, hc] at hf
    split at hf
    · next h => cases hf; exact ⟨_, _, _, _, h, rfl⟩
    · cases hf
  have hx : ∀ p ∈ xs.zip (erase_all (resolveA (bind_types ys θ []) (param_types fs))),
      O.DetC SQ (.has_type P (.Env [] []) p.1 p.2) true := fun p m => by
    have hdt := detBs_mem hds _ (List.of_mem_zip (a := p.1) m).2
    rcases hx p m with ⟨h1, h2⟩ | ⟨env', T, h1, h2⟩
    · exact hasE_closed hT hO hW hdet h1 hdt h2
    · exact h2 ▸ closed_type hT hO hW hdet h1 (h2 ▸ hdt)
  have hpar := params_closed hT hθ hs (by
    rw [hl]
    simp only [erase_all_length', resolveA_length, param_types_length]) hx
  refine hT.detC _ _ (adt_closed hT hO hc hl2 hθ hpar ?_)
  rintro i rfl
  rcases hp hl2 with hb | ⟨tps', tys', ht, h⟩
  · refine inv_closed hT hO hc hl2 hθ hh ?_
    intro _ _ _ _ _ _ _ _
    refine checkInvs_calls hI hO.toSoundRest (checkInvs_sort hI hl2).1 hb _ (.adt fun x m => ?_)
    obtain ⟨t, ht, m⟩ := mem_zip_left hl x m
    have hdt := detBs_mem hds t ht
    refine noFn_typed hT hO.toSoundRest hW (hT.detC _ _ (hx _ m)) ?_
    simpa only [env_types, resolveT_nil, erase_simple _ (detB_simple hdt)] using hdt
  · exact inv_moved hT hO hdet hc hl2 hd hθ hpar ht h

/-- What is constructed where the chosen members are read, in a program that the checks accept, has the
type of its sort at the type arguments that it carries. The constructor is of data (`dataSort`), at
type arguments at which the graph answers its invariant (`Decls.invOk`), and declares fields without
refinements, whose values are of the erased types, with collections that carry these (`Stored`), or
have any types of these erasures. An invariant whose results may be propositions is assumed to hold,
at any type arguments of the same meaning (`hp`). -/
theorem constructed_checked {dc : Decls} {I : InvDecls} {vars : List (Id × Ty)} {qs : List Expr}
    (hC : dc.check P vars qs = true) (hI : checkInvs P dc I = true)
    (hP : checkData dc.E P I = true) {F : Value → Prop} {X : Asm} (hX : X.Le (asmC (classGraph O P ch dc.A F) O P))
    {n : Int} {tps ts : List Ty} {env : Env} {c k s : Id} {fs : List Param} {xs : List Value}
    {v : Value} (hv : fconstructA X (classGraph O P ch dc.A F) O P n env c tps xs = .Ok v)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hd : dataSort dc.E s (tag O (env_types env) tps) = true)
    (ha : dc.invOk P c (tag O (env_types env) tps) = true) (hs : simpleA (param_types fs) = true)
    (hf : fieldTys P c (tag O (env_types env) tps) = some ts) (hl : xs.length = ts.length)
    (hx : ∀ p ∈ xs.zip ts, (HasE O P p.2 p.1 ∧ Stored O P p.2 p.1) ∨ ∃ env' T,
      O.has_type P env' p.1 T = true ∧ erase (resolveT (env_types env') T) = p.2)
    (hp : ∀ {m ys i eq}, lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq) →
      I.bools.contains i = true ∨ ∃ tps' tys', tag O tys' tps' = tag O (env_types env) tps ∧
        O.invariant_holds P i tps' tys' v = true) :
    O.has_type P (.Env [] []) v (.ADTType s (tag O (env_types env) tps)) = true := by
  obtain ⟨tys, bs⟩ := env
  simp only [env_types] at *
  have hC' := hC
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨rfl, hh⟩ := inv_graph hO hX (fun h1 h2 => by
    obtain ⟨θ', h3, h4⟩ := inv_ok hO ha h1 h2
    refine ⟨?_, θ', h3, h4⟩
    have := hC.1.1.2 _ (A_mem h3)
    simp only [Decls.ansOk, Bool.and_eq_true, Option.isNone_iff_eq_none, readB_eq] at this
    exact this.1) hv
  exact typed_checked hT hO hC' hI hP hh (simple_eraseA _) hc hd hs hf hl hx hp

/-- So has a value whose invariant isn't answered, but has a declared type (`Decls.invSig`), so that
the graph may unfold it: this asks for the laws that are declared, and for the discipline of the
function values, as the solver's assumption does. The type arguments are those of the constructor,
once resolved. Any number of instances of the invariant may be declared. -/
theorem constructed_unfolded {dc : Decls} {I : InvDecls} {vars : List (Id × Ty)} {qs : List Expr}
    {Rep : Id → List Ty → Value → Prop} (hC : dc.check P vars qs = true)
    (hI : checkInvs P dc I = true) (hP : checkData dc.E P I = true) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x) (hD : dc.Laws P O Rep)
    (hR : ReadDiscipline dc.E (dc.rules P O) O P Rep (SameTys O)) {F : Value → Prop}
    (hF : dc.Fns P O Rep F) (hN : ¬ HasQuotients P → F = fun _ => False)
    (hch : Choice O P (fieldShapes P) Rep ch) {X : Asm}
    (hX : X.Le (asmC (classGraph O P ch dc.A F) O P)) {n : Int} {tps ts : List Ty} {env : Env}
    {c k s : Id} {fs : List Param} {xs : List Value} {v : Value}
    (hv : fconstructA X (classGraph O P ch dc.A F) O P n env c tps xs = .Ok v)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hd : dataSort dc.E s (tag O (env_types env) tps) = true)
    (ha : dc.invSig P c (tag O (env_types env) tps) = true)
    (ht : O.resolve_all (env_types env) tps = tag O (env_types env) tps)
    (hs : simpleA (param_types fs) = true)
    (hf : fieldTys P c (tag O (env_types env) tps) = some ts) (hl : xs.length = ts.length)
    (hx : ∀ p ∈ xs.zip ts, (HasE O P p.2 p.1 ∧ Stored O P p.2 p.1) ∨ ∃ env' T,
      O.has_type P env' p.1 T = true ∧ erase (resolveT (env_types env') T) = p.2)
    (hp : ∀ {m ys i eq}, lookup_sort (sorts P) s = .Ok (.Sort m ys (some i) eq) →
      I.bools.contains i = true ∨ ∃ tps' tys', tag O tys' tps' = tag O (env_types env) tps ∧
        O.invariant_holds P i tps' tys' v = true) :
    v = .ADTV c (tag O (env_types env) tps) xs ∧
      InvHolds O P c (tag O (env_types env) tps) xs ∧
        O.has_type P (.Env [] []) v (.ADTType s (tag O (env_types env) tps)) = true := by
  obtain ⟨tys, bs⟩ := env
  simp only [env_types] at *
  obtain ⟨rfl, hh⟩ := inv_checked hC hO hT hL hS hD hR hF hN hch hX hv ha ht hf hl fun p m =>
    (hx p m).elim (·.1) fun ⟨env', T, h1, h2⟩ => h2 ▸
      hasE_of_type hT hO _ p.1 (Nat.lt_succ_self _) _ env' T (Nat.lt_succ_self _) h1
  exact ⟨rfl, hh, typed_checked hT hO hC hI hP hh (simple_eraseA _) hc hd hs hf hl hx hp⟩

end

end Inox.Quotient
