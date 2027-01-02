/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldGraph
public import Inox.Joined.FnLess
public import Inox.Quotient.StoredTyped
public import Inox.Quotient.Equal
import all Inox.Semantics

@[expose] public section

/-!
# Invariants that read representations of quotients

An invariant that calls functions on the quotients in a value reads their representations, in the
semantics those that the value holds, and in the solver the chosen members of their classes. Whether it
holds is the same either way where these functions don't tell the members of a class apart (`InvsRead`), which
the solver assumes of the quotients, as it does of the constraints. The invariants of the sorts then hold on the
graph of the solver where they hold in the program (`invsOn_of_read`), and what is constructed on this
graph is constructed in the program (`construct_read`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.FMono
open Inox.Quotient (HasE Stored NoFn InvHolds tag fieldTys funs ctors sorts ctorSort hasE_of_type erase_simpleA
  simple_eraseA simple_erase)
open Inox.Semantics.Intended (resolveT resolveA)

/-- `i` is the invariant of the sort of the constructor `c` of the program, gives Booleans, and reads
representations of quotients, as it isn't held (`heldSet`). -/
def ReadInv (P : Program) (c i : Id) : Prop :=
  ∃ k s fs n ys eq, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) ∧
    lookup_sort (sorts P) s = .Ok (.Sort n ys (some i) eq) ∧ boolInv (funs P) i = true ∧
    (heldSet (funs P) (ctors P) (sorts P)).contains i = false

/-- The invariants that read representations of quotients (`ReadInv`) can't tell the members of a class
apart: on the graph `Gs`, which reads the chosen members, they hold of the same values as in the program. -/
structure InvsRead (Gs : Graph) (O : Oracle) (P : Program) : Prop where
  /-- Where the invariant holds of a value of the sort without functions, it holds on the graph. -/
  holds : ∀ c i, ReadInv P c i → ∀ θ xs, NoFn (.ADTV c θ xs) →
    (∃ s env args, ctorSort P c = some s ∧ O.has_type P env (.ADTV c θ xs) (.ADTType s args) = true) →
    ∀ tps tys m, tag O tys tps = θ → call O P true m i tps tys [.ADTV c θ xs] = .Ok (.BoolV true) →
      ∃ m', fcall Gs O P m' i tps tys [.ADTV c θ xs] = .Ok (.BoolV true)
  /-- What it gives on the graph of fields of the types of the constructor without functions, it gives in the
  program. -/
  reads : ∀ c i, ReadInv P c i → ∀ θ xs ts, NoFn (.ADTV c θ xs) → fieldTys P c θ = some ts →
    xs.length = ts.length → (∀ p ∈ xs.zip ts, HasE O P p.2 p.1) → (∀ p ∈ xs.zip ts, Stored O P p.2 p.1) →
    ∀ tps tys m r, tag O tys tps = θ → fcall Gs O P m i tps tys [.ADTV c θ xs] = .Ok r →
      ∃ m', fcall noGraph O P m' i tps tys [.ADTV c θ xs] = .Ok r

/-- Where all invariants are held, none reads representations. -/
theorem invsRead_of_held {Gs : Graph} {O : Oracle} {P : Program}
    (h : invsHeldB (funs P) (ctors P) (sorts P) = true) : InvsRead Gs O P := by
  have key : ∀ c i, ¬ ReadInv P c i := fun c i ⟨_, _, _, _, _, _, _, hs, _, hi⟩ => by
    rw [List.all_eq_true.mp h _ (lookup_sort_inv hs)] at hi; cases hi
  exact ⟨fun c i hr => (key c i hr).elim, fun c i hr => (key c i hr).elim⟩

theorem sort_named : ∀ {ss : List ADTSort} {s n : Id} {ps : List Id} {i q : Option Id},
    lookup_sort ss s = .Ok (.Sort n ps i q) → n = s
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, s, n, ps, i, q, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; exact e.symm
    · exact sort_named h

/-- An invariant is held or reads representations (`ReadInv`), in a sort whose values hold no function but
those of their type arguments. -/
theorem heldInv_or {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} (h : readInvsOk fs cs ss = true)
    {s n i : Id} {ys : List Id} {eq : Option Id} (hs : lookup_sort ss s = .Ok (.Sort n ys (some i) eq)) :
    (heldSet fs cs ss).contains i = true ∨ (heldSet fs cs ss).contains i = false ∧ boolInv fs i = true ∧
      s ∈ nfSorts (fun _ => true) cs ss := by
  cases hi : (heldSet fs cs ss).contains i with
  | true => exact .inl rfl
  | false =>
    right
    simp only [readInvsOk, invsHeldB, Bool.or_eq_true, List.all_eq_true] at h
    rcases h with h | h
    · rw [h _ (lookup_sort_inv hs)] at hi; cases hi
    · have hm := Inox.Simplified.lookup_sort_mem hs
      obtain rfl : n = s := sort_named hs
      have := h _ hm
      simp only [hi, Bool.false_or, Bool.and_eq_true] at this
      exact ⟨rfl, this.1, List.contains_iff_mem.mp this.2⟩

section
variable {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

local notation "P" => Program.Program fs cs ss is eqs ft

/-- **The invariants of the sorts hold on the graph of the solver** of the values that they hold of in the
semantics. -/
theorem invsOn_of_read (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0) (h : heldOk fs cs ss = true)
    (hi : readInvsOk fs cs ss = true) (hq : Inox.Quotient.HasQuotients P) (hG : HeldOn Gs fs cs ss)
    (hR : InvsRead Gs O P) : InvsOn Gs O P := by
  intro s s0 tps f eq hs fuel targs E v ha hv hr
  rcases heldInv_or hi hs with hf | ⟨hf, hb, hS⟩
  · exact ⟨fuel, call_heldOn h hG hf hr⟩
  have hE := hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ E _ (Nat.lt_succ_self _) hv
  -- the sort of an equality is not without
  have ha : nfTys (nfSorts (fun _ => true) cs ss) (O.resolve_all (env_types E) targs) = true := by
    simp only [invArgsOk, hf, Bool.or_false, Bool.or_eq_true, List.all_eq_true, List.isEmpty_iff] at ha
    rcases ha with (h | h) | h
    · rw [h]; rfl
    swap
    · exact h
    exfalso
    obtain ⟨c, g, hc⟩ := hq
    simp only [sort_equality] at hc
    split at hc <;> try cases hc
    split at hc <;> cases hc
    next hl =>
    have := h _ (Inox.Simplified.lookup_sort_mem hl)
    simp at this
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ha
  have hn : NoFn v := noFn_nf (S := nfSorts (fun _ => true) cs ss) (fun _ h => nfSorts_nf h) hE
    (by simp only [resolveT, erase, nfTy, hS, nfTys_erase ha, decide_true, Bool.and_self]) (simple_erase _)
  simp only [resolveT, erase] at hE
  cases hE with
  | prim h => simp [Semantics.prim_has_type] at h
  | @adt _ c _ ts xs hc _ _ _ _ =>
    obtain ⟨k, fs', hk⟩ := Inox.Quotient.ctorSort_ok hc
    exact hR.holds c f ⟨k, s, fs', _, _, _, hk, hs, hb, hf⟩ _ xs hn ⟨s, E, targs, hc, hv⟩ targs (env_types E)
      fuel (by rw [tag, Intended.soundRest_resolve_all_eq hO.toSoundRest]) hr

/-- **What is constructed on the graph of the solver is the value of the constructor**, whose invariant holds in the
program, where its fields have the types of the constructor and hold no function. -/
theorem construct_read (hO : O.Sound) (h : heldOk fs cs ss = true) (hi : readInvsOk fs cs ss = true)
    (hG : HeldOn Gs fs cs ss) (hR : InvsRead Gs O P) {A : Asm} (hA : A.Le (asmC Gs O P)) {n : Int} {tps : List Ty}
    {tys : List TypeBinding} {vars : List Binding} {c : Id} {xs : List Value} {v : Value} {ts : List Ty}
    (hn : NoFn (.ADTV c (tag O tys tps) xs)) (ht : fieldTys P c (tag O tys tps) = some ts)
    (hl : xs.length = ts.length) (hx : ∀ p ∈ xs.zip ts, HasE O P p.2 p.1)
    (hst : ∀ p ∈ xs.zip ts, Stored O P p.2 p.1)
    (hv : fconstructA A Gs O P n (.Env tys vars) c tps xs = .Ok v) :
    v = .ADTV c (tag O tys tps) xs ∧ InvHolds O P c (tag O tys tps) xs := by
  rw [fconstructA] at hv
  simp only [env_types] at hv
  unfold InvHolds
  simp only [ctors, sorts]
  split at hv <;> try cases hv
  next c1 hc =>
  obtain ⟨k, s, fs'⟩ := c1
  dsimp only at hv
  split at hv <;> try cases hv
  next d hs =>
  obtain ⟨m, ys, inv, eq⟩ := d
  cases inv with
  | none =>
    cases hv
    refine ⟨rfl, fun _ _ _ _ _ _ _ h1 h2 => ?_⟩
    rw [hc] at h1; cases h1
    rw [hs] at h2; cases h2
  | some i =>
    dsimp only at hv
    split at hv <;> try cases hv
    next r hr =>
    have e : v = .ADTV c (tag O tys tps) xs ∧ (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
      split at hv
      · cases hv; exact ⟨rfl, .inl rfl⟩
      · split at hv <;> cases hv
        exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩
      · cases hv
    refine ⟨e.1, fun _ _ _ _ _ _ _ h1 h2 => ?_⟩
    rw [hc] at h1; cases h1
    rw [hs] at h2; cases h2
    rcases heldInv_or hi hs with hf | ⟨hf, hb, -⟩
    · exact ⟨tps, tys, n, r, rfl, call_graph_of h hG.1 (fun _ _ => rfl)
        (fun _ _ _ he _ h' => held_graph h heldIds_ctors hG.1 (fun _ _ => rfl) (fun s hs => ⟨hG.2 s hs, rfl⟩) he h')
        _ hf _ _ _ _ hr, e.2⟩
    · obtain ⟨m', hm⟩ := hR.reads c i ⟨k, s, fs', _, _, _, hc, hs, hb, hf⟩ _ xs ts hn ht hl hx hst tps tys n r rfl
        ((fcall_mono_allA hO hA (Int.le_refl n) i tps tys _).ok hr)
      exact ⟨tps, tys, m', r, rfl, hm, e.2⟩

end

end Inox.Joined
