/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NestFacts
public import Inox.Joined.StoredUp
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
# Values of the query that hold quotients, as lowerings of stored values

A value of the query of a type that reaches quotients is what a value of the input is lowered to where its
parts of the datatypes of the quotients are their own classes (`up_own`): these are what constructions of the
quotients are lowered to (`ClassHyps.up_class`), and the values around them are built of the values that their
parts are of. The sets of that value are ones that the semantics admits: a set of values of quotients keeps one
element for each class of what they are lowered to (`ElRel.dedup`), which the equivalence of the quotient finds
different. So a representation of a quotient may hold sets of values of other quotients.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (Stored Veq)

section
variable [FunTyping] {O : Oracle} {Ps P : Program} {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {W U : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {Q : Value → Prop}

/-- **A value of a kind of `nestKind`, whose parts of the instances `U` are lowerings where `Q`
holds of them, is the lowering of a value whose sets the semantics admits.** -/
theorem up_own (hO : O.Sound) (hcl : Cd.DistColl O Ps)
    {Wk : LK → Prop} (hWt : ∀ ks, Wk (.tuple ks) → ∀ k ∈ ks, Wk k) (hWs : ∀ A e, Wk (.mset A e) → Wk e)
    (hW : ∀ (k : LK) (v' : Value), repKind W k = true → setTags σ T k = true → Wk k →
      HasV D v' (kindLowTy nm k) →
      ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT ∧ Stored O Ps (Inox.Lowered.kindTy σ T k) v)
    (hPt : ∀ vs, Q (.TupleV vs) → ∀ v ∈ vs, Q v) (hPs : ∀ B xs, Q (.SetV B xs) → ∀ v ∈ xs, Q v)
    (hEl : ∀ e, nestKind W U e = true → ElRel O Ps P fun x x' =>
      Has K.kinds Cd e x ∧ VK K C e x x' CT)
    (hH : ∀ e a b, nestKind W U e = true → Has K.kinds Cd e a → Has K.kinds Cd e b → ∃ r, Veq O Ps a b r)
    (hNF : ∀ e a, nestKind W U e = true → Has K.kinds Cd e a → contains_function a = false)
    (hU : ∀ (s c' : Id) (vs' : List Value), U s = true → HasV D (.ADTV c' [] vs') (.ADTType (nm s) []) →
      Q (.ADTV c' [] vs') → (∃ v, Has K.kinds Cd (.data s) v ∧ VK K C (.data s) v (.ADTV c' [] vs') CT) ∨
        ∃ c ks, K.kinds c (T s) = some (s, ks) ∧ K c (T s) = some c' ∧ ks.all (nestKind W U) = true ∧
          ks.all (setTags σ T) = true ∧ (∀ k ∈ ks, Wk k) ∧ HasVs D vs' (ks.map (kindLowTy nm)) ∧
          (∀ v ∈ vs', Q v) ∧ (∀ vs, C.rep c (T s) vs = vs) ∧
          ∀ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) →
            (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1) →
              Cd.data (.ADTV c (T s) vs)) :
    ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → nestKind W U k = true → setTags σ T k = true →
        Wk k → HasV D v' (kindLowTy nm k) → Q v' →
          ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT ∧ Stored O Ps (Inox.Lowered.kindTy σ T k) v) ∧
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (nestKind W U) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, Wk k) → HasVs D vs' (ks.map (kindLowTy nm)) →
          (∀ v' ∈ vs', Q v') →
          ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs' CT ∧
            ∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1 := by
  have hlist : ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → nestKind W U k = true →
        setTags σ T k = true → Wk k → HasV D v' (kindLowTy nm k) → Q v' →
          ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT ∧ Stored O Ps (Inox.Lowered.kindTy σ T k) v) →
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (nestKind W U) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, Wk k) → HasVs D vs' (ks.map (kindLowTy nm)) →
          (∀ v' ∈ vs', Q v') →
          ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs' CT ∧
            ∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1 := by
    intro n h1 ks
    induction ks with
    | nil =>
      intro vs' _ _ _ _ h _
      cases vs' with
      | nil => exact ⟨[], .tupleNil, trivial, by simp⟩
      | cons => simp [HasVs] at h
    | cons k ks ih =>
      intro vs' hn hk hg hs h hP
      cases vs' with
      | nil => simp [HasVs] at h
      | cons v' vs' =>
      simp only [List.map_cons, HasVs] at h
      simp only [List.all_cons, Bool.and_eq_true] at hk hg
      obtain ⟨v, a1, a2, a3⟩ := h1 k v' (hn _ (.head _)) hk.1 hg.1 (hs _ (.head _)) h.1 (hP _ (.head _))
      obtain ⟨vs, b1, b2, b3⟩ := ih vs' (fun w hw => hn w (.tail _ hw)) hk.2 hg.2 (fun k hk => hs k (.tail _ hk)) h.2
        fun w hw => hP w (.tail _ hw)
      refine ⟨v :: vs, .tupleCons a1 b1, ⟨a2, b2⟩, fun p hp => ?_⟩
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact a3
      · exact b3 p hp
  have hall : ∀ ks, nestKind.nestKinds W U ks = ks.all (nestKind W U) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp only [nestKind.nestKinds, List.all_cons, ih]
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      hlist 0 fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    refine (fun h => ⟨h, hlist _ h⟩) fun k v' hn hk hg hs h hP => ?_
    by_cases hr : repKind W k = true
    · exact hW k v' hr hg hs h
    cases k <;> simp only [nestKind, hr, Bool.false_or, Bool.false_eq_true] at hk
    case tuple ks =>
      simp only [kindLowTy] at h
      cases v' <;> simp only [HasV] at h
      next vs' =>
      rw [kindLowTys_map] at h
      obtain ⟨vs, b1, b2, b3⟩ := ih.2 ks vs' (fun w hw => Nat.lt_of_lt_of_le
        (Inox.Quotient.size_tuple hw) (Nat.le_of_lt_succ hn)) ((hall ks).symm.trans hk)
        ((setTagss_all _).symm.trans hg) (hWt ks hs) h.2 (hPt _ hP)
      exact ⟨.TupleV vs, b1, b2, .tuple (kindTys_map (σ := σ) (D := T) ks ▸ b3)⟩
    case mset A e =>
      simp only [kindLowTy] at h
      cases v' <;> simp only [HasV] at h
      next B xs' =>
      simp only [setTags, Bool.and_eq_true] at hg
      have he : erase (Inox.Lowered.kindTy σ T e) = Inox.Lowered.kindTy σ T e :=
        Option.some.inj (optTyEq_eq hg.1.2)
      obtain ⟨xs, h1, h2⟩ := pm_ex (xs := xs') (R := fun v' v =>
        (Has K.kinds Cd e v ∧ VK K C e v v' CT) ∧ Stored O Ps (Inox.Lowered.kindTy σ T e) v)
        fun x' hx' => let ⟨v, a1, a2, a3⟩ := ih.1 e x' (Nat.lt_of_lt_of_le (Inox.Quotient.size_set hx')
            (Nat.le_of_lt_succ hn)) hk hg.2 (hWs A e hs) (hasVall_iff.mp h.2.2 x' hx') (hPs _ _ hP x' hx')
          ⟨v, ⟨a1, a2⟩, a3⟩
      have hpm : Pm (fun x x' => Has K.kinds Cd e x ∧ VK K C e x x' CT) xs xs' :=
        ⟨fun x hx => let ⟨x', hx', a⟩ := h2 x hx; ⟨x', hx', a.1⟩,
          fun x' hx' => let ⟨x, hx, a⟩ := h1 x' hx'; ⟨x, hx, a.1⟩⟩
      obtain ⟨ys, hsub, hnd, hpm', n0, hdist⟩ := (hEl e hk).dedup hO hpm
        (fun x hx => hNF e x hk (h2 x hx).choose_spec.2.1.1)
        (fun a ha b hb => hH e a b hk (h2 a ha).choose_spec.2.1.1 (h2 b hb).choose_spec.2.1.1)
      have h2 : ∀ x ∈ ys, ∃ x' ∈ xs', _ := fun x hx => h2 x (hsub.subset hx)
      refine ⟨.SetV (Inox.Lowered.kindTy σ T e) ys,
        .mset (fun x hx => ?_) (fun V hV => ?_) (Inox.prims_distinct_of_nodup hnd) (hcl _ ⟨n0, hdist⟩), ?_,
        .set he ⟨n0, hdist⟩ fun x hx => ?_⟩
      · obtain ⟨_, -, ⟨h, -⟩, -⟩ := h2 x hx; exact h
      · rw [optTyEq_eq hg.1.1] at hV; cases hV; exact he
      · simp only [VK]
        refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
        · obtain ⟨x', hx', ⟨-, h⟩, -⟩ := h2 x hx; exact ⟨x', hx', h⟩
        · obtain ⟨x, hx, -, h⟩ := hpm'.2 x' hx'; exact ⟨x, hx, h⟩
      · obtain ⟨_, -, -, h⟩ := h2 x hx; exact h
    case data s =>
      simp only [repKind] at hr
      simp only [hr, Bool.false_or] at hk
      simp only [kindLowTy] at h
      cases v' with
      | ADTV c' tps vs' =>
        obtain rfl : tps = [] := by simp only [HasV] at h; exact h.1
        rcases hU s c' vs' hk h hP with h | ⟨c, ks, hc, hc', a1, a2, a0, a3, a4, a5, a6⟩
        · obtain ⟨v, h1, h2⟩ := h; exact ⟨v, h1, h2, .flat rfl⟩
        obtain ⟨vs, b1, b2, b3⟩ := ih.2 ks vs' (fun w hw => by
          have := List.sizeOf_lt_of_mem hw
          simp at hn
          omega) a1 a2 a0 a3 a4
        exact ⟨.ADTV c (T s) vs, .data hc b1 (a6 vs b1 b3),
          vk_adt_iff.mpr ⟨c', [], T s, ks, vs', rfl, hc', hc, by rw [a5]; exact b2⟩, .flat rfl⟩
      | _ => simp [HasV] at h

end

end Inox.Joined
