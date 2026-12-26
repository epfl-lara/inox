/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotFacts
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
# The values of the query that hold quotients

A value of the query of a type that reaches quotients is what a value of the input is lowered to where
its parts of the datatypes of the quotients are their own classes (`up_own`): these are what
constructions of the quotients are lowered to (`ClassHyps.up_class`), and the values around them are
built of the values that their parts are of. So a construction of a quotient of such a representation
has a class (`ClassHyps.class_of_up`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (Shape)

/-- The kinds made of the instances `U`, which may be of quotients, by tuples and sets, and of the kinds
of the instances `W`. -/
def nestKind (W U : Id → Bool) : LK → Bool
  | .tuple ks => repKind W (.tuple ks) || nestKinds ks
  | .mset A e => repKind W (.mset A e) || nestKind W U e
  | .data s => W s || U s
  | k => repKind W k
where
  nestKinds : List LK → Bool
  | [] => true
  | k :: ks => nestKind W U k && nestKinds ks

section
variable [FunTyping] {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {W U : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {P : Value → Prop}

/-- **A value of a kind of `nestKind`, whose parts of the instances `U` are lowerings where `P` holds of
them, is a lowering.** -/
theorem up_own (hcl : ∀ xs, Cd.coll xs) {Wk : LK → Prop} (hWt : ∀ ks, Wk (.tuple ks) → ∀ k ∈ ks, Wk k)
    (hWs : ∀ A e, Wk (.mset A e) → Wk e)
    (hW : ∀ (k : LK) (v' : Value), repKind W k = true → setTags σ T k = true → Wk k →
      HasV D v' (kindLowTy nm k) → ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT)
    (hPt : ∀ vs, P (.TupleV vs) → ∀ v ∈ vs, P v) (hPs : ∀ B xs, P (.SetV B xs) → ∀ v ∈ xs, P v)
    (hU : ∀ (s c' : Id) (vs' : List Value), U s = true → HasV D (.ADTV c' [] vs') (.ADTType (nm s) []) →
      P (.ADTV c' [] vs') → (∃ v, Has K.kinds Cd (.data s) v ∧ VK K C (.data s) v (.ADTV c' [] vs') CT) ∨
        ∃ c ks, K.kinds c (T s) = some (s, ks) ∧ K c (T s) = some c' ∧ ks.all (nestKind W U) = true ∧
          ks.all (setTags σ T) = true ∧ (∀ k ∈ ks, Wk k) ∧ HasVs D vs' (ks.map (kindLowTy nm)) ∧
          (∀ v ∈ vs', P v) ∧
          (∀ vs, C.rep c (T s) vs = vs) ∧
          ∀ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) → Cd.data (.ADTV c (T s) vs)) :
    ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → nestKind W U k = true → setTags σ T k = true →
        Wk k → HasV D v' (kindLowTy nm k) → P v' → ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT) ∧
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (nestKind W U) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, Wk k) → HasVs D vs' (ks.map (kindLowTy nm)) →
          (∀ v' ∈ vs', P v') →
          ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs' CT := by
  have hlist : ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → nestKind W U k = true → setTags σ T k = true →
        Wk k → HasV D v' (kindLowTy nm k) → P v' → ∃ v, Has K.kinds Cd k v ∧ VK K C k v v' CT) →
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (nestKind W U) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, Wk k) → HasVs D vs' (ks.map (kindLowTy nm)) →
          (∀ v' ∈ vs', P v') →
          ∃ vs, Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs vs' CT := by
    intro n h1 ks
    induction ks with
    | nil =>
      intro vs' _ _ _ _ h _
      cases vs' with
      | nil => exact ⟨[], .tupleNil, trivial⟩
      | cons => simp [HasVs] at h
    | cons k ks ih =>
      intro vs' hn hk hg hwk h hP
      cases vs' with
      | nil => simp [HasVs] at h
      | cons v' vs' =>
      simp only [List.map_cons, HasVs] at h
      simp only [List.all_cons, Bool.and_eq_true] at hk hg
      obtain ⟨v, a1, a2⟩ := h1 k v' (hn _ (.head _)) hk.1 hg.1 (hwk _ (.head _)) h.1 (hP _ (.head _))
      obtain ⟨vs, b1, b2⟩ := ih vs' (fun w hw => hn w (.tail _ hw)) hk.2 hg.2 (fun k hk => hwk k (.tail _ hk))
        h.2 fun w hw => hP w (.tail _ hw)
      exact ⟨v :: vs, .tupleCons a1 b1, a2, b2⟩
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
    refine (fun h => ⟨h, hlist _ h⟩) fun k v' hn hk hg hwk h hP => ?_
    by_cases hr : repKind W k = true
    · exact hW k v' hr hg hwk h
    cases k <;> simp only [nestKind, hr, Bool.false_or, Bool.false_eq_true] at hk
    case tuple ks =>
      simp only [kindLowTy] at h
      cases v' <;> simp only [HasV] at h
      next vs' =>
      rw [kindLowTys_map] at h
      obtain ⟨vs, b1, b2⟩ := ih.2 ks vs' (fun w hw => Nat.lt_of_lt_of_le
        (Inox.Quotient.size_tuple hw) (Nat.le_of_lt_succ hn)) ((hall ks).symm.trans hk)
        ((setTagss_all _).symm.trans hg) (hWt ks hwk) h.2 (hPt _ hP)
      exact ⟨.TupleV vs, b1, b2⟩
    case mset A e =>
      simp only [kindLowTy] at h
      cases v' <;> simp only [HasV] at h
      next B xs' =>
      simp only [setTags, Bool.and_eq_true] at hg
      have he : erase (Inox.Lowered.kindTy σ T e) = Inox.Lowered.kindTy σ T e :=
        Option.some.inj (optTyEq_eq hg.1.2)
      obtain ⟨xs, h1, h2⟩ := pm_ex (xs := xs') (R := fun v' v => Has K.kinds Cd e v ∧ VK K C e v v' CT)
        fun x' hx' => ih.1 e x' (Nat.lt_of_lt_of_le (Inox.Quotient.size_set hx')
            (Nat.le_of_lt_succ hn)) hk hg.2 (hWs A e hwk) (hasVall_iff.mp h.2.2 x' hx') (hPs _ _ hP x' hx')
      have h2 : ∀ x ∈ dedupPrims xs, ∃ x' ∈ xs', _ := fun x hx => h2 x (mem_dedupPrims.mp hx)
      refine ⟨.SetV (Inox.Lowered.kindTy σ T e) (dedupPrims xs),
        .mset (fun x hx => ?_) (fun V hV => ?_) (dedupPrims_distinct xs) (hcl _), ?_⟩
      · obtain ⟨_, -, h, -⟩ := h2 x hx; exact h
      · rw [optTyEq_eq hg.1.1] at hV; cases hV; exact he
      · simp only [VK]
        refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
        · obtain ⟨x', hx', -, h⟩ := h2 x hx; exact ⟨x', hx', h⟩
        · obtain ⟨x, hx, -, h⟩ := h1 x' hx'; exact ⟨x, mem_dedupPrims.mpr hx, h⟩
    case data s =>
      simp only [repKind] at hr
      simp only [hr, Bool.false_or] at hk
      simp only [kindLowTy] at h
      cases v' with
      | ADTV c' tps vs' =>
        obtain rfl : tps = [] := by simp only [HasV] at h; exact h.1
        rcases hU s c' vs' hk h hP with h | ⟨c, ks, hc, hc', a1, a2, aw, a3, a4, a5, a6⟩
        · exact h
        obtain ⟨vs, b1, b2⟩ := ih.2 ks vs' (fun w hw => by
          have := List.sizeOf_lt_of_mem hw
          simp at hn
          omega) a1 a2 aw a3 a4
        exact ⟨.ADTV c (T s) vs, .data hc b1 (a6 vs b1),
          vk_adt_iff.mpr ⟨c', [], T s, ks, vs', rfl, hc', hc, by rw [a5]; exact b2⟩⟩
      | _ => simp [HasV] at h

end

section
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {D : List Data} {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}
  {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop} {S : List Id}
  (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- A value of the datatype of a quotient that is its own class is what a construction of the quotient is
lowered to. -/
theorem ClassHyps.up_class {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : qArg S (.ADTType (nm s) []) = true)
    (hG : G q.g = some (absBy K Cd C CT (LowTyped D nm) c tps s k)) {x' : Value}
    (hv : HasV D (.ADTV q.c [] [x']) (.ADTType (nm s) []))
    (h : Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) (.ADTV q.c [] [x'])) :
    ∃ v, Has K.kinds Cd (.data s) v ∧ VK K C (.data s) v (.ADTV q.c [] [x']) CT := by
  have hs := H.kinds.quot hf hc
  have hk := H.repb _ _ _ _ _ hf hc hs
  obtain ⟨n, w', hn, hwT, hw⟩ := h
  have h0 : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hn; cases hn
  rw [fcall_graph hG h0] at hn
  obtain ⟨hwT, _, _, x, _, e, -, hx, hdx, hvx, hvw⟩ := absBy_some hn
  cases e
  have hX : Has K.kinds Cd (.data s) (.ADTV c tps [x]) := .data hc (.tupleCons hx .tupleNil) hdx
  refine ⟨_, hX, ?_⟩
  obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec H.sound H.kinds H.reps H.laws hs hf hX
  obtain ⟨c1, tps1, vs, c2, tps2, tps0, ks, vs', e, rfl, k1, k2, hvs⟩ := vk_data_inv hvw
  cases e
  obtain rfl : tps0 = tps := (H.kinds.eqOk _ _ _ _ k2 hs).2.symm.trans (H.kinds.eqOk _ _ _ _ hc hs).2
  rw [hc] at k2; cases k2
  rw [hc'] at k1; cases k1
  rw [H.rep, e2] at hvs
  match vs', hvs with
  | [y'], hvs =>
  have hy : Has K.kinds Cd k y := by
    cases e3 with
    | data h1 h2 _ => rw [hc] at h1; cases h1; cases h2 with | tupleCons h2 _ => exact h2
  suffices e : Inox.Quotient.Veq O Ps x y true from vk_adt_iff.mpr ⟨q.c, [], tps0, [k], [x'], rfl, hc', hc, by
    rw [H.rep, e2]; exact ⟨(H.veq_low (H.keysOf hf hc) hk hx hy hvx).1 e, trivial⟩⟩
  obtain ⟨-, ⟨d1, i1, fs, h1, hdn, h3⟩, -⟩ := H.data _ _ _ _ _ hc hs hc'
  have h1' := h1
  simp only [LowTyped, kindLowTy, HasV, h1, Option.some.injEq, Prod.mk.injEq] at hv hwT
  obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a1⟩ := hv
  obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a2⟩ := hwT
  rw [h3] at a1 a2
  refine (H.veq_iff (H.keysOf hf hc) hk hx hy hvx hvs.1 (U := kindLowTy nm k) ?_ a1.1 a2.1).2 ?_
  · obtain ⟨hdm, hcm⟩ := findCtor_spec h1'
    simp only [qArg, List.contains_iff_mem] at hp
    have hfo := List.all_eq_true.mp H.fo _ hp
    simp only [foData, ← hdn, findData_of_mem H.dataOk.nodup hdm, List.all_eq_true] at hfo
    have hfo := hfo _ (List.mem_of_getElem? hcm)
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (h3 ▸ List.mem_singleton.mpr rfl :
      kindLowTy nm k ∈ fs.map Prod.snd)
    exact e ▸ hfo p hp
  · simp only [trV, h1', trVs] at hw
    injection hw with _ hw
    exact hw.symm

/-- A construction of a quotient whose representation is what one of the input is lowered to has a class,
which is its own. -/
theorem ClassHyps.class_of_up {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : qArg S (.ADTType (nm s) []) = true) (hd : q.d = nm s)
    (hG : G q.g = some (absBy K Cd C CT (LowTyped D nm) c tps s k)) {x x' : Value}
    (hx : Has K.kinds Cd k x) (hdx : Cd.data (.ADTV c tps [x])) (hvx : VK K C k x x' CT) :
    ∃ w, Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) w ∧ HasV D w (.ADTType q.d []) ∧
      Inox.Certify.ClassOf G O P D q w w := by
  have h1 : ¬ (1 : Int) ≤ 0 := by decide
  obtain ⟨w', a1, a2⟩ := H.abs hf hc hx hdx hvx
  have a1 := a1 _ [] hc'
  have hT := (absBy_some a1).1
  obtain ⟨w'', b1, b2, b3⟩ := own_class H hf hc hc' hp (.data hc (.tupleCons hx .tupleNil) hdx) a2 hT
  exact ⟨w', ⟨1, w', by rw [fcall_graph hG h1]; exact a1, hd ▸ hT, rfl⟩, hd ▸ hT,
    ⟨1, w'', by rw [fcall_graph hG h1]; exact b1, hd ▸ b2, b3⟩⟩

end

end Inox.Joined
