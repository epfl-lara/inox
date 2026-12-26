/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotFacts
public import Inox.Joined.StoredTypes
public import Inox.Lowered.ElDedup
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
# Values of the query that are lowerings of stored values

`up_ex` gives, for a value of the query of a type whose datatypes have no quotient, a value of the input of
the same shape that it is the lowering of. Where the kinds hold no map (`storedK`), that value can also be
one whose sets the semantics admits (`Stored`), as the typing of a construction asks of its fields: of the
elements built for those of a set of the query, the set keeps one for each normal form of what they are
lowered to (`ElRel.dedup`), and the program finds these different (`up_stored`). So the fields of the
constructions may be sets of any values of such kinds, of datatypes, tuples or sets.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE ctorSort Stored Veq)

/-- The kinds without maps outside of datatypes, whose values are of types without maps. -/
def storedK : LK → Bool
  | .tuple ks => storedKs ks
  | .mset _ e => storedK e
  | .mmap _ _ _ _ => false
  | _ => true
where
  storedKs : List LK → Bool
  | [] => true
  | k :: ks => storedK k && storedKs ks

theorem storedK_tuple {ks : List LK} : storedK (.tuple ks) = ks.all storedK := by
  simp only [storedK]
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [storedK.storedKs, List.all_cons, ih]

section
variable [FunTyping] {O : Oracle} {Ps P : Program} {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {E W : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}

/-- **A value of a type of the query whose datatypes are of `W`, which have no quotient, and without maps, is
the lowering of a value of the kind of that type whose sets the semantics admits.** -/
theorem up_stored (hO : O.Sound) (hcl : ∀ xs, Cd.coll xs) (hK : KindTys Ps K.kinds E T σ) (hD : KindData D K E nm) (hKF : KindsFn K.kinds)
    (hsort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, K.kinds c tps = some (s, ks) →
      ctorSort Ps c = some (σ s))
    (hUp : CtorsUp D K W T nm) (hWE : ∀ s, W s = true → E s = true)
    (hW : ∀ c θ s ks, K.kinds c θ = some (s, ks) → W s = true → ks.all (repKind W) = true)
    (hSt : ∀ c θ s ks, K.kinds c θ = some (s, ks) → W s = true → ks.all storedK = true)
    (hEl : ∀ e, repKind W e = true → ElRel O Ps P fun x x' => Has K.kinds Cd e x ∧ VK K C e x x' CT)
    (hH : ∀ e a b, repKind W e = true → Has K.kinds Cd e a → Has K.kinds Cd e b → ∃ r, Veq O Ps a b r)
    (hrep : ∀ c θ s ks vs, K.kinds c θ = some (s, ks) → W s = true → C.rep c θ vs = vs)
    (hd : ∀ v, TypedData O Ps K.kinds E v → Cd.data v)
    (hty : ∀ c s ks vs, K.kinds c (T s) = some (s, ks) → W s = true → vs.length = ks.length →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1) →
        ∃ env args, O.has_type Ps env (.ADTV c (T s) vs) (.ADTType (σ s) args) = true) :
    ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true → setTags σ T k = true →
        storedK k = true → WrapsOk D nm k → HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧
          Has K.kinds Cd k v ∧ Own.VK K C k v v' CT ∧ RepV C.rep v v ∧
          Stored O Ps (Inox.Lowered.kindTy σ T k) v) ∧
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        ks.all (setTags σ T) = true → ks.all storedK = true → (∀ k ∈ ks, WrapsOk D nm k) →
          HasVs D vs' (ks.map (kindLowTy nm)) →
          ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1) := by
  have hlist : ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true → setTags σ T k = true →
        storedK k = true → WrapsOk D nm k → HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧
          Has K.kinds Cd k v ∧ Own.VK K C k v v' CT ∧ RepV C.rep v v ∧
          Stored O Ps (Inox.Lowered.kindTy σ T k) v) →
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        ks.all (setTags σ T) = true → ks.all storedK = true → (∀ k ∈ ks, WrapsOk D nm k) →
          HasVs D vs' (ks.map (kindLowTy nm)) →
          ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), Stored O Ps p.2 p.1) := by
    intro n h1 ks
    induction ks with
    | nil =>
      intro vs' _ _ _ _ _ h
      cases vs' with
      | nil => exact ⟨[], rfl, by simp, .tupleNil, trivial, .nil, by simp⟩
      | cons => simp [HasVs] at h
    | cons k ks ih =>
      intro vs' hn hk hg hs hwk h
      cases vs' with
      | nil => simp [HasVs] at h
      | cons v' vs' =>
      simp only [List.map_cons, HasVs] at h
      simp only [List.all_cons, Bool.and_eq_true] at hk hg hs
      obtain ⟨v, a1, a2, a3, a4, a5⟩ := h1 k v' (hn _ (.head _)) hk.1 hg.1 hs.1 (hwk _ (.head _)) h.1
      obtain ⟨vs, b0, b1, b2, b3, b4, b5⟩ := ih vs' (fun w hw => hn w (.tail _ hw)) hk.2 hg.2 hs.2
        (fun k hk => hwk k (.tail _ hk)) h.2
      refine ⟨v :: vs, by simp [b0], ?_, .tupleCons a2 b2, ⟨a3, b3⟩, .cons a4 b4, ?_⟩
      all_goals
        intro p hp
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
      · exact a1
      · exact b1 p hp
      · exact a5
      · exact b5 p hp
  have hF : FoCtors W K.kinds := ⟨hKF, fun c s tps ks hc hs =>
    repKinds_foKs (by rw [repKinds_all]; exact hW _ _ _ _ hc hs)⟩
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      hlist 0 fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    refine (fun h => ⟨h, hlist _ h⟩) fun k v' hn hk hg hs hwk h => ?_
    cases k <;> simp only [repKind, Bool.false_eq_true] at hk <;> simp only [kindLowTy] at h
    case int =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .int _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl, .flat rfl⟩
    case bool =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .bool _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl, .flat rfl⟩
    case str =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using valid_chars_of h), .str h, ⟨⟨_, rfl, h⟩, rfl⟩,
        .leaf rfl, .flat rfl⟩
    case real =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨q, rfl, rfl⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using canon_of_rat q), .real (canon_of_rat q),
        ⟨⟨_, _, rfl, canon_of_rat q⟩, rfl⟩, .leaf rfl, .flat rfl⟩
    case bv s w =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type, pow2_eq (Int.le_of_lt h.1)] using h.2), .bv h,
        ⟨⟨_, rfl, h⟩, rfl⟩, .leaf rfl, .flat rfl⟩
    case char =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h0, h1, h2⟩ := h
      have h3 : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
      have h4 := h2
      rw [h3] at h4
      refine ⟨.CharV _, .prim ?_, .char ⟨h1, h4⟩, ⟨_, rfl, rfl, h0, h1, h2⟩, .leaf rfl, .flat rfl⟩
      simp [Inox.Lowered.kindTy, h1, h4]
    case sbv w =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type, pow2_eq (Int.le_of_lt h.1)] using h.2), .sbv h,
        ⟨_, rfl, rfl, h⟩, .leaf rfl, .flat rfl⟩
    case wrap w =>
      obtain ⟨⟨d, j, f, hf, hd⟩, hu⟩ := hwk w.2 (by simp [wrapsIn])
      obtain ⟨c', vs, d', i', fs', rfl, hf', hd', hvs⟩ := hasV_data h
      cases hu _ _ _ _ hf' (hd'.trans hd.symm |>.trans hd)
      rw [hf] at hf'
      cases hf'
      match vs, hvs with
      | [x], .cons hx .nil =>
        cases x <;> simp only [HasV] at hx
        next i =>
        exact ⟨.GenericV w.1 i, .generic, .wrap i, ⟨i, [], rfl, rfl⟩, .leaf rfl, .flat rfl⟩
    case tuple ks =>
      cases v' <;> simp only [HasV] at h
      next vs' =>
      rw [kindLowTys_map] at h
      obtain ⟨vs, b0, b1, b2, b3, b4, b5⟩ := ih.2 ks vs' (fun w hw => Nat.lt_of_lt_of_le
        (Inox.Quotient.size_tuple hw) (Nat.le_of_lt_succ hn)) (repKind_tuple.symm.trans hk)
        ((setTagss_all _).symm.trans hg) (storedK_tuple.symm.trans hs) (wrapsOk_tuple hwk) h.2
      exact ⟨.TupleV vs, .tuple (by simpa [kindTys_map] using b0) (kindTys_map (σ := σ) (D := T) ks ▸ b1),
        b2, b3, .tuple b4, .tuple (kindTys_map (σ := σ) (D := T) ks ▸ b5)⟩
    case mset A e =>
      cases v' <;> simp only [HasV] at h
      next B xs' =>
      simp only [setTags, Bool.and_eq_true] at hg
      simp only [storedK] at hs
      have he : erase (Inox.Lowered.kindTy σ T e) = Inox.Lowered.kindTy σ T e :=
        Option.some.inj (optTyEq_eq hg.1.2)
      obtain ⟨xs, h1, h2⟩ := pm_ex (xs := xs') (R := fun v' v =>
        HasE O Ps (Inox.Lowered.kindTy σ T e) v ∧ Has K.kinds Cd e v ∧ Own.VK K C e v v' CT ∧
          RepV C.rep v v ∧ Stored O Ps (Inox.Lowered.kindTy σ T e) v) fun x' hx' =>
            ih.1 e x' (Nat.lt_of_lt_of_le (Inox.Quotient.size_set hx') (Nat.le_of_lt_succ hn)) hk hg.2 hs
              (wrapsOk_set hwk) (hasVall_iff.mp h.2.2 x' hx')
      have hpm : Pm (fun x x' => Has K.kinds Cd e x ∧ VK K C e x x' CT) xs xs' :=
        ⟨fun x hx => let ⟨x', hx', a⟩ := h2 x hx; ⟨x', hx', a.2.1, vk_rep.mpr ⟨x, a.2.2.2.1, a.2.2.1⟩⟩,
          fun x' hx' => let ⟨x, hx, a⟩ := h1 x' hx'; ⟨x, hx, a.2.1, vk_rep.mpr ⟨x, a.2.2.2.1, a.2.2.1⟩⟩⟩
      have hfo := repKind_foK hk
      obtain ⟨ys, hsub, hnd, hpm', n0, hdist⟩ := (hEl e hk).dedup hO hpm
        (fun x hx => let ⟨_, _, a⟩ := h2 x hx; foV_noClo (has_foV hF a.2.1 hfo))
        (fun a ha b hb => hH e a b hk (h2 a ha).choose_spec.2.2.1 (h2 b hb).choose_spec.2.2.1)
      have h2 : ∀ x ∈ ys, ∃ x' ∈ xs', _ := fun x hx => h2 x (hsub.subset hx)
      refine ⟨.SetV (Inox.Lowered.kindTy σ T e) ys,
        .set he (Inox.prims_distinct_of_nodup hnd) fun x hx => ?_,
        .mset (fun x hx => ?_) (fun U hU => ?_) (Inox.prims_distinct_of_nodup hnd) (hcl _),
        ⟨fun x hx => ?_, fun x' hx' => ?_⟩, .set (repVs_of_mem fun x hx => ?_),
        .set he ⟨n0, hdist⟩ fun x hx => ?_⟩
      · obtain ⟨_, -, h, -⟩ := h2 x hx; exact h
      · obtain ⟨_, -, -, h, -⟩ := h2 x hx; exact h
      · rw [optTyEq_eq hg.1.1] at hU; cases hU; exact he
      · obtain ⟨x', hx', -, -, h, -⟩ := h2 x hx; exact ⟨x', hx', h⟩
      · obtain ⟨x, hx, -, h⟩ := hpm'.2 x' hx'
        obtain ⟨u, hu, h⟩ := vk_rep.mp h
        obtain ⟨_, -, -, -, -, hr, -⟩ := h2 x hx
        cases repV_det hu hr
        exact ⟨x, hx, h⟩
      · obtain ⟨_, -, -, -, -, h, -⟩ := h2 x hx; exact h
      · obtain ⟨_, -, -, -, -, -, h⟩ := h2 x hx; exact h
    case mmap => simp [storedK] at hs
    case data s =>
      cases v' <;> simp only [HasV] at h
      next c' tps vs' =>
      obtain ⟨rfl, d, i, fs, hf, hds, hvs⟩ := h
      obtain ⟨c, ks, hc, hks⟩ := hUp s c' d i fs hk hf hds
      obtain ⟨-, ⟨d2, i2, fs2, hf2, -, hfs⟩, hwks⟩ := hD c _ s ks c' hks (hWE s hk) hc
      rw [hf] at hf2
      cases hf2
      rw [hfs] at hvs
      obtain ⟨vs, b0, b1, b2, b3, b4, b5⟩ := ih.2 ks vs' (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp at hn
        omega) (hW _ _ _ _ hks hk) (hK.tags hks (hWE s hk)) (hSt _ _ _ _ hks hk) hwks hvs
      obtain ⟨env, args, ht⟩ := hty c s ks vs hks hk b0 b1 b5
      refine ⟨.ADTV c (T s) vs, .adt (hsort hks) (hK.fields hks (hWE s hk)) (by simpa using b0) b1 ⟨env, args, ht⟩,
        .data hks b2 (hd _ ?_), Own.vk_data.mpr (.mk hc hks (Own.vks_rels.mp b3)),
        .adt (by rw [hrep _ _ _ _ _ hks hk]; exact b4), .flat rfl⟩
      rintro c1 tps1 vs1 s1 ks1 e h1 -
      cases e
      cases hks.symm.trans h1
      exact ⟨_, env, args, hsort hks, ht⟩


end

end Inox.Joined
