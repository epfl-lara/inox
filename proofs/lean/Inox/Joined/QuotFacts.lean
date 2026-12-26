/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
public import Inox.Joined.ElemOnto
public import Inox.Joined.InputGraph
public import Inox.Joined.QuotAbs
public import Inox.Joined.QuotCall
public import Inox.Lowered.QuotientApps
public import Inox.Certify.ClassOk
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
# What the graph of a link says of the quotients of the query

The values of the datatypes of the query that hold no quotient are the lowerings of the values of the
input of the same shape (`up_ex`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE ctorSort)

/-- Each constructor of the datatypes of `W` is that of a constructor of the kinds, at the type
arguments of the datatype. -/
def CtorsUp (D : List Data) (K : CMap) (W : Id → Bool) (T : Id → List Ty) (nm : Id → Id) : Prop :=
  ∀ s c' d i fs, W s = true → findCtor D c' = some (d, i, fs) → d.name = nm s →
    ∃ c ks, K c (T s) = some c' ∧ K.kinds c (T s) = some (s, ks)

/-- The numerator and the denominator of a rational number are those of a value of the reals. -/
theorem canon_of_rat (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) q.den = 1 := by
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  have h : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  rw [h, gcd_nat]
  exact_mod_cast q.reduced

section
variable [FunTyping] {O : Oracle} {Ps : Program} {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {E W : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}

/-- The elements `xs`, with one of the occurrences of each that equality compares as values. -/
noncomputable def dedupPrims : List Value → List Value
  | [] => []
  | x :: xs => if eq_prim x && mem_value x xs then dedupPrims xs else x :: dedupPrims xs

omit [FunTyping] in
theorem mem_dedupPrims {a : Value} : ∀ {xs : List Value}, a ∈ dedupPrims xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    rw [dedupPrims]
    split
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff] at h
      rw [mem_dedupPrims, List.mem_cons]
      exact ⟨.inr, fun hm => hm.elim (fun e => e ▸ h.2) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedupPrims]

omit [FunTyping] in
theorem dedupPrims_distinct : ∀ xs : List Value, prims_distinct (dedupPrims xs) = true
  | [] => by simp [dedupPrims, prims_distinct]
  | x :: xs => by
    rw [dedupPrims]
    split
    · exact dedupPrims_distinct xs
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff, not_and] at h
      exact prims_distinct_cons (fun hp hm => h hp (mem_dedupPrims.mp hm)) (dedupPrims_distinct xs)

omit [FunTyping] in
theorem repVs_of_mem {rep : Id → List Ty → List Value → List Value} : ∀ {vs : List Value},
    (∀ v ∈ vs, RepV rep v v) → RepVs rep vs vs
  | [], _ => .nil
  | v :: _, h => .cons (h v (.head _)) (repVs_of_mem fun w hw => h w (.tail _ hw))

/-- A value of a type of the query whose datatypes are of `W`, which have no quotient, is the lowering
of a value of the kind of that type. -/
theorem up_ex (hcl : ∀ xs, Cd.coll xs) (hK : KindTys Ps K.kinds E T σ) (hD : KindData D K E nm) (hKF : KindsFn K.kinds)
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hsort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, K.kinds c tps = some (s, ks) →
      ctorSort Ps c = some (σ s))
    (hUp : CtorsUp D K W T nm) (hWE : ∀ s, W s = true → E s = true)
    (hW : ∀ c θ s ks, K.kinds c θ = some (s, ks) → W s = true → ks.all (repKind W) = true)
    (hrep : ∀ c θ s ks vs, K.kinds c θ = some (s, ks) → W s = true → C.rep c θ vs = vs)
    (hd : ∀ v, TypedData O Ps K.kinds E v → Cd.data v)
    (hty : ∀ c s ks vs, K.kinds c (T s) = some (s, ks) → W s = true → vs.length = ks.length →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) →
        ∃ env args, O.has_type Ps env (.ADTV c (T s) vs) (.ADTType (σ s) args) = true) :
    ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true → setTags σ T k = true →
        WrapsOk D nm k → HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧ Has K.kinds Cd k v ∧
          Own.VK K C k v v' CT ∧ RepV C.rep v v) ∧
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, WrapsOk D nm k) → HasVs D vs' (ks.map (kindLowTy nm)) →
        ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs := by
  have hlist : ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true → setTags σ T k = true →
        WrapsOk D nm k → HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧ Has K.kinds Cd k v ∧
          Own.VK K C k v v' CT ∧ RepV C.rep v v) →
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        ks.all (setTags σ T) = true → (∀ k ∈ ks, WrapsOk D nm k) → HasVs D vs' (ks.map (kindLowTy nm)) →
        ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs := by
    intro n h1 ks
    induction ks with
    | nil =>
      intro vs' _ _ _ _ h
      cases vs' with
      | nil => exact ⟨[], rfl, by simp, .tupleNil, trivial, .nil⟩
      | cons => simp [HasVs] at h
    | cons k ks ih =>
      intro vs' hn hk hg hwk h
      cases vs' with
      | nil => simp [HasVs] at h
      | cons v' vs' =>
      simp only [List.map_cons, HasVs] at h
      simp only [List.all_cons, Bool.and_eq_true] at hk hg
      obtain ⟨v, a1, a2, a3, a4⟩ := h1 k v' (hn _ (.head _)) hk.1 hg.1 (hwk _ (.head _)) h.1
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih vs' (fun w hw => hn w (.tail _ hw)) hk.2 hg.2
        (fun k hk => hwk k (.tail _ hk)) h.2
      refine ⟨v :: vs, by simp [b0], ?_, .tupleCons a2 b2, ⟨a3, b3⟩, .cons a4 b4⟩
      intro p hp
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact a1
      · exact b1 p hp
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      hlist 0 fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    refine (fun h => ⟨h, hlist _ h⟩) fun k v' hn hk hg hwk h => ?_
    cases k <;> simp only [repKind, Bool.false_eq_true] at hk <;> simp only [kindLowTy] at h
    case int =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .int _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case bool =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .bool _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case str =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using valid_chars_of h), .str h, ⟨⟨_, rfl, h⟩, rfl⟩, .leaf rfl⟩
    case real =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨q, rfl, rfl⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using canon_of_rat q), .real (canon_of_rat q),
        ⟨⟨_, _, rfl, canon_of_rat q⟩, rfl⟩, .leaf rfl⟩
    case bv s w =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type, pow2_eq (Int.le_of_lt h.1)] using h.2), .bv h, ⟨⟨_, rfl, h⟩, rfl⟩, .leaf rfl⟩
    case char =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h0, h1, h2⟩ := h
      have h3 : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
      have h4 := h2
      rw [h3] at h4
      refine ⟨.CharV _, .prim ?_, .char ⟨h1, h4⟩, ⟨_, rfl, rfl, h0, h1, h2⟩, .leaf rfl⟩
      simp [Inox.Lowered.kindTy, prim_has_type, h1, h4]
    case sbv w =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type, pow2_eq (Int.le_of_lt h.1)] using h.2), .sbv h, ⟨_, rfl, rfl, h⟩, .leaf rfl⟩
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
        exact ⟨.GenericV w.1 i, .generic, .wrap i, ⟨i, [], rfl, rfl⟩, .leaf rfl⟩
    case tuple ks =>
      cases v' <;> simp only [HasV] at h
      next vs' =>
      rw [kindLowTys_map] at h
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih.2 ks vs' (fun w hw => Nat.lt_of_lt_of_le
        (Inox.Quotient.size_tuple hw) (Nat.le_of_lt_succ hn)) (repKind_tuple.symm.trans hk) ((setTagss_all _).symm.trans hg) (wrapsOk_tuple hwk) h.2
      exact ⟨.TupleV vs, .tuple (by simpa [kindTys_map] using b0) (kindTys_map (σ := σ) (D := T) ks ▸ b1),
        b2, b3, .tuple b4⟩
    case mset A e =>
      cases v' <;> simp only [HasV] at h
      next B xs' =>
      simp only [setTags, Bool.and_eq_true] at hg
      have he : erase (Inox.Lowered.kindTy σ T e) = Inox.Lowered.kindTy σ T e :=
        Option.some.inj (optTyEq_eq hg.1.2)
      obtain ⟨xs, h1, h2⟩ := pm_ex (xs := xs') (R := fun v' v =>
        HasE O Ps (Inox.Lowered.kindTy σ T e) v ∧ Has K.kinds Cd e v ∧ Own.VK K C e v v' CT ∧
          RepV C.rep v v) fun x' hx' => ih.1 e x' (Nat.lt_of_lt_of_le (Inox.Quotient.size_set hx')
            (Nat.le_of_lt_succ hn)) hk hg.2 (wrapsOk_set hwk) (hasVall_iff.mp h.2.2 x' hx')
      have h2 : ∀ x ∈ dedupPrims xs, ∃ x' ∈ xs', _ := fun x hx => h2 x (mem_dedupPrims.mp hx)
      refine ⟨.SetV (Inox.Lowered.kindTy σ T e) (dedupPrims xs),
        .set he (dedupPrims_distinct xs) fun x hx => ?_,
        .mset (fun x hx => ?_) (fun U hU => ?_) (dedupPrims_distinct xs) (hcl _),
        ⟨fun x hx => ?_, fun x' hx' => ?_⟩, .set (repVs_of_mem fun x hx => ?_)⟩
      · obtain ⟨_, -, h, -⟩ := h2 x hx; exact h
      · obtain ⟨_, -, -, h, -⟩ := h2 x hx; exact h
      · rw [optTyEq_eq hg.1.1] at hU; cases hU; exact he
      · obtain ⟨x', hx', -, -, h, -⟩ := h2 x hx; exact ⟨x', hx', h⟩
      · obtain ⟨x, hx, -, -, h, -⟩ := h1 x' hx'; exact ⟨x, mem_dedupPrims.mpr hx, h⟩
      · obtain ⟨_, -, -, -, -, h⟩ := h2 x hx; exact h
    case mmap A B k w =>
      cases v' <;> simp only [HasV] at h
      next A' B' es d' =>
      simp only [Bool.and_eq_true] at hk
      have hct : keyKindInf k = true := hk.2.2
      replace hk := hk.1
      simp only [setTags, Bool.and_eq_true] at hg
      obtain ⟨⟨⟨⟨⟨gA, gB⟩, ek⟩, ew⟩, gk⟩, gw⟩ := hg
      have ek : erase (Inox.Lowered.kindTy σ T k) = Inox.Lowered.kindTy σ T k := Option.some.inj (optTyEq_eq ek)
      have ew : erase (Inox.Lowered.kindTy σ T w) = Inox.Lowered.kindTy σ T w := Option.some.inj (optTyEq_eq ew)
      obtain ⟨hkt, -, -, -, -, hdT, hes⟩ := h
      have hF : FoCtors W K.kinds := ⟨hKF, fun c s tps ks hc hs =>
        repKinds_foKs (by rw [repKinds_all]; exact hW _ _ _ _ hc hs)⟩
      have hfo := repKind_foK hk.1
      have hs := fun a b (h : MapEntry.MapEntry a b ∈ es) => sizeOf_entries h
      simp only [entKey, entVal] at hs
      simp only [Value.MapV.sizeOf_spec] at hn
      have hA := fun a b (m : MapEntry.MapEntry a b ∈ es) => ih.1 k a (by have := hs a b m; omega)
        hk.1 gk (wrapsOk_map hwk).1 (hasEs_iff.mp hes _ m).1
      have hB := fun a b (m : MapEntry.MapEntry a b ∈ es) => ih.1 w b (by have := hs a b m; omega)
        hk.2 gw (wrapsOk_map hwk).2 (hasEs_iff.mp hes _ m).2
      obtain ⟨dv, d1, d2, d3, d4⟩ := ih.1 w d' (by omega) hk.2 gw (wrapsOk_map hwk).2 hdT
      classical
      let P1 : LK → Value → Value → Prop := fun k v a => HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧
        Has K.kinds Cd k v ∧ Own.VK K C k v a CT ∧ RepV C.rep v v
      let ua : Value → Value := fun a => if h : ∃ x, P1 k x a then h.choose else a
      let ub : Value → Value := fun a => if h : ∃ x, P1 w x a then h.choose else a
      have ha : ∀ a, (∃ x, P1 k x a) → P1 k (ua a) a := fun a h => by
        simp only [ua, dite_eq_left h]; exact h.choose_spec
      have hb : ∀ a, (∃ x, P1 w x a) → P1 w (ub a) a := fun a h => by
        simp only [ub, dite_eq_left h]; exact h.choose_spec
      have hdb : P1 w (ub d') d' := hb d' ⟨dv, d1, d2, d3, d4⟩
      have hent : ∀ a b, MapEntry.MapEntry a b ∈ es → P1 k (ua a) a ∧ P1 w (ub b) b :=
        fun a b m => ⟨ha a (hA a b m), hb b (hB a b m)⟩
      have hmem : ∀ a b, MapEntry.MapEntry a b ∈
          dedupE (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) →
          ∃ a' b', MapEntry.MapEntry a' b' ∈ es ∧ a = ua a' ∧ b = ub b' := fun a b m => by
        obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp (dedupTr_sub _ m)
        cases he; exact ⟨a0, b0, hab, rfl, rfl⟩
      have hkeeps : KeepsD fun a b => Own.VK K C k a b CT := Own.vk_keepsD hI hF hfo
      have hrel := lookRel_dedup_left (lookRel_unmap hkeeps (ua := ua) (ub := ub) (es := es)
        (Rw := fun a b => Own.VK K C w a b CT)
        (fun a b m => ⟨has_foV hF (hent a b m).1.2.1 hfo, (hent a b m).1.2.2.1, (hent a b m).2.2.2.1⟩)
        hdb.2.2.1)
      have hrv : ∀ xs : List MapEntry, (∀ a b, MapEntry.MapEntry a b ∈ xs → RepV C.rep a a ∧ RepV C.rep b b) →
          RepVE C.rep xs xs := by
        intro xs
        induction xs with
        | nil => exact fun _ => .nil
        | cons e xs ih =>
          obtain ⟨a, b⟩ := e
          intro h
          exact .cons (h a b (.head _)).1 (h a b (.head _)).2 (ih fun a b m => h a b (.tail _ m))
      refine ⟨.MapV (Inox.Lowered.kindTy σ T k) (Inox.Lowered.kindTy σ T w)
          (dedupE (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e)))) (ub d'),
        .map (fun x v m => ?_) (fun x v m => ?_) hdb.1 ek ew (prims_distinct_dedupE _),
        .mmap (fun x v m => ?_) (fun x v m => ?_) hdb.2.1
          (fun U hU => by rw [optTyEq_eq gA] at hU; cases hU; exact ek)
          (fun U hU => by rw [optTyEq_eq gB] at hU; cases hU; exact ew) (prims_distinct_dedupE _) (hcl _),
        ⟨K.keyTag_countless _ (hkt ▸ countless_kindLowTy hct), hrel⟩, .map (hrv _ fun x v m => ?_) hdb.2.2.2⟩
      all_goals obtain ⟨a', b', m', rfl, rfl⟩ := hmem _ _ m
      · exact (hent a' b' m').1.1
      · exact (hent a' b' m').2.1
      · exact (hent a' b' m').1.2.1
      · exact (hent a' b' m').2.2.1
      · exact ⟨(hent a' b' m').1.2.2.2, (hent a' b' m').2.2.2.2⟩
    case data s =>
      cases v' <;> simp only [HasV] at h
      next c' tps vs' =>
      obtain ⟨rfl, d, i, fs, hf, hds, hvs⟩ := h
      obtain ⟨c, ks, hc, hks⟩ := hUp s c' d i fs hk hf hds
      obtain ⟨-, ⟨d2, i2, fs2, hf2, -, hfs⟩, hwks⟩ := hD c _ s ks c' hks (hWE s hk) hc
      rw [hf] at hf2
      cases hf2
      rw [hfs] at hvs
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih.2 ks vs' (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp at hn
        omega) (hW _ _ _ _ hks hk) (hK.tags hks (hWE s hk)) hwks hvs
      obtain ⟨env, args, ht⟩ := hty c s ks vs hks hk b0 b1
      refine ⟨.ADTV c (T s) vs, .adt (hsort hks) (hK.fields hks (hWE s hk)) (by simpa using b0) b1 ⟨env, args, ht⟩,
        .data hks b2 (hd _ ?_), Own.vk_data.mpr (.mk hc hks (Own.vks_rels.mp b3)),
        .adt (by rw [hrep _ _ _ _ _ hks hk]; exact b4)⟩
      rintro c1 tps1 vs1 s1 ks1 e h1 -
      cases e
      cases hks.symm.trans h1
      exact ⟨_, env, args, hsort hks, ht⟩

end

/-! ## The classes of the constructions -/

section
variable [FunTyping]

/-- Values of a type of the query without function values have the same normal form where they are the
same SMT value. -/
theorem canonD_iff_trV {D : List Data} (hDO : DataOk D) {S : List Id} (hS : S.all (foData D S) = true)
    {T : Ty} (hT : qArg S T = true) {v w : Value} (hv : HasV D v T) (hw : HasV D w T) :
    canonD v = canonD w ↔ trV D v = trV D w :=
  (trV_canonD hDO hv hw (foV_qArg hDO hS _ _ hT hv) (foV_qArg hDO hS _ _ hT hw)).symm

/-- Values of a plain type of the query with the same normal form are the same. -/
theorem eq_of_canonD_plain {D : List Data} (hDO : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {T : Ty} (hT : plainQField S T = true) {v w : Value}
    (hv : HasV D v T) (hw : HasV D w T) (h : canonD v = canonD w) : v = w :=
  trV_inj_plain hDO hS _ _ _ hT hv hw
    ((canonD_iff_trV hDO (foData_of_plain hS) (qArg_plain hT) hv hw).mp h)

end

section
open Inox.Quotient (Veq Shape GLaws EqvH BoolOn BoolRep HasS)
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {D : List Data} {S : List Id}

/-- The datatypes of the quotients that the lowered program compares (`E''`): those whose equivalences
give Booleans. -/
def comparedSorts (E E'' : Id → Bool) : Id → Bool := fun s => E s && E'' s

omit [FunTyping] in
/-- An equivalence that gives a Boolean holds where the Boolean is true. -/
theorem eqvH_of_call (hO : O.Sound) {f : Id} {tps : List Ty} {x y : Value} {n : Int} {b : Bool}
    (h : call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) : EqvH O Ps f tps x y ↔ b = true := by
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, t, env, hm, -⟩)
    · cases Inox.Quotient.call_ok_det hO h hm; rfl
    · cases Inox.Quotient.call_ok_det hO h hm
  · rintro rfl; exact .inl ⟨n, h⟩

/-- What `classOk_of` and `own_class` need of the lowering of the quotients: what `abs_chosen` does,
and that the datatypes of the kinds of `E` are ones of the query. The equivalences may be predicates;
the representations are of kinds over the datatypes of `comparedSorts E E''`, whose equivalences give
Booleans. -/
structure ClassHyps (O : Oracle) (Ps P : Program) (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes)
    (E E' E'' : Id → Bool) (T : Id → List Ty) (σ nm : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (D : List Data) (S : List Id) : Prop where
  sound : O.Sound
  kinds : QuotKinds Ps K.kinds E T σ
  reps : RepKinds O Ps K.kinds Cd E T σ F Rep
  laws : GLaws O Ps Rep
  ctors : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c'
  kindsFn : KindsFn K.kinds
  inj : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d
  /-- the keys of the maps in the representations of the quotients are of kinds of elements -/
  keys : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → keysIns E' ks = true
  /-- the representations of the quotients are of kinds over the datatypes that are compared -/
  repb : ∀ c f tps s k, sort_equality Ps c = some f → K.kinds c tps = some (s, [k]) → E s = true →
    repKind (comparedSorts E E'') k = true
  /-- the values of these kinds have shapes whose equivalences give Booleans -/
  bools : ∀ {k : LK} {v : Value}, repKind (comparedSorts E E'') k = true → Has K.kinds Cd k v →
    HasS O Ps F (BoolRep O Ps Rep) (kShape σ T k) v
  rep : C.rep = chosenRep O Ps F Rep
  ok : RepsOk O Ps P K.kinds Cd C.rep
  keeps : KeepsEq O Ps P K.kinds Cd K C CT E' E''
  congr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
    Veq O Ps x y true → EqvH O Ps f tps x y
  data : KindData D K E nm
  dataOk : DataOk D
  fo : S.all (foData D S) = true

variable (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- The values of the lowering of the quotients have lowerings of the types of the kinds in the query. -/
theorem ClassHyps.low : LowersTo K Cd C CT E (LowTyped D nm) (PartsOk D nm) :=
  lowersTo_typed H.data H.dataOk H.kindsFn H.ctors H.inj

omit [FunTyping] in
/-- The kinds over the datatypes of `comparedSorts E E''` are of quotients that the lowered program
compares, and of shapes whose equivalences give Booleans. -/
theorem ClassHyps.boolKinds : BoolKinds O Ps K.kinds Cd E E'' (comparedSorts E E'') T σ F Rep :=
  ⟨fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.1,
    fun s h => by simp only [comparedSorts, Bool.and_eq_true] at h; exact h.2, H.bools⟩

/-- Two values of a kind whose equality is kept are equal where they are lowered to the same SMT value of
a type without function values, and only there. -/
theorem ClassHyps.veq_iff {k : LK} (hm : keysIn E' k = true) (hk : repKind (comparedSorts E E'') k = true)
    {v w v' w' : Value}
    (hv : Has K.kinds Cd k v) (hw : Has K.kinds Cd k w) (hv' : VK K C k v v' CT) (hw' : VK K C k w w' CT)
    {U : Ty} (hU : qArg S U = true) (h1 : HasV D v' U) (h2 : HasV D w' U) :
    Veq O Ps v w true ↔ trV D v' = trV D w' := by
  rw [← canonD_iff_trV H.dataOk H.fo hU h1 h2]
  have hel := fun {n r} (h : O.value_eq Ps n v w = .Ok r) =>
    (H.keeps.el (repKind_clK H.boolKinds.cmp hm hk)).eq ⟨hv, hv'⟩ ⟨hw, hw'⟩ h
  constructor
  · rintro ⟨M, hM⟩
    simpa using hel (hM M (Int.le_refl _))
  · intro h
    obtain ⟨b, M, hM⟩ := Inox.Quotient.veq_total H.sound H.laws.bool (H.bools hk hv) (H.bools hk hw)
    have e := hel (hM M (Int.le_refl _))
    rw [h] at e
    simp only [decide_true] at e
    exact e ▸ ⟨M, hM⟩

omit [FunTyping] in
/-- `veq_low` of what `ClassHyps` says. -/
theorem ClassHyps.veq_low {k : LK} (hm : keysIn E' k = true) (hk : repKind (comparedSorts E E'') k = true)
    {x y x' : Value} (hx : Has K.kinds Cd k x) (hy : Has K.kinds Cd k y) (h : VK K C k x x' CT) :
    Veq O Ps x y true ↔ VK K C k y x' CT :=
  Inox.Lowered.veq_low H.sound H.kinds H.reps H.laws H.boolKinds H.kindsFn H.ctors H.inj H.rep H.ok H.keeps
    hm hk hx hy h

omit [FunTyping] in
/-- The kind of the representation of a quotient has its keys of maps of kinds of elements. -/
theorem ClassHyps.keysOf {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) : keysIn E' k = true := by
  simpa [keysIns] using H.keys _ _ _ _ hc (H.kinds.quot hf hc)

omit [FunTyping] in
/-- The kind of the representation of a quotient is one that the lowered program compares. -/
theorem ClassHyps.clk {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) : clK E' E'' k = true :=
  repKind_clK H.boolKinds.cmp (H.keysOf hf hc) (H.repb _ _ _ _ _ hf hc (H.kinds.quot hf hc))

/-- `abs_chosen` of what `ClassHyps` says. -/
theorem ClassHyps.abs {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x x' : Value} (hx : Has K.kinds Cd k x)
    (hd : Cd.data (.ADTV c tps [x])) (h : VK K C k x x' CT) :
    ∃ w', (∀ c' tps', K c tps = some c' →
      absBy K Cd C CT (LowTyped D nm) c tps s k [.ADTV c' tps' [x']] = .Ok w') ∧
        VK K C (.data s) (.ADTV c tps [x]) w' CT :=
  abs_chosen H.sound H.kinds H.reps H.laws H.low (fun _ _ => ⟨trivial, fun _ h => by simp [wrapsIn] at h⟩) H.rep H.ok H.keeps H.congr
    hf hc (H.clk hf hc) hx hd h

/-- **Two values of a quotient are lowered to the same SMT value exactly where its equivalence holds
of their representations**, which may be a predicate (`quot_low`). -/
theorem ClassHyps.quot_iff {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x y v' w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (hy : Has K.kinds Cd (.data s) (.ADTV c tps [y]))
    (hv : VK K C (.data s) (.ADTV c tps [x]) v' CT) (hw : VK K C (.data s) (.ADTV c tps [y]) w' CT)
    {U : Ty} (hU : qArg S U = true) (h1 : HasV D v' U) (h2 : HasV D w' U) :
    EqvH O Ps f tps x y ↔ trV D v' = trV D w' := by
  rw [← canonD_iff_trV H.dataOk H.fo hU h1 h2]
  exact quot_low H.sound H.kinds H.reps H.laws H.rep H.keeps H.congr hf hc (H.clk hf hc) hx hy hv hw

omit [FunTyping] in
/-- The class function gives the same value for the representations of equivalent values: what it gives
is the same choice. -/
theorem ClassHyps.absBy_same {c s f d : Id} {tps θ θ' : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {x y x' y' : Value} (hx : Has K.kinds Cd k x)
    (hdx : Cd.data (.ADTV c tps [x])) (hvx : VK K C k x x' CT) (hy : Has K.kinds Cd k y)
    (hdy : Cd.data (.ADTV c tps [y])) (hvy : VK K C k y y' CT)
    (h : EqvH O Ps f tps x y) {N : LK → Value → Prop} :
    absBy K Cd C CT N c tps s k [.ADTV d θ [x']] = absBy K Cd C CT N c tps s k [.ADTV d θ' [y']] := by
  have hs := H.kinds.quot hf hc
  have hk := H.repb _ _ _ _ _ hf hc hs
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have hr : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → Rep f tps y :=
    fun h h' => H.reps.rep H.kinds hf hc (hdat h h')
  have half : ∀ {x y x' y' w' : Value}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) →
      VK K C k x x' CT → Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) → VK K C k y y' CT →
        EqvH O Ps f tps x y → AbsTo K Cd C CT N c tps s k x' w' →
          AbsTo K Cd C CT N c tps s k y' w' := by
    rintro x y x' y' w' hx hdx hvx hy hdy hvy h ⟨h1, -, h2⟩
    refine ⟨h1, ⟨y, hy, hdy, hvy⟩, fun z hz hdz hvz => ?_⟩
    have e : EqvH O Ps f tps y z := H.congr _ _ _ _ _ hf (hr hy hdy) (hr hz hdz)
      ((H.veq_low (H.keysOf hf hc) hk hy hz hvy).2 hvz)
    exact vk_of_eqvH H.sound H.kinds H.reps H.laws H.rep hf hc (hdat hx hdx) (hdat hz hdz)
      (H.laws.trans _ _ _ _ _ _ hf (hr hx hdx) (hr hy hdy) (hr hz hdz) h e) (h2 x hx hdx hvx)
  have e : AbsTo K Cd C CT N c tps s k x' = AbsTo K Cd C CT N c tps s k y' := funext fun w' =>
    propext ⟨half hx hdx hvx hy hdy hvy h, half hy hdy hvy hx hdx hvx
      (H.laws.symm _ _ _ _ _ hf (hr hx hdx) (hr hy hdy) h)⟩
  simp only [absBy, e]

/-- What a value of the kind of a quotient is lowered to is its own class: the class function gives the
same SMT value for it. -/
theorem own_class {c s f : Id} {tps : List Ty} {k : LK} {c' : Id} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some c')
    (hp : qArg S (.ADTType (nm s) []) = true) {x w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (h : VK K C (.data s) (.ADTV c tps [x]) w' CT)
    (hT : HasV D w' (.ADTType (nm s) [])) :
    ∃ w'', absBy K Cd C CT (LowTyped D nm) c tps s k [w'] = .Ok w'' ∧
      HasV D w'' (.ADTType (nm s) []) ∧ trV D w'' = trV D w' := by
  have hs := H.kinds.quot hf hc
  have hB : BaseOk K.kinds E T := H.kinds.eqOk
  obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec H.sound H.kinds H.reps H.laws hs hf hx
  obtain ⟨c1, tps1, vs, c2, tps2, tps0, ks, vs', e, rfl, k1, k2, hvs⟩ := vk_data_inv h
  cases e
  obtain rfl : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc hs).2
  rw [hc] at k2; cases k2
  rw [hc'] at k1; cases k1
  rw [H.rep, e2] at hvs
  match vs', hvs with
  | [y'], hvs =>
  have hy := e3
  cases hy with
  | data h1 h2 h3 =>
  rw [hc] at h1; cases h1
  cases h2 with
  | tupleCons h2 _ =>
  obtain ⟨w'', a1, a2⟩ := H.abs hf hc h2 h3 hvs.1
  have a1 := a1 _ tps2 hc'
  have hT' : HasV D w'' (.ADTType (nm s) []) := (absBy_some a1).1
  refine ⟨w'', a1, hT', ((H.quot_iff hf hc hx e3 h a2 hp hT hT').1 ?_).symm⟩
  have mx := ((Inox.Quotient.choiceX_least H.sound H.laws).mem _ _ _
    (Inox.Quotient.hasX_of_hasS_quot (H.reps.shape hs hx) hf)).2
  rw [e1] at mx
  exact xeq_quot_inv hf mx

/-- **The class functions of the graph are those of the equivalences** (`ClassOk`): the graph `G`
answers the class function `q.g` of the quotient of the constructor `c` at `tps` with the lowerings of
the classes, each value of the representation in the query is one that the input has (`hup`), and the
equivalence of the query gives what that of the input does: the Boolean that it gives where it gives
Booleans (`hB`, `hcall`), and the truth of a predicate otherwise (`hcallP`). -/
theorem classOk_of {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : qArg S (.ADTType (nm s) []) = true)
    (hd : q.d = nm s) (hG : G q.g = some (absBy K Cd C CT (LowTyped D nm) c tps s k))
    (hone : ∀ c' d i fs, findCtor D c' = some (d, i, fs) → d.name = nm s → c' = q.c)
    (hup : q.full = true → ∀ x', HasV D x' (kindLowTy nm k) →
      ∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT)
    (hB : q.prop = false → ∀ x y, Rep f tps x → Rep f tps y → BoolOn O Ps f tps x y)
    (hcall : q.prop = false → ∀ x y x' y' b n, Has K.kinds Cd k x → Has K.kinds Cd k y →
      VK K C k x x' CT → VK K C k y y' CT → call O Ps false n f tps [] [x, y] = .Ok (.BoolV b) →
      ∃ n, fcall G O P n q.f [] [] [x', y'] = .Ok (.BoolV b))
    (hcallP : q.prop = true → ∀ x y x' y', Has K.kinds Cd k x → Has K.kinds Cd k y → Rep f tps x →
      Rep f tps y → VK K C k x x' CT → VK K C k y y' CT →
      ∃ n β, ptruth G O P n q.f [] [x', y'] = .Ok β ∧ (β = true ↔ EqvH O Ps f tps x y)) :
    Inox.Certify.ClassOk G O P D q := by
  have hs := H.kinds.quot hf hc
  obtain ⟨-, ⟨d, i, fs, h1, h2, h3⟩, -⟩ := H.data _ _ _ _ _ hc hs hc'
  have hgo : ∀ {v w}, Inox.Certify.ClassOf G O P D q v w ↔
      ∃ w', absBy K Cd C CT (LowTyped D nm) c tps s k [v] = .Ok w' ∧
        HasV D w' (.ADTType (nm s) []) ∧ trV D w' = trV D w := by
    intro v w
    rw [Inox.Certify.ClassOf, hd]
    constructor
    · rintro ⟨n, w', hn, h⟩
      by_cases h0 : n ≤ 0
      · rw [fcallA, dite_eq_left h0] at hn; cases hn
      · rw [fcall_graph hG h0] at hn; exact ⟨w', hn, h⟩
    · rintro ⟨w', hn, h⟩
      exact ⟨1, w', by rw [fcall_graph hG (by decide)]; exact hn, h⟩
  have hsh : ∀ v, HasV D v (.ADTType q.d []) → ∃ x', v = .ADTV q.c [] [x'] ∧
      HasV D x' (kindLowTy nm k) := by
    intro v hv
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, d1, i1, fs1, g1, g2, g3⟩ := hv
    cases hone _ _ _ _ g1 (g2.trans hd)
    rw [h1] at g1; cases g1
    rw [h3] at g3
    revert g3
    rename_i vs
    intro g3
    match vs, g3 with
    | [x'], g3 => exact ⟨x', rfl, g3.1⟩
    | [], g3 => exact g3.elim
    | _ :: _ :: _, g3 => exact g3.2.elim
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have habs : ∀ {x x'}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      ∃ w', absBy K Cd C CT (LowTyped D nm) c tps s k [.ADTV q.c [] [x']] = .Ok w' ∧
        HasV D w' (.ADTType (nm s) []) ∧ VK K C (.data s) (.ADTV c tps [x]) w' CT := by
    intro x x' hx hdx hv
    obtain ⟨w', a1, a2⟩ := H.abs hf hc hx hdx hv
    exact ⟨w', a1 _ [] hc', (absBy_some (a1 _ [] hc')).1, a2⟩
  refine ⟨fun v hv => (hsh v hv).imp fun _ h => h.1, fun hfull v hv => ?_, fun x' y' v w hx hy hv hw => ?_⟩
  · obtain ⟨x', rfl, hx'⟩ := hsh v hv
    obtain ⟨x, hx, hdx, hvx⟩ := hup hfull x' hx'
    obtain ⟨w', a1, a2, a3⟩ := habs hx hdx hvx
    exact ⟨w', hgo.mpr ⟨w', a1, a2, rfl⟩, hd ▸ a2, hgo.mpr (own_class H hf hc hc' hp (hdat hx hdx) a3 a2)⟩
  · obtain ⟨_, e, hx'⟩ := hsh _ hx
    cases e
    obtain ⟨_, e, hy'⟩ := hsh _ hy
    cases e
    -- representations with a class are what ones of the input are lowered to
    have hsrc : ∀ {x' v}, Inox.Certify.ClassOf G O P D q (.ADTV q.c [] [x']) v → ∃ x, Has K.kinds Cd k x ∧
        Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT := by
      intro x' v h
      obtain ⟨w', h, -⟩ := hgo.mp h
      obtain ⟨-, _, _, x, _, e, -, h1, h2, h3, -⟩ := absBy_some h
      cases e
      exact ⟨x, h1, h2, h3⟩
    obtain ⟨x, hx, hdx, hvx⟩ := hsrc hv
    obtain ⟨y, hy, hdy, hvy⟩ := hsrc hw
    obtain ⟨v', a1, a2, a3⟩ := habs hx hdx hvx
    obtain ⟨w', b1, b2, b3⟩ := habs hy hdy hvy
    obtain ⟨_, hv, -, hv'⟩ := hgo.mp hv
    obtain ⟨_, hw, -, hw'⟩ := hgo.mp hw
    rw [a1] at hv; cases hv
    rw [b1] at hw; cases hw
    have hiff : EqvH O Ps f tps x y ↔ trV D v = trV D w := by
      rw [← hv', ← hw']; exact H.quot_iff hf hc (hdat hx hdx) (hdat hy hdy) a3 b3 hp a2 b2
    have rx := H.reps.rep H.kinds hf hc (hdat hx hdx)
    have ry := H.reps.rep H.kinds hf hc (hdat hy hdy)
    cases hq : q.prop
    · obtain ⟨n, hn⟩ := H.laws.total c f tps x y hf rx ry
      have hb : ∃ b, call O Ps false n f tps [] [x, y] = .Ok (.BoolV b) := by
        rcases hn with hb | ⟨t, env, ht⟩
        · exact hb
        · obtain ⟨b, hb⟩ := hB hq x y rx ry n _ ht; cases hb
      obtain ⟨b, hb⟩ := hb
      obtain ⟨m, hm⟩ := hcall hq x y x' y' b n hx hy hvx hvy hb
      exact ⟨m, b, .inl hm, ((eqvH_of_call H.sound hb).symm.trans hiff)⟩
    · obtain ⟨n, β, hn, hβ⟩ := hcallP hq x y x' y' hx hy rx ry hvx hvy
      exact ⟨n, β, .inr ⟨rfl, hn⟩, hβ.trans hiff⟩

/-- The class function of a quotient answers with values of the datatype of the quotient, and with the
same one for the arguments that are the same SMT value. -/
theorem graphTy_abs {G : Graph} {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) {g : Sig} {x : Id}
    (hG : G g.name = some (absBy K Cd C CT (LowTyped D nm) c tps s k))
    (hret : g.ret = kindLowTy nm (.data s)) (hps : g.params = [(x, kindLowTy nm (.data s))])
    (hp : qArg S (kindLowTy nm (.data s)) = true) : GraphTy G D g := by
  have hs := H.kinds.quot hf hc
  have hk := H.repb _ _ _ _ _ hf hc hs
  refine ⟨_, hG, fun vs v hvs h => ?_⟩
  obtain ⟨hn, d, θ, y, y', rfl, hd, hy, hdy, hvy, hv⟩ := absBy_some h
  refine ⟨hret ▸ hn, fun vs' v' hvs' ht h' => ?_⟩
  obtain ⟨-, d', θ', z, z', rfl, hd', hz, hdz, hvz, -⟩ := absBy_some h'
  rw [hd] at hd'; cases hd'
  rw [hps] at hvs hvs'
  have hq : Veq O Ps y z true := by
    obtain ⟨-, ⟨d1, i1, fs, h1, hdn, h3⟩, -⟩ := H.data _ _ _ _ _ hc hs hd
    have h1' := h1
    cases hvs with
    | cons a1 _ => cases hvs' with
      | cons a2 _ =>
        simp only [kindLowTy, HasV, h1, Option.some.injEq, Prod.mk.injEq] at a1 a2
        obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a1⟩ := a1
        obtain ⟨-, _, _, _, ⟨rfl, rfl, rfl⟩, -, a2⟩ := a2
        rw [h3] at a1 a2
        refine (H.veq_iff (H.keysOf hf hc) hk hy hz hvy hvz (U := kindLowTy nm k) ?_ a1.1 a2.1).2 ?_
        · obtain ⟨hdm, hcm⟩ := findCtor_spec h1'
          simp only [kindLowTy, qArg, List.contains_iff_mem] at hp
          have hfo := List.all_eq_true.mp H.fo _ hp
          simp only [foData, ← hdn, findData_of_mem H.dataOk.nodup hdm, List.all_eq_true] at hfo
          have hfo := hfo _ (List.mem_of_getElem? hcm)
          obtain ⟨p, hp, e⟩ := List.mem_map.mp (h3 ▸ List.mem_singleton.mpr rfl :
            kindLowTy nm k ∈ fs.map Prod.snd)
          exact e ▸ hfo p hp
        · simp only [List.map_cons, List.map_nil, trV, h1', trVs, List.cons.injEq, and_true] at ht
          injection ht
  have e := H.absBy_same (d := d) (θ := θ) (θ' := θ') (N := LowTyped D nm) hf hc hy hdy hvy hz hdz hvz
    (H.congr _ _ _ _ _ hf
      (H.reps.rep H.kinds hf hc (.data hc (.tupleCons hy .tupleNil) hdy))
      (H.reps.rep H.kinds hf hc (.data hc (.tupleCons hz .tupleNil) hdz)) hq)
  rw [h, h'] at e
  cases e
  rfl

end

end Inox.Joined
