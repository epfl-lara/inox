/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.RightNorm
public import Inox.Joined.SameTrV
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The types that lowered values store

A lowering (`VK`) says what the elements of a set and the lookups of a map are lowered to, not the types
that the set and the map store. Their SMT values have these types. `retype A w` is the value `w` with
the stored types that the type `A` of the query says: it has the normal form of `w`
(`canonD_retype`), it is what the same values are lowered to (`vk_retype`), and it has the SMT value
of `w` where `w` is of `A` (`trV_retype`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)
open Logos

set_option linter.unusedSectionVars false

mutual
/-- The value `w` with the stored types of a value of the type `A`, as far as its shape goes. -/
def retype (D : List Data) : Ty → Value → Value
  | .TupleType Ts, .TupleV xs => .TupleV (retypes D Ts xs)
  | .SetType A, .SetV _ xs => .SetV A (retypeAll D A xs)
  | .MapType A B, .MapV _ _ es d => .MapV A B (retypeEs D A B es) (retype D B d)
  | .ADTType _ [], .ADTV c _ xs => .ADTV c [] (retypes D (match findCtor D c with
      | some (_, _, fs) => fs.map Prod.snd
      | none => []) xs)
  | _, w => w
/-- `retype` of each value at the type at its position. -/
def retypes (D : List Data) : List Ty → List Value → List Value
  | T :: Ts, x :: xs => retype D T x :: retypes D Ts xs
  | _, xs => xs
/-- `retype` of each value at the type `A`. -/
def retypeAll (D : List Data) (A : Ty) : List Value → List Value
  | [] => []
  | x :: xs => retype D A x :: retypeAll D A xs
/-- `retype` of the key and of the value of each entry. -/
def retypeEs (D : List Data) (A B : Ty) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry a b :: es => .MapEntry (retype D A a) (retype D B b) :: retypeEs D A B es
end

variable {D : List Data}

theorem retypeAll_eq (A : Ty) : ∀ xs : List Value, retypeAll D A xs = xs.map (retype D A)
  | [] => by simp [retypeAll]
  | _ :: xs => by simp [retypeAll, retypeAll_eq A xs]

theorem entryKeys_retypeEs (A B : Ty) : ∀ es : List MapEntry,
    entryKeys (retypeEs D A B es) = (entryKeys es).map (retype D A)
  | [] => by simp [retypeEs, map_keys]
  | .MapEntry a b :: es => by
    simp only [retypeEs, map_keys, List.map_cons, entryKeys_retypeEs A B es]

theorem mem_retypeEs {A B : Ty} {a b : Value} : ∀ {es : List MapEntry},
    MapEntry.MapEntry a b ∈ retypeEs D A B es →
      ∃ a0 b0, MapEntry.MapEntry a0 b0 ∈ es ∧ a = retype D A a0 ∧ b = retype D B b0
  | [], h => by simp [retypeEs] at h
  | .MapEntry a0 b0 :: es, h => by
    rw [retypeEs] at h
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨a0, b0, .head _, rfl, rfl⟩
    · obtain ⟨a1, b1, h, h1⟩ := mem_retypeEs h; exact ⟨a1, b1, .tail _ h, h1⟩

mutual
/-- Another stored type doesn't change the normal form. -/
theorem canonD_retype : ∀ (A : Ty) (w : Value), canonD (retype D A w) = canonD w
  | A, .TupleV xs => by
    cases A <;> simp only [retype, canonD]
    rw [canonDs_retypes]
  | A, .SetV _ xs => by
    cases A <;> simp only [retype, canonD]
    rw [canonDs_retypeAll]
  | A, .MapV _ _ es d => by
    cases A <;> simp only [retype, canonD]
    rw [canonDE_retypeEs, canonD_retype _ d]
  | A, .ADTV c _ xs => by
    unfold retype
    split <;> try rfl
    · next h => cases h
    · next h => cases h
    · next h => cases h
    · next h => cases h; simp only [canonD, canonDs_retypes]
  | A, .IntV _ | A, .BoolV _ | A, .RealV _ _ | A, .BVV _ _ _ | A, .StringV _ | A, .CharV _ | A, .UnitV
  | A, .FPV _ _ _ | A, .RoundingModeV _ | A, .GenericV _ _ | A, .BagV _ _ | A, .ClosureV _ _ _
  | A, .PropV _ _ => by unfold retype; split <;> first | rfl | (rename_i h; cases h)
theorem canonDs_retypes : ∀ (Ts : List Ty) (xs : List Value), canonDs (retypes D Ts xs) = canonDs xs
  | [], xs => by simp [retypes]
  | _ :: _, [] => by simp [retypes]
  | T :: Ts, x :: xs => by simp only [retypes, canonDs, canonD_retype T x, canonDs_retypes Ts xs]
theorem canonDs_retypeAll : ∀ (A : Ty) (xs : List Value), canonDs (retypeAll D A xs) = canonDs xs
  | _, [] => by simp [retypeAll]
  | A, x :: xs => by simp only [retypeAll, canonDs, canonD_retype A x, canonDs_retypeAll A xs]
theorem canonDE_retypeEs : ∀ (A B : Ty) (es : List MapEntry), canonDE (retypeEs D A B es) = canonDE es
  | _, _, [] => by simp [retypeEs]
  | A, B, .MapEntry a b :: es => by
    simp only [retypeEs, canonDE, canonD_retype A a, canonD_retype B b, canonDE_retypeEs A B es]
end

/-- What the entries of `retypeEs` find. -/
theorem mget_retypeEs {A B : Ty} {d a : Value} : ∀ {es : List MapEntry},
    mget (retypeEs D A B es) (retype D B d) a = retype D B (mget es d a) := by
  suffices h : ∀ {es : List MapEntry},
      keyCls (canonD a) (retypeEs D A B es) = retypeEs D A B (keyCls (canonD a) es) by
    intro es
    rw [mget, mget, h]
    cases keyCls (canonD a) es with
    | nil => simp [retypeEs, clsVal]
    | cons e _ => cases e; simp [retypeEs, clsVal, entryVal]
  intro es
  induction es with
  | nil => simp [retypeEs, keyCls]
  | cons e es ih =>
    obtain ⟨k, b⟩ := e
    have e1 : ∀ k b, entryKey (.MapEntry k b) = k := fun _ _ => rfl
    simp only [keyCls] at ih ⊢
    by_cases hb : canonD k = canonD a
    · simp only [retypeEs, List.filter_cons, e1, canonD_retype, hb, decide_true, ↓reduceIte, ih]
    · simp only [retypeEs, List.filter_cons, e1, canonD_retype, hb, decide_false, Bool.false_eq_true,
        ↓reduceIte, ih]

/-! ## Lowerings -/

section
variable {K : CMap} {C : Codes} {CT : DCodes}

theorem retype_prim {A : Ty} {w : Value} (h : IsPrim w = true) : retype D A w = w := by
  cases w <;> simp only [IsPrim, Bool.false_eq_true] at h <;> unfold retype <;> split <;>
    first | rfl | (rename_i h; cases h)

/-- A relation that keeps the other stored types. -/
def Retypes (D : List Data) (R : LK → Value → Value → Prop) : Prop :=
  ∀ {k v w} (A : Ty), R k v w → R k v (retype D A w)

theorem rels_retypes {R : LK → Value → Value → Prop} (hR : Retypes D R) :
    ∀ {ks : List LK} {vs ws : List Value} (Ts : List Ty), Own.Rels R ks vs ws → Own.Rels R ks vs (retypes D Ts ws)
  | _, _, _, [], h => by simpa only [retypes] using h
  | [], [], [], _ :: _, _ => by simp only [retypes, Own.Rels]
  | _ :: _, _ :: _, _ :: _, T :: Ts, h => by
    simp only [retypes]; exact ⟨hR T h.1, rels_retypes hR Ts h.2⟩
  | [], _ :: _, _, _ :: _, h | [], [], _ :: _, _ :: _, h | _ :: _, [], _, _ :: _, h
  | _ :: _, _ :: _, [], _ :: _, h => h.elim

theorem dataR_retype {R : LK → Value → Value → Prop} (hR : Retypes D R) {s : Id} {v w : Value} (A : Ty)
    (h : Own.DataR K R s v w) : Own.DataR K R s v (retype D A w) := by
  cases h with
  | mk hc hk hs =>
    unfold retype
    split <;> try exact .mk hc hk hs
    · next h => cases h
    · next h => cases h
    · next h => cases h
    · next h => cases h; exact .mk hc hk (rels_retypes hR _ hs)

mutual
theorem anyR_retype {R : LK → Value → Value → Prop} (hR : Retypes D R) : ∀ {v w : Value} (A : Ty),
    Own.AnyR K C R v w → Own.AnyR K C R v (retype D A w)
  | _, _, A, .prim h => by rw [retype_prim h]; exact .prim h
  | _, _, A, .adt h hs => by
    unfold retype
    split <;> try exact .adt h hs
    · next h => cases h
    · next h => cases h
    · next h => cases h
    · next h' => cases h'; exact .adt h (anyRs_retypes hR _ hs)
  | _, _, A, .tuple hs => by
    cases A <;> simp only [retype] <;> first | exact .tuple hs | exact .tuple (anyRs_retypes hR _ hs)
  | _, _, A, .code h hb => by rw [retype_prim rfl]; exact .code h hb
  | _, _, A, .prop p p' env env' => by
    cases A <;> simp only [retype] <;> exact .prop p p' env env'
  | _, _, A, .kind hk h => .kind hk (hR A h)
theorem anyRs_retypes {R : LK → Value → Value → Prop} (hR : Retypes D R) : ∀ {vs ws : List Value}
    (Ts : List Ty), Own.AnyRs K C R vs ws → Own.AnyRs K C R vs (retypes D Ts ws)
  | _, _, [], h => by simpa only [retypes] using h
  | _, _, _ :: _, .nil => by simp only [retypes]; exact .nil
  | _, _, T :: Ts, .cons h hs => by
    simp only [retypes]; exact .cons (anyR_retype hR T h) (anyRs_retypes hR Ts hs)
end

theorem lookRel_retype {Rk Rw : Value → Value → Prop} {A B : Ty}
    (hk : ∀ {v w}, Rk v w → Rk v (retype D A w)) (hw : ∀ {v w}, Rw v w → Rw v (retype D B w))
    {xs xs' : List MapEntry} {d d' : Value} (h : LookRel Rk Rw xs d xs' d') :
    LookRel Rk Rw xs d (retypeEs D A B xs') (retype D B d') := by
  refine ⟨hw h.1, fun a ha hn => ?_, fun a' ha => ?_, fun a' b' he => ?_⟩
  · obtain ⟨a', h1, h2⟩ := h.2.1 a ha hn
    exact ⟨a', h1, by rw [mget_retypeEs]; exact hw h2⟩
  · rw [entryKeys_retypeEs] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨a, hf, h1, h2⟩ := h.2.2.1 a0 ha0
    exact ⟨a, hf, hk h1, by rw [mget_retypeEs, mget_congr (canonD_retype A a0)]; exact hw h2⟩
  · obtain ⟨a0, b0, hm, rfl, rfl⟩ := mem_retypeEs he
    obtain ⟨b, h⟩ := h.2.2.2 a0 b0 hm
    exact ⟨b, hw h⟩

theorem vkn_retype : ∀ n : Nat, Retypes D (Own.VKn K C CT n)
  | 0, _, _, _, _, h => h.elim
  | n + 1, k, v, w, A, h => by
    have ih : Retypes D (Own.VKn K C CT n) := vkn_retype n
    have atom : ∀ {k}, Own.AtomR C CT k v w → Own.AtomR C CT k v (retype D A w) := by
      intro k h
      cases k <;> simp only [Own.AtomR] at h ⊢
      case wrap =>
        obtain ⟨i, tps, rfl, rfl⟩ := h
        unfold retype
        split <;> try exact ⟨_, _, rfl, rfl⟩
        · next h => cases h
        · next h => cases h
        · next h => cases h
        · next h =>
          cases h
          refine ⟨_, [], rfl, ?_⟩
          generalize (match findCtor D _ with
            | some (_, _, fs) => fs.map Prod.snd
            | none => []) = Ts
          cases Ts <;> simp only [retypes, retype_prim (w := .IntV i) rfl]
      case unit =>
        obtain ⟨rfl, rfl⟩ := h
        cases A <;> simp only [retype, true_and]
        rename_i Ts; cases Ts <;> simp only [retypes]
      case fn =>
        obtain ⟨j, ps, h1, rfl, h2⟩ := h
        exact ⟨j, ps, h1, by unfold retype mkClo; split <;> first | rfl | (rename_i h; cases h), h2⟩
      case code => cases h with | mk hj hb => rw [retype_prim rfl]; exact .mk hj hb
      case char => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case sbv => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case fp => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case rm => obtain ⟨c, rfl, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl⟩
      case prim => obtain ⟨h, rfl⟩ := h; rw [retype_prim h]; exact ⟨h, rfl⟩
      case int => obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl⟩, rfl⟩
      case bool => obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl⟩, rfl⟩
      case str => obtain ⟨⟨_, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl, hb⟩, rfl⟩
      case bv => obtain ⟨⟨_, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl, hb⟩, rfl⟩
      case real => obtain ⟨⟨_, _, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, _, rfl, hb⟩, rfl⟩
    simp only [Own.VKn] at h ⊢
    cases k with
    | any => exact anyR_retype ih A h
    | data => exact dataR_retype ih A h
    | tuple ks =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> first | exact h | exact rels_retypes ih _ h
    | tupd c ks =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      unfold retype
      split <;> try exact h
      · next h => cases h
      · next h => cases h
      · next h => cases h
      · next h' => cases h'; exact ⟨h.1, rels_retypes ih _ h.2⟩
    | mset E e =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> try exact h
      rw [retypeAll_eq]
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨y, hy, r⟩ := h.1 x hx
        exact ⟨_, List.mem_map_of_mem hy, ih _ r⟩
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        obtain ⟨x, hx, r⟩ := h.2 y0 hy0
        exact ⟨x, hx, ih _ r⟩
    | mmap E F e f =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> first | exact h | exact lookRel_retype (Rk := Own.VKn K C CT n e) (Rw := Own.VKn K C CT n f) (ih _) (ih _) h
    | _ => simp only [Own.VKF] at h ⊢; exact atom h

/-- **What a value is lowered to doesn't depend on the stored types.** -/
theorem vk_retype {k : LK} {v w : Value} (A : Ty) (h : VK K C k v w CT) :
    VK K C k v (retype D A w) CT := by
  obtain ⟨u, r, h⟩ := vk_rep.mp h
  obtain ⟨n, h⟩ := Own.vk_iff_vkw.mp h
  exact vk_rep.mpr ⟨u, r, Own.vk_iff_vkw.mpr ⟨n, vkn_retype n A h⟩⟩

end

/-! ## Values of the type -/

section
variable [FunTyping] [FunCodes]

mutual
/-- A value of the type `A` is one with the stored types of `A`. -/
theorem hasV_retype_self : ∀ {A : Ty} {w : Value}, HasV D w A → HasV D (retype D A w) A
  | A, .TupleV xs, h => by
    cases A <;> simp only [HasV] at h
    simp only [retype, HasV]
    exact ⟨h.1, hasVs_retype_self h.2⟩
  | A, .SetV B xs, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨-, hF, hx⟩ := h
    simp only [retype, HasV]
    exact ⟨erase_frag hF.1, hF, hasVall_retype_self hx⟩
  | A, .MapV B E es d, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨-, -, hA, hB, hE, hd, he⟩ := h
    simp only [retype, HasV]
    exact ⟨erase_frag hA, erase_frag hB, hA, hB, hE, hasV_retype_self hd, hasEs_retype_self he⟩
  | A, .ADTV c tps xs, h => by
    cases A <;> try (simp only [HasV] at h)
    rename_i s args
    cases args <;> simp only [HasV] at h
    obtain ⟨-, d, i, fs, hc, hs, hx⟩ := h
    simp only [retype, hc, HasV, true_and]
    exact ⟨d, i, fs, rfl, hs, hasVs_retype_self hx⟩
  | A, .IntV _, h | A, .BoolV _, h | A, .RealV _ _, h | A, .BVV _ _ _, h | A, .StringV _, h
  | A, .CharV _, h | A, .UnitV, h | A, .FPV _ _ _, h | A, .RoundingModeV _, h | A, .GenericV _ _, h
  | A, .BagV _ _, h | A, .ClosureV _ _ _, h | A, .PropV _ _, h => by
    unfold retype; split <;> first | exact h | (rename_i h; cases h)
theorem hasVs_retype_self : ∀ {Ts : List Ty} {xs : List Value}, HasVs D xs Ts →
    HasVs D (retypes D Ts xs) Ts
  | [], [], _ => by simp only [retypes, HasVs]
  | _ :: _, _ :: _, h => by
    simp only [retypes, HasVs]; exact ⟨hasV_retype_self h.1, hasVs_retype_self h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem hasVall_retype_self : ∀ {A : Ty} {xs : List Value}, HasVall D xs A →
    HasVall D (retypeAll D A xs) A
  | _, [], _ => by simp only [retypeAll, HasVall]
  | _, _ :: _, h => by
    simp only [retypeAll, HasVall]; exact ⟨hasV_retype_self h.1, hasVall_retype_self h.2⟩
theorem hasEs_retype_self : ∀ {A B : Ty} {es : List MapEntry}, HasEs D es A B →
    HasEs D (retypeEs D A B es) A B
  | _, _, [], _ => by simp only [retypeEs, HasEs]
  | _, _, .MapEntry _ _ :: _, h => by
    simp only [HasEs] at h
    simp only [retypeEs, HasEs]
    exact ⟨hasV_retype_self h.1, hasV_retype_self h.2.1, hasEs_retype_self h.2.2⟩
end

mutual
/-- A value of the type `A` keeps its SMT value. -/
theorem trV_retype : ∀ {A : Ty} {w : Value}, HasV D w A → trV D (retype D A w) = trV D w
  | A, .TupleV xs, h => by
    cases A <;> simp only [HasV] at h
    simp only [retype, trV]
    rw [trVl_retypes h.2]
    split
    · exact trVs_retypes h.2
    · rfl
  | A, .SetV B xs, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨hB, -, hx⟩ := h
    simp only [retype, trV]
    rw [trVl_retypeAll hx, ← hB, erase_erase]
  | A, .MapV B E es d, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨hB, -, -, -, -, hd, he⟩ := h
    simp only [retype, trV]
    rw [trEs_retypeEs he, trV_retype hd, ← hB, erase_erase]
  | A, .ADTV c tps xs, h => by
    cases A <;> try (simp only [HasV] at h)
    rename_i s args
    cases args <;> simp only [HasV] at h
    obtain ⟨-, d, i, fs, hc, -, hx⟩ := h
    simp only [retype, hc, trV]
    rw [trVs_retypes hx]
  | A, .IntV _, _ | A, .BoolV _, _ | A, .RealV _ _, _ | A, .BVV _ _ _, _ | A, .StringV _, _
  | A, .CharV _, _ | A, .UnitV, _ | A, .FPV _ _ _, _ | A, .RoundingModeV _, _ | A, .GenericV _ _, _
  | A, .BagV _ _, _ | A, .ClosureV _ _ _, _ | A, .PropV _ _, _ => by
    congr 1; unfold retype; split <;> first | rfl | (rename_i h; cases h)
theorem trVl_retypes : ∀ {Ts : List Ty} {xs : List Value}, HasVs D xs Ts →
    trVl D (retypes D Ts xs) = trVl D xs
  | [], [], _ => by simp only [retypes]
  | _ :: _, _ :: _, h => by simp only [retypes, trVl, trV_retype h.1, trVl_retypes h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem trVs_retypes : ∀ {Ts : List Ty} {xs : List Value} {f : Smtm.SmtValue}, HasVs D xs Ts →
    trVs D f (retypes D Ts xs) = trVs D f xs
  | [], [], _, _ => by simp only [retypes]
  | _ :: _, _ :: _, _, h => by simp only [retypes, trVs, trV_retype h.1, trVs_retypes h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
theorem trVl_retypeAll : ∀ {A : Ty} {xs : List Value}, HasVall D xs A →
    trVl D (retypeAll D A xs) = trVl D xs
  | _, [], _ => by simp only [retypeAll]
  | _, _ :: _, h => by simp only [retypeAll, trVl, trV_retype h.1, trVl_retypeAll h.2]
theorem trEs_retypeEs : ∀ {A B : Ty} {es : List MapEntry}, HasEs D es A B →
    trEs D (retypeEs D A B es) = trEs D es
  | _, _, [], _ => by simp only [retypeEs]
  | _, _, .MapEntry _ _ :: _, h => by
    simp only [HasEs] at h
    simp only [retypeEs, trEs, trV_retype h.1, trV_retype h.2.1, trEs_retypeEs h.2.2]
end

end

end Inox.Joined
