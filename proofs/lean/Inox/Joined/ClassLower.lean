/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChainLower
public import Inox.Joined.FoEq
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
# Lowering values of one class without collections

With codes that give function values of one step of a class one code (`CStep`), `lowerT` lowers
the values of one class at a type that hold no sets, bags, maps nor propositions outside closures
(`NoColl`) to one value: through tuples and data values position by position, at function types by
the codes. It keeps the elements of sets, bags and maps as they are, which `lowerR` lowers in
their normal form instead (`lowC`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

mutual
/-- `v` holds no function value, bag, proposition, set nor map: values related by `TR` to such a
value are that value (`tr_plain`), as sets and maps are the only values that `TR` relates up to
order. -/
def Plain : Value → Prop
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ | .SetV _ _ | .MapV _ _ _ _ => False
  | .TupleV vs | .ADTV _ _ vs => Plains vs
  | _ => True
/-- `Plain` of each value. -/
def Plains : List Value → Prop
  | [] => True
  | v :: vs => Plain v ∧ Plains vs
end

/-- Erasing gives no refinement type. -/
theorem erase_ne_refine (x : Id) (U : Ty) (p : Expr) : ∀ T : Ty, erase T ≠ .RefinementType x U p
  | .RefinementType _ T _ => by rw [erase_refinement]; exact erase_ne_refine x U p T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [erase]

mutual
/-- A value holds collections outside closures as its normal form does. -/
theorem noColl_canonD : ∀ (v : Value), NoColl (canonD v) ↔ NoColl v
  | .TupleV xs => by simp only [canonD, NoColl]; exact noColls_canonDs xs
  | .ADTV c t xs => by simp only [canonD, NoColl]; exact noColls_canonDs xs
  | .SetV _ _ | .MapV _ _ _ _ => by simp [canonD, NoColl]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => by simp [canonD]
theorem noColls_canonDs : ∀ (xs : List Value), NoColls (canonDs xs) ↔ NoColls xs
  | [] => by simp [canonDs]
  | x :: xs => by simp only [canonDs, NoColls]; rw [noColl_canonD x, noColls_canonDs xs]
end

mutual
theorem noColl_canonK : ∀ (v : Value), NoColl (canonK v) ↔ NoColl v
  | .TupleV xs => by simp only [canonK, NoColl]; exact noColls_canonKs xs
  | .ADTV c t xs => by simp only [canonK, NoColl]; exact noColls_canonKs xs
  | .SetV _ _ => by simp [canonK, NoColl]
  | .MapV _ _ _ _ => by simp only [canonK]; split <;> simp [NoColl]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => by simp [canonK]
theorem noColls_canonKs : ∀ (xs : List Value), NoColls (canonKs xs) ↔ NoColls xs
  | [] => by simp [canonKs]
  | x :: xs => by simp only [canonKs, NoColls]; rw [noColl_canonK x, noColls_canonKs xs]
end

mutual
/-- Values without collections hold no maps over Booleans or bit-vectors. -/
theorem noFin_of_noColl : ∀ {v : Value}, NoColl v → noFin v = true
  | .TupleV _, h | .ADTV _ _ _, h => by simp only [NoColl] at h; simp only [noFin]; exact noFins_of_noColls h
  | .SetV _ _, h | .MapV _ _ _ _, h | .PropV _ _, h | .BagV _ _, h => by simp [NoColl] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .ClosureV _ _ _, _ => by
    simp [noFin]
theorem noFins_of_noColls : ∀ {vs : List Value}, NoColls vs → noFins vs = true
  | [], _ => by simp [noFins]
  | _ :: _, h => by simp only [noFins, Bool.and_eq_true]; exact ⟨noFin_of_noColl h.1, noFins_of_noColls h.2⟩
end

/-- Values without collections of the same key-aware normal form have the same normal form. -/
theorem canonD_of_canonK_noColl {a b : Value} (hN : NoColl a ∨ NoColl b) (h : canonK a = canonK b) :
    NoColl a ∧ NoColl b ∧ canonD a = canonD b := by
  have hN' : NoColl a ∧ NoColl b := by
    rcases hN with hN | hN
    · exact ⟨hN, (noColl_canonK b).mp (h ▸ (noColl_canonK a).mpr hN)⟩
    · exact ⟨(noColl_canonK a).mp (h ▸ (noColl_canonK b).mpr hN), hN⟩
  refine ⟨hN'.1, hN'.2, ?_⟩
  rw [← canonK_eq_canonD (noFin_of_noColl hN'.1), ← canonK_eq_canonD (noFin_of_noColl hN'.2)]
  exact h

mutual
/-- Plain values hold no collections. -/
theorem noColl_of_plain : ∀ {v : Value}, Plain v → NoColl v
  | .TupleV _, h | .ADTV _ _ _, h => by
    simp only [Plain, NoColl] at h ⊢; exact noColls_of_plains h
  | .SetV _ _, h | .MapV _ _ _ _, h | .ClosureV _ _ _, h | .PropV _ _, h | .BagV _ _, h => by
    simp [Plain] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ => by simp [NoColl]
theorem noColls_of_plains : ∀ {vs : List Value}, Plains vs → NoColls vs
  | [], _ => trivial
  | _ :: _, h => ⟨noColl_of_plain h.1, noColls_of_plains h.2⟩
end

theorem refine_cases {T : Ty} : (∃ x U p, T = .RefinementType x U p) ∨
    ∀ x U p, T ≠ .RefinementType x U p := by
  by_cases h : ∃ x U p, T = .RefinementType x U p
  · exact .inl h
  · exact .inr fun x U p e => h ⟨x, U, p, e⟩

mutual
/-- Values of one type with the same normal form, one of them without collections outside
closures, are the same value. -/
theorem eq_of_canonD_noColl {cs : List Constructor} {ss : List ADTSort} : ∀ (a b : Value) (T : Ty),
    NoColl a → valTy cs ss T a = true → valTy cs ss T b = true → canonD a = canonD b → a = b
  | .TupleV xs, b, T, hN, ha, hb, h => by
    cases b <;> simp only [canonD, reduceCtorEq] at h
    rcases refine_cases (T := T) with ⟨x, T, p, rfl⟩ | hT
    · exact eq_of_canonD_noColl _ _ T hN (by rwa [valTy_refine] at ha) (by rwa [valTy_refine] at hb)
        (by simpa only [canonD] using h)
    cases T <;> simp only [valTy, baseV, Bool.false_eq_true] at ha hb
    rotate_left
    · exact absurd rfl (hT _ _ _)
    simp only [Value.TupleV.injEq] at h
    rw [eqs_of_canonDs_noColls xs _ _ hN ha hb h]
  | .ADTV c t xs, b, T, hN, ha, hb, h => by
    cases b <;> simp only [canonD, reduceCtorEq] at h
    rcases refine_cases (T := T) with ⟨x, T, p, rfl⟩ | hT
    · exact eq_of_canonD_noColl _ _ T hN (by rwa [valTy_refine] at ha) (by rwa [valTy_refine] at hb)
        (by simpa only [canonD] using h)
    cases T <;> simp only [valTy, baseV, Bool.false_eq_true] at ha hb
    rotate_left
    · exact absurd rfl (hT _ _ _)
    simp only [Value.ADTV.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨rfl, hb⟩ := hb
    split at ha
    · next hF =>
      rw [hF] at hb
      rw [eqs_of_canonDs_noColls xs _ _ hN ha hb h]
    · cases ha
  | .SetV _ _, _, _, hN, _, _, _ | .MapV _ _ _ _, _, _, hN, _, _, _ | .PropV _ _, _, _, hN, _, _, _
  | .BagV _ _, _, _, hN, _, _, _ => by simp [NoColl] at hN
  | .IntV _, b, _, _, _, _, h | .BoolV _, b, _, _, _, _, h | .UnitV, b, _, _, _, _, h
  | .CharV _, b, _, _, _, _, h | .RealV _ _, b, _, _, _, _, h | .StringV _, b, _, _, _, _, h
  | .BVV _ _ _, b, _, _, _, _, h | .FPV _ _ _, b, _, _, _, _, h
  | .RoundingModeV _, b, _, _, _, _, h | .GenericV _ _, b, _, _, _, _, h | .ClosureV _ _ _, b, _, _, _, _, h => by
    cases b <;> simp_all [canonD]
termination_by a _ T => (sizeOf a, sizeOf T)
/-- `eq_of_canonD_noColl` position by position. -/
theorem eqs_of_canonDs_noColls {cs : List Constructor} {ss : List ADTSort} :
    ∀ (xs ys : List Value) (Ts : List Ty), NoColls xs → valTys cs ss Ts xs = true →
      valTys cs ss Ts ys = true → canonDs xs = canonDs ys → xs = ys
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [canonDs] at h
  | x :: xs, y :: ys, Ts, hN, ha, hb, h => by
    cases Ts <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at ha hb
    simp only [canonDs, List.cons.injEq] at h
    rw [eq_of_canonD_noColl x y _ hN.1 ha.1 hb.1 h.1, eqs_of_canonDs_noColls xs ys _ hN.2 ha.2 hb.2 h.2]
termination_by xs _ Ts => (sizeOf xs, sizeOf Ts)
end

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults}

omit [ByResults] in
mutual
/-- Values related by `TR`, one of them plain, are the same value. -/
theorem tr_plain : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → Plain a ∨ Plain b → a = b
  | _, _, _, _, .base _, _ => rfl
  | _, _, _, _, .refine h, hp => tr_plain h hp
  | _, _, a, b, .perm _ _ ha hb h, hp => by
    rcases hp with hp | hp
    · exact eq_of_canonD_noColl a b _ (noColl_of_plain hp) ha hb h
    · exact (eq_of_canonD_noColl b a _ (noColl_of_plain hp) hb ha h.symm).symm
  | _, _, a, b, .permK _ _ ha hb h, hp => by
    obtain ⟨hNa, -, h⟩ := canonD_of_canonK_noColl (hp.imp noColl_of_plain noColl_of_plain) h
    exact eq_of_canonD_noColl a b _ hNa ha hb h
  | _, _, _, _, .mapS .., hp | _, _, _, _, .setS .., hp => by simp [Plain] at hp
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Plain] at hp
  | _, _, _, _, .comp _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Plain] at hp
  | _, _, _, _, .sem _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩, hp => by
    subst hf hg; simp [Plain] at hp
  | _, _, _, _, .clo (hsd := _) .., hp | _, _, _, _, .prop (hsd := _) .., hp | _, _, _, _, .any, hp
  | _, _, _, _, .bag (hsd := _) _, hp => by simp [Plain] at hp
  | _, _, _, _, .tuple h, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, _, .adt _ h _ _, hp => by simp only [Plain] at hp; rw [trl_plain h hp]
  | _, _, _, _, .set _ _, hp | _, _, _, _, .map _ _ _, hp => by simp [Plain] at hp
theorem trl_plain : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    Plains xs ∨ Plains ys → xs = ys
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hp => by
    simp only [Plains] at hp
    rw [tr_plain h (hp.imp (·.1) (·.1)), trl_plain t (hp.imp (·.2) (·.2))]
end

mutual
/-- Equivalent values, one of them plain, are the same value. -/
theorem ev_plain : ∀ {a b : Value}, Inox.Equivalent.EV a b → Plain a → a = b
  | .TupleV xs, _, h, hp => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Plain] at hp
    rw [evs_plain he hp]
  | .ADTV c t xs, _, h, hp => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Plain] at hp
    rw [evs_plain he hp]
  | .ClosureV .., _, _, hp | .PropV .., _, _, hp | .BagV .., _, _, hp | .SetV .., _, _, hp
  | .MapV .., _, _, hp => by simp [Plain] at hp
  | .IntV _, _, h, _ | .BoolV _, _, h, _ | .UnitV, _, h, _ | .CharV _, _, h, _
  | .RealV .., _, h, _ | .StringV _, _, h, _ | .BVV .., _, h, _ | .FPV .., _, h, _
  | .RoundingModeV _, _, h, _ | .GenericV _ _, _, h, _ => ((Inox.Equivalent.eqv_iff _ _).1 h).symm
/-- `ev_plain` position by position. -/
theorem evs_plain : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys → Plains xs → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h, hp => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [Plains] at hp
    rw [ev_plain h1 hp.1, evs_plain h2 hp.2]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by
    replace h : equiv_values _ _ = true := h
    simp at h
end

/-- Values of one step, one of them plain, are the same value. -/
theorem cstep_plain {T : Ty} {a b : Value} (h : CStep O P T a b) (hp : Plain a ∨ Plain b) :
    a = b := by
  obtain ⟨-, -, h | h⟩ := h
  · obtain ⟨l, h, -⟩ := h.trq world_self
    exact tr_plain h hp
  · rcases hp with hp | hp
    · exact ev_plain h hp
    · exact (ev_plain (Inox.Equivalent.eqv_symm h) hp).symm

/-- Values of one class, one of them plain, are the same value. -/
theorem csame_plain {T : Ty} {a b : Value} (h : CSame O P T a b) : Plain a ∨ Plain b → a = b := by
  induction h with
  | step h => exact cstep_plain h
  | symm _ ih => exact fun hp => (ih hp.symm).symm
  | trans _ _ ih1 ih2 =>
    rintro (hp | hp)
    · have e1 := ih1 (.inl hp); subst e1; exact ih2 (.inl hp)
    · have e2 := ih2 (.inr hp); subst e2; exact ih1 (.inr hp)

mutual
/-- Values related by `TR` hold collections outside closures alike. -/
theorem noColl_tr : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → (NoColl a ↔ NoColl b)
  | _, _, _, _, .base _ => Iff.rfl
  | _, _, _, _, .tuple h => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, _, .adt _ h _ _ => by simp only [NoColl]; exact noColls_trl h
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, _, .comp _ _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, _, .sem _ ⟨_, _, _, hf⟩ ⟨_, _, _, hg⟩ => by subst hf hg; simp [NoColl]
  | _, _, _, _, .prop (hsd := _) .. => by simp [NoColl]
  | _, _, _, _, .any => by simp [NoColl]
  | _, _, _, _, .set _ _ | _, _, _, _, .setS .. | _, _, _, _, .bag (hsd := _) _ | _, _, _, _, .map _ _ _
  | _, _, _, _, .mapS .. => by simp [NoColl]
  | _, _, _, _, .refine h => noColl_tr h
  | _, _, a, b, .perm _ _ _ _ h => by rw [← noColl_canonD a, h, noColl_canonD b]
  | _, _, a, b, .permK _ _ _ _ h => by rw [← noColl_canonK a, h, noColl_canonK b]
  | _, _, _, _, .clo (hsd := _) .. => by simp [NoColl]
/-- `noColl_tr` position by position. -/
theorem noColls_trl : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    (NoColls xs ↔ NoColls ys)
  | _, _, _, _, .nil => Iff.rfl
  | _, _, _, _, .cons h t => by simp only [NoColls]; rw [noColl_tr h, noColls_trl t]
end

mutual
/-- Equivalent values hold collections outside closures alike. -/
theorem noColl_ev : ∀ {a b : Value}, Inox.Equivalent.EV a b → (NoColl a ↔ NoColl b)
  | .TupleV xs, _, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [NoColl]; exact noColls_evs he
  | .ADTV c t xs, _, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [NoColl]; exact noColls_evs he
  | .ClosureV _ _ (.Env _ _), _, h => by
    obtain ⟨_, _, _, _, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp [NoColl]
  | .PropV _ (.Env _ _), _, h => by
    obtain ⟨_, _, _, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp [NoColl]
  | .SetV .., _, h | .BagV .., _, h => by
    obtain ⟨_, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp [NoColl]
  | .MapV .., _, h => by
    obtain ⟨_, _, _, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp [NoColl]
  | .IntV _, _, h | .BoolV _, _, h | .UnitV, _, h | .CharV _, _, h
  | .RealV .., _, h | .StringV _, _, h | .BVV .., _, h | .FPV .., _, h
  | .RoundingModeV _, _, h | .GenericV _ _, _, h => by rw [(Inox.Equivalent.eqv_iff _ _).1 h]
/-- `noColl_ev` position by position. -/
theorem noColls_evs : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys → (NoColls xs ↔ NoColls ys)
  | [], [], _ => Iff.rfl
  | x :: xs, y :: ys, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [NoColls]; rw [noColl_ev h1, noColls_evs h2]
  | [], _ :: _, h | _ :: _, [], h => by
    replace h : equiv_values _ _ = true := h
    simp at h
end

/-- Values without collections outside closures at a type neither of tuples, nor of data, nor of
function values, are scalars: a value equivalent to one is the same. -/
theorem ev_noColl {T : Ty} {a b : Value} (ha : TR Ws P T a a) (hN : NoColl a)
    (h : Inox.Equivalent.EV a b) (h1 : ∀ Ts, T ≠ .TupleType Ts)
    (h2 : ∀ s tps, T ≠ .ADTType s tps) (h3 : ∀ Ts U, T ≠ .FunctionType Ts U)
    (h4 : ∀ x U p, T ≠ .RefinementType x U p) :
    a = b := by
  have hv := tr_valTy ha
  cases a <;> try exact ((Inox.Equivalent.eqv_iff _ _).1 h).symm
  all_goals try (simp [NoColl] at hN; done)
  all_goals cases T <;> simp_all [valTy, baseV]

theorem noColls_mem : ∀ {xs : List Value}, NoColls xs → ∀ {x}, x ∈ xs → NoColl x
  | _ :: _, h, _, hx => by
    simp only [NoColls] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact noColls_mem h.2 hx

theorem erase_mem_self : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T}, T ∈ Ts → erase T = T
  | _ :: _, h, _, hT => by
    simp only [erase_all_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact erase_mem_self h.2 hT

/-- Values of one class hold collections outside closures alike. -/
theorem noColl_csame {T : Ty} {a b : Value} (h : CSame O P T a b) : NoColl a ↔ NoColl b := by
  induction h with
  | step h =>
    obtain ⟨-, -, h | h⟩ := h
    · obtain ⟨l, h, -⟩ := h.trq world_self
      exact noColl_tr h
    · exact noColl_ev h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem both_tuple {A : Ask} {Ws : Oracle → Prop} {Ts : List Ty} {xs ys : List Value}
    (h : Both Ws A P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : Boths Ws A P Ts xs ys := by
  cases h with
  | per on h =>
    refine .per on fun W w => ?_
    obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h W w)
    cases e1; cases e2
    exact h
  | tr l hl h1 h2 =>
    obtain ⟨_, _, e1, e2, h1⟩ := tr_tuple_cases h1
    obtain ⟨_, _, e3, e4, h2⟩ := tr_tuple_cases h2
    cases e1; cases e2; cases e3; cases e4
    exact .tr l hl h1 h2

theorem both_adt {A : Ask} {Ws : Oracle → Prop} {s : Id} {tps Fs : List Ty} {c c' : Id} {t t' : List Ty}
    {xs ys : List Value} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hm : Ws O) (h : Both Ws A P (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)) :
    Boths Ws A P (erase_all Fs) xs ys := by
  have fromTr : (∃ l, LeafOks Ws A P l ∧ TRq Ws P l (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys) ∧
      TRq Ws P l (.ADTType s tps) (.ADTV c' t' ys) (.ADTV c t xs)) →
      Boths Ws A P (erase_all Fs) xs ys := by
    rintro ⟨l, hl, h1, h2⟩
    obtain ⟨_, _, _, _, F1, e1, e2, hF1, h1, -⟩ := tr_adt_cases h1
    obtain ⟨_, _, _, _, F2, e3, e4, hF2, h2, -⟩ := tr_adt_cases h2
    cases e1; cases e2; cases e3; cases e4
    rw [hF] at hF1 hF2; cases hF1; cases hF2
    exact .tr l hl h1 h2
  cases h with
  | tr l hl h1 h2 => exact fromTr ⟨l, hl, h1, h2⟩
  | per on h =>
    rcases (em (foI P (.ADTType s tps))).symm with hf | hf
    · refine .per on fun W w => ?_
      obtain ⟨-, _, _, _, _, e1, e2, hF', hl⟩ := (perT_adt hf).1 (h W w)
      simp only [Value.ADTV.injEq] at e1 e2
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨-, -, rfl⟩ := e2
      rw [hF] at hF'
      cases hF'
      exact hl
    · obtain ⟨⟨ha, hb⟩, h⟩ := perT_foI hf (fun _ h => by cases h) (h O hm)
      exact fromTr ⟨_, leafOks_self, .perm hf.1 hf.2 (tcv_valTy ha) (tcv_valTy hb) h,
        .perm hf.1 hf.2 (tcv_valTy hb) (tcv_valTy ha) h.symm⟩

theorem boths_cons {Ws : Oracle → Prop} {T : Ty} {Ts : List Ty} {x y : Value} {xs ys : List Value}
    (h : Boths Ws A P (T :: Ts) (x :: xs) (y :: ys)) : Both Ws A P T x y ∧ Boths Ws A P Ts xs ys := by
  cases h with
  | per on h =>
    simp only [PerL] at h
    exact ⟨.per on fun W w => (h W w).1, .per on fun W w => (h W w).2⟩
  | tr l hl h1 h2 =>
    cases h1 with | cons h1 t1 =>
    cases h2 with | cons h2 t2 =>
    exact ⟨.tr l hl h1 h2, .tr l hl t1 t2⟩

section
variable {c : Ty → Value → Int} {K : Id → List Ty → Option Id}
  (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
    CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)

include hF

omit hF in
mutual
/-- Values of one step of a class at an erased type, without collections, are lowered alike. -/
theorem lowerT_cstepN
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b) :
    ∀ {l : Leaf} {T : Ty} {a b : Value}, erase T = T → TRq Ws P l T a b →
    Both (World O P) (.admitted O P) P T a b → SelfT O P T a → SelfT O P T b → NoColl a →
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | _, _, _, _, hT, .tuple h1, h, h3, h4, hN => by
    simp only [erase, Ty.TupleType.injEq] at hT
    simp only [lowerT]
    rw [lowerTs_cstepN hF hT h1 (both_tuple h)
      (selfT_tuple h3) (selfT_tuple h4) hN]
  | _, _, _, _, _, (.adt (Fs := Fs) (xs := xs) (ys := ys) hF1 h1 _ _), h, h3, h4, hN => by
    simp only [lowerT, hF1]
    rw [lowerTs_erase Fs xs, lowerTs_erase Fs ys,
      lowerTs_cstepN hF (erase_all_erase_all Fs) h1 (both_adt hF1 world_self h)
        (selfT_adt hF1 h3) (selfT_adt hF1 h4) hN]
  | _, _, _, _, hT, .fo _ _ _ _ _ _ _ _ _ ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4, _ => by
    subst hf hg
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨h3, h4, .inl h2⟩]
  | _, _, _, _, hT, .comp _ _ ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4, _ => by
    subst hf hg
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨h3, h4, .inl h2⟩]
  | _, _, _, _, hT, .sem _ ⟨ps, b, e, hf⟩ ⟨ps', b', e', hg⟩, h2, h3, h4, _ => by
    subst hf hg
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨h3, h4, .inl h2⟩]
  | _, _, _, _, hT, (.clo (hsd := _) ..), h2, h3, h4, _ => by
    simp only [lowerT]
    rw [hT, hF _ _ _ _ hT ⟨h3, h4, .inl h2⟩]
  | _, _, _, _, _, .base _, _, _, _, _ => rfl
  | _, _, _, _, hT, .refine _, _, _, _, _ => absurd hT (erase_ne_refine _ _ _ _)
  | _, _, _, _, _, .prop (hsd := _) .., _, _, _, hN | _, _, _, _, _, .any, _, _, _, hN => by simp [NoColl] at hN
  | _, _, _, _, _, .set _ _, _, _, _, hN | _, _, _, _, _, .setS .., _, _, _, hN
  | _, _, _, _, _, .bag (hsd := _) _, _, _, _, hN
  | _, _, _, _, _, .mapS .., _, _, _, hN | _, _, _, _, _, .map _ _ _, _, _, _, hN => by simp [NoColl] at hN
  | _, _, a, b, _, .perm _ _ ha hb h, _, _, _, hN => by rw [eq_of_canonD_noColl a b _ hN ha hb h]
  | _, _, a, b, _, .permK _ _ ha hb h, _, _, _, hN => by
    obtain ⟨-, -, h⟩ := canonD_of_canonK_noColl (.inl hN) h
    rw [eq_of_canonD_noColl a b _ hN ha hb h]
/-- `lowerT_cstepN` position by position. -/
theorem lowerTs_cstepN
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b) :
    ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, erase_all Ts = Ts →
    TRLq Ws P l Ts xs ys → Boths (World O P) (.admitted O P) P Ts xs ys →
    SelfTs O P Ts xs → SelfTs O P Ts ys → NoColls xs →
    lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs =
      lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys
  | _, _, _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, _, hT, .cons h t, h2, h3, h4, hN => by
    simp only [erase_all_cons, List.cons.injEq] at hT
    obtain ⟨h3, t3⟩ := selfTs_cons h3
    obtain ⟨h4, t4⟩ := selfTs_cons h4
    simp only [NoColls] at hN
    simp only [lowerTs]
    rw [lowerT_cstepN hF hT.1 h (boths_cons h2).1
        h3 h4 hN.1,
      lowerTs_cstepN hF hT.2 t (boths_cons h2).2
        t3 t4 hN.2]
end

/-- Values of one class at an erased type, the first without collections, are lowered alike. -/
theorem lowerT_csameN {T : Ty} (hT : erase T = T) {a b : Value} (h : CSame O P T a b)
    (hN : NoColl a) :
    lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b := by
  induction h with
  | step h =>
    obtain ⟨h3, h4, h | h⟩ := h
    · obtain ⟨l, h0, -⟩ := h.trq world_self
      exact lowerT_cstepN hF hT h0 h h3 h4 hN
    · refine lowerT_ev (A := fun T => erase T = T) (Q := NoColl) (fun Ts h T hm => ?_)
        (fun _ _ _ Fs _ _ T hm => ?_) (fun T h => ?_)
        (fun xs h x hx => noColls_mem (by simpa only [NoColl] using h) hx)
        (fun _ _ xs h x hx => noColls_mem (by simpa only [NoColl] using h) hx)
        (fun Ts U a b hA h => ?_) (fun T a b hN ha _ h n1 n2 n3 n4 => ?_) _ _ _ _ (Nat.lt_succ_self _) hT hN
        h3 h4 h
      · simp only [erase, Ty.TupleType.injEq] at h
        exact erase_mem_self h hm
      · exact erase_mem_self (erase_all_erase_all Fs) hm
      · cases T <;> first | exact h | exact absurd h (erase_ne_refine _ _ _ _)
      · rw [hA]; exact hF Ts U a b hA h
      · rw [ev_noColl ha hN h n1 n2 n3 n4]
  | symm h ih => exact (ih ((noColl_csame h).mpr hN)).symm
  | trans h _ ih1 ih2 => exact (ih1 hN).trans (ih2 ((noColl_csame h).mp hN))

end

/-- Values of one class at a type parameter are the same value. -/
theorem csame_tparam {x : Id} {a b : Value} (h : CSame O P (.TypeParameter x) a b) : a = b := by
  induction h with
  | @step a b h =>
    obtain ⟨h0, -, h1 | h⟩ := h
    · obtain ⟨l, h1, -⟩ := h1.trq world_self
      cases h1 with
      | base _ => rfl
      | perm _ _ ha hb hc =>
        exact eq_of_canonD_noColl a b _ (by cases a <;> simp_all [valTy, baseV, NoColl]) ha hb hc
      | permK _ _ ha hb hc =>
        obtain ⟨hNa, -, hc⟩ := canonD_of_canonK_noColl (.inl (by cases a <;> simp_all [valTy, baseV, NoColl])) hc
        exact eq_of_canonD_noColl a b _ hNa ha hb hc
    · have hv := tcv_valTy (SelfT.tcv h0)
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
      exact ((Inox.Equivalent.eqv_iff _ _).1 h).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Values of one class at the erasure of `U`, the second without collections, are lowered
alike at `U`, as the results of applications are, by codes at erased types that give the function
values of one class one code. -/
theorem lowerIn_csame {c : Ty → Value → Int} {K : Id → List Ty → Option Id} {τ : List (Id × Id)}
    (hF : ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b)
    {U : Ty} {a b : Value} (h : CSame O P (erase U) a b) (hN : NoColl b) :
    lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ U a =
      lowerIn (pCs P) (pSs P) (fun T => c (erase T)) K τ U b := by
  cases hw : wrapTy τ U with
  | some d =>
    cases U <;> simp only [wrapTy, reduceCtorEq] at hw
    rw [csame_tparam h]
  | none =>
    rw [lowerIn_none hw, lowerIn_none hw, lowerT_erase U a, lowerT_erase U b]
    exact lowerT_csameN hF (erase_erase U) h ((noColl_csame h).mpr hN)

/-- The codes by classes give the function values of one class one code. -/
theorem chainCodeT_cstep {Ts : List Ty} {U : Ty} {a b : Value}
    (_hT : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (h : CStep O P (.FunctionType Ts U) a b) :
    chainCodeT O P (.FunctionType Ts U) a = chainCodeT O P (.FunctionType Ts U) b := by
  have := chainCodeT_eq (O := O) (P := P) (Gen.step h)
  exact this

variable [br]

/-- Codes by classes at erased types: of the values of one code, at types of one erasure, of one
class there; and taken at the erasure of their type, of one code on the steps of a class at an
erased function type. -/
def ClassCd (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop :=
  ClassCodes O P cd ∧ ∃ c : Ty → Value → Int, cd = (fun T => c (erase T)) ∧
    ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b

/-- The codes by classes are `ClassCd`. -/
theorem classCd_chain [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) : ClassCd O P (fun T => chainCodeT O P (erase T)) :=
  ⟨classCodes_chain hO, _, rfl, fun _ _ _ _ hT h => chainCodeT_cstep hT h⟩

/-- `lowerIn_csame` for `ClassCd`. -/
theorem lowerIn_csame_cd {cd : Ty → Value → Int} (hC : ClassCd O P cd) {K : Id → List Ty → Option Id}
    {τ : List (Id × Id)} {U : Ty} {a b : Value} (h : CSame O P (erase U) a b) (hN : NoColl b) :
    lowerIn (pCs P) (pSs P) cd K τ U a = lowerIn (pCs P) (pSs P) cd K τ U b := by
  obtain ⟨-, c, rfl, hF⟩ := hC
  exact lowerIn_csame hF h hN

end Inox.Joined
