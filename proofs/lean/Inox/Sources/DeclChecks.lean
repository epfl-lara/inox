/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackQ
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the declarations accept those of the fragment

`sourceCheck` (`Inox/Source.lean`) checks that the datatypes (`dataCheck`), the signatures of the
functions (`sigCheck`) and the free variables of the query (`varsCheck`) are of the fragment. These
checks decide what the bridge asks of them (`DataOk`, `FoData`, `SigOk`): the kinds that the checks
compute exist exactly for the types of the bridge (`kind_of_fragTy`, the converse of
`fragTy_of_kind`), so each check accepts the declarations that the bridge asks for
(`dataCheck_of`, `sigCheck_of`, `varsCheck_of`). With the equations (`eqCheckP`) and the base
clauses and the query (`baseCheck_of` of `Inox/Sources/ReadBackQ.lean`), `sourceCheck` accepts
the certificate (`sourceCheck_of`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh

variable [FunTyping] [FunCodes]

mutual
/-- A type without a datatype has all its datatypes in any list. -/
theorem foIn_of_flat {fo : List Id} : ∀ {T : Ty}, Flat T → FoIn fo T
  | .ADTType _ _, h => h.elim
  | .SetType A, h => foIn_of_flat (T := A) h
  | .MapType A B, h => ⟨foIn_of_flat (T := A) h.1, foIn_of_flat (T := B) h.2⟩
  | .TupleType Ts, h => foIns_of_flats (Ts := Ts) h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _
  | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ | .FunctionType _ _, _ => trivial
theorem foIns_of_flats {fo : List Id} : ∀ {Ts : List Ty}, Flats Ts → FoIns fo Ts
  | [], _ => trivial
  | _ :: _, h => ⟨foIn_of_flat h.1, foIns_of_flats h.2⟩
end

mutual
/-- The converse of `foInB_spec`. -/
theorem foInB_of {fo : List Id} : ∀ {T : Ty}, Fo T → FoIn fo T → foInB fo T = true
  | .FunctionType _ _, h, _ => h.elim
  | .ADTType s _, _, h => by simpa [foInB, FoIn] using h
  | .SetType A, h, h' => by simpa [foInB] using foInB_of (T := A) h h'
  | .MapType A B, h, h' => by
    simp only [foInB, foInB_of (T := A) h.1 h'.1, foInB_of (T := B) h.2 h'.2, Bool.and_self]
  | .TupleType Ts, h, h' => by simpa [foInB] using foInsB_of (Ts := Ts) h h'
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .BVType _ _, _, _
  | .StringType, _, _ | .UnitType, _, _ | .CharType, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .BagType _, _, _
  | .RefinementType _ _ _, _, _ | .PropType, _, _ | .PiType _ _, _, _
  | .SigmaType _ _, _, _ => by simp [foInB]
theorem foInsB_of {fo : List Id} : ∀ {Ts : List Ty}, Fos Ts → FoIns fo Ts → foInsB fo Ts = true
  | [], _, _ => rfl
  | _ :: _, h, h' => by simp only [foInsB, foInB_of h.1 h'.1, foInsB_of h.2 h'.2, Bool.and_self]
end

mutual
/-- The kind of a type without functions, whose datatypes are of `fo`, is one of `fo`. -/
theorem isFoD_of_kind {D : List Data} {fo : List Id} :
    ∀ (T : Ty) {k : K}, kind D T = some k → Fo T → FoIn fo T → k.isFoD fo = true
  | .IntegerType, k, h, _, _ | .BooleanType, k, h, _, _ | .RealType, k, h, _, _
  | .StringType, k, h, _, _ => by simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .BVType s w, k, h, _, _ => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .ADTType s [], k, h, _, h' => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simpa [K.isFoD, FoIn] using h'
    · cases h
  | .SetType A, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i a ha
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD]; exact isFoD_of_kind A ha hf h'
      · cases h
    · cases h
  | .MapType A B, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i a b ha hb
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD, isFoD_of_kind A ha hf.1 h'.1, isFoD_of_kind B hb hf.2 h'.2,
          Bool.and_self]
      · cases h
    · cases h
  | .TupleType Ts, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i ks hks
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD]; exact isFoD_of_kinds Ts hks hf h'
      · cases h
    · cases h
  | .FunctionType _ _, _, _, hf, _ => hf.elim
  | .ADTType _ (_ :: _), _, h, _, _ | .UnitType, _, h, _, _ | .CharType, _, h, _, _
  | .FPType _ _, _, h, _, _ | .RoundingModeType, _, h, _, _ | .TypeParameter _, _, h, _, _
  | .BagType _, _, h, _, _ | .RefinementType _ _ _, _, h, _, _ | .PropType, _, h, _, _
  | .PiType _ _, _, h, _, _ | .SigmaType _ _, _, h, _, _ => by simp [kind] at h
theorem isFoD_of_kinds {D : List Data} {fo : List Id} :
    ∀ (Ts : List Ty) {ks : K}, kinds D Ts = some ks → Fos Ts → FoIns fo Ts → ks.isFoD fo = true
  | [], ks, h, _, _ => by simp only [kinds, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, h, hf, h' => by
    simp only [kinds] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [K.isFoD, isFoD_of_kind T hk hf.1 h'.1, isFoD_of_kinds Ts hks hf.2 h'.2,
        Bool.and_self]
    · cases h
end

/-- The kind of a type that the semantics compares is one of `foNames`. -/
theorem isFoD_of_eqTy {D : List Data} {T : Ty} {k : K} (h : kind D T = some k) (he : EqTy D T) :
    k.isFoD (foNames D) = true := by
  rcases he with ⟨hf, hfl | ⟨_, hin⟩⟩
  · exact isFoD_of_kind T h hf (foIn_of_flat hfl)
  · exact isFoD_of_kind T h hf hin

mutual
/-- **The converse of `fragTy_of_kind`.** The types of the bridge have kinds. -/
theorem kind_of_fragTy {D : List Data} : ∀ (T : Ty), FragTy D T → (kind D T).isSome = true
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ => rfl
  | .BVType s w, h => by simp only [kind, show 0 < w from h, ↓reduceIte, Option.isSome_some]
  | .ADTType s [], h => by
    simp only [FragTy] at h
    simp only [kind, h, ↓reduceIte, Option.isSome_some]
  | .SetType A, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy A h.1)
    have hel : a.isElD (foNames D) = true := by
      rcases h.2 with he | hfn
      · cases a <;> first | rfl | (simp only [K.isElD]; exact isFoD_of_eqTy ha he)
      · cases A <;> simp only [IsFn] at hfn
        rename_i As B
        obtain ⟨ks, b, hks, hb, rfl⟩ : ∃ ks b, kinds D As = some ks ∧ kind D B = some b ∧
            a = .fn ks b := by
          simp only [kind] at ha
          split at ha
          · rename_i ks b hks hb
            simp only [Option.some.injEq] at ha
            exact ⟨ks, b, hks, hb, ha.symm⟩
          · cases ha
        rfl
    simp only [kind, ha, hel, ↓reduceIte, Option.isSome_some]
  | .MapType A B, h => by
    obtain ⟨hA, hB, hk, heA, heB, hfin⟩ := h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy A hA)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy B hB)
    have hc : (infSort (trT D A) = true ∨ (finKey (trT D A) = true ∧ simpleSort (trT D B) = true)) ∧
        a.isFoD (foNames D) = true ∧ b.isFoD (foNames D) = true ∧ finFreeD D A = true :=
      ⟨hk, isFoD_of_eqTy ha heA, isFoD_of_eqTy hb heB, hfin⟩
    simp only [kind, ha, hb]
    rw [if_pos hc]; rfl
  | .FunctionType As B, h => by
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys As h.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy B h.2)
    simp only [kind, hks, hb, Option.isSome_some]
  | .TupleType Ts, h => by
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys Ts h.1)
    simp only [kind, hks, h.2, ↓reduceIte, Option.isSome_some]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .RefinementType _ _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h.elim
theorem kinds_of_fragTys {D : List Data} : ∀ (Ts : List Ty), FragTys D Ts → (kinds D Ts).isSome = true
  | [], _ => rfl
  | T :: Ts, h => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy T h.1)
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys Ts h.2)
    simp only [kinds, hk, hks, Option.isSome_some]
end

/-- **The converse of `dataOk_of_check`.** -/
theorem dataCheck_of {D : List Data} (hD : DataOk D) (hF : FoData D) : dataCheck D = true := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨hD.nodup, hD.ctors⟩, hD.sels⟩, fun d hd c hc f hf => ⟨kind_of_fragTy _
    (hD.fields d hd c hc f hf), ?_⟩⟩, fun d hd => ⟨⟨hD.resolved d hd, hD.wf d hd⟩, ?_⟩⟩
  · by_cases hn : (foNames D).contains d.name = true
    · have := hF d hd (List.contains_iff_mem.mp hn) c hc f hf
      exact Or.inr (foInB_of this.1 this.2)
    · exact Or.inl (by simpa using hn)
  · cases ht : d.tuple
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hD.tuples d hd ht)

/-- **The converse of `sigOk_of_check`.** -/
theorem sigCheck_of {D : List Data} {S : List Sig} (h : SigOk D S) : sigCheck D S = true := by
  simp only [sigCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  exact ⟨h.nodup, fun s hs => ⟨⟨kind_of_fragTy _ (h.ret s hs), h.pnodup s hs⟩,
    fun p hp => ⟨kind_of_fragTy _ (h.params s hs p hp), fun s' hs' => h.fresh s hs p hp s' hs'⟩⟩⟩

/-- `varsCheck` accepts variables of the types of the bridge named after no function. -/
theorem varsCheck_of {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    (h : ∀ p ∈ Γ, FragTy D p.2 ∧ ∀ s ∈ S, p.1 ≠ s.name) : varsCheck D S Γ = true := by
  simp only [varsCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq]
  exact fun p hp => ⟨kind_of_fragTy _ (h p hp).1, (h p hp).2⟩

/-- **The converse of `sourceCheck`**, up to the equations and the base clauses: where the
datatypes, the signatures and the free variables of the query are as the bridge asks, the equations
pass `eqCheckP` and the base clauses and the query `baseCheck` (`baseCheck_of`), `sourceCheck`
accepts the certificate. -/
theorem sourceCheck_of {r : TermSteps} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ r.equations, eqCheckP (dataOf r) (sigsR r) e = true)
    (hV : ∀ p ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query,
      FragTy (dataOf r) p.2 ∧ ∀ s ∈ sigsR r, p.1 ≠ s.name)
    (hB : baseCheck r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.base r.query = true) :
    sourceCheck r = true := by
  simp only [sourceCheck, dataCheck_of hD hF, sigCheck_of hS, varsCheck_of hV, hB,
    List.all_eq_true.mpr hE, Bool.and_self]


/-! ## What the reader is given

Some of the agreements of `ReadsBack` between the hints of the certificate (`appIds`) and its
program hold by the way the reader builds them: the functions of no parameters are read as calls,
the variables of the query, which are named after no function, are not, the predicates of the
hints are those of the equations, and the variables are typed from the sorts (`tyOf`) or the hints
(`fnTy`), at unsigned bit-vectors (`readsBack_of`). -/

mutual
/-- The types of the hints of function values have no signed bit-vectors. -/
theorem tyUnsigned_fnTy (tl : List native_String) : ∀ t : FnTy, tyUnsigned (fnTy tl t) = true
  | .base T => tyUnsigned_tyOf tl T
  | .fn as b => by
    simp only [fnTy, tyUnsigned, tysUnsigned_fnTys tl as, tyUnsigned_fnTy tl b, Bool.and_self]
  | .set a => by simp only [fnTy, tyUnsigned, tyUnsigned_fnTy tl a]
  | .tup as => by simp only [fnTy, tyUnsigned, tysUnsigned_fnTys tl as]
  | .map a b => by
    simp only [fnTy, tyUnsigned, tyUnsigned_fnTy tl a, tyUnsigned_fnTy tl b, Bool.and_self]
theorem tysUnsigned_fnTys (tl : List native_String) : ∀ as : List FnTy, tysUnsigned (fnTys tl as) = true
  | [] => rfl
  | a :: as => by
    simp only [fnTys, tysUnsigned, tyUnsigned_fnTy tl a, tysUnsigned_fnTys tl as, Bool.and_self]
end

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β} :
    ∀ {l : List (α × β)}, l.lookup x = some y → (x, y) ∈ l
  | [], h => by cases h
  | p :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      simp only [beq_iff_eq] at hx
      simp only [Option.some.injEq] at h
      subst hx h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_fnVars {tl : List native_String} {fns : FnHints} {x : native_String} {T : Ty}
    (h : (fnVars tl fns).lookup x = some T) : tyUnsigned T = true := by
  have hm := mem_of_lookup h
  simp only [fnVars, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨p, -, -, rfl⟩ := hm
  exact tyUnsigned_fnTy tl _

/-- The variables of the query: of unsigned types, named after no function. -/
theorem mem_varsOf {tl : List native_String} {fns : FnHints} {S : List Sig} {base : List Term}
    {x : Id} {T : Ty} (h : (x, T) ∈ varsOf tl (fnVars tl fns) S base) :
    tyUnsigned T = true ∧ ∀ s ∈ S, x ≠ s.name := by
  simp only [varsOf, List.mem_filter, List.mem_map, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨p, -, hp⟩, hS⟩ := h
  simp only [Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  refine ⟨?_, hS⟩
  cases hl : (fnVars tl fns).lookup p.1 with
  | some T' => simp only [Option.getD_some]; exact lookup_fnVars hl
  | none => simp only [Option.getD_none]; exact tyUnsigned_tyOf tl _

theorem fieldsOfCons_unsigned (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) (i : Nat) :
    ∀ (c : SmtDatatypeCons) (j : Nat), ∀ f ∈ fieldsOfCons tl fh s i c j, tyUnsigned f.2 = true
  | .unit, _, f, hf => by simp [fieldsOfCons] at hf
  | .cons U c, j, f, hf => by
    simp only [fieldsOfCons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · split
      · exact tyUnsigned_fnTy tl _
      · exact tyUnsigned_tyOf tl _
    · exact fieldsOfCons_unsigned tl fh s i c (j + 1) f hf

theorem ctorsOfDt_unsigned (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) :
    ∀ (dt : SmtDatatype) (i : Nat), ∀ c ∈ ctorsOfDt tl fh s dt i, ∀ f ∈ c.2, tyUnsigned f.2 = true
  | .null, _, c, hc => by simp [ctorsOfDt] at hc
  | .sum k dt, i, c, hc => by
    simp only [ctorsOfDt, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact fieldsOfCons_unsigned tl fh s i k 0
    · exact ctorsOfDt_unsigned tl fh s dt (i + 1) c hc

/-- The fields of the datatypes that the reader builds are of unsigned types. -/
theorem datasOf_unsigned (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (ts : List SmtTerm) (Ts : List SmtType) :
    ∀ d ∈ datasOf tl fh ts Ts, ∀ c ∈ d.ctors, ∀ f ∈ c.2, tyUnsigned f.2 = true := by
  intro d hd c hc
  simp only [datasOf, List.mem_map] at hd
  obtain ⟨p, -, rfl⟩ := hd
  exact ctorsOfDt_unsigned tl fh p.1 _ 0 c hc

theorem dataOf_unsigned (r : TermSteps) :
    ∀ d ∈ dataOf r, ∀ c ∈ d.ctors, ∀ f ∈ c.2, tyUnsigned f.2 = true := by
  unfold dataOf
  simp only []
  split
  · exact datasOf_unsigned _ _ _ _
  · split
    · exact datasOf_unsigned _ _ _ _
    · exact datasOf_unsigned _ _ _ _

theorem ctorsUnsigned_of (r : TermSteps) :
    ∀ c d i fs, findCtor (dataOf r) c = some (d, i, fs) → ∀ f ∈ fs, tyUnsigned f.2 = true := by
  intro c d i fs h f hf
  obtain ⟨hd, hc⟩ := findCtor_spec h
  exact dataOf_unsigned r d hd _ (List.mem_of_getElem? hc) f hf

theorem selsUnsigned_of (r : TermSteps) :
    ∀ x d i j T, findSel (dataOf r) x = some (d, i, j, T) → tyUnsigned T = true := by
  intro x d i j T h
  obtain ⟨hd, c, fs, hc, hf⟩ := findSel_spec h
  exact dataOf_unsigned r d hd _ (List.mem_of_getElem? hc) _ (List.mem_of_getElem? hf)

/-- The types of a list of named types have no signed bit-vectors. -/
def NamedU (vs : List (α × Ty)) : Prop := ∀ p ∈ vs, tyUnsigned p.2 = true

theorem namedU_fnTys {α : Type} (tl : List native_String) (l : List (α × FnTy)) :
    NamedU (l.map fun p => (p.1, fnTy tl p.2)) := by
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact tyUnsigned_fnTy tl _

theorem lookup_namedU {vs : List (native_String × Ty)} (hv : NamedU vs) {x : native_String} {T : Ty}
    (h : vs.lookup x = some T) : tyUnsigned T = true :=
  hv _ (mem_of_lookup h)

theorem argTypes_unsigned (tl : List native_String) {vs : List (native_String × Ty)} (hv : NamedU vs)
    {t : SmtTerm} {s : native_String} {Ts : List Ty} (h : argTypes tl vs t = some (s, Ts)) :
    ∀ T ∈ Ts, tyUnsigned T = true := by
  unfold argTypes at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro T hT
      simp only [List.map_map, List.mem_map, Function.comp] at hT
      obtain ⟨q, -, rfl⟩ := hT
      obtain ⟨a, A⟩ := q
      simp only
      split
      · cases hl : vs.lookup _ with
        | some U => simpa using lookup_namedU hv hl
        | none => simpa using tyUnsigned_tyOf tl A
      · simpa using tyUnsigned_tyOf tl A
    · cases h
  · cases h

theorem forall_mem_append' {α : Type} {P : α → Prop} {l1 l2 : List α} (h1 : ∀ p ∈ l1, P p)
    (h2 : ∀ p ∈ l2, P p) : ∀ p ∈ l1 ++ l2, P p := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem argTypes_all (tl : List native_String) {vs : List (native_String × Ty)} (hv : NamedU vs)
    (t : SmtTerm) : ∀ p ∈ (argTypes tl vs t).toList, ∀ T ∈ p.2, tyUnsigned T = true := by
  intro p hp
  simp only [Option.mem_toList] at hp
  exact argTypes_unsigned tl hv hp

theorem fnArgHeads_unsigned (tl : List native_String) {vs : List (native_String × Ty)} (hv : NamedU vs)
    (t : SmtTerm) : ∀ p ∈ fnArgHeads tl vs t, ∀ T ∈ p.2, tyUnsigned T = true := by
  fun_induction fnArgHeads tl vs t
  all_goals first
    | (intro p hp; simp at hp; done)
    | assumption
    | ((repeat' apply forall_mem_append') <;> first | assumption | exact argTypes_all tl hv _)

theorem fnArgs_unsigned (r : TermSteps) : ∀ p ∈ fnArgs r, ∀ T ∈ p.2, tyUnsigned T = true := by
  intro p hp
  simp only [fnArgs, List.mem_flatMap] at hp
  obtain ⟨t, -, hp⟩ := hp
  exact fnArgHeads_unsigned _ (namedU_fnTys _ _) t p hp

theorem fnRet_unsigned {T B : Ty} (h : fnRet T = some B) (hT : tyUnsigned T = true) :
    tyUnsigned B = true := by
  cases T <;> simp only [fnRet, reduceCtorEq] at h
  simp only [Option.some.injEq] at h; subst h
  simp only [tyUnsigned, Bool.and_eq_true] at hT
  exact hT.2

theorem tysUnsigned_mem {Ts : List Ty} (h : tysUnsigned Ts = true) : ∀ T ∈ Ts, tyUnsigned T = true := by
  induction Ts with
  | nil => intro T hT; cases hT
  | cons U Ts ih =>
    simp only [tysUnsigned, Bool.and_eq_true] at h
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact ih h.2 T hT

/-- The signature of a function of an equation is of unsigned types. -/
theorem sigOf_unsigned (e : Equation) :
    tyUnsigned (sigOf e).ret = true ∧ ∀ p ∈ (sigOf e).params, tyUnsigned p.2 = true := by
  unfold sigOf
  split
  · refine ⟨?_, ?_⟩
    · simp only [retOf]
      cases hf : (fnApps e.tuples e.fns).find? _ with
      | none => simpa using tyUnsigned_tyOf _ _
      | some q =>
        have hq := namedU_fnTys e.tuples e.fns.apps q (List.mem_of_find?_eq_some hf)
        cases hr : fnRet q.2 with
        | none => simpa [hr] using tyUnsigned_tyOf _ _
        | some B => simpa [hr] using fnRet_unsigned hr hq
    · intro p hp
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
      cases hl : (fnVars e.tuples e.fns).lookup q.1 with
      | some T => simpa using lookup_fnVars hl
      | none => simpa using tyUnsigned_tyOf _ _
  · exact ⟨rfl, fun p hp => by simp at hp⟩

theorem freeSig_unsigned (tl : List native_String) (h : native_String × SmtType) :
    tyUnsigned (freeSig tl h).ret = true ∧ ∀ p ∈ (freeSig tl h).params, tyUnsigned p.2 = true := by
  refine ⟨tyUnsigned_tyOf _ _, fun p hp => ?_⟩
  simp only [freeSig, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact tyUnsigned_tyOf _ _

theorem zip_params_unsigned {As : List Ty} (hA : ∀ T ∈ As, tyUnsigned T = true) (f : Nat × Ty → Id) :
    ∀ p ∈ ((List.range As.length).zip As).map (fun p => (f p, p.2)), tyUnsigned p.2 = true := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hA _ (List.of_mem_zip hq).2

/-- The signature of a function that no equation defines is of unsigned types, where the hints
are. -/
theorem freeSigH_unsigned (tl : List native_String) {apps fails ords : List (native_String × Ty)}
    {fargs : List (native_String × List Ty)} (ha : NamedU apps) (hf : NamedU fails) (ho : NamedU ords)
    (hg : ∀ p ∈ fargs, ∀ T ∈ p.2, tyUnsigned T = true) (h : native_String × SmtType) :
    tyUnsigned (freeSigH tl apps h fails ords fargs).ret = true ∧
      ∀ p ∈ (freeSigH tl apps h fails ords fargs).params, tyUnsigned p.2 = true := by
  have fnU : ∀ {vs : List (native_String × Ty)}, NamedU vs → ∀ {As B},
      vs.lookup h.1 = some (.FunctionType As B) →
        tysUnsigned As = true ∧ tyUnsigned B = true := fun hv _ _ hl => by
    have := lookup_namedU hv hl
    simpa [tyUnsigned] using this
  unfold freeSigH
  split
  · rename_i As B hl
    obtain ⟨hAs, hB⟩ := fnU ha hl
    refine ⟨hB, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [tyUnsigned, hAs, hB]
    · exact zip_params_unsigned (tysUnsigned_mem hAs) _ p hp
  · split
    · rename_i As B hl
      obtain ⟨hAs, hB⟩ := fnU hf hl
      refine ⟨rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [tyUnsigned, hAs, hB]
      · exact zip_params_unsigned (tysUnsigned_mem hAs) _ p hp
    · split
      · rename_i As B hl
        obtain ⟨hAs, hB⟩ := fnU ho hl
        refine ⟨rfl, fun p hp => ?_⟩
        simp only [List.mem_singleton] at hp; subst hp
        simp [tyUnsigned, hAs, hB]
      · split
        · rename_i As hl
          split
          · refine ⟨(freeSig_unsigned tl h).1, ?_⟩
            exact zip_params_unsigned (hg _ (mem_of_lookup hl)) (fun p => "@p" ++ toString p.1)
          · exact freeSig_unsigned tl h
        · exact freeSig_unsigned tl h

/-- **The functions that the reader reads are of unsigned types.** -/
theorem sigsUnsigned_of (r : TermSteps) :
    ∀ s ∈ sigsR r, tyUnsigned s.ret = true ∧ ∀ p ∈ s.params, tyUnsigned p.2 = true := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    exact sigOf_unsigned e
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
      exact freeSigH_unsigned _ (namedU_fnTys _ _) (namedU_fnTys _ _) (namedU_fnTys _ _)
        (fnArgs_unsigned r) h
    · obtain ⟨g, hg, h⟩ := noValSigs_spec hs
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
      rw [h]
      exact ⟨rfl, (sigOf_unsigned e).2⟩

/-- A function that no equation defines is a dispatcher only where the hints name it so. -/
theorem freeSigH_app (tl : List native_String) {apps fails ords : List (native_String × Ty)}
    {fargs : List (native_String × List Ty)} (h : native_String × SmtType) :
    (freeSigH tl apps h fails ords fargs).app = true →
      (freeSigH tl apps h fails ords fargs).name = idOf h.1 ∧ (apps.lookup h.1).isSome = true := by
  unfold freeSigH
  split
  · rename_i As B hl; intro _; exact ⟨rfl, by simp [hl]⟩
  · split
    · intro ha; simp at ha
    · split
      · intro ha; simp at ha
      · split
        · split <;> (intro ha; simp [freeSig] at ha)
        · intro ha; simp [freeSig] at ha

theorem lookup_isSome_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List (α × β)}, (l.lookup x).isSome = true → ∃ p ∈ l, p.1 = x
  | [], h => by simp at h
  | p :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      simp only [beq_iff_eq] at hx
      exact ⟨p, List.mem_cons_self .., hx.symm⟩
    · obtain ⟨q, hq, e⟩ := lookup_isSome_mem h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- **The dispatchers are those of the hints.** -/
theorem apps_of (r : TermSteps) :
    ∀ As B s, findApp (sigsR r) As B = some s → (appIds r).apps.contains s.name = true := by
  intro As B s h
  obtain ⟨hs, hi⟩ := findApp_spec h
  have happ : s.app = true := by
    have := List.find?_some h
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    rw [sigOf_app] at happ; cases happ
  · rcases List.mem_append.mp hs with hs | hs
    swap
    · obtain ⟨g, -, h⟩ := noValSigs_spec hs
      rw [h] at happ; cases happ
    obtain ⟨hd, -, rfl⟩ := List.mem_map.mp hs
    simp only [markSig] at happ ⊢
    obtain ⟨hn, hl⟩ := freeSigH_app _ hd happ
    rw [hn]
    obtain ⟨q, hq, e⟩ := lookup_isSome_mem hl
    simp only [fnApps, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    simp only [appIds, List.contains_iff_mem, List.mem_map]
    exact ⟨q', hq', by rw [← e]⟩

theorem fieldsOfCons_names (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) (i : Nat) :
    ∀ (c : SmtDatatypeCons) (j k : Nat) {x : Id} {T : Ty},
      (fieldsOfCons tl fh s i c j)[k]? = some (x, T) → x = fieldName s i (j + k)
  | .unit, _, _, _, _, h => by simp [fieldsOfCons] at h
  | .cons U c, j, 0, x, T, h => by
    simp only [fieldsOfCons, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | .cons U c, j, k + 1, x, T, h => by
    simp only [fieldsOfCons, List.getElem?_cons_succ] at h
    rw [fieldsOfCons_names tl fh s i c (j + 1) k h]
    congr 1; omega

theorem ctorsOfDt_names (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) :
    ∀ (dt : SmtDatatype) (i k : Nat) {c : Id} {fs : List (Id × Ty)},
      (ctorsOfDt tl fh s dt i)[k]? = some (c, fs) →
        c = ctorName s (i + k) ∧ ∃ cs, fs = fieldsOfCons tl fh s (i + k) cs 0
  | .null, _, _, _, _, h => by simp [ctorsOfDt] at h
  | .sum cs dt, i, 0, c, fs, h => by
    simp only [ctorsOfDt, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, cs, h.2.symm⟩
  | .sum cs dt, i, k + 1, c, fs, h => by
    simp only [ctorsOfDt, List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := ctorsOfDt_names tl fh s dt (i + 1) k h
    rw [show i + 1 + k = i + (k + 1) by omega] at h1 h2
    exact ⟨h1, h2⟩

theorem mem_dataOf {r : TermSteps} {d : Data} (h : d ∈ dataOf r) :
    ∃ p, d = dataOfDecl r.tuples r.fns.fields p := by
  have key : ∀ ts Ts, d ∈ datasOf r.tuples r.fns.fields ts Ts →
      ∃ p, d = dataOfDecl r.tuples r.fns.fields p := fun ts Ts hd => by
    simp only [datasOf, List.mem_map] at hd
    obtain ⟨p, -, rfl⟩ := hd
    exact ⟨p, rfl⟩
  unfold dataOf at h
  simp only [] at h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · exact key _ _ h

theorem ctorName_nm_idOf (s : native_String) (i : Nat) : ctorName (nm (idOf s)) i = ctorName s i := by
  simp only [ctorName, idOf_nm]

theorem fieldName_nm_idOf (s : native_String) (i j : Nat) :
    fieldName (nm (idOf s)) i j = fieldName s i j := by
  simp only [fieldName, ctorName_nm_idOf]

/-- The constructors of the datatypes that the reader builds have the names that it reads. -/
theorem ctors_of {r : TermSteps}
    (htn : ∀ d ∈ dataOf r, r.tuples.contains (nm d.name) = d.tuple) :
    ∀ c d i fs, findCtor (dataOf r) c = some (d, i, fs) → d.tuple = false →
      c = ctorName (nm d.name) i ∧ r.tuples.contains (nm d.name) = false := by
  intro c d i fs h ht
  obtain ⟨hd, hc⟩ := findCtor_spec h
  refine ⟨?_, by rw [htn d hd, ht]⟩
  obtain ⟨p, rfl⟩ := mem_dataOf hd
  have := (ctorsOfDt_names _ _ _ _ 0 i hc).1
  simp only [Nat.zero_add] at this
  rw [this]
  simp only [dataOfDecl, ctorName_nm_idOf]

/-- The fields of the datatypes that the reader builds have the names that it reads. -/
theorem sels_of {r : TermSteps}
    (htn : ∀ d ∈ dataOf r, r.tuples.contains (nm d.name) = d.tuple) :
    ∀ x d i j T, findSel (dataOf r) x = some (d, i, j, T) → d.tuple = false →
      x = fieldName (nm d.name) i j ∧ r.tuples.contains (nm d.name) = false := by
  intro x d i j T h ht
  obtain ⟨hd, c, fs, hc, hf⟩ := findSel_spec h
  refine ⟨?_, by rw [htn d hd, ht]⟩
  obtain ⟨p, rfl⟩ := mem_dataOf hd
  obtain ⟨-, cs, rfl⟩ := ctorsOfDt_names _ _ _ _ 0 i hc
  have := fieldsOfCons_names _ _ _ _ cs 0 j hf
  simp only [Nat.zero_add] at this
  rw [this]
  simp only [dataOfDecl, fieldName_nm_idOf]

/-- The datatypes of the tuples are those that the hints name as such. -/
theorem tuples_of {r : TermSteps}
    (htn : ∀ d ∈ dataOf r, r.tuples.contains (nm d.name) = d.tuple) :
    ∀ Ts s dd, trT (dataOf r) (.TupleType Ts) = .Datatype s dd → r.tuples.contains s = true := by
  intro Ts s dd h
  simp only [trT] at h
  split at h
  · rename_i d hd
    simp only [SmtType.Datatype.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨hdD, hts⟩ := findTuple_spec hd
    rw [htn d hdD]
    cases ht : d.tuple
    · simp [tupSorts, ht] at hts
    · rfl
  · cases h

/-- **The agreements of `ReadsBack` that the reader builds.** The hints of the certificate agree
with its program and the variables of its query, given that the program is as the bridge asks
(`SigOk`, `FoData`), that the function values of the hints are variables of the query, and that the
reader tells the datatypes of tuples by their names (`htn`, which holds where the names of the
datatypes are valid codes of characters). -/
theorem readsBack_of {r : TermSteps}
    (hS : SigOk (dataOf r) (sigsR r)) (hF : FoData (dataOf r))
    (vars : ∀ x T, (appIds r).vars.lookup x = some T →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T ∧
        findSig (sigsR r) x = none)
    (htn : ∀ d ∈ dataOf r, r.tuples.contains (nm d.name) = d.tuple) :
    ReadsBack r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) where
  sig := hS
  fo := hF
  varsUnsigned x T h := (mem_varsOf (mem_of_lookup h)).1
  sigsUnsigned := sigsUnsigned_of r
  ctorsUnsigned := ctorsUnsigned_of r
  selsUnsigned := selsUnsigned_of r
  varNotCall x T h := by
    have hx := (mem_varsOf (mem_of_lookup h)).2
    simp only [appIds, Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map,
      List.mem_filter, not_exists, not_and]
    intro s hs hsn
    exact hx s hs.1 (nm_inj hsn).symm
  calls s hs hp := by
    simp only [appIds, List.contains_iff_mem, List.mem_map, List.mem_filter]
    exact ⟨s, ⟨hs, by simp [hp]⟩, rfl⟩
  apps := apps_of r
  props f s hf hp := by
    obtain ⟨hsS, rfl⟩ := findSig_spec hf
    simp only [appIds, Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map,
      List.mem_filter, not_exists, not_and]
    intro s' hs' hn
    have hs'S : s' ∈ sigsR r := List.mem_append_left _ hs'.1
    have := List.inj_on_of_nodup_map hS.nodup hs'S hsS hn
    subst this
    simp [hp] at hs'
  vars := vars
  tuples := tuples_of htn
  ctors := ctors_of htn
  sels := sels_of htn

end Inox.Bridge
