/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.LamsEncOf
public import Inox.BagInput.PolyFns
public import Inox.BagInput.UnintTypes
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
# The encodings of the closures of lambdas with type parameters

A lambda with type parameters `xs` gets one entry of a certificate, at the substitution `[]`, where
the type parameters stay. Its closures resolve `xs` at their type bindings, so that the encoding of
a closure is that of the entry under the substitution of kinds of the closure's types for `xs`
(`instSub C xs (lamArgs σ xs)`). `Encodes.subst` gives it where the signature of the coverage keeps
its kinds under that substitution (`sigFixed`, `lamSub_fits`), and `kindOf_lam` makes the kinds of
the entry's types those of the closure's.

What the encodings of values ask of the types of the body of the closure, in the input and in the
encoded program, at the substitution of the closure, is `LamsSubst`: the type of the body at a
substitution is that of the entry, substituted, and the encoded body has the encoding of that type
under some instances. `lamsPolyEnc` gives `LamEnc` with `QLt` for the closures of the entries of
the certificate, with that hypothesis.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## The substitution of the type parameters of a lambda -/

/-- The types that the substitution `σ` gives the type parameters `xs`. -/
def lamArgs (σ : List Param) (xs : List Id) : List Ty := xs.map fun a => subst_type σ (.TypeParameter a)

theorem ctx_type_zip_self (f : Id → Ty) (a : Id) :
    ∀ xs : List Id, xs.contains a = true → ctx_type (zip_params xs (xs.map f)) a = some (f a)
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.map_cons, zip_params, ctx_type]
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, ↓reduceDIte]
      exact ctx_type_zip_self f a xs (by simpa [hax] using h)

mutual
/-- Where the type parameters of a type are among `xs`, substituting `lamArgs σ xs` for `xs` is
substituting `σ`. -/
theorem subst_lamArgs (σ : List Param) (xs : List Id) : ∀ t : Ty, tpsIn xs t = true →
    subst_type (zip_params xs (lamArgs σ xs)) t = subst_type σ t
  | .TypeParameter a, h => by
    simp only [tpsIn] at h
    simp only [subst_type, lamArgs, ctx_type_zip_self _ a xs h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, subst_lamArgs_all σ xs ts h]
  | .ADTType _ ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, subst_lamArgs_all σ xs ts h]
  | .SetType t, h => by simp only [tpsIn] at h; simp only [subst_type, subst_lamArgs σ xs t h]
  | .BagType t, h => by simp only [tpsIn] at h; simp only [subst_type, subst_lamArgs σ xs t h]
  | .RefinementType _ t _, h => by simp only [tpsIn] at h; simp only [subst_type, subst_lamArgs σ xs t h]
  | .MapType k v, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, subst_lamArgs σ xs k h.1, subst_lamArgs σ xs v h.2]
  | .FunctionType ts t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, subst_lamArgs_all σ xs ts h.1, subst_lamArgs σ xs t h.2]
  | .PiType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, subst_lamArgs_params σ xs ps h.1, subst_lamArgs σ xs t h.2]
  | .SigmaType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, subst_lamArgs_params σ xs ps h.1, subst_lamArgs σ xs t h.2]
theorem subst_lamArgs_all (σ : List Param) (xs : List Id) : ∀ ts : List Ty, tpsInL xs ts = true →
    subst_types (zip_params xs (lamArgs σ xs)) ts = subst_types σ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpsInL, Bool.and_eq_true] at h
    simp only [subst_types, subst_lamArgs σ xs t h.1, subst_lamArgs_all σ xs ts h.2]
theorem subst_lamArgs_params (σ : List Param) (xs : List Id) : ∀ ps : List Param, tpsInP xs ps = true →
    subst_params (zip_params xs (lamArgs σ xs)) ps = subst_params σ ps
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tpsInP, Bool.and_eq_true] at h
    simp only [subst_params, subst_lamArgs σ xs t h.1, subst_lamArgs_params σ xs ps h.2]
end

theorem tpsInL_types (xs : List Id) : ∀ ps : List Param, tpsInL xs (param_types ps) = tpsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [param_types, tpsInL, tpsInP, tpsInL_types xs ps]

theorem mentionsInL_types (xs : List Id) : ∀ ps : List Param, mentionsInL xs (param_types ps) = mentionsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [param_types, mentionsInL, mentionsInP, mentionsInL_types xs ps]

theorem bagsAtL_types {C : Coverage} (xs : List Id) : ∀ ps : List Param, BagsAtP C xs ps → BagsAtL C xs (param_types ps)
  | [], _ => trivial
  | .Param _ _ :: ps, h => ⟨h.1, bagsAtL_types xs ps h.2⟩

theorem subst_types_params (s : List Param) : ∀ ps : List Param, subst_types s (param_types ps) = subst_params s ps
  | [] => rfl
  | .Param _ _ :: ps => by simp only [param_types, subst_types, subst_params, subst_types_params s ps]

/-! ## Kinds -/

section
variable {C : Coverage}

/-- **The kinds of the types of a closure**: those of the types of its entry, under the substitution
of kinds that its type bindings make. -/
theorem kindOf_lam (hel : elemsOk C.plain = true) (σ : List Param) {xs : List Id} {t : Ty}
    (hB : BagsAt C xs t) (ht : tpsIn xs t = true) :
    kindOf (K_of C) (subst_type σ t) = (instSub C xs (lamArgs σ xs)).kind (kindOf (K_of C) t) := by
  rw [← subst_lamArgs σ xs t ht, kindOf_subst hel xs _ t hB]

theorem kindsOf_lam (hel : elemsOk C.plain = true) (σ : List Param) {xs : List Id} {ts : List Ty}
    (hB : BagsAtL C xs ts) (ht : tpsInL xs ts = true) :
    kindsOf (K_of C) (subst_types σ ts) = (kindsOf (K_of C) ts).map (instSub C xs (lamArgs σ xs)).kind := by
  rw [← subst_lamArgs_all σ xs ts ht, kindsOf_subst hel xs _ ts hB]

/-! ## The signature keeps the kinds -/

/-- Whether the kinds of the entry of `l` for `f` at the elements `is` don't mention `xs`. -/
def fixedAt (C : Coverage) (xs : List Id) (l : List (Id × List Nat × List Kind × Kind)) (f : Id) (is : List Nat) :
    Bool := match entryAt l f is with
  | some (ks, k) => fixedKs C xs ks && fixedK C xs k
  | none => false

/-- The signature of the coverage in which the lambdas with the type parameters `xs` are encoded: that of its
functions and uninterpreted functions whose kinds don't mention `xs`, and where it compares functions, the
kinds of the parameters of lambdas don't mention `xs`, so that the kinds of the closures that are compared are
those of the lambdas, or the parameters are of `lamArgsOk`. -/
def polySig (C : Coverage) (xs : List Id) : CSig :=
  { C.sig with
    funs := C.sig.funs.filter fun e => fixedAt C xs C.sig.funs e.1 e.2.1
    unint := C.sig.unint.filter fun e => fixedAt C xs C.sig.unint e.1 e.2.1
    funsAt := C.sig.funsAt.filter fun e => fixedKs C xs e.2.2.1 && fixedK C xs e.2.2.2
    lam := if C.sig.cmpArgs.isEmpty then none
      else some (closedElems C, fun ts ks => fixedKs C xs ks || lamArgsOk C xs ts ks) }

theorem entryAt_filter {β : Type} (P : Id → List Nat → Bool) (f : Id) (is : List Nat) :
    ∀ {l : List (Id × List Nat × β)} {x : β}, entryAt (l.filter fun e => P e.1 e.2.1) f is = some x →
      entryAt l f is = some x ∧ P f is = true := by
  intro l
  induction l with
  | nil => intro x h; simp [entryAt] at h
  | cons e l ih =>
    intro x h
    by_cases he : (e.1 == f && e.2.1 == is) = true
    · have he' := he
      simp only [Bool.and_eq_true, beq_iff_eq] at he'
      by_cases hp : P e.1 e.2.1 = true
      · rw [List.filter_cons_of_pos (p := fun e : Id × List Nat × β => P e.1 e.2.1) hp] at h
        simp only [entryAt, List.find?_cons_of_pos (p := fun e : Id × List Nat × β => e.1 == f && e.2.1 == is) he] at h ⊢
        exact ⟨h, he'.1 ▸ he'.2 ▸ hp⟩
      · rw [List.filter_cons_of_neg (p := fun e : Id × List Nat × β => P e.1 e.2.1) hp] at h
        have := (ih h).2
        exact absurd (he'.1 ▸ he'.2 ▸ this) hp
    · have : entryAt (e :: l) f is = entryAt l f is := by
        simp only [entryAt, List.find?_cons_of_neg (p := fun e : Id × List Nat × β => e.1 == f && e.2.1 == is) he]
      rw [this]
      by_cases hp : P e.1 e.2.1 = true
      · rw [List.filter_cons_of_pos (p := fun e : Id × List Nat × β => P e.1 e.2.1) hp] at h
        simp only [entryAt, List.find?_cons_of_neg (p := fun e : Id × List Nat × β => e.1 == f && e.2.1 == is) he] at h
        exact ih h
      · rw [List.filter_cons_of_neg (p := fun e : Id × List Nat × β => P e.1 e.2.1) hp] at h; exact ih h

/-- The entries that `polySig` keeps are of the coverage, at kinds that don't mention `xs`. -/
theorem fixedAt_entry {xs : List Id} {l : List (Id × List Nat × List Kind × Kind)} {f : Id} {is : List Nat}
    {ks : List Kind} {k : Kind}
    (h : entryAt (l.filter fun e => fixedAt C xs l e.1 e.2.1) f is = some (ks, k)) :
    entryAt l f is = some (ks, k) ∧ fixedKs C xs ks = true ∧ fixedK C xs k = true := by
  obtain ⟨h1, h2⟩ := entryAt_filter (fixedAt C xs l) f is h
  simp only [fixedAt, h1, Bool.and_eq_true] at h2
  exact ⟨h1, h2⟩

/-- `sigOf C` keeps the encodings of `polySig`. -/
theorem polySig_grows (hfa : AtsOk C) (xs : List Id) : (polySig C xs).sig.Grows (sigOf C) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
    { bag := (sigOf_extends hfa).bag, quant := (sigOf_extends hfa).quant, quantQ := (sigOf_extends hfa).quantQ
      funsAt := fun f tps x h => by
        have hm := (List.mem_filter.1 (entryOf_mem (show entryOf (polySig C xs).funsAt f tps = some x from h))).1
        obtain ⟨h0, hp, -⟩ := hfa f tps x.1 x.2 hm
        show ((C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps)).or (polyAt C f tps) = _
        rw [h0, Option.none_or]
        cases hna : C.sig.sig.funsAt f tps with
        | none => exact hp
        | some y => rw [Option.some_or, ← (hfa f tps y.1 y.2 (entryOf_mem hna)).2.1]; exact hp
      totalAt := fun f tps h => by
        have h : (polySig C xs).sig.totalAt f tps = true := h
        exact (sigOf_extends hfa).totalAt f tps h
      funs := fun f is x h => (sigOf_extends hfa).funs f is x (fixedAt_entry (C := C) (xs := xs) h).1
      flat := (sigOf_extends hfa).flat, total := (sigOf_extends hfa).total, fo := (sigOf_extends hfa).fo
      unint := fun f is x h => (sigOf_extends hfa).unint f is x (fixedAt_entry (C := C) (xs := xs) h).1
      lam := fun _ _ _ _ => trivial, tys := fun _ _ => trivial
      keys := fun _ _ _ h => keyTy_sigOf_of h
      keyBack := fun _ N T0 hO _ => (polySig C xs).keysK.at hO N T0, erased := fun _ h => by cases h }⟩

/-- Whether `polySig` keeps its kinds where kinds stand for the type parameters `xs`, and the elements without
type parameters: the kinds of its constructors and type parameters of sorts don't mention `xs`, and neither do
the elements without type parameters and their kinds. -/
def sigFixed (C : Coverage) (xs : List Id) : Bool :=
  (C.sig.ctors.all fun e => e.2.2.all fun p => fixedK C xs p.2) &&
    (C.sig.pctors.all fun e => e.2.2.all fun p => fixedK C xs p.2) &&
    fixedK C xs C.sig.paramKind &&
    (closedElems C).all fun p => fixedK C xs (.elem p.1) &&
      match C.sig.elems[p.1]? with
        | some e => fixedK C xs e.1
        | none => true

theorem instBag_fixed {xs : List Id} (us : List Ty) {i : Nat} (h : fixedK C xs (.elem i) = true) :
    instBag C xs us i = i := by
  have := fixedK_kind xs us (.elem i) h
  simp only [KSub.kind_elem, instSub, Kind.elem.injEq] at this
  exact this

theorem lookup_mem_of_eq' {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β} :
    ∀ {l : List (α × β)}, l.lookup x = some y → (x, y) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    by_cases hxa : x = a
    · subst hxa; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have hb : (x == a) = false := by simpa using hxa
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_eq' h)

/-- **The substitution of a lambda fits the signature of the coverage** at the elements without type
parameters, where the signature keeps the kinds. -/
theorem lamSub_fits {xs : List Id} (hfx : sigFixed C xs = true) (us : List Ty) :
    (instSub C xs us).Fits C.names (polySig C xs).sig (TeOf (closedElems C)) (TeOf (closedElems C)) := by
  simp only [sigFixed, Bool.and_eq_true, List.all_eq_true] at hfx
  obtain ⟨⟨⟨hct, hpc⟩, hpk⟩, hcl⟩ := hfx
  have hb : ∀ i T, TeOf (closedElems C) i T → instBag C xs us i = i := fun i T h =>
    instBag_fixed us (hcl (i, T) h).1
  have his : ∀ {is tps}, ElemTys (TeOf (closedElems C)) is tps → is.map (instBag C xs us) = is := by
    intro is tps hE
    conv => rhs; rw [← List.map_id is]
    exact List.map_congr_left fun i hi => let ⟨T, hT⟩ := elemTys_mem hE i hi; hb i T hT
  have hks : ∀ ks k, fixedKs C xs ks = true → fixedK C xs k = true →
      ks.map (instSub C xs us).kind = ks ∧ (instSub C xs us).kind k = k := fun ks k h1 h2 =>
    ⟨by rw [← KSub.kinds_eq]; exact fixedKs_kind xs us ks h1, fixedK_kind xs us k h2⟩
  have hteL : ∀ i T, TeOf (closedElems C) i T → TeOf (closedElems C) ((instSub C xs us).bag i) T := by
    intro i T h
    show TeOf (closedElems C) (instBag C xs us i) T
    rw [hb i T h]; exact h
  have hbagL : ∀ i T k, TeOf (closedElems C) i T → BagKind (polySig C xs).sig i k →
      BagKind (polySig C xs).sig ((instSub C xs us).bag i) ((instSub C xs us).kind k) := by
    intro i T k h hk
    show BagKind (polySig C xs).sig (instBag C xs us i) _
    rw [hb i T h]
    rcases hk with ⟨rfl | rfl, hf⟩
    · refine ⟨.inl ?_, hf⟩
      simp only [KSub.kind_elem, instSub, hb i T h]
    · refine ⟨.inr ?_, hf⟩
      show (instSub C xs us).kind (match C.sig.elems[i]? with | some e => e.1 | none => .elem i) =
        (match C.sig.elems[i]? with | some e => e.1 | none => .elem i)
      cases he : C.sig.elems[i]? with
      | some e =>
        have hk := (hcl (i, T) h).2
        simp only [he] at hk
        exact fixedK_kind xs us _ hk
      | none => simp only [KSub.kind_elem, instSub, hb i T h]
  refine ⟨instSub_closed xs us, hteL, hbagL, ?funs, ?total, ?unint, ?funsAt, ?ctors,
    ?pctors, fixedK_kind xs us _ hpk, fun _ _ h => h, (fun _ h => nomatch h),
    (polySig C xs).keysK.subst_fo hteL hbagL (fixedK_kind xs us _ hpk)⟩
  case funs =>
    intro f is tps ks k hE h
    rw [show (instSub C xs us).bag = instBag C xs us from rfl, his hE]
    have hm := (fixedAt_entry (C := C) (xs := xs) h).2
    obtain ⟨e1, e2⟩ := hks ks k hm.1 hm.2
    rw [e1, e2]; exact h
  case total =>
    intro f is tps hE h
    rw [show (instSub C xs us).bag = instBag C xs us from rfl, his hE]; exact h
  case unint =>
    intro f is tps ks k hE h
    rw [show (instSub C xs us).bag = instBag C xs us from rfl, his hE]
    have hm := (fixedAt_entry (C := C) (xs := xs) h).2
    obtain ⟨e1, e2⟩ := hks ks k hm.1 hm.2
    rw [e1, e2]; exact h
  case funsAt =>
    intro f tps ks k h
    have hm := (List.mem_filter.1 (entryOf_mem (show entryOf (polySig C xs).funsAt f tps = some (ks, k) from h))).2
    simp only [Bool.and_eq_true] at hm
    obtain ⟨e1, e2⟩ := hks ks k hm.1 hm.2
    rw [e1, e2]; exact h
  case ctors =>
    intro c s fs h p hp
    exact fixedK_kind xs us _ (hct _ (lookup_mem_of_eq' h) p hp)
  case pctors =>
    intro c s fs h p hp
    exact fixedK_kind xs us _ (hpc _ (lookup_mem_of_eq' h) p hp)

/-! ## Lambdas whose kinds mention the type parameters

The parameters of such a lambda have, at a closure, the types that its type bindings make of theirs. The
encoding of the closure is at the types of elements of the coverage and at pins: each type parameter `x` of `xs`
is of the element past the coverage of the type it is bound to (`passCode`), which exists for every type, bags
included, and no quantifier ranges over. `TysAt` then gives the erasure of the types of the parameters at every
type binding that the encodings of the closure's body are evaluated at, and `fitBase` gives `ArgTy` of these from
their kinds. The encoding is in `polySigE`, `polySig` with the elements, the elements that quantifiers range over
and the types of the elements of `sigOf`, in which `ArgTy` of `sigOf` holds. -/

/-- The pins of the type parameters `xs` at the type bindings `tys`. -/
def lamPin (C : Coverage) (xs : List Id) (O : Oracle) (tys : List TypeBinding) (i : Nat) (T : Ty) : Prop :=
  ∃ x ∈ xs, T = .TypeParameter x ∧ i = passCode C (erase (O.resolve tys (.TypeParameter x)))

/-- The types of the elements of the encoding of a closure of a lambda with the type parameters `xs`. -/
def lamTe (C : Coverage) (xs : List Id) (O : Oracle) (tys : List TypeBinding) (i : Nat) (T : Ty) : Prop :=
  TeOf (closedElems C) i T ∨ lamPin C xs O tys i T

/-- `polySig` with the elements of `sigOf`. -/
@[reducible] noncomputable def polySigE (C : Coverage) (xs : List Id) : Sig :=
  (polySig C xs).sig.withElems (sigOf C).elemKind (polySig C xs).sig.funsAt (polySig C xs).sig.totalAt (sigOf C).quant
    (fe := (sigOf C).foElem) (et := (sigOf C).elemTys) (ky := (sigOf C).keyTy)

theorem polySigE_ext (hfa : AtsOk C) (xs : List Id) :
    (polySig C xs).sig.Extends (sigOf C).elemKind (polySig C xs).sig.funsAt (polySig C xs).sig.totalAt (sigOf C).quant
      (fe := (sigOf C).foElem) (et := (sigOf C).elemTys) (ky := (sigOf C).keyTy) :=
  { bag := (sigOf_extends hfa).bag, quant := (sigOf_extends hfa).quant, quantQ := (sigOf_extends hfa).quantQ
    funsAt := fun _ _ _ h => h, totalAt := fun _ _ h => h, fo := (sigOf_extends hfa).fo, tys := fun _ _ => trivial
    keys := fun _ _ _ h => keyTy_sigOf_of h
    keyBack := fun _ N T0 hO _ => (polySig C xs).keysK.at hO N T0 }

/-- `sigOf C` keeps the encodings of `polySigE`. -/
theorem polySigE_grows (hfa : AtsOk C) (xs : List Id) : (polySigE C xs).Grows (sigOf C) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
    { bag := fun _ _ h => h, quant := fun _ _ => rfl, quantQ := fun _ h => h
      funsAt := fun f tps x h => by
        have hm := (List.mem_filter.1 (entryOf_mem (show entryOf (polySig C xs).funsAt f tps = some x from h))).1
        obtain ⟨h0, hp, -⟩ := hfa f tps x.1 x.2 hm
        show ((C.sig.sig.funs f []).or (C.sig.sig.funsAt f tps)).or (polyAt C f tps) = _
        rw [h0, Option.none_or]
        cases hna : C.sig.sig.funsAt f tps with
        | none => exact hp
        | some y => rw [Option.some_or, ← (hfa f tps y.1 y.2 (entryOf_mem hna)).2.1]; exact hp
      totalAt := fun f tps h => by
        have h : (polySig C xs).sig.totalAt f tps = true := h
        exact (sigOf_extends hfa).totalAt f tps h
      funs := fun f is x h => (sigOf_extends hfa).funs f is x (fixedAt_entry (C := C) (xs := xs) h).1
      flat := (sigOf_extends hfa).flat, total := (sigOf_extends hfa).total, fo := fun _ h => h
      unint := fun f is x h => (sigOf_extends hfa).unint f is x (fixedAt_entry (C := C) (xs := xs) h).1
      lam := fun _ _ _ _ => trivial, tys := fun _ h => h, erased := fun _ h => by cases h }⟩

/-- **The substitution of a lambda fits `polySigE`** at the elements without type parameters, where the
signature keeps the kinds, into any types of elements with those. -/
theorem lamSub_fitsE (hel : elemsOk C.plain = true) {xs : List Id} (hfx : sigFixed C xs = true)
    (us : List Ty) {Te' : Nat → Ty → Prop} (hte : ∀ i T, TeOf (closedElems C) i T → Te' i T) :
    (instSub C xs us).Fits C.names (polySigE C xs) (TeOf (closedElems C)) Te' := by
  have h := lamSub_fits hfx us
  have h1 : ∀ j, j < top C → (sigOf C).elemKind j = (polySig C xs).sig.elemKind j := fun j hj => ite_eq_left hj
  have h2 : ∀ j, j < top C → (sigOf C).foElem j = (polySig C xs).sig.foElem j := fun j hj => ite_eq_left hj
  have hto : ∀ j k, j < top C → BagKind (polySigE C xs) j k → BagKind (polySig C xs).sig j k := fun j k hj hk =>
    ⟨hk.1.imp id fun e => e.trans (h1 j hj), (h2 j hj).symm.trans hk.2⟩
  have hfro : ∀ j k, j < top C → BagKind (polySig C xs).sig j k → BagKind (polySigE C xs) j k := fun j k hj hk =>
    ⟨hk.1.imp id fun e => e.trans (h1 j hj).symm, (h2 j hj).trans hk.2⟩
  have hbagE : ∀ i T k, TeOf (closedElems C) i T → BagKind (polySigE C xs) i k →
      BagKind (polySigE C xs) ((instSub C xs us).bag i) ((instSub C xs us).kind k) := by
    intro i T k hT hk
    have hlt : i < top C := (elems_plain hel _ (List.mem_of_mem_filter hT)).1
    have hlt' : (instSub C xs us).bag i < top C := (elems_plain hel _ (List.mem_of_mem_filter (h.te i T hT))).1
    exact hfro _ _ hlt' (h.bag i T k hT (hto _ _ hlt hk))
  have hfix : ∀ i T, TeOf (closedElems C) i T → (instSub C xs us).bag i = i := by
    simp only [sigFixed, Bool.and_eq_true, List.all_eq_true] at hfx
    exact fun i T hT => instBag_fixed us (hfx.2 (i, T) hT).1
  have hfeE : ∀ i T, TeOf (closedElems C) i T → keyElem C i = true →
      keyElem C ((instSub C xs us).bag i) = true ∧ (polySigE C xs).foElem i = true := by
    intro i T hT hk
    have hlt : i < top C := (elems_plain hel _ (List.mem_of_mem_filter hT)).1
    rw [hfix i T hT]
    refine ⟨hk, ?_⟩
    simp only [keyElem, hlt, ↓reduceIte] at hk
    show (sigOf C).foElem i = true
    rw [sigOf_foElem_lt hlt]; exact hk
  refine ⟨h.closed, fun i T hT => hte _ _ (h.te i T hT), hbagE, h.funs, h.total, h.unint,
    h.funsAt, h.ctors, h.pctors, h.paramKind, h.mergeTys, (fun _ h => nomatch h),
    KeysK.subst (S := polySigE C xs) (ar := C.sig.arity) (fe := keyElem C) (fun _ _ _ => Iff.rfl)
      (fun i T hT => hte _ _ (h.te i T hT)) hbagE hfeE h.paramKind⟩

/-- `ArgTyAt` at more types of elements. -/
theorem argTyAt_te {S : Sig} {N : Names} {Te Te' : Nat → Ty → Prop} (hte : ∀ i T, Te i T → Te' i T) {t : Ty}
    {k : Kind} (h : ArgTyAt S N Te t k) : ArgTyAt S N Te' t k :=
  fun O hO T0 he hE hK tys tys' hT => h O hO T0 he hE hK tys tys'
    ⟨fun i T h => hT.1 i T (hte i T h), fun i T h => hT.2.1 i T (hte i T h), hT.2.2.1,
      fun i T h hq => hT.2.2.2 i T (hte i T h) hq⟩

theorem erase_all_lamArgs {σ σ' : List Param} : ∀ xs : List Id,
    (∀ a ∈ xs, erase (subst_type σ (.TypeParameter a)) = erase (subst_type σ' (.TypeParameter a))) →
    erase_all (lamArgs σ xs) = erase_all (lamArgs σ' xs)
  | [], _ => rfl
  | a :: xs, h => by
    show erase_all (subst_type σ (.TypeParameter a) :: lamArgs σ xs) =
      erase_all (subst_type σ' (.TypeParameter a) :: lamArgs σ' xs)
    simp only [erase_all, h a List.mem_cons_self,
      erase_all_lamArgs xs fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The types of a closure's substitution have the type arguments of their sorts. -/
theorem paramTyOk_env {R0 : InputRead} (har : sortArityCheck C R0 = true) {O : Oracle} {tys : List TypeBinding}
    (hd : declared_params R0.sorts (env_subst O tys) = true) :
    ∀ x u, ctx_type (env_subst O tys) x = some u → paramTyOk C.sig u = true := fun x u h =>
  paramTyOk_declared har u (Inox.TypeOfSubst.declared_ctx_type hd x u h)

/-- `keyOkK` of types, substituted by a declared environment. -/
theorem keyOkKs_env {R0 : InputRead} (har : sortArityCheck C R0 = true) {O : Oracle} {tys : List TypeBinding}
    (hd : declared_params R0.sorts (env_subst O tys) = true) {ts : List Ty}
    (h : keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ts = true) :
    keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (subst_types (env_subst O tys) ts) = true := by
  refine keyOkKs_subst _ (fun a _ => ?_) h
  simp only [subst_type]
  split
  · rename_i u hu; exact keyOk_declared har u (Inox.TypeOfSubst.declared_ctx_type hd a u hu)
  · simp [keyOkK]

/-- The kinds of the arguments that `fitBase` asks of the functions that the input compares. -/
theorem fitBase_cmp {R0 : InputRead} (h : fitBase C R0 = true) : ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true := by
  simp only [fitBase, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hcmp⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact fun ks hk => List.all_eq_true.1 hcmp ks hk

/-- At the types of elements of a closure, its parameters erase to the types that its type bindings make of
theirs, at every type binding that relates. -/
theorem erase_lamTe {O O' : Oracle} (hO : O.Sound) (hO' : O'.Sound) {xs : List Id} {tys tys0 tys0' : List TypeBinding}
    (hnb : ∀ x, noBag C.names (O.resolve tys (.TypeParameter x)) = true) {ts : List Ty} (htp : tpsInL xs ts = true)
    (hT : TysAt O' C.names (fun _ => false) (lamTe C xs O tys) (elemsAt C) tys0 tys0') :
    erase (O'.resolve tys0 (.TupleType ts)) = erase (.TupleType (subst_types (env_subst O tys) ts)) := by
  have ht : tpsIn xs (.TupleType ts) = true := by simp only [tpsIn]; exact htp
  have hargs : erase_all (lamArgs (env_subst O' tys0) xs) = erase_all (lamArgs (env_subst O tys) xs) :=
    erase_all_lamArgs xs fun a ha => by
      rw [erase_subst_resolve hO' tys0, erase_subst_resolve hO tys, hT.1 _ _ (.inr ⟨a, ha, rfl, rfl⟩),
        elemsAt_passCode (noBag_erase _ _ (hnb a)) (erase_erase _)]
  rw [← erase_subst_resolve hO' tys0 (.TupleType ts)]
  show erase (subst_type (env_subst O' tys0) (.TupleType ts)) = erase (subst_type (env_subst O tys) (.TupleType ts))
  rw [← subst_lamArgs _ xs _ ht, ← subst_lamArgs (env_subst O tys) xs _ ht, ← erase_substTy_zip,
    ← erase_substTy_zip, hargs]

/-- The types of elements of a closure relate at its own type bindings. -/
theorem tysAt_lamTe {O : Oracle} (hO : O.Sound) {xs : List Id} {tys : List TypeBinding}
    (hT : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) tys (encTBs C.names tys)) :
    TysAt O C.names (sigOf C).quant (lamTe C xs O tys) (elemsAt C) tys (encTBs C.names tys) :=
  TysAt.of hO
    (fun i T h => h.elim (hT.1 i T) fun ⟨a, _, hTa, hi⟩ => by
      subst hTa hi; exact (elemsAt_passCode (noBag_erase _ _ (hT.2.2.1.2 O hO a)) (erase_erase _)).symm)
    (fun i T h hq => h.elim (fun h => hT.2.2.2 i T h hq) fun ⟨a, _, _, hi⟩ => by
      subst hi
      have hq : quantOf C (passCode C _) = true := hq
      rw [quantOf_passCode] at hq; cases hq)
    hT.2.2.1

/-- **The lambdas of `polySig` keep under the substitution of a closure**, into the types of elements of the
closure: those whose kinds don't mention `xs` keep their kinds, and the parameters of the others, of
`lamArgsOk`, are of `ArgTy` at the closure's types where their kinds are compared. -/
theorem lamSub_fitsCmpE (hel : elemsOk C.plain = true) (hcmp : ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true)
    {R0 : InputRead} (har : sortArityCheck C R0 = true) {O : Oracle} (hO : O.Sound) {xs : List Id}
    {tys : List TypeBinding} (hd : declared_params R0.sorts (env_subst O tys) = true)
    (hnb : ∀ x, noBag C.names (O.resolve tys (.TypeParameter x)) = true) :
    (instSub C xs (lamArgs (env_subst O tys) xs)).FitsCmp C.names (polySigE C xs) (TeOf (closedElems C))
      (lamTe C xs O tys) := by
  intro ks ts hl hA
  by_cases h0 : C.sig.cmpArgs.isEmpty = true
  · refine ⟨fun L p h => by simp [polySig, h0] at h, fun hc => ?_⟩
    simp [CSig.sig, polySig, List.isEmpty_iff.1 h0] at hc
  · have hp0 : (fixedKs C xs ks || lamArgsOk C xs ts ks) = true :=
      hl (closedElems C) (fun ts ks => fixedKs C xs ks || lamArgsOk C xs ts ks) (by simp [polySig, h0]) rfl
    have hlam : ∀ L p, (polySig C xs).lam = some (L, p) →
        L = closedElems C ∧ p = fun ts ks => fixedKs C xs ks || lamArgsOk C xs ts ks := by
      intro L p h
      have h' : (if C.sig.cmpArgs.isEmpty = true then none
          else some (closedElems C, fun ts ks => fixedKs C xs ks || lamArgsOk C xs ts ks)) = some (L, p) := h
      rw [ite_eq_right h0] at h'
      cases h'
      exact ⟨rfl, rfl⟩
    have hp := hp0
    simp only [Bool.or_eq_true] at hp
    rcases hp with hf | hla
    · have e : ks.map (instSub C xs (lamArgs (env_subst O tys) xs)).kind = ks := by
        rw [← KSub.kinds_eq]; exact fixedKs_kind xs _ ks hf
      rw [e]
      refine ⟨fun L p h _ => ?_, fun hc => argTyAt_te (fun i T h => .inl h) (hA hc)⟩
      obtain ⟨-, rfl⟩ := hlam L p h
      exact hp0
    · simp only [lamArgsOk, Bool.and_eq_true, Bool.not_eq_true'] at hla
      obtain ⟨⟨⟨⟨⟨hne, htp⟩, hbg⟩, hpt⟩, hkt⟩, hk⟩ := hla
      have hxs : ∃ x, x ∈ xs := by
        cases xs with
        | nil => simp at hne
        | cons x _ => exact ⟨x, List.mem_cons_self⟩
      obtain ⟨x0, hx0⟩ := hxs
      have ek : kindsOf (K_of C) ts = ks := by
        split at hk
        · next l hl => rw [pkinds_kind C ts l hl, kindsEq_eq hk]
        · cases hk
      refine ⟨fun L p h he => ?_, fun hc O' hO' T0 _ hE _ tys0 tys0' hT0 => ?_⟩
      · obtain ⟨rfl, -⟩ := hlam L p h
        have hm : lamTe C xs O tys (passCode C (erase (O.resolve tys (.TypeParameter x0)))) (.TypeParameter x0) :=
          .inr ⟨x0, hx0, rfl, rfl⟩
        have hm' := congrFun (congrFun he (passCode C (erase (O.resolve tys (.TypeParameter x0))))) (.TypeParameter x0)
        have hm2 : (passCode C (erase (O.resolve tys (.TypeParameter x0))), Ty.TypeParameter x0) ∈ closedElems C :=
          cast hm' hm
        have hc := (List.mem_filter.1 hm2).2
        simp [closedTy] at hc
      · have hE : T0 = elemsAt C := hE
        subst hE
        have hB := bagsInL_sound hel xs ts hbg
        have hkm : ks.map (instSub C xs (lamArgs (env_subst O tys) xs)).kind =
            kindsOf (K_of C) (subst_types (env_subst O tys) ts) := by
          rw [kindsOf_lam hel (env_subst O tys) hB htp, ek]
        rw [hkm] at hc ⊢
        have hA' := argTyAt_of_kinds hel hcmp (paramTysOk_subst (paramTyOk_env har hd) ts hpt)
          (keyOkKs_env har hd (keyOksC_sound hkt)) hc O' hO'
          (elemsAt C) (elemsAt_erase hel) rfl (KeysK.at keysK_sigOf hO' C.names (elemsAt C)) [] [] (tysAt_nil (C := C) (Q := fun _ => false) hO' C.names
            (fun _ h => by cases h))
        rw [Inox.Bridge.resolve_empty hO'] at hA'
        rw [erase_lamTe hO hO' hnb htp hT0]
        exact argTy_sig (S := sigOf C) (S' := polySigE C xs) (fun _ _ h => h) (fun _ h => h) rfl (fun _ h => h)
          (fun _ h => h) (fun h hPc hw => ⟨h, hPc, hw⟩) (fun _ _ h => h) hA'
end

/-! ## Contexts -/

theorem ctx_type_entryCtxS (s : List Param) (x : Id) :
    ∀ ctx : List Param, ctx_type (entryCtxS s ctx) x = (ctx_type ctx x).map (fun t => erase (subst_type s t))
  | [] => rfl
  | .Param y t :: ctx => by
    simp only [entryCtxS, param_ids, subst_params, erase_all, zip_params, ctx_type] at *
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceDIte]; exact ctx_type_entryCtxS s x ctx

theorem tpsIn_of_ctx {xs : List Id} {x : Id} {t : Ty} :
    ∀ {ctx : List Param}, tpsInP xs ctx = true → ctx_type ctx x = some t → tpsIn xs t = true
  | [], _, h => by simp [ctx_type] at h
  | .Param y u :: ctx, hp, h => by
    simp only [tpsInP, Bool.and_eq_true] at hp
    simp only [ctx_type] at h
    split at h
    · cases h; exact hp.1
    · exact tpsIn_of_ctx hp.2 h

theorem bagsAt_of_ctx {C : Coverage} {xs : List Id} {x : Id} {t : Ty} :
    ∀ {ctx : List Param}, BagsAtP C xs ctx → ctx_type ctx x = some t → BagsAt C xs t
  | [], _, h => by simp [ctx_type] at h
  | .Param y u :: ctx, hp, h => by
    simp only [ctx_type] at h
    split at h
    · cases h; exact hp.1
    · exact bagsAt_of_ctx hp.2 h

theorem mem_lambda_single {ps : List Param} {b : Expr} {ctx : List Param} :
    mem_lambda ps b ctx [LambdaEntry.LambdaEntry ps b ctx] = true := by
  simp [mem_lambda]

theorem mem_lambda_single_eq {ps : List Param} {b : Expr} {ctx ctx' : List Param}
    (h : mem_lambda ps b ctx' [LambdaEntry.LambdaEntry ps b ctx] = true) : ctx' = ctx := by
  simpa [mem_lambda] using h

/-! ## The check -/

section
variable {C : Coverage}

/-- The check of an entry `(ps, b, ctx)` of the lambdas with the type parameters `xs` against an
entry `c` of a certificate at the substitution `[]`: `lamCheckC` of the entry in `polySig` and
`lamTypedCheck`, the signature keeps its kinds (`sigFixed`), the types of the parameters, of the context and of the
body have type parameters among `xs` and bags whose elements are of the coverage where they mention
`xs` (`bagsIn`), and the lambda has no quantifiers. Where the signature compares functions (`cmpArgs`),
the types of the parameters don't mention `xs`, so that the closures that are compared are of the types of
the entry, or they have the type arguments of their sorts, so that `fitBase` gives the closures' types `ArgTy`
from their kinds. -/
def lamPolyCheck (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead)
    (Gi Ge : List Inst) (Le : List LambdaEntry) (ps : List Param) (b : Expr) (ctx : List Param)
    (xs : List Id) (c : LamCert) : Bool :=
  c.sub.isEmpty && lamCheckC C (polySig C xs) (closedElems C) g R0.program Gi Le ps b ctx c &&
    lamTypedCheck C.names R0.program Gi Re.program Ge [(.LambdaEntry ps b ctx, c)] &&
    sigFixed C xs && tpsInP xs ps && tpsInP xs ctx && bagsInP C xs ps && bagsInP C xs ctx &&
    (match type_of R0.program Gi [] (lamBodyCtx [] ps ctx) b with
      | some U => tpsIn xs U && bagsIn C xs U
      | none => false) &&
    !anyE isQ (fun _ => false) (.Lambda ps b) &&
    (C.sig.cmpArgs.isEmpty || !mentionsInP xs ps || paramTysOk C.sig (param_types ps) && keyOksC C (param_types ps)) &&
    (match type_of R0.program Gi [] (lamBodyCtx [] ps ctx) b with
      | some U0 => dropPolyOk C.names C.sig.sig U0 c.body' || noDropPoly C.names C.sig.sig U0
      | none => false)

/-- `lamPolyCheck` of each entry of a certificate of lambdas with type parameters. -/
def lamsPolyCheck (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead)
    (Gi Ge : List Inst) (Le : List LambdaEntry) (Cp : List (LambdaEntry × List Id × LamCert)) : Bool :=
  Cp.all fun p => match p.1 with
    | .LambdaEntry ps b ctx => lamPolyCheck C g R0 Re Gi Ge Le ps b ctx p.2.1 p.2.2

/-- What the encodings of the closures of an entry `(ps, b, ctx)` with the certificate `c` ask of the
types of bodies under substitutions: where the body has the type `U0` at the substitution `[]` under
the instances `Gi`, its type at a substitution `σ`, under any instances, is `U0` under `σ`, and where
`σ` is declared, the encoded body has the encoding of that type at the encoded substitution, under
some instances of the encoded program. -/
def LamSubst (N : Bags.Names) (Pi Pe : Program) (Gi : List Inst) (ps : List Param) (b : Expr)
    (ctx : List Param) (c : LamCert) : Prop :=
  ∀ U0, type_of Pi Gi [] (lamBodyCtx [] ps ctx) b = some U0 → ∀ σ : List Param,
    (∀ gt0 U, instances_ok Pi gt0 gt0 = true → type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
      U = erase (subst_type σ U0)) ∧
    (declared_params (program_sorts Pi) σ = true → ∀ gt0 U, instances_ok Pi gt0 gt0 = true →
      type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
      ∃ ge, instances_ok Pe ge ge = true ∧
        type_of Pe ge (encParams N σ) (lamBodyCtx (encParams N σ) c.ps' (encParams N ctx)) c.body' =
          some (encTy N U))

variable {O : Oracle} {R0 Re : InputRead}

/-- **The closures of a lambda with type parameters have encodings, from an entry of a certificate at
the substitution `[]`.** -/
theorem lamPolyEnc (hO : O.Sound) (hel : elemsOk C.plain = true) (hfa : AtsOk C)
    (hcmp : ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true) (har : sortArityCheck C R0 = true)
    {g : List (Id × Kind) → Expr → Kind} {Gi Ge : List Inst} {Le : List LambdaEntry}
    {ps : List Param} {b : Expr} {ctx : List Param} {xs : List Id} {c : LamCert}
    (hlc : lamPolyCheck C g R0 Re Gi Ge Le ps b ctx xs c = true)
    (hLS : LamSubst C.names R0.program Re.program Gi ps b ctx c) {tys : List TypeBinding}
    (hd : declared_params R0.sorts (env_subst O tys) = true)
    (hT : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) tys (encTBs C.names tys)) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true) :
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt [.LambdaEntry ps b ctx]
      (QLt O C.names (sigOf C) R0.program Re.program Le) ps b tys := by
  intro ctx' ts u hm _ hpts hty
  cases mem_lambda_single_eq hm
  simp only [lamPolyCheck, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hlc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, hlc⟩, htc⟩, hfx⟩, hps⟩, hcx⟩, hbp⟩, hbc⟩, hU⟩, hq⟩, hcm⟩, hdp⟩ := hlc
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hcm
  have hbp := bagsInP_sound hel xs ps hbp
  have hbc := bagsInP_sound hel xs ctx hbc
  -- the type of the body at `[]`
  cases hU0 : type_of R0.program Gi [] (lamBodyCtx [] ps ctx) b with
  | none => rw [hU0] at hU; cases hU
  | some U0 =>
  rw [hU0] at hU hdp
  simp only [Bool.and_eq_true] at hU
  obtain ⟨htU, hbU⟩ := hU
  have hbU := bagsIn_sound hel xs U0 hbU
  simp only [lamTypedCheck, Bool.and_eq_true, List.all_cons, List.all_nil] at htc
  obtain ⟨⟨⟨hpe, hfv⟩, htc⟩, -⟩ := htc
  have hps' := BagInput.paramsEq_eq hpe
  have hc := lamCheckC_sound hlc
  simp only [lamCheck, hsub] at hc
  simp only [lamBodyCtx] at hU0
  rw [hU0] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨henc, hctx⟩, hcmpc⟩, hle⟩ := hc
  set σ := env_subst O tys with hσ
  set ks := instSub C xs (lamArgs σ xs) with hks
  -- the type of the body at the closure's substitution
  have hu : erase u = erase (subst_type σ U0) := by
    refine (hLS U0 (by simpa only [lamBodyCtx] using hU0) σ).1 gt (erase u) hgt ?_
    simpa only [lamBodyCtx, entryCtx_eq] using hty
  -- the kind of the closures
  have hk : ks.kind (Encoded.kindOf (K_of C) (.FunctionType (erase_all (subst_types [] (param_types ps))) U0)) =
      Encoded.kindOf (K_of C) (.FunctionType ts u) := by
    have h1 := kindsOf_lam hel σ (bagsAtL_types xs ps hbp) (by rw [tpsInL_types]; exact hps)
    have h2 := kindOf_lam hel σ hbU htU
    simp only [Encoded.kindOf, KSub.kind_fn, subst_nils, kindsOf_erase]
    rw [← kindsOf_erase (K_of C) ts, ← hpts, kindsOf_erase, h1, ← kindOf_erase (K_of C) u, hu,
      kindOf_erase, h2]
  -- the types of the parameters, where they don't mention `xs`
  have hpu : mentionsInP xs ps = false → subst_types σ (param_types ps) = erase_all (param_types ps) := by
    intro hm
    rw [← subst_lamArgs_all σ xs _ (by rw [tpsInL_types]; exact hps)]
    exact subst_unmentionedL xs _ _ (by rw [mentionsInL_types]; exact hm)
  have hnb : ∀ x, noBag C.names (O.resolve tys (.TypeParameter x)) = true := hT.2.2.1.2 O hO
  have he : Encodes C.names (polySigE C xs) (lamTe C xs O tys) c.cl (fun x => (c.ctx.lookup x).map ks.kind)
      (.Lambda ps b) (.Lambda c.ps' c.body')
      (ks.kind (Encoded.kindOf (K_of C) (.FunctionType (erase_all (subst_types [] (param_types ps))) U0)))
      (c.u && false) :=
    Encodes.subst (lamSub_fitsE hel hfx (lamArgs σ xs) fun _ _ h => .inl h) false (fun h => by cases h)
      (fun _ => rfl) (Encodes.move (polySigE_ext hfa xs) (encodesCheck_sound henc))
      ⟨.inr (by simpa using hq), .inl (lamSub_fitsCmpE hel hcmp har hO hd hnb)⟩ (fun _ => rfl)
  rw [hk] at he
  refine ⟨lamTe C xs O tys, c.cl, c.u && false, fun x => (c.ctx.lookup x).map ks.kind, c.ps', c.body',
    encTBs C.names tys, he.grow (polySigE_grows hfa xs), tysAt_lamTe hO hT, fun h => ?_, fun x kx hx _ => ?_,
    ⟨⟨rfl, hle⟩, hps', fun x hx => Inox.Canon.mem_id_iff.1 (List.all_eq_true.1 hfv x (Joined.fvE_sound _ hx)), ?_,
      ?_⟩⟩
  · rcases hcm with (h0 | hmp) | hpt
    · simp [sigOf, CSig.sig, h0] at h
    · refine lamArgs_of hO (polySig_grows hfa xs) (elemsAt_erase hel) hT (sub := []) ?_ hcmpc h
      rw [subst_nils, ← hpts, hpu hmp]
    · -- the types of the closure's parameters, from their kinds
      have ek : kindsOf (K_of C) ts = kindsOf (K_of C) (subst_types σ (param_types ps)) := by
        rw [← kindsOf_erase (K_of C) ts, ← hpts, kindsOf_erase]
      rw [ek] at h ⊢
      simp only [Bool.and_eq_true] at hpt
      have hA := argTyAt_of_kinds hel hcmp (paramTysOk_subst (paramTyOk_env har hd) _ hpt.1)
        (keyOkKs_env har hd (keyOksC_sound hpt.2)) h O hO (elemsAt C)
        (elemsAt_erase hel) rfl (KeysK.at keysK_sigOf hO C.names (elemsAt C)) [] [] (tysAt_nil (C := C) (Q := fun _ => false) hO C.names (fun _ h => by cases h))
      rw [Inox.Bridge.resolve_empty hO] at hA
      rw [← erase_subst_resolve hO tys (.TupleType (param_types ps))]
      exact hA
  · -- the kinds of the captured variables
    obtain ⟨k1, hk1, rfl⟩ := Option.map_eq_some_iff.1 hx
    have hm' := List.all_eq_true.1 hctx _ (lookup_mem_of_eq hk1)
    split at hm'
    · rename_i t1 ht1
      rw [ctx_type_entryCtxS] at ht1
      obtain ⟨tx, htx, rfl⟩ := Option.map_eq_some_iff.1 ht1
      refine ⟨erase (subst_type σ tx), by rw [entryCtx_eq, ctx_type_entryCtxS, htx]; rfl, ?_⟩
      have e1 := kindEq_eq hm'
      simp only at e1
      rw [← e1, subst_nil, kindOf_erase, kindOf_erase, kindOf_erase]
      exact kindOf_lam hel σ (bagsAt_of_ctx hbc htx) (tpsIn_of_ctx hcx htx)
    · cases hm'
  · -- the type of the encoded body
    intro gt0 U hds hok0 hU
    obtain ⟨ge, hge, hte⟩ := (hLS U0 (by simpa only [lamBodyCtx] using hU0) σ).2 hds gt0 U hok0 hU
    exact ⟨ge, hge, by rw [env_subst_encTBs hO]; exact hte⟩
  · -- the encoded body drops keys where the type of the closures asks
    intro gt0 U hok0 hU
    rw [(hLS U0 (by simpa only [lamBodyCtx] using hU0) σ).1 gt0 U hok0 hU]
    simp only [dropBodyOk, Bool.or_eq_true] at hdp ⊢
    rcases hdp with h0 | h0
    · exact .inl (dropPolyOk_subst h0 σ)
    · right
      show (!dropsAt C.names C.sig.sig _) = true
      rw [noDropPoly_subst h0]; rfl

end

/-- `QLt` at a list that has the entries of another. -/
theorem qLt_monoL {O : Oracle} {N : Bags.Names} {S : Sig} {Pi Pe : Program} {Le Le' : List LambdaEntry}
    (hLe : ∀ ps b ctx, mem_lambda ps b ctx Le = true → mem_lambda ps b ctx Le' = true)
    {ps : List Param} {b : Expr} {ctx : List Param} {tys : List TypeBinding} {ps' : List Param} {b' : Expr}
    {tys' : List TypeBinding} (h : QLt O N S Pi Pe Le ps b ctx tys ps' b' tys') :
    QLt O N S Pi Pe Le' ps b ctx tys ps' b' tys' :=
  ⟨⟨h.1.1, hLe _ _ _ h.1.2⟩, h.2⟩

/-! ## The lambdas of the input, with or without type parameters -/

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The closures of the lambdas of the input have encodings, from two certificates**: `Cc` for the
lambdas without type parameters (`lamsEncCheck`), and `Cp` for those with type parameters
(`lamsPolyCheck`), with what `LamSubst` asks of the types of their bodies under substitutions. -/
theorem lamsEnc_of_checks (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {g : List (Id × Kind) → Expr → Kind} {Gi Ge : List Inst} {Le : List LambdaEntry}
    {Cc : List (LambdaEntry × LamCert)}
    (hGi : InstsHold R0.program Gi) (hGe : InstsHold Re.program Ge)
    (hlc : lamsEncCheck C g R0 Re Gi Ge Le Cc = true)
    {Cp : List (LambdaEntry × List Id × LamCert)} (hlp : lamsPolyCheck C g R0 Re Gi Ge Le Cp = true)
    (hLS : ∀ ps b ctx xs c, (LambdaEntry.LambdaEntry ps b ctx, xs, c) ∈ Cp →
      LamSubst C.names R0.program Re.program Gi ps b ctx c)
    {Li : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true →
      LambdaEntry.LambdaEntry ps b ctx ∈ Cc.map Prod.fst ++ Cp.map Prod.fst ∨ LambdaEntry.LambdaEntry ps b ctx ∈ Li)
    (har : sortArityCheck C R0 = true) (hcmp : ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true)
    {Le' : List LambdaEntry} (hLe : ∀ ps b ctx, mem_lambda ps b ctx Le = true → mem_lambda ps b ctx Le' = true)
    (hLi : ∀ ps b tys, declared_params R0.sorts (env_subst O tys) = true →
      LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt Li
        (QLDS O R0.program Re.program Le' R0.sorts C.names (sigOf C)) ps b tys) :
    LamsEnc O C R0 gt (QLDS O R0.program Re.program Le' R0.sorts C.names (sigOf C)) := by
  intro ps b tys hd
  have hel : elemsOk C.plain = true := by
    have h' := h
    simp only [coverCheck, Bool.and_eq_true] at h'
    exact h'.1.1.1.1.1.1.1.2
  simp only [lamsEncCheck, Bool.and_eq_true] at hlc
  obtain ⟨⟨⟨hlc, hlt⟩, hcl⟩, hdc⟩ := hlc
  have h0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hF := progFit_of hb hpf hef
  have hT0 : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) [] [] :=
    ⟨fun i T hm => h0.1 i T (List.mem_of_mem_filter hm), fun i T hm => h0.2.1 i T (List.mem_of_mem_filter hm),
      h0.2.2.1, fun i T hm => h0.2.2.2 i T (List.mem_of_mem_filter hm)⟩
  have hT : TysAt O C.names (sigOf C).quant (TeOf (closedElems C)) (elemsAt C) tys (encTBs C.names tys) :=
    TysAt.of_nil hO hT0 (fun i T hm => by simpa using (List.mem_filter.1 hm).2) (tysRel_of_declared hO hW hd)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  intro ctx0 ts0 u0 hm0 hd0 hpts0 hty0
  rcases hL ps b ctx0 hm0 with hmc0 | hmi0
  swap
  · exact hLi ps b tys hd ctx0 ts0 u0 (mem_lambda_iff.2 hmi0) hd0 hpts0 hty0
  refine lamEnc_mono (L := Cc.map Prod.fst ++ Cp.map Prod.fst)
    (fun ctx _ _ _ _ hq => ⟨qLt_qLD hO hF.declEnc (qLt_monoL hLe hq), qLt_qLS (qLt_monoL hLe hq)⟩) ?_ ctx0 ts0 u0 (mem_lambda_iff.2 hmc0) hd0 hpts0 hty0
  intro ctx ts u hm hd' hpts hty
  rcases List.mem_append.1 (mem_lambda_iff.1 hm) with hm1 | hm2
  · obtain ⟨⟨e, c⟩, hmc, he⟩ := List.mem_map.1 hm1
    simp only at he; subst he
    exact lamsCheckT_sound (L := [.LambdaEntry ps b ctx]) hO (sigOf_grows hfa)
      (coverCheck_sigOf hO hTW hR hok h hi hc).2.erased
      (lamsCheck_withSub hcl (lamsCheckC_sound hlc) hGi hlt (env_subst O tys) hgt) hGi hGe
      (lamTypedCheck_withSub hcl hlt (env_subst O tys))
      (lamDropCheck_withSub (S := sigOf C) hcl hdc (env_subst O tys)) hT
      (fun ctx' hm' => by
        cases mem_lambda_single_eq hm'
        exact ⟨_, List.mem_map.2 ⟨_, hmc, rfl⟩, rfl⟩)
      ctx ts u mem_lambda_single hd' hpts hty
  · obtain ⟨⟨e, xs, c⟩, hmc, he⟩ := List.mem_map.1 hm2
    simp only at he; subst he
    have hp := List.all_eq_true.1 hlp _ hmc
    simp only at hp
    exact lamPolyEnc hO hel hfa hcmp har hp (hLS ps b ctx xs c hmc) hd hT hgt ctx ts u mem_lambda_single hd' hpts hty

end

end Inox.BagInput
