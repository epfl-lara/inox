/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesCheck
public import Inox.ArgTyping
public import Inox.BagBase
public import Inox.TypeFree
import all Inox.Semantics

@[expose] public section


/-!
# The types of elements that quantifiers may range over: the check

`elemOfCheck` decides that a type is one of those over which quantifiers may range as types of
elements of bags (`Inox.Encoded.ElemOf`), given sorts whose fields may hold bags, which `sortsCheck`
decides.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded
open Inox.Typing (paramTy)

/-- The kind of the values of the elements `i`: that of the signature, or that of the integers, which
the values of type parameters are, where the signature knows them only as these elements, or one of
values that are only passed around, where they aren't first-order (`Sig.foElem`), such as past the
elements of the signature. -/
def elemKindAt (S : CSig) (i : Nat) : Kind :=
  match S.sig.elemKind i with
  | .elem _ => if S.sig.foElem i then .int else .other ""
  | k => k

/-- Whether `T` is a type of elements that quantifiers may range over, whose values are of the kind `k`
(`Inox.Encoded.ElemOf`): a type parameter, a type without bags, or a type of
bags, sets, maps or tuples of these, or one of the sorts `F` at type arguments, of a kind. The elements `i` of bags are of the type `T0 i`. -/
def elemOfCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty)
    (F : List (Id × List Ty × Kind)) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (pureCheck S [] T && tyEq (encTy N T) T &&
      Inox.Local.plainTy (fun _ => false) (fun _ => true) T && kindEq k (pureKind S.paramKind T)) ||
    (match T with
      | .ADTType s args => F.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && inhKind (elemKindAt S i) && S.sig.foElem i &&
        elemOfCheck N S T0 F n T (elemKindAt S i)
    | .other a => match T with
      | .TypeParameter b => a == b
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && S.sig.foElem i && elemOfCheck N S T0 F n A (elemKindAt S i)
      | _ => false
    | .set k => match T with
      | .SetType A => foCheck S k && elemOfCheck N S T0 F n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => foCheck S k && elemOfCheck N S T0 F n A k && elemOfCheck N S T0 F n B k' &&
          keyTyB S.arity S.paramKind S.sig.elemKind S.sig.foElem [] k A
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        elemOfCheck N S T0 F n t k && elemOfCheck N S T0 F n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

/-- The kinds of the fields of the constructor `c` of the sort `s` in its values of the kind `k`
(`Inox.Encoded.CtorKind`). -/
def ctorKinds (S : CSig) (c s : Id) (args : List Ty) (k : Kind) : Option (List Kind) :=
  match k with
  | .adt s' => if s' == s && args.isEmpty then
      match S.ctors.lookup c with
      | some (s2, fs) => if s2 == s then some (fs.map Prod.snd) else none
      | none => none
    else none
  | .app s' ks => if s' == s then
      match S.pctors.lookup c with
      | some (s2, fs) => if s2 == s then some ((substFields ks fs).map Prod.snd) else none
      | none => none
    else none
  | _ => none

/-- A predicate that refines the type of a field: the kind of its values, its variable, and the predicate in
the input and after the encoder. -/
abbrev FieldRef := Kind × Id × Expr × Expr

/-- The predicates that refine the types of the fields of a sort at type arguments, with its type parameters
and the types of the elements of bags in terms of these. -/
abbrev SortRefs := Id × List Ty × List Id × List (Nat × Ty) × List FieldRef

/-- The predicates of `refs` for the sort `s`, with the type parameters `tps`, at `args`. -/
def refsFor (refs : List SortRefs) (s : Id) (args : List Ty) (tps : List Id) : List FieldRef :=
  refs.flatMap fun (s', args', tps', _, rs) =>
    if s' == s && tysEq args' args && tps' == tps then rs else []

theorem refsFor_mem {refs : List SortRefs} {s : Id} {args : List Ty} {tps : List Id} {r : FieldRef}
    (h : r ∈ refsFor refs s args tps) : ∃ L rs, (s, args, tps, L, rs) ∈ refs ∧ r ∈ rs := by
  obtain ⟨⟨s', args', tps', L, rs⟩, hm, h⟩ := List.mem_flatMap.1 h
  dsimp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, h1⟩, rfl⟩ := hc
    cases tysEq_eq h1
    exact ⟨L, rs, hm, by assumption⟩
  · cases h

/-- The predicates that refine the type of a field, whose values are of the kind `k`. -/
def fieldRefs (k : Kind) : Ty → Ty → List FieldRef
  | .RefinementType x T p, .RefinementType _ T' p' => (k, x, p, p') :: fieldRefs k T T'
  | _, _ => []

/-- The type that the type of a field refines by predicates of `refs`, if any, where that in the encoding
is `T'` (`Inox.Encoded.FieldEnc`). -/
def fieldBase (N : Inox.Bags.Names) (refs : List FieldRef) (k : Kind) : Ty → Ty → Option Ty
  | .RefinementType x F p, .RefinementType x' F' p' =>
    if x' == x && refs.any fun (k', y, q, q') => kindEq k' k && y == x && exprEq q p && exprEq q' p'
    then fieldBase N refs k F F' else none
  | T, T' => if tyEq (erase T) T && tyEq (encTy N T) T' then some T else none

theorem fieldBase_sound {N : Inox.Bags.Names} {refs : List FieldRef} {k : Kind} : ∀ {T T' B : Ty},
    fieldBase N refs k T T' = some B →
      FieldEnc N (fun x p p' => (k, x, p, p') ∈ refs) T T' B := by
  intro T T' B h
  fun_induction fieldBase N refs k T T' with
  | case1 x F p x' F' p' hc ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨⟨k', y, q, q'⟩, hm, hc⟩ := List.any_eq_true.1 hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩ := hc
    cases kindEq_eq h1
    cases exprEq_eq h2
    cases exprEq_eq h3
    exact .refine (ih h) hm
  | case2 => cases h
  | case3 T T' _ hc =>
    simp only [Bool.and_eq_true] at hc
    cases h
    cases tyEq_eq hc.2
    exact .base (tyEq_eq hc.1)
  | case4 => cases h

/-- The fields `ps` of a constructor of a sort, which are `ps'` in the encoding, are of types of `field`,
with values of the kinds `ks`, where the type parameters `tps` are `args`, or
refine such types by predicates of `refs`. -/
def fieldsOk (N : Inox.Bags.Names) (field : Ty → Kind → Bool) (refs : List FieldRef)
    (tps : List Id) (args : List Ty) :
    List Param → List Param → List Kind → Bool
  | [], [], [] => true
  | .Param _ T :: ps, .Param _ U :: ps', k :: ks =>
    (match fieldBase N refs k T U with
      | some B =>
        let T' := fieldAt tps args B
        field T' k && tyEq (erase T') T' && noBag N T'
      | none => false) && fieldsOk N field refs tps args ps ps' ks
  | _, _, _ => false

/-- Whether `k` is a kind of values of the sort `s`. -/
def kindOfSort (s : Id) : Kind → Bool
  | .adt s' | .app s' _ => s' == s
  | _ => false

/-- Whether `s` is one of the sorts `F` with type arguments. -/
def rangeOks (F : List (Id × List Ty × Kind)) (s : Id) : Bool :=
  F.any fun (s', args, _) => s' == s && !args.isEmpty

theorem rangeOks_sound {F : List (Id × List Ty × Kind)} {s : Id} (h : rangeOks F s = true) :
    sortsOks (fun _ => false) (fun s args k => (s, args, k) ∈ F) s = true := by
  obtain ⟨⟨s', args, k⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨rfl, ha⟩ := h
  simp only [sortsOks, Bool.false_or, decide_eq_true_eq]
  exact ⟨args, k, hm, ha⟩

/-- Whether the values of the sort `s` at `args` are of the kind `k`, where `sorts` defines the sorts
of the input, with the fields of their constructors in the input and in the encoding, and the fields are
of types of `field`, refined by the predicates `refs`. -/
def sortFieldsCheck (N : Inox.Bags.Names) (S : CSig) (refs : List SortRefs) (field : Ty → Kind → Bool)
    (sorts : List (Id × List Id × List (Id × List Param × List Param))) : Id × List Ty × Kind → Bool
  | (s, args, k) => tysEq (erase_all args) args && noBags N args && kindOfSort s k &&
    match sorts.lookup s with
    | some (tps, ctors) => args.length == tps.length && ctors.all fun (c, ps, ps') =>
        match ctorKinds S c s args k with
        | some ks => fieldsOk N field (refsFor refs s args tps) tps args ps ps' ks
        | none => false
    | none => false

/-- `sortFieldsCheck` where the fields may be of the sorts `F`, at types that quantifiers may range over. -/
def sortCheck (N : Inox.Bags.Names) (S : CSig) (refs : List SortRefs) (T0 : Nat → Ty)
    (F : List (Id × List Ty × Kind)) (sorts : List (Id × List Id × List (Id × List Param × List Param)))
    (e : Id × List Ty × Kind) : Bool :=
  Inox.Local.plainTys (rangeOks F) (fun _ => true) e.2.1 &&
    sortFieldsCheck N S refs (elemOfCheck N S T0 F 1000) sorts e

theorem elemOfCheck_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, elemOfCheck N S T0 F n T k = true →
      ElemOf S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) T k
  | 0, _, _, h => by simp [elemOfCheck] at h
  | n + 1, T, k, h => by
    unfold elemOfCheck at h
    rw [Bool.or_assoc, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .pure (pureCheck_sound h.1.1.1) (tyEq_eq h.1.1.2) h.1.2
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · obtain ⟨⟨s', args', k'⟩, he, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        cases tysEq_eq h1
        cases kindEq_eq h2
        exact .sort he
      · cases h
    split at h
    · simp only [Bool.and_eq_true] at h
      cases tyEq_eq h.1.1.1
      exact .elem (elemOfCheck_sound n h.2) h.1.1.2 h.1.2
    · split at h
      · cases eq_of_beq h
        exact .tparam _
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases tyEq_eq h.1.1
        exact .bag (elemOfCheck_sound n h.2) h.1.2
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .set (elemOfCheck_sound n h.2) (foCheck_sound h.1)
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .map (elemOfCheck_sound n h.1.1.2) (elemOfCheck_sound n h.1.2) (foCheck_sound h.1.1.1)
          (KTy.mono (fun _ _ h => absurd h.1 List.not_mem_nil) (keyTyB_sound h.2))
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (elemOfCheck_sound n h.1) (elemOfCheck_sound n h.2)
      · cases h
    · cases h

/-- The constructors of the sort `s` in the definitions `cs`. -/
def ctorsAt (cs : List Constructor) (s : Id) : List (Id × List Param) :=
  cs.filterMap fun | .Constructor c s' ps => if s' = s then some (c, ps) else none

theorem ctorsAt_of_lookup {c c1 s : Id} {ps : List Param} : ∀ {cs : List Constructor},
    lookup_ctor cs c = .Ok (.Constructor c1 s ps) → (c, ps) ∈ ctorsAt cs s
  | [], h => by simp [lookup_ctor] at h
  | .Constructor d s' ps' :: cs, h => by
    simp only [ctorsAt, List.filterMap_cons]
    by_cases hd : c = d
    · simp only [lookup_ctor, hd, dite_true, Result.Ok.injEq, Constructor.Constructor.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [hd]
    · simp only [lookup_ctor, hd, dite_false] at h
      have := ctorsAt_of_lookup h
      simp only [ctorsAt] at this
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- The type parameters of the sort `s` and its constructors, each with its fields in the program `Ps` and in
its encoding `P`, where these define the sort with the same type parameters and constructors and both have
the invariant `I`, if any. -/
def sortDefCheck (Ps P : Program) (I : Option Id) (s : Id) :
    Option (List Id × List (Id × List Param × List Param)) :=
  match Ps, P with
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
    match lookup_sort ss s, lookup_sort ss' s with
    | .Ok (.Sort _ tps inv _), .Ok (.Sort _ tps' inv' _) =>
      if inv == I && inv' == I && tps' == tps &&
          ((ctorsAt cs' s).all fun (c, _) => match lookup_ctor cs c with
            | .Ok (.Constructor _ s' _) => s' == s
            | _ => false)
      then ((ctorsAt cs s).mapM fun ((c, ps) : Id × List Param) => match lookup_ctor cs' c with
        | .Ok (.Constructor _ s' ps') => if s' == s then some (c, ps, ps') else none
        | _ => none).map (tps, ·)
      else none
    | _, _ => none

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, _, h => by simp at h
  | x :: l, l', h, a, ha => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨b, hb, e⟩ := mapM_mem hys a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

theorem sortDefCheck_sound {Ps P : Program} {I : Option Id} {s : Id} {tps : List Id}
    {ctors : List (Id × List Param × List Param)} (h : sortDefCheck Ps P I s = some (tps, ctors)) :
    SortDef Ps s tps I ∧ SortDef P s tps I ∧
      (∀ c ps, CtorDef Ps c s ps → ∃ ps', CtorDef P c s ps' ∧ (c, ps, ps') ∈ ctors) ∧
      ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps' := by
  cases Ps with | Program fs cs ss is eq ft =>
  cases P with | Program fs' cs' ss' is' eq' ft' =>
  simp only [sortDefCheck] at h
  split at h
  · next h1 h2 =>
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc'⟩, _, hc, rfl, rfl⟩ := h
    refine ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩, fun c ps ⟨_, h⟩ => ?_, fun c ps ⟨_, h⟩ => ?_⟩
    · obtain ⟨b, hb, he⟩ := mapM_mem hc _ (ctorsAt_of_lookup h)
      split at he
      · next h3 =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, ⟨_, h3⟩, hb⟩
      · cases he
    · have := hc' _ (ctorsAt_of_lookup h)
      split at this
      · next h3 =>
        simp only [beq_iff_eq] at this
        exact ⟨_, _, this ▸ h3⟩
      · cases this
  · cases h

theorem ctorKinds_sound {S : CSig} {c s : Id} {args : List Ty} {k : Kind} {ks : List Kind}
    (h : ctorKinds S c s args k = some ks) : CtorKind S.sig c s args k ks := by
  unfold ctorKinds at h
  split at h
  · split at h
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      split at h
      · next hl =>
        simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨rfl, rfl, _, hl, rfl⟩
      · cases h
    · cases h
  · split at h
    · next he =>
      simp only [beq_iff_eq] at he
      subst he
      split at h
      · next hl =>
        simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨_, _, rfl, hl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem fieldsOk_sound {N : Inox.Bags.Names} {field : Ty → Kind → Bool} {refs : List FieldRef}
    {field' : Ty → Kind → Prop} (hf : ∀ T k, field T k = true → field' T k) {tps : List Id}
    {args : List Ty} :
    ∀ {ps ps' : List Param} {ks : List Kind}, fieldsOk N field refs tps args ps ps' ks = true →
      FieldsEnc N (fun k x p p' => (k, x, p, p') ∈ refs) (fun T k =>
        field' T k ∧ erase T = T ∧ noBag N T = true) tps args ps ps' ks
  | [], [], [], _ => .nil
  | .Param _ T :: ps, .Param _ U :: ps', k :: ks, h => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    obtain ⟨h, h5⟩ := h
    split at h
    · next B hB =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h2, h3⟩, h4⟩ := h
      exact .cons (fieldBase_sound hB) ⟨hf _ _ h2, tyEq_eq h3, h4⟩ (fieldsOk_sound hf h5)
    · cases h
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [fieldsOk] at h

/-- Whether the truth of the invariant `g` depends only on what its type arguments resolve to. -/
def movesCheck (Q : Program) (g : Id) : Bool :=
  match Q with
  | .Program fs _ _ _ _ _ => (Inox.TypeFree.freeFuns (fun _ => true) Q (fs.length + 2) (g :: fs.map fun
      | .FunDef f _ _ _ _ _ => f)).contains g

theorem movesCheck_sound {O : Oracle} (hO : O.Sound) {Q : Program} {g : Id} (h : movesCheck Q g = true) :
    Inox.Local.InvMoves O Q g := by
  cases Q
  exact Inox.TypeFree.freeFuns_sound hO _ _ h

/-- The sorts `F` whose fields may hold bags are sorts that quantifiers may range over
(`Inox.Encoded.SortsOf`), where the programs define them (`sortDefCheck`) and their fields are of the
types of elements that quantifiers may range over (`sortCheck`). The invariants of those with type
arguments depend only on what these resolve to, and so do the predicates of the types of their fields (`Inox.TypeFree.tyFree`). -/
def rangesCheck (N : Inox.Bags.Names) (S : CSig) (refs : List SortRefs) (T0 : Nat → Ty)
    (F : List (Id × List Ty × Kind)) (Ps P : Program) : Bool :=
  F.all fun (s, args, k) => (args.isEmpty || match S.invs.lookup s with
      | some g => movesCheck Ps g && movesCheck P g
      | none => true) && (args.isEmpty || refs.all fun (s', _, _, _, rs) =>
      s' != s || rs.all fun (_, _, p, p') =>
        Inox.TypeFree.freeCheck (fun _ => true) Ps p && Inox.TypeFree.freeCheck (fun _ => true) P p') && match sortDefCheck Ps P (S.invs.lookup s) s with
    | some d => sortCheck N S refs T0 F [(s, d)] (s, args, k)
    | none => false

/-- `rangesCheck` doesn't read the interpretations of the input. -/
theorem rangesCheck_same {N : Inox.Bags.Names} {S : CSig} {refs : List SortRefs} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {fs cs ss is is' eq eq' ft ft'} {P : Program} :
    rangesCheck N S refs T0 F (.Program fs cs ss is eq ft) P =
      rangesCheck N S refs T0 F (.Program fs cs ss is' eq' ft') P := by
  have h1 : ∀ g, movesCheck (.Program fs cs ss is eq ft) g = movesCheck (.Program fs cs ss is' eq' ft') g :=
    fun g => by
      simp only [movesCheck, Inox.TypeFree.freeFuns_same (is := is) (is' := is') (eq := eq) (eq' := eq')
        (ft := ft) (ft' := ft')]
  have h2 : ∀ p, Inox.TypeFree.freeCheck (fun _ => true) (.Program fs cs ss is eq ft) p =
      Inox.TypeFree.freeCheck (fun _ => true) (.Program fs cs ss is' eq' ft') p := fun p => Inox.TypeFree.freeCheck_same p
  have h3 : ∀ I s, sortDefCheck (.Program fs cs ss is eq ft) P I s =
      sortDefCheck (.Program fs cs ss is' eq' ft') P I s := fun I s => by cases P; rfl
  simp only [rangesCheck, h1, h2, h3]

/-- Nor those of the encoded program. -/
theorem rangesCheck_same' {N : Inox.Bags.Names} {S : CSig} {refs : List SortRefs} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {fs cs ss is is' eq eq' ft ft'} {Ps : Program} :
    rangesCheck N S refs T0 F Ps (.Program fs cs ss is eq ft) =
      rangesCheck N S refs T0 F Ps (.Program fs cs ss is' eq' ft') := by
  have h1 : ∀ g, movesCheck (.Program fs cs ss is eq ft) g = movesCheck (.Program fs cs ss is' eq' ft') g :=
    fun g => by
      simp only [movesCheck, Inox.TypeFree.freeFuns_same (is := is) (is' := is') (eq := eq) (eq' := eq')
        (ft := ft) (ft' := ft')]
  have h2 : ∀ p, Inox.TypeFree.freeCheck (fun _ => true) (.Program fs cs ss is eq ft) p =
      Inox.TypeFree.freeCheck (fun _ => true) (.Program fs cs ss is' eq' ft') p := fun p => Inox.TypeFree.freeCheck_same p
  have h3 : ∀ I s, sortDefCheck Ps (.Program fs cs ss is eq ft) I s =
      sortDefCheck Ps (.Program fs cs ss is' eq' ft') I s := fun I s => by cases Ps; rfl
  simp only [rangesCheck, h1, h2, h3]

/-- A sort that the programs define and whose fields are checked is encoded as `SortEnc` says. -/
theorem sortFieldsCheck_sound {N : Inox.Bags.Names} {S : CSig} {refs : List SortRefs}
    {field : Ty → Kind → Bool} {field' : Ty → Kind → Prop} (hf : ∀ T k, field T k = true → field' T k)
    {Ps P : Program} {s : Id} {args : List Ty} {k : Kind}
    {d : List Id × List (Id × List Param × List Param)} (hd : sortDefCheck Ps P (S.invs.lookup s) s = some d)
    (h : sortFieldsCheck N S refs field [(s, d)] (s, args, k) = true) :
    erase_all args = args ∧ ∃ tps, SortEnc Ps P N S.sig
      (fun k x p p' => (k, x, p, p') ∈ refsFor refs s args tps)
      (fun T k => field' T k ∧ erase T = T ∧ noBag N T = true) s args k tps := by
  obtain ⟨tps, ctors⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := sortDefCheck_sound hd
  simp only [sortFieldsCheck, List.lookup_cons, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨he, hn⟩, hk⟩, hl, hc⟩ := h
  have hkind : k = .adt s ∨ ∃ κs, k = .app s κs := by
    unfold kindOfSort at hk
    split at hk
    · exact .inl (by rw [beq_iff_eq.1 hk])
    · exact .inr ⟨_, by rw [beq_iff_eq.1 hk]⟩
    · cases hk
  refine ⟨tysEq_eq he, tps, hl, hn, hkind, h1, h2, fun c ps hd => ?_, h4⟩
  obtain ⟨ps', hd', hm⟩ := h3 c ps hd
  have := hc _ hm
  split at this
  · next ks hk => exact ⟨ps', ks, hd', ctorKinds_sound hk, fieldsOk_sound hf this⟩
  · cases this

theorem rangesCheck_sound {N : Inox.Bags.Names} {S : CSig} {refs : List SortRefs} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} (h : rangesCheck N S refs T0 F Ps P = true) :
    SortsOf Ps P S.sig N (fun _ => false) (fun s args tps k x p p' => (k, x, p, p') ∈ refsFor refs s args tps)
      (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) := by
  intro s args k hF
  have h := List.all_eq_true.1 h _ hF
  simp only [Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · next d hd =>
    rw [sortCheck, Bool.and_eq_true] at h
    obtain ⟨he, tps, hs⟩ := sortFieldsCheck_sound (fun _ _ => elemOfCheck_sound _) hd h.2
    exact ⟨he, plainTys_mono (fun s => rangeOks_sound) h.1, tps, hs⟩
  · cases h

/-- The invariants of the sorts `F` with type arguments, and the predicates of their fields, depend only on
what these resolve to. -/
theorem rangesCheck_moves {N : Inox.Bags.Names} {S : CSig} {refs : List SortRefs} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} (h : rangesCheck N S refs T0 F Ps P = true)
    {O : Oracle} (hO : O.Sound) :
    SortsMove O Ps P S.sig (fun s args tps k x p p' => (k, x, p, p') ∈ refsFor refs s args tps)
      (fun s args k => (s, args, k) ∈ F) := by
  intro s args k hF ha
  have h := List.all_eq_true.1 h _ hF
  simp only [Bool.and_eq_true, List.isEmpty_iff, ha, Bool.or_eq_true, false_or, List.all_eq_true] at h
  refine ⟨fun g hg => ?_, fun tps k x p p' hr => ?_⟩
  · have h := h.1.1
    replace hg : S.invs.lookup s = some g := hg
    simp only [hg, Bool.and_eq_true] at h
    exact ⟨movesCheck_sound hO h.1, movesCheck_sound hO h.2⟩
  · obtain ⟨L, rs, hm, hr⟩ := refsFor_mem hr
    have h := h.1.2 _ hm
    simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at h
    have h := h _ hr
    exact ⟨Inox.TypeFree.freeCheck_sound hO h.1, Inox.TypeFree.freeCheck_sound hO h.2⟩

end Inox.Input
