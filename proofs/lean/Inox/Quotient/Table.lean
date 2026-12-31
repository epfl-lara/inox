/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Matching
public import Inox.Quotient.Bound
import all Inox.Semantics

@[expose] public section


/-!
# The rules and the tables of a program

`Decls` declares the types at which the functions of a program are used, each at closed type
arguments, and the functions and constructors that satisfy laws. It gives the rules of `J`
(`Decls.rules`) and, in the body of each function, the table that `infer` reads
(`Decls.table`), whose entries are computed from the program and hold of the rules
(`table_sound`). Quantifiers range over data whose typing is determined and over functions (`bndB`), and need total functions. Extensional
equality has no types in these rules yet, so that `infer` rejects the bodies that have some.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Constructors -/

/-- `fieldTys`, by the substitution of the type parameters, which reduces. -/
def fieldTysB (P : Program) (c : Id) (θ : List Ty) : Option (List Ty) :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s fs) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ xs _ _) => some (erase_all (subst_types (zip_params xs θ) (param_types fs)))
    | _ => none
  | _ => none

theorem fieldTysB_eq (P : Program) (c : Id) (θ : List Ty) : fieldTysB P c θ = fieldTys P c θ := by
  cases P
  simp only [← env_subst_closed Oracle.base_soundRest, fieldTysB, fieldTys, ctors, sorts,
    QEquiv.erase_subst_resolveA _ Oracle.base_soundRest]
  cases lookup_ctor _ c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    dsimp only
    cases lookup_sort _ s with
    | Ok d => obtain ⟨_, _, _, _⟩ := d; rfl
    | _ => rfl
  | _ => rfl

/-- The name of a constructor. -/
def ctorId : Constructor → Id
  | .Constructor c _ _ => c

theorem lookup_ctor_spec : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs ∧ ctorId k = c
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · next e => cases h; exact ⟨.head _, e.symm⟩
    · obtain ⟨h1, h2⟩ := lookup_ctor_spec h; exact ⟨.tail _ h1, h2⟩

section
variable (P : Program)

/-- The constructors of the sort `s`, at their names, satisfy `p`. -/
def allCtors (s : Id) (p : Id → Bool) : Bool :=
  (ctors P).all fun k => ctorSort P (ctorId k) != some s || p (ctorId k)

variable {P}

theorem ctorSort_ok {c s : Id} (h : ctorSort P c = some s) :
    ∃ k fs, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) := by
  cases P with
  | Program fs' cs ss is eqm ft =>
  simp only [ctorSort] at h
  split at h <;> cases h
  next h => exact ⟨_, _, h⟩

theorem allCtors_ok {s : Id} {p : Id → Bool} (h : allCtors P s p = true) {c : Id}
    (hc : ctorSort P c = some s) : p c = true := by
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hc
  obtain ⟨h1, h2⟩ := lookup_ctor_spec hk
  have := List.all_eq_true.1 h _ h1
  rw [h2] at this
  simpa [hc] using this

variable (P)

/-- Decides `IsRep`. -/
def isRepB (sel : Id) : Bool :=
  (ctors P).any fun k => (sort_equality P (ctorId k)).isSome &&
    match lookup_ctor (ctors P) (ctorId k) with
    | .Ok (.Constructor _ _ [.Param sel' _]) => sel == sel'
    | _ => false

/-- The function reads the field `sel` of its parameter. -/
def selForm (f : Id) : Option Id :=
  match lookup_fun (funs P) f with
  | .Ok (.FunDef _ _ [x] _ _ (.ADTSelector (.Variable y) sel)) => if x = y then some sel else none
  | _ => none

/-- Decides `readFn`. -/
def readB (f : Id) : Option Id :=
  match selForm P f with
  | some sel => if isRepB P sel then some sel else none
  | none => none

variable {P}

theorem isRepB_iff {sel : Id} : isRepB P sel = true ↔ IsRep P sel := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [isRepB, IsRep, ctors, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨k, _, h1, h2⟩
    split at h2
    · next h => cases beq_iff_eq.1 h2; exact ⟨_, _, _, _, h1, h⟩
    · cases h2
  · rintro ⟨c, k, s, T, h1, h2⟩
    obtain ⟨h3, h4⟩ := lookup_ctor_spec h2
    refine ⟨_, h3, ?_⟩
    rw [h4, h2]; simp [h1]

mutual
/-- The fields that the template selects. -/
def Tm.sels : Tm → List Id
  | .op1 _ a => a.sels
  | .op2 _ a b | .eq a b | .assume a b | .bind a b => a.sels ++ b.sels
  | .ite c a b => c.sels ++ a.sels ++ b.sels
  | .sel a s => s :: a.sels
  | .adt _ _ as => Tm.selsL as
  | _ => []
/-- The fields that the templates select. -/
def Tm.selsL : List Tm → List Id
  | [] => []
  | a :: as => a.sels ++ Tm.selsL as
end

mutual
theorem Tm.mem_sels {s : Id} : ∀ (t : Tm), t.HasSel s → s ∈ t.sels
  | .hole _, h | .bound _, h | .int _, h | .bool _, h => by simp [Tm.HasSel] at h
  | .op1 _ a, h => by simp only [Tm.HasSel] at h; simpa [Tm.sels] using Tm.mem_sels a h
  | .op2 _ a b, h | .eq a b, h | .assume a b, h | .bind a b, h => by
    simp only [Tm.HasSel] at h
    rcases h with h | h
    · simp [Tm.sels, Tm.mem_sels a h]
    · simp [Tm.sels, Tm.mem_sels b h]
  | .ite c a b, h => by
    simp only [Tm.HasSel] at h
    rcases h with h | h | h
    · simp [Tm.sels, Tm.mem_sels c h]
    · simp [Tm.sels, Tm.mem_sels a h]
    · simp [Tm.sels, Tm.mem_sels b h]
  | .sel a s', h => by
    simp only [Tm.HasSel] at h
    rcases h with rfl | h
    · simp [Tm.sels]
    · simp [Tm.sels, Tm.mem_sels a h]
  | .adt _ _ as, h => by simp only [Tm.HasSel] at h; simpa [Tm.sels] using Tm.mem_selsL as h
theorem Tm.mem_selsL {s : Id} : ∀ (as : List Tm), Tm.HasSelL s as → s ∈ Tm.selsL as
  | [], h => by simp [Tm.HasSelL] at h
  | a :: as, h => by
    simp only [Tm.HasSelL] at h
    rcases h with h | h
    · simp [Tm.selsL, Tm.mem_sels a h]
    · simp [Tm.selsL, Tm.mem_selsL as h]
end

/-- A template whose selections are of no representation of a quotient. -/
theorem not_isRep_of_sels {t : Tm} (h : t.sels.all (fun s => !isRepB P s) = true) {s : Id}
    (hs : t.HasSel s) : ¬ IsRep P s := fun hr => by
  have := List.all_eq_true.1 h s (Tm.mem_sels t hs)
  rw [isRepB_iff.2 hr] at this
  cases this

theorem readB_eq (f : Id) : readB P f = readFn P f := by
  have h := fun sel => isRepB_iff (P := P) (sel := sel)
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readB, selForm, funs, readFn]
  split
  · next sel hs =>
    split at hs
    · next e =>
      split at hs <;> cases hs
      next hx =>
      by_cases hr : isRepB (.Program fs cs ss is eqm ft) sel = true
      · simp [hr, hx, e, (h _).1 hr]
      · have hn : ¬ IsRep (.Program fs cs ss is eqm ft) sel := fun hc => hr ((h _).2 hc)
        simp [hr, e, hn]
    · cases hs
  · next hs =>
    split at hs
    · next e =>
      split at hs <;> cases hs
      next hx => simp [e, hx]
    · next hn =>
      split
      · next e => exact absurd e (hn _ _ _ _ _ _ _)
      · rfl

end

/-! ## Plain types -/

mutual
/-- Decides `ST.Plain`. -/
def ST.plain : ST → Bool
  | .sh _ | .adt _ _ | .fn _ _ | .prop => true
  | .tup Ts => ST.plainL Ts
  | .map _ V => V.plain
  | .raw _ _ | .rep _ _ => false
  | .both T U => T.plain && U.plain
def ST.plainL : List ST → Bool
  | [] => true
  | T :: Ts => T.plain && ST.plainL Ts
end

mutual
theorem ST.plain_ok : ∀ {T : ST}, T.plain = true → T.Plain
  | .sh _, _ => .sh _
  | .adt _ _, _ => .adt _ _
  | .fn _ _, _ => .fn _ _
  | .prop, _ => .prop
  | .tup Ts, h => .tup (ST.plainL_ok (by simpa only [ST.plain] using h))
  | .map _ V, h => .map _ (ST.plain_ok (by simpa only [ST.plain] using h))
  | .raw _ _, h | .rep _ _, h => by simp [ST.plain] at h
  | .both _ _, h => by
    simp only [ST.plain, Bool.and_eq_true] at h
    exact .both (ST.plain_ok h.1) (ST.plain_ok h.2)
theorem ST.plainL_ok : ∀ {Ts : List ST}, ST.plainL Ts = true → ∀ T ∈ Ts, T.Plain
  | [], _, _, h => by cases h
  | T :: Ts, h, U, hm => by
    simp only [ST.plainL, Bool.and_eq_true] at h
    have h1 := ST.plain_ok h.1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact ST.plainL_ok h.2 U hm
end

/-! ## Declarations -/

/-- A type of the function `f` at the closed type arguments `θ`: one that its body has, or one that
it has by a law. -/
structure Sig where
  f : Id
  θ : List Ty
  Ts : List ST
  U : ST
  law : Bool

/-- What is declared of a program: the sorts whose values are compared (`cmp`), with those that
hold no function in representations either (`cmpS`), the types of functions (`sigs`), the
constructors that satisfy the law of an equivalence (`claws`) and those that templates build other
values with (`cons`), the types of uninterpreted functions (`ints`), the plain types whose values are
representations of an equivalence (`reps`), the sorts at type arguments whose values aren't compared
(`data`), the functions that are answered by their results, at type arguments (`ans`), the sorts
without invariants, at type arguments, that quantifiers range over (`det`), and the sorts that are
only checked where their values are compared or at type arguments of `data`, as those whose
invariants apply functions (`inv`), and the templates that satisfy a law, with the types of their
holes and of their instances (`exps`). The check looks for `depth` instances inside each other. With
`opq`, it rejects the applications of function values, and nothing is asked of these. Quantifiers range
over functions only with `qfn`. The uninterpreted functions of `uint` have these types, whatever their
interpretations, which are of `fn`. The check
doesn't read `fn`: the function values that are related to themselves whatever their code. Without `eqv`,
nothing relies on equivalent code having equivalent results, so that the function values that are answered
don't have to be all those of their class. -/
structure Decls where
  cmp : List Id
  cmpS : List Id
  sigs : List Sig
  claws : List (Id × List Ty × Id × List ST)
  cons : List (Id × List Ty)
  ints : List (Id × List Ty × List ST × ST)
  reps : List (Id × List Ty × ST)
  data : List (Id × List Ty)
  ans : List (Id × List Ty)
  det : List (Id × List Ty) := []
  detq : Bool := false
  inv : List Id := []
  exps : List (Tm × List ST × ST) := []
  depth : Nat := 8
  opq : Bool := false
  qfn : Bool := true
  uint : Id → List Ty → Option (List ST × ST) := fun _ _ => none
  fn : List ST → ST → Value → Prop := fun _ _ _ => False
  eqv : Bool := true

/-- The type parameters of a function. -/
def tparamsOf (P : Program) (f : Id) : List Id :=
  match lookup_fun (funs P) f with
  | .Ok (.FunDef _ xs _ _ _ _) => xs
  | _ => []

section
variable (P : Program) (dc : Decls)

/-- The sorts whose values are compared. -/
def Decls.E (b : Bool) (s : Id) : Bool := if b then dc.cmpS.contains s else dc.cmp.contains s

/-- The sorts whose typing is determined: those of `det`, without invariants, and, where `detq` is set, the
sorts that are compared at type arguments that are compared (`dataSort`), whose invariants the laws determine
(`Decls.Laws.detq`). -/
def Decls.detV (s : Id) (ts : List Ty) : Bool :=
  inList dc.det s ts || dc.detq && (dc.E true s && cmpA dc.E true ts)

/-- The fields of a constructor, at type arguments, and the shapes of the constructor hold values
that are compared. -/
def Decls.cmpCtor (c : Id) (θ : List Ty) : Bool :=
  (sort_equality P c).isNone &&
    match fieldTysB P c θ with
    | some ts => cmpA dc.E false ts
    | none => false

/-- The constructor is of a sort of `inv`, at type arguments that aren't declared, whose values
aren't compared. -/
def Decls.skip (c : Id) (θ : List Ty) : Bool :=
  match ctorSort P c with
  | some s => dc.inv.contains s && !inList dc.data s θ && !dc.cmpCtor P c θ
  | none => false

/-- The types of the fields of a constructor. -/
def Decls.ft (c : Id) (θ : List Ty) : Option (List ST) :=
  if dc.skip P c θ then none else (fieldTysB P c θ).map (stA dc.E)

/-- The function `f` has the type in the type environment `tys` of its body, by a law or not. -/
def Decls.Has (O : Oracle) (law : Bool) (f : Id) (tys : List TypeBinding) (Ts : List ST) (U : ST) :
    Prop := ∃ s ∈ dc.sigs, s.f = f ∧ s.Ts = Ts ∧ s.U = U ∧ s.law = law ∧
      SameTys O tys (bind_types (tparamsOf P f) s.θ [])

/-- The rules of the check. -/
def Decls.rules (O : Oracle) : Rules where
  F := fieldShapes P
  FT := dc.ft P
  RepT g θ T := (g, θ, T) ∈ dc.reps
  Body := dc.Has P O false
  Law := dc.Has P O true
  CLaw c θ g Ts := (c, θ, g, Ts) ∈ dc.claws
  Con c θ := (c, θ) ∈ dc.cons
  Int f θ Ts U := (f, θ, Ts, U) ∈ dc.ints ∨ dc.uint f θ = some (Ts, U)
  Bnd tys _ ps Ts := partialFns P = false ∧ simpleA (O.resolve_all tys (param_types ps)) = true ∧
    (∀ t ∈ O.resolve_all tys (param_types ps), bndB dc.E dc.data dc.detV dc.qfn t = true) ∧
      Ts = stA dc.E (O.resolve_all tys (param_types ps))
  Ext _ := False
  Cap := ST.Plain
  Exp t Ts U := (t, Ts, U) ∈ dc.exps ∧ t.sels.all (fun s => !isRepB P s) = true
  Opaque := dc.opq = true
  Fn := dc.fn
  Cls := dc.eqv = true

/-- The types of the field `sel` in the constructors of a sort. -/
def Decls.fieldTs (s : Id) (θ : List Ty) (sel : Id) : List ST :=
  (ctors P).filterMap fun k =>
    if ctorSort P (ctorId k) = some s then
      match lookup_ctor (ctors P) (ctorId k), dc.ft P (ctorId k) θ with
      | .Ok (.Constructor _ _ fs), some Ts => fieldT fs Ts sel
      | _, _ => none
    else none

/-- The type of the field `sel`, when the constructors of the sort that have it agree. -/
def Decls.field (s : Id) (θ : List Ty) (sel : Id) : Option ST :=
  match dc.fieldTs P s θ sel with
  | T :: Ts => if Ts.all (·.same T) then some T else none
  | [] => none

/-- The field and the equivalence of a quotient. -/
def Decls.rep (s : Id) : Option (Id × Id) :=
  match (ctors P).find? fun k => ctorSort P (ctorId k) == some s with
  | some (.Constructor c _ [.Param sel _]) =>
    match sort_equality P c with
    | some g =>
      if allCtors P s fun d => sort_equality P d == some g &&
          match lookup_ctor (ctors P) d with
          | .Ok (.Constructor _ _ [.Param sel' _]) => sel == sel'
          | _ => false
      then some (sel, g) else none
    | none => none
  | _ => none

/-- The types of `f` at the type arguments `tps`, under the substitution `σ`. -/
def Decls.sigsAt (σ : List Param) (f : Id) (tps : List Ty) : List (List ST × ST) :=
  match lookup_fun (funs P) f with
  | .Ok _ =>
    if simpleA tps then
      dc.sigs.filterMap fun s =>
        if s.f = f ∧ tysBeq (subst_types σ tps) s.θ = true then some (s.Ts, s.U) else none
    else []
  | _ => []

/-- The entry of a list of triples. -/
def find3 {α : Type} (f : Id) (θ : List Ty) : List (Id × List Ty × α) → Option α
  | [] => none
  | (g, η, a) :: r => if f = g ∧ tysBeq θ η = true then some a else find3 f θ r

/-- The table of the bodies whose type parameters have the closed types that `σ` gives them, without
the templates. -/
def Decls.plainTable (σ : List Param) : Table where
  tg tps := erase_all (subst_types σ tps)
  ty t := stT dc.E (erase (subst_type σ t))
  csort := ctorSort P
  ceq := sort_equality P
  ft := dc.ft P
  cmp s θ := allCtors P s fun c => dc.cmpCtor P c θ
  field := dc.field P
  rep := Decls.rep P
  read := readB P
  sig := dc.sigsAt P σ
  con c θ := dc.cons.any fun p => c == p.1 && tysBeq θ p.2
  int f θ := (find3 f θ dc.ints).or (dc.uint f θ)
  claw c θ := find3 c θ dc.claws
  rept g θ T := dc.reps.any fun p => g == p.1 && tysBeq θ p.2.1 && T.same p.2.2
  inv c tps T :=
    match lookup_ctor (ctors P) c with
    | .Ok (.Constructor _ s _) =>
      match lookup_sort (sorts P) s with
      | .Ok (.Sort _ _ (some i) _) =>
        (dc.sigsAt P σ i tps).any fun s => ST.sameL s.1 [T] && isTruthy (some s.2)
      | _ => true
    | _ => true
  bnd _ ps :=
    let ts := subst_types σ (param_types ps)
    if !partialFns P && simpleA (param_types ps) && simpleA ts && ts.all (bndB dc.E dc.data dc.detV dc.qfn) then
      some (stA dc.E ts) else none
  ext _ := false
  cap := ST.plain
  opq := dc.opq

/-- The table that finds the instances of templates, of which `n` inside each other. -/
def Decls.tableN (σ : List Param) : Nat → Table
  | 0 => dc.plainTable P σ
  | n + 1 => { dc.plainTable P σ with
      exp := fun Γ e => expT (Decls.tableN σ n) Γ e (dc.exps.filter fun p => p.1.sels.all fun s => !isRepB P s) }

/-- The table of the bodies whose type parameters have the closed types that `σ` gives them. -/
def Decls.table (σ : List Param) : Table :=
  dc.tableN P σ (if dc.exps.isEmpty then 0 else dc.depth)

variable {P} {dc}

theorem find3_mem {α : Type} {f : Id} {θ : List Ty} {a : α} : ∀ {l : List (Id × List Ty × α)},
    find3 f θ l = some a → (f, θ, a) ∈ l
  | [], h => by cases h
  | (g, η, b) :: r, h => by
    rw [find3] at h
    split at h
    · next e => cases h; rw [e.1, tysBeq_eq _ _ e.2]; exact .head _
    · exact .tail _ (find3_mem h)

theorem stA_map : ∀ {ts : List Ty}, cmpA dc.E false ts = true → stA dc.E ts = (shapeA ts).map .sh
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [stA, shapeA, List.map_cons, stT_cmp h.1, stA_map h.2]

theorem ft_data {c s : Id} {θ : List Ty} (hc : ctorSort P c = some s) (h : (s, θ) ∈ dc.data)
    (hb : tysBeq θ θ = true) :
    dc.ft P c θ = (fieldTysB P c θ).map (stA dc.E) := by
  have : inList dc.data s θ = true := List.any_eq_true.2 ⟨_, h, by simp [hb]⟩
  simp [Decls.ft, Decls.skip, hc, this]

theorem cmpSort_ok {O : Oracle} {s : Id} {θ : List Ty}
    (h : (allCtors P s fun c => dc.cmpCtor P c θ) = true) : CmpSort (dc.rules P O) P s θ := by
  intro c hc
  have := allCtors_ok h hc
  have hk : dc.skip P c θ = false := by simp [Decls.skip, hc, this]
  simp only [Decls.cmpCtor, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, ?_⟩
  split at h2
  case h_2 => cases h2
  next ts hts =>
  exact ⟨shapeA ts, by simp [Decls.rules, fieldShapes, ← fieldTysB_eq, hts],
    by simp [Decls.rules, Decls.ft, hk, hts, stA_map h2]⟩

theorem field_ok {s : Id} {θ : List Ty} {sel : Id} {T : ST} (h : dc.field P s θ sel = some T)
    {c k : Id} {fs : List Param} {Ts : List ST} {U : ST} (hc : ctorSort P c = some s)
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs)) (hT : dc.ft P c θ = some Ts)
    (hU : fieldT fs Ts sel = some U) : U = T := by
  have hm : U ∈ dc.fieldTs P s θ sel := by
    obtain ⟨h1, h2⟩ := lookup_ctor_spec hk
    refine List.mem_filterMap.2 ⟨_, h1, ?_⟩
    simp only [h2, hc, hk, hT, ite_true, hU]
  unfold Decls.field at h
  split at h
  case h_2 => cases h
  next V Vs e =>
  split at h <;> cases h
  next ha =>
  rw [e] at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · rfl
  · exact ST.same_eq (List.all_eq_true.1 ha _ hm)

theorem rep_ok {s sel g : Id} (h : Decls.rep P s = some (sel, g)) : RepSel P s sel g := by
  unfold Decls.rep at h
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  split at h <;> cases h
  next ha =>
  intro c hc
  have := allCtors_ok ha hc
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, ?_⟩
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hc
  rw [hk] at h2 ⊢
  split at h2
  · next e => cases e; cases beq_iff_eq.1 h2; exact ⟨_, _, rfl⟩
  · cases h2

section
variable {O : Oracle} (hO : O.Sound) {xs : List Id} {θ : List Ty} {tys : List TypeBinding}
  (hs : SameTys O tys (bind_types xs θ []))
include hO hs

theorem substA_at (tps : List Ty) (h : simpleA tps = true) :
    O.resolve_all tys tps = subst_types (zip_params xs θ) tps := by
  rw [hs.all hO, ← substA_simple hO.toSoundRest _ tps h, env_subst_closed hO.toSoundRest]

theorem sigsAt_ok {f : Id} {tps : List Ty} {Ts : List ST} {U : ST}
    (h : (Ts, U) ∈ dc.sigsAt P (zip_params xs θ) f tps) : SigAt (dc.rules P O) P tys f tps Ts U := by
  unfold Decls.sigsAt at h
  split at h
  case h_2 => simp at h
  next fd hf =>
  split at h
  case isFalse => cases h
  next h1 =>
  obtain ⟨g, tparams, params, ptypes, r, body⟩ := fd
  obtain ⟨s, hm, h⟩ := List.mem_filterMap.1 h
  split at h <;> cases h
  next e =>
  have ht : tparamsOf P f = tparams := by simp [tparamsOf, hf]
  have hE : SameTys O (bind_types tparams tps tys) (bind_types tparams s.θ []) :=
    sameTys_bind hO (by
      rw [substA_at hO hs tps h1, tysBeq_eq _ _ e.2, resolveAll_nil hO.toSoundRest])
  refine ⟨_, _, _, _, _, _, hf, ?_⟩
  cases hl : s.law
  · exact .inl ⟨s, hm, e.1, rfl, rfl, hl, ht ▸ hE⟩
  · exact .inr ⟨s, hm, e.1, rfl, rfl, hl, ht ▸ hE⟩

theorem plainTable_sound : (dc.plainTable P (zip_params xs θ)).Sound (dc.rules P O) O P tys where
  tg tps := by
    rw [hs.tag hO, tag, Intended.soundRest_resolve_all_eq hO.toSoundRest,
      ← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
    rfl
  csort h := h
  ceq _ := rfl
  ft h := h
  cmp h := cmpSort_ok h
  field h _ _ _ _ _ hc hk hT hU := field_ok h hc hk hT hU
  rep h := rep_ok h
  read h := (readB_eq _).symm.trans h
  sig h := sigsAt_ok hO hs h
  con h := by
    obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, tysBeq_eq _ _ h.2]; exact hp
  int h := (Option.or_eq_some_iff.1 h).elim (fun h => .inl (find3_mem h)) fun h => .inr h.2
  claw h := find3_mem h
  rept h := by
    obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tysBeq_eq _ _ h.1.2, ST.same_eq h.2]; exact hp
  inv h := by
    intro k s fs n tparams i eq hk hl
    simp only [Decls.plainTable, hk, hl] at h
    obtain ⟨⟨Us, U⟩, hm, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at h
    obtain ⟨V, hV, hT⟩ := truthy_of h.2
    cases hV
    cases ST.sameL_eq h.1
    exact ⟨U, sigsAt_ok hO hs hm, hT⟩
  bnd {Γ ps Ts} h := by
    simp only [Decls.plainTable] at h
    split at h <;> cases h
    next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    simp only [Decls.rules, substA_at hO hs _ h.1.1.2]
    exact ⟨h.1.1.1, h.1.2, h.2, trivial⟩
  ext h := by cases h
  cap h := ST.plain_ok h
  exp h := by cases h
  opq h := by change dc.opq = false at h; simp [Decls.rules, h]

/-- The table of a program holds of the rules. -/
theorem table_sound : (dc.table P (zip_params xs θ)).Sound (dc.rules P O) O P tys := by
  have h : ∀ n, (dc.tableN P (zip_params xs θ) n).Sound (dc.rules P O) O P tys := by
    intro n
    have h0 := plainTable_sound (dc := dc) (P := P) hO hs
    induction n with
    | zero => exact h0
    | succ n ih =>
      exact ⟨h0.tg, h0.csort, h0.ceq, h0.ft, h0.cmp, h0.field, h0.rep, h0.read, h0.sig, h0.con,
        h0.int, h0.claw, h0.rept, h0.inv, h0.bnd, h0.ext, h0.cap,
        expT_sound ih fun h => List.mem_filter.1 h, h0.opq⟩
  exact h _

end

end

/-- The read `g` of a representation is the call of the read function `g`, or the selection of the
field `g` itself: `sel` is the field that it reads. -/
def ReadSel (P : Program) (g sel : Id) : Prop :=
  readFn P g = some sel ∨ readFn P g = none ∧ sel = g ∧ IsRep P g

/-- Decides `ReadSel`. -/
def readSelB (P : Program) (g : Id) : Option Id :=
  match readB P g with
  | some sel => some sel
  | none => if isRepB P g then some g else none

theorem readSelB_iff {P : Program} {g sel : Id} : readSelB P g = some sel ↔ ReadSel P g sel := by
  unfold readSelB ReadSel
  rw [readB_eq]
  cases readFn P g with
  | some s => simp
  | none =>
    by_cases h : IsRep P g
    · simp [isRepB_iff.mpr h, h, eq_comm]
    · have h' : isRepB P g = false := Bool.eq_false_iff.mpr fun h' => h (isRepB_iff.mp h')
      simp [h', h]

theorem readSel_unique {P : Program} {g a b : Id} (ha : ReadSel P g a) (hb : ReadSel P g b) : a = b := by
  rw [← readSelB_iff] at ha hb
  exact Option.some.inj (ha.symm.trans hb)

theorem readSel_of_readFn {P : Program} {g sel : Id} (h : readFn P g = some sel) : ReadSel P g sel :=
  .inl h

end Inox.Quotient
