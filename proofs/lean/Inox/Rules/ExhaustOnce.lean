/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Fields
public import Inox.TypeOf
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The constructors of the terms that testers are applied to, by hashing

`exhaustClauses` takes each term that a tester is applied to once. The clauses of a large certificate
apply thousands of testers, and to compare two of them compares the declarations of their datatypes.
`exhaustClausesOnce` looks them up in a table, compares the pointers of their parts first, and reads the
parts that the clauses have in common once (`exhaustClauses_eq_once`).
-/

namespace Inox.Bridge

open SmtEval
open Smtm
open Inox.Semantics

/-- Equality of what `testedIn` gives, which compares pointers first. -/
@[instance_reducible] def testedBEq : BEq (native_String × SmtDatatypeDecl × SmtTerm) :=
  ⟨fun a b => @BEq.beq _ smtBEq (.Apply (.DtTester a.1 a.2.1 0) a.2.2) (.Apply (.DtTester b.1 b.2.1 0) b.2.2)⟩

theorem testedBEq_lawful : @LawfulBEq _ testedBEq := by
  let := testedBEq
  have key : ∀ a b : native_String × SmtDatatypeDecl × SmtTerm, (a == b) = true ↔ a = b := by
    intro (a, a1, a2) (b, b1, b2)
    refine (smtBEq_iff _ _).trans ?_
    simp [and_assoc]
  exact { eq_of_beq := fun h => (key _ _).mp h, rfl := (key _ _).mpr rfl }

/-- The hash of what `testedIn` gives, by the name of the datatype and the term. -/
@[instance_reducible] def testedHash : Hashable (native_String × SmtDatatypeDecl × SmtTerm) :=
  ⟨fun a => mixHash (hash a.1) (smtHash a.2.2)⟩

/-- What testers are applied to in the terms read so far: `out`, the last one first, with a table of
it, and the terms that have been read. -/
structure Tested where
  tab : @Std.HashSet _ testedBEq testedHash := ∅
  read : @Std.HashSet SmtTerm smtBEq _ := ∅
  out : List (native_String × SmtDatatypeDecl × SmtTerm) := []

/-- `s` with `a`. -/
def Tested.add (s : Tested) (a : native_String × SmtDatatypeDecl × SmtTerm) : Tested :=
  if s.tab.contains a then s else { s with tab := s.tab.insert a, out := a :: s.out }

/-- `s`, where `t` has been read. -/
def Tested.mark (s : Tested) (t : SmtTerm) : Tested := { s with read := s.read.insert t }

/-- `s` with what testers are applied to in `t`, whose parts that have been read aren't read again. -/
def Tested.addAll (t : SmtTerm) (s : Tested) : Tested :=
  if s.read.contains t then s else match t with
    | .Apply (.DtTester n dd i) x => (Tested.addAll x (s.add (n, dd, x))).mark (.Apply (.DtTester n dd i) x)
    | .Apply f a => (Tested.addAll a (Tested.addAll f s)).mark (.Apply f a)
    | .and x y => (Tested.addAll y (Tested.addAll x s)).mark (.and x y)
    | .or x y => (Tested.addAll y (Tested.addAll x s)).mark (.or x y)
    | .imp x y => (Tested.addAll y (Tested.addAll x s)).mark (.imp x y)
    | .eq x y => (Tested.addAll y (Tested.addAll x s)).mark (.eq x y)
    | .not x => (Tested.addAll x s).mark (.not x)
    | .ite c a b => (Tested.addAll b (Tested.addAll a (Tested.addAll c s))).mark (.ite c a b)
    | _ => s

/-- The elements of `ts` that `acc` doesn't have, each once, before `acc`, the last one first. -/
def insertAll {α : Type} [DecidableEq α] (acc ts : List α) : List α :=
  ts.foldl (fun acc t => if t ∈ acc then acc else t :: acc) acc

section
variable {α : Type} [DecidableEq α]

theorem insertAll_append (acc ts us : List α) :
    insertAll acc (ts ++ us) = insertAll (insertAll acc ts) us := List.foldl_append

theorem mem_insertAll : ∀ {ts acc : List α} {x : α}, x ∈ insertAll acc ts ↔ x ∈ acc ∨ x ∈ ts
  | [], _, _ => by simp [insertAll]
  | t :: ts, acc, x => by
    refine (@mem_insertAll ts (if t ∈ acc then acc else t :: acc) x).trans ?_
    by_cases ht : t ∈ acc
    · simp only [ht, ite_true, List.mem_cons]
      exact ⟨fun h => h.imp id .inr, fun h => h.elim .inl fun h => h.elim (fun e => .inl (by rwa [e])) .inr⟩
    · simp only [ht, ite_false, List.mem_cons]
      tauto

theorem insertAll_of_subset : ∀ {ts acc : List α}, (∀ x ∈ ts, x ∈ acc) → insertAll acc ts = acc
  | [], _, _ => rfl
  | t :: ts, acc, h => by
    rw [insertAll, List.foldl_cons, ite_eq_left (h t List.mem_cons_self)]
    exact insertAll_of_subset fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem eraseDups_loop_insertAll [BEq α] [LawfulBEq α] : ∀ (ts acc : List α),
    List.eraseDupsBy.loop (· == ·) ts acc = (insertAll acc ts).reverse
  | [], _ => rfl
  | t :: ts, acc => by
    rw [List.eraseDupsBy.loop, insertAll, List.foldl_cons]
    by_cases ht : t ∈ acc
    · rw [ite_eq_left ht, show acc.any (t == ·) = true from List.any_eq_true.mpr ⟨t, ht, beq_self_eq_true t⟩]
      exact eraseDups_loop_insertAll ts acc
    · rw [ite_eq_right ht, show acc.any (t == ·) = false from by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
        exact ht (eq_of_beq he ▸ hx)]
      exact eraseDups_loop_insertAll ts (t :: acc)

end

/-- The table of `s` has what `s` has, which is all that testers are applied to in the terms read. -/
structure Tested.Ok (s : Tested) : Prop where
  tab : ∀ a, s.tab.contains a = true ↔ a ∈ s.out
  read : ∀ t, s.read.contains t = true → ∀ a ∈ testedIn t, a ∈ s.out

theorem Tested.Ok.add {s : Tested} (h : s.Ok) (a : native_String × SmtDatatypeDecl × SmtTerm) :
    (s.add a).Ok ∧ (s.add a).out = insertAll s.out [a] := by
  unfold Tested.add
  split
  · next ha => exact ⟨h, (insertAll_of_subset (by simpa using (h.tab a).mp ha)).symm⟩
  · next ha =>
    have ha' : a ∉ s.out := fun hm => ha ((h.tab a).mpr hm)
    refine ⟨⟨fun b => ?_, fun t ht b hb => List.mem_cons_of_mem _ (h.read t ht b hb)⟩, ?_⟩
    · rw [@Std.HashSet.contains_insert _ testedBEq testedHash _
          (@instEquivBEqOfLawfulBEq _ testedBEq testedBEq_lawful)
          (@instLawfulHashableOfLawfulBEq _ testedBEq testedHash testedBEq_lawful),
        Bool.or_eq_true, h.tab, List.mem_cons]
      exact or_congr_left ((@beq_iff_eq _ testedBEq testedBEq_lawful a b).trans eq_comm)
    · simp [insertAll, ha']

/-- `s'` is `s` with `testedIn t`. -/
def Tested.Has (s : Tested) (l : List (native_String × SmtDatatypeDecl × SmtTerm)) (s' : Tested) : Prop :=
  s'.Ok ∧ s'.out = insertAll s.out l

theorem Tested.Has.trans {s s' s'' : Tested} {l l' : List (native_String × SmtDatatypeDecl × SmtTerm)}
    (h : s.Has l s') (h' : s'.Has l' s'') : s.Has (l ++ l') s'' :=
  ⟨h'.1, by rw [h'.2, h.2, insertAll_append]⟩

theorem Tested.Has.read {s s' : Tested} {t : SmtTerm} (h : s.Has (testedIn t) s') :
    s.Has (testedIn t) (s'.mark t) := by
  refine ⟨⟨h.1.tab, fun u hu a ha => ?_⟩, h.2⟩
  rw [Tested.mark, @Std.HashSet.contains_insert _ smtBEq _ _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful), Bool.or_eq_true] at hu
  rcases hu with hu | hu
  · have hu : t = u := (smtBEq_iff _ _).mp hu
    subst hu
    show a ∈ s'.out
    rw [h.2]
    exact mem_insertAll.mpr (.inr ha)
  · exact h.1.read u hu a ha

theorem Tested.Ok.addAll (t : SmtTerm) (s : Tested) : s.Ok → s.Has (testedIn t) (Tested.addAll t s) := by
  have two {x y : SmtTerm} {s : Tested} (hx : s.Ok → s.Has (testedIn x) (Tested.addAll x s))
      (hy : (Tested.addAll x s).Ok →
        (Tested.addAll x s).Has (testedIn y) (Tested.addAll y (Tested.addAll x s))) (h : s.Ok) :
      s.Has (testedIn x ++ testedIn y) (Tested.addAll y (Tested.addAll x s)) := (hx h).trans (hy (hx h).1)
  fun_induction Tested.addAll t s with
  | case1 t s ht => exact fun h => ⟨h, (insertAll_of_subset (h.read t ht)).symm⟩
  | case2 s n dd i x _ ih =>
    exact fun h => Has.read (t := .Apply (.DtTester n dd i) x) (Has.trans (l := [(n, dd, x)]) (h.add _) (ih (h.add _).1))
  | case3 s f a hf _ ihf iha =>
    intro h
    refine Has.read ?_
    rw [testedIn.eq_2 _ _ hf]
    exact two ihf iha h
  | case4 s x y _ ihx ihy | case5 s x y _ ihx ihy | case6 s x y _ ihx ihy | case7 s x y _ ihx ihy =>
    exact fun h => Has.read (two ihx ihy h)
  | case8 s x _ ih => exact fun h => Has.read (ih h)
  | case9 s c a b _ ihc iha ihb =>
    exact fun h => Has.read ((two ihc iha h).trans (ihb (two ihc iha h).1))
  | case10 t s _ h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact fun h => ⟨h, by rw [show testedIn t = [] by unfold testedIn; split <;> first | rfl | exact (h1 _ _ _ _ rfl).elim | simp_all]; rfl⟩

/-- `exhaustClauses`, reading the parts that the terms have in common once. -/
def exhaustClausesOnce (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  (ts.foldl (fun s t => Tested.addAll t s) {}).out.reverse.filterMap fun (s, dd, x) =>
    match D.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
    | some d =>
      if __smtx_typeof x = .Datatype s dd then some (exhaustOr s dd x (List.range d.ctors.length))
      else none
    | none => none

theorem Tested.foldl_has : ∀ (ts : List SmtTerm) (s : Tested), s.Ok →
    s.Has (ts.flatMap testedIn) (ts.foldl (fun s t => Tested.addAll t s) s)
  | [], _, h => ⟨h, rfl⟩
  | t :: ts, _, h => (h.addAll t).trans (Tested.foldl_has ts _ (h.addAll t).1)

@[csimp] theorem exhaustClauses_eq_once : @exhaustClauses = @exhaustClausesOnce := by
  funext D ts
  have h0 : ({} : Tested).Ok := ⟨fun a => by simp, fun t ht => by simp at ht⟩
  rw [exhaustClausesOnce, (Tested.foldl_has ts {} h0).2, show ({} : Tested).out = [] from rfl,
    ← eraseDups_loop_insertAll (ts.flatMap testedIn) [], exhaustClauses, List.eraseDups, List.eraseDupsBy]
  rfl

end Inox.Bridge
