/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms
public import Inox.Uniq
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Tables of guarded calls

The checker collects the calls that have values with the guards under which they do, thousands for a
large certificate. The guards are conjunctions that share most of their conjuncts:
`__smtx_typeof` reads each of them again, with the datatypes that its symbols name. `boolTab` gives
the answer once for each term that the guards are made of. `List.withoutP` drops the pairs that a
list has, and is compiled to a look up in a table (`withoutP_eq`).
-/

namespace Inox

open Smtm

/-- For terms, whether they are of the sort `Bool`. -/
abbrev BoolTab := @Std.HashMap SmtTerm Bool smtBEq _

/-- Whether `t` is of the sort `Bool`, from the table `m` where it has `t`, or the parts of `t` that
its connectives join. -/
def BoolTab.isBool (m : BoolTab) (t : SmtTerm) : Bool :=
  match m[t]? with
  | some b => b
  | none => match t with
    | .and x y => BoolTab.isBool m x && BoolTab.isBool m y
    | .not x => BoolTab.isBool m x
    | t => decide (__smtx_typeof t = .Bool)

/-- What the table `m` says is so. -/
def BoolTab.Ok (m : BoolTab) : Prop := ∀ (t : SmtTerm) (b : Bool), m[t]? = some b → b = decide (__smtx_typeof t = .Bool)

theorem isBool_and (x y : SmtTerm) : decide (__smtx_typeof (.and x y) = .Bool) =
    (decide (__smtx_typeof x = .Bool) && decide (__smtx_typeof y = .Bool)) := by
  simp only [__smtx_typeof]
  by_cases hx : __smtx_typeof x = .Bool <;> by_cases hy : __smtx_typeof y = .Bool <;>
    simp [SmtEval.native_ite, native_Teq, hx, hy]

theorem isBool_not (x : SmtTerm) : decide (__smtx_typeof (.not x) = .Bool) =
    decide (__smtx_typeof x = .Bool) := by
  simp only [__smtx_typeof]
  by_cases hx : __smtx_typeof x = .Bool <;> simp [SmtEval.native_ite, native_Teq, hx]

theorem BoolTab.Ok.isBool {m : BoolTab} (h : m.Ok) (t : SmtTerm) :
    m.isBool t = decide (__smtx_typeof t = .Bool) := by
  fun_induction BoolTab.isBool m t with
  | case1 t b hb => exact h t b hb
  | case2 x y _ ihx ihy => rw [ihx, ihy, isBool_and]
  | case3 x _ ih => rw [ih, isBool_not]
  | case4 => rfl

theorem BoolTab.Ok.insert {m : BoolTab} (h : m.Ok) {t : SmtTerm} {b : Bool}
    (hb : b = decide (__smtx_typeof t = .Bool)) : BoolTab.Ok (m.insert t b) := by
  intro u v hu
  rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _
    (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)] at hu
  split at hu
  · next he =>
    cases hu
    rw [← (smtBEq_iff _ _).mp he, hb]
  · exact h u v hu

/-- Whether `t` is a conjunction. -/
def isAnd : SmtTerm → Bool
  | .and _ _ => true
  | _ => false

/-- Whether `t` is of the sort `Bool`, and the table `m` with `t` and the parts that its connectives
join. A conjunction that the table has isn't read again: the guards of the calls of a block are mostly
longer by a conjunct than those of the blocks around it. The conjunctions at the right of others are
read without the table (`look`), as the hash of each reads all of its conjuncts. -/
def BoolTab.read (look : Bool) (t : SmtTerm) (m : BoolTab) : Bool × BoolTab :=
  match if look then m[t]? else none with
  | some b => (b, m)
  | none => match t with
    | .and x y =>
      let p := BoolTab.read true x m
      let q := BoolTab.read (!isAnd y) y p.2
      let b := p.1 && q.1
      (b, if look then q.2.insert (.and x y) b else q.2)
    | .not x => BoolTab.read true x m
    | t =>
      let b := decide (__smtx_typeof t = .Bool)
      (b, m.insert t b)

theorem BoolTab.Ok.read (look : Bool) (t : SmtTerm) (m : BoolTab) : m.Ok →
    (BoolTab.read look t m).1 = decide (__smtx_typeof t = .Bool) ∧ (BoolTab.read look t m).2.Ok := by
  fun_induction BoolTab.read look t m with
  | case1 t m look b hb =>
    refine fun h => ⟨h t b ?_, h⟩
    cases look
    simp_all
  | case2 look m x y p q b _ ihx ihy =>
    intro h
    obtain ⟨hx, hp⟩ := ihx h
    obtain ⟨hy, hq⟩ := ihy hp
    have hb : b = decide (__smtx_typeof (.and x y) = .Bool) := by rw [isBool_and, ← hx, ← hy]
    refine ⟨hb, ?_⟩
    cases look
    · exact hq
    · exact hq.insert hb
  | case3 look m x _ ih => rw [isBool_not]; exact ih
  | case4 => exact fun h => ⟨rfl, h.insert rfl⟩

/-- The table `m` with the term `t` and the parts that its connectives join. -/
def BoolTab.add (t : SmtTerm) (m : BoolTab) : BoolTab := (BoolTab.read true t m).2

theorem BoolTab.Ok.add (t : SmtTerm) (m : BoolTab) (h : m.Ok) : (BoolTab.add t m).Ok :=
  (BoolTab.Ok.read true t m h).2

/-- The table of the terms `ts`. -/
def boolTab (ts : List SmtTerm) : BoolTab := ts.foldl (fun m t => BoolTab.add t m) ∅

theorem boolTab_isBool (ts : List SmtTerm) (t : SmtTerm) :
    (boolTab ts).isBool t = decide (__smtx_typeof t = .Bool) := by
  suffices key : ∀ (ts : List SmtTerm) (m : BoolTab), m.Ok →
      BoolTab.Ok (ts.foldl (fun m t => BoolTab.add t m) m) from
    (key ts ∅ fun t b h => by simp at h).isBool t
  intro ts
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih => exact fun m h => ih _ (BoolTab.Ok.add t m h)

/-- The pairs of terms `xs` that `J` doesn't have. -/
@[reducible] def _root_.List.withoutP (xs J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  xs.filter fun q => !J.contains q

/-- `List.withoutP`, by hashing. -/
def withoutPH (xs J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if xs.isEmpty then [] else
    letI : BEq (SmtTerm × SmtTerm) := @instBEqProd _ _ smtBEq smtBEq
    let s := Std.HashSet.ofList J
    xs.filter fun q => !s.contains q

@[csimp] theorem withoutP_eq : @List.withoutP = @withoutPH := by
  funext xs J
  unfold List.withoutP withoutPH
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · have hl : @LawfulBEq (SmtTerm × SmtTerm) (@instBEqProd _ _ smtBEq smtBEq) := by
      let := smtBEq; have := smtBEq_lawful; infer_instance
    refine List.filter_congr fun q _ => congrArg _ (Bool.eq_iff_iff.mpr ?_)
    rw [@Std.HashSet.contains_ofList _ (@instBEqProd _ _ smtBEq smtBEq) _
      (@instEquivBEqOfLawfulBEq _ (@instBEqProd _ _ smtBEq smtBEq) hl)
      (@instLawfulHashableOfLawfulBEq _ (@instBEqProd _ _ smtBEq smtBEq) _ hl)]
    exact List.contains_iff_mem.trans
      (@List.contains_iff_mem _ (@instBEqProd _ _ smtBEq smtBEq) hl _ _).symm

end Inox
