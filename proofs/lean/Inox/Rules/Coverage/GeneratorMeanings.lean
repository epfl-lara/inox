/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorClash
public import Inox.Rules.Coverage.GeneratorPrinted

@[expose] public section

/-!
# The conditions of the paths, as the checker reads them

`bodySites_reach` (`GeneratorReach.lean`) gives each call that a template emits a `Reach` derivation under
the source conditions whose generated forms define the blockers on its path (`PathLits`, `Origin`). The check
reads these conditions by their values (`red`) under the literals of the blocker, which its definition
`(= b (and g c))` gives of the generated condition `c`. This file links the two where the generator keeps the
structure of a condition (`Keep`): `rec` gives back the condition itself (`rec_keep`), and the literals of
the generated forms give the source conditions their values (`Dec`, `dec_of_pathLits`). `dec_of_under` does it
under the literals that the check makes of the blocker, following the definitions that the certificate prints
(`PrintedAs`), and `site_red` puts it together for a site, with its call the plain source call where the
generator keeps the arguments (`site_call_keep`).

Where `rec` replaces a condition by a fresh Boolean symbol (a conjunction, a disjunction, an `ite` or an
implication that mentions calls), the literals of the blocker are about that symbol, whose meaning the checker
doesn't put back (`bindsOf` leaves out the Boolean constants): the eighth gap of `accepted-rules.md`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-! ## Terms without marks -/

/-- No subterm of `t` is the mark of an assumption or of a let. -/
inductive Unmarked : SmtTerm → Prop
  | mk {t : SmtTerm} : markOf t = none → (∀ a ∈ argsOf t, Unmarked a) → Unmarked t

theorem withArgsOf_argsOf (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

theorem plainOf_unmarked : ∀ {t : SmtTerm}, Unmarked t → plainOf t = t
  | t, .mk hm ha => by
    rw [plainOf_none hm]
    have : (argsOf t).map plainOf = argsOf t := by
      conv => rhs; rw [← List.map_id (argsOf t)]
      exact List.map_congr_left fun a h => plainOf_unmarked (ha a h)
    rw [this, withArgsOf_argsOf]
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-! ## The conditions that the generator gives back -/

/-- What `m` gives, whatever the state. -/
def Ret {α : Type} (m : G α) (a : α) : Prop := ∀ st, (m st).1 = a

theorem ret_pure {α : Type} (a : α) : Ret (pure a : G α) a := fun _ => rfl

theorem ret_bind {α β : Type} {m : G α} {f : α → G β} {a : α} {b : β} (hm : Ret m a) (hf : Ret (f a) b) :
    Ret (m >>= f) b := fun st => by
  show (f (m st).1 (m st).2).1 = b
  rw [hm st]; exact hf _

theorem ret_seq {α β : Type} {m : G α} {f : α → G β} {b : β} (hf : ∀ a, Ret (f a) b) : Ret (m >>= f) b :=
  fun _ => hf _ _

theorem ret_mapM {f : SmtTerm → G SmtTerm} : ∀ {l : List SmtTerm}, (∀ a ∈ l, Ret (f a) a) → Ret (l.mapM f) l
  | [], _ => ret_pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ret_bind (h a (by simp)) (ret_bind (ret_mapM fun a ha => h a (by simp [ha])) (ret_pure _))

/-- The operators that `rec` walks by `recOp`: not negations, nor so quantifiers, which `recForall` encodes by
their instances, nor existentials, which are special. -/
def opCase : SmtTerm → Bool
  | .not _ | .imp _ _ | .and _ _ | .or _ _ | .ite _ _ _ | .exists _ _ _ => false
  | _ => true

/-- The conditions that `rec`, with the facts `fs`, gives back as they are: operators (`recOp`), calls
among them, of such arguments; negations; and the simple `ite`, conjunctions, disjunctions and implications
that `andC`, `orC` and `impliesC` rebuild as they are. -/
inductive Keep (o : Ops) (fs : List SmtTerm) : SmtTerm → Prop
  | op {e : SmtTerm} : o.special e = false → assumeOf e = none → letOf e = none → opCase e = true →
      Plainly o e → (∀ a ∈ argsOf e, Keep o fs a) → Keep o fs e
  | not {x : SmtTerm} : o.special (.not x) = false → isForall (.not x) = false → Keep o fs x → Keep o fs (.not x)
  | ite {c a b : SmtTerm} : o.special (.ite c a b) = false → assumeOf (.ite c a b) = none →
      letOf (.ite c a b) = none → isSimple o fs (.ite c a b) = true → Keep o fs (.ite c a b)
  | and {x y : SmtTerm} : o.special (.and x y) = false →
      (simpleGroups o fs (andParts (.and x y)) conjunctsF).map andC = [.and x y] →
      andOf (andParts (.and x y)) = .and x y → Keep o fs (.and x y)
  | or {x y : SmtTerm} : o.special (.or x y) = false →
      (simpleGroups o fs (orParts (.or x y)) negatedF).map orC = [.or x y] →
      orOf (orParts (.or x y)) = .or x y → Keep o fs (.or x y)
  | imp {l r : SmtTerm} : o.special (.imp l r) = false → isSimple o fs (.imp l r) = true → Keep o fs l →
      Keep o fs r → impliesC 1000 l r = .imp l r → Keep o fs (.imp l r)

theorem ret_recOp {o : Ops} {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (h : ∀ a ∈ argsOf e, Ret (r a) a) : Ret (recOp o r p fs e) e := by
  unfold recOp mapArgsM
  refine ret_bind (ret_bind (ret_mapM h) (ret_pure _)) ?_
  rw [withArgsOf_argsOf]
  split
  · split
    · exact ret_pure _
    · split
      · exact ret_seq fun _ => ret_pure _
      · exact ret_pure _
  · exact ret_pure _

theorem ret_outside (e : SmtTerm) : Ret (do G.outside e; pure e : G SmtTerm) e := ret_seq fun _ => ret_pure _

/-- The floor gives back a term without calls. -/
theorem ret_floor {o : Ops} {e : SmtTerm} (h : NoCall o e) (T : SmtType) : Ret (G.floor o e T) e := by
  unfold G.floor
  rw [callFree_of_noCall e h]
  exact ret_seq fun _ => ret_pure _

/-- What a source without calls, or with the fuel that it needs (`Out`), has to be given back. -/
abbrev Fuelled (o : Ops) (x : SmtTerm) (n : Nat) : Prop := (∀ s, ¬ CallIn o x s) ∨ termSize x < n

theorem Fuelled.arg {o : Ops} {x a : SmtTerm} {n : Nat} (h : Fuelled o x (n + 1)) (ha : a ∈ argsOf x) :
    Fuelled o a n :=
  h.imp (fun h s hs => h s (.arg ha hs)) fun h => by have := termSize_arg ha; omega

/-- **The generator gives back the conditions that it keeps**, where they have no calls or it has the fuel. -/
theorem rec_keep {o : Ops} {fs : List SmtTerm} {x : SmtTerm} (h : Keep o fs x) :
    ∀ n p pol, Fuelled o x n → Ret (rec o n p fs x pol) x := by
  induction h with
  | @op e hs ha hl hc hpl _ ih =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ha, hl]
      have hq := hpl.1
      split
      all_goals try simp only [hq]
      all_goals try rw [recTail_plain hpl]
      all_goals first
        | (simp [opCase] at hc; done)
        | exact ret_recOp fun a h => ih a h n p none (hf.arg h)
  | @not x hs hfa _ ih =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hfa]
      exact ret_bind (ih n p _ (hf.arg (by simp [argsOf]))) (ret_pure _)
  | @ite c a b hs ha hl hsim =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ha, hl, hsim]
      exact ret_pure _
  | @and x y hs hg hof =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.and x y) = none := rfl
      have hl : letOf (.and x y) = none := rfl
      simp only [ha, hl]
      cases n with
      | zero =>
        rw [recAnd]; rw [hof]
        exact ret_floor (hf.resolve_right (by simp only [termSize_and]; have := termSize_pos x; omega)) _
      | succ n => rw [recAnd]; simp only [hg]; exact ret_pure _
  | @or x y hs hg hof =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.or x y) = none := rfl
      have hl : letOf (.or x y) = none := rfl
      simp only [ha, hl]
      cases n with
      | zero =>
        rw [recOr]; rw [hof]
        exact ret_floor (hf.resolve_right (by simp only [termSize_or]; have := termSize_pos x; omega)) _
      | succ n => rw [recOr]; simp only [hg]; exact ret_pure _
  | @imp l r hs hsim _ _ hi ihl ihr =>
    intro n p pol hf
    cases n with
    | zero => rw [rec]; exact ret_floor (hf.resolve_right (by omega)) _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.imp l r) = none := rfl
      have hl : letOf (.imp l r) = none := rfl
      simp only [ha, hl, hsim, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ret_bind (ihl n p none (hf.arg (by simp [argsOf]))) (ret_bind (ihr n p none (hf.arg (by simp [argsOf]))) ?_)
      rw [hi]; exact ret_pure _

/-- What the generator made of a condition that it keeps is that condition. -/
theorem out_keep {o : Ops} {x c : SmtTerm} (h : ∀ fs, Keep o fs x) (ho : Out o x c) : c = x := by
  obtain ⟨n, p, fs, pol, st, hf, rfl⟩ := ho
  exact rec_keep (h fs) n p pol hf st

/-! ## The values of the source conditions on a path -/

/-- The literals `K`, where the generated condition `c` holds, give the source conditions `extra` their values. -/
def Linked (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm) (c : SmtTerm) (extra : List (SmtTerm × Bool)) : Prop :=
  Holds K (w c) → ∀ l ∈ extra, Dec K (w (plainOf l.1)) l.2

/-- `Linked`, for the source conditions among `L` only, where the generated condition holds under `K` and the
values are under `K'`. -/
def LinkedInTo (K K' : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm) (L : List (SmtTerm × Bool)) (c : SmtTerm)
    (extra : List (SmtTerm × Bool)) : Prop :=
  Holds K (w c) → ∀ l ∈ extra, l ∈ L → Dec K' (w (plainOf l.1)) l.2

/-- `Linked`, for the source conditions among `L` only. -/
def LinkedIn (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm) (L : List (SmtTerm × Bool)) (c : SmtTerm)
    (extra : List (SmtTerm × Bool)) : Prop :=
  LinkedInTo K K w L c extra

theorem LinkedIn.to {K K' : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm} {L : List (SmtTerm × Bool)}
    {c : SmtTerm} {extra : List (SmtTerm × Bool)} (h : LinkedIn K w L c extra) (hK : ∀ l ∈ K, l ∈ K') :
    LinkedInTo K K' w L c extra :=
  fun hc l hl hu => (h hc l hl hu).mono hK

theorem Linked.linkedIn {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm} {c : SmtTerm}
    {extra : List (SmtTerm × Bool)} (h : Linked K w c extra) (L : List (SmtTerm × Bool)) : LinkedIn K w L c extra :=
  fun hc l hl _ => h hc l hl

section
variable {o : Ops} {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm}

/-- The condition of an `ite` that the generator keeps, where it holds. -/
theorem linked_pos {x c : SmtTerm} (hx : ∀ fs, Keep o fs x) (hu : Unmarked x) (ho : Out o x c) :
    Linked K w c [(x, true)] := by
  intro h l hl
  simp only [List.mem_singleton] at hl; subst hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked hu]; exact h.dec

/-- The condition of an `ite` that the generator keeps, where its negation holds. -/
theorem linked_neg (hF : NoFalse K) (hw : Homo w) {x c : SmtTerm} (hx : ∀ fs, Keep o fs x) (hu : Unmarked x)
    (hn : negClear 1000 x = true) (ho : Out o x c) : Linked K w (notC c) [(x, false)] := by
  intro h l hl
  simp only [List.mem_singleton] at hl; subst hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked hu]; exact dec_of_holds_notC hF hw hn h

/-- The condition of an `ite` that the generator keeps, where its negation holds, under the literals and the
conditions that their negations give (`withNeg`): where `negate` doesn't build a disjunction of which neither side
has a value (`negClear`), or builds one that the check reads back (`negBack`). -/
theorem linked_neg_to (hF : NoFalse K) (hw : Homo w) {x c : SmtTerm} (hx : ∀ fs, Keep o fs x) (hu : Unmarked x)
    (hn : (negClear 1000 x || negBack x) = true) (ho : Out o x c) (L : List (SmtTerm × Bool)) :
    LinkedInTo K (withNeg K) w L (notC c) [(x, false)] := by
  intro h l hl _
  simp only [List.mem_singleton] at hl; subst hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked hu]; exact dec_of_holds_notC_withNeg hF hw hn h

/-- A group of operands of a conjunction that the generator keeps, where it holds. -/
theorem linked_andG (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (hx : ∀ fs, Keep o fs (andC g)) (hu : ∀ q ∈ g, Unmarked q) (ho : Out o (andC g) x') :
    Linked K w x' (g.map (·, true)) := by
  intro h l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked (hu q hq)]; exact dec_of_holds_andC hF hw h q hq

theorem holds_negate_of_orC (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} (h : Holds K (w (notC (orC g)))) :
    ∀ q ∈ g, orFlat q = [q] → q ≠ .Boolean false →
      Holds K (w (negate 1000 q)) ∨ Holds K (w (negate 999 q)) := fun q hq hf =>
  holds_negate_of_orC_flat hF hw h q (List.mem_flatMap.mpr ⟨q, hq, by simp [hf]⟩)

/-- A group of operands of a disjunction that the generator keeps, where its negation holds: each operand is
false, and where it is a negation `(not y)`, `y` is true. -/
theorem linked_orG (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (hx : ∀ fs, Keep o fs (orC g))
    (hq : ∀ q ∈ g, Unmarked q ∧ orFlat q = [q] ∧ q ≠ .Boolean false ∧ negClear 1000 q = true ∧
      negClear 999 q = true)
    (ho : Out o (orC g) x') : Linked K w (notC x') (g.flatMap orLits) := by
  intro h l hl
  rw [out_keep hx ho] at h
  obtain ⟨q, hqg, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨hu, hf, h0, hn1, hn2⟩ := hq q hqg
  have hneg := holds_negate_of_orC hF hw h q hqg hf h0
  unfold orLits at hl
  simp only [List.mem_cons] at hl
  rcases hl with rfl | hl
  · rw [plainOf_unmarked hu]
    rcases hneg with h | h
    · exact dec_of_holds_negate hF hw 1000 q hn1 h
    · exact dec_of_holds_negate hF hw 999 q hn2 h
  · split at hl
    · next y =>
      simp only [List.mem_singleton] at hl; subst hl
      have hy : Unmarked y := by cases hu with | mk _ ha => exact ha y (by simp [argsOf])
      rw [plainOf_unmarked hy]
      rcases hneg with h | h <;>
      · simp only [negate] at h; exact h.dec
    · simp at hl

/-- The negations of `x` that the blockers of a disjunction state are read by the check. -/
def NegOk (x : SmtTerm) : Prop := negClear 1000 x = true ∧ negClear 999 x = true

/-- What the check asks of a literal `l` that a place is under: its condition kept, with no marks, and so as the
only operand of a conjunction where it is true, or of a disjunction where it is false, where its negation and
those of the operands that `orC` reads of it are read by the check (`neg`, `negClear`). -/
def KeptLit (o : Ops) (neg : SmtTerm → Bool) (l : SmtTerm × Bool) : Prop :=
  (∀ fs, Keep o fs l.1) ∧ Unmarked l.1 ∧ (l.2 = true → ∀ fs, Keep o fs (andC [l.1])) ∧
    (l.2 = false → neg l.1 = true ∧ (∀ x ∈ orFlat l.1, NegOk x ∧ ∀ z ∈ orFlat x, NegOk z) ∧
      ∀ fs, Keep o fs (orC [l.1]))

theorem plainly_bool (hO : Hyp o) (b : Bool) : Plainly o (.Boolean b) := by
  refine ⟨?_, hO.noQuotArg _, hO.noClass _, hO.noInv _, hO.truth_of_app fun _ _ h => by cases h⟩
  cases h : o.quotEq (.Boolean b)
  · rfl
  · obtain ⟨_, _, h'⟩ := hO.quotEqEq _ h; cases h'

theorem keep_bool (hO : Hyp o) (b : Bool) (fs : List SmtTerm) : Keep o fs (.Boolean b) :=
  .op (hO.specialBool b) rfl rfl rfl (plainly_bool hO b) (by simp [argsOf])

theorem orC_not (y : SmtTerm) : orC [.not y] = .not y := by
  rw [orC_eq]
  have : simpler (.Boolean false) (.Boolean true) ([SmtTerm.not y].flatMap orFlat) = [.not y] := by
    simp [simpler, orFlat, List.eraseDups_cons]
  rw [this]

theorem mem_orLits {q : SmtTerm} {l : SmtTerm × Bool} (h : l ∈ orLits q) :
    l = (q, false) ∨ ∃ y, q = .not y ∧ l = (y, true) := by
  unfold orLits at h
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · exact .inl rfl
  · split at h
    · next y => simp only [List.mem_singleton] at h; exact .inr ⟨y, rfl, h⟩
    · simp at h

theorem dec_false_of_orFlat (hw : Homo w) {q : SmtTerm} (h : ∀ x ∈ orFlat q, Dec K (w x) false) :
    Dec K (w q) false := by
  by_cases hor : ∃ a b, q = .or a b
  · obtain ⟨a, b, rfl⟩ := hor
    exact of_orParts (P := fun t => Dec K (w t) false) (fun a b ha hb => by rw [hw.or]; exact .orF ha hb)
      (by rw [hw.bool]; exact .lit false) h
  · have : orFlat q = [q] := by
      unfold orFlat; split
      · exact absurd ⟨_, _, rfl⟩ hor
      · rfl
    exact h q (by rw [this]; simp)

/-- Where the negation of what `orC` makes of `g` holds, each literal of an operand has its value. -/
theorem dec_false_of_negH (hF : NoFalse K) (hw : Homo w) {x : SmtTerm} (hx : NegOk x)
    (h : Holds K (w (negate 1000 x)) ∨ Holds K (w (negate 999 x))) : Dec K (w x) false := by
  rcases h with h' | h'
  · exact dec_of_holds_negate hF hw 1000 x hx.1 h'
  · exact dec_of_holds_negate hF hw 999 x hx.2 h'

/-- Where the negations of the operands that `orC` reads of `g` hold, or those of their own operands, each literal
of an operand has its value. -/
theorem dec_of_negs (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm}
    (hflat : NegsOf K w g) {q : SmtTerm} (hq : q ∈ g) {l : SmtTerm × Bool} (hl : l ∈ orLits q)
    (hu : Unmarked l.1) (hn : l.2 = false → ∀ x ∈ orFlat l.1, NegOk x ∧ ∀ z ∈ orFlat x, NegOk z) :
    Dec K (w (plainOf l.1)) l.2 := by
  rw [plainOf_unmarked hu]
  rcases mem_orLits hl with rfl | ⟨y, rfl, rfl⟩
  · have hx : ∀ x ∈ orFlat q, Dec K (w x) false := by
      intro x hx
      by_cases h0 : x = .Boolean false
      · subst h0; rw [hw.bool]; exact .lit false
      obtain ⟨h1, h2⟩ := hn rfl x hx
      rcases hflat x (List.mem_flatMap.mpr ⟨q, hq, hx⟩) h0 with h' | h'
      · exact dec_false_of_negH hF hw h1 h'
      · refine dec_false_of_orFlat hw fun z hz => ?_
        by_cases hz0 : z = .Boolean false
        · subst hz0; rw [hw.bool]; exact .lit false
        exact dec_false_of_negH hF hw (h2 z hz) (h' z hz hz0)
    exact dec_false_of_orFlat hw hx
  · have hm : SmtTerm.not y ∈ g.flatMap orFlat := List.mem_flatMap.mpr ⟨_, hq, by simp [orFlat]⟩
    rcases hflat (.not y) hm nofun with h' | h'
    · rcases h' with h' | h' <;>
      · simp only [negate] at h'; exact h'.dec
    · rcases h' (.not y) (by simp [orFlat]) nofun with h' | h' <;>
      · simp only [negate] at h'; exact h'.dec

theorem dec_of_holds_notC_orC (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm}
    (h : Holds K (w (notC (orC g)))) {q : SmtTerm} (hq : q ∈ g) {l : SmtTerm × Bool} (hl : l ∈ orLits q)
    (hu : Unmarked l.1) (hn : l.2 = false → ∀ x ∈ orFlat l.1, NegOk x ∧ ∀ z ∈ orFlat x, NegOk z) :
    Dec K (w (plainOf l.1)) l.2 :=
  dec_of_negs hF hw (fun x hx h0 => .inl (holds_negate_of_orC_flat hF hw h x hx h0)) hq hl hu hn

/-- **The literal of an operand of a group of a conjunction, where what the run made of the group holds.** -/
theorem dec_of_andRun (hO : Hyp o) (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (ho : Out o (andC g) x') (hr : AndRun g x') {q : SmtTerm} (hq : q ∈ g) (hk : ∀ fs, Keep o fs (andC [q]))
    (hu : Unmarked q) (hc : Holds K (w x')) : Dec K (w (plainOf q)) true := by
  rw [plainOf_unmarked hu]
  rcases hr with hA | hB
  · rcases hA q hq with h | h | h
    · rw [← h] at ho; rw [out_keep hk ho] at hc; exact dec_of_holds_andC hF hw hc q (by simp)
    · have : Holds K (w (andC [q])) := by rw [h, hw.bool]; exact .tt
      exact dec_of_holds_andC hF hw this q (by simp)
    · rw [h] at ho; rw [out_keep (keep_bool hO false) ho, hw.bool] at hc; exact absurd hc (not_holds_false hF)
  · exact dec_of_holds_andC hF hw (hB K w hF hw hc) q hq

/-- **The literals of an operand of a group of a disjunction, where the negation of what the run made of the
group holds.** -/
theorem dec_of_orRun (hO : Hyp o) (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (ho : Out o (orC g) x') (hr : OrRun g x') {q : SmtTerm} (hq : q ∈ g) {l : SmtTerm × Bool} (hl : l ∈ orLits q)
    (hk : ∀ fs, Keep o fs (orC [q])) (hu : Unmarked l.1)
    (hn : l.2 = false → ∀ x ∈ orFlat l.1, NegOk x ∧ ∀ z ∈ orFlat x, NegOk z)
    (hc : Holds K (w (notC x'))) : Dec K (w (plainOf l.1)) l.2 := by
  rcases hr with hA | hB
  · rcases hA q hq with h | h | h
    · rw [← h] at ho; rw [out_keep hk ho] at hc
      exact dec_of_holds_notC_orC hF hw hc (by simp) hl hu hn
    · rcases mem_orLits hl with rfl | ⟨y, rfl, rfl⟩
      · rw [plainOf_unmarked hu]
        rw [orC_eq] at h
        generalize hS : simpler (.Boolean false) (.Boolean true) ([q].flatMap orFlat) = S at h
        have hall : ∀ x ∈ orFlat q, x = .Boolean false := by
          intro x hx
          rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩
          · exact eq_unit_of_simpler_nil hS x (by simpa using hx)
          · exfalso
            simp only at h
            subst h
            have : SmtTerm.Boolean false ∉ simpler (.Boolean false) (.Boolean true) ([q].flatMap orFlat) := by
              unfold simpler; simp only [List.mem_eraseDups]
              intro hm
              have : SmtTerm.Boolean false ∈ List.filter (· != SmtTerm.Boolean false) ([q].flatMap orFlat) := by
                split at hm
                · exact List.mem_of_mem_take hm
                · exact hm
              simp at this
            rw [hS] at this; simp at this
          · simp [orOf] at h
        exact dec_false_of_orFlat hw fun x hx => by rw [hall x hx, hw.bool]; exact .lit false
      · rw [orC_not] at h; cases h
    · rw [h] at ho; rw [out_keep (keep_bool hO true) ho] at hc
      have : notC (SmtTerm.Boolean true) = .Boolean false := rfl
      rw [this, hw.bool] at hc; exact absurd hc (not_holds_false hF)
  · exact dec_of_negs hF hw (hB K w hF hw hc) hq hl hu hn

theorem Keep.notForall {o : Ops} {fs : List SmtTerm} {y : SmtTerm} (h : Keep o fs y) : isForall (.not y) = false := by
  cases h with
  | op _ _ _ hc => cases y <;> simp_all [opCase, isForall, asForall]
  | _ => simp [isForall, asForall]

theorem keep_orC_lit (hO : Hyp o) {neg : SmtTerm → Bool} {q : SmtTerm} {l : SmtTerm × Bool} (hl : l ∈ orLits q)
    (hk : KeptLit o neg l) : ∀ fs, Keep o fs (orC [q]) := by
  rcases mem_orLits hl with rfl | ⟨y, rfl, rfl⟩
  · exact hk.2.2.2 rfl |>.2.2
  · intro fs; rw [orC_not]; exact .not (hO.specialNot y) (hk.1 fs).notForall (hk.1 fs)

/-- **The links of the conditions that the generator keeps**: the source conditions that a site is under are
kept (`KeptLit`); the runs of the groups of the operands of the conjunctions and disjunctions give the rest
(`AndRun`, `OrRun`). -/
theorem linkedIn_of_kept (hO : Hyp o) (hF : NoFalse K) (hw : Homo w) {U : List (SmtTerm × Bool)}
    (hk : ∀ l ∈ U, KeptLit o (negClear 1000) l) :
    ∀ c extra, Origin o c extra → LinkedIn K w U c extra := by
  intro c extra ho hc l hl hu
  cases ho with
  | pos ho =>
    simp only [List.mem_singleton] at hl; subst hl
    exact linked_pos (hk _ hu).1 (hk _ hu).2.1 ho hc _ (by simp)
  | neg ho =>
    simp only [List.mem_singleton] at hl; subst hl
    exact linked_neg hF hw (hk _ hu).1 (hk _ hu).2.1 ((hk _ hu).2.2.2 rfl).1 ho hc _ (by simp)
  | @andG g x' ho hr =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    exact dec_of_andRun hO hF hw ho hr hq ((hk _ hu).2.2.1 rfl) (hk _ hu).2.1 hc
  | @orG g x' ho hr =>
    obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    exact dec_of_orRun hO hF hw ho hr hq hl (keep_orC_lit hO hl (hk _ hu)) (hk _ hu).2.1
      (fun h => ((hk _ hu).2.2.2 h).2.1) hc

/-- **`linkedIn_of_kept`, under the literals and the conditions that their negations give** (`withNeg`), where the
negated conditions are `negClear` or `negBack`. -/
theorem linkedInTo_of_kept (hO : Hyp o) (hF : NoFalse K) (hw : Homo w) {U : List (SmtTerm × Bool)}
    (hk : ∀ l ∈ U, KeptLit o (fun x => negClear 1000 x || negBack x) l) :
    ∀ c extra, Origin o c extra → LinkedInTo K (withNeg K) w U c extra := by
  intro c extra ho hc l hl hu
  cases ho with
  | pos ho =>
    simp only [List.mem_singleton] at hl; subst hl
    exact (linked_pos (hk _ hu).1 (hk _ hu).2.1 ho hc _ (by simp)).mono (withNeg_sub K)
  | neg ho =>
    simp only [List.mem_singleton] at hl; subst hl
    exact linked_neg_to hF hw (hk _ hu).1 (hk _ hu).2.1 ((hk _ hu).2.2.2 rfl).1 ho U hc _ (by simp) hu
  | @andG g x' ho hr =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    exact (dec_of_andRun hO hF hw ho hr hq ((hk _ hu).2.2.1 rfl) (hk _ hu).2.1 hc).mono (withNeg_sub K)
  | @orG g x' ho hr =>
    obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    exact (dec_of_orRun hO hF hw ho hr hq hl (keep_orC_lit hO hl (hk _ hu)) (hk _ hu).2.1
      (fun h => ((hk _ hu).2.2.2 h).2.1) hc).mono (withNeg_sub K)

/-- **The literals of the blockers on a path give the source conditions of the path their values**: where the
literals `K` make the blocker `g` hold, and the definition of each blocker makes its path and its condition hold
where it holds (as `closeK` does with the definitions `(= b (and g c))`, `holds_path`), each condition of the
path, of which the literals of the generated one give the source ones (`Linked`), has its value. -/
theorem dec_of_pathLits {start : SmtTerm} {P : List PathRow}
    (hdef : ∀ b g c t, (b, g, c, t) ∈ P → Holds K (w b) → Holds K (w g) ∧ Holds K (w c))
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → Linked K w c extra)
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) (hg : Holds K (w g)) :
    ∀ l ∈ L, Dec K (w (plainOf l.1)) l.2 := by
  induction hp with
  | start => simp
  | @step g' b cond t L' extra _ hrow hor ih =>
    obtain ⟨hg', hc⟩ := hdef _ _ _ _ hrow hg
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ih hg' l hl
    · exact hlink _ _ _ _ _ hrow hor hc l hl

/-- **A site is reached by `reachesW`** under literals that make its blocker hold, where they are coherent and the
conditions of the path are linked. -/
theorem reachesW_of_site {start e₀ : SmtTerm} {P : List PathRow} (hO : Hyp o) (hK : Coherent K)
    (hdef : ∀ b g c t, (b, g, c, t) ∈ P → Holds K (w b) → Holds K (w g) ∧ Holds K (w c))
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → Linked K w c extra)
    {g fi : SmtTerm} (hs : Site o start e₀ P g fi) (hg : Holds K (w g)) :
    ∃ s, o.call s = true ∧ reachesW w K (w (plainOf s)) true (plainOf e₀) = true ∧
      ∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as := by
  obtain ⟨L, s, hL, hr, hc, has⟩ := hs.reach hO
  exact ⟨s, hc, reachesW_of_reach_dec w hK (fun x b hx => dec_of_pathLits hdef hlink hL hg (x, b) hx) hr, has⟩

end

/-! ## The conditions that a place is under -/

/-- `Within`, with exactly the literals of the conditions that it goes past: those that evaluation reads on
the way to the place. -/
inductive WithinU : List (SmtTerm × Bool) → Bool → SmtTerm → SmtTerm → Prop
  | here {e : SmtTerm} : WithinU [] true e e
  | fn {L : List (SmtTerm × Bool)} {top : Bool} {f a s : SmtTerm} : WithinU L false f s → WithinU L top (.Apply f a) s
  | arg {L : List (SmtTerm × Bool)} {top : Bool} {f a s : SmtTerm} : WithinU L true a s → WithinU L top (.Apply f a) s
  | mark {L : List (SmtTerm × Bool)} {top : Bool} {e b s : SmtTerm} : markOf e = some b → WithinU L top b s →
      WithinU L top e s
  | iteCond {L : List (SmtTerm × Bool)} {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none →
      WithinU L true x s → WithinU L top (.ite x a b) s
  | iteThen {L : List (SmtTerm × Bool)} {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none →
      WithinU L true a s → WithinU ((x, true) :: L) top (.ite x a b) s
  | iteElse {L : List (SmtTerm × Bool)} {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none →
      WithinU L true b s → WithinU ((x, false) :: L) top (.ite x a b) s
  | andL {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true x s → WithinU L top (.and x y) s
  | andR {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true y s →
      WithinU ((x, true) :: L) top (.and x y) s
  | orL {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true x s → WithinU L top (.or x y) s
  | orR {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true y s →
      WithinU ((x, false) :: L) top (.or x y) s
  | impL {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true x s → WithinU L top (.imp x y) s
  | impR {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm} : WithinU L true y s →
      WithinU ((x, true) :: L) top (.imp x y) s
  | op {L : List (SmtTerm × Bool)} {top : Bool} {e a s : SmtTerm} : a ∈ entered e → WithinU L true a s →
      WithinU L top e s

theorem WithinU.within {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : WithinU L top e s) :
    Within L top e s := by
  induction h with
  | here => exact .here
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm _ ih => exact .iteThen hm (by simp) (ih.mono fun l hl => by simp [hl])
  | iteElse hm _ ih => exact .iteElse hm (by simp) (ih.mono fun l hl => by simp [hl])
  | andL _ ih => exact .andL ih
  | andR _ ih => exact .andR (by simp) (ih.mono fun l hl => by simp [hl])
  | orL _ ih => exact .orL ih
  | orR _ ih => exact .orR (by simp) (ih.mono fun l hl => by simp [hl])
  | impL _ ih => exact .impL ih
  | impR _ ih => exact .impR (by simp) (ih.mono fun l hl => by simp [hl])
  | op ha _ ih => exact .op ha ih

/-- A place within `e` is one under the conditions that evaluation reads on the way, among those given. -/
theorem Within.used {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : Within L top e s) :
    ∃ L', (∀ l ∈ L', l ∈ L) ∧ WithinU L' top e s := by
  induction h with
  | here => exact ⟨[], by simp, .here⟩
  | fn _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .fn h2⟩
  | arg _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .arg h2⟩
  | mark hm _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .mark hm h2⟩
  | iteCond hm _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .iteCond hm h2⟩
  | iteThen hm hx _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, fun l hl => (List.mem_cons.mp hl).elim (· ▸ hx) (h1 l), .iteThen hm h2⟩
  | iteElse hm hx _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, fun l hl => (List.mem_cons.mp hl).elim (· ▸ hx) (h1 l), .iteElse hm h2⟩
  | andL _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .andL h2⟩
  | andR hx _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, fun l hl => (List.mem_cons.mp hl).elim (· ▸ hx) (h1 l), .andR h2⟩
  | orL _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .orL h2⟩
  | orR hx _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, fun l hl => (List.mem_cons.mp hl).elim (· ▸ hx) (h1 l), .orR h2⟩
  | impL _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .impL h2⟩
  | impR hx _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    exact ⟨_, fun l hl => (List.mem_cons.mp hl).elim (· ▸ hx) (h1 l), .impR h2⟩
  | op ha _ ih => obtain ⟨L', h1, h2⟩ := ih; exact ⟨L', h1, .op ha h2⟩

/-! ## The literals under the blocker, as the check makes them -/

theorem holds_const {K : List (SmtTerm × Bool)} {s : native_String} {T : SmtType} (h : Holds K (.UConst s T)) :
    (.UConst s T, true) ∈ K := by
  cases h with
  | lits h => exact h.self

theorem holds_mono {K K' : List (SmtTerm × Bool)} (hK : ∀ l ∈ K, l ∈ K') {t : SmtTerm} (h : Holds K t) :
    Holds K' t := by
  induction h with
  | lits h => exact .lits fun l hl => hK l (h l hl)
  | and _ _ ihx ihy => exact .and ihx ihy
  | tt => exact .tt

section
variable {o : Ops} {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm}

/-! ### Walks along the definitions

`closeK` doesn't keep the literals of a round for the next: each round follows the definitions of the literals
that the one before made. So a literal of a definition at the end of a walk of `i` definitions from the
blocker is known after `i + 1` rounds, and `closeK` with as many rounds as there are definitions finds those
at the end of walks whose steps are at distinct constants (`Walk.nodup`), which any walk has a shortcut to. -/

/-- A walk along `E` from `u` to `v`, through the sources `l` of its steps. -/
inductive Walk {α : Type} (E : α → α → Prop) : α → α → List α → Prop
  | nil (u : α) : Walk E u u []
  | cons {u v w : α} {l : List α} : E u v → Walk E v w l → Walk E u w (u :: l)

namespace Walk
variable {α : Type} {E : α → α → Prop}

theorem split : ∀ {u w : α} {l l' : List α}, Walk E u w (l ++ l') → ∃ v, Walk E u v l ∧ Walk E v w l'
  | u, _, [], _, h => ⟨u, .nil u, h⟩
  | _, _, _ :: _, _, .cons he h => by
    obtain ⟨v, h1, h2⟩ := split h
    exact ⟨v, .cons he h1, h2⟩

theorem head_eq : ∀ {u w x : α} {l : List α}, Walk E u w (x :: l) → u = x
  | _, _, _, _, .cons _ _ => rfl

theorem src : ∀ {u w : α} {l : List α}, Walk E u w l → ∀ x ∈ l, ∃ y, E x y
  | _, _, _, .nil _ => by simp
  | _, _, _, .cons he h => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, he⟩
    · exact src h x hx

/-- **A shortcut**: a walk has one whose sources are distinct and aren't its end. -/
theorem nodup : ∀ {u w : α} {l : List α}, Walk E u w l → ∃ l', Walk E u w l' ∧ (w :: l').Nodup
  | _, w, _, .nil _ => ⟨[], .nil w, by simp⟩
  | u, w, _, .cons he h => by
    obtain ⟨l', h', hn⟩ := nodup h
    by_cases hu : u = w
    · subst hu; exact ⟨[], .nil u, by simp⟩
    by_cases hm : u ∈ l'
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
      obtain ⟨z, _, h2⟩ := split h'
      exact ⟨u :: b, head_eq h2 ▸ h2, hn.sublist (List.Sublist.cons_cons w (List.sublist_append_right a (u :: b)))⟩
    · refine ⟨u :: l', .cons he h', ?_⟩
      rw [List.nodup_cons] at hn ⊢
      rw [List.nodup_cons]
      simp only [List.mem_cons, not_or] at hn ⊢
      exact ⟨⟨Ne.symm hu, hn.1⟩, hm, hn.2⟩

end Walk

/-- A step of `closeK` from the constant `u` to `v`: a definition of `u` whose literals, where they don't make
`false` hold, make `v` true. -/
def DefStep (defs : List (SmtTerm × SmtTerm)) (u v : SmtTerm) : Prop :=
  ∃ d, (u, d) ∈ defs ∧ (NoFalse (lits d true) → (v, true) ∈ lits d true)

/-- **`closeK` follows a walk along the definitions**, one round for each step, where the literals don't make
`false` hold. -/
theorem closeK_walk {defs : List (SmtTerm × SmtTerm)} (hF : NoFalse K) :
    ∀ {u v : SmtTerm} {l : List SmtTerm}, Walk (DefStep defs) u v l → ∀ (n : Nat) (X : List (SmtTerm × Bool)),
      (u, true) ∈ X → (∀ q ∈ closeK defs (l.length + n) X, q ∈ K) →
      ∃ Y, (v, true) ∈ Y ∧ ∀ q ∈ closeK defs n Y, q ∈ K
  | _, _, _, .nil _, _, X, hu, hX => ⟨X, hu, by simpa using hX⟩
  | _, _, _ :: l, .cons ⟨d, hd, hv⟩ h, n, X, hu, hX => by
    have hX' : ∀ q ∈ closeK defs (l.length + n) (lits d true), q ∈ K := fun q hq =>
      hX q (by
        have := closeK_def defs hu hd (l.length + n) q hq
        rwa [List.length_cons, Nat.add_right_comm])
    have hF' : NoFalse (lits d true) := fun hm => hF (hX' _ (closeK_sub defs _ _ hm))
    exact closeK_walk hF h n _ (hv hF') hX'

/-- A path with literals ends at the blocker of a row. -/
theorem PathLits.row {start : SmtTerm} {P : List PathRow} {g : SmtTerm} {L : List (SmtTerm × Bool)}
    (hp : PathLits o start P g L) {l : SmtTerm × Bool} (hl : l ∈ L) : ∃ q ∈ P, q.1 = g := by
  cases hp with
  | start => simp at hl
  | step _ hr _ => exact ⟨_, hr, rfl⟩

/-- The blockers of the rows are constants through `w`, where they are fresh and `w` makes fresh blockers
constants. -/
theorem rowConst_of_blk (hwc : ∀ n, ∃ s T, w (o.fresh n "b" .Bool) = .UConst s T) {P : List PathRow}
    (hb : ∀ q ∈ P, Blk o q.1) : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T := by
  intro b g c t hq
  obtain ⟨n, rfl⟩ := hb _ hq
  exact hwc n

/-- The literals of a path: each is one of a condition of a row at the end of a walk, along the definitions,
from the blocker of the path. -/
theorem pathLits_walk (hw : Homo w) {start : SmtTerm} {P : List PathRow} {defs : List (SmtTerm × SmtTerm)}
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T)
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) :
    ∀ l ∈ L, ∃ b g' c t extra, (b, g', c, t) ∈ P ∧ Origin o c extra ∧ l ∈ extra ∧
      ∃ lw, Walk (DefStep defs) (w g) (w b) lw := by
  induction hp with
  | start => simp
  | @step g' b cond t L' extra hp' hr hor ih =>
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨b₁, g₁, c₁, t₁, e₁, h1, h2, h3, lw, hlw⟩ := ih l hl
      refine ⟨b₁, g₁, c₁, t₁, e₁, h1, h2, h3, _, .cons ⟨_, hrow _ _ _ _ hr, fun hF' => ?_⟩ hlw⟩
      obtain ⟨⟨b', g'', c'', t''⟩, hq, rfl⟩ := hp'.row hl
      obtain ⟨s', T', hs'⟩ := hconst _ _ _ _ hq
      have hg := (holds_path hF' hw (.lits fun l hl => hl)).1
      rw [hs'] at hg ⊢
      exact holds_const hg
    · exact ⟨b, g', cond, t, extra, hr, hor, hl, [], .nil _⟩

/-- **The definitions of the blockers, which `closeK` follows, give the conditions of the path their values**:
where the literals `X` make the blocker `g` true, at the end of a path whose blockers are each defined
(`defs`) as the conjunction of its path and its condition, seen through `w`, whose paths are constants,
`closeK` with as many rounds as there are definitions makes known what gives each source condition of the
path its value. However long the path: a walk to a definition has a shortcut through distinct ones. -/
theorem dec_of_closeK (hF : NoFalse K) (hw : Homo w) {start : SmtTerm} {P : List PathRow}
    {defs : List (SmtTerm × SmtTerm)} {K' : List (SmtTerm × Bool)}
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T)
    {g : SmtTerm} {L U : List (SmtTerm × Bool)}
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → LinkedInTo K K' w U c extra)
    (hp : PathLits o start P g L) :
    ∀ N X, defs.length ≤ N → (w g, true) ∈ X → (∀ l ∈ closeK defs N X, l ∈ K) →
      ∀ l ∈ L, l ∈ U → Dec K' (w (plainOf l.1)) l.2 := by
  intro N X hN hg hX l hl hu
  obtain ⟨b, g', c, t, extra, hr, hor, hle, lw, hlw⟩ := pathLits_walk hw hrow hconst hp l hl
  obtain ⟨lw', hw', hn⟩ := hlw.nodup
  have hkeys : ∀ x ∈ w b :: lw', x ∈ defs.map (·.1) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_map.mpr ⟨_, hrow _ _ _ _ hr, rfl⟩
    · obtain ⟨_, d, hd, _⟩ := hw'.src x hx
      exact List.mem_map.mpr ⟨_, hd, rfl⟩
  have hlen := hn.length_le_of_subset hkeys
  simp only [List.length_cons, List.length_map] at hlen
  obtain ⟨n, rfl⟩ : ∃ n, N = lw'.length + (n + 1) := ⟨N - lw'.length - 1, by omega⟩
  obtain ⟨Y, hY, hYK⟩ := closeK_walk hF hw' (n + 1) X hg hX
  have hin : ∀ q ∈ lits (w (andC [g', c])) true, q ∈ K := fun q hq =>
    hYK q (closeK_def defs hY (hrow _ _ _ _ hr) n q (closeK_sub defs n q hq))
  exact hlink _ _ _ _ _ hr hor (holds_path hF hw (.lits hin)).2 l hle hu

/-- The same, under the literals that the check makes of the blocker (`Paths.under`, `Paths.withNorm`). -/
theorem dec_of_under (p : Paths) {g : SmtTerm} (hF : NoFalse (p.withNorm (p.under (w g)))) (hw : Homo w)
    {start : SmtTerm} {P : List PathRow} (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ p.defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w b = .UConst s T)
    {L U K' : List (SmtTerm × Bool)}
    (hlink : ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra →
      LinkedInTo (p.withNorm (p.under (w g))) K' w U c extra)
    (hp : PathLits o start P g L) :
    ∀ l ∈ L, l ∈ U → Dec K' (w (plainOf l.1)) l.2 :=
  dec_of_closeK hF hw (fun b g c t h => List.mem_append_left _ (hrow b g c t h)) hconst hlink hp _ _
    (by simp) (by unfold lits; exact List.mem_cons_self)
    fun l hl => withNorm_sub p _ l (under_sub p _ l hl)

end

/-- The definitions of the paths that a certificate prints, among the steps before a target, are those
that the check reads (`doneDefs`). -/
theorem defs_of_printed {w : SmtTerm → SmtTerm} {c : Clauses} {ts : List Eo.Term} {sts done : List Extend.Step}
    (h : PrintedAs w c ts sts) (hd : ∀ st ∈ sts, st ∈ done) :
    ∀ b g cond t, (b, g, cond, t) ∈ c.paths → (w b, w (andC [g, cond])) ∈ doneDefs done := by
  intro b g cond t hx
  obtain ⟨B, R, hs, hB, hR⟩ := h.paths _ hx
  refine List.mem_filterMap.mpr ⟨_, hd _ hs, ?_⟩
  simp [hB, hR]

/-! ## The call of the certificate -/

theorem forall₂_out_keep {o : Ops} : ∀ {l as : List SmtTerm}, List.Forall₂ (Out o) l as →
    (∀ a ∈ l, ∀ fs, Keep o fs a) → as = l
  | [], [], .nil, _ => rfl
  | a :: _, _ :: _, .cons ho h, hk => by
    rw [out_keep (hk a (by simp)) ho, forall₂_out_keep h (fun x hx => hk x (by simp [hx]))]

/-- Where the generator keeps the arguments of a call, the call that it emits is the source's. -/
theorem site_call_keep {o : Ops} {s : SmtTerm} {as : List SmtTerm} (h : List.Forall₂ (Out o) (argsOf s) as)
    (hk : ∀ a ∈ argsOf s, ∀ fs, Keep o fs a) : withArgsOf s as = s := by
  rw [forall₂_out_keep h hk, withArgsOf_argsOf]

/-- **A site, under the literals that the check makes of its blocker**: the check reads the conditions of its
path by their values (`red`) where they don't clash (`clashK`, else the check accepts the call for that), and
where the generator keeps the arguments of the call and the call has no marks, the call that it emits is the plain source call, which evaluation reaches (`Reach`). So, where `w`
is the substitution of the parameters on these source terms, the site meets the premise of
`enablesSemBQ_of_reach`. -/
theorem site_red {o : Ops} (hO : Hyp o) (p : Paths) {w : SmtTerm → SmtTerm} (hw : Homo w)
    {start e₀ g fi : SmtTerm} {P : List PathRow}
    (hcl : clashK (p.withNorm (p.under (w g))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs)
    (hconst : ∀ b g' c t, (b, g', c, t) ∈ P → ∃ s T, w b = .UConst s T)
    (hlink : ∀ L s, WithinU L true e₀ s → ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra →
      LinkedIn (p.withNorm (p.under (w g))) w L c extra)
    (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x v, (x, v) ∈ L → red (p.withNorm (p.under (w g))) (w (plainOf x)) = .Boolean v) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF := noFalse_of_clashK hcl
  obtain ⟨L, s, hL, hwi, hc, as, has, hfi⟩ := hs
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  obtain ⟨U, hU, hwu⟩ := Within.used hwi
  refine ⟨U, _, fun x v hx => red_of_dec_clash hcl
    (dec_of_under p hF hw hrow hconst (hlink U _ hwu) hL (x, v) (hU _ hx) hx), hwu.within.reach hf, hc,
    ⟨L, hwi⟩, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

theorem andC_single {q : SmtTerm} (hq : andFlat q = [q]) : andC [q] = q := by
  rw [andC_eq]
  have : [q].flatMap andFlat = [q] := by simp [hq]
  rw [this]
  by_cases ht : q = .Boolean true
  · subst ht; rfl
  · have hS : simpler (.Boolean true) (.Boolean false) [q] = [q] := by
      unfold simpler
      have hf : [q].filter (· != .Boolean true) = [q] := by simp [ht]
      simp only [hf]
      split
      · rename_i i _
        cases i <;> rfl
      · rfl
    rw [hS]

/-- **A condition that is kept, with no marks, is kept where it is true** (`KeptLit`), where `andC` reads it as it
is: so the places below a true condition without calls are under kept conditions, whatever the calls of the
places are. -/
theorem keptLit_pos {o : Ops} {neg : SmtTerm → Bool} {q : SmtTerm} (hk : ∀ fs, Keep o fs q) (hu : Unmarked q)
    (hq : andFlat q = [q]) : KeptLit o neg (q, true) :=
  ⟨hk, hu, fun _ fs => by rw [andC_single hq]; exact hk fs, fun h => by cases h⟩

/-- **The conditions that the places of `e₀` are under are kept** (`KeptLit`): as they are, with no marks, and
as the only operands of a conjunction or a disjunction. Where a condition isn't kept, the generator puts a fresh
symbol in its place: gap 7. The groups of the conjunctions and disjunctions that the generator splits are the
run's (`AndRun`, `OrRun`), so this asks nothing of the other operands. -/
def KeptConds (o : Ops) (e₀ : SmtTerm) : Prop :=
  ∀ U s, WithinU U true e₀ s → ∀ l ∈ U, KeptLit o (negClear 1000) l

/-- **`site_red` for the generator's paths**: their blockers are fresh (`bodyRows_blk`), and the conditions are
kept (`KeptConds`). -/
theorem site_red_kept {o : Ops} (hO : Hyp o) (p : Paths) {w : SmtTerm → SmtTerm} (hw : Homo w)
    (hwc : ∀ n, ∃ s T, w (o.fresh n "b" .Bool) = .UConst s T)
    {start e₀ g fi : SmtTerm} {P : List PathRow}
    (hcl : clashK (p.withNorm (p.under (w g))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs)
    (hblk : ∀ q ∈ P, Blk o q.1) (hkept : KeptConds o e₀)
    (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x v, (x, v) ∈ L → red (p.withNorm (p.under (w g))) (w (plainOf x)) = .Boolean v) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) :=
  site_red hO p hw hcl hrow (rowConst_of_blk hwc hblk)
    (fun U s hu _ _ c _ extra _ ho => linkedIn_of_kept hO (noFalse_of_clashK hcl) hw (hkept U s hu) c extra ho) hs

/-- **`site_red`, under the literals and the conditions that their negations give** (`withNeg`), where these don't
clash. -/
theorem site_red_neg {o : Ops} (hO : Hyp o) (p : Paths) {w : SmtTerm → SmtTerm} (hw : Homo w)
    {start e₀ g fi : SmtTerm} {P : List PathRow}
    (hcl : clashK (withNeg (p.withNorm (p.under (w g)))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs)
    (hconst : ∀ b g' c t, (b, g', c, t) ∈ P → ∃ s T, w b = .UConst s T)
    (hlink : ∀ L s, WithinU L true e₀ s → ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra →
      LinkedInTo (p.withNorm (p.under (w g))) (withNeg (p.withNorm (p.under (w g)))) w L c extra)
    (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x v, (x, v) ∈ L → red (withNeg (p.withNorm (p.under (w g)))) (w (plainOf x)) = .Boolean v) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF : NoFalse (p.withNorm (p.under (w g))) := fun h => noFalse_of_clashK hcl (withNeg_sub _ _ h)
  obtain ⟨L, s, hL, hwi, hc, as, has, hfi⟩ := hs
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  obtain ⟨U, hU, hwu⟩ := Within.used hwi
  refine ⟨U, _, fun x v hx => red_of_dec_clash hcl
    (dec_of_under p hF hw hrow hconst (hlink U _ hwu) hL (x, v) (hU _ hx) hx), hwu.within.reach hf, hc,
    ⟨L, hwi⟩, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

/-- `KeptConds`, where a condition that a place is under where it is false is one whose negation the check reads
(`negClear`), or reads back (`negBack`). -/
def KeptCondsNeg (o : Ops) (e₀ : SmtTerm) : Prop :=
  ∀ U s, WithinU U true e₀ s → ∀ l ∈ U, KeptLit o (fun x => negClear 1000 x || negBack x) l

theorem KeptConds.neg {o : Ops} {e₀ : SmtTerm} (h : KeptConds o e₀) : KeptCondsNeg o e₀ := by
  intro U s hu l hl
  obtain ⟨h1, h2, h3, h4⟩ := h U s hu l hl
  exact ⟨h1, h2, h3, fun hv => ⟨by simp [(h4 hv).1], (h4 hv).2⟩⟩

/-- **`site_red_kept`, under the literals and the conditions that their negations give** (`withNeg`), where these
don't clash, and the conditions are kept (`KeptCondsNeg`). -/
theorem site_red_kept_neg {o : Ops} (hO : Hyp o) (p : Paths) {w : SmtTerm → SmtTerm} (hw : Homo w)
    (hwc : ∀ n, ∃ s T, w (o.fresh n "b" .Bool) = .UConst s T)
    {start e₀ g fi : SmtTerm} {P : List PathRow}
    (hcl : clashK (withNeg (p.withNorm (p.under (w g)))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs)
    (hblk : ∀ q ∈ P, Blk o q.1) (hkept : KeptCondsNeg o e₀)
    (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x v, (x, v) ∈ L → red (withNeg (p.withNorm (p.under (w g)))) (w (plainOf x)) = .Boolean v) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) :=
  have hF : NoFalse (p.withNorm (p.under (w g))) := fun h => noFalse_of_clashK hcl (withNeg_sub _ _ h)
  site_red_neg hO p hw hcl hrow (rowConst_of_blk hwc hblk)
    (fun U s hu _ _ c _ extra _ ho => linkedInTo_of_kept hO hF hw (hkept U s hu) c extra ho) hs

end Sites

end Inox.Rules.Coverage.Gen
