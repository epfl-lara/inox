/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorLevels
public import Inox.Rules.Coverage.GeneratorTypesPaths

@[expose] public section

/-!
# The typing clauses rank their steps

What `GeneratorLevels` proves of `rec` (`ok_levels`, `genClauses_ranked`), for the model of
`mkTypeClauses` (`GeneratorTypes`): the step of each symbol that the typing clauses define mentions
another symbol that the instance makes only if that symbol's meaning is stored before
(`typeClauses_ranked`, `constraintClauses_ranked`). The checks of refinements call `rec` on their
predicates, which `ok_levels` covers.

The symbols that a typing picks freely, the arguments at which a function is checked (`x`), the keys
and elements at which maps, sets and bags are (`key`, `elem`), the parts of a collection (`mapKey`,
`setRest`, …) and the choices of the membership guards (`choice`), are the free symbols of the
instance (`Ctx.free`): they have no meaning and no step. The symbols whose meanings are stored with no
step, the typings that other templates unfold (`tp`) and the check of an ADT none of whose
constructors has a field to check (`e`), are sealed (`Sealed`): no step mentions them as its symbol.

The results of the checks mention such symbols, so they are not `Known`; what the clauses need of
them is that they mention no symbol of no stored meaning, and that where a result is an equation of a
symbol that the instance makes, as the assertion of a refinement `(= lt y)` is, that symbol is
defined (`ROK`).

The values checked are `Known`. The check of a quotient's value by the contract or membership
generator reads it as its representation `rep`, whose meaning is its step, as the checker makes it
(`addDefinitions`) and as `quotRep` models it: `rep` is then known, as are the selections of its
fields in the predicates of their types.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

variable {X : Ctx}

/-! ## What the terms of the types mention -/

/-- The term mentions no blocker and no symbol that the instance makes: it is known at the start. -/
def Outer (X : Ctx) (t : SmtTerm) : Prop := Known X { next := X.k0 } t

/-- The predicates that say only blockers, and terms without arguments that mention a symbol the
instance makes: those of `Known` and of `Free (Unclosed X s)`. -/
def InstP (X : Ctx) (P : SmtTerm → Prop) : Prop :=
  Leafy P ∧ ∀ u, P u → X.isB u ∨ ∃ d, mentionsName d u = true ∧ X.made d = true

theorem closed_start : ({ next := X.k0 } : St).clauses.closed = [] := rfl

theorem Known.of_outer {s : St} {t : SmtTerm} (h : Outer X t) : Known X s t := by
  refine Free.mono (fun u hu => ?_) h
  rcases hu with hu | hu | ⟨d, T, rfl, hm, -, -, -⟩
  · exact .inl ⟨hu.1, fun ⟨_, _, _, h⟩ => by simp [Clauses.pathNames] at h⟩
  · obtain ⟨h1, h2, d, hn, hm, -⟩ := hu
    exact .inr (.inl ⟨h1, h2, d, hn, hm, by simp [Clauses.closed]⟩)
  · exact .inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), d, by simp [mentionsName], hm, by simp [Clauses.closed]⟩)

theorem Outer.unclosed {s : St} {t : SmtTerm} (h : Outer X t) : Free (Unclosed X s) t :=
  (Known.of_outer h).unclosed

theorem Outer.not_made {d : native_String} {T : SmtType} (h : Outer X (.UConst d T)) : X.made d = false := by
  cases hm : X.made d
  · rfl
  · exact absurd (.inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), d, by simp [mentionsName], hm,
      by simp [Clauses.closed]⟩)) h.not

theorem instP_unclosed (s : St) : InstP X (Unclosed X s) :=
  ⟨unclosed_leaf s, fun _ ⟨_, _, d, hn, hm, _⟩ => .inr ⟨d, hn, hm⟩⟩

theorem instP_bad {o : Ops} (hG : Good2 o X) (s : St) : InstP X (Bad X s) :=
  ⟨bad_leaf hG s, fun u hu => by
    rcases hu with hu | ⟨_, _, d, hn, hm, _⟩ | ⟨d, T, rfl, hm, _⟩
    · exact .inl hu.1
    · exact .inr ⟨d, hn, hm⟩
    · exact .inr ⟨d, by simp [mentionsName], hm⟩⟩

/-! ## The predicates of the types -/

mutual
theorem Typ.preds_mono {P Q : SmtTerm → Prop} (h : ∀ p, P p → Q p) : ∀ (t : Typ), t.Preds P → t.Preds Q
  | .other _, _ | .param _ _, _ => trivial
  | .fn ds t _, ⟨h1, h2⟩ => ⟨Typ.predsL_mono h ds h1, Typ.preds_mono h t h2⟩
  | .pi ps t _, ⟨h1, h2⟩ => ⟨Typ.predsP_mono h ps h1, Typ.preds_mono h t h2⟩
  | .refine _ base _, ⟨h1, h2⟩ => ⟨h _ h1, Typ.preds_mono h base h2⟩
  | .sigma ps t _, ⟨h1, h2⟩ => ⟨Typ.predsP_mono h ps h1, Typ.preds_mono h t h2⟩
  | .adt _ as _, h1 => Typ.predsL_mono h as h1
  | .tuple ts _, h1 => Typ.predsL_mono h ts h1
  | .map d t _, ⟨h1, h2⟩ => ⟨Typ.preds_mono h d h1, Typ.preds_mono h t h2⟩
  | .set t _, h1 => Typ.preds_mono h t h1
  | .bag t _, h1 => Typ.preds_mono h t h1
theorem Typ.predsL_mono {P Q : SmtTerm → Prop} (h : ∀ p, P p → Q p) :
    ∀ (ts : List Typ), Typ.PredsL P ts → Typ.PredsL Q ts
  | [], _ => trivial
  | t :: ts, ⟨h1, h2⟩ => ⟨Typ.preds_mono h t h1, Typ.predsL_mono h ts h2⟩
theorem Typ.predsP_mono {P Q : SmtTerm → Prop} (h : ∀ p, P p → Q p) :
    ∀ (ps : List (SmtTerm × Typ)), Typ.PredsP P ps → Typ.PredsP Q ps
  | [], _ => trivial
  | (_, t) :: ps, ⟨h1, h2⟩ => ⟨Typ.preds_mono h t h1, Typ.predsP_mono h ps h2⟩
end

/-! ## The results of the checks -/

/-- Where the term is an equation of a symbol that the instance makes, that symbol is no blocker and
a step defines it. -/
def HeadOK (X : Ctx) (s : St) (r : SmtTerm) : Prop :=
  ∀ c T rhs, r = .eq (.UConst c T) rhs → X.made c = true →
    c ∈ s.clauses.pathNames ∨ ((∀ T', ¬ X.isB (.UConst c T')) ∧ c ∈ s.clauses.lhs X.made)

/-- `H` holds of the term, of the operands of its conjunctions and of the conclusions of its
implications: of what `andC` and `impliesC` may give of it. -/
inductive AndOK (H : SmtTerm → Prop) : SmtTerm → Prop
  | leaf {t : SmtTerm} : H t → (∀ a b, t ≠ .and a b) → (∀ a b, t ≠ .imp a b) → AndOK H t
  | and {a b : SmtTerm} : H (.and a b) → AndOK H a → AndOK H b → AndOK H (.and a b)
  | imp {a b : SmtTerm} : H (.imp a b) → AndOK H b → AndOK H (.imp a b)

/-- What the clauses need of the result of a check. -/
def ROK (X : Ctx) (s : St) (r : SmtTerm) : Prop := AndOK (HeadOK X s) r

theorem AndOK.mk' {H : SmtTerm → Prop} {t : SmtTerm} (h : H t) (ha : ∀ a b, t = .and a b → AndOK H a ∧ AndOK H b)
    (hi : ∀ a b, t = .imp a b → AndOK H b) : AndOK H t := by
  cases t
  all_goals first
    | exact .and h (ha _ _ rfl).1 (ha _ _ rfl).2
    | exact .imp h (hi _ _ rfl)
    | exact .leaf h (fun _ _ e => by cases e) (fun _ _ e => by cases e)

theorem AndOK.head {H : SmtTerm → Prop} {t : SmtTerm} (h : AndOK H t) : H t := by cases h <;> assumption

theorem AndOK.andL {H : SmtTerm → Prop} {a b : SmtTerm} (h : AndOK H (.and a b)) : AndOK H a := by
  cases h with
  | leaf _ hn _ => exact absurd rfl (hn a b)
  | and _ ha _ => exact ha

theorem AndOK.andR {H : SmtTerm → Prop} {a b : SmtTerm} (h : AndOK H (.and a b)) : AndOK H b := by
  cases h with
  | leaf _ hn _ => exact absurd rfl (hn a b)
  | and _ _ hb => exact hb

theorem AndOK.impR {H : SmtTerm → Prop} {a b : SmtTerm} (h : AndOK H (.imp a b)) : AndOK H b := by
  cases h with
  | leaf _ _ hn => exact absurd rfl (hn a b)
  | imp _ hb => exact hb

theorem AndOK.mono {H H' : SmtTerm → Prop} (hH : ∀ t, H t → H' t) {t : SmtTerm} (h : AndOK H t) : AndOK H' t := by
  induction h with
  | leaf h ha hi => exact .leaf (hH _ h) ha hi
  | and h _ _ iha ihb => exact .and (hH _ h) iha ihb
  | imp h _ ih => exact .imp (hH _ h) ih

theorem HeadOK.grows {k : Nat} {s s' : St} (g : Grows X k s s') {r : SmtTerm} (h : HeadOK X s r) : HeadOK X s' r :=
  fun c T rhs e hm => (h c T rhs e hm).imp (g.paths _) fun h => ⟨h.1, g.lhs _ h.2⟩

theorem ROK.grows {k : Nat} {s s' : St} (g : Grows X k s s') {r : SmtTerm} (h : ROK X s r) : ROK X s' r :=
  AndOK.mono (fun _ h => h.grows g) h

theorem headOK_of {s : St} {r : SmtTerm} (h : ∀ c T rhs, r ≠ .eq (.UConst c T) rhs) : HeadOK X s r :=
  fun c T rhs e => absurd e (h c T rhs)

theorem rok_leaf {s : St} {r : SmtTerm} (h : ∀ c T rhs, r ≠ .eq (.UConst c T) rhs)
    (ha : ∀ a b, r ≠ .and a b) (hi : ∀ a b, r ≠ .imp a b) : ROK X s r :=
  .mk' (headOK_of h) (fun a b e => absurd e (ha a b)) (fun a b e => absurd e (hi a b))

theorem rok_bool (s : St) (b : Bool) : ROK X s (.Boolean b) :=
  rok_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem rok_uconst (s : St) (d : native_String) (T : SmtType) : ROK X s (.UConst d T) :=
  rok_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem rok_uconst' {s : St} {r : SmtTerm} {d : native_String} {T : SmtType} (h : r = .UConst d T) : ROK X s r :=
  h ▸ rok_uconst s d T

theorem rok_andParts {s : St} : ∀ {e : SmtTerm}, ROK X s e → ∀ x ∈ andParts e, ROK X s x
  | .and a b, h, x, hx => by
    rw [andParts] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.andL
    · exact rok_andParts h.andR x hx
  | .Boolean true, _, x, hx => by simp [andParts] at hx
  | .Boolean false, h, x, hx => by simp only [andParts, List.mem_singleton] at hx; subst hx; exact h
  | .None, h, x, hx | .Numeral _, h, x, hx | .Rational _, h, x, hx | .String _, h, x, hx
  | .Binary _ _, h, x, hx | .Apply _ _, h, x, hx | .Var _ _, h, x, hx | .UConst _ _, h, x, hx => by
    simp only [andParts, List.mem_singleton] at hx; subst hx; exact h
  | _, h, x, hx => by
    unfold andParts at hx
    split at hx
    · next a b => rcases List.mem_cons.mp hx with rfl | hx
                  · exact h.andL
                  · exact rok_andParts h.andR x hx
    · simp at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h

theorem rok_andOf {s : St} : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, ROK X s x) → ROK X s (andOf xs)
  | [], _ => rok_bool s true
  | x :: xs, h => by
    have key : ∀ ys : List SmtTerm, (∀ y ∈ ys, ROK X s y) → ROK X s (ys.foldr .and (.Boolean true)) := by
      intro ys
      induction ys with
      | nil => intro _; exact rok_bool s true
      | cons y ys ih =>
        intro hy
        exact .mk' (headOK_of fun _ _ _ h => by cases h)
          (fun a b e => by cases e; exact ⟨hy y (by simp), ih fun z hz => hy z (by simp [hz])⟩)
          (fun _ _ h => by cases h)
    exact key _ h

theorem rok_andC {s : St} {es : List SmtTerm} (h : ∀ x ∈ es, ROK X s x) : ROK X s (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), ROK X s x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact rok_andParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  unfold andC
  split
  · exact rok_bool s true
  · next x hx => exact hf x (mem_simpler (hx ▸ List.mem_singleton_self x))
  · exact rok_andOf fun x hx => hf x (mem_simpler hx)

theorem rok_impliesC {s : St} : ∀ (n : Nat) (l : SmtTerm) {r : SmtTerm}, ROK X s r → ROK X s (impliesC n l r)
  | 0, l, r, hr => .mk' (headOK_of fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun a b e => by cases e; exact hr)
  | n + 1, l, r, hr => by
    unfold impliesC
    split
    · exact rok_bool s true
    · exact rok_bool s true
    · exact hr
    · exact rok_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    · exact rok_impliesC n _ hr.impR
    · exact .mk' (headOK_of fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun a b e => by cases e; exact hr)

/-- A known symbol that the instance makes is the blocker of a path, or no blocker, and a step defines
it. -/
theorem known_head {o : Ops} (hG : Good2 o X) {s : St} {c : native_String} {T : SmtType} (hc : Known X s (.UConst c T))
    (hm : X.made c = true) : c ∈ s.clauses.pathNames ∨ ((∀ T', ¬ X.isB (.UConst c T')) ∧ c ∈ s.clauses.lhs X.made) := by
  by_cases hp : c ∈ s.clauses.pathNames
  · exact .inl hp
  refine .inr ?_
  have hb : ∀ T', ¬ X.isB (.UConst c T') := fun T' hb =>
    hc.not (.inl ⟨hG.name c T' T hb, fun ⟨d, T'', e, hd⟩ => by cases e; exact hp hd⟩)
  refine ⟨hb, ?_⟩
  have hcl : c ∈ s.clauses.closed := by
    by_contra hn
    exact hc.not (.inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), c, by simp [mentionsName], hm, .inl hn⟩))
  by_contra hl
  exact hc.not (.inr (.inr ⟨c, T, rfl, hm, hcl, hl, hb⟩))

/-- A known term is: the symbols of its equations are closed, no blockers, and not sealed. -/
theorem rok_of_known {o : Ops} (hG : Good2 o X) {s : St} {r : SmtTerm} (h : Known X s r) : ROK X s r := by
  induction h with
  | @mk t _ ha _ iha _ =>
    refine .mk' (fun c T rhs e hm => ?_) (fun a b e => ?_) (fun a b e => ?_)
    · subst e
      exact known_head hG (ha (.UConst c T) (by simp [argsOf])) hm
    · subst e
      exact ⟨iha _ (by simp [argsOf]), iha _ (by simp [argsOf])⟩
    · subst e
      exact iha _ (by simp [argsOf])

/-- A result, a guarded clause of which keeps the steps ranked. -/
theorem guard_of_rok {s : St} {q : SmtTerm} (hq : Free (Unclosed X s) q) (hh : ROK X s q) :
    Known X s q ∨ (∃ c T rhs, q = .eq (.UConst c T) rhs ∧ (∀ T', ¬ X.isB (.UConst c T')) ∧
      (c ∈ s.clauses.closed → c ∈ s.clauses.lhs X.made) ∧ Free (Unclosed X s) rhs) ∨ ¬ EqForm X q ∨
      ∃ c T rhs, q = .eq (.UConst c T) rhs ∧ c ∈ s.clauses.pathNames := by
  by_cases h : EqForm X q
  · obtain ⟨c, T, rhs, rfl, hm⟩ := h
    rcases hh.head c T rhs rfl hm with hp | ⟨hb, hl⟩
    · exact .inr (.inr (.inr ⟨c, T, rhs, rfl, hp⟩))
    · exact .inr (.inl ⟨c, T, rhs, rfl, hb, fun _ => hl, hq.arg (by simp [argsOf])⟩)
  · exact .inr (.inr (.inl h))

theorem HeadsOk.of_headOK {s : St} (hs : Inv2 X s) {q : SmtTerm} (h : HeadOK X s q) : HeadsOk X s q :=
  fun c T rhs he hm n hn => (h c T rhs he hm).elim (fun hp => hs.pathsLt c hp n hn)
    (fun h => hs.lhs_lt h.2 hm hn)

theorem HeadsOk.of_idx {s : St} {e rhs : SmtTerm} {d : native_String} {T : SmtType} (he : e = .eq (.UConst d T) rhs)
    (hi : ∀ n, X.idx d = some n → n < s.next) : HeadsOk X s e := by
  intro c T' rhs' he' _ n hn
  rw [he] at he'; cases he'; exact hi n hn

/-- What a check gives: a result, and a source that mentions no symbol of no stored meaning. -/
def CheckOk (X : Ctx) (s : St) (k : Check) : Prop :=
  Free (Unclosed X s) k.result ∧ ROK X s k.result ∧ Free (Unclosed X s) k.source ∧ CallsKnown X s k.result

theorem CheckOk.grows {k : Nat} {s s' : St} (g : Grows X k s s') {c : Check} (h : CheckOk X s c) : CheckOk X s' c :=
  ⟨free_unclosed_grows g h.1, h.2.1.grows g, free_unclosed_grows g h.2.2.1, h.2.2.2.grows g⟩

theorem checkOk_trivial (s : St) : CheckOk X s Check.trivial :=
  ⟨free_bool (unclosed_leaf s) true, rok_bool s true, free_bool (unclosed_leaf s) true, .bool⟩

theorem checkOk_all {s : St} {ks : List Check} (h : ∀ k ∈ ks, CheckOk X s k) : CheckOk X s (Check.all ks) := by
  refine ⟨free_andC (unclosed_leaf s) fun x hx => ?_, rok_andC fun x hx => ?_,
    free_andC (unclosed_leaf s) fun x hx => ?_, ck_andC fun x hx => ?_⟩ <;>
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    first | exact (h k hk).1 | exact (h k hk).2.1 | exact (h k hk).2.2.1 | exact (h k hk).2.2.2

theorem checkOk_and2 {s : St} {a b : Check} (ha : CheckOk X s a) (hb : CheckOk X s b) : CheckOk X s (a.and2 b) :=
  checkOk_all fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption

theorem checkOk_under {s : St} {k : Check} {w c : SmtTerm} (hk : CheckOk X s k) (hw : Free (Unclosed X s) w)
    (hc : Free (Unclosed X s) c) (hwk : CallsKnown X s w) : CheckOk X s (k.under w c) :=
  ⟨free_impliesC (unclosed_leaf s) 1000 hw hk.1, rok_impliesC 1000 w hk.2.1,
    free_impliesC (unclosed_leaf s) 1000 hc hk.2.2.1, ck_impliesC 1000 hwk hk.2.2.2⟩

theorem checkOk_assuming {s : St} {k : Check} {c : SmtTerm} (hk : CheckOk X s k) (hc : Free (Unclosed X s) c) :
    CheckOk X s (k.assuming c) :=
  ⟨hk.1, hk.2.1, free_ite (unclosed_leaf s) (free_of_args (unclosed_leaf s) (by simp [argsOf])
    (by simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]; rintro a (rfl | rfl)
        · exact hc
        · exact free_bool (unclosed_leaf s) false))
    hk.2.2.1 hk.2.2.1, hk.2.2.2⟩

/-! ## What the model needs of its operations -/

/-- What the typings need of their operations, beside what `Good2` asks of the expression generator:
the operations mention only what their operands do, and the constants of the encoding, the selectors
and testers of the sorts, their invariants and the predicates of the types of their fields mention no
blocker and no symbol of the instance. The markers are no symbols of the instance. -/
structure TGood2 (t : TOps) (X : Ctx) : Prop where
  good : Good2 t.ops X
  tupleSel : ∀ S i, Outer X (t.tupleSel S i)
  apply : ∀ P, InstP X P → ∀ T f as, Free P f → (∀ a ∈ as, Free P a) → Free P (t.apply T f as)
  mapApply : ∀ P, InstP X P → ∀ T m k, Free P m → Free P k → Free P (t.mapApply T m k)
  emptyMap : ∀ P, InstP X P → ∀ T d, Free P d → Free P (t.emptyMap T d)
  mapUpdated : ∀ P, InstP X P → ∀ T m k v, Free P m → Free P k → Free P v → Free P (t.mapUpdated T m k v)
  member : ∀ P, InstP X P → ∀ T e x, Free P e → Free P x → Free P (t.member T e x)
  emptySet : ∀ T, Outer X (t.emptySet T)
  setAdd : ∀ P, InstP X P → ∀ T e x, Free P e → Free P x → Free P (t.setAdd T e x)
  multiplicity : ∀ P, InstP X P → ∀ T e x, Free P e → Free P x → Free P (t.multiplicity T e x)
  emptyBag : ∀ T, Outer X (t.emptyBag T)
  bagAdd : ∀ P, InstP X P → ∀ T e m x, Free P e → Free P m → Free P x → Free P (t.bagAdd T e m x)
  marker : ∀ P, InstP X P → ∀ m tp x, tp.Preds (Free P) → Free P x → Free P (t.marker m tp x)
  readsMarker : ∀ P, InstP X P → ∀ m tp x, tp.Preds (Free P) → Free P x → Free P (t.readsMarker m tp x)
  markerNotMade : ∀ m tp x d T, t.marker m tp x = .UConst d T → X.made d = false
  typeParam : ∀ i, Outer X (t.typeParam i)
  inhabited : ∀ i, Outer X (t.inhabited i)
  quotClass : ∀ P, InstP X P → ∀ T x, Free P x → Free P (t.quotClass T x)
  cons : ∀ s as T d, t.sortDef s as T = some d → (∀ f, d.invariant = some f → Outer X f) ∧
    ∀ c ∈ d.cons, Outer X c.tester ∧ ∀ f ∈ c.fields, Outer X f.2.1 ∧ f.2.2.Preds (Outer X)

/-! ## Fresh symbols -/

/-- The facts of a fresh symbol that the instance makes, at its frame `k`. -/
theorem FreshAt.frame {s s' : St} {r : SmtTerm} {d : native_String} {T : SmtType} (h : FreshAt X s r d T) {k : Nat}
    (hk : k ≤ s.next) (hn : s.next < s'.next) : ∀ n, X.idx d = some n → n < s'.next ∧ k ≤ n := by
  intro n hi; rw [h.idx] at hi; cases hi; exact ⟨hn, hk⟩

/-! ## The clauses of the helpers -/

/-- `G.definition`: a fresh symbol, defined on a path and of a meaning that mention no symbol of no
stored meaning, is closed and defined after. -/
theorem okAt_definition {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {g v value mn : SmtTerm}
    {d : native_String} {T : SmtType} (cs : String) (he : v = .UConst d T) (hm : X.made d = true)
    (hnb : ∀ T', ¬ X.isB (.UConst d T')) (hnc : d ∉ s.clauses.closed)
    (hi : ∀ n, X.idx d = some n → n < s.next ∧ k ≤ n)
    (hg : Free (Unclosed X s) g) (hv : Free (Unclosed X s) value) (hmn : Free (Unclosed X s) mn)
    (hvk : CallsKnown X s value) :
    OkAt X k s (G.definition g v value mn cs)
      (fun s' _ => d ∈ s'.clauses.closed ∧ d ∈ s'.clauses.lhs X.made) := by
  unfold G.definition
  refine okAt_bind (okAt_guarded hG hs _ hg (.inr (.inl ⟨d, T, value, by rw [he], hnb, fun h => absurd h hnc, hv⟩)) (fun _ => by rw [he]; exact .eqC hvk) (.of_idx (by rw [he]) fun n h => (hi n h).1))
    fun s1 _ hs1 g1 hl1 => ?_
  have hl := hl1 d T value (by rw [he]) hm
  have hne : v ≠ mn := fun e => hmn.not (e ▸ he ▸ unclosed_uconst hm hnc)
  have h := okAt_meaningU (k := k) hs1 v mn (fun d' T' e _ n hn => by
    rw [he] at e; cases e; have := g1.next; have := hi n hn; exact ⟨by omega, this.2⟩) (free_unclosed_grows g1 hmn)
  exact ⟨h.1, h.2.1, h.2.2.1 hne d T he, h.2.1.lhs _ hl⟩

theorem okAt_defn_closed {k : Nat} {s : St} (hs : Inv2 X s) (e : SmtTerm) (t : Tag)
    (he : ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = false) :
    OkAt X k s (G.defn e t) (fun s' _ => s'.clauses.closed = s.clauses.closed) :=
  let h := okAt_defn (k := k) hs e t he
  ⟨h.1, h.2.1, rfl⟩

/-- `G.defineBlocker`: the blocker `b` is closed after, where the value is no symbol of the instance. -/
theorem okAt_defineBlocker {k : Nat} {s : St} (hs : Inv2 X s) {value b : SmtTerm} {d : native_String}
    {T : SmtType} (cs : String) (he : b = .UConst d T)
    (hi : X.made d = true → ∀ n, X.idx d = some n → n < s.next ∧ k ≤ n)
    (hnu : ∀ c T', value = .UConst c T' → X.made c = false) (hv : Free (Unclosed X s) value) (hne : b ≠ value) :
    OkAt X k s (G.defineBlocker value b cs)
      (fun s' _ => d ∈ s'.clauses.closed ∧ s'.clauses.closed = s.clauses.closed ++ [d]) := by
  unfold G.defineBlocker
  refine okAt_bind (okAt_defn_closed hs _ _ fun c T' rhs e => ?_) fun s1 _ hs1 g1 hc1 => ?_
  · cases e; exact hnu c T' rfl
  · have h := okAt_meaningU (k := k) hs1 b value (fun d' T' e hm n hn => by
      rw [he] at e; cases e; have := g1.next; have := hi hm n hn; exact ⟨by omega, this.2⟩)
      (free_unclosed_grows g1 hv)
    refine ⟨h.1, h.2.1, h.2.2.1 hne d T he, ?_⟩
    rw [h.2.2.2 hne, hc1, he]; rfl

theorem andOf_ne_uconst {c : native_String} {T : SmtType} : ∀ xs : List SmtTerm, andOf xs ≠ .UConst c T
  | [] => fun h => by cases h
  | _ :: _ => fun h => by simp [andOf] at h

/-- The conjunction of two terms that are no conjunctions and no Booleans, and differ, is none of
its operands. -/
theorem andC_pair_ne {a b : SmtTerm} (ha : ∀ x y, a ≠ .and x y) (hb : ∀ x y, b ≠ .and x y) (hab : a ≠ b)
    (haB : ∀ c, a ≠ .Boolean c) (hbB : ∀ c, b ≠ .Boolean c) : ∀ c T, andC [a, b] ≠ .UConst c T := by
  intro c T h
  unfold andC at h
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp only [List.singleton_append] at h
  have hmem : ∀ q ∈ [a, b], q ∈ simpler (.Boolean true) (.Boolean false) [a, b] := by
    intro q hq
    unfold simpler
    simp only [List.mem_eraseDups]
    have hq' : q ∈ [a, b].filter (· != .Boolean true) := by
      refine List.mem_filter.mpr ⟨hq, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simpa using haB true
      · simpa using hbB true
    split
    · next i hi =>
      obtain ⟨hlt, hst, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hx := beq_iff_eq.mp hst
      have hm : ([a, b].filter (· != .Boolean true))[i] ∈ [a, b] :=
        (List.mem_filter.mp (List.getElem_mem hlt)).1
      rw [hx] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · exact absurd hm.symm (haB false)
      · exact absurd hm.symm (hbB false)
    · exact hq'
  have hma := hmem a (by simp)
  have hmb := hmem b (by simp)
  split at h
  · next hx => rw [hx] at hma; simp at hma
  · next x hx =>
    rw [hx] at hma hmb
    simp only [List.mem_singleton] at hma hmb
    exact hab (hma.trans hmb.symm)
  · exact andOf_ne_uconst _ h

/-- The conjunction of a blocker and of a symbol that is no blocker, or of its negation, is no symbol. -/
theorem andC_blocker_ne {o : Ops} (hG : Good2 o X) {p y : SmtTerm} (hp : X.isB p) (hy : ¬ X.isB y)
    (hy2 : (∃ d T, y = .UConst d T) ∨ ∃ d T, y = .not (.UConst d T)) : ∀ c T, andC [p, y] ≠ .UConst c T := by
  obtain ⟨dp, Tp, rfl⟩ := hG.leaf p hp
  refine andC_pair_ne (fun _ _ h => by cases h) ?_ (fun h => hy (h ▸ hp)) (fun _ h => by cases h) ?_
  · rcases hy2 with ⟨d, T, rfl⟩ | ⟨d, T, rfl⟩ <;> exact fun _ _ h => by cases h
  · rcases hy2 with ⟨d, T, rfl⟩ | ⟨d, T, rfl⟩ <;> exact fun _ h => by cases h

/-- `guardedBy` gives a blocker closed on its path. -/
theorem okAt_guardedBy {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p cond : SmtTerm} (needed : Bool)
    (cs : String) (hpB : X.isB p) (hp : Free (Unclosed X s) p) (hc : Free (Unclosed X s) cond) :
    OkAt X s.next s (guardedBy o p cond needed cs) (fun s' r => X.isB r ∧ Free (Unclosed X s') r) := by
  unfold guardedBy
  split
  · exact okAt_pure hs ⟨hpB, hp⟩
  · split
    · exact okAt_pure hs ⟨hpB, hp⟩
    · refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 g hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
      refine okAt_bind (okAt_define hs1 _ _ hf.eq hf.made (by rw [hc1]; exact hf.notClosed)
        (hf.frame (Nat.le_refl _) (by omega)) (hfe ▸ hG.freshB _) (free_unclosed_grows g1 hp)
        (free_unclosed_grows g1 hc)) fun s2 _ hs2 _ h2 => okAt_pure hs2 ⟨hfe ▸ hG.freshB _, ?_⟩
      rw [hf.eq]; exact free_closed_uconst hf.vis (by rw [h2]; simp)

/-- `guardedResult` gives a result, of a fresh symbol that it defines where it needs one. -/
theorem okAt_guardedResult {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p guard cond res : SmtTerm}
    (pfx cs : String) (hpfx : pfx ≠ "b") (hfr : freePfx pfx = false) (hg : Free (Unclosed X s) guard)
    (hc : Free (Unclosed X s) cond) (hr : Free (Unclosed X s) res) (hrr : ROK X s res)
    (hrk : CallsKnown X s res) :
    OkAt X s.next s (guardedResult o p guard cond res pfx cs)
      (fun s' r => Free (Unclosed X s') r ∧ ROK X s' r ∧ CallsKnown X s' r) := by
  unfold guardedResult
  split
  · exact okAt_pure hs ⟨hr, hrr, hrk⟩
  · split
    · exact okAt_pure hs ⟨hr, hrr, hrk⟩
    · refine okAt_bind (okAt_fresh hG hs pfx .Bool hfr) fun s1 e hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
      have hite : Free (Unclosed X s1) (.ite cond res (.Boolean false)) :=
        free_ite (unclosed_leaf s1) (free_unclosed_grows g1 hc) (free_unclosed_grows g1 hr) (free_bool (unclosed_leaf s1) false)
      refine okAt_bind (okAt_definition hG hs1 cs hf.eq hf.made (notB_fresh hG hpfx (hfe ▸ hf.eq))
        (by rw [hc1]; exact hf.notClosed) (hf.frame (Nat.le_refl _) (by omega)) (free_unclosed_grows g1 hg)
        (free_unclosed_grows g1 hr) hite (hrk.grows g1)) fun s2 _ hs2 _ h2 => okAt_pure hs2 ⟨?_, ?_, ?_⟩
      · rw [hf.eq]; exact free_closed_uconst hf.vis h2.1
      · rw [hf.eq]; exact rok_uconst _ _ _
      · rw [hf.eq]; exact .uconst

/-- `membershipGuard` gives a blocker closed on its path, and a free choice. -/
theorem okAt_membershipGuard {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p : SmtTerm} (cs : String)
    (hpB : X.isB p) (hp : Free (Unclosed X s) p) :
    OkAt X s.next s (membershipGuard o p cs)
      (fun s' r => X.isB r.1 ∧ Free (Unclosed X s') r.1 ∧ ∀ s'', Known X s'' r.2) := by
  unfold membershipGuard
  refine okAt_bind (okAt_freshFree hG hs "choice" .Bool (by decide) (by decide))
    fun s1 ch hs1 g1 ⟨hk, hn1, _, dc, hce, _, hchb⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 w hs2 g2 ⟨d, hf, hn, hc2, hfe⟩ => ?_
  have hwB : X.isB w := hfe ▸ hG.freshB _
  have hchB : ¬ X.isB ch := hce ▸ hchb .Bool
  have hne := andC_blocker_ne hG hpB hchB (.inl ⟨dc, .Bool, hce⟩)
  have hv : Free (Unclosed X s2) (andC [p, ch]) := free_andC (unclosed_leaf s2) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact free_unclosed_grows (g1.trans g2) hp
    · exact (hk s2).unclosed)
  refine okAt_bind (okAt_defineBlocker hs2 cs hf.eq (fun _ => hf.frame g1.next (by omega))
    (fun c T' e => absurd e (hne c T')) hv (fun e => hne d .Bool (hf.eq ▸ e).symm)) fun s3 _ hs3 g3 h3 =>
    okAt_pure hs3 ⟨hwB, by rw [hf.eq]; exact free_closed_uconst hf.vis h3.1, fun s'' => hk s''⟩

/-- `elementGuard` gives a result where its body does, under a blocker closed on its path. -/
theorem okAt_elementGuard {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p member : SmtTerm} (cs : String)
    {body : SmtTerm → G Check} (hp : Free (Unclosed X s) p) (hm : Free (Unclosed X s) member)
    (hb : ∀ s' w, Inv2 X s' → Grows X s.next s s' → X.isB w → Free (Unclosed X s') w →
      OkAt X s'.next s' (body w) (fun s'' k => CheckOk X s'' k)) :
    OkAt X s.next s (elementGuard o p member cs body) (fun s' k => CheckOk X s' k) := by
  unfold elementGuard
  refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 w hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
  have hwB : X.isB w := hfe ▸ hG.freshB _
  refine okAt_bind (okAt_define hs1 _ _ hf.eq hf.made (by rw [hc1]; exact hf.notClosed)
    (hf.frame (Nat.le_refl _) (by omega)) hwB (free_unclosed_grows g1 hp) (free_unclosed_grows g1 hm))
    fun s2 _ hs2 g2 h2 => ?_
  have hw : Free (Unclosed X s2) w := by rw [hf.eq]; exact free_closed_uconst hf.vis (by rw [h2]; simp)
  have g12 := g1.trans g2
  refine okAt_bind (okAt_weaken (hb s2 w hs2 g12 hwB hw) g12.next) fun s3 k hs3 g3 hk => okAt_pure hs3 ?_
  have hwk : CallsKnown X s3 w := by rw [hf.eq]; exact .uconst
  exact ⟨free_impliesC (unclosed_leaf s3) 1000 (free_unclosed_grows g3 hw) hk.1, rok_impliesC 1000 w hk.2.1,
    free_impliesC (unclosed_leaf s3) 1000 (free_unclosed_grows (g12.trans g3) hm) hk.2.2.1,
    ck_impliesC 1000 hwk hk.2.2.2⟩

section
variable {t : TOps} (hT : TGood2 t X)
include hT

/-- A typing stored for another template gives a sealed symbol, closed after. -/
theorem okAt_storeTp {s : St} (hs : Inv2 X s) {m : SmtTerm} (hm : Free (Unclosed X s) m) :
    OkAt X s.next s (G.fresh t.ops "tp" .Bool >>= fun r => G.meaning r m >>= fun _ => pure (Check.mk r m))
      (fun s' k => CheckOk X s' k) := by
  refine okAt_bind (okAt_fresh hT.good hs "tp" .Bool) fun s1 r hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
  have hm1 := free_unclosed_grows g1 hm
  have hne : r ≠ m := fun e => hm1.not (by rw [← e, hf.eq]; exact unclosed_uconst hf.made (by rw [hc1]; exact hf.notClosed))
  refine okAt_bind (okAt_meaningU hs1 r m (fun d' T' e _ n hi => by
    rw [hf.eq] at e; cases e; exact hf.frame (Nat.le_refl _) (by omega) n hi) hm1) fun s2 _ hs2 g2 h2 => ?_
  exact okAt_pure hs2 ⟨by rw [hf.eq]; exact free_closed_uconst hf.vis (h2.1 hne d _ hf.eq), by rw [hf.eq]; exact rok_uconst _ _ _,
    free_unclosed_grows g2 hm1, by rw [hf.eq]; exact .uconst⟩

theorem okAt_storeType {s : St} (hs : Inv2 X s) (g : TGen) (tp : Typ) {x : SmtTerm} (inDomain ground : Bool)
    (htp : tp.Preds (Known X s)) (hx : Known X s x) :
    OkAt X s.next s (storeType t g tp x inDomain ground) (fun s' k => CheckOk X s' k) := by
  have htp' : tp.Preds (Free (Unclosed X s)) := Typ.preds_mono (fun _ h => Known.unclosed h) tp htp
  have hmk : ∀ m, Free (Unclosed X s) (t.marker m tp x) := fun m =>
    hT.marker _ (instP_unclosed s) m tp x htp' hx.unclosed
  unfold storeType
  split
  · exact okAt_pure hs ⟨free_bool (unclosed_leaf s) true, rok_bool s true, hmk _, .bool⟩
  · exact okAt_storeTp hT hs (hmk _)
  · exact okAt_storeTp hT hs (hmk _)

theorem okAt_storeReads {s : St} (hs : Inv2 X s) (g : TGen) (tp elem : Typ) {x : SmtTerm} (inDomain : Bool)
    (htp : tp.Preds (Known X s)) (hx : Known X s x) :
    OkAt X s.next s (storeReads t g tp elem x inDomain) (fun s' k => CheckOk X s' k) := by
  have htp' : tp.Preds (Free (Unclosed X s)) := Typ.preds_mono (fun _ h => Known.unclosed h) tp htp
  unfold storeReads
  split
  · exact okAt_pure hs (checkOk_trivial s)
  · exact okAt_storeTp hT hs (hT.readsMarker _ (instP_unclosed s) _ tp x htp' hx.unclosed)

end

theorem Typ.preds_grows {k : Nat} {s s' : St} (g : Grows X k s s') {tp : Typ} (h : tp.Preds (Known X s)) :
    tp.Preds (Known X s') :=
  Typ.preds_mono (fun _ h => Known.grows g h) tp h

theorem Typ.predsP_grows {k : Nat} {s s' : St} (g : Grows X k s s') {ps : List (SmtTerm × Typ)}
    (h : Typ.PredsP (Known X s) ps) : Typ.PredsP (Known X s') ps :=
  Typ.predsP_mono (fun _ h => Known.grows g h) ps h

theorem Typ.predsL_grows {k : Nat} {s s' : St} (g : Grows X k s s') {ts : List Typ}
    (h : Typ.PredsL (Known X s) ts) : Typ.PredsL (Known X s') ts :=
  Typ.predsL_mono (fun _ h => Known.grows g h) ts h

theorem known_subst {o : Ops} (hG : Good2 o X) {s : St} {σ : List (SmtTerm × SmtTerm)}
    (hσ : ∀ q ∈ σ, Known X s q.2) {tp : Typ} (h : tp.Preds (Known X s)) : (tp.subst σ).Preds (Known X s) :=
  Typ.preds_subst (bad_leaf hG s) σ hσ h

theorem known_apply {o : Ops} (hG : Good2 o X) {s : St} {f x : SmtTerm} (hf : Known X s f) (hx : Known X s x) :
    Known X s (.Apply f x) :=
  free_of_args (bad_leaf hG s) (by simp [argsOf]) (by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · exact hf
    · exact hx)

theorem Check.checkOk_assumings {s : St} {k : Check} (hk : CheckOk X s k) : ∀ (doms : List SmtTerm),
    (∀ d ∈ doms, Free (Unclosed X s) d) → CheckOk X s (doms.foldr (fun d k => k.assuming d) k)
  | [], _ => hk
  | d :: ds, h => checkOk_assuming (Check.checkOk_assumings hk ds fun d' hd => h d' (by simp [hd])) (h d (by simp))

/-! ## The generator -/

/-- The checks at the depth `n` rank their steps: on a path of a blocker closed before, of a known
value, in a type whose predicates are known, the check gives a result, and keeps the steps ranked. -/
def TrecRanked (t : TOps) (X : Ctx) (n : Nat) : Prop :=
  ∀ g inDomain ground p tp x st s, Inv2 X s → X.isB p → Free (Unclosed X s) p → Known X s x →
    tp.Preds (Known X s) → OkAt X s.next s (trec t g inDomain ground n p tp x st) (fun s' k => CheckOk X s' k)

section
variable {t : TOps} (hT : TGood2 t X) {n : Nat} (ih : TrecRanked t X n)
include hT ih

theorem okAt_typeCheck (g : TGen) (inDomain ground : Bool) {s : St} (hs : Inv2 X s)
    {p : SmtTerm} (tp : Typ) {x : SmtTerm} (hpB : X.isB p) (hp : Free (Unclosed X s) p) (hx : Known X s x)
    (htp : tp.Preds (Known X s)) :
    OkAt X s.next s (typeCheck t g inDomain ground n p tp x)
      (fun s' r => Free (Unclosed X s') r ∧ ROK X s' r ∧ CallsKnown X s' r) := by
  unfold typeCheck
  refine okAt_bind (ih g inDomain ground p tp x {} s hs hpB hp hx htp) fun s1 k hs1 g1 hk => ?_
  refine okAt_bind (okAt_meaningU hs1 _ _ (fun d T e hm => absurd (hT.markerNotMade _ _ _ d T e) (by simp [hm]))
    hk.2.2.1) fun s2 _ hs2 g2 _ => okAt_pure hs2 ⟨free_unclosed_grows g2 hk.1, hk.2.1.grows g2, hk.2.2.2.grows g2⟩

theorem okAt_trecParams {w : SmtTerm} (hwB : X.isB w) : ∀ (ps : List (SmtTerm × Typ)) (dep : Bool)
    (args : List SmtTerm) (σ : List (SmtTerm × SmtTerm)) (doms : List SmtTerm) (cs : String) (s : St), Inv2 X s →
    Free (Unclosed X s) w → Typ.PredsP (Known X s) ps → (∀ a ∈ args, ∀ s', Known X s' a) →
    (∀ q ∈ σ, ∀ s', Known X s' q.2) → (∀ d ∈ doms, Free (Unclosed X s) d) →
    OkAt X s.next s (trecParams t n w ps dep args σ doms cs)
      (fun s' r => (∀ a ∈ r.1, ∀ s'', Known X s'' a) ∧ (∀ q ∈ r.2.1, ∀ s'', Known X s'' q.2) ∧
        ∀ d ∈ r.2.2, Free (Unclosed X s') d)
  | [], _, _, _, _, _, s, hs, _, _, ha, hσ, hd => by unfold trecParams; exact okAt_pure hs ⟨ha, hσ, hd⟩
  | (v, T) :: ps, dep, args, σ, doms, cs, s, hs, hw, ⟨hT1, hps⟩, ha, hσ, hd => by
    unfold trecParams
    refine okAt_bind (okAt_freshFree hT.good hs "x" _ (by decide) (by decide)) fun s1 a hs1 g1 ⟨hka, hn1, _, _⟩ => ?_
    have hw1 := free_unclosed_grows g1 hw
    have hT' : (T.subst σ).Preds (Known X s1) :=
      known_subst hT.good (fun q hq => hσ q hq s1) (Typ.preds_grows g1 hT1)
    refine okAt_bind (okAt_weaken (okAt_typeCheck hT ih .free false false hs1 _ hwB hw1 (hka s1) hT')
      g1.next) fun s2 q hs2 g2 hq => ?_
    refine okAt_bind (okAt_guarded' hT.good hs2 _ (free_unclosed_grows g2 hw1) (guard_of_rok hq.1 hq.2.1) (fun _ => hq.2.2) (.of_headOK hs2 hq.2.1.head))
      fun s3 _ hs3 g3 _ => ?_
    have g13 := g2.trans g3
    have g03 := g1.trans g13
    refine okAt_weaken (okAt_trecParams hwB ps dep _ _ _ cs s3 hs3 (free_unclosed_grows g13 hw1)
      (Typ.predsP_grows g03 hps) ?_ ?_ ?_) g03.next
    · intro a' h
      rcases List.mem_append.mp h with h | h
      · exact ha _ h
      · simp only [List.mem_singleton] at h; subst h; exact hka
    · intro q hq
      split at hq
      · rcases List.mem_append.mp hq with h | h
        · exact hσ _ h
        · simp only [List.mem_singleton] at h; subst h; exact hka
      · exact hσ _ hq
    · intro d h
      rcases List.mem_append.mp h with h | h
      · exact free_unclosed_grows g03 (hd _ h)
      · simp only [List.mem_singleton] at h; subst h
        exact hT.marker _ (instP_unclosed s3) _ _ _
          (Typ.preds_mono (fun _ h => Known.unclosed h) _ (Typ.preds_grows g13 hT')) (hka s3).unclosed

theorem okAt_trecFn (g : TGen) (inDomain ground : Bool) {s : St} (hs : Inv2 X s) {p : SmtTerm}
    (ps : List (SmtTerm × Typ)) (dep : Bool) (cod : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String)
    (hpB : X.isB p) (hp : Free (Unclosed X s) p) (hx : Known X s x) (hps : Typ.PredsP (Known X s) ps)
    (hcod : cod.Preds (Known X s)) :
    OkAt X s.next s (trecFn t g inDomain ground n p ps dep cod T x st cs) (fun s' k => CheckOk X s' k) := by
  unfold trecFn
  refine okAt_bind (okAt_membershipGuard hT.good hs cs hpB hp) fun s1 r hs1 g1 hr => ?_
  obtain ⟨w, c⟩ := r
  obtain ⟨hwB, hw, hc⟩ := hr
  refine okAt_bind (okAt_weaken (okAt_trecParams hT ih hwB ps dep [] [] [] cs s1 hs1 hw (Typ.predsP_grows g1 hps)
    (by simp) (by simp) (by simp)) g1.next) fun s2 r2 hs2 g2 hr2 => ?_
  obtain ⟨args, σ, doms⟩ := r2
  obtain ⟨ha, hσ, hd⟩ := hr2
  have g12 := g1.trans g2
  have happ : Known X s2 (t.apply T x args) :=
    hT.apply _ (instP_bad hT.good s2) T x args (hx.grows g12) (fun a h => ha a h s2)
  refine okAt_bind (okAt_weaken (ih g inDomain ground w _ _ st s2 hs2 hwB (free_unclosed_grows g2 hw) happ
    (known_subst hT.good (fun q h => hσ q h s2) (Typ.preds_grows g12 hcod))) g12.next) fun s3 k hs3 g3 hk =>
    okAt_pure hs3 ?_
  exact checkOk_under (Check.checkOk_assumings hk doms fun d h => free_unclosed_grows g3 (hd d h))
    (free_unclosed_grows (g2.trans g3) hw) (hc s3).unclosed (ck_of_isB hT.good hwB)

theorem okAt_trecSigma (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hpB : X.isB p) :
    ∀ (ps : List (SmtTerm × Typ)) (i : Nat) (S : SmtType) (x : SmtTerm) (st : RState)
      (σ : List (SmtTerm × SmtTerm)) (ks : List Check) (cs : String) (s : St), Inv2 X s →
    Free (Unclosed X s) p → Known X s x → Typ.PredsP (Known X s) ps → (∀ q ∈ σ, Known X s q.2) →
    (∀ k ∈ ks, CheckOk X s k) →
    OkAt X s.next s (trecSigma t g inDomain ground n p ps i S x st σ ks cs)
      (fun s' r => (∀ q ∈ r.1, Known X s' q.2) ∧ ∀ k ∈ r.2, CheckOk X s' k)
  | [], _, _, _, _, _, _, _, s, hs, _, _, _, hσ, hks => by
    unfold trecSigma; exact okAt_pure hs ⟨hσ, hks⟩
  | (v, T) :: ps, i, S, x, st, σ, ks, cs, s, hs, hp, hx, ⟨hT1, hps⟩, hσ, hks => by
    unfold trecSigma
    have hsel : Known X s (.Apply (t.tupleSel S i) x) := known_apply hT.good (Known.of_outer (hT.tupleSel S i)) hx
    refine okAt_defineFreshU hT.good hs (Nat.le_refl _) (by decide) hp hsel.unclosed hsel.unclosed
      (fun _ => .of_known hsel) fun s1 lt hs1 g1 hlt => ?_
    have hp1 := free_unclosed_grows g1 hp
    have hks1 : ∀ k ∈ ks, CheckOk X s1 k := fun k h => (hks k h).grows g1
    have hσ1 : ∀ q ∈ σ, Known X s1 q.2 := fun q h => (hσ q h).grows g1
    have hcont : ∀ s2 k, Inv2 X s2 → Grows X s.next s1 s2 → CheckOk X s2 k →
        OkAt X s.next s2 (trecSigma t g inDomain ground n p ps (i + 1) S x st (σ ++ [(v, lt)]) (ks ++ [k]) cs)
          (fun s' r => (∀ q ∈ r.1, Known X s' q.2) ∧ ∀ k ∈ r.2, CheckOk X s' k) := by
      intro s2 k hs2 g2 hk
      have g12 := g1.trans g2
      refine okAt_weaken (okAt_trecSigma g inDomain ground hpB ps (i + 1) S x st _ _ cs s2 hs2
        (free_unclosed_grows g12 hp) (hx.grows g12) (Typ.predsP_grows g12 hps) ?_ ?_) g12.next
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact (hσ1 q h).grows g2
        · simp only [List.mem_singleton] at h; subst h; exact hlt.grows g2
      · intro k' hk'
        rcases List.mem_append.mp hk' with h | h
        · exact (hks1 k' h).grows g2
        · simp only [List.mem_singleton] at h; subst h; exact hk
    dsimp only
    split
    · exact okAt_bind (okAt_weaken (ih g inDomain ground p T _ st s1 hs1 hpB hp1 (hsel.grows g1)
        (Typ.preds_grows g1 hT1)) g1.next) hcont
    · refine okAt_bind (okAt_weaken (okAt_guardedBy hT.good hs1 _ cs hpB hp1 (checkOk_all hks1).1) g1.next)
        fun s2 pv hs2 g2 hpv => ?_
      have g12 := g1.trans g2
      refine okAt_bind (okAt_weaken (ih g inDomain ground pv _ _ st s2 hs2 hpv.1 hpv.2 (hsel.grows g12)
        (known_subst hT.good (fun q h => (hσ1 q h).grows g2) (Typ.preds_grows g12 hT1))) g12.next)
        fun s3 k hs3 g3 hk => ?_
      have g13 := g12.trans g3
      refine okAt_bind (okAt_weaken (okAt_guardedResult hT.good hs3 "sr" cs (by decide) (by decide)
        (free_unclosed_grows g3 hpv.2) (free_unclosed_grows (g2.trans g3) (checkOk_all hks1).1) hk.1 hk.2.1 hk.2.2.2) g13.next)
        fun s4 r hs4 g4 hr => ?_
      exact okAt_bind (okAt_pure (Q := fun s' (k : Check) => CheckOk X s' k) hs4
        ⟨hr.1, hr.2.1, free_unclosed_grows g4 hk.2.2.1, hr.2.2⟩)
        fun s5 k' hs5 g5 hk' => hcont s5 k' hs5 ((g2.trans g3).trans (g4.trans g5)) hk'

theorem okAt_trecFields (g : TGen) (inDomain ground : Bool) {b x : SmtTerm}
    (σ : List (SmtTerm × SmtTerm)) (st : RState) (hbB : X.isB b) :
    ∀ (fs : List (SmtTerm × SmtTerm × Typ)) (s : St), Inv2 X s → Free (Unclosed X s) b → Known X s x →
    (∀ q ∈ σ, Known X s q.2) → (∀ f ∈ fs, Outer X f.2.1 ∧ f.2.2.Preds (Outer X)) →
    OkAt X s.next s (trecFields t g inDomain ground n b x σ st fs) (fun s' ks => ∀ k ∈ ks, CheckOk X s' k)
  | [], s, hs, _, _, _, _ => by unfold trecFields; exact okAt_pure hs (by simp)
  | (v, sel, T) :: fs, s, hs, hb, hx, hσ, hfs => by
    unfold trecFields
    have h1 := hfs (v, sel, T) (by simp)
    refine okAt_bind (ih g inDomain ground b _ _ st s hs hbB hb (known_apply hT.good (Known.of_outer h1.1) hx)
      (known_subst hT.good hσ (Typ.preds_mono (fun _ h => Known.of_outer h) T h1.2))) fun s1 k hs1 g1 hk => ?_
    refine okAt_bind (okAt_weaken (okAt_trecFields g inDomain ground σ st hbB fs s1 hs1 (free_unclosed_grows g1 hb)
      (hx.grows g1) (fun q h => (hσ q h).grows g1) fun f hf => hfs f (by simp [hf])) g1.next)
      fun s2 ks hs2 g2 hks => okAt_pure hs2 ?_
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | h
    · exact hk.grows g2
    · exact hks _ h

omit ih in
theorem known_test {s : St} {c : ConsDef} (one : Bool) {x : SmtTerm} (hc : Outer X c.tester) (hx : Known X s x) :
    Known X s (c.test one x) := by
  unfold ConsDef.test
  split
  · exact free_bool (bad_leaf hT.good s) _
  · exact known_apply hT.good (Known.of_outer hc) hx

theorem okAt_trecCons (g : TGen) (inDomain ground : Bool) {p x e : SmtTerm} (st : RState)
    (one : Bool) (hpB : X.isB p) {de : native_String} {Te : SmtType} (he : e = .UConst de Te) (hem : X.made de = true)
    (heb : ∀ T', ¬ X.isB (.UConst de T')) {ne : Nat} (hei : X.idx de = some ne) :
    ∀ (cons : List ConsDef) (cs : String) (s : St), Inv2 X s → Free (Unclosed X s) p → Known X s x → ne < s.next →
    de ∉ s.clauses.closed →
    (∀ c ∈ cons, Outer X c.tester ∧ ∀ f ∈ c.fields, Outer X f.2.1 ∧ f.2.2.Preds (Outer X)) →
    OkAt X s.next s (trecCons t g inDomain ground n p x e st one cons cs)
      (fun s' r => ∀ q ∈ r, Free (Unclosed X s') q.1 ∧ CheckOk X s' q.2)
  | [], _, s, hs, _, _, _, _, _ => by unfold trecCons; exact okAt_pure hs (by simp)
  | c :: cons, cs, s, hs, hp, hx, hne, hec, hcs => by
    unfold trecCons
    have hc := hcs c (by simp)
    have hrest : ∀ c ∈ cons, _ := fun c' h => hcs c' (by simp [h])
    have hnc : ∀ {s' : St}, Grows X s.next s s' → de ∉ s'.clauses.closed := fun g' =>
      g'.not_closed hec hem hei hne
    have hrec : ∀ s', Inv2 X s' → Grows X s.next s s' →
        OkAt X s.next s' (trecCons t g inDomain ground n p x e st one cons cs)
          (fun s' r => ∀ q ∈ r, Free (Unclosed X s') q.1 ∧ CheckOk X s' q.2) := fun s' hs' g' =>
      okAt_weaken (okAt_trecCons g inDomain ground st one hpB he hem heb hei cons cs s' hs'
        (free_unclosed_grows g' hp) (hx.grows g') (Nat.lt_of_lt_of_le hne g'.next) (hnc g') hrest) g'.next
    split
    · refine okAt_bind (okAt_fresh hT.good hs "b" .Bool) fun s1 b hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
      have hbB : X.isB b := hfe ▸ hT.good.freshB _
      have htest := known_test hT one hc.1 hx
      refine okAt_bind (okAt_define hs1 _ _ hf.eq hf.made (by rw [hc1]; exact hf.notClosed)
        (hf.frame (Nat.le_refl _) (by omega)) hbB (free_unclosed_grows g1 hp) (htest.grows g1).unclosed)
        fun s2 _ hs2 g2 h2 => ?_
      have hb : Free (Unclosed X s2) b := by rw [hf.eq]; exact free_closed_uconst hf.vis (by rw [h2]; simp)
      have g12 := g1.trans g2
      dsimp only
      refine okAt_bind (okAt_weaken (okAt_trecFields hT ih g inDomain ground _ st hbB c.fields s2 hs2 hb
        (hx.grows g12) ?_ hc.2) g12.next) fun s3 ks hs3 g3 hks => ?_
      · intro q hq
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hq
        exact known_apply hT.good (Known.of_outer (hc.2 f hf').1) (hx.grows g12)
      have hk := checkOk_all hks
      have g13 := g12.trans g3
      refine okAt_bind (okAt_guarded hT.good hs3 _ (free_unclosed_grows g3 hb)
        (.inr (.inl ⟨de, Te, _, by rw [he], heb, fun h => absurd h (hnc g13), hk.1⟩))
        (fun _ => by rw [he]; exact .eqC hk.2.2.2) (.of_idx (by rw [he]) fun n h => by rw [hei] at h; cases h; have := g13.next; omega)) fun s4 _ hs4 g4 _ => ?_
      have g14 := g13.trans g4
      refine okAt_bind (hrec s4 hs4 g14) fun s5 rest hs5 g5 hr => okAt_pure hs5 ?_
      intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · exact ⟨(htest.grows (g14.trans g5)).unclosed, hk.grows (g4.trans g5)⟩
      · exact hr q h
    · dsimp only
      split
      · exact okAt_bind (okAt_guarded hT.good hs _ hp (.inr (.inr not_eqForm_imp))
          (fun _ => by rw [he]; exact .imp (.of_known (known_test hT one hc.1 hx)) .uconst) (.of_not not_eqForm_imp)) fun s1 _ hs1 g1 _ =>
          hrec s1 hs1 g1
      · exact hrec s hs (Grows.refl _ s)

theorem okAt_trecTuple (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hpB : X.isB p) :
    ∀ (ts : List Typ) (S : SmtType) (i : Nat) (x : SmtTerm) (st : RState) (s : St), Inv2 X s →
    Free (Unclosed X s) p → Known X s x → Typ.PredsL (Known X s) ts →
    OkAt X s.next s (trecTuple t g inDomain ground n p ts S i x st) (fun s' ks => ∀ k ∈ ks, CheckOk X s' k)
  | [], _, _, _, _, s, hs, _, _, _ => by unfold trecTuple; exact okAt_pure hs (by simp)
  | T :: ts, S, i, x, st, s, hs, hp, hx, ⟨h1, h2⟩ => by
    unfold trecTuple
    refine okAt_bind (ih g inDomain ground p T _ st s hs hpB hp
      (known_apply hT.good (Known.of_outer (hT.tupleSel S i)) hx) h1) fun s1 k hs1 g1 hk => ?_
    refine okAt_bind (okAt_weaken (okAt_trecTuple g inDomain ground hpB ts S (i + 1) x st s1 hs1
      (free_unclosed_grows g1 hp) (hx.grows g1) (Typ.predsL_grows g1 h2)) g1.next) fun s2 ks hs2 g2 hks =>
      okAt_pure hs2 ?_
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | h
    · exact hk.grows g2
    · exact hks _ h

omit hT ih in
theorem ne_of_idx {a b : native_String} {n m : Nat} (ha : X.idx a = some n) (hb : X.idx b = some m) (h : n ≠ m) :
    a ≠ b := fun e => h (Option.some.inj (ha.symm.trans (e ▸ hb)))

omit hT ih in
theorem not_eqForm_uconst {d : native_String} {T : SmtType} : ¬ EqForm X (.UConst d T) :=
  fun ⟨_, _, _, h, _⟩ => by cases h

omit hT ih in
theorem notC_uconst (d : native_String) (T : SmtType) : notC (.UConst d T) = .not (.UConst d T) := rfl

set_option maxHeartbeats 1000000 in
theorem okAt_trecMap (g : TGen) (inDomain ground : Bool) {s : St} (hs : Inv2 X s) {p : SmtTerm}
    (tp d cod : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String) (hpB : X.isB p)
    (hp : Free (Unclosed X s) p) (hx : Known X s x) (htp : tp.Preds (Known X s)) (hd : d.Preds (Known X s))
    (hcod : cod.Preds (Known X s)) :
    OkAt X s.next s (trecMap t g inDomain ground n p tp d cod T x st cs) (fun s' k => CheckOk X s' k) := by
  have hG := hT.good
  unfold trecMap
  refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b1 hs1 g1 ⟨d1, f1, n1, c1, e1⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b2 hs2 g2 ⟨d2, f2, n2, c2, e2⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs2 "condMapEmpty" .Bool) fun s3 c hs3 g3 ⟨d3, f3, n3, c3, e3⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs3 "mapRes" .Bool) fun s4 r hs4 g4 ⟨d4, f4, n4, c4, e4⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs4 "mapKey" _ (by decide) (by decide)) fun s5 key hs5 g5 ⟨hkey, n5, c5, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs5 "mapValue" _ (by decide) (by decide))
    fun s6 value hs6 g6 ⟨hval, n6, c6, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs6 "mapDefault" _ (by decide) (by decide))
    fun s7 dflt hs7 g7 ⟨hdf, n7, c7, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs7 "mapRest" _ (by decide) (by decide))
    fun s8 rest hs8 g8 ⟨hrest, n8, c8, _⟩ => ?_
  have c01 : s1.clauses = s.clauses := c1
  have c02 : s2.clauses = s.clauses := by rw [c2, c1]
  have c03 : s3.clauses = s.clauses := by rw [c3, c2, c1]
  have c08 : s8.clauses = s.clauses := by rw [c8, c7, c6, c5, c4, c3, c2, c1]
  have g08 : Grows X s.next s s8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8))))))
  have i1 := f1.idx; have i2 := f2.idx; have i3 := f3.idx; have i4 := f4.idx
  have h12 : d1 ≠ d2 := ne_of_idx i1 i2 (by omega)
  have h13 : d1 ≠ d3 := ne_of_idx i1 i3 (by omega)
  have h14 : d4 ≠ d1 := ne_of_idx i4 i1 (by omega)
  have h24 : d4 ≠ d2 := ne_of_idx i4 i2 (by omega)
  have h23 : d2 ≠ d3 := ne_of_idx i2 i3 (by omega)
  have h34 : d4 ≠ d3 := ne_of_idx i4 i3 (by omega)
  have hnb3 := notB_fresh hG (by decide) (e3 ▸ f3.eq)
  have hnb4 := notB_fresh hG (by decide) (e4 ▸ f4.eq)
  have hb1B : X.isB b1 := e1 ▸ hG.freshB _
  have hb2B : X.isB b2 := e2 ▸ hG.freshB _
  have hp8 := free_unclosed_grows g08 hp
  have hx8 := hx.grows g08
  have hE : Known X s8 (.eq x (t.emptyMap T dflt)) :=
    free_eq (bad_leaf hG s8) hx8 (hT.emptyMap _ (instP_bad hG s8) T dflt (hdf s8))
  have hnc3 : d3 ∉ s8.clauses.closed := by rw [c08, ← c02]; exact f3.notClosed
  have hnc4 : d4 ∉ s8.clauses.closed := by rw [c08, ← c03]; exact f4.notClosed
  -- the test of emptiness
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs8 _ hp8 (.inr (.inl ⟨d3, .Bool, _, by rw [f3.eq], hnb3,
    fun h => absurd h hnc3, hE.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known hE)) (.of_fresh f3 (by have := g08.next; omega) rfl)) (by omega) fun s9 _ hs9 g9 _ => ?_
  have m9 := g9.next
  have hnc4' : d4 ∉ s9.clauses.closed := g9.not_closed hnc4 f4.made i4 (by omega)
  have hne3 : c ≠ .eq x (t.emptyMap T dflt) := by rw [f3.eq]; intro h; cases h
  refine okAt_bind (okAt_meaningU hs9 c _ (fun d' T' e _ n' hn' => by
    rw [f3.eq] at e; cases e; rw [i3] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (hE.grows g9).unclosed) fun s10 _ hs10 g10 h10 => ?_
  have m10 := g10.next
  have hc10 : d3 ∈ s10.clauses.closed := h10.1 hne3 d3 _ f3.eq
  have hcl10 : s10.clauses.closed = s9.clauses.closed ++ [d3] := by rw [h10.2 hne3, f3.eq]; rfl
  have g010 := (g08.trans (g9.weaken (by omega))).trans g10
  have hp10 := free_unclosed_grows g010 hp
  have hc : Free (Unclosed X s10) c := by rw [f3.eq]; exact free_closed_uconst f3.vis hc10
  have hne1 := andC_blocker_ne hG hpB (f3.eq ▸ hnb3 .Bool) (.inl ⟨d3, .Bool, f3.eq⟩)
  have hv1 : Free (Unclosed X s10) (andC [p, c]) := free_andC (unclosed_leaf s10) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hp10
    · exact hc)
  refine okAt_bind (okAt_defineBlocker hs10 cs f1.eq (fun _ n' hn' => by
    rw [i1] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne1 c' T')) hv1 (fun e => hne1 d1 .Bool (f1.eq ▸ e).symm)) fun s11 _ hs11 g11 h11 => ?_
  have m11 := g11.next
  have hnot : notC c = .not c := by rw [f3.eq]; rfl
  have hnbn : ¬ X.isB (notC c) := by
    rw [hnot]; intro h; obtain ⟨_, _, h'⟩ := hG.leaf _ h; cases h'
  have hne2 := andC_blocker_ne hG hpB hnbn (.inr ⟨d3, .Bool, by rw [hnot, f3.eq]⟩)
  have hv2 : Free (Unclosed X s11) (andC [p, notC c]) := free_andC (unclosed_leaf s11) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact free_unclosed_grows g11 hp10
    · rw [hnot]; exact free_not (unclosed_leaf s11) (free_unclosed_grows g11 hc))
  have g011 := g010.trans g11
  refine okAt_bind (okAt_defineBlocker hs11 cs f2.eq (fun _ n' hn' => by
    rw [i2] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne2 c' T')) hv2 (fun e => hne2 d2 .Bool (f2.eq ▸ e).symm)) fun s12 _ hs12 g12 h12' => ?_
  have m12 := g12.next
  have hnc412 : d4 ∉ s12.clauses.closed := by
    rw [h12'.2, h11.2, hcl10]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨⟨hnc4', h34⟩, h14⟩, h24⟩
  have g012 := g011.trans g12
  have hb1 : Free (Unclosed X s12) b1 := by rw [f1.eq]; exact free_unclosed_grows g12 (free_closed_uconst f1.vis h11.1)
  have hb2 : Free (Unclosed X s12) b2 := by rw [f2.eq]; exact free_closed_uconst f2.vis h12'.1
  -- the two paths
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs12 _ hb1 (.inr (.inr (by rw [f4.eq]; exact not_eqForm_uconst))) (fun _ => by rw [f4.eq]; exact .uconst) (.of_not (by rw [f4.eq]; exact not_eqForm_uconst)))
    (by omega) fun s13 _ hs13 g13 _ => ?_
  have m13 := g13.next
  have hasm : Known X s13 (.eq x (t.mapUpdated T rest key value)) :=
    free_eq (bad_leaf hG s13) (hx.grows (g012.trans (g13.weaken (by omega))))
      (hT.mapUpdated _ (instP_bad hG s13) T rest key value (hrest s13) (hkey s13) (hval s13))
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs13 _ (free_unclosed_grows g13 hb2) (.inl hasm) (fun _ => CallsKnown.of_known hasm) (.of_known hs13 hasm)) (by omega)
    fun s14 _ hs14 g14 _ => ?_
  have m14 := g14.next
  have g1314 := g13.trans g14
  have g014 := g012.trans (g1314.weaken (by omega))
  have hnc4_14 : d4 ∉ s14.clauses.closed := g1314.not_closed hnc412 f4.made i4 (by omega)
  have hb2_14 := free_unclosed_grows g1314 hb2
  -- the checks of the parts
  refine okAt_bind' (ih g inDomain ground b2 tp rest _ s14 hs14 hb2B hb2_14 (hrest s14) (Typ.preds_grows g014 htp))
    (by omega) fun s15 k1 hs15 g15 hk1 => ?_
  have m15 := g15.next
  have g015 := g014.trans (g15.weaken (by omega))
  refine okAt_bind' (ih g inDomain ground b2 d key st s15 hs15 hb2B (free_unclosed_grows g15 hb2_14) (hkey s15)
    (Typ.preds_grows g015 hd)) (by omega) fun s16 k2 hs16 g16 hk2 => ?_
  have m16 := g16.next
  have g016 := g015.trans (g16.weaken (by omega))
  refine okAt_bind' (ih g inDomain ground b2 cod value st s16 hs16 hb2B
    (free_unclosed_grows (g15.trans (g16.weaken (by omega))) hb2_14) (hval s16) (Typ.preds_grows g016 hcod))
    (by omega) fun s17 k3 hs17 g17 hk3 => ?_
  have m17 := g17.next
  have g1417 : Grows X s14.next s14 s17 := (g15.trans (g16.weaken (by omega))).trans (g17.weaken (by omega))
  have g017 := g014.trans (g1417.weaken (k := s.next) (by omega))
  have hnc4_17 : d4 ∉ s17.clauses.closed := g1417.not_closed hnc4_14 f4.made i4 (by omega)
  have hasm17 := (hasm.grows g14).grows g1417
  have hpts : CheckOk X s17 (((k1.and2 k2).and2 k3).assuming (.eq x (t.mapUpdated T rest key value))) :=
    checkOk_assuming (checkOk_and2 (checkOk_and2 (hk1.grows (g16.trans (g17.weaken (by omega))))
      (hk2.grows g17)) hk3) hasm17.unclosed
  have g1017 : Grows X s.next s10 s17 := (g11.trans g12).trans ((g1314.weaken (k := s.next) (by omega)).trans
    (g1417.weaken (k := s.next) (by omega)))
  have hc17 : Free (Unclosed X s17) c := free_unclosed_grows g1017 hc
  have hb2_17 := free_unclosed_grows g1417 hb2_14
  refine okAt_bind (okAt_definition hG hs17 cs f4.eq f4.made hnb4 hnc4_17
    (fun n' hn' => by rw [i4] at hn'; cases hn'; exact ⟨by omega, by omega⟩) hb2_17 hpts.1
    (free_ite (unclosed_leaf s17) hc17 (free_bool (unclosed_leaf s17) true) hpts.1) hpts.2.2.2) fun s18 _ hs18 g18 h18 => ?_
  have g018 := g017.trans g18
  refine okAt_bind' (ih g inDomain ground p cod dflt st s18 hs18 hpB (free_unclosed_grows g018 hp) (hdf s18)
    (Typ.preds_grows g018 hcod)) (by have := g18.next; omega) fun s19 kd hs19 g19 hkd => ?_
  have g019 := g018.trans (g19.weaken (by have := g18.next; omega))
  refine okAt_bind' (okAt_storeReads hT hs19 g tp cod inDomain (Typ.preds_grows g019 htp) (hx.grows g019))
    (by have := g18.next; have := g19.next; omega) fun s20 kr hs20 g20 hkr => okAt_pure hs20 ?_
  have g1820 : Grows X s.next s18 s20 := (g19.weaken (by have := g18.next; omega)).trans
    (g20.weaken (by have := g18.next; have := g19.next; omega))
  refine checkOk_and2 (checkOk_and2 (hkd.grows g20) ⟨?_, rok_uconst' f4.eq, ?_, by rw [f4.eq]; exact .uconst⟩) hkr
  · rw [f4.eq]; exact free_unclosed_grows g1820 (free_closed_uconst f4.vis h18.1)
  · have g818 : Grows X s.next s8 s18 := (g9.weaken (k := s.next) (by omega)).trans (g10.trans (g1017.trans g18))
    exact free_unclosed_grows g1820 (free_ite (unclosed_leaf s18) (hE.grows g818).unclosed
      (free_bool (unclosed_leaf s18) true) (free_unclosed_grows g18 hpts.2.2.1))
set_option maxHeartbeats 1000000 in
theorem okAt_trecSet (g : TGen) (inDomain ground : Bool) {s : St} (hs : Inv2 X s) {p : SmtTerm}
    (tp b : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String) (hpB : X.isB p)
    (hp : Free (Unclosed X s) p) (hx : Known X s x) (htp : tp.Preds (Known X s)) (hb : b.Preds (Known X s)) :
    OkAt X s.next s (trecSet t g inDomain ground n p tp b T x st cs) (fun s' k => CheckOk X s' k) := by
  have hG := hT.good
  unfold trecSet
  refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b1 hs1 g1 ⟨d1, f1, n1, c1, e1⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b2 hs2 g2 ⟨d2, f2, n2, c2, e2⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs2 "condSetEmpty" .Bool) fun s3 c hs3 g3 ⟨d3, f3, n3, c3, e3⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs3 "setRes" .Bool) fun s4 r hs4 g4 ⟨d4, f4, n4, c4, e4⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs4 "setElem" _ (by decide) (by decide)) fun s5 elem hs5 g5 ⟨helem, n5, c5, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs5 "setRest" _ (by decide) (by decide))
    fun s8 rest hs8 g8 ⟨hrest, n8, c8, _⟩ => ?_
  have c01 : s1.clauses = s.clauses := c1
  have c02 : s2.clauses = s.clauses := by rw [c2, c1]
  have c03 : s3.clauses = s.clauses := by rw [c3, c2, c1]
  have c08 : s8.clauses = s.clauses := by rw [c8, c5, c4, c3, c2, c1]
  have g08 : Grows X s.next s s8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans g8))))
  have i1 := f1.idx; have i2 := f2.idx; have i3 := f3.idx; have i4 := f4.idx
  have h12 : d1 ≠ d2 := ne_of_idx i1 i2 (by omega)
  have h13 : d1 ≠ d3 := ne_of_idx i1 i3 (by omega)
  have h14 : d4 ≠ d1 := ne_of_idx i4 i1 (by omega)
  have h24 : d4 ≠ d2 := ne_of_idx i4 i2 (by omega)
  have h23 : d2 ≠ d3 := ne_of_idx i2 i3 (by omega)
  have h34 : d4 ≠ d3 := ne_of_idx i4 i3 (by omega)
  have hnb3 := notB_fresh hG (by decide) (e3 ▸ f3.eq)
  have hnb4 := notB_fresh hG (by decide) (e4 ▸ f4.eq)
  have hb1B : X.isB b1 := e1 ▸ hG.freshB _
  have hb2B : X.isB b2 := e2 ▸ hG.freshB _
  have hp8 := free_unclosed_grows g08 hp
  have hx8 := hx.grows g08
  have hE : Known X s8 (.eq x (t.emptySet T)) :=
    free_eq (bad_leaf hG s8) hx8 (Known.of_outer (hT.emptySet T))
  have hnc3 : d3 ∉ s8.clauses.closed := by rw [c08, ← c02]; exact f3.notClosed
  have hnc4 : d4 ∉ s8.clauses.closed := by rw [c08, ← c03]; exact f4.notClosed
  -- the test of emptiness
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs8 _ hp8 (.inr (.inl ⟨d3, .Bool, _, by rw [f3.eq], hnb3,
    fun h => absurd h hnc3, hE.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known hE)) (.of_fresh f3 (by have := g08.next; omega) rfl)) (by omega) fun s9 _ hs9 g9 _ => ?_
  have m9 := g9.next
  have hnc4' : d4 ∉ s9.clauses.closed := g9.not_closed hnc4 f4.made i4 (by omega)
  have hne3 : c ≠ .eq x (t.emptySet T) := by rw [f3.eq]; intro h; cases h
  refine okAt_bind (okAt_meaningU hs9 c _ (fun d' T' e _ n' hn' => by
    rw [f3.eq] at e; cases e; rw [i3] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (hE.grows g9).unclosed) fun s10 _ hs10 g10 h10 => ?_
  have m10 := g10.next
  have hc10 : d3 ∈ s10.clauses.closed := h10.1 hne3 d3 _ f3.eq
  have hcl10 : s10.clauses.closed = s9.clauses.closed ++ [d3] := by rw [h10.2 hne3, f3.eq]; rfl
  have g010 := (g08.trans (g9.weaken (by omega))).trans g10
  have hp10 := free_unclosed_grows g010 hp
  have hc : Free (Unclosed X s10) c := by rw [f3.eq]; exact free_closed_uconst f3.vis hc10
  have hne1 := andC_blocker_ne hG hpB (f3.eq ▸ hnb3 .Bool) (.inl ⟨d3, .Bool, f3.eq⟩)
  have hv1 : Free (Unclosed X s10) (andC [p, c]) := free_andC (unclosed_leaf s10) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hp10
    · exact hc)
  refine okAt_bind (okAt_defineBlocker hs10 cs f1.eq (fun _ n' hn' => by
    rw [i1] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne1 c' T')) hv1 (fun e => hne1 d1 .Bool (f1.eq ▸ e).symm)) fun s11 _ hs11 g11 h11 => ?_
  have m11 := g11.next
  have hnot : notC c = .not c := by rw [f3.eq]; rfl
  have hnbn : ¬ X.isB (notC c) := by
    rw [hnot]; intro h; obtain ⟨_, _, h'⟩ := hG.leaf _ h; cases h'
  have hne2 := andC_blocker_ne hG hpB hnbn (.inr ⟨d3, .Bool, by rw [hnot, f3.eq]⟩)
  have hv2 : Free (Unclosed X s11) (andC [p, notC c]) := free_andC (unclosed_leaf s11) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact free_unclosed_grows g11 hp10
    · rw [hnot]; exact free_not (unclosed_leaf s11) (free_unclosed_grows g11 hc))
  have g011 := g010.trans g11
  refine okAt_bind (okAt_defineBlocker hs11 cs f2.eq (fun _ n' hn' => by
    rw [i2] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne2 c' T')) hv2 (fun e => hne2 d2 .Bool (f2.eq ▸ e).symm)) fun s12 _ hs12 g12 h12' => ?_
  have m12 := g12.next
  have hnc412 : d4 ∉ s12.clauses.closed := by
    rw [h12'.2, h11.2, hcl10]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨⟨hnc4', h34⟩, h14⟩, h24⟩
  have g012 := g011.trans g12
  have hb1 : Free (Unclosed X s12) b1 := by rw [f1.eq]; exact free_unclosed_grows g12 (free_closed_uconst f1.vis h11.1)
  have hb2 : Free (Unclosed X s12) b2 := by rw [f2.eq]; exact free_closed_uconst f2.vis h12'.1
  -- the two paths
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs12 _ hb1 (.inr (.inr (by rw [f4.eq]; exact not_eqForm_uconst))) (fun _ => by rw [f4.eq]; exact .uconst) (.of_not (by rw [f4.eq]; exact not_eqForm_uconst)))
    (by omega) fun s13 _ hs13 g13 _ => ?_
  have m13 := g13.next
  have hasm : Known X s13 (.eq x (t.setAdd T elem rest)) :=
    free_eq (bad_leaf hG s13) (hx.grows (g012.trans (g13.weaken (by omega))))
      (hT.setAdd _ (instP_bad hG s13) T elem rest (helem s13) (hrest s13))
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs13 _ (free_unclosed_grows g13 hb2) (.inl hasm) (fun _ => CallsKnown.of_known hasm) (.of_known hs13 hasm)) (by omega)
    fun s14 _ hs14 g14 _ => ?_
  have m14 := g14.next
  have g1314 := g13.trans g14
  have g014 := g012.trans (g1314.weaken (by omega))
  have hnc4_14 : d4 ∉ s14.clauses.closed := g1314.not_closed hnc412 f4.made i4 (by omega)
  have hb2_14 := free_unclosed_grows g1314 hb2
  -- the checks of the parts
  refine okAt_bind' (ih g inDomain ground b2 tp rest _ s14 hs14 hb2B hb2_14 (hrest s14) (Typ.preds_grows g014 htp))
    (by omega) fun s15 k1 hs15 g15 hk1 => ?_
  have m15 := g15.next
  have g015 := g014.trans (g15.weaken (by omega))
  refine okAt_bind' (ih g inDomain ground b2 b elem st s15 hs15 hb2B (free_unclosed_grows g15 hb2_14) (helem s15)
    (Typ.preds_grows g015 hb)) (by omega) fun s17 k2 hs17 g17 hk2 => ?_
  have m17 := g17.next
  have g1417 : Grows X s14.next s14 s17 := g15.trans (g17.weaken (by omega))
  have g017 := g014.trans (g1417.weaken (k := s.next) (by omega))
  have hnc4_17 : d4 ∉ s17.clauses.closed := g1417.not_closed hnc4_14 f4.made i4 (by omega)
  have hasm17 := (hasm.grows g14).grows g1417
  have hpts : CheckOk X s17 ((Check.mk (andC [k1.result, k2.result]) (andC [k2.source, k1.source])).assuming
      (.eq x (t.setAdd T elem rest))) := by
    have hk1' := hk1.grows g17
    refine checkOk_assuming ⟨free_andC (unclosed_leaf s17) ?_, rok_andC ?_, free_andC (unclosed_leaf s17) ?_,
      ck_andC ?_⟩ hasm17.unclosed
    all_goals
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    · rcases hy with rfl | rfl
      · exact hk1'.1
      · exact hk2.1
    · rcases hy with rfl | rfl
      · exact hk1'.2.1
      · exact hk2.2.1
    · rcases hy with rfl | rfl
      · exact hk2.2.2.1
      · exact hk1'.2.2.1
    · rcases hy with rfl | rfl
      · exact hk1'.2.2.2
      · exact hk2.2.2.2
  have g1017 : Grows X s.next s10 s17 := (g11.trans g12).trans ((g1314.weaken (k := s.next) (by omega)).trans
    (g1417.weaken (k := s.next) (by omega)))
  have hc17 : Free (Unclosed X s17) c := free_unclosed_grows g1017 hc
  have hb2_17 := free_unclosed_grows g1417 hb2_14
  refine okAt_bind (okAt_definition hG hs17 cs f4.eq f4.made hnb4 hnc4_17
    (fun n' hn' => by rw [i4] at hn'; cases hn'; exact ⟨by omega, by omega⟩) hb2_17 hpts.1
    (free_ite (unclosed_leaf s17) hc17 (free_bool (unclosed_leaf s17) true) hpts.1) hpts.2.2.2) fun s18 _ hs18 g18 h18 => ?_
  have g018 := g017.trans g18
  refine okAt_bind' (okAt_storeReads hT hs18 g tp b inDomain (Typ.preds_grows g018 htp) (hx.grows g018))
    (by have := g18.next; omega) fun s20 kr hs20 g20 hkr => okAt_pure hs20 ?_
  have g1820 : Grows X s.next s18 s20 := g20.weaken (by have := g18.next; omega)
  refine checkOk_and2 ⟨?_, rok_uconst' f4.eq, ?_, by rw [f4.eq]; exact .uconst⟩ hkr
  · rw [f4.eq]; exact free_unclosed_grows g1820 (free_closed_uconst f4.vis h18.1)
  · have g818 : Grows X s.next s8 s18 := (g9.weaken (k := s.next) (by omega)).trans (g10.trans (g1017.trans g18))
    exact free_unclosed_grows g1820 (free_ite (unclosed_leaf s18) (hE.grows g818).unclosed
      (free_bool (unclosed_leaf s18) true) (free_unclosed_grows g18 hpts.2.2.1))

set_option maxHeartbeats 1000000 in
theorem okAt_trecBag (g : TGen) (inDomain ground : Bool) {s : St} (hs : Inv2 X s) {p : SmtTerm}
    (tp b : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String) (hpB : X.isB p)
    (hp : Free (Unclosed X s) p) (hx : Known X s x) (htp : tp.Preds (Known X s)) (hb : b.Preds (Known X s)) :
    OkAt X s.next s (trecBag t g inDomain ground n p tp b T x st cs) (fun s' k => CheckOk X s' k) := by
  have hG := hT.good
  unfold trecBag
  refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b1 hs1 g1 ⟨d1, f1, n1, c1, e1⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b2 hs2 g2 ⟨d2, f2, n2, c2, e2⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs2 "condBagEmpty" .Bool) fun s3 c hs3 g3 ⟨d3, f3, n3, c3, e3⟩ => ?_
  refine okAt_bind (okAt_fresh hG hs3 "bagRes" .Bool) fun s4 r hs4 g4 ⟨d4, f4, n4, c4, e4⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs4 "bagElem" _ (by decide) (by decide)) fun s5 elem hs5 g5 ⟨helem, n5, c5, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs5 "bagMult" _ (by decide) (by decide))
    fun s6 mult hs6 g6 ⟨hmult, n6, c6, _⟩ => ?_
  refine okAt_bind (okAt_freshFree hG hs6 "bagRest" _ (by decide) (by decide))
    fun s8 rest hs8 g8 ⟨hrest, n8, c8, _⟩ => ?_
  have c01 : s1.clauses = s.clauses := c1
  have c02 : s2.clauses = s.clauses := by rw [c2, c1]
  have c03 : s3.clauses = s.clauses := by rw [c3, c2, c1]
  have c08 : s8.clauses = s.clauses := by rw [c8, c6, c5, c4, c3, c2, c1]
  have g08 : Grows X s.next s s8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g8)))))
  have i1 := f1.idx; have i2 := f2.idx; have i3 := f3.idx; have i4 := f4.idx
  have h12 : d1 ≠ d2 := ne_of_idx i1 i2 (by omega)
  have h13 : d1 ≠ d3 := ne_of_idx i1 i3 (by omega)
  have h14 : d4 ≠ d1 := ne_of_idx i4 i1 (by omega)
  have h24 : d4 ≠ d2 := ne_of_idx i4 i2 (by omega)
  have h23 : d2 ≠ d3 := ne_of_idx i2 i3 (by omega)
  have h34 : d4 ≠ d3 := ne_of_idx i4 i3 (by omega)
  have hnb3 := notB_fresh hG (by decide) (e3 ▸ f3.eq)
  have hnb4 := notB_fresh hG (by decide) (e4 ▸ f4.eq)
  have hb1B : X.isB b1 := e1 ▸ hG.freshB _
  have hb2B : X.isB b2 := e2 ▸ hG.freshB _
  have hp8 := free_unclosed_grows g08 hp
  have hx8 := hx.grows g08
  have hE : Known X s8 (.eq x (t.emptyBag T)) :=
    free_eq (bad_leaf hG s8) hx8 (Known.of_outer (hT.emptyBag T))
  have hnc3 : d3 ∉ s8.clauses.closed := by rw [c08, ← c02]; exact f3.notClosed
  have hnc4 : d4 ∉ s8.clauses.closed := by rw [c08, ← c03]; exact f4.notClosed
  -- the test of emptiness
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs8 _ hp8 (.inr (.inl ⟨d3, .Bool, _, by rw [f3.eq], hnb3,
    fun h => absurd h hnc3, hE.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known hE)) (.of_fresh f3 (by have := g08.next; omega) rfl)) (by omega) fun s9 _ hs9 g9 _ => ?_
  have m9 := g9.next
  have hnc4' : d4 ∉ s9.clauses.closed := g9.not_closed hnc4 f4.made i4 (by omega)
  have hne3 : c ≠ .eq x (t.emptyBag T) := by rw [f3.eq]; intro h; cases h
  refine okAt_bind (okAt_meaningU hs9 c _ (fun d' T' e _ n' hn' => by
    rw [f3.eq] at e; cases e; rw [i3] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (hE.grows g9).unclosed) fun s10 _ hs10 g10 h10 => ?_
  have m10 := g10.next
  have hc10 : d3 ∈ s10.clauses.closed := h10.1 hne3 d3 _ f3.eq
  have hcl10 : s10.clauses.closed = s9.clauses.closed ++ [d3] := by rw [h10.2 hne3, f3.eq]; rfl
  have g010 := (g08.trans (g9.weaken (by omega))).trans g10
  have hp10 := free_unclosed_grows g010 hp
  have hc : Free (Unclosed X s10) c := by rw [f3.eq]; exact free_closed_uconst f3.vis hc10
  have hne1 := andC_blocker_ne hG hpB (f3.eq ▸ hnb3 .Bool) (.inl ⟨d3, .Bool, f3.eq⟩)
  have hv1 : Free (Unclosed X s10) (andC [p, c]) := free_andC (unclosed_leaf s10) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hp10
    · exact hc)
  refine okAt_bind (okAt_defineBlocker hs10 cs f1.eq (fun _ n' hn' => by
    rw [i1] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne1 c' T')) hv1 (fun e => hne1 d1 .Bool (f1.eq ▸ e).symm)) fun s11 _ hs11 g11 h11 => ?_
  have m11 := g11.next
  have hnot : notC c = .not c := by rw [f3.eq]; rfl
  have hnbn : ¬ X.isB (notC c) := by
    rw [hnot]; intro h; obtain ⟨_, _, h'⟩ := hG.leaf _ h; cases h'
  have hne2 := andC_blocker_ne hG hpB hnbn (.inr ⟨d3, .Bool, by rw [hnot, f3.eq]⟩)
  have hv2 : Free (Unclosed X s11) (andC [p, notC c]) := free_andC (unclosed_leaf s11) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact free_unclosed_grows g11 hp10
    · rw [hnot]; exact free_not (unclosed_leaf s11) (free_unclosed_grows g11 hc))
  have g011 := g010.trans g11
  refine okAt_bind (okAt_defineBlocker hs11 cs f2.eq (fun _ n' hn' => by
    rw [i2] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
    (fun c' T' e => absurd e (hne2 c' T')) hv2 (fun e => hne2 d2 .Bool (f2.eq ▸ e).symm)) fun s12 _ hs12 g12 h12' => ?_
  have m12 := g12.next
  have hnc412 : d4 ∉ s12.clauses.closed := by
    rw [h12'.2, h11.2, hcl10]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨⟨hnc4', h34⟩, h14⟩, h24⟩
  have g012 := g011.trans g12
  have hb1 : Free (Unclosed X s12) b1 := by rw [f1.eq]; exact free_unclosed_grows g12 (free_closed_uconst f1.vis h11.1)
  have hb2 : Free (Unclosed X s12) b2 := by rw [f2.eq]; exact free_closed_uconst f2.vis h12'.1
  -- the two paths
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs12 _ hb1 (.inr (.inr (by rw [f4.eq]; exact not_eqForm_uconst))) (fun _ => by rw [f4.eq]; exact .uconst) (.of_not (by rw [f4.eq]; exact not_eqForm_uconst)))
    (by omega) fun s13 _ hs13 g13 _ => ?_
  have m13 := g13.next
  have hasm : Known X s13 (.eq x (t.bagAdd T elem mult rest)) :=
    free_eq (bad_leaf hG s13) (hx.grows (g012.trans (g13.weaken (by omega))))
      (hT.bagAdd _ (instP_bad hG s13) T elem mult rest (helem s13) (hmult s13) (hrest s13))
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs13 _ (free_unclosed_grows g13 hb2) (.inl hasm) (fun _ => CallsKnown.of_known hasm) (.of_known hs13 hasm)) (by omega)
    fun s14a _ hs14a g14a _ => ?_
  have m14a := g14a.next
  refine okAt_bind' (okAt_guarded (k := s8.next) hG hs14a _ (free_unclosed_grows (g13.trans g14a) hb2)
    (.inr (.inr (fun ⟨_, _, _, h, _⟩ => by cases h))) (fun _ => .op (fun _ _ h => by cases h) fun a ha => by
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact .of_known (hmult _)
      · exact .op (fun _ _ h => by cases h) (fun _ h => by simp [argsOf] at h)) (.of_not (fun ⟨_, _, _, h, _⟩ => by cases h))) (by omega) fun s14 _ hs14 g14b _ => ?_
  have g14 : Grows X s8.next s13 s14 := g14a.trans g14b
  have m14 := g14.next
  have g1314 := g13.trans g14
  have g014 := g012.trans (g1314.weaken (by omega))
  have hnc4_14 : d4 ∉ s14.clauses.closed := g1314.not_closed hnc412 f4.made i4 (by omega)
  have hb2_14 := free_unclosed_grows g1314 hb2
  -- the checks of the parts
  refine okAt_bind' (ih g inDomain ground b2 tp rest _ s14 hs14 hb2B hb2_14 (hrest s14) (Typ.preds_grows g014 htp))
    (by omega) fun s15 k1 hs15 g15 hk1 => ?_
  have m15 := g15.next
  have g015 := g014.trans (g15.weaken (by omega))
  refine okAt_bind' (ih g inDomain ground b2 b elem st s15 hs15 hb2B (free_unclosed_grows g15 hb2_14) (helem s15)
    (Typ.preds_grows g015 hb)) (by omega) fun s16 k2 hs16 g16 hk2 => ?_
  have m16 := g16.next
  refine okAt_bind' (ih g inDomain ground b2 (.other .Int) mult st s16 hs16 hb2B
    (free_unclosed_grows (g15.trans (g16.weaken (by omega))) hb2_14) (hmult s16) trivial)
    (by omega) fun s17 k3 hs17 g17 hk3 => ?_
  have m17 := g17.next
  have g1417 : Grows X s14.next s14 s17 := (g15.trans (g16.weaken (by omega))).trans (g17.weaken (by omega))
  have g017 := g014.trans (g1417.weaken (k := s.next) (by omega))
  have hnc4_17 : d4 ∉ s17.clauses.closed := g1417.not_closed hnc4_14 f4.made i4 (by omega)
  have hasm17 := (hasm.grows g14).grows g1417
  have hpos : Free (Unclosed X s17) (.gt mult (.Numeral 0)) :=
    free_of_args (unclosed_leaf s17) (by simp [argsOf]) (by
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      · exact (hmult s17).unclosed
      · exact ⟨fun ⟨_, _, _, hn, _⟩ => by simp [mentionsName] at hn, by simp [argsOf], by simp [bodiesOf]⟩)
  have hpts : CheckOk X s17 ((((k1.and2 k2).and2 k3).assuming (.gt mult (.Numeral 0))).assuming
      (.eq x (t.bagAdd T elem mult rest))) :=
    checkOk_assuming (checkOk_assuming (checkOk_and2 (checkOk_and2 (hk1.grows (g16.trans (g17.weaken (by omega))))
      (hk2.grows g17)) hk3) hpos) hasm17.unclosed
  have g1017 : Grows X s.next s10 s17 := (g11.trans g12).trans ((g1314.weaken (k := s.next) (by omega)).trans
    (g1417.weaken (k := s.next) (by omega)))
  have hc17 : Free (Unclosed X s17) c := free_unclosed_grows g1017 hc
  have hb2_17 := free_unclosed_grows g1417 hb2_14
  refine okAt_bind (okAt_definition hG hs17 cs f4.eq f4.made hnb4 hnc4_17
    (fun n' hn' => by rw [i4] at hn'; cases hn'; exact ⟨by omega, by omega⟩) hb2_17 hpts.1
    (free_ite (unclosed_leaf s17) hc17 (free_bool (unclosed_leaf s17) true) hpts.1) hpts.2.2.2) fun s18 _ hs18 g18 h18 => ?_
  have g018 := g017.trans g18
  refine okAt_bind' (okAt_storeReads hT hs18 g tp b inDomain (Typ.preds_grows g018 htp) (hx.grows g018))
    (by have := g18.next; omega) fun s20 kr hs20 g20 hkr => okAt_pure hs20 ?_
  have g1820 : Grows X s.next s18 s20 := g20.weaken (by have := g18.next; omega)
  refine checkOk_and2 ⟨?_, rok_uconst' f4.eq, ?_, by rw [f4.eq]; exact .uconst⟩ hkr
  · rw [f4.eq]; exact free_unclosed_grows g1820 (free_closed_uconst f4.vis h18.1)
  · have g818 : Grows X s.next s8 s18 := (g9.weaken (k := s.next) (by omega)).trans (g10.trans (g1017.trans g18))
    exact free_unclosed_grows g1820 (free_ite (unclosed_leaf s18) (hE.grows g818).unclosed
      (free_bool (unclosed_leaf s18) true) (free_unclosed_grows g18 hpts.2.2.1))

end

/-! ## The cases of the generator -/

theorem free_branches {s : St} {f : Check → SmtTerm} :
    ∀ {stored : List (SmtTerm × Check)}, (∀ q ∈ stored, Free (Unclosed X s) q.1 ∧ Free (Unclosed X s) (f q.2)) →
    Free (Unclosed X s) (stored.foldr (fun (tst, k) rest => SmtTerm.ite tst (f k) rest) (.Boolean true))
  | [], _ => free_bool (unclosed_leaf s) true
  | q :: qs, h => by
    obtain ⟨tst, k⟩ := q
    have h0 := h (tst, k) (List.mem_cons_self ..)
    exact free_ite (unclosed_leaf s) h0.1 h0.2 (free_branches fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem branches_ne {f : Check → SmtTerm} {d : native_String} {T : SmtType} :
    ∀ stored : List (SmtTerm × Check), stored.foldr (fun (tst, k) rest => SmtTerm.ite tst (f k) rest) (.Boolean true) ≠
      .UConst d T
  | [] => fun h => by cases h
  | _ :: _ => fun h => by simp at h

theorem trecRanked_zero {t : TOps} : TrecRanked t X 0 := by
  intro g inDomain ground p tp x st s hs _ _ _ _
  unfold trec
  exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 _ _ => okAt_pure hs1 (checkOk_trivial s1)

set_option maxHeartbeats 4000000 in
theorem trecRanked_succ {t : TOps} (hT : TGood2 t X) {n : Nat} (ih : TrecRanked t X n) :
    TrecRanked t X (n + 1) := by
  intro g inDomain ground p tp x st s hs hpB hp hx htp
  have hG := hT.good
  have htriv := checkOk_trivial (X := X) s
  cases tp with
  | other _ =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 _ _ => okAt_pure hs1 (checkOk_trivial s1)
  | param i _ =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · refine okAt_bind (okAt_meaningU hs _ _ (fun d T e hm => by
        have h0 := hT.typeParam i; rw [e] at h0; simp [h0.not_made] at hm)
        (hT.inhabited i).unclosed) fun s1 _ hs1 _ _ => okAt_pure hs1
        ⟨(hT.typeParam i).unclosed, rok_of_known hG (Known.of_outer (hT.typeParam i)), (hT.inhabited i).unclosed,
          .of_known (Known.of_outer (hT.typeParam i))⟩
    · exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 _ _ => okAt_pure hs1 (checkOk_trivial s1)
  | fn ds cod T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · exact okAt_trecFn hT ih _ _ _ hs _ _ _ _ _ _ hpB hp hx (Typ.predsP_of_predsL _ htp.1) htp.2
    · exact okAt_storeType hT hs _ _ _ _ htp hx
  | pi ps cod T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · exact okAt_trecFn hT ih _ _ _ hs _ _ _ _ _ _ hpB hp hx htp.1 htp.2
    · exact okAt_storeType hT hs _ _ _ _ htp hx
  | map d cod T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · refine okAt_bind (okAt_membershipGuard hG hs _ hpB hp) fun s1 r hs1 g1 hr => ?_
      obtain ⟨w, c⟩ := r
      obtain ⟨hwB, hw, hc⟩ := hr
      refine okAt_bind (okAt_freshFree hG hs1 "key" _ (by decide) (by decide)) fun s2 key hs2 g2 ⟨hkey, _, _, _⟩ => ?_
      have g12 := g1.trans g2
      refine okAt_bind (okAt_weaken (ih _ _ _ w cod _ st s2 hs2 hwB (free_unclosed_grows g2 hw)
        (hT.mapApply _ (instP_bad hG s2) T x key (hx.grows g12) (hkey s2)) (Typ.preds_grows g12 htp.2)) g12.next)
        fun s3 k hs3 g3 hk => okAt_pure hs3 (checkOk_under hk (free_unclosed_grows (g2.trans g3) hw) (hc s3).unclosed
          (ck_of_isB hG hwB))
    · split
      · exact okAt_storeType hT hs _ _ _ _ htp hx
      · exact okAt_trecMap hT ih _ _ _ hs _ _ _ _ _ _ hpB hp hx htp htp.1 htp.2
  | set b T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · refine okAt_bind (okAt_freshFree hG hs "elem" _ (by decide) (by decide)) fun s1 e hs1 g1 ⟨he, _, _, _⟩ => ?_
      exact okAt_weaken (okAt_elementGuard hG hs1 _ (free_unclosed_grows g1 hp)
        (hT.member _ (instP_unclosed s1) T e x (he s1).unclosed (hx.grows g1).unclosed)
        fun s2 w hs2 g2 hwB hw => ih _ _ _ w b e st s2 hs2 hwB hw (he s2) (Typ.preds_grows g2 (Typ.preds_grows g1 htp)))
        g1.next
    · split
      · exact okAt_storeType hT hs _ _ _ _ htp hx
      · exact okAt_trecSet hT ih _ _ _ hs _ _ _ _ _ hpB hp hx htp htp
  | bag b T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · refine okAt_bind (okAt_freshFree hG hs "elem" _ (by decide) (by decide)) fun s1 e hs1 g1 ⟨he, _, _, _⟩ => ?_
      have hm : Free (Unclosed X s1) (.gt (t.multiplicity T e x) (.Numeral 0)) :=
        free_of_args (unclosed_leaf s1) (by simp [argsOf]) (by
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
          rintro y (rfl | rfl)
          · exact hT.multiplicity _ (instP_unclosed s1) T e x (he s1).unclosed (hx.grows g1).unclosed
          · exact ⟨fun ⟨_, _, _, hn, _⟩ => by simp [mentionsName] at hn, by simp [argsOf], by simp [bodiesOf]⟩)
      exact okAt_weaken (okAt_elementGuard hG hs1 _ (free_unclosed_grows g1 hp) hm
        fun s2 w hs2 g2 hwB hw => ih _ _ _ w b e st s2 hs2 hwB hw (he s2) (Typ.preds_grows g2 (Typ.preds_grows g1 htp)))
        g1.next
    · split
      · exact okAt_storeType hT hs _ _ _ _ htp hx
      · exact okAt_trecBag hT ih _ _ _ hs _ _ _ _ _ hpB hp hx htp htp
  | refine v base pred =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    obtain ⟨hpred, hbase⟩ := htp
    refine okAt_defineFreshU hG hs (Nat.le_refl _) (by decide) hp hx.unclosed hx.unclosed (fun _ => .of_known hx)
      fun s1 lt hs1 g1 hlt => ?_
    refine okAt_bind (okAt_weaken (ih _ _ _ p base x st s1 hs1 hpB (free_unclosed_grows g1 hp) (hx.grows g1)
      (Typ.preds_grows g1 hbase)) g1.next) fun s2 kb hs2 g2 hkb => ?_
    have g12 := g1.trans g2
    refine okAt_bind (okAt_weaken (okAt_guardedBy hG hs2 _ _ hpB (free_unclosed_grows g12 hp) hkb.1) g12.next)
      fun s3 pv hs3 g3 hpv => ?_
    have g13 := g12.trans g3
    have hV : ∀ s', Grows X s.next s1 s' → Known X s' (replaceT v lt 1000 pred) := fun s' g' =>
      free_replaceT (bad_leaf hG s') (hlt.grows g') 1000 ((hpred.grows g1).grows g')
    have hX : Free (Unclosed X s3) (replaceT v x 1000 pred) :=
      free_replaceT (unclosed_leaf s3) (hx.grows g13).unclosed 1000 (hpred.grows g13).unclosed
    dsimp only
    split
    · refine okAt_bind (okAt_weaken (okAt_membershipGuard hG hs3 _ hpv.1 hpv.2) g13.next) fun s4 r hs4 g4 hr => ?_
      obtain ⟨w, c⟩ := r
      obtain ⟨hwB, hw, hc⟩ := hr
      have g14 := g13.trans g4
      refine okAt_bind (okAt_weaken ((ok_levels hG _).1 w [] _ _ s4 hs4 hw (hV s4 ((g2.trans g3).trans g4)))
        g14.next) fun s5 q hs5 g5 hq => ?_
      refine okAt_bind (okAt_guarded hG hs5 _ (free_unclosed_grows g5 hw) (.inl hq) (fun _ => CallsKnown.of_known hq) (.of_known hs5 hq)) fun s6 _ hs6 g6 _ => ?_
      have g46 := g5.trans g6
      obtain ⟨dw, Tw, hwe⟩ := hG.leaf w hwB
      refine okAt_pure hs6 (checkOk_and2 (hkb.grows ((g3.trans g4).trans g46)) (checkOk_under ⟨free_unclosed_grows g46 hw,
        rok_uconst' hwe, free_unclosed_grows (g4.trans g46) hX, by rw [hwe]; exact .uconst⟩
        (free_unclosed_grows (g4.trans g46) hpv.2) (hc s6).unclosed (ck_of_isB hG hpv.1)))
    · refine okAt_bind (okAt_weaken ((ok_levels hG _).1 pv [] _ _ s3 hs3 hpv.2 (hV s3 (g2.trans g3))) g13.next)
        fun s4 q hs4 g4 hq => ?_
      have g14 := g13.trans g4
      refine okAt_bind (okAt_weaken (okAt_guardedResult hG hs4 "rr" _ (by decide) (by decide)
        (free_unclosed_grows g4 hpv.2) (free_unclosed_grows (g3.trans g4) hkb.1) hq.unclosed (rok_of_known hG hq) (.of_known hq))
        g14.next) fun s5 r hs5 g5 hr => okAt_pure hs5 ?_
      exact checkOk_and2 (hkb.grows ((g3.trans g4).trans g5)) ⟨hr.1, hr.2.1, free_unclosed_grows (g4.trans g5) hX, hr.2.2⟩
  | sigma ps cod T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    refine okAt_bind (okAt_trecSigma hT ih g inDomain ground hpB ps 1 T x st [] [] _ s hs hp hx htp.1
      (by simp) (by simp)) fun s1 r hs1 g1 hr => ?_
    obtain ⟨σ, ks⟩ := r
    dsimp only
    refine okAt_bind (okAt_weaken (okAt_guardedBy hG hs1 _ _ hpB (free_unclosed_grows g1 hp) (checkOk_all hr.2).1)
      g1.next) fun s2 tv hs2 g2 htv => ?_
    have g12 := g1.trans g2
    refine okAt_bind (okAt_weaken (ih _ _ _ tv _ _ st s2 hs2 htv.1 htv.2
      (known_apply hG (Known.of_outer (hT.tupleSel _ _)) (hx.grows g12))
      (known_subst hG (fun q h => (hr.1 q h).grows g2) (Typ.preds_grows g12 htp.2))) g12.next)
      fun s3 k hs3 g3 hk => ?_
    have g13 := g12.trans g3
    refine okAt_bind (okAt_weaken (okAt_guardedResult hG hs3 "sr" _ (by decide) (by decide)
      (free_unclosed_grows g3 htv.2) (free_unclosed_grows (g2.trans g3) (checkOk_all hr.2).1) hk.1 hk.2.1 hk.2.2.2) g13.next)
      fun s4 r' hs4 g4 hr' => okAt_pure hs4 ?_
    refine checkOk_all fun k' hk' => ?_
    rcases List.mem_append.mp hk' with h | h
    · exact (hr.2 _ h).grows ((g2.trans g3).trans g4)
    · simp only [List.mem_singleton] at h; subst h; exact ⟨hr'.1, hr'.2.1, free_unclosed_grows g4 hk.2.2.1, hr'.2.2⟩
  | adt s0 as T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    split
    · exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 _ _ => okAt_pure hs1 (checkOk_trivial s1)
    rename_i d hd
    have hcd := hT.cons _ _ _ d hd
    dsimp only
    split
    all_goals
      first
      | refine okAt_bind (okAt_fresh hG hs "abs" T) fun s1 abs hs1 g1 ⟨da, fa, na, ca, ea⟩ => ?_
        have hnba := notB_fresh hG (by decide) (ea ▸ fa.eq)
        refine okAt_bind (okAt_definition hG hs1 _ fa.eq fa.made hnba (by rw [ca]; exact fa.notClosed)
          (fun n hn => by rw [fa.idx] at hn; cases hn; exact ⟨by omega, Nat.le_refl _⟩) (free_unclosed_grows g1 hp)
          (hT.quotClass _ (instP_unclosed s1) T x (hx.grows g1).unclosed) (hx.grows g1).unclosed
          (.of_known (hT.quotClass _ (instP_bad hG s1) T x (hx.grows g1))))
          fun s2 _ hs2 g2 h2 => ?_
        refine okAt_bind (okAt_pure (Q := fun s' (qs : List SmtTerm) => Grows X s.next s s' ∧ ∀ u ∈ qs, Known X s' u)
          hs2 ⟨g1.trans g2, fun u hu => by
            simp only [List.mem_singleton] at hu; subst hu
            exact free_eq (bad_leaf hG s2) (hx.grows (g1.trans g2))
              (fa.eq ▸ known_uconst hnba h2.1 fa.vis fun _ => h2.2)⟩) fun s3 qs hs3 _ hq => ?_
      | refine okAt_bind (okAt_pure (Q := fun s' (qs : List SmtTerm) => Grows X s.next s s' ∧ ∀ u ∈ qs, Known X s' u)
          hs ⟨Grows.refl _ _, by simp⟩) fun s3 qs hs3 _ hq => ?_
    all_goals
      obtain ⟨g03, hqs⟩ := hq
      have m03 := g03.next
      have hx3 := hx.grows g03
      have hinv : Known X s3 (andC (qs ++ (if (g == TGen.free) = true then
          Option.map (fun y => SmtTerm.Apply y x) d.invariant else none).toList)) :=
        free_andC (bad_leaf hG s3) fun u hu => by
          rcases List.mem_append.mp hu with h | h
          · exact hqs u h
          · split at h
            · cases hi : d.invariant with
              | none => simp [hi] at h
              | some f =>
                simp only [hi, Option.map_some, Option.toList_some, List.mem_singleton] at h
                subst h
                exact known_apply hG (Known.of_outer (hcd.1 f hi)) hx3
            · simp at h
      have hri : CheckOk X s3 ⟨_, _⟩ := ⟨hinv.unclosed, rok_of_known hG hinv, hinv.unclosed, .of_known hinv⟩
      split
      · exact okAt_pure hs3 hri
      split
      · exact okAt_bind (okAt_weaken (okAt_storeType hT hs3 _ _ _ _ (Typ.preds_grows g03 htp) hx3) m03)
          fun s4 k hs4 g4 hk => okAt_pure hs4 (checkOk_and2 (hri.grows g4) hk)
      refine okAt_bind (okAt_fresh hG hs3 "e" .Bool) fun s4 e hs4 g4 ⟨de, fe, ne4, ce, ee⟩ => ?_
      have hnbe := notB_fresh hG (by decide) (ee ▸ fe.eq)
      have g04 := g03.trans g4
      have hde4 : de ∉ s4.clauses.closed := by rw [ce]; exact fe.notClosed
      have m4 : s4.next = s3.next + 1 := ne4
      split
      all_goals
        first
        | refine okAt_bind (okAt_fresh hG hs4 "rep" T) fun s5 rep hs5 g5 ⟨dr, fr, nr, cr, er⟩ => ?_
          have hnbr := notB_fresh hG (by decide) (er ▸ fr.eq)
          have g05 := g04.trans g5
          have hdr : dr ∉ s5.clauses.closed := by rw [cr]; exact fr.notClosed
          refine okAt_bind' (okAt_guarded (k := s5.next) hG hs5 _ (free_unclosed_grows g05 hp)
            (.inr (.inl ⟨dr, T, x, by rw [fr.eq], hnbr, fun h => absurd h hdr, (hx.grows g05).unclosed⟩))
            (fun _ => by rw [fr.eq]; exact .eqC (.of_known (hx.grows g05))) (.of_fresh fr (by omega) rfl))
            (by have := g5.next; omega) fun s6 _ hs6 g6 hl6 => ?_
          have m6 := g6.next
          have hde6 : de ∉ s6.clauses.closed := g6.not_closed (by rw [cr]; exact hde4) fe.made fe.idx (by omega)
          refine okAt_bind (okAt_meaningU hs6 rep x (fun d' T' e' _ n' hn' => by
            rw [fr.eq] at e'; cases e'; rw [fr.idx] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
            (hx.grows ((g04.trans g5).trans (g6.weaken (by omega)))).unclosed) fun s7 _ hs7 g7 h7 => ?_
          have hnx : rep ≠ x := fun h => by
            have hk : Known X s4 rep := h ▸ hx.grows g04
            rw [fr.eq] at hk
            exact hk.not (.inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), dr, by simp [mentionsName], fr.made,
              .inl fr.notClosed⟩))
          have hcl7 : s7.clauses.closed = s6.clauses.closed ++ [dr] := by rw [h7.2 hnx, fr.eq]; rfl
          have hrep7 : Known X s7 rep := by
            rw [fr.eq]
            exact known_uconst hnbr (h7.1 hnx dr T fr.eq) fr.vis fun _ => g7.lhs _ (hl6 dr T x (by rw [fr.eq]) fr.made)
          have hde7 : de ∉ s7.clauses.closed := by
            rw [hcl7]
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hde6, ne_of_idx fe.idx fr.idx (by omega)⟩
          refine okAt_bind (okAt_pure (Q := fun s' v => Grows X s.next s4 s' ∧ Known X s' v ∧
            de ∉ s'.clauses.closed) hs7 ⟨(g5.trans (g6.weaken (by omega))).trans g7, hrep7, hde7⟩)
            fun s5 v hs5 _ hq => ?_
        | refine okAt_bind (okAt_pure (Q := fun s' v => Grows X s.next s4 s' ∧ Known X s' v ∧
            de ∉ s'.clauses.closed) hs4 ⟨Grows.refl _ _, hx.grows g04, hde4⟩) fun s5 v hs5 _ hq => ?_
      all_goals
        obtain ⟨g45, hv, hde5⟩ := hq
        have m5 := g45.next
        refine okAt_bind (okAt_weaken (okAt_trecCons hT ih g inDomain ground _ _ hpB fe.eq fe.made hnbe fe.idx
          d.cons _ s5 hs5 (free_unclosed_grows (g04.trans g45) hp) hv (by omega) hde5 hcd.2) (by omega))
          fun s6 stored hs6 g6 hst => ?_
        have m6 := g6.next
        refine okAt_bind (okAt_meaningU hs6 e _ (fun d' T' h' _ n' hn' => by
          rw [fe.eq] at h'; cases h'; rw [fe.idx] at hn'; cases hn'; exact ⟨by omega, by omega⟩)
          (free_branches (f := (·.result)) fun q hq => ⟨(hst q hq).1, (hst q hq).2.1⟩)) fun s7 _ hs7 g7 h7 => ?_
        have hne : e ≠ stored.foldr (fun (tst, k) rest => SmtTerm.ite tst (k.result) rest) (.Boolean true) :=
          fun h => branches_ne stored (by rw [← h]; exact fe.eq)
        have hc7 : de ∈ s7.clauses.closed := h7.1 hne de _ fe.eq
        have g37 := ((g4.trans g45).trans g6).trans g7
        split
        · exact okAt_pure hs7 (checkOk_and2 (hri.grows g37) (checkOk_trivial s7))
        · exact okAt_pure hs7 (checkOk_and2 (hri.grows g37) ⟨by rw [fe.eq]; exact free_closed_uconst fe.vis hc7, rok_uconst' fe.eq,
            free_branches fun q hq => ⟨free_unclosed_grows g7 (hst q hq).1, free_unclosed_grows g7 (hst q hq).2.2.2.1⟩,
            by rw [fe.eq]; exact .uconst⟩)
  | tuple ts T =>
    rw [trec]
    split
    · exact okAt_pure hs htriv
    split
    · exact okAt_storeType hT hs _ _ _ _ htp hx
    exact okAt_bind (okAt_trecTuple hT ih _ _ _ hpB ts T 1 x st s hs hp hx htp) fun s1 ks hs1 _ hks =>
      okAt_pure hs1 (checkOk_all hks)

theorem trecRanked {t : TOps} (hT : TGood2 t X) : ∀ n, TrecRanked t X n
  | 0 => trecRanked_zero
  | n + 1 => trecRanked_succ hT (trecRanked hT n)

/-- **The steps of a typing are ranked** (`typeClauses`, the typings of the free variables of an
instance): from a blocker `start` that mentions no symbol whose meaning isn't stored, of a value that
mentions no symbol that the instance makes in a type whose predicates mention none, the step of each
symbol that the clauses define mentions another symbol that the instance makes only if that symbol's
meaning is stored before. -/
theorem typeClauses_ranked {t : TOps} (hT : TGood2 t X) (hX : X.Plain) {g : TGen} {start x : SmtTerm}
    {tp : Typ} (hsB : X.isB start) (hs : Free (Unclosed X { next := X.k0 }) start) (hx : Outer X x)
    (htp : tp.Preds (Outer X)) : Ranked X.made (typeClauses t g start tp x X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := okAt_typeCheck hT (trecRanked hT typeFuel) g false false (inv2_start X hX) tp hsB hs hx htp
  have h2 := (okAt_guarded' (k := 0) hT.good hs1 ("typing", "holds") (free_unclosed_grows g1 hs)
    (guard_of_rok hp.1 hp.2.1) (fun _ => hp.2.2) (.of_headOK hs1 hp.2.1.head)).1
  rw [guarded_run] at h2
  exact h2.ranked.plain fun d => (hX d).2

/-- **The steps of the template of a typing are ranked** (`constraintClauses`), of a result that is
no symbol that the instance makes. -/
theorem constraintClauses_ranked {t : TOps} (hT : TGood2 t X) (hX : X.Plain) {g : TGen} (inDomain ground : Bool)
    {start result x : SmtTerm} {tp : Typ} (hsB : X.isB start)
    (hs : Free (Unclosed X { next := X.k0 }) start) (hr : ∀ c T, result = .UConst c T → X.made c = false)
    (hrk : CallsKnown X { next := X.k0 } result) (hx : Outer X x) (htp : tp.Preds (Outer X)) :
    Ranked X.made (constraintClauses t g inDomain ground start result tp x X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := okAt_typeCheck hT (trecRanked hT typeFuel) g inDomain ground (inv2_start X hX) tp hsB hs
    hx htp
  have hne : ¬ EqForm X (.eq result (typeCheck t g inDomain ground typeFuel start tp x { next := X.k0 }).1) := by
    rintro ⟨c, T, rhs, e, hm⟩
    simp only [SmtTerm.eq.injEq] at e
    simp [hr c T e.1] at hm
  have h2 := (okAt_guarded (k := 0) hT.good hs1 ("typing", "result") (free_unclosed_grows g1 hs)
    (.inr (.inr hne)) (fun _ => .op (fun _ _ h => by cases h) fun a ha => by
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hrk.grows g1
      · exact hp.2.2) (.of_not hne)).1
  rw [guarded_run] at h2
  exact h2.ranked.plain fun d => (hX d).2

end Inox.Rules.Coverage.Gen
