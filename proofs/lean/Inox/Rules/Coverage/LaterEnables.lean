import Inox.Rules.Coverage.Levels
import Inox.Rules.Coverage.Chains

/-!
# The later blockers of the targets that mean their blockers

The solver finds more blockers of a target as it goes, and the `Enables` rules of these are facts. Where the target starts no call, or doesn't
mean that its calls give values, the checker gives it these blockers too (`arrangement`), so that the facts are clauses
of its step, whatever the target depends on. They need no chain of steps (`OnlyChained`), then. The blockers that it leaves out only hold where the target
does, by the definitions of the steps (`holdsOnlyWith`), which is a chain.
-/

namespace Inox.Rules.Coverage.LaterEnables

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.PositiveBlocks

theorem andParts_chain {C : List SmtTerm} {S : List Lit} (n : Nat) (t x : Term) (hx : x ∈ andParts n t)
    (h : Chain C S (__eo_to_smt t, true)) : Chain C S (__eo_to_smt x, true) := by
  fun_induction andParts n t with
  | case1 n a b iha ihb =>
    rcases List.mem_append.mp hx with hx | hx
    · exact iha hx (.andT_L h)
    · exact ihb hx (.andT_R h)
  | case2 => cases hx
  | case3 => cases List.mem_singleton.mp hx; exact h

/-- **A blocker that only holds where the target does is a chain**, over the definitions `defs`. -/
theorem chain_of_holdsOnlyWith {C : List SmtTerm} {S : List Lit} {defs : @Std.HashMap SmtTerm Term smtBEq _} {c : SmtTerm}
    (hd : ∀ t rhs, defs.get? t = some rhs → SmtTerm.eq t (__eo_to_smt rhs) ∈ C) : ∀ (n : Nat) (b : Term),
    holdsOnlyWith defs c n b = true → Chain C S (__eo_to_smt b, true) →
      Chain C S (c, true) ∨ Chain C S (.Boolean false, true)
  | 0, _, h, _ => by cases h
  | n + 1, b, h, hb => by
    unfold holdsOnlyWith at h
    obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
    have htt := andParts_chain 100 b t ht hb
    simp only [smtBEq_iff, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact .inl (h ▸ htt)
    · exact .inr (h ▸ htt)
    · split at h
      · next rhs hg => exact chain_of_holdsOnlyWith hd n rhs h (.eqT_L (.clause (hd _ _ hg)) htt)
      · cases h

local instance (priority := 2000) : LawfulBEq SmtTerm := smtBEq_lawful

/-- The definitions of the steps, by their constants. -/
def defsTab (sts : List Step) : @Std.HashMap SmtTerm Term smtBEq _ := sts.foldl (fun m st =>
    match st with
    | .define c rhs => m.insert (__eo_to_smt c) rhs
    | _ => m) ∅

theorem defsTab_get {t : SmtTerm} {rhs : Term} {sts : List Step} (h : (defsTab sts).get? t = some rhs) :
    ∃ c, __eo_to_smt c = t ∧ Step.define c rhs ∈ sts := by
  suffices key : ∀ (sts : List Step) (m : @Std.HashMap SmtTerm Term smtBEq _),
      (sts.foldl (fun m st => match st with
        | .define c rhs => m.insert (__eo_to_smt c) rhs
        | _ => m) m).get? t = some rhs → m.get? t = some rhs ∨ ∃ c, __eo_to_smt c = t ∧ Step.define c rhs ∈ sts by
    exact (key sts ∅ h).resolve_left (by simp)
  intro sts
  induction sts with
  | nil => exact fun _ h => .inl h
  | cons st sts ih =>
    intro m h
    rw [List.foldl_cons] at h
    rcases ih _ h with h | ⟨c, hc, h⟩
    · cases st with
      | define c rhs' =>
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
        split at h
        · next he => cases h; exact .inr ⟨c, eq_of_beq he, List.mem_cons_self⟩
        · exact .inl h
      | _ => exact .inl h
    · exact .inr ⟨c, hc, List.mem_cons_of_mem _ h⟩

/-- The blockers that the facts give the targets that `p` takes. -/
def moreTab (p : SmtTerm → Term → Bool) (facts : List Term) : @Std.HashMap SmtTerm (List Term) smtBEq _ :=
  facts.foldr (fun t m => match t with
    | .Apply (.Apply (.UOp .imp) b) c =>
      let c := __eo_to_smt c
      if p c b then m.insert c (b :: m.getD c []) else m
    | _ => m) ∅

theorem mem_moreTab {p : SmtTerm → Term → Bool} {b c : Term} (hp : p (__eo_to_smt c) b = true) : ∀ {facts : List Term},
    mkImp b c ∈ facts → b ∈ (moreTab p facts).getD (__eo_to_smt c) []
  | t :: facts, h => by
    unfold moreTab
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · show b ∈ Std.HashMap.getD (if p (__eo_to_smt c) b then _ else _) _ _
      rw [ite_eq_left hp, Std.HashMap.getD_insert_self]
      exact List.mem_cons_self
    · have ih := mem_moreTab hp h
      unfold moreTab at ih
      split
      · next b' c' =>
        dsimp only
        split
        · rw [Std.HashMap.getD_insert]
          split
          · next he => rw [eq_of_beq he]; exact List.mem_cons_of_mem _ ih
          · exact ih
        · exact ih
      · exact ih

/-- **A target that doesn't mean that its calls give values has each later blocker in its step**, or the blocker only holds where the
target does. -/
theorem arrangement_blocker {r : TermSteps} {b c : Term} {bs : List Term} (hst : Step.enables c bs ∈ r.fresh)
    (hf : mkImp b c ∈ r.facts) (hsem : isCyc (semTargets r) c = false) :
    (∃ bs', Step.enables c bs' ∈ arrangement r ∧ b ∈ bs') ∨
      holdsOnlyWith (defsTab r.fresh) (__eo_to_smt c) 4 b = true := by
  cases hh : holdsOnlyWith (defsTab r.fresh) (__eo_to_smt c) 4 b with
  | true => exact .inr rfl
  | false =>
    let whole := TermTab.addAll ∅ ((cycTargets r).filter (!(TermTab.addAll ∅ (semTargets r)).contains ·))
    let more := moreTab (fun c b => whole.contains c && !holdsOnlyWith (defsTab r.fresh) c 4 b) r.facts
    have hw : whole.contains (__eo_to_smt c) = true := by
      have hcyc : (cycTargets r).contains (__eo_to_smt c) = true := by
        unfold cycTargets
        refine List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨_, hst, ?_⟩)
        dsimp only
        rw [ite_eq_left]
        exact List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨_, hf, rfl⟩)
      rw [show whole.contains (__eo_to_smt c) = _ from TermTab.contains_ofList _ _]
      refine List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp hcyc, ?_⟩)
      rw [TermTab.contains_ofList]
      exact (congrArg (!·) hsem).trans rfl
    have hb : b ∈ more.getD (__eo_to_smt c) [] := mem_moreTab (by rw [hw, hh]; rfl) hf
    have hne : more.isEmpty = false := by
      cases he : more.isEmpty with
      | false => rfl
      | true => rw [Std.HashMap.getD_of_isEmpty he] at hb; cases hb
    refine .inl ⟨(bs ++ more.getD (__eo_to_smt c) []).eraseDups, ?_, List.mem_eraseDups.mpr (List.mem_append_right _ hb)⟩
    have harr : arrangement r = orderCycles (if more.isEmpty then r.fresh else r.fresh.map fun st => match st with
      | .enables c bs => .enables c (bs ++ more.getD (__eo_to_smt c) []).eraseDups
      | st => st) := by
      unfold arrangement
      rfl
    rw [harr, hne, (orderCycles_perm _).mem_iff]
    exact List.mem_map.mpr ⟨_, hst, rfl⟩

theorem define_mem_arrangement {r : TermSteps} {c rhs : Term} (h : Step.define c rhs ∈ r.fresh) :
    Step.define c rhs ∈ arrangement r := by
  unfold arrangement
  dsimp only
  rw [(orderCycles_perm _).mem_iff]
  split
  · exact h
  · exact List.mem_map.mpr ⟨_, h, rfl⟩

/-- **The checker accepts each later `Enables` rule of a target that doesn't mean that its calls give values**, by the steps as it
arranges them, whatever the blocker depends on. -/
theorem clausesIT_laterEnables {r r' : TermSteps} {Rf : List Refinement} {typed : Bool} {X : List SmtTerm} {b c : Term}
    {bs : List Term} (hst : Step.enables c bs ∈ r.fresh) (hf : mkImp b c ∈ r.facts) (hsem : isCyc (semTargets r) c = false)
    (hr : ∀ st ∈ arrangement r, st ∈ r'.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    clausesIT r' Rf typed X (mkImp b c) = true := by
  rcases arrangement_blocker hst hf hsem with ⟨bs', h, hm⟩ | h
  · exact clausesIT_enables_step (hr _ h) hm hb hc
  · refine clausesIT_of_chained (C := clausesOfIT r' Rf typed X) (fun _ h => h) ?_ hb hc
    have hdef : ∀ t rhs, (defsTab r.fresh).get? t = some rhs → SmtTerm.eq t (__eo_to_smt rhs) ∈ clausesOfIT r' Rf typed X := by
      intro t rhs hg
      obtain ⟨c', rfl, hm⟩ := defsTab_get hg
      exact mem_clausesOfIT (φ := Extend.mkEq c' rhs) (hr _ (define_mem_arrangement hm)) List.mem_cons_self
    rcases chain_of_holdsOnlyWith (S := [(__eo_to_smt b, true), (__eo_to_smt c, false)]) hdef 4 b h (.base List.mem_cons_self) with h | h
    · exact .inl ⟨_, h, .base (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact .inr (.inr h)

end Inox.Rules.Coverage.LaterEnables
