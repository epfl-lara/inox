/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.DefClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section
/-!
# Guards that hold

A call of a recursive function has a value where its guard holds: that the evaluation of its body ends, after
at most some calls. Where the arguments are constructions that the steps write out, the tests of the guard
are of these, and the guard is a formula that `truthOf` decides. `closeGuards` drops the guards that hold.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The truth of a formula over tests of constructions and equalities of a term with itself, where these
decide it. -/
def truthOf : SmtTerm → Option Bool
  | .Boolean b => some b
  | .not a => (truthOf a).map (!·)
  | .and a b => match truthOf a, truthOf b with
    | some x, some y => some (x && y)
    | some false, none => if __smtx_typeof b = .Bool then some false else none
    | none, some false => if __smtx_typeof a = .Bool then some false else none
    | _, _ => none
  | .or a b => match truthOf a, truthOf b with
    | some x, some y => some (x || y)
    | some true, none => if __smtx_typeof b = .Bool then some true else none
    | none, some true => if __smtx_typeof a = .Bool then some true else none
    | _, _ => none
  | .eq a b => if selIn a = selIn b then some true else none
  | .Apply (.DtTester s d i) x => match testerR s d i (selIn x) with
    | .Boolean b => some b
    | _ => none
  | _ => none

/-- The calls of `J`, without their guards where these hold by the definitions that `norm` reads. -/
def closeGuards (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J.map fun q => if truthOf (norm q.1) = some true then (.Boolean true, q.2) else q

theorem truthOf_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) : ∀ {t : SmtTerm} {b : Bool},
    truthOf t = some b → __smtx_model_eval M t = .Boolean b := by
  intro t
  fun_induction truthOf t with
  | case1 b => intro _ h; cases h; rfl
  | case2 a ih =>
    intro b h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    show __smtx_model_eval_not _ = _
    rw [ih hx]; rfl
  | case3 a b x y hy hx iha ihb =>
    intro _ h; cases h
    show __smtx_model_eval_and _ _ = _
    rw [iha hx, ihb hy]
    rfl
  | case4 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_and _ _ = _
    rw [iha hx, hy]
    rfl
  | case6 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_and _ _ = _
    rw [ihb ‹_›, hy]
    cases y <;> rfl
  | case9 a b x y hy hx iha ihb =>
    intro _ h; cases h
    show __smtx_model_eval_or _ _ = _
    rw [iha hx, ihb hy]
    rfl
  | case10 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_or _ _ = _
    rw [iha ‹_›, hy]
    rfl
  | case12 a b hy hx ht iha ihb =>
    intro _ h; cases h
    obtain ⟨y, hy⟩ := eval_bool hty hw ht
    show __smtx_model_eval_or _ _ = _
    rw [ihb ‹_›, hy]
    cases y <;> rfl
  | case15 a b he =>
    intro _ h; cases h
    show __smtx_model_eval_eq _ _ = _
    rw [← eval_selIn hty hw a, ← eval_selIn hty hw b, he]
    exact Inox.Fresh.eval_eq_self _
  | case17 s d i x b hb =>
    intro _ h; cases h
    have h := eval_testerR hty hw s d i (selIn x)
    rw [hb] at h
    simp only [__smtx_model_eval, eval_selIn hty hw x] at h ⊢
    exact h.symm
  | _ => intro _ h; cases h

/-- The calls of `closeGuards` have values where their guards hold, where those of `J` do. -/
theorem inv_closeGuards [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) : Inv G O P D S M (closeGuards norm J) := by
  intro q hq hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  by_cases h : truthOf (norm p.1) = some true
  · simp only [h, ite_true]
    exact hJ p hp ((hn _).symm.trans (truthOf_sound hty hw h))
  · simp only [h, ite_false] at hg ⊢
    exact hJ p hp hg

/-! ## The guards, each simplified once -/

/-- `Paths.norm`, by the table `m` of the definitions of the paths and their terms `σ`. -/
def normBy (m : Thunk Inox.Rules.BindTab) (σ : Thunk (List (native_String × SmtType × SmtTerm))) (t : SmtTerm) :
    SmtTerm := Inox.Rules.flatT (Inox.Rules.normTL m.get.find σ 8 t)

theorem normBy_eq (p : Paths) :
    normBy (.mk fun _ => Inox.Rules.bindTab p.defs) (.mk fun _ => p.binds) = p.norm := by
  funext t
  exact (congrFun (congrFun Inox.Rules.norm_eq_once p) t).symm

/-- `Paths.normSel`, by the table `m` of the definitions of the paths and their terms `σ`. -/
def normSelBy (m : Thunk Inox.Rules.BindTab) (σ : Thunk (List (native_String × SmtType × SmtTerm))) (t : SmtTerm) :
    SmtTerm := selIn (normBy m σ t)

theorem normSelBy_eq (p : Paths) :
    normSelBy (.mk fun _ => Inox.Rules.bindTab p.defs) (.mk fun _ => p.binds) = p.normSel := by
  funext t
  rw [normSelBy, normBy_eq, Paths.normSel]

/-- Whether the guard `g` holds by the definitions that `norm` reads. -/
def guardHolds (norm : SmtTerm → SmtTerm) (g : SmtTerm) : Bool := decide (truthOf (norm g) = some true)

/-- What `f` gives for some terms. -/
def MemoTab {β : Type} (f : SmtTerm → β) := { m : @Std.HashMap SmtTerm β smtBEq _ // ∀ t b, m[t]? = some b → f t = b }

variable {β : Type} {f : SmtTerm → β}

instance : EmptyCollection (MemoTab f) := ⟨⟨∅, by simp⟩⟩

/-- The table with what `f` gives for `t`, which is `b`. -/
def MemoTab.add (T : MemoTab f) (t : SmtTerm) (b : { b // f t = b }) : MemoTab f :=
  ⟨T.1.insert t b.1, fun u c h => by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next hu => rw [← (smtBEq_iff _ _).mp hu, b.2]; exact Option.some.inj h
    · exact T.2 _ _ h⟩

/-- What `f` gives for `t`, by `new` where the table doesn't have it, and the table with it. -/
@[inline] def MemoTab.get (T : MemoTab f) (t : SmtTerm) (new : Unit → { b // f t = b }) :
    { b // f t = b } × MemoTab f :=
  match h : T.1[t]? with
  | some b => (⟨b, T.2 t b h⟩, T)
  | none => let b := new (); (b, T.add t b)

/-- The truth of `t` (`truthOf`), and whether it is a formula, which is decided where asked for. -/
def truthB (t : SmtTerm) : Option Bool × Thunk Bool := (truthOf t, .mk fun _ => decide (__smtx_typeof t = .Bool))

/-- `truthB`, which reads each formula that isn't a connective once: guards have most of theirs in common. -/
def truthT : SmtTerm → MemoTab truthB → (Option Bool × Thunk Bool) × MemoTab truthB
  | .not a, T =>
    let r := truthT a T
    ((r.1.1.map (!·), r.1.2), r.2)
  | .and a b, T =>
    let r := truthT a T
    let q := truthT b r.2
    ((match r.1.1, q.1.1 with
      | some x, some y => some (x && y)
      | some false, none => if q.1.2.get then some false else none
      | none, some false => if r.1.2.get then some false else none
      | _, _ => none, .mk fun _ => r.1.2.get && q.1.2.get), q.2)
  | .or a b, T =>
    let r := truthT a T
    let q := truthT b r.2
    ((match r.1.1, q.1.1 with
      | some x, some y => some (x || y)
      | some true, none => if q.1.2.get then some true else none
      | none, some true => if r.1.2.get then some true else none
      | _, _ => none, .mk fun _ => r.1.2.get && q.1.2.get), q.2)
  | t, T => let r := T.get t fun _ => ⟨truthB t, rfl⟩; (r.1.1, r.2)

theorem truthT_eq (t : SmtTerm) (T : MemoTab truthB) : (truthT t T).1 = truthB t := by
  fun_induction truthT t T with
  | case1 a T r ih =>
    rw [ih]
    simp only [truthB, truthOf, __smtx_typeof, native_ite, native_Teq]
    congr 2; funext _
    by_cases h : __smtx_typeof a = .Bool <;> simp [h]
  | case2 a b T r q ih1 ih2 | case3 a b T r q ih1 ih2 =>
    rw [ih1, ih2]
    simp only [truthB, truthOf, __smtx_typeof, native_ite, native_Teq, Thunk.get, decide_eq_true_eq]
    congr 2; funext _
    by_cases h : __smtx_typeof a = .Bool <;> by_cases h' : __smtx_typeof b = .Bool <;> simp [h, h']
  | case4 t T _ _ _ r => exact r.1.2.symm

/-! ### The definitions of a guard, put in place in each of its parts once -/

section Parts
open Inox.Rules
variable {f : native_String → SmtType → SmtTerm} {σ : Thunk (List (native_String × SmtType × SmtTerm))}

/-- `normTL`, and whether no round meets a binder: then it puts the definitions in place part by part. -/
def normTO (f : native_String → SmtType → SmtTerm) (σ : Thunk (List (native_String × SmtType × SmtTerm))) :
    Nat → SmtTerm → SmtTerm × Bool
  | 0, t => (t, true)
  | n + 1, t =>
    if noBinder t then
      let t' := substSmtL f σ t
      if t' = t then (t, true) else normTO f σ n t'
    else (t, false)

theorem normTO_fst : ∀ (n : Nat) (t : SmtTerm), (normTO f σ n t).1 = normTL f σ n t
  | 0, _ => rfl
  | n + 1, t => by
    simp only [normTO, normTL, ← normTO_fst n]
    split
    · split <;> rfl
    · rfl

theorem noBinder_of_normTO {n : Nat} {t : SmtTerm} (h : (normTO f σ (n + 1) t).2 = true) : noBinder t = true := by
  by_contra hb
  simp [normTO, hb] at h

/-- A term that the definitions leave as it is. -/
theorem normTO_of_eq {t : SmtTerm} (hb : noBinder t = true) (h : substSmtL f σ t = t) :
    ∀ n, normTO f σ n t = (t, true)
  | 0 => rfl
  | n + 1 => by simp [normTO, hb, h]

theorem normTO_step {n : Nat} {t : SmtTerm} (hb : noBinder t = true) :
    normTO f σ (n + 1) t = normTO f σ n (substSmtL f σ t) := by
  by_cases h : substSmtL f σ t = t
  · rw [normTO_of_eq hb h, h, normTO_of_eq hb h]
  · simp [normTO, hb, h]

theorem normTO_not : ∀ {n : Nat} {a : SmtTerm}, (normTO f σ n a).2 = true →
    normTO f σ n (.not a) = (.not (normTO f σ n a).1, true)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have ha := noBinder_of_normTO h
    rw [normTO_step ha] at h ⊢
    rw [normTO_step (by simpa [noBinder] using ha), substSmtL, normTO_not h]

theorem normTO_and : ∀ {n : Nat} {a b : SmtTerm}, (normTO f σ n a).2 = true → (normTO f σ n b).2 = true →
    normTO f σ n (.and a b) = (.and (normTO f σ n a).1 (normTO f σ n b).1, true)
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, h, h' => by
    have ha := noBinder_of_normTO h
    have hb := noBinder_of_normTO h'
    rw [normTO_step ha] at h ⊢
    rw [normTO_step hb] at h' ⊢
    rw [normTO_step (by simp [noBinder, ha, hb]), substSmtL, normTO_and h h']

theorem normTO_or : ∀ {n : Nat} {a b : SmtTerm}, (normTO f σ n a).2 = true → (normTO f σ n b).2 = true →
    normTO f σ n (.or a b) = (.or (normTO f σ n a).1 (normTO f σ n b).1, true)
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, h, h' => by
    have ha := noBinder_of_normTO h
    have hb := noBinder_of_normTO h'
    rw [normTO_step ha] at h ⊢
    rw [normTO_step hb] at h' ⊢
    rw [normTO_step (by simp [noBinder, ha, hb]), substSmtL, normTO_or h h']

/-- `normBy`, where no round meets a binder. -/
def normO (m : Thunk BindTab) (σ : Thunk (List (native_String × SmtType × SmtTerm))) (t : SmtTerm) :
    Option SmtTerm :=
  let r := normTO m.get.find σ 8 t
  if r.2 then some (flatT r.1) else none

variable {m : Thunk BindTab}

theorem normO_eq_some {t u : SmtTerm} : normO m σ t = some u ↔
    (normTO m.get.find σ 8 t).2 = true ∧ flatT (normTO m.get.find σ 8 t).1 = u := by
  simp [normO]

theorem normBy_of_normO {t u : SmtTerm} (h : normO m σ t = some u) : normBy m σ t = u := by
  rw [normBy, ← normTO_fst]
  exact (normO_eq_some.mp h).2

/-- `normO`, which reads each formula that isn't a connective once. -/
def normM {m : Thunk BindTab} {σ : Thunk (List (native_String × SmtType × SmtTerm))} :
    SmtTerm → MemoTab (normO m σ) → Option SmtTerm × MemoTab (normO m σ)
  | .not a, T => match normM a T with
    | (some a', T) => (some (.not a'), T)
    | (none, T) => (none, T)
  | .and a b, T => match normM a T with
    | (some a', T) => match normM b T with
      | (some b', T) => (some (Op.join .and a' b'), T)
      | (none, T) => (none, T)
    | (none, T) => (none, T)
  | .or a b, T => match normM a T with
    | (some a', T) => match normM b T with
      | (some b', T) => (some (Op.join .or a' b'), T)
      | (none, T) => (none, T)
    | (none, T) => (none, T)
  | t, T => let r := T.get t fun _ => ⟨normO m σ t, rfl⟩; (r.1.1, r.2)

theorem normM_sound (t : SmtTerm) (T : MemoTab (normO m σ)) {u : SmtTerm} (h : (normM t T).1 = some u) :
    normO m σ t = some u := by
  fun_induction normM t T generalizing u with
  | case1 a T a' T' e ih =>
    cases h
    obtain ⟨h, rfl⟩ := normO_eq_some.mp (ih (by rw [e]))
    rw [normO_eq_some, normTO_not h]
    exact ⟨rfl, rfl⟩
  | case3 a b T a' T' e b' T'' e' ih ih' =>
    cases h
    obtain ⟨h, rfl⟩ := normO_eq_some.mp (ih (by rw [e]))
    obtain ⟨h', rfl⟩ := normO_eq_some.mp (ih' (by rw [e']))
    rw [normO_eq_some, normTO_and h h']
    exact ⟨rfl, rfl⟩
  | case6 a b T a' T' e b' T'' e' ih ih' =>
    cases h
    obtain ⟨h, rfl⟩ := normO_eq_some.mp (ih (by rw [e]))
    obtain ⟨h', rfl⟩ := normO_eq_some.mp (ih' (by rw [e']))
    rw [normO_eq_some, normTO_or h h']
    exact ⟨rfl, rfl⟩
  | case9 t T _ _ _ r => exact r.1.2.trans h
  | _ => cases h

end Parts

/-- Which guards hold (`guardHolds`), the parts of guards with the definitions in place, and the truth of the
formulas that these connect. -/
abbrev GuardTab (m : Thunk Inox.Rules.BindTab) (σ : Thunk (List (native_String × SmtType × SmtTerm))) :=
  MemoTab (guardHolds (normBy m σ)) × MemoTab (normO m σ) × MemoTab truthB

variable {m : Thunk Inox.Rules.BindTab} {σ : Thunk (List (native_String × SmtType × SmtTerm))}

/-- The table of no guards. -/
def GuardTab.empty (m : Thunk Inox.Rules.BindTab) (σ : Thunk (List (native_String × SmtType × SmtTerm))) :
    GuardTab m σ := (∅, ∅, ∅)

/-- Whether the guard `g` holds, and the table with it. -/
def GuardTab.get (T : GuardTab m σ) (g : SmtTerm) : { b // guardHolds (normBy m σ) g = b } × GuardTab m σ :=
  match h : T.1.1[g]? with
  | some b => (⟨b, T.1.2 g b h⟩, T)
  | none =>
    let q := normM g T.2.1
    let g' : { t // normBy m σ g = t } := match h : q.1 with
      | some t => ⟨t, normBy_of_normO (normM_sound g T.2.1 h)⟩
      | none => ⟨normBy m σ g, rfl⟩
    let r := truthT g'.1 T.2.2
    let b : { b // guardHolds (normBy m σ) g = b } := ⟨decide (r.1.1 = some true), by
      rw [guardHolds, show r.1 = _ from truthT_eq g'.1 T.2.2]
      exact congrArg (fun t => decide (truthOf t = some true)) g'.2⟩
    (b, T.1.add g b, q.2, r.2)

/-- `closeGuards`, with the table `T` of guards after the calls `acc` in reverse, and the table with those of `J`. -/
def closeGuardsT : GuardTab m σ → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm) →
    List (SmtTerm × SmtTerm) × GuardTab m σ
  | T, [], acc => (acc.reverse, T)
  | T, q :: J, acc =>
    let r := T.get q.1
    closeGuardsT r.2 J ((if r.1.1 then (.Boolean true, q.2) else q) :: acc)

theorem closeGuardsT_eq (T : GuardTab m σ) (J : List (SmtTerm × SmtTerm)) :
    (closeGuardsT T J []).1 = closeGuards (normBy m σ) J := by
  have key : ∀ (J : List (SmtTerm × SmtTerm)) (T : GuardTab m σ) acc,
      (closeGuardsT T J acc).1 = acc.reverse ++ closeGuards (normBy m σ) J := by
    intro J
    induction J with
    | nil => intro T acc; simp [closeGuardsT, closeGuards]
    | cons q J ih =>
      intro T acc
      rw [closeGuardsT, ih, ← (T.get q.1).1.2]
      simp [closeGuards, guardHolds]
  simpa using key J T []

end Inox.Certify
