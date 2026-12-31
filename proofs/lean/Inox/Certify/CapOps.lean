/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapTm
public import Inox.Joined.FnLink
public import Inox.Quotient.Match
import all Inox.FEval
import all Inox.Rules.LamCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The operations on sets, maps and datatypes that a lambda captures

A lambda captures the values of the operations on sets and maps of captured values: updates and selections of maps, and
insertions, unions, intersections, differences, memberships and inclusions of sets; and of the comparisons and the tests of
constructors of captured values. In the query these are the operations of
SMT on the terms of the operands (`op_smt`), whose values the lowering relates (`KeepsEq`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! ## The values of the operations in the query -/

/-- The constants of the variables of `l` have the values of these in `setConsts`. -/
theorem binding_vals {D : List Data} : ∀ {l : List (Id × Ty × Value)} {x : Id} {T : Ty} {v : Value},
    (l.map fun p => (p.1, p.2.1)).lookup x = some T → lookup_var (l.map fun p => .Binding p.1 p.2.2) x = .Ok v →
      (x, T, v) ∈ l ∧ bindingOf (l.map fun p => (nm p.1, trT D p.2.1, trV D p.2.2)) (nm x) (trT D T) =
        some (nm x, trT D T, trV D v)
  | [], _, _, _, h, _ => by cases h
  | (y, U, w) :: l, x, T, v, h, h' => by
    simp only [List.map_cons, List.lookup_cons, lookup_var] at h h'
    by_cases he : x = y
    · subst he
      simp only [beq_self_eq_true, Option.some.injEq, dite_true, Result.Ok.injEq] at h h'
      subst h h'
      exact ⟨.head _, by simp [bindingOf]⟩
    · have hb : (x == y) = false := beq_eq_false_iff_ne.mpr he
      have hb' : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      have hn : nm y ≠ nm x := fun h => he (nm_inj h).symm
      simp only [hb] at h
      have h' : lookup_var (l.map fun p => .Binding p.1 p.2.2) x = .Ok v := by
        simpa [he] using h'
      obtain ⟨h1, h2⟩ := binding_vals (D := D) h h'
      exact ⟨.tail _ h1, by simpa [bindingOf, hn] using h2⟩

variable [inst : Inox.Bridge.FunTyping]

/-- **The value of an operation in the query** is that of its value on the values of its operands, whatever their terms are:
there is a model that gives the variables of `e` the values `l`. -/
theorem op_smt {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {D : List Data} (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    {M : SmtModel} (hw : model_wf M) {l : List (Id × Ty × Value)} (hl : ∀ p ∈ l, HasV D p.2.2 p.2.1) {e : Expr} {T : Ty}
    (he : HasTy D [] (l.map fun p => (p.1, p.2.1)) e T) {n : Int} {u : Value}
    (hu : feval noGraph O P n (.Env [] (l.map fun p => .Binding p.1 p.2.2)) e = .Ok u) :
    HasV D u T ∧ ∃ N, (∀ x U v, (l.map fun p => (p.1, p.2.1)).lookup x = some U →
        lookup_var (l.map fun p => .Binding p.1 p.2.2) x = .Ok v →
        __smtx_model_eval N (.UConst (nm x) (trT D U)) = trV D v) ∧
      __smtx_model_eval N (tr D [] (l.map fun p => (p.1, p.2.1)) e) = trV D u := by
  have hS0 : SigOk D [] := by constructor <;> first | exact hD | simp
  obtain ⟨h1, h2⟩ := ev (G := noGraph) hO hty hS0 hPD (n := n) (by simp [Inox.Bridge.CallTy]) he (.Env [] _) u (fun x U hx v hv => by
    simp only [env_vars] at hv
    exact hl _ (binding_vals (D := D) hx hv).1) hu
  have hV : ∀ x U v, (l.map fun p => (p.1, p.2.1)).lookup x = some U →
      lookup_var (l.map fun p => .Binding p.1 p.2.2) x = .Ok v →
      __smtx_model_eval (setConsts M (l.map fun p => (nm p.1, trT D p.2.1, trV D p.2.2))) (.UConst (nm x) (trT D U)) = trV D v :=
    fun x U v hx hv => by
      simp only [__smtx_model_eval, lookup_setConsts, (binding_vals (D := D) hx hv).2]
  refine ⟨h1, _, hV, h2 _ (wf_setConsts hw fun e he => ?_) (by simp [CallsOk]) fun x U hx v hv => hV x U v hx hv⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact typed_trV hD M [] (hl p hp)

/-! ## The values of the operations in the input -/

section
variable [ByResults]

/-- The operations on the values of a link compare elements and keys as the input does, and their comparisons return there. -/
structure OpsKept (O : Oracle) (R : InputRead) (L : Link) (P : Program) : Prop where
  keeps : KeepsEq O R.program P (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program (linkCd O R.program))
    (linkCT O (linkCd O R.program) R L) (L.sig R).eqSorts (L.sig R).clSorts
  halts : EqHalts O R.program (L.sig R).kinds (CodeTy O R L) (L.sig R).eqSorts (L.sig R).clSorts

theorem opsKept {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} (hq : L.quots.isNone = true)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) {D : List Data} {P : Program}
    (hKi : (L.sig R).cmap.KeysInfIn P)
    (hPD : ProgData D P) : OpsKept O R L P := by
  have hq := Option.isNone_iff_eq_none.mp hq
  have hne : ∀ c, sort_equality P c = none := fun c => by
    cases P with
    | Program fns cs ss is eq ft =>
      cases hc : lookup_ctor cs c with
      | Ok k =>
        obtain ⟨d, i, fs, h⟩ := hPD.2 c k hc
        exact sort_equality_of hPD h
      | _ => simp only [sort_equality, hc]
  exact ⟨keepsEq_plain (K := (L.sig R).cmap) hO hi (link_elKinds L R) (link_clKinds L R) (link_noOwnEq L R hq) hne hKi codesT_plain
      codeTy_clo (.inr fun _ => Iff.rfl),
    eqHalts_of hO (link_elKinds L R) (link_clKinds L R) (ownHalts_of_noOwn (link_noOwnEq L R hq)) codeTy_clo⟩

/-! ## Maps -/

/-- The update of the map `m` at `a` with `b`. -/
def updTm (R : InputRead) (L : Link) (m a b : CapTm) : Option CapTm :=
  match m.k, m.ty with
  | .mmap A B kk w, .MapType X Y =>
    if L.quots.isNone && elK (L.sig R).eqSorts kk && kk.eqB a.k && w.eqB b.k && tyBeq X a.ty && tyBeq Y b.ty then
      some ⟨.mmap A B kk w, .MapType X Y, .store m.tm a.tm b.tm, m.calls ++ a.calls ++ b.calls⟩ else none
  | _, _ => none

theorem updTm_calls {R : InputRead} {L : Link} {m a b t : CapTm} (h : updTm R L m a b = some t) :
    t.calls = m.calls ++ a.calls ++ b.calls := by
  unfold updTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- The value of the map `m` at `a`. -/
def getTm (R : InputRead) (L : Link) (m a : CapTm) : Option CapTm :=
  match m.k, m.ty with
  | .mmap _ _ kk w, .MapType X Y =>
    if L.quots.isNone && elK (L.sig R).eqSorts kk && kk.eqB a.k && tyBeq X a.ty then
      some ⟨w, Y, .select m.tm a.tm, m.calls ++ a.calls⟩ else none
  | _, _ => none

theorem getTm_calls {R : InputRead} {L : Link} {m a t : CapTm} (h : getTm R L m a = some t) :
    t.calls = m.calls ++ a.calls := by
  unfold getTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- **The value of an update of a map.** -/
theorem updTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {tm ta tb t : CapTm} {m a b : Expr}
    (h : updTm R L tm ta tb = some t) (hm : tm.Holds O R L D M cs w m) (ha : ta.Holds O R L D M cs w a)
    (hb : tb.Holds O R L D M cs w b) : t.Holds O R L D M cs w (.MapUpdated m a b) := by
  unfold updTm at h
  split at h
  swap
  · cases h
  next A B kk k X Y hk ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hq, hel⟩, hka⟩, hkb⟩, hta⟩, htb⟩ := hok
  have hka := LK.eqB_eq _ _ hka
  have hkb := LK.eqB_eq _ _ hkb
  have hta := tyBeq_eq _ _ hta
  have htb := tyBeq_eq _ _ htb
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨rm, rm', Nm, m1, m2, m3, m4, m5⟩ := hm.up (e' := .MapUpdated m a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .MapUpdated m a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨rb, rb', Nb, b1, b2, b3, b4, b5⟩ := hb.up (e' := .MapUpdated m a b) fun p _ h => by simp [occurs_free, h]
  rw [hk] at m1 m2
  rw [ht] at m3
  rw [← hka] at a1 a2
  rw [← hkb] at b1 b2
  rw [← hta] at a3
  rw [← htb] at b3
  obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, rm = .MapV A0 B0 xs d0 := by cases m1; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨A1, B1, ys, d1, rfl, -⟩ := hasV_map m3
  obtain ⟨Nc, hNc⟩ := hop.halts.list (ra :: entryKeys xs)
  have hmk : ∀ x y, MapEntry.MapEntry x y ∈ xs → Has (L.sig R).kinds (CodeTy O R L) kk x := by
    cases m1 with | mmap h _ _ _ _ _ => exact h
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Nm Na) (max Nb Nc) := ⟨_, rfl⟩
  obtain ⟨zs, hz, -⟩ := Compared.so_map_put (O := O) (P := R.program) (fuel := F) (hNc F (by omega) hel) (k := ra) (v := rb)
    ⟨.head _, a1⟩ (xs := xs) fun x y hm => ⟨.tail _ (mem_entryKeys hm), hmk x y hm⟩
  obtain ⟨h1, zs', hz', h2⟩ := hop.keeps.put hel m1 m2 ⟨a1, a2⟩ ⟨b1, b2⟩ hz
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("m", .MapType X Y, .MapV A1 B1 ys d1), ("a", X, ra'), ("b", Y, rb')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl) <;> assumption)
    (e := .MapUpdated (.Variable "m") (.Variable "a") (.Variable "b")) (T := .MapType X Y)
    (.mapUpdated (.var rfl (hasV_fragTy m3)) (.var rfl (hasV_fragTy a3)) (.var rfl (hasV_fragTy b3)))
    (n := F) (u := .MapV A1 B1 zs' d1) (by simp [fevalA, lookup_var, env_vars, hz'])
  have e1 := hN "m" _ (.MapV A1 B1 ys d1) rfl (by simp [lookup_var])
  have e2 := hN "a" _ ra' rfl (by simp [lookup_var])
  have e3 := hN "b" _ rb' rfl (by simp [lookup_var])
  refine ⟨_, _, F, h1, h2, hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 e3 ⊢
    rw [m4, a4, b4, ← hu, ← e1, ← e2, ← e3]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, m5 E hE F (by omega), a5 E hE F (by omega), b5 E hE F (by omega), hz]

/-- **The value of a map at a key.** -/
theorem getTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {tm ta t : CapTm} {m a : Expr}
    (h : getTm R L tm ta = some t) (hm : tm.Holds O R L D M cs w m) (ha : ta.Holds O R L D M cs w a) :
    t.Holds O R L D M cs w (.MapApply m a) := by
  unfold getTm at h
  split at h
  swap
  · cases h
  next A B kk k X Y hk ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hq, hel⟩, hka⟩, hta⟩ := hok
  have hka := LK.eqB_eq _ _ hka
  have hta := tyBeq_eq _ _ hta
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨rm, rm', Nm, m1, m2, m3, m4, m5⟩ := hm.up (e' := .MapApply m a) fun p _ h => by simp [occurs_free, h]
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .MapApply m a) fun p _ h => by simp [occurs_free, h]
  rw [hk] at m1 m2
  rw [ht] at m3
  rw [← hka] at a1 a2
  rw [← hta] at a3
  obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, rm = .MapV A0 B0 xs d0 := by cases m1; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨A1, B1, ys, d1, rfl, -⟩ := hasV_map m3
  obtain ⟨Nc, hNc⟩ := hop.halts.list (ra :: entryKeys xs)
  have hmk : ∀ x y, MapEntry.MapEntry x y ∈ xs → Has (L.sig R).kinds (CodeTy O R L) kk x := by
    cases m1 with | mmap h _ _ _ _ _ => exact h
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Nm Na) Nc := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := Compared.so_map_get hO (P := R.program) (fuel := F) (hNc F (by omega) hel) (k := ra) (d := d0)
    ⟨.head _, a1⟩ (xs := xs) fun x y hm => ⟨.tail _ (mem_entryKeys hm), hmk x y hm⟩
  obtain ⟨z', hz', h1, h2⟩ := hop.keeps.get hel m1 m2 ⟨a1, a2⟩ hz
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("m", .MapType X Y, .MapV A1 B1 ys d1), ("a", X, ra')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (e := .MapApply (.Variable "m") (.Variable "a")) (T := Y)
    (.mapApply (.var rfl (hasV_fragTy m3)) (.var rfl (hasV_fragTy a3)))
    (n := F) (u := z') (by simp [fevalA, lookup_var, env_vars, hz'])
  have e1 := hN "m" _ (.MapV A1 B1 ys d1) rfl (by simp [lookup_var])
  have e2 := hN "a" _ ra' rfl (by simp [lookup_var])
  refine ⟨_, _, F, h1, h2, hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 ⊢
    rw [m4, a4, ← hu, ← e1, ← e2]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, m5 E hE F (by omega), a5 E hE F (by omega), hz]

/-! ## Sets -/

/-- The set `s` with the element `a`. -/
def addTm (R : InputRead) (L : Link) (D : List Data) (s a : CapTm) : Option CapTm :=
  match s.k, s.ty with
  | .mset A e, .SetType X =>
    if L.quots.isNone && clK (L.sig R).eqSorts (L.sig R).clSorts e && e.eqB a.k && tyBeq X a.ty && eqTyCheck D X then
      some ⟨.mset A e, .SetType X, .set_union (.set_singleton a.tm) s.tm, s.calls ++ a.calls⟩ else none
  | _, _ => none

theorem addTm_calls {R : InputRead} {L : Link} {D : List Data} {s a t : CapTm} (h : addTm R L D s a = some t) :
    t.calls = s.calls ++ a.calls := by
  unfold addTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- **The value of a set with one more element.** -/
theorem addTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {ts ta t : CapTm} {s a : Expr}
    (h : addTm R L D ts ta = some t) (hs : ts.Holds O R L D M cs w s) (ha : ta.Holds O R L D M cs w a) :
    t.Holds O R L D M cs w (.SetAdd s a) := by
  unfold addTm at h
  split at h
  swap
  · cases h
  next A k X hk ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hq, hcl⟩, hka⟩, hta⟩, hE⟩ := hok
  have hka := LK.eqB_eq _ _ hka
  have hta := tyBeq_eq _ _ hta
  have hE := eqTy_of_check hD hE
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨rs, rs', Ns, s1, s2, s3, s4, s5⟩ := hs.up (e' := .SetAdd s a) fun p _ h => by simp [occurs_free, h]
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .SetAdd s a) fun p _ h => by simp [occurs_free, h]
  rw [hk] at s1 s2
  rw [ht] at s3
  rw [← hka] at a1 a2
  rw [← hta] at a3
  obtain ⟨A0, xs, rfl⟩ : ∃ A0 xs, rs = .SetV A0 xs := by cases s1; exact ⟨_, _, rfl⟩
  obtain ⟨A1, ys, rfl, -⟩ := hasV_set s3
  obtain ⟨Nc, hNc⟩ := hop.halts.listFree (ra :: xs)
  obtain ⟨hxs, hA, hn0, hcx⟩ := has_set_inv s1
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Ns Na) Nc := ⟨_, rfl⟩
  obtain ⟨zs, hz, -⟩ := Compared.so_insert hO (P := R.program) (fuel := F) (hNc F (by omega) hcl) (xs := xs) (v := ra)
    (fun x hx => ⟨.tail _ hx, hxs x hx⟩) ⟨.head _, a1⟩
  simp only [VK] at s2
  obtain ⟨zs', hz', hp⟩ := (hop.keeps.el hcl).insert (fuel := F) hO (set_vh s1 s2) ⟨a1, a2⟩ hz
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("s", .SetType X, .SetV A1 ys), ("a", X, ra')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (e := .SetAdd (.Variable "s") (.Variable "a")) (T := .SetType X)
    (.setAdd (.var rfl (hasV_fragTy s3)) (.var rfl (hasV_fragTy a3)) (.inl hE))
    (n := F) (u := .SetV A1 zs') (by simp [fevalA, feval_setA, set_elems, set_with, lookup_var, env_vars, hz'])
  have e1 := hN "s" _ (.SetV A1 ys) rfl (by simp [lookup_var])
  have e2 := hN "a" _ ra' rfl (by simp [lookup_var])
  refine ⟨.SetV A0 zs, _, F, .mset (pm_has hp) hA (set_insert_pd hO.toSoundRest hn0 hz) (hop.keeps.coll.insert hO hz hcx),
    by simp only [VK]; exact pm_vk hp, hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 ⊢
    rw [s4, a4, ← hu, ← e1, ← e2]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, eval_set, s5 E hE F (by omega), a5 E hE F (by omega), set_elems, set_with, hz]

/-- The operations that make a set of two. -/
inductive SetOp where
  | union | inter | diff

/-- The expression of the operation. -/
def SetOp.expr : SetOp → Expr → Expr → Expr
  | .union => .SetUnion | .inter => .SetIntersection | .diff => .SetDifference

/-- The term of the operation. -/
def SetOp.term : SetOp → SmtTerm → SmtTerm → SmtTerm
  | .union => .set_union | .inter => .set_inter | .diff => .set_minus

/-- The kinds of the elements of the operation: any that a set has for unions, and those that the input compares for the others. -/
def SetOp.elOk (R : InputRead) (L : Link) : SetOp → LK → Bool
  | .union => clK (L.sig R).eqSorts (L.sig R).clSorts
  | _ => elK (L.sig R).eqSorts

/-- The set that `o` makes of `a` and `b`. -/
def setTm (R : InputRead) (L : Link) (D : List Data) (o : SetOp) (a b : CapTm) : Option CapTm :=
  match a.k, b.k, a.ty with
  | .mset A e, .mset _ e', .SetType X =>
    if L.quots.isNone && o.elOk R L e && e.eqB e' && tyBeq (.SetType X) b.ty && eqTyCheck D X then
      some ⟨.mset A e, .SetType X, o.term a.tm b.tm, a.calls ++ b.calls⟩ else none
  | _, _, _ => none

theorem setTm_calls {R : InputRead} {L : Link} {D : List Data} {o : SetOp} {a b t : CapTm} (h : setTm R L D o a b = some t) :
    t.calls = a.calls ++ b.calls := by
  unfold setTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- **The value of a union, an intersection or a difference.** -/
theorem setTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {o : SetOp} {ta tb t : CapTm} {a b : Expr}
    (h : setTm R L D o ta tb = some t) (ha : ta.Holds O R L D M cs w a) (hb : tb.Holds O R L D M cs w b) :
    t.Holds O R L D M cs w (o.expr a b) := by
  unfold setTm at h
  split at h
  swap
  · cases h
  next A k B k' X hk hk' ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hq, hel⟩, hkb⟩, htb⟩, hE⟩ := hok
  have hkb := LK.eqB_eq _ _ hkb
  subst hkb
  have htb := tyBeq_eq _ _ htb
  have hE := eqTy_of_check hD hE
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := o.expr a b) fun p _ h => by cases o <;> simp [SetOp.expr, occurs_free, h]
  obtain ⟨rb, rb', Nb, b1, b2, b3, b4, b5⟩ := hb.up (e' := o.expr a b) fun p _ h => by cases o <;> simp [SetOp.expr, occurs_free, h]
  rw [hk] at a1 a2
  rw [hk'] at b1 b2
  rw [ht] at a3
  rw [← htb] at b3
  obtain ⟨A0, xs, rfl⟩ : ∃ A0 xs, ra = .SetV A0 xs := by cases a1; exact ⟨_, _, rfl⟩
  obtain ⟨B0, ys, rfl⟩ : ∃ B0 ys, rb = .SetV B0 ys := by cases b1; exact ⟨_, _, rfl⟩
  obtain ⟨A1, xs', rfl, -⟩ := hasV_set a3
  obtain ⟨B1, ys', rfl, -⟩ := hasV_set b3
  obtain ⟨Nc, hNc⟩ := hop.halts.listFree (xs ++ ys)
  obtain ⟨Nd, hNd⟩ := hop.halts.list (xs ++ ys)
  obtain ⟨hxs, hA, hn0, hcx⟩ := has_set_inv a1
  obtain ⟨hys, -⟩ := has_set_inv b1
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Na Nb) (max Nc Nd) := ⟨_, rfl⟩
  simp only [VK] at a2 b2
  have hx : ∀ x ∈ xs, x ∈ xs ++ ys ∧ Has (L.sig R).kinds (CodeTy O R L) k x := fun x hx =>
    ⟨List.mem_append_left _ hx, hxs x hx⟩
  have hy : ∀ x ∈ ys, x ∈ xs ++ ys ∧ Has (L.sig R).kinds (CodeTy O R L) k x := fun x hx =>
    ⟨List.mem_append_right _ hx, hys x hx⟩
  obtain ⟨zs, zs', hev, hev', hp, hpd, hcz⟩ : ∃ zs zs',
      (∀ E, eval O R.program true F E a = .Ok (.SetV A0 xs) → eval O R.program true F E b = .Ok (.SetV B0 ys) →
        eval O R.program true F E (o.expr a b) = .Ok (.SetV A0 zs)) ∧
      feval noGraph O P F (.Env [] [.Binding "a" (.SetV A1 xs'), .Binding "b" (.SetV B1 ys')])
        (o.expr (.Variable "a") (.Variable "b")) = .Ok (.SetV A1 zs') ∧
      Pm (fun x y => VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k x y
        (linkCT O (linkCd O R.program) R L)) zs zs' ∧ prims_distinct zs = true ∧ (CodeTy O R L).coll zs := by
    have hfil : ∀ keep, elK (L.sig R).eqSorts k = true → ∃ zs zs', set_filter O R.program F xs ys keep = .Ok zs ∧
        set_filter O P F xs' ys' keep = .Ok zs' ∧ Pm (fun x y => VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
          (codesT O R.program (linkCd O R.program)) k x y (linkCT O (linkCd O R.program) R L)) zs zs' ∧
          prims_distinct zs = true ∧ (CodeTy O R L).coll zs := fun keep hel => by
      obtain ⟨zs, hz⟩ := Compared.so_filter hO (P := R.program) (fuel := F) (keep := keep) (hNd F (by omega) hel) hy hx
      obtain ⟨zs', hz', hp⟩ := (hop.keeps.el (elK_clK (link_clKinds L R).2.1 hel)).filter (fuel := F) hO (set_vh a1 a2) (set_vh b1 b2) hz
      exact ⟨zs, zs', hz, hz', hp, set_filter_pd hn0 hz, hop.keeps.coll.filter hO hz hcx⟩
    cases o with
    | union =>
      obtain ⟨zs, hz⟩ := Compared.so_insert_all hO (P := R.program) (fuel := F) (hNc F (by omega) hel) hx hy
      obtain ⟨zs', hz', hp⟩ := (hop.keeps.el hel).insert_all (fuel := F) hO (set_vh a1 a2) (set_vh b1 b2) hz
      exact ⟨zs, zs', fun E h1 h2 => by simp only [SetOp.expr, eval, eval_set, h1, h2, set_elems, set_with, hz],
        by simp [SetOp.expr, fevalA, feval_setA, set_elems, set_with, lookup_var, env_vars, hz'],
        hp, set_insert_all_pd hO.toSoundRest hn0 hz, hop.keeps.coll.insert_all hO hz hcx⟩
    | inter =>
      obtain ⟨zs, zs', hz, hz', h⟩ := hfil true hel
      exact ⟨zs, zs', fun E h1 h2 => by simp only [SetOp.expr, eval, eval_set, h1, h2, set_elems, set_with, hz],
        by simp [SetOp.expr, fevalA, feval_setA, set_elems, set_with, lookup_var, env_vars, hz'], h⟩
    | diff =>
      obtain ⟨zs, zs', hz, hz', h⟩ := hfil false hel
      exact ⟨zs, zs', fun E h1 h2 => by simp only [SetOp.expr, eval, eval_set, h1, h2, set_elems, set_with, hz],
        by simp [SetOp.expr, fevalA, feval_setA, set_elems, set_with, lookup_var, env_vars, hz'], h⟩
  have hA' : HasTy D [] [("a", .SetType X), ("b", .SetType X)] (.Variable "a") (.SetType X) := .var rfl (hasV_fragTy a3)
  have hB' : HasTy D [] [("a", .SetType X), ("b", .SetType X)] (.Variable "b") (.SetType X) := .var rfl (hasV_fragTy a3)
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("a", .SetType X, .SetV A1 xs'), ("b", .SetType X, .SetV B1 ys')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (T := .SetType X) (by
      cases o
      · exact .setUnion hA' hB' (.inl hE)
      · exact .setInter hA' hB' (.inl hE)
      · exact .setDiff hA' hB' (.inl hE)) hev'
  have e1 := hN "a" _ (.SetV A1 xs') rfl (by simp [lookup_var])
  have e2 := hN "b" _ (.SetV B1 ys') rfl (by simp [lookup_var])
  refine ⟨.SetV A0 zs, _, F, .mset (pm_has hp) hA hpd hcz, by simp only [VK]; exact pm_vk hp, hT, ?_, fun E hE n hn => ?_⟩
  · cases o <;>
    · simp only [SetOp.expr, SetOp.term, tr, __smtx_model_eval] at hu e1 e2 ⊢
      rw [a4, b4, ← hu, ← e1, ← e2]
      rfl
  · exact eval_up (evalOk_of_sound hO) hn (hev _ (a5 E hE F (by omega)) (b5 E hE F (by omega)))

/-- Whether `a` is in the set `s`. -/
def memTm (R : InputRead) (L : Link) (D : List Data) (a s : CapTm) : Option CapTm :=
  match s.k, s.ty with
  | .mset _ e, .SetType X =>
    if L.quots.isNone && elK (L.sig R).eqSorts e && e.eqB a.k && tyBeq X a.ty && eqTyCheck D X then
      some ⟨.bool, .BooleanType, .set_member a.tm s.tm, a.calls ++ s.calls⟩ else none
  | _, _ => none

theorem memTm_calls {R : InputRead} {L : Link} {D : List Data} {s a t : CapTm} (h : memTm R L D a s = some t) :
    t.calls = a.calls ++ s.calls := by
  unfold memTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- **The value of a membership.** -/
theorem memTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {ts ta t : CapTm} {s a : Expr}
    (h : memTm R L D ta ts = some t) (ha : ta.Holds O R L D M cs w a) (hs : ts.Holds O R L D M cs w s) :
    t.Holds O R L D M cs w (.ElementOfSet a s) := by
  unfold memTm at h
  split at h
  swap
  · cases h
  next A k X hk ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hq, hel⟩, hka⟩, hta⟩, hE⟩ := hok
  have hka := LK.eqB_eq _ _ hka
  have hta := tyBeq_eq _ _ hta
  have hE := eqTy_of_check hD hE
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨rs, rs', Ns, s1, s2, s3, s4, s5⟩ := hs.up (e' := .ElementOfSet a s) fun p _ h => by simp [occurs_free, h]
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .ElementOfSet a s) fun p _ h => by simp [occurs_free, h]
  rw [hk] at s1 s2
  rw [ht] at s3
  rw [← hka] at a1 a2
  rw [← hta] at a3
  obtain ⟨A0, xs, rfl⟩ : ∃ A0 xs, rs = .SetV A0 xs := by cases s1; exact ⟨_, _, rfl⟩
  obtain ⟨A1, ys, rfl, -⟩ := hasV_set s3
  obtain ⟨Nc, hNc⟩ := hop.halts.list (ra :: xs)
  obtain ⟨hxs, -⟩ := has_set_inv s1
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Ns Na) Nc := ⟨_, rfl⟩
  obtain ⟨c, hz⟩ := Compared.so_contains hO (P := R.program) (fuel := F) (hNc F (by omega) hel) (xs := xs) (v := ra)
    (fun x hx => ⟨.tail _ hx, hxs x hx⟩) ⟨.head _, a1⟩
  simp only [VK] at s2
  have hz' := (hop.keeps.el (elK_clK (link_clKinds L R).2.1 hel)).contains (fuel := F) hO ⟨a1, a2⟩ (set_vh s1 s2) hz
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("s", .SetType X, .SetV A1 ys), ("a", X, ra')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (e := .ElementOfSet (.Variable "a") (.Variable "s")) (T := .BooleanType)
    (.elementOf (.var rfl (hasV_fragTy a3)) (.var rfl (hasV_fragTy s3)) (.inl hE))
    (n := F) (u := .BoolV c) (by simp [fevalA, feval_setA, set_elems, lookup_var, env_vars, hz'])
  have e1 := hN "s" _ (.SetV A1 ys) rfl (by simp [lookup_var])
  have e2 := hN "a" _ ra' rfl (by simp [lookup_var])
  refine ⟨.BoolV c, _, F, .bool c, by simp [VK], hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 ⊢
    rw [s4, a4, ← hu, ← e1, ← e2]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, eval_set, s5 E hE F (by omega), a5 E hE F (by omega), set_elems, hz]

/-- Whether the elements of `a` are all in `b`. -/
def subTm (R : InputRead) (L : Link) (D : List Data) (a b : CapTm) : Option CapTm :=
  match a.k, b.k, a.ty with
  | .mset _ e, .mset _ e', .SetType X =>
    if L.quots.isNone && elK (L.sig R).eqSorts e && e.eqB e' && tyBeq (.SetType X) b.ty && eqTyCheck D X then
      some ⟨.bool, .BooleanType, .set_subset a.tm b.tm, a.calls ++ b.calls⟩ else none
  | _, _, _ => none

theorem subTm_calls {R : InputRead} {L : Link} {D : List Data} {a b t : CapTm} (h : subTm R L D a b = some t) :
    t.calls = a.calls ++ b.calls := by
  unfold subTm at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    cases h.2; rfl
  · cases h

/-- **The value of an inclusion.** -/
theorem subTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {ta tb t : CapTm} {a b : Expr}
    (h : subTm R L D ta tb = some t) (ha : ta.Holds O R L D M cs w a) (hb : tb.Holds O R L D M cs w b) :
    t.Holds O R L D M cs w (.SubsetOf a b) := by
  unfold subTm at h
  split at h
  swap
  · cases h
  next A k B k' X hk hk' ht =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hq, hel⟩, hkb⟩, htb⟩, hE⟩ := hok
  have hkb := LK.eqB_eq _ _ hkb
  subst hkb
  have htb := tyBeq_eq _ _ htb
  have hE := eqTy_of_check hD hE
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .SubsetOf a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨rb, rb', Nb, b1, b2, b3, b4, b5⟩ := hb.up (e' := .SubsetOf a b) fun p _ h => by simp [occurs_free, h]
  rw [hk] at a1 a2
  rw [hk'] at b1 b2
  rw [ht] at a3
  rw [← htb] at b3
  obtain ⟨A0, xs, rfl⟩ : ∃ A0 xs, ra = .SetV A0 xs := by cases a1; exact ⟨_, _, rfl⟩
  obtain ⟨B0, ys, rfl⟩ : ∃ B0 ys, rb = .SetV B0 ys := by cases b1; exact ⟨_, _, rfl⟩
  obtain ⟨A1, xs', rfl, -⟩ := hasV_set a3
  obtain ⟨B1, ys', rfl, -⟩ := hasV_set b3
  obtain ⟨Nc, hNc⟩ := hop.halts.list (xs ++ ys)
  obtain ⟨hxs, -⟩ := has_set_inv a1
  obtain ⟨hys, -⟩ := has_set_inv b1
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Na Nb) Nc := ⟨_, rfl⟩
  obtain ⟨c, hz⟩ := Compared.so_subset hO (P := R.program) (fuel := F) (hNc F (by omega) hel) (ys := ys) (xs := xs)
    (fun x hx => ⟨List.mem_append_right _ hx, hys x hx⟩) (fun x hx => ⟨List.mem_append_left _ hx, hxs x hx⟩)
  simp only [VK] at a2 b2
  have hz' := (hop.keeps.el (elK_clK (link_clKinds L R).2.1 hel)).subset (fuel := F) hO (set_vh a1 a2) (set_vh b1 b2) hz
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("a", .SetType X, .SetV A1 xs'), ("b", .SetType X, .SetV B1 ys')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (e := .SubsetOf (.Variable "a") (.Variable "b")) (T := .BooleanType)
    (.subsetOf (.var rfl (hasV_fragTy a3)) (.var rfl (hasV_fragTy a3)) (.inl hE))
    (n := F) (u := .BoolV c) (by simp [fevalA, feval_setA, set_elems, lookup_var, env_vars, hz'])
  have e1 := hN "a" _ (.SetV A1 xs') rfl (by simp [lookup_var])
  have e2 := hN "b" _ (.SetV B1 ys') rfl (by simp [lookup_var])
  refine ⟨.BoolV c, _, F, .bool c, by simp [VK], hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 ⊢
    rw [a4, b4, ← hu, ← e1, ← e2]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, eval_set, a5 E hE F (by omega), b5 E hE F (by omega), set_elems, hz]

/-- The empty set of elements of the type `T` of the input, which is of the kind and of the type of `a`. -/
def nilTm (D : List Data) (T : Ty) (a : CapTm) : CapTm := ⟨.mset (some (erase T)) a.k, .SetType a.ty, .set_empty (trT D a.ty), []⟩

/-- The finite set of `ts`, whose type of elements in the input is `T`. -/
def finTm (R : InputRead) (L : Link) (D : List Data) (T : Ty) : List CapTm → Option CapTm
  | [] => none
  | t :: ts => if eqTyCheck D t.ty then (t :: ts).foldlM (addTm R L D) (nilTm D T t) else none

/-- **The value of an empty set.** -/
theorem nilTm_holds {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {M : SmtModel} {cs : List LiftCap} {w : LiftCap → Value} {ta : CapTm} {a : Expr} (ha : ta.Holds O R L D M cs w a) {T : Ty}
    (hE : eqTyCheck D ta.ty = true) : (nilTm D T ta).Holds O R L D M cs w (.FiniteSet [] T) := by
  obtain ⟨ra, ra', Na, -, -, a3, -, -⟩ := ha
  have hF := hasV_fragTy a3
  refine ⟨.SetV T [], .SetV ta.ty [], 0, .mset (fun _ h => by cases h) (fun U h => by cases h; rfl) rfl
      (Vals.CollOk.nil (O := O) (P := R.program) (.inr fun _ => Iff.rfl)), by simp [VK, nilTm, Pm],
    hasV_set_of hF (.inl (eqTy_of_check hD hE)) (List.forall_mem_nil _), ?_, fun E _ n _ => ?_⟩
  · simp only [nilTm, __smtx_model_eval, trV, erase_frag hF]; rfl
  · simp only [eval, eval_list, set_insert_all, env_types, Inox.Quotient.resolve_nil hO.toSoundRest]

/-- A set to which elements are added one by one is the finite set of these. -/
theorem adds_eval {O : Oracle} {P : Program} {n : Int} {env : Env} {T : Ty} : ∀ {es : List Expr} {s : Expr} {xs : List Value} {r : Value},
    eval O P true n env s = .Ok (.SetV T xs) → eval O P true n env (es.foldl .SetAdd s) = .Ok r →
      ∃ vs ys, eval_list O P true n env es = .Ok vs ∧ set_insert_all O P n xs vs = .Ok ys ∧ r = .SetV T ys
  | [], s, xs, r, hs, h => by
    simp only [List.foldl_nil, hs, Result.Ok.injEq] at h
    exact ⟨[], xs, by rw [eval_list], by rw [set_insert_all], h.symm⟩
  | e :: es, s, xs, r, hs, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨v0, h0⟩ : ∃ v, eval O P true n env (.SetAdd s e) = .Ok v := adds_first h
    have h1 := h0
    simp only [eval, eval_set, hs, set_elems, set_with] at h1
    split at h1
    · next v hv =>
      split at h1
      · next ys hys =>
        cases h1
        obtain ⟨vs, zs, h2, h3, h4⟩ := adds_eval h0 h
        exact ⟨v :: vs, zs, by simp only [eval_list, hv, h2], by simp only [set_insert_all, hys, h3], h4⟩
      · cases h1
      · cases h1
    · cases h1
    · cases h1
where
  adds_first : ∀ {es : List Expr} {s : Expr} {r : Value}, eval O P true n env (es.foldl .SetAdd s) = .Ok r →
      ∃ v, eval O P true n env s = .Ok v
    | [], _, _, h => ⟨_, h⟩
    | e :: es, s, r, h => by
      obtain ⟨v, hv⟩ := adds_first (es := es) h
      simp only [eval, eval_set] at hv
      split at hv
      · next x hx =>
        split at hx
        · exact ⟨_, ‹_›⟩
        all_goals cases hx
      all_goals cases hv

/-- **The value of a finite set.** -/
theorem finTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {T : Ty} {ts : List CapTm} {t : CapTm} {es : List Expr}
    (h : finTm R L D T ts = some t) (hes : List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es) :
    t.Holds O R L D M cs w (.FiniteSet es T) := by
  have key : ∀ {ts : List CapTm} {es : List Expr}, List.Forall₂ (fun t e => t.Holds O R L D M cs w e) ts es →
      ∀ {s : CapTm} {e : Expr}, ts.foldlM (addTm R L D) s = some t → s.Holds O R L D M cs w e →
        t.Holds O R L D M cs w (es.foldl .SetAdd e) := by
    intro ts es hes
    induction hes with
    | nil => intro s e h hs; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; exact h ▸ hs
    | cons ha _ ih =>
      intro s e h hs
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s', h1, h2⟩ := h
      exact ih h2 (addTm_holds hO hty hD hPD hi hKi hw h1 hs ha)
  have hh : t.Holds O R L D M cs w (es.foldl .SetAdd (.FiniteSet [] T)) := by
    cases hes with
    | nil => cases h
    | cons ha has =>
      simp only [finTm] at h
      rw [Option.ite_none_right_eq_some] at h
      exact key (.cons ha has) h.2 (nilTm_holds hO hD ha h.1)
  have hfr : ∀ (p : Id) (es : List Expr) (s : Expr), (occurs_free p s || occurs_free_exprs p es) = true ↔
      occurs_free p (es.foldl .SetAdd s) = true := by
    intro p es
    induction es with
    | nil => intro s; simp [occurs_free_exprs]
    | cons e es ih => intro s; rw [List.foldl_cons, ← ih]; simp [occurs_free, occurs_free_exprs, Bool.or_assoc]
  obtain ⟨r, r', N, h1, h2, h3, h4, h5⟩ := hh
  refine ⟨r, r', N, h1, h2, h3, h4, fun E hE n hn => ?_⟩
  have h := h5 E (fun p hp ho => hE p hp (by
    have := (hfr p.src es (.FiniteSet [] T)).mpr ho
    simpa [occurs_free, occurs_free_exprs, or_comm] using this)) n hn
  obtain ⟨vs, ys, h6, h7, rfl⟩ := adds_eval (T := T) (xs := []) (by
    simp only [eval, eval_list, set_insert_all, env_types, Inox.Quotient.resolve_nil hO.toSoundRest]) h
  simp only [eval, h6, h7, env_types, Inox.Quotient.resolve_nil hO.toSoundRest]

theorem finTm_calls {R : InputRead} {L : Link} {D : List Data} {T : Ty} {ts : List CapTm} {t : CapTm}
    (h : finTm R L D T ts = some t) : t.calls = ts.flatMap CapTm.calls := by
  have key : ∀ {ts : List CapTm} {s : CapTm}, ts.foldlM (addTm R L D) s = some t → t.calls = s.calls ++ ts.flatMap CapTm.calls := by
    intro ts
    induction ts with
    | nil => intro s h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; simp [h]
    | cons a ts ih =>
      intro s h
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s', h1, h2⟩ := h
      rw [ih h2, addTm_calls h1, List.flatMap_cons, List.append_assoc]
  cases ts with
  | nil => cases h
  | cons a ts =>
    simp only [finTm] at h
    rw [Option.ite_none_right_eq_some] at h
    simpa [nilTm] using key h.2

/-! ## Comparisons and constructors -/

/-- Whether `a` and `b` are equal. -/
def eqTm (R : InputRead) (L : Link) (D : List Data) (a b : CapTm) : Option CapTm :=
  if L.quots.isNone && elK (L.sig R).eqSorts a.k && a.k.eqB b.k && tyBeq a.ty b.ty && eqTyCheck D a.ty then
    some ⟨.bool, .BooleanType, .eq a.tm b.tm, a.calls ++ b.calls⟩ else none

theorem eqTm_calls {R : InputRead} {L : Link} {D : List Data} {a b t : CapTm} (h : eqTm R L D a b = some t) :
    t.calls = a.calls ++ b.calls := by
  unfold eqTm at h
  rw [Option.ite_none_right_eq_some] at h
  cases h.2; rfl

/-- **The value of a comparison.** -/
theorem eqTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) (hKi : (L.sig R).cmap.KeysInfIn P)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {ta tb t : CapTm} {a b : Expr}
    (h : eqTm R L D ta tb = some t) (ha : ta.Holds O R L D M cs w a) (hb : tb.Holds O R L D M cs w b) :
    t.Holds O R L D M cs w (.Equals a b) := by
  unfold eqTm at h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hq, hel⟩, hkb⟩, htb⟩, hE⟩ := hok
  have hkb := LK.eqB_eq _ _ hkb
  have htb := tyBeq_eq _ _ htb
  have hE := eqTy_of_check hD hE
  have hop := opsKept (O := O) hO hq hi hKi hPD
  obtain ⟨ra, ra', Na, a1, a2, a3, a4, a5⟩ := ha.up (e' := .Equals a b) fun p _ h => by simp [occurs_free, h]
  obtain ⟨rb, rb', Nb, b1, b2, b3, b4, b5⟩ := hb.up (e' := .Equals a b) fun p _ h => by simp [occurs_free, h]
  rw [← hkb] at b1 b2
  rw [← htb] at b3
  obtain ⟨Nc, hNc⟩ := hop.halts.list [ra, rb]
  obtain ⟨F, hF⟩ : ∃ F, F = max (max Na Nb) Nc := ⟨_, rfl⟩
  obtain ⟨c, hz⟩ := hNc F (by omega) hel (a := ra) (b := rb) ⟨.head _, a1⟩ ⟨.tail _ (.head _), b1⟩
  have hr := hop.keeps.el (elK_clK (link_clKinds L R).2.1 hel)
  have hz' : O.value_eq P F ra' rb' = .Ok c := by
    rw [hr.low ⟨a1, a2⟩ ⟨b1, b2⟩ F, hr.eq ⟨a1, a2⟩ ⟨b1, b2⟩ hz]
  obtain ⟨hT, N, hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("a", ta.ty, ra'), ("b", ta.ty, rb')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl) <;> assumption)
    (e := .Equals (.Variable "a") (.Variable "b")) (T := .BooleanType)
    (.equals (.var rfl (hasV_fragTy a3)) (.var rfl (hasV_fragTy a3)) (.inl hE))
    (n := F) (u := .BoolV c) (by simp [fevalA, lookup_var, env_vars, hz'])
  have e1 := hN "a" _ ra' rfl (by simp [lookup_var])
  have e2 := hN "b" _ rb' rfl (by simp [lookup_var])
  refine ⟨.BoolV c, _, F, .bool c, by simp [VK], hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, __smtx_model_eval] at hu e1 e2 ⊢
    rw [a4, b4, ← hu, ← e1, ← e2]
    rfl
  · refine eval_up (evalOk_of_sound hO) hn ?_
    simp only [eval, a5 E hE F (by omega), b5 E hE F (by omega), hz]

/-- Whether `a` is of the constructor `c`. -/
def isTm (R : InputRead) (L : Link) (D : List Data) (a : CapTm) (c : Id) : Option CapTm :=
  match a.k, a.ty with
  | .data s, .ADTType d' [] => match (L.sig R).kinds c ((L.sig R).dtargs s), L.κ.lookup (c, s) with
    | some (s', _), some c' => match findCtor D c' with
      | some (d, i, _) =>
        if s' == s && d.name == d' then
          some ⟨.bool, .BooleanType, .Apply (.DtTester (nm d.name) d.decl i) a.tm, a.calls⟩ else none
      | none => none
    | _, _ => none
  | _, _ => none

theorem isTm_calls {R : InputRead} {L : Link} {D : List Data} {a t : CapTm} {c : Id} (h : isTm R L D a c = some t) :
    t.calls = a.calls := by
  unfold isTm at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  rw [Option.ite_none_right_eq_some] at h
  cases h.2; rfl

/-- **The value of a test of a constructor.** -/
theorem isTm_holds {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {P : Program} (hPD : ProgData D P)
    (hi : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d)
    {M : SmtModel} (hw : model_wf M) {cs : List LiftCap} {w : LiftCap → Value} {ta t : CapTm} {a : Expr} {c : Id}
    (h : isTm R L D ta c = some t) (ha : ta.Holds O R L D M cs w a) : t.Holds O R L D M cs w (.IsConstructor a c) := by
  unfold isTm at h
  split at h
  swap
  · cases h
  next s d' hk ht =>
  split at h
  swap
  · cases h
  next s' ks c' hks hc =>
  split at h
  swap
  · cases h
  next d i fs hf =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  obtain ⟨ra, ra', N, a1, a2, a3, a4, a5⟩ := ha.up (e' := .IsConstructor a c) fun p _ h => by simp [occurs_free, h]
  rw [hk] at a1 a2
  rw [ht] at a3
  have hcm : (L.sig R).cmap c ((L.sig R).dtargs s') = some c' := by
    obtain ⟨fs0, hl, hn, -, -⟩ := link_kinds_inv hks
    show L.ctorAt R c _ = some c'
    rw [ctorAt_eq hl, hn]
    exact hc
  cases a1 with
  | @data _ c0 tps ks1 vs hc0 hHs _ =>
  obtain ⟨c2, tps', tps0, ks2, vs', rfl, hc2, hks2, -⟩ := vk_adt_iff.mp a2
  have hcc : decide (c' = c2) = decide (c = c0) := by
    obtain rfl := (kinds_targs hks2).1
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
    · subst h; exact hi _ _ _ _ _ hcm hc2
    · subst h; exact Option.some.inj (hcm.symm.trans hc2)
  obtain ⟨hT, N', hN, hu⟩ := op_smt hO hty hD hPD hw (l := [("a", .ADTType d.name [], .ADTV c2 tps' vs')])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p rfl; assumption)
    (e := .IsConstructor (.Variable "a") c') (T := .BooleanType)
    (.isCons hf (.var rfl (hasV_fragTy a3)))
    (n := N) (u := .BoolV (decide (c = c0))) (by simp [fevalA, lookup_var, env_vars, hcc])
  have e1 := hN "a" _ (.ADTV c2 tps' vs') rfl (by simp [lookup_var])
  refine ⟨.BoolV (decide (c = c0)), _, N, .bool _, by simp [VK], hT, ?_, fun E hE n hn => ?_⟩
  · simp only [tr, hf, __smtx_model_eval] at hu e1 ⊢
    rw [a4, ← hu, ← e1]
    rfl
  · simp only [eval, a5 E hE n hn]

/-! ## The link -/

/-- The operations are the same where the datatypes whose values the input compares are. -/
theorem ops_congr {R R' : InputRead} {L L' : Link} (hq : L'.quots = L.quots) (h1 : (L'.sig R').eqSorts = (L.sig R).eqSorts)
    (h2 : (L'.sig R').clSorts = (L.sig R).clSorts) : updTm R' L' = updTm R L ∧ getTm R' L' = getTm R L ∧
      finTm R' L' = finTm R L ∧ addTm R' L' = addTm R L ∧ setTm R' L' = setTm R L ∧ memTm R' L' = memTm R L ∧
      subTm R' L' = subTm R L ∧ eqTm R' L' = eqTm R L := by
  have ha : addTm R' L' = addTm R L := by funext D s a; simp only [addTm, hq, h1, h2]
  refine ⟨?_, ?_, ?_, ha, ?_, ?_, ?_, ?_⟩
  · funext m a b; simp only [updTm, hq, h1]
  · funext m a; simp only [getTm, hq, h1]
  · funext D T ts; cases ts <;> simp only [finTm, ha]
  · funext D o a b
    have : o.elOk R' L' = o.elOk R L := by cases o <;> simp only [SetOp.elOk, h1, h2]
    simp only [setTm, hq, this]
  · funext D a s; simp only [memTm, hq, h1]
  · funext D a b; simp only [subTm, hq, h1]
  · funext D a b; simp only [eqTm, hq, h1]

end

end Inox.Certify
