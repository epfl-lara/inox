/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Witness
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
# The elements where a set is not of its type

A set that isn't of a type of sets has an element that isn't of the type of the elements. Inox names
it: a constant `elem`, which the typing of the set reads only where it is a member of the set. The
constant occurs in no assumption, so a model of the query can choose its value: such an element,
where there is one (`choose_elem`, `choose_elems`).

In the model so chosen the set is of its type unless the constant is a member of it, and unless the
constant isn't of the type of the elements, as the conditions of `build` say it (`elemRefs_hold`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The constant that Inox names an element of the set of the term `z`, of the type `SetType A` of the
query, where it isn't at the kind `k` one of elements of the type `U`. -/
structure ElemWit where
  n : native_String
  z : SmtTerm
  k : LK
  U : Ty
  A : Ty

/-- The term of the constant of `w`. -/
def ElemWit.con (D : List Data) (w : ElemWit) : SmtTerm := .UConst w.n (trT D w.A)

/-- The kind of the elements of `w`. -/
def ElemWit.e (w : ElemWit) : LK := elemKind w.A ((setKind w.k).getD .int)

/-- The constant `s` of the sort `S` isn't that of `w`, and the set of `w` doesn't mention it. -/
def ElemWit.free (w : ElemWit) (s : native_String) (S : SmtType) : Bool :=
  decide (Unreserved s) && !mentions s S w.z && decide (s ≠ w.n)

/-- The set of `w` doesn't mention its constant. -/
def ElemWit.ok (D : List Data) (w : ElemWit) : Bool :=
  decide (Unreserved w.n) && !mentions w.n (trT D w.A) w.z

/-- The typings that the constant of `w` gives of its set: it is of its type where the constant isn't a
member of it, and where the constant is of the type of the elements. -/
def elemRefs (c : BuildSig) (w : ElemWit) : List (List SmtTerm × TRef) :=
  match c.vals (.SetType w.A) w.z with
  | some V => if (setKind w.k).isSome && c.cmp [] w.U then
      ([.set_member (w.con c.data) w.z] :: build c 12 true [] [] (w.con c.data) w.e w.U w.A).map
        fun G => (V ++ G, ⟨[], [], w.z, w.k, .SetType w.U, .SetType w.A⟩)
    else []
  | none => []

section Sound
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The constant of `w` is an element of its set that isn't of the type of the elements, where there
is one. -/
def ElemOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (w : ElemWit) : Prop :=
  AtTy D M w.z (.SetType w.A) →
    SetElems D O Ps K C CT true M (.Env [] []) w.e w.z w.U w.A ∨
      (AtTy D M (w.con D) w.A ∧
        __smtx_model_eval M (.set_member (w.con D) w.z) = .Boolean true ∧
        ¬ElemTyped D O Ps K C CT true (.Env [] []) w.e w.U w.A (__smtx_model_eval M (w.con D)))

/-- `w` is kept by the constants that it doesn't mention. -/
theorem ElemOk.keeps {w : ElemWit} {s : native_String} {S : SmtType} (hf : w.free s S = true) :
    Keeps (ElemOk D O Ps K C CT · w) s S := by
  simp only [ElemWit.free, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
  obtain ⟨⟨hs, hz⟩, hn⟩ := hf
  intro M u h hat
  have hc : mentions s S (w.con D) = false := mentions_other hn _ _
  have e1 := eval_setConst hs M u _ hz
  have e2 := eval_setConst hs M u _ hc
  have e3 : __smtx_model_eval (setConst s S M u) (.set_member (w.con D) w.z) =
      __smtx_model_eval M (.set_member (w.con D) w.z) :=
    eval_setConst hs M u _ (by simp only [mentions, hc, hz, Bool.or_false])
  unfold AtTy at hat
  rw [e1] at hat
  unfold SetElems AtTy
  rw [e1, e2, e3]
  exact h hat

/-- A model takes an element of the set of `w` that isn't of the type of the elements, where there is
one, and what its other constants say (`Good`) stays. -/
theorem choose_elem (hD : DataOk D) {w : ElemWit} (hok : w.ok D = true) {Good : SmtModel → Prop}
    (hkeep : Keeps Good w.n (trT D w.A)) (hw : model_wf M) (hg : Good M) :
    ∃ M', Good M' ∧ model_wf M' ∧ ElemOk D O Ps K C CT M' w := by
  classical
  simp only [ElemWit.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨hs, hz⟩ := hok
  by_cases hbad : ∃ B xs, __smtx_model_eval M w.z = trV D (.SetV B xs) ∧
      HasV D (.SetV B xs) (.SetType w.A) ∧
      ∃ x ∈ xs, ¬ElemTyped D O Ps K C CT true (.Env [] []) w.e w.U w.A (trV D x)
  · obtain ⟨B, xs, he, hv, x, hx, hno⟩ := hbad
    obtain ⟨_, _, h, hB, -, hxs⟩ := hasV_set hv
    cases h
    have hval := agrees_trV hD M.usortDom x w.A (hxs x hx)
    have hc : __smtx_model_eval (setConst w.n (trT D w.A) M (trV D x)) (w.con D) = trV D x :=
      eval_setConst_self M _
    refine ⟨setConst w.n (trT D w.A) M (trV D x), hkeep M _ hg, wf_setConst hw hval.1 hval.2,
      fun _ => .inr ⟨⟨x, hxs x hx, hc⟩, ?_, by rw [hc]; exact hno⟩⟩
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [hc, eval_setConst hs M _ _ hz, he, trV, trVl_eq,
      member_eq M.usortDom _ _ _ fun s hs => ?_]
    · exact congrArg _ (decide_eq_true (List.mem_map_of_mem hx))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
      exact (agrees_trV hD M.usortDom y _ (hxs y hy)).2
  · refine ⟨M, hg, hw, fun ⟨v, hv, he⟩ => .inl ?_⟩
    obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hv
    refine ⟨xs.map (trV D), by rw [he, trV, trVl_eq, hB], fun s hs => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    by_contra hno
    exact hbad ⟨B, xs, he, hv, x, hx, hno⟩

/-- A model takes such an element for each of `ws`, and what `Good` says stays. -/
theorem choose_elems (hD : DataOk D) {Good : SmtModel → Prop} :
    ∀ {ws : List ElemWit}, (∀ w ∈ ws, w.ok D = true) →
      ws.Pairwise (fun w w' => w'.free w.n (trT D w.A) = true) →
      (∀ w ∈ ws, Keeps Good w.n (trT D w.A)) → ∀ {M : SmtModel}, model_wf M → Good M →
      ∃ M', Good M' ∧ model_wf M' ∧ ∀ w ∈ ws, ElemOk D O Ps K C CT M' w
  | [], _, _, _, M, hw, hg => ⟨M, hg, hw, fun _ h => absurd h List.not_mem_nil⟩
  | w :: ws, hok, hp, hk, M, hw, hg => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    obtain ⟨M1, h1, h2, h3⟩ := choose_elems hD (Good := Good)
      (fun w h => hok w (List.mem_cons_of_mem _ h)) hp2
      (fun w h => hk w (List.mem_cons_of_mem _ h)) hw hg
    obtain ⟨M2, ⟨h4, h5⟩, h6, h7⟩ := choose_elem hD (hok w List.mem_cons_self)
      (Good := fun M => Good M ∧ ∀ w ∈ ws, ElemOk D O Ps K C CT M w)
      (fun M v ⟨h1, h2⟩ => ⟨hk w List.mem_cons_self M v h1, fun w' hw' =>
        ElemOk.keeps (hp1 w' hw') M v (h2 w' hw')⟩) h2 ⟨h1, h3⟩
    exact ⟨M2, h4, h6, fun w' hw' => (List.mem_cons.mp hw').elim (fun h => h ▸ h7) (h5 w')⟩

/-- The typings that the constant of `w` gives of its set hold in the models that take it. -/
theorem elemRefs_hold (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hrp : C.Plain) {c : BuildSig}
    (hvals : ValsOk c.data M c.vals) (hcmp : CmpOk O Ps c.cmp)
    (hb : RecOk c.data O Ps K C CT M (build c 12)) {w : ElemWit}
    (h : ElemOk c.data O Ps K C CT M w) : GHold c.data O Ps K C CT M (elemRefs c w) := by
  intro G r hr
  unfold elemRefs at hr
  split at hr
  swap
  · cases hr
  next V hV =>
  split at hr
  swap
  · cases hr
  next hc =>
  rw [Bool.and_eq_true] at hc
  obtain ⟨hk, hcm⟩ := hc
  obtain ⟨e0, hk⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨G, hG, he⟩ := List.mem_map.mp hr
  cases he
  rcases hvals _ _ _ hV with ⟨g, hg, hgt⟩ | hat
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  have key : SetElems c.data O Ps K C CT true M (.Env [] []) w.e w.z w.U w.A →
      RefHold c.data O Ps K C CT M ⟨[], [], w.z, w.k, .SetType w.U, .SetType w.A⟩ := by
    rintro ⟨ws, hws, hel⟩
    obtain ⟨wv, hwv, hev⟩ := hat
    obtain ⟨-, -, -, -, hF, -⟩ := hasV_set hwv
    have hFS : FragTy c.data (.SetType w.A) := hasV_fragTy hwv
    simp only [FragTy] at hFS
    obtain ⟨v, u, h1, h2, h3, h4⟩ := setElems_typed hO hTW hrp hk (hcmp _ _ hcm []) hF hFS.2
      ⟨ws, hws, fun s hs =>
        let ⟨h1, v, w', h2, h3, h4, h5⟩ := hel s hs
        have he : w.e = elemKind w.A e0 := by simp [ElemWit.e, hk]
        ⟨h1, v, w', h2, fun h => ⟨(h3 h).1, vk_elemKind (he ▸ (h3 h).2)⟩, h4, vk_elemKind (he ▸ h5)⟩⟩
    exact ⟨[], trivial, v, u, h1, (h2 rfl).1, ⟨h3, h4⟩, (h2 rfl).2⟩
  rcases h hat with h | ⟨hac, hm, hno⟩
  · exact .inr (key h)
  rcases List.mem_cons.mp hG with rfl | hG
  · exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hm⟩
  rcases hb true [] [] [] _ _ _ _ _ trivial hac hG with ⟨g, hg, hgt⟩ | ⟨v, w', he, hf, hT, hr⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
  · obtain ⟨wa, hwa, hea⟩ := hac
    exact absurd ⟨⟨wa, hwa, hea.symm⟩, v, w', he.symm, hf, hT, hr⟩ hno

end Sound

end Inox.TypedTerms
