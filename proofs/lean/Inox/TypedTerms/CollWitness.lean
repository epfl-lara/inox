/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.MapWitness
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
# The witnesses where collections aren't of their types

The elements of sets (`ElemWit`) and the keys of maps (`KeyWit`) that Inox names where these aren't of
their types, as one: a model of the query takes a list of them, one after the other
(`choose_colls`), and they give typings of the sets and of the maps (`collRefs_hold`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- An element of a set, or a key of a map. -/
inductive CollWit where
  | elem (w : ElemWit)
  | key (w : KeyWit)

/-- The constants of `w`, with their sorts. -/
def CollWit.consts (D : List Data) : CollWit → List (native_String × SmtType)
  | .elem w => [(w.n, trT D w.A)]
  | .key w => w.consts D

/-- The constant `s` of the sort `S` is none of those of `w`, and its set or map doesn't mention it. -/
def CollWit.free : CollWit → native_String → SmtType → Bool
  | .elem w => w.free
  | .key w => w.free

/-- `ElemWit.ok` or `KeyWit.ok`. -/
def CollWit.ok (D : List Data) (key : List TypeBinding → Ty → LK → Bool) : CollWit → Bool
  | .elem w => w.ok D
  | .key w => w.ok D key

/-- The typings that the constants of `w` give of its set or map. -/
def collRefs (c : BuildSig) : CollWit → List (List SmtTerm × TRef)
  | .elem w => elemRefs c w
  | .key w => if w.ok c.data c.key then keyRefs c w else []

section Sound
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The model takes the constants of `w`. -/
def CollOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) : CollWit → Prop
  | .elem w => ElemOk D O Ps K C CT M w
  | .key w => KeyOkM D O Ps K C CT M w

omit [FunTyping] [FunCodes] in
theorem CollWit.unreserved {key : List TypeBinding → Ty → LK → Bool} {w : CollWit}
    (h : w.ok D key = true) : ∀ p ∈ w.consts D, Unreserved p.1 := by
  intro p hp
  cases w with
  | elem w =>
    simp only [CollWit.ok, ElemWit.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.mem_singleton.mp hp]
    exact h.1
  | key w =>
    simp only [CollWit.ok, KeyWit.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact (h.1.1.1.1.2 p hp).1

/-- `w` is kept by the constants that it doesn't mention. -/
theorem CollOk.keeps {w : CollWit} {s : native_String} {S : SmtType} (hf : w.free s S = true) :
    Keeps (CollOk D O Ps K C CT · w) s S := by
  cases w with
  | elem w => exact ElemOk.keeps hf
  | key w => exact KeyOkM.keeps hf

/-- A model takes the constants of each of `ws`, and what `Good` says stays. -/
theorem choose_colls (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    {key : List TypeBinding → Ty → LK → Bool} (hrp : C.Plain) (hkey : KeyOk O Ps K C key) {Good : SmtModel → Prop} :
    ∀ {ws : List CollWit}, (∀ w ∈ ws, w.ok D key = true) →
      ws.Pairwise (fun w w' => (w.consts D).all (fun p => w'.free p.1 p.2) = true) →
      (∀ w ∈ ws, ∀ p ∈ w.consts D, Keeps Good p.1 p.2) → ∀ {M : SmtModel}, model_wf M → Good M →
      ∃ M', Good M' ∧ model_wf M' ∧ ∀ w ∈ ws, CollOk D O Ps K C CT M' w
  | [], _, _, _, M, hw, hg => ⟨M, hg, hw, fun _ h => absurd h List.not_mem_nil⟩
  | w :: ws, hok, hp, hk, M, hw, hg => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    obtain ⟨M1, h1, h2, h3⟩ := choose_colls hO hTW hD hrp hkey (Good := Good)
      (fun w h => hok w (List.mem_cons_of_mem _ h)) hp2
      (fun w h => hk w (List.mem_cons_of_mem _ h)) hw hg
    have hkeep : ∀ p ∈ w.consts D,
        Keeps (fun M => Good M ∧ ∀ w ∈ ws, CollOk D O Ps K C CT M w) p.1 p.2 :=
      fun p hpm M v ⟨h1, h2⟩ => ⟨hk w List.mem_cons_self p hpm M v h1, fun w' hw' =>
        CollOk.keeps (List.all_eq_true.mp (hp1 w' hw') p hpm) M v (h2 w' hw')⟩
    have hokw := hok w List.mem_cons_self
    obtain ⟨M2, ⟨h4, h5⟩, h6, h7⟩ : ∃ M', (Good M' ∧ ∀ w ∈ ws, CollOk D O Ps K C CT M' w) ∧
        model_wf M' ∧ CollOk D O Ps K C CT M' w := by
      cases w with
      | elem w => exact choose_elem hD hokw (hkeep _ (List.mem_singleton_self _)) h2 ⟨h1, h3⟩
      | key w => exact choose_key hO hTW hD hrp hkey hokw hkeep h2 ⟨h1, h3⟩
    exact ⟨M2, h4, h6, fun w' hw' => (List.mem_cons.mp hw').elim (fun h => h ▸ h7) (h5 w')⟩

/-- The typings that the constants of `w` give hold in the models that take them. -/
theorem collRefs_hold (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hrp : C.Plain) {c : BuildSig}
    (hD : DataOk c.data) (hvals : ValsOk c.data M c.vals) (hcmp : CmpOk O Ps c.cmp)
    (hkey : KeyOk O Ps K C c.key) (hb : RecOk c.data O Ps K C CT M (build c 12)) {w : CollWit}
    (h : CollOk c.data O Ps K C CT M w) : GHold c.data O Ps K C CT M (collRefs c w) := by
  cases w with
  | elem w => exact elemRefs_hold hO hTW hrp hvals hcmp hb h
  | key w =>
    intro G r hr
    simp only [collRefs] at hr
    split at hr
    · next hok => exact keyRefs_hold hO hTW hD hvals hrp hkey hb hok h G r hr
    · cases hr

end Sound

end Inox.TypedTerms
