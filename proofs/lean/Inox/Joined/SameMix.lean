/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ResultTys
public import Inox.Joined.LamResults
import all Inox.Semantics

@[expose] public section

/-!
# Arguments of which some are equal and some are the same

A type-checked closure takes arguments that are the same to results that are the same where its parameters are of types
of `SameTyW` (`same_results`). Bags are of none: two that are the same may list their elements in other orders.
`same_results_mix` takes arguments that are one value at such types (`SameMix`), in tuples too, and the same at the
others.
-/

namespace Inox.Joined
open Inox.Semantics

/-- Two values of a type are one, or are of `S` where the type is of `Q`, or tuples of such values. -/
inductive SameMix (Q : Ty → Prop) (S : Value → Value → Prop) : Ty → Value → Value → Prop
  | refl {T : Ty} (v : Value) : SameMix Q S T v v
  | same {T : Ty} {v w : Value} (hT : Q T) (h : S v w) : SameMix Q S T v w
  | nil {T : Ty} : SameMix Q S T (.TupleV []) (.TupleV [])
  | cons {T : Ty} {Ts : List Ty} {v w : Value} {vs ws : List Value} (h : SameMix Q S T v w)
      (t : SameMix Q S (.TupleType Ts) (.TupleV vs) (.TupleV ws)) :
      SameMix Q S (.TupleType (T :: Ts)) (.TupleV (v :: vs)) (.TupleV (w :: ws))

theorem SameMix.mono {Q Q' : Ty → Prop} {S S' : Value → Value → Prop} (hQ : ∀ T, Q T → Q' T)
    (hS : ∀ v w, S v w → S' v w) {T : Ty} {v w : Value} (h : SameMix Q S T v w) : SameMix Q' S' T v w := by
  induction h with
  | refl v => exact .refl v
  | same hT h => exact .same (hQ _ hT) (hS _ _ h)
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

section
variable {A : Ask} {O : Oracle} {P : Program} {S : Int → Value → Value → Prop}
variable [EvalAdmits A P] [DataFree A] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P)
  (hA : ApplyMono O P) (hS : SameUpto O P S)
include hO hM hA hS

omit hA in
theorem sameMix_tr {T : Ty} {v w : Value} (h : SameMix (SameTyW False True A O P) (fun v w => ∀ n, S n v w) T v w) : TCVA A P T v → TCVA A P T w →
    TRq (· = O) P (some (sameLeaf A O P S)) T v w ∧ TRq (· = O) P (some (sameLeaf A O P S)) T w v := by
  induction h with
  | refl v => exact fun hv _ => ⟨tcv_tr hv, tcv_tr hv⟩
  | same hT h =>
    exact fun hv hw => ⟨trq_same hO hM hS hT _ _ (tcv_tr hv) h hv hw,
      trq_same hO hM hS hT _ _ (tcv_tr hw) (fun n => same_symm hO hM hS hT n _ hv hw (h n)) hw hv⟩
  | nil => exact fun hv _ => ⟨tcv_tr hv, tcv_tr hv⟩
  | cons h t ih1 ih2 =>
    intro hv hw
    obtain ⟨_, e, hv⟩ := tcv_tuple hv
    cases e
    obtain ⟨_, e, hw⟩ := tcv_tuple hw
    cases e
    cases hv with | cons hv tv =>
    cases hw with | cons hw tw =>
    obtain ⟨a, b⟩ := ih1 hv hw
    obtain ⟨c, d⟩ := ih2 (.tuple tv) (.tuple tw)
    obtain ⟨_, _, e1, e2, c⟩ := tr_tuple_cases c
    cases e1; cases e2
    obtain ⟨_, _, e1, e2, d⟩ := tr_tuple_cases d
    cases e1; cases e2
    exact ⟨.tuple (.cons a c), .tuple (.cons b d)⟩

/-- **A type-checked closure takes arguments of `SameMix` to results that are the same**: at both, it has no value, or
it has one at both and these are the same. -/
theorem same_results_mix (hAs : AsmAlike O P) (hq : AskOf A O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCVA A P (.FunctionType Ts U) f) (hU : SameTyW True False A O P U) {vs ws : List Value}
    (hv : TCVLA A P Ts vs) (hw : TCVLA A P Ts ws) 
    (h : SameMix (SameTyW False True A O P) (fun v w => ∀ n, S n v w) (.TupleType Ts) (.TupleV vs) (.TupleV ws)) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  obtain ⟨a, b⟩ := sameMix_tr hO hM hS h (.tuple hv) (.tuple hw)
  obtain ⟨_, _, e1, e2, a⟩ := tr_tuple_cases a
  cases e1; cases e2
  obtain ⟨_, _, e1, e2, b⟩ := tr_tuple_cases b
  cases e1; cases e2
  exact same_results_of hO hM hA hS (sameLeaf_ok hO hM hA hS)
    (hAs inferInstance (sameLeaf_sym hO hM hS) rfl (sameLeaf_ok hO hM hA hS) hq) False.elim hf hU hv hw a b

end

/-- **`same_results_mix` with the answers of the oracle**, at types of `congTy`, for results of `outcomeTy`. -/
theorem same_results_congTy {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE : erase_all Ts = Ts)
    (hU : outcomeTy (pCs P) (pSs P) U = true) {vs ws : List Value}
    (hv : O.have_types P (.Env [] []) vs Ts = true) (hw : O.have_types P (.Env [] []) ws Ts = true)
    (h : SameMix (fun T => congTy (pCs P) (pSs P) T = true) (fun v w => ∀ n, same_upto O P n v w = true)
      (.TupleType Ts) (.TupleV vs) (.TupleV ws)) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, same_upto O P n x y = true := by
  have hqa := hTW.consistentC
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest O.answer
  have := KeepsAdmitted.collsWith (P := P) hqa
  have hq : ∀ xs, O.have_types P (.Env [] []) xs Ts = true → TCVL O P Ts xs := fun xs hx =>
    hE ▸ tcvl_of_open hO hTW (hE.symm ▸ hT) (openAns_of hqa hx)
  exact same_results_mix hS (callMono_withAnswers hO O.answer) (applyMono_withAnswers hO O.answer)
    (sameUpto_sameR hS) (AsmsAlike.asms hqa) (askOf_withAnswers.2 rfl) hf
    (sameTy_of_outcomeTy hO hTW hqa hU) (hq _ hv) (hq _ hw)
    (h.mono (fun T h => (sameTy_of_congTy hO hTW hqa T h).mono id False.elim) fun _ _ h => h)

end Inox.Joined
