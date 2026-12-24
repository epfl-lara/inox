/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefCodes
public import Inox.Joined.KnownTy
public import Inox.Joined.LinkCodes
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# A function value of the types of merges

The functions that merge maps are of types `(A, B, C) → C`. Such a type has a function value whatever
its types are, and whether functions are partial or total: the projection on the last argument
(`projV`, `has_type_projV`). Its code is the one that the graph gives the merge, so that the typing of
this code at the type of the merge holds.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The projection on the last argument, of the type `(A, B, C) → C`. -/
def projV (A B C : Ty) : Value :=
  .ClosureV [.Param "$k" A, .Param "$m" B, .Param "$n" C] (.Variable "$n") (.Env [] [])

variable {O : Oracle} {P : Program}

/-- The results of `projV` are its last arguments. -/
theorem projV_apply {qa : Question → Bool} {A B C : Ty} {n : Int} {vs : List Value} {r : Value}
    (h : apply_with O qa P true n (projV A B C) vs = .Ok r) : ∃ a b, vs = [a, b, r] := by
  simp only [projV, apply_with] at h
  split at h
  · cases h
  match vs with
  | [a, b, c] =>
    simp [param_ids, bind_all, append_env, eval_with, env_vars, lookup_var] at h
    exact ⟨a, b, by rw [h]⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [param_ids, bind_all] at h

theorem projV_apply_ok (qa : Question → Bool) (A B C : Ty) (a b c : Value) :
    apply_with O qa P true 1 (projV A B C) [a, b, c] = .Ok c := by
  simp [projV, apply_with, param_ids, bind_all, append_env, eval_with, env_vars, lookup_var]

theorem projV_tcv {A B C : Ty} (hA : erase A = A) (hB : erase B = B) (hC : erase C = C) :
    TCV O P (.FunctionType [A, B, C] C) (projV A B C) := by
  have := TCV.clo (O := O) (P := P) (tys := []) (vs := [])
    (ps := [.Param "$k" A, .Param "$m" B, .Param "$n" C]) (b := .Variable "$n") (U := C)
    [] gtOk_nil [] [] (by
      simp only [param_types, esubsts_nil, erase_all, hA, hB, hC]
      simp [param_ids, tcE, ibVarTy, hC])
    (fun x _ => ⟨fun h => by simp [ibVarTy] at h, fun ⟨_, h⟩ => by simp [lookup_var] at h⟩)
    (fun x T v hx hv => by simp [ibVarTy] at hx) tyAgree_nil
  simpa only [param_types, esubsts_nil, erase_all, hA, hB, hC, projV] using this

/-- The projection on the last argument is of its type, whether functions are partial or total. -/
theorem has_type_projV (hO : O.Sound) (hTW : O.TypingWF P) {A B C : Ty}
    (hE : erase (.FunctionType [A, B, C] C) = .FunctionType [A, B, C] C)
    (hT : congTy (pCs P) (pSs P) (.FunctionType [A, B, C] C) = true)
    (hG : congTys (pCs P) (pSs P) [A, B, C] = true) :
    O.has_type P (.Env [] []) (projV A B C) (.FunctionType [A, B, C] C) = true := by
  have hEr := hE
  simp only [erase, erase_all, Ty.FunctionType.injEq, List.cons.injEq, and_true] at hE
  obtain ⟨⟨hA, hB, hC⟩, -⟩ := hE
  have hf := projV_tcv (O := O) (P := P) hA hB hC
  have hTs := hT
  simp only [congTy, Bool.and_eq_true, List.all_eq_true] at hTs
  have hsC := (hTs.1 C (by simp)).1
  -- the arguments that Inox types are values of type-checked closures
  have hq : ∀ xs, openAns O (.have_types P (.Env [] []) xs [A, B, C]) = true →
      TCVL O P [A, B, C] xs := fun xs hx =>
    tcvl_of_openTcv hTW (fun T hm => kn_open hO hTW T (hTs.1 T hm).2) (fun _ h => h) hx
  refine (has_type_fn hO hTW).mpr ⟨_, _, _, rfl, ?_, ?_, ?_, congruent_of_tcv hO hTW hf
    (fun _ hqa T hm => sameTy_of_congTy hO hTW hqa T (congTys_iff.1 hG T hm))
    (fun _ hqa => sameTy_of_congTy hO hTW hqa C hTs.2) hq, ?_⟩
  · simp only [param_types, env_types]
  · refine hTW.detC (.function_has_type P (.Env [] []) (projV A B C) [A, B, C] C) _
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, erase_all, hA, hB, hC]
    by_cases ha : apply_with O qa P true fuel (projV A B C) vs = .Ok r
    · cases hv : qa (.have_types P (.Env [] []) vs [A, B, C])
      · simp
      · obtain ⟨a, b, rfl⟩ := projV_apply ha
        have hr : TCV O P C r := by
          cases hq _ (openAns_of hqa hv) with
          | cons _ h => cases h with
            | cons _ h => cases h with
              | cons h _ => exact h
        have hd := hTW.true_detC (.has_type P (.Env [] []) r C) (by simp [Question.IsExt])
          ((has_type_sh hO hTW hTW _ C r [] (Nat.lt_succ_self _) hsC).mpr (tcv_valTy hr))
        simp [hqa.2 _ _ hd]
    · simp [ha]
  · refine hTW.detC (.function_terminates P (.Env [] []) (projV A B C) [A, B, C]) _
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith]
    split
    · rfl
    · rename_i P
      simp only [decide_eq_true_eq]
      intro vs
      cases hv : qa (.have_types _ (.Env [] []) vs [A, B, C])
      · simp
      · match vs, hq _ (openAns_of hqa hv) with
        | [a, b, c], .cons _ (.cons _ (.cons _ .nil)) =>
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          exact ⟨1, c, by simpa using projV_apply_ok qa A B C a b c⟩
  · refine (hTW.admitted _ _ _ _ (.inr (.inr ?_))).trans ?_
    · simp [noAsmV, noAsm, noAsmFree]
    · rw [env_types, resolve_empty hO]
      exact admissible_of_tcv hO.toSoundRest (hEr.symm ▸ hf)

/-- The code that the graph answers the calls of `c` with, for a constant `c` that a function that
merges maps calls: that of the projection of its type. -/
noncomputable def mergeCode (cd : Ty → Value → Int) (L : Link) (c : Id) : Int :=
  match L.mergeTy c with
  | some (.FunctionType [A, B, C] C') => cd (.FunctionType [A, B, C] C') (projV A B C)
  | _ => 0

open Classical in
/-- The typing symbols of `Link.mergeTyped` hold of the code of `c` in the graph. -/
theorem typing_mergeCode [FunTyping] [ByResults] (hO : O.Sound) {cd : Ty → Value → Int} {R : InputRead}
    (hTW : O.TypingWF R.program) {L : Link} {D : List Data} {K : CMap} {m : Mng} {c t : Id}
    (h : L.mergeTyped R c t = true) : ∃ k T, L.tys.find? (·.1 == t) = some (t, k, T) ∧
      typingGB m D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T
        [.IntV (mergeCode cd L c)] = .Ok (.BoolV true) := by
  unfold Link.mergeTyped at h
  split at h
  · next t0 k T T' ht hc =>
    obtain rfl : t0 = t := by simpa using List.find?_some ht
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hTT, hp⟩, hk⟩ := h
    cases tyEq_eq _ _ _ hTT
    refine ⟨k, T, ht, ?_⟩
    unfold projOk at hp
    split at hp
    · next A B C C' =>
      simp only [Bool.and_eq_true] at hp
      obtain ⟨⟨⟨hC, hE⟩, hT⟩, hG⟩ := hp
      cases tyEq_eq _ _ _ hC
      have hht := has_type_projV hO hTW (tyEq_eq _ _ _ hE) hT hG
      have hj : mergeCode cd L c = cd (.FunctionType [A, B, C] C) (projV A B C) := by
        simp only [mergeCode, hc]
      -- the code stands for the projection
      have hB : ∃ B', (L.fnCodes O cd R (codesT O R.program cd) (.FunctionType [A, B, C] C))
          (mergeCode cd L c) = some B' ∧ B' (projV A B C) := by
        rw [hj]
        unfold Link.fnCodes
        split
        · exact ⟨_, rfl, .inl ⟨_, rfl, rfl⟩⟩
        · exact codesT_code cd _ _
      obtain ⟨B', hB, hb⟩ := hB
      have hvk : VK K (L.fnCodes O cd R (codesT O R.program cd) (.FunctionType [A, B, C] C)) k
          (projV A B C) (.IntV (mergeCode cd L c)) := by
        split at hk
        · exact vk_any.mpr (.code hB hb)
        · exact vk_code_of (by rw [codesAt_all]; exact hB) hb
        · cases hk
      have hh : m.HoldsC O R.program K (L.fnCodes O cd R (codesT O R.program cd)
          (.FunctionType [A, B, C] C)) (.Env [] []) k (.FunctionType [A, B, C] C)
          (.IntV (mergeCode cd L c)) :=
        holdsC_fn rfl (.inl ⟨k, like_refl k, _, hht, hvk⟩)
      simp only [typingGB]
      exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_true (holds_self hh))
    · cases hp
  · cases h

end Inox.Joined
