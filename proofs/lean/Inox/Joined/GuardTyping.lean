/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypingGraphTy
import Inox.Joined.Applications
import Inox.Reached.Sound

/-!
# The typing symbols as guards of quantifiers

A universal quantifier over a refined type is guarded in the query by the call of the typing
symbol of its type (`typing.<T>`). Where the graph answers that symbol by `typingGS`, the call
is the guard that `Inox.Bridge.GuardOk` asks for: it has a Boolean value at every value, and
where it is `true`, a value of the same SMT value is the lowering of a value of the type of the
input (`typingGS_true`). What remains is that such a lowering is typed in the program of the
query, which `guardOk_typing` takes as `hlow`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- A call of a function that the graph answers, at the value of a variable, is the answer at the
value. -/
theorem feval_graph_call {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      g [u] := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dif_neg hn, hG]

/-- Without fuel, a call is out of fuel. -/
theorem feval_call_nofuel {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {n : Int} (hn : n ≤ 0) (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      .OutOfFuel := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dif_pos hn]

mutual
/-- Values related to the same value without function values in it have the same SMT value: the
relation fixes the constructors and the primitive values, and only the type arguments, which
the SMT value doesn't read, may differ. -/
theorem vr_trV {K : Id → Option Id} {C : Codes} (D : List Data) :
    ∀ {v v1 v2 : Value}, CloFree v → VR K C v v1 → VR K C v v2 → trV D v1 = trV D v2
  | _, _, _, _, .prim hp, .prim _ => rfl
  | _, _, _, _, .prim hp, .adt _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, _, .prim hp, .tuple _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, _, .prim hp, .code _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, _, .prim hp, .prop _ _ _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, _, .adt hK hs, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, hf, .adt hK hs, .adt hK' hs' => by
    rw [hK] at hK'
    cases hK'
    simp only [trV, trVs_eq]
    rw [vrs_trV D (cloFree_adt hf) hs hs']
  | _, _, _, _, .tuple hs, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, hf, .tuple hs, .tuple hs' => by
    simp only [trV, trVl_eq, trVs_eq]
    rw [vrs_trV D (cloFree_tuple hf) hs hs']
  | _, _, _, hf, .code _ _, _ => absurd hf not_cloFree_closure
  | _, _, _, _, .prop _ _ _ _, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, _, .prop _ _ _ _, .prop _ _ _ _ => by simp [trV]

/-- `vr_trV`, member by member. -/
theorem vrs_trV {K : Id → Option Id} {C : Codes} (D : List Data) :
    ∀ {vs vs1 vs2 : List Value}, (∀ x ∈ vs, CloFree x) → VRs K C vs vs1 → VRs K C vs vs2 →
      vs1.map (trV D) = vs2.map (trV D)
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, hf, .cons h hs, .cons h' hs' => by
    simp only [List.map_cons]
    rw [vr_trV D (hf _ List.mem_cons_self) h h',
      vrs_trV D (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hs hs']
end

open Classical in
/-- The call of a typing symbol that the graph answers by `typingGS` is a guard of `GuardOk`,
where the lowerings of the values of the type of the input are typed in the program `P` of the
query at the type `T`, up to their SMT values (`hlow`). -/
theorem guardOk_typing {G : Graph} {O : Oracle} {P : Program} {D : List Data} {Ps : Program}
    {K : Id → Option Id} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id}
    (hG : G f = some (typingGS D O Ps K C env0 k Tin))
    {T : Ty} (hlow : ∀ v v', LTyped O Ps K C env0 k Tin v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) := by
  refine ⟨fun u _ => ?_, fun u n huT h => ?_⟩
  · refine ⟨1, decide (∃ v', trV D v' = trV D u ∧ TypingOf O Ps K C env0 k Tin v'), ?_⟩
    rw [feval_graph_call hG (by decide)]
    rfl
  · have hn : ¬n ≤ 0 := by
      intro hn
      rw [feval_call_nofuel hn] at h
      cases h
    rw [feval_graph_call hG hn] at h
    obtain ⟨v', hv', v, hT⟩ := typingGS_true h
    exact hlow v v' hT u hv' huT

end Inox.Joined
