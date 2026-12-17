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
variable [FunTyping]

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

/-- Each value has at most one code: what `codes` and `classCodes` give, where the code of a
value is the one of its class. -/
def CodeFun (C : Codes) : Prop :=
  ∀ j j' B B' u, C j = some B → B u → C j' = some B' → B' u → j = j'

theorem codeFun_codes (cd : Value → Int) : CodeFun (codes cd) := by
  intro j j' B B' u h hb h' hb'
  simp only [codes] at h h'
  split at h <;> split at h' <;> cases h <;> cases h'
  exact hb.symm.trans hb'

mutual
/-- Values related to the same value have the same SMT value, where each value has at most one
code: the relation fixes the constructors, the primitive values and the codes of the function
values, and only the type arguments, which the SMT value doesn't read, may differ. -/
theorem vr_trV {K : Id → Option Id} {C : Codes} (D : List Data) (hC : CodeFun C) :
    ∀ {v v1 v2 : Value}, VR K C v v1 → VR K C v v2 → trV D v1 = trV D v2
  | _, _, _, .prim hp, .prim _ => rfl
  | _, _, _, .prim hp, .adt _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .tuple _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .code _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prim hp, .prop _ _ _ _ => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .adt hK hs, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .adt hK hs, .adt hK' hs' => by
    rw [hK] at hK'
    cases hK'
    simp only [trV, trVs_eq]
    rw [vrs_trV D hC hs hs']
  | _, _, _, .tuple hs, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .tuple hs, .tuple hs' => by
    simp only [trV, trVl_eq, trVs_eq]
    rw [vrs_trV D hC hs hs']
  | _, _, _, .code h hb, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .code h hb, .code h' hb' => by rw [hC _ _ _ _ _ h hb h' hb']
  | _, _, _, .prop _ _ _ _, .prim hp => by simp [Inox.Encoded.IsPrim] at hp
  | _, _, _, .prop _ _ _ _, .prop _ _ _ _ => by simp [trV]

/-- `vr_trV`, member by member. -/
theorem vrs_trV {K : Id → Option Id} {C : Codes} (D : List Data) (hC : CodeFun C) :
    ∀ {vs vs1 vs2 : List Value}, VRs K C vs vs1 → VRs K C vs vs2 →
      vs1.map (trV D) = vs2.map (trV D)
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by
    simp only [List.map_cons]
    rw [vr_trV D hC h h', vrs_trV D hC hs hs']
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

/-- The lowering hypothesis of `guardOk_typing`, for the typing symbol of a type `Tin` of the
input whose lowering is the sort `T` of the parameter (`fieldTyOk`), of a plain kind, where each
value has at most one code: a value of `Tin` and its lowering by the typing symbol have the SMT
value of its lowering by `lowerV`, which is of `T` and typed in the program of Logos. -/
theorem hlow_lower {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : Id → Option Id} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {C : Codes} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Value → Int} {k : LK} {Tin T : Ty}
    (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hCf : CodeFun C) (hk : k.plain = true)
    (hf : fieldTyOk M Tin T = true) :
    ∀ v v', LTyped O (.Program fns cs ss is eqm ft) K C (.Env [] []) k Tin v v' → ∀ w,
      trV D v' = trV D w → HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  intro v v' ⟨ht, hvk⟩ w hw _
  have hf' : fieldTyOk M (O.resolve (env_types (Env.Env [] [])) Tin) T = true := by
    rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hf
  obtain ⟨hr, hv⟩ := lower_vh hO hTW hM hRC hC (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) (by omega) ht hf'
  refine ⟨lowerV cd K v, (vr_trV D hCf hr (vr_of_vk hk hvk)).trans hw, hv, fun env' => ?_⟩
  exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) env' (by omega) ht hf'

/-- The typing symbols of a link that the check accepts are guards of `GuardOk` in its graph, at
the program of the query: the graph answers each by the typing of its type (`typing_graph`), and
the lowerings of the values of that type are typed in the program (`hlow_lower`). -/
theorem guardsOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {cd : Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (env : Env) :
    GuardsOk (appGraph cd O R L (codes cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
      env (L.tys.map (·.1)) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, htypc⟩⟩, -⟩ := hlink
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  intro s hs hc y A hp x
  obtain ⟨⟨g0, k, T⟩, ht0⟩ : ∃ t, L.tys.find? (·.1 == s.name) = some t := by
    rcases h' : L.tys.find? (·.1 == s.name) with _ | t
    · simp only [List.contains_iff_mem, List.mem_map] at hc
      obtain ⟨t, ht, he⟩ := hc
      exact absurd (by simpa using he) (by simpa using List.find?_eq_none.mp h' t ht)
    · exact ⟨t, h'⟩
  have hm0 := List.mem_of_find?_eq_some ht0
  have he0 : g0 = s.name := by simpa using List.find?_some ht0
  subst he0
  have hck := htys _ hm0
  obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, -, heq⟩ := tysCheck_spec hck
  have hsf : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with hs' | hs'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs'
      exact absurd rfl (heq e he)
    · exact hs'
  obtain ⟨A', hA', hf⟩ := tysCheck_field hck hsf rfl
  rw [hp] at hA'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA'
  subst hA'
  have hG := typing_graph (cd := cd) (O := O) (C := codes cd) (D := dataOf r) ht0
    hT hυc hmc hcs0 hfp0 hlm0 hlc0
  refine guardOk_typing hG ?_ env x
  intro v v' hv w hw hwT
  obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm
    hdm hRC hIL (codes_code cd) (codeFun_codes cd) (tysCheck_plain hck) hf v v' hv w hw hwT
  refine ⟨u, hu1, hu2, fun env' => ?_⟩
  show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
    (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
  rw [hLrefs]
  exact hu3 env'

end Inox.Joined
