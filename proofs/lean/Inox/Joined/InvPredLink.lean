/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Invariants lowered to the predicates that the link pairs them with

Where the link pairs the function of the invariant of a constructor with a predicate of the query
(`Link.predPairs`), and the invariant has one parameter and a body that gives a Boolean or a
proposition (`invBody1`), such as a conditional on the constructor of its parameter between `true`
and the call of a proposition, a construction may be lowered to the assumption of the predicate on
the lowered construction (`adtInvProp`, `Link.invPreds`). The calls of the invariant give a Boolean
or a proposition without getting stuck (`fcall_invBody`), and the lowering of propositions, which lowers the body of the
invariant to that of the predicate (`predPairOk`), says that where the input decides the
proposition, the query decides the call of the predicate alike (`pair_truth`). So the signature
with these invariants lowered to their predicates has the source that the lowering needs
(`invPOk_of_pairs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false

/-- The call of a function of one parameter whose body is a proposition, which no graph answers,
gives that proposition, with any positive fuel. -/
theorem fcall_propBody {A : Asm} {G : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {f f0 x : Id} {tparams : List Id} {pts : List Ty} {rt : Ty} {b : Expr} (hG : G f = none)
    (hl : lookup_fun fs f = .Ok (.FunDef f0 tparams [x] pts rt b)) (hp : propForm b = true)
    {n : Int} (hn : 0 < n) (tps : List Ty) (tenv : List TypeBinding) (v : Value) :
    fcallA A G O (.Program fs cs ss is eqm ft) n f tps tenv [v] =
      .Ok (.PropV b (capture (.Env (bind_types tparams tps tenv) [.Binding x v]) b)) := by
  rw [fcallA]
  simp only [show ¬n ≤ 0 by omega, ↓reduceDIte, hG, hl, bind_all]
  exact feval_propForm hp

/-- A function of one parameter whose body is a proposition doesn't get stuck. -/
theorem fcall_propBody_ne {A : Asm} {G : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {f : Id} (hG : G f = none) (hb : propBody1 fs f = true) (n : Int) (tps : List Ty)
    (tenv : List TypeBinding) (v : Value) :
    fcallA A G O (.Program fs cs ss is eqm ft) n f tps tenv [v] ≠ .Stuck := by
  unfold propBody1 at hb
  split at hb
  · next f0 tparams x pts rt b hl =>
    simp only [Bool.and_eq_true] at hb
    by_cases hn : n ≤ 0
    · rw [fcallA]; simp [hn]
    · rw [fcall_propBody hG hl hb.2 (by omega)]; simp
  · cases hb

/-- What a body of `invBody` evaluates to: it doesn't get stuck, and its value is a Boolean or a
proposition. -/
def InvOut (r : Result Value) : Prop :=
  r ≠ .Stuck ∧ ∀ w, r = .Ok w → (∃ b, w = .BoolV b) ∨ ∃ t penv, w = .PropV t penv ∧ propForm t = true

/-- A body of `invBody`, where its parameter `x` is a construction of `c` and the tests of `ts` are of
`c`, doesn't get stuck, and gives a Boolean or a proposition. -/
theorem feval_invBody {A : Asm} {G : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hG : ∀ g, G g = none) {x c : Id} {vtps : List Ty} {vs : List Value} {env : Env}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c vtps vs)) :
    ∀ (k : Nat) (ts : List Id) (e : Expr), invBody fs x ts k e = true → (∀ d ∈ ts, d = c) → ∀ n,
      InvOut (fevalA A G O (.Program fs cs ss is eqm ft) n env e)
  | 0, _, _, h, _, _ => by simp [invBody] at h
  | k + 1, ts, e, h, hts, n => by
    unfold invBody at h
    split at h
    · -- a literal
      exact ⟨by rw [fevalA]; simp, fun w hw => by rw [fevalA] at hw; cases hw; exact .inl ⟨_, rfl⟩⟩
    · -- a conditional on a test of the constructor of `x`
      next y d a b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      by_cases hd : d = c
      · have he : fevalA A G O (.Program fs cs ss is eqm ft) n env
            (.IfExpr (.IsConstructor (.Variable y) d) a b) = fevalA A G O (.Program fs cs ss is eqm ft) n env a := by
          rw [fevalA]; simp [feval_boolA, fevalA, hx, hd]
        rw [he]
        exact feval_invBody hG hx k _ a ha (fun d' hd' => by
          rcases List.mem_cons.mp hd' with rfl | h
          · exact hd
          · exact hts d' h) n
      · have he : fevalA A G O (.Program fs cs ss is eqm ft) n env
            (.IfExpr (.IsConstructor (.Variable y) d) a b) = fevalA A G O (.Program fs cs ss is eqm ft) n env b := by
          rw [fevalA]; simp [feval_boolA, fevalA, hx, hd]
        rw [he]
        exact feval_invBody hG hx k ts b hb hts n
    · -- a call of a function whose body is a proposition
      next g a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hpb, ha⟩ := h
      have hargs : feval_listA A G O (.Program fs cs ss is eqm ft) n env [a] = .Ok [.ADTV c vtps vs] := by
        split at ha
        · next y =>
          simp only [beq_iff_eq] at ha
          subst ha
          simp [feval_listA, fevalA, hx]
        · next y d z =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ha
          obtain ⟨⟨rfl, rfl⟩, hd⟩ := ha
          obtain rfl := hts d hd
          simp [feval_listA, fevalA, feval_boolA, hx]
        · cases ha
      rw [fevalA, hargs]
      dsimp only
      unfold propBody1 at hpb
      split at hpb
      · next f0 tparams x' pts rt b hl =>
        simp only [Bool.and_eq_true] at hpb
        by_cases hn : n ≤ 0
        · exact ⟨by rw [fcallA]; simp [hn], fun w hw => by rw [fcallA] at hw; simp [hn] at hw⟩
        · rw [fcall_propBody (hG g) hl hpb.2 (by omega)]
          exact ⟨by simp, fun w hw => by cases hw; exact .inr ⟨_, _, rfl, hpb.2⟩⟩
      · cases hpb
    · -- a proposition
      rw [feval_propForm h]
      exact ⟨by simp, fun w hw => by cases hw; exact .inr ⟨_, _, rfl, h⟩⟩

/-- The call of a function of `invBody1`, which no graph answers, on a construction doesn't get
stuck, and gives a Boolean or a proposition. -/
theorem fcall_invBody {A : Asm} {G : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hG : ∀ g, G g = none) {f : Id} (hb : invBody1 fs f = true) (n : Int) (tps : List Ty)
    (tenv : List TypeBinding) {c : Id} {vtps : List Ty} {vs : List Value} :
    InvOut (fcallA A G O (.Program fs cs ss is eqm ft) n f tps tenv [.ADTV c vtps vs]) := by
  unfold invBody1 at hb
  split at hb
  · next f0 tparams x pts rt b hl =>
    simp only [Bool.and_eq_true] at hb
    by_cases hn : n ≤ 0
    · exact ⟨by rw [fcallA]; simp [hn], fun w hw => by rw [fcallA] at hw; simp [hn] at hw⟩
    · rw [fcallA]
      simp only [hn, ↓reduceDIte, hG, hl, bind_all]
      exact feval_invBody (c := c) (vtps := vtps) (vs := vs) hG (by simp [env_vars, lookup_var]) 100 [] b hb.2
        (fun _ h => by cases h) _
  · cases hb

/-- What `Link.invPreds` lowers: invariants whose functions the link pairs with the predicates, of
one parameter and a proposition for their body. -/
theorem Link.invPreds_spec (R : InputRead) (L : Link) {c g : Id} {kp : LK}
    (h : L.invPreds R c = some (g, kp)) :
    ∃ f, (L.sig R).invFn c = some f ∧ (f, g, [kp]) ∈ L.predPairs R ∧ invBody1 R.funs f = true := by
  unfold Link.invPreds at h
  split at h
  · next f hf =>
    split at h
    · next hb =>
      split at h
      · next a g' kp' hfind =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm := List.mem_of_find?_eq_some hfind
        have hp := List.find?_some hfind
        simp only [beq_iff_eq] at hp
        subst hp
        exact ⟨_, hf, hm, hb⟩
      · cases h
    · cases h
  · cases h

section Sound
variable {Gs G : Graph} {O : Oracle} {Ps Pqs : List FunDef} {cs cs' : List Constructor}
  {ss ss' : List ADTSort} {is is' : List Interpretation} {eqm eqm' : FunctionEquality}
  {ft ft' : FunctionTypes} {S0 : LSig} {prs : List (Id × Id × List LK)}
  {leaf : QCtx → Bool → Expr → Expr → Bool} {Gq : QCtx → Expr → Bool}
  {C : Codes} {Cd : Vals} {CT : DCodes} {Itop : Env → Env → Prop}

/-- The signature `S` where the invariants of `ip` are lowered to the predicates that the lowering
of propositions `qLow` pairs their functions with, of one parameter and a proposition for their
body, has what the source of the lowering says of these invariants (`InvPOk`), where `qLow` is
sound. -/
theorem invPOk_of_pairs {S : LSig} {ip : Id → Option (Id × LK)}
    {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    {sb : List Id → List LK → Expr → Expr} (hO : O.Sound)
    (hK : (qLow S0 prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') S.cmap C S.kinds Cd CT Itop)
      U Di).Ok Gs G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S0 prs leaf Gq U Di) sb Ps Pqs p = true)
    (hsb : ∀ ps ks b vs bs, Has S.kinds Cd (.tuple ks) (.TupleV vs) → bind_all ps vs = .Ok bs →
      ∀ tys, TruthTo Gs O (.Program Ps cs ss is eqm ft) (.Env tys bs) b (sb ps ks b))
    (hGs : ∀ g, Gs g = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hip : ∀ c g kp, ip c = some (g, kp) →
      ∃ f, S.invFn c = some f ∧ (f, g, [kp]) ∈ prs ∧ invBody1 Ps f = true) :
    InvPOk Gs G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft')
      (S.withInvPred ip) C Cd CT := by
  intro c f g k kp tps tenv tenv' vs v' hf hg hkp hHas hvk
  obtain ⟨f', hf', hmem, hpb⟩ := hip c g kp hg
  have hff : f' = f := by
    have : S.invFn c = some f := hf
    rw [hf'] at this
    exact Option.some.inj this
  subst hff
  refine ⟨fun n => (fcall_invBody hGs hpb n tps tenv).1, fun n w hw => ?_⟩
  have hout := (fcall_invBody (A := asmC Gs O (.Program Ps cs ss is eqm ft)) (O := O)
    (cs := cs) (ss := ss) (is := is) (eqm := eqm) (ft := ft) hGs hpb n tps tenv
    (c := c) (vtps := erase_all (O.resolve_all tenv tps)) (vs := vs)).2 w hw
  refine ⟨hout.imp id fun ⟨t, penv, h, _⟩ => ⟨t, penv, h⟩, fun r hr => ?_⟩
  -- the call holds or fails, with some fuel, as its value is decided
  have hc : ∃ N, ctruthA (asmC Gs O (.Program Ps cs ss is eqm ft)) Gs O (.Program Ps cs ss is eqm ft)
      N f' tps tenv [.ADTV c (erase_all (O.resolve_all tenv tps)) vs] = .Ok r := by
    rcases hout with ⟨b, rfl⟩ | ⟨t, penv, rfl, ht⟩
    · simp only [invDec, Option.some.injEq] at hr
      subst hr
      exact ⟨n, by unfold ctruthA; rw [hw]; rfl⟩
    · simp only [invDec] at hr
      obtain ⟨m, hm⟩ := (asmC_as_iff hO).mp hr
      have hn : 0 < n := by
        by_cases hn : n ≤ 0
        · rw [fcallA] at hw; simp [hn] at hw
        · omega
      refine ⟨max m 0 + n + 1, ?_⟩
      unfold ctruthA
      rw [(fcall_mono_all hO (by omega : n ≤ max m 0 + n + 1) f' tps tenv _).ok hw]
      simp only [leafT, ht, ↓reduceIte, show ¬(max m 0 + n + 1 ≤ 0) by omega]
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ max m 0 + n + 1 - 1) t _).ok hm
  obtain ⟨N0, hc⟩ := hc
  have hT := pair_truth (p := (f', g, [kp])) (vs' := [v']) (args' := [.Variable g])
    (env' := .Env tenv' [.Binding g v']) hO hK hpairs hsb (fun p _ => hGs p.1) hG hmem
    (.tupleCons (has_sub hkp hHas) .tupleNil) ⟨vk_sub hkp hvk, trivial⟩
    ⟨0, fun _ _ => by simp [fevalA, feval_listA, env_vars, lookup_var]⟩ hc
  obtain ⟨N, hN⟩ := hT
  exact (asmC_as_iff hO).mpr ⟨N, hN N (le_refl _)⟩

end Sound

end Inox.Joined
