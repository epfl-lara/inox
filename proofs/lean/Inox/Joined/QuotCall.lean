/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamFirstOrder
public import Inox.Joined.HeldGraph
public import Inox.Joined.Held
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The equivalences of the quotients in the query

A call of a function of the input that is lowered has in the query the lowering of its value
(`call_lowered`), so the equivalences of quotients that no quotient occurs in have the same values in
the input, whose calls the semantics makes on values as they are, and in the query (`eqv_lowered`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- A held function has, on a graph that answers none of the held functions, the values that it has in
the semantics, whether guarded or not. -/
theorem call_heldOn {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {gd : Bool}
    (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {f : Id} (hf : (heldSet fs cs ss).contains f = true)
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {v : Value} {n : Int}
    (hv : call O (.Program fs cs ss is eqs ft) gd n f tps tenv vs = .Ok v) :
    fcall Gs O (.Program fs cs ss is eqs ft) n f tps tenv vs = .Ok v := by
  simp only [heldOk, Bool.and_eq_true] at h
  exact call_graph_of h.1 (fun _ _ => rfl) hG.1
    (fun _ _ _ he _ h' => held_graph h.1 h.2 (fun _ _ => rfl) hG.1 (fun s hs => ⟨rfl, hG.2 s hs⟩) he h')
    f hf tps tenv vs v
    (call_held (A := asmC noGraph O (.Program fs cs ss is eqs ft)) h.1 h.2 hf hv)

/-- A call of a function that a link without lambdas lowers, at arguments `es` that have the values `vs`, has in
the query the lowering of its value at those of the lowerings `es'` of the arguments. -/
theorem call_lowered_args [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    {f g : Id} {ks : List LK} {k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hf : S.funs f o = some (g, ks, k)) (ho : ∀ θ, o = some θ → θ = tps) (hcl : boundTys S.tenv tps = true) {Γ : Id → Option (Expr × LK)} {bs bs' : List Binding} {es es' : List Expr}
    (ha : Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
    (hE : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (.Env [] bs) (.Env [] bs') CT) {vs vs' : List Value} {n : Int}
    (hvs : feval_list Gs O Ps n (.Env [] bs) es = .Ok vs)
    (hvs' : ∀ m, feval_list G O P m (.Env [] bs') es' = .Ok vs') {v : Value}
    (h : fcall Gs O Ps n f tps [] vs = .Ok v) :
    ∃ v' M, VK S.cmap C k v v' CT ∧ ∀ m, M ≤ m → fcall G O P m g [] [] vs' = .Ok v' := by
  have hθ : TysAt S.tenv tps tps := hS.tysAt hcl
  have hl : Lowers S Γ (.FunctionInvocation f tps es) (.FunctionInvocation g [] es') k :=
    .call hf (fun θ h => by rw [ho θ h]; exact hθ) ha
  have hv : feval Gs O Ps n (.Env [] bs) (.FunctionInvocation f tps es) = .Ok v := by
    rw [fevalA, hvs]; exact h
  obtain ⟨-, v', h1, B', -, h2⟩ := lowers_eval0 hO hTW hF hC hG hsrc
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam,
      fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    hInl
    hS.refsOk
    ⟨hM, hK,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun _ _ => ⟨hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    (hS.tyOk0 hO) n.toNat hl 0 _ _ hE rfl n (Int.self_le_toNat n) v hv
  refine ⟨v', max n B', h1, fun m hm => ?_⟩
  have h2 := h2 m hm
  rw [fevalA, hvs'] at h2
  exact h2

/-- `call_lowered_args` for a call with one argument. -/
theorem call_lowered1 [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    {f g : Id} {k1 k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hf : S.funs f o = some (g, [k1], k)) (ho : ∀ θ, o = some θ → θ = tps) (hcl : boundTys S.tenv tps = true)
    {x x' v : Value} (hx : Has S.kinds Cd k1 x) (hvx : VK S.cmap C k1 x x' CT) {n : Int}
    (h : fcall Gs O Ps n f tps [] [x] = .Ok v) :
    ∃ v' M, VK S.cmap C k v v' CT ∧ ∀ m, M ≤ m → fcall G O P m g [] [] [x'] = .Ok v' := by
  let Γ : Id → Option (Expr × LK) := fun z => if z = "x" then some (.Variable "x", k1) else none
  have hE : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (.Env [] [.Binding "x" x]) (.Env [] [.Binding "x" x']) CT := by
    intro z w k hz
    simp only [Γ] at hz
    split at hz
    · next e =>
      subst e; cases hz
      exact ⟨x, rfl, hx, x', hvx, fun _ _ => by rw [fevalA]; rfl⟩
    · cases hz
  exact call_lowered_args hO hTW hS hLam hK hM hAp hF hC hG hsrc hInl hf ho hcl
    (es := [.Variable "x"]) (es' := [.Variable "x"]) (.tupleCons (.var rfl) .tupleNil) hE (vs' := [x'])
    (by simp [fevalA, feval_listA, lookup_var, env_vars])
    (fun _ => by simp [fevalA, feval_listA, lookup_var, env_vars]) h

/-- A call of a function that a link without lambdas lowers has in the query the lowering of its value. -/
theorem call_lowered [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    {f g : Id} {k1 k2 k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hf : S.funs f o = some (g, [k1, k2], k)) (ho : ∀ θ, o = some θ → θ = tps) (hcl : boundTys S.tenv tps = true)
    {x y x' y' v : Value} (hx : Has S.kinds Cd k1 x) (hy : Has S.kinds Cd k2 y)
    (hvx : VK S.cmap C k1 x x' CT) (hvy : VK S.cmap C k2 y y' CT) {n : Int}
    (h : fcall Gs O Ps n f tps [] [x, y] = .Ok v) :
    ∃ v' m, VK S.cmap C k v v' CT ∧ fcall G O P m g [] [] [x', y'] = .Ok v' := by
  let Γ : Id → Option (Expr × LK) := fun z => if z = "x" then some (.Variable "x", k1) else
    if z = "y" then some (.Variable "y", k2) else none
  have hE : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (.Env [] [.Binding "x" x, .Binding "y" y])
      (.Env [] [.Binding "x" x', .Binding "y" y']) CT := by
    intro z w k hz
    simp only [Γ] at hz
    split at hz
    · next e =>
      subst e; cases hz
      exact ⟨x, rfl, hx, x', hvx, fun _ _ => by rw [fevalA]; rfl⟩
    · split at hz
      · next e =>
        subst e; cases hz
        exact ⟨y, rfl, hy, y', hvy, fun _ _ => by rw [fevalA]; rfl⟩
      · cases hz
  obtain ⟨v', M, h1, h2⟩ := call_lowered_args hO hTW hS hLam hK hM hAp hF hC hG hsrc hInl hf ho hcl
    (es := [.Variable "x", .Variable "y"]) (es' := [.Variable "x", .Variable "y"])
    (.tupleCons (.var rfl) (.tupleCons (.var rfl) .tupleNil)) hE (vs' := [x', y'])
    (by simp [fevalA, feval_listA, lookup_var, env_vars])
    (fun _ => by simp [fevalA, feval_listA, lookup_var, env_vars]) h
  exact ⟨v', M, h1, h2 M (Int.le_refl _)⟩

/-- **The equivalence of a quotient has the same value in the query**: what `classOk_of` needs of it. -/
theorem eqv_lowered [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hheld : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft →
      heldOk fs cs ss = true ∧ HeldOn Gs fs cs ss)
    {f g : Id} {k kr : LK} {tps : List Ty} {o : Option (List Ty)}
    (hf : S.funs f o = some (g, [k, k], kr)) (hkr : kr = .bool ∨ kr = .prim)
    (ho : ∀ θ, o = some θ → θ = tps)
    (hh : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft → (heldSet fs cs ss).contains f = true)
    (hcl : boundTys S.tenv tps = true)
    {x y x' y' : Value} {b : Bool} {n : Int} (hx : Has S.kinds Cd k x) (hy : Has S.kinds Cd k y)
    (hvx : VK S.cmap C k x x' CT) (hvy : VK S.cmap C k y y' CT)
    (h : call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) :
    ∃ m, fcall G O P m g [] [] [x', y'] = .Ok (.BoolV b) := by
  have h0 : fcall Gs O Ps n f tps [] [x, y] = .Ok (.BoolV b) := by
    cases Ps with
    | Program fs cs ss is eqs ft =>
      obtain ⟨h1, h2⟩ := hheld _ _ _ _ _ _ rfl
      exact call_heldOn h1 h2 (hh _ _ _ _ _ _ rfl) h
  obtain ⟨v', m, h1, h2⟩ := call_lowered hO hTW hS hLam hK hM hAp hF hC hG hsrc hInl hf ho hcl hx hy hvx hvy h0
  rcases hkr with rfl | rfl
  · obtain ⟨-, rfl⟩ := h1
    exact ⟨m, h2⟩
  · obtain ⟨-, rfl⟩ := h1
    exact ⟨m, h2⟩

end Inox.Joined
