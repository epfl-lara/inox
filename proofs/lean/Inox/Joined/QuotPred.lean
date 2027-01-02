/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotCall
public import Inox.Lowered.LowersEval
public import Inox.Props
public import Inox.Quotient.Laws
public import Inox.Joined.Foralls
public import Inox.Joined.QuotLink
public import Inox.Joined.HeldGraphEq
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
# The calls of the predicates of the input in the query

A predicate of the input, whose body is a proposition, that the link lowers to a predicate of the
query, whose body is the lowering of it, holds or fails in the query where it holds or fails in the
input (`predCall_truth`), on the lowerings of the arguments: the call evaluates to its body, as a
proposition, in the environment of the arguments, whose truth the lowering keeps (`lowers_truth`),
and so does the call of the predicate of the query (`ptruth`).

An equivalence of a quotient that is such a predicate then holds in the query of the lowerings of
two values where it holds in the input of the values (`eqvP_lowered`, `EqvH`), where the input decides
the truth of its proposition (`PredDecided`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- A predicate `f` of the input, of the body `body` over `params`, is lowered to the predicate `g` of
the query, of the body `body'` over `params'`, at the parameters of the kinds `ks`: both bodies are
propositions, and `body'` is the lowering of `body` in the environment of the parameters. -/
structure PredLowers (Gs G : Graph) (Ps P : Program) (S : LSig) (f g : Id) (o : Option (List Ty))
    (ks : List LK) : Prop where
  low : ∃ tparams params params' body body', FunIn f tparams params body Ps ∧
    FunIn g [] params' body' P ∧ params'.Nodup ∧ params.length = ks.length ∧
    params'.length = ks.length ∧ Inox.FMono.propForm body = true ∧
    Inox.FMono.propForm body' = true ∧
    Lowers (S.scope o tparams) (paramsCtx params params' ks) body body' .any
  free : Gs f = none
  freeQ : G g = none

/-- **A lowered predicate holds or fails in the query as it does in the input**: where the call of
the predicate `f` of the input evaluates to a proposition that holds or fails, the call of the
predicate `g` of the query, at the lowerings of the arguments, holds or fails, from some fuel on. -/
theorem predCall_truth [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps) (hUn : UnintLow CT S C Cd Gs G O Ps)
    (hRf : RefsLow CT S C Cd Gs G O Ps P)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    {f g : Id} {ks : List LK} {tps : List Ty} {o : Option (List Ty)}
    (hL : PredLowers Gs G Ps P S f g o ks)
    (ho : ∀ θ, o = some θ → θ = tps) (hcl : boundTys S.tenv tps = true)
    {vs vs' : List Value} (hHas : Has S.kinds Cd (.tuple ks) (.TupleV vs))
    (hvrs : VKs S.cmap C ks vs vs' CT)
    {n m : Int} {t : Expr} {env : Env} (hc : fcall Gs O Ps n f tps [] vs = .Ok (.PropV t env))
    {b : Bool} (hr : ftruth Gs O Ps m env t = .Ok b) :
    ∃ N, ∀ n', N ≤ n' → ptruth G O P n' g [] vs' = .Ok b := by
  obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hp, hp', hlow⟩ := hL.low
  obtain ⟨-, bs, hbs, hbody⟩ := fcall_inv hL.free hFS hc
  rw [Inox.FMono.feval_propForm hp] at hbody
  cases hbody
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
  have hE := envOk_params (G := G) (O := O) (P := P) (tys := bind_types tparams tps [])
    (tys' := bind_types [] [] []) hl 0
  have hθ : TysAt S.tenv tps tps := hS.tysAt hcl
  have hTy : TyOk O (S.scope o tparams).tenv (Env.Env (bind_types tparams tps []) bs) :=
    tyOk_scope (env := Env.Env [] []) hO (hS.tyOk0 hO _ rfl)
      (fun θ h => by rw [ho θ h]; exact hθ)
  have hlow' : Lowers (S.scope o tparams) (paramsCtx params params' ks) t body' (propK t) := by
    rw [show propK t = .any by simp [propK, hp]]; exact hlow
  obtain ⟨N, hN⟩ := lowers_truth hO hTW hF hC hG hsrc hAp.ok
    (hUn.uns hS)
    hUn.unsT
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
    hInl
    (hRf.refsOk hS)
    ⟨hM, hK, fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    hRf.2
    (hUn.partialOk hS hAp)
    hlow' hE hTy hr
  refine ⟨max N 0 + 1, fun n' hn' => ?_⟩
  unfold ptruth
  rw [fcall_fun hL.freeQ hFP (by omega) _ _ hbs', Inox.FMono.feval_propForm hp']
  simp only [Inox.FMono.leafT, show ¬ n' ≤ 0 by omega, ite_false, hp', ite_true]
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
  exact hN _ (by omega)

/-- The input decides the proposition of each call of the equivalence `f` on `x` and `y`, on the graph
`Gs`, as the oracle answers it: with some fuel, its truth is that of `prop_holds`. -/
def PredDecidedOn (Gs : Graph) (O : Oracle) (Ps : Program) (f : Id) (tps : List Ty) (x y : Value) : Prop :=
  ∀ n t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env) →
    ∃ m b, ftruth Gs O Ps m env t = .Ok b ∧ O.answer (.prop_holds Ps env t) = b

/-- **An equivalence that is a predicate holds in the query as it does in the input** (what
`classOk_of` needs of it): where its call on `x` and `y` gives a proposition, which the input decides,
the predicate of the query that the link lowers it to holds or fails on the lowerings `x'` and `y'`
as the equivalence holds (`EqvH`) or not. -/
theorem eqvP_lowered [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps) (hUn : UnintLow CT S C Cd Gs G O Ps)
    (hRf : RefsLow CT S C Cd Gs G O Ps P)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hheld : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft →
      heldOk fs cs ss = true ∧ HeldOn Gs fs cs ss)
    {f g : Id} {k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hL : PredLowers Gs G Ps P S f g o [k, k])
    (ho : ∀ θ, o = some θ → θ = tps)
    (hh : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft → (heldSet fs cs ss).contains f = true)
    (hcl : boundTys S.tenv tps = true)
    {x y x' y' : Value} (hx : Has S.kinds Cd k x) (hy : Has S.kinds Cd k y)
    (hvx : VK S.cmap C k x x' CT) (hvy : VK S.cmap C k y y' CT)
    (htot : ∃ n, (∃ b, call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) ∨
      ∃ t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env))
    (hdec : PredDecidedOn Gs O Ps f tps x y) :
    ∃ n β, ptruth G O P n g [] [x', y'] = .Ok β ∧ (β = true ↔ Inox.Quotient.EqvH O Ps f tps x y) := by
  have held : ∀ {n v}, call O Ps false n f tps [] [x, y] = .Ok v → fcall Gs O Ps n f tps [] [x, y] = .Ok v := by
    intro n v h
    cases Ps with
    | Program fs cs ss is eqs ft =>
      obtain ⟨h1, h2⟩ := hheld _ _ _ _ _ _ rfl
      exact call_heldOn h1 h2 (hh _ _ _ _ _ _ rfl) h
  -- the call of a predicate gives its body, a proposition
  have hprop : ∀ {n v}, call O Ps false n f tps [] [x, y] = .Ok v → ∃ t env, v = .PropV t env := by
    intro n v h
    obtain ⟨tparams, params, params', body, body', hFS, -, -, -, -, hp, -⟩ := hL.low
    obtain ⟨-, bs, -, hbody⟩ := fcall_inv hL.free hFS (held h)
    rw [Inox.FMono.feval_propForm hp] at hbody
    cases hbody
    exact ⟨_, _, rfl⟩
  obtain ⟨n, ⟨b, hb⟩ | ⟨t, env, hc⟩⟩ := htot
  · obtain ⟨_, _, h⟩ := hprop hb; cases h
  obtain ⟨m, b, hr, hans⟩ := hdec n t env hc
  obtain ⟨N, hN⟩ := predCall_truth hO hTW hS hLam hUn hRf hK hM hAp hF hC hG hsrc hInl hL ho hcl
    (.tupleCons hx (.tupleCons hy .tupleNil)) (vs' := [x', y']) (by simp only [VKs]; exact ⟨hvx, hvy, trivial⟩)
    (held hc) hr
  refine ⟨N, b, hN N (Int.le_refl _), ⟨fun hb => .inr ⟨n, t, env, hc, hans.trans hb⟩, ?_⟩⟩
  rintro (⟨n', h'⟩ | ⟨n', t', env', h', ht⟩)
  · cases Inox.Quotient.call_ok_det hO hc h'
  · cases Inox.Quotient.call_ok_det hO hc h'
    exact hans.symm.trans ht

/-! ## The truth of a predicate on two graphs -/

/-- An expression whose value, where it has one, is a Boolean: a comparison, a negation, an
implication, a test of a constructor or a Boolean literal. -/
def leafB : Expr → Bool
  | .Equals _ _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _
  | .Not _ | .Implies _ _ | .IsConstructor _ _ | .BooleanLiteral _ => true
  | _ => false

theorem leafB_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} {e : Expr}
    (hl : leafB e = true) {v : Value} (h : fevalA A G O P n env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e <;> simp only [leafB, Bool.false_eq_true] at hl <;> rw [fevalA] at h <;>
    (repeat' split at h) <;> cases h <;> exact ⟨_, rfl⟩

/-- A proposition that holds or fails on any graph that answers none of the functions of `B` as it does
on any other: quantifiers, negations, implications, equivalences and conditionals of propositions,
over held expressions whose values are Booleans (`leafB`). -/
def heldTP (Q : Id → Bool) (B : List Id) : Expr → Bool
  | .Forall _ b => heldTP Q B b
  | .PropNot a => heldTP Q B a
  | .PropImplies a b | .PropEquals a b => heldTP Q B a && heldTP Q B b
  | .PropIf c a b => heldTP Q B c && heldTP Q B a && heldTP Q B b
  | e => !Inox.FMono.propForm e && leafB e && heldE Q B e

theorem opt_bool_eq {a b : Option Bool} (h1 : a = some true ↔ b = some true)
    (h2 : a = some false ↔ b = some false) : a = b := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {Q : Id → Bool} {B : List Id}

local notation "PP" => Program.Program fs cs ss is eqs ft

/-- A held Boolean expression holds or fails on any two graphs alike. -/
theorem ftruth_graphs_leaf (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    {G G' : Graph} (hG : ∀ f, B.contains f = true → G f = none)
    (hG' : ∀ f, B.contains f = true → G' f = none) (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    {e : Expr} (he : Inox.FMono.propForm e = false ∧ leafB e = true ∧ heldE Q B e = true)
    {fuel : Int} {env : Env} {r : Bool} (h : ftruthA (asmC G O PP) G O PP fuel env e = .Ok r) :
    ftruthA (asmC G' O PP) G' O PP fuel env e = .Ok r := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he.1] at h ⊢
  cases hv : fevalA (asmC G O PP) G O PP fuel env e with
  | Ok v =>
    rw [hv] at h
    obtain ⟨c, rfl⟩ := leafB_bool he.2.1 hv
    rw [held_graph hB hI hG hG' hS he.2.2 hv]
    exact h
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

/-- A held proposition evaluates alike on any two graphs: to itself where it is a proposition, and as
a held expression otherwise (`held_graph_eq`). -/
theorem feval_graphs_heldTP (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    {A A' : Asm} {G G' : Graph} (hG : ∀ f, B.contains f = true → G f = none)
    (hG' : ∀ f, B.contains f = true → G' f = none) (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    {e : Expr} (he : heldTP Q B e = true) {fuel : Int} {env : Env} :
    fevalA A G O PP fuel env e = fevalA A' G' O PP fuel env e := by
  cases hp : Inox.FMono.propForm e
  · have he' : heldE Q B e = true := by
      cases e <;> simp_all [heldTP, Inox.FMono.propForm]
    exact held_graph_eq hB hI hG hG' hS he'
  · rw [Inox.FMono.feval_propForm hp, Inox.FMono.feval_propForm hp]

/-- **A held proposition holds or fails on any two graphs alike**: those that answer none of the
functions of `B`, where `B` holds the functions that its functions call. The quantifiers have the
same truth on both, as their instances do, and these get stuck on both alike, which matters where the
functions are partial. -/
theorem ftruth_graphs (hO : O.Sound) (hB : heldFuns Q fs B = true)
    (hI : CtorsHeld Q B fs cs ss) :
    ∀ e, heldTP Q B e = true → ∀ {G G' : Graph}, (∀ f, B.contains f = true → G f = none) →
      (∀ f, B.contains f = true → G' f = none) → (∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) →
      ∀ fuel env r, ftruthA (asmC G O PP) G O PP fuel env e = .Ok r →
        ftruthA (asmC G' O PP) G' O PP fuel env e = .Ok r
  | e, he, G, G', hG, hG', hS, fuel, env, r, h => by
    have ih : ∀ a, sizeOf a < sizeOf e → heldTP Q B a = true → ∀ {G G' : Graph},
        (∀ f, B.contains f = true → G f = none) → (∀ f, B.contains f = true → G' f = none) →
        (∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) →
        ∀ fuel env r, ftruthA (asmC G O PP) G O PP fuel env a = .Ok r →
          ftruthA (asmC G' O PP) G' O PP fuel env a = .Ok r :=
      fun a _ ha => ftruth_graphs hO hB hI a ha
    cases e
    case Forall ps b =>
      simp only [heldTP] at he
      -- the instances have the same truth on both graphs
      have hinst : ∀ {G G' : Graph}, (∀ f, B.contains f = true → G f = none) →
          (∀ f, B.contains f = true → G' f = none) → (∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) →
          ∀ m env vs r, ftinstanceA (asmC G O PP) G O PP m env ps vs b = .Ok r →
            ftinstanceA (asmC G' O PP) G' O PP m env ps vs b = .Ok r := by
        intro G G' hG hG' hS m env vs r h
        cases env with
        | Env tys vars =>
          simp only [ftinstanceA] at h ⊢
          cases hbs : bind_all (param_ids ps) vs with
          | Ok bs => rw [hbs] at h; exact ih b (by simp) he hG hG' hS _ _ _ h
          | Stuck => rw [hbs] at h; cases h
          | OutOfFuel => rw [hbs] at h; cases h
      have hS' : ∀ s, Q s = true → G'.sel s = none ∧ G.sel s = none := fun s hs => (hS s hs).symm
      have hq : asmC G O PP env ps b = asmC G' O PP env ps b := by
        apply opt_bool_eq
        · have hfin : ∀ m vs, finstanceA (asmC G O PP) G O PP m env ps vs b =
              finstanceA (asmC G' O PP) G' O PP m env ps vs b := by
            intro m vs
            cases env with
            | Env tys vars =>
              simp only [finstanceA]
              cases bind_all (param_ids ps) vs with
              | Ok bs => exact feval_graphs_heldTP hB hI hG hG' hS he
              | Stuck => rfl
              | OutOfFuel => rfl
          rw [Inox.FLocal.asmC_true_iff hO, Inox.FLocal.asmC_true_iff hO]
          simp only [hfin]
          exact forall_congr' fun vs => imp_congr_right fun _ => imp_congr_right fun _ =>
            ⟨fun ⟨m, hm⟩ => ⟨m, hinst hG hG' hS _ _ _ _ hm⟩, fun ⟨m, hm⟩ => ⟨m, hinst hG' hG hS' _ _ _ _ hm⟩⟩
        · rw [Inox.FLocal.asmC_false_iff hO, Inox.FLocal.asmC_false_iff hO]
          exact exists_congr fun vs => and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun ⟨m, hm⟩ => ⟨m, hinst hG hG' hS _ _ _ _ hm⟩, fun ⟨m, hm⟩ => ⟨m, hinst hG' hG hS' _ _ _ _ hm⟩⟩
      rw [ftruthA] at h ⊢
      rw [← hq] ; exact h
    case PropNot a =>
      simp only [heldTP] at he
      rw [ftruthA] at h ⊢
      split at h
      · next c hc => rw [ih a (by simp) he hG hG' hS _ _ _ hc] ; exact h
      all_goals cases h
    case PropImplies a b =>
      simp only [heldTP, Bool.and_eq_true] at he
      rw [ftruthA] at h ⊢
      split at h
      · next c hc =>
        rw [ih a (by simp ; omega) he.1 hG hG' hS _ _ _ hc]
        split at h
        · next hct => simp only [hct, dite_true] ; exact ih b (by simp) he.2 hG hG' hS _ _ _ h
        · next hct => simp only [hct] ; exact h
      all_goals cases h
    case PropEquals a b =>
      simp only [heldTP, Bool.and_eq_true] at he
      rw [ftruthA] at h ⊢
      split at h
      · next c hc =>
        rw [ih a (by simp ; omega) he.1 hG hG' hS _ _ _ hc]
        split at h
        · next d hd => rw [ih b (by simp) he.2 hG hG' hS _ _ _ hd] ; exact h
        all_goals cases h
      all_goals cases h
    case PropIf c a b =>
      simp only [heldTP, Bool.and_eq_true] at he
      rw [ftruthA] at h ⊢
      split at h
      · next d hd =>
        rw [ih c (by simp ; omega) he.1.1 hG hG' hS _ _ _ hd]
        split at h
        · next hdt => simp only [hdt, dite_true] ; exact ih a (by simp ; omega) he.1.2 hG hG' hS _ _ _ h
        · next hdt => simp only [hdt] ; exact ih b (by simp) he.2 hG hG' hS _ _ _ h
      all_goals cases h
    all_goals first
      | (simp only [heldTP, Bool.and_eq_true, Bool.not_eq_true', Inox.FMono.propForm] at he; done)
      | exact ftruth_graphs_leaf hB hI hG hG' hS
          (by simp only [heldTP, Bool.and_eq_true, Bool.not_eq_true'] at he; exact ⟨he.1.1, he.1.2, he.2⟩) h
termination_by e => sizeOf e
end

/-- The semantics decides the proposition of each call of the equivalence `f` on `x` and `y`, with
some fuel: the form of the decidedness that the laws of the equivalences may assume. -/
def PredDecided (O : Oracle) (Ps : Program) (f : Id) (tps : List Ty) (x y : Value) : Prop :=
  ∀ n t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env) →
    ∃ m b, ftruth noGraph O Ps m env t = .Ok b

/-- The decidedness of the semantics holds on a graph that answers none of the held functions, where
the propositions of the calls are held (`heldTP`): the oracle answers them as the semantics decides
them (`ftruth_prop`), and the graph decides them alike (`ftruth_graphs`). -/
theorem predDecidedOn_of {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    (hO : O.Sound) (hTW : O.TypingWF (.Program fs cs ss is eqs ft))
    (hh : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {f : Id} {tps : List Ty} {x y : Value}
    (hT : ∀ n t env, call O (.Program fs cs ss is eqs ft) false n f tps [] [x, y] = .Ok (.PropV t env) →
      Inox.FMono.propForm t = true ∧ heldTP (heldIds fs cs ss) (heldSet fs cs ss) t = true)
    (hd : PredDecided O (.Program fs cs ss is eqs ft) f tps x y) :
    PredDecidedOn Gs O (.Program fs cs ss is eqs ft) f tps x y := by
  intro n t env hc
  obtain ⟨hp, ht⟩ := hT n t env hc
  obtain ⟨m, b, hb⟩ := hd n t env hc
  refine ⟨m, b, ftruth_graphs hO hh heldIds_ctors t ht (fun _ _ => rfl) hG.1
    (fun s hs => ⟨rfl, hG.2 s hs⟩) _ _ _ hb, ?_⟩
  exact (Inox.Truth.ftruth_prop hO hTW hp hb).2.1

/-- **`eqvP_lowered` from the decidedness of the semantics** (`PredDecided`), in a program whose
functions are total and where the body of the equivalence is held (`heldTP`): what `classOk_of` needs
of an equivalence that is a predicate. -/
theorem eqvP_lowered_of [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps) (hUn : UnintLow CT S C Cd Gs G O Ps)
    (hRf : RefsLow CT S C Cd Gs G O Ps P)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g (S.constKey g))
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hheld : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft →
      heldOk fs cs ss = true ∧ HeldOn Gs fs cs ss)
    {f g : Id} {k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hL : PredLowers Gs G Ps P S f g o [k, k])
    (hb : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft → ∀ tparams params body,
      FunIn f tparams params body Ps → heldTP (heldIds fs cs ss) (heldSet fs cs ss) body = true)
    (ho : ∀ θ, o = some θ → θ = tps)
    (hh : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft → (heldSet fs cs ss).contains f = true)
    (hcl : boundTys S.tenv tps = true)
    {x y x' y' : Value} (hx : Has S.kinds Cd k x) (hy : Has S.kinds Cd k y)
    (hvx : VK S.cmap C k x x' CT) (hvy : VK S.cmap C k y y' CT)
    (htot : ∃ n, (∃ b, call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) ∨
      ∃ t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env))
    (hdec : PredDecided O Ps f tps x y) :
    ∃ n β, ptruth G O P n g [] [x', y'] = .Ok β ∧ (β = true ↔ Inox.Quotient.EqvH O Ps f tps x y) := by
  refine eqvP_lowered hO hTW hS hLam hUn hRf hK hM hAp hF hC hG hsrc hInl hheld hL ho hh hcl hx hy hvx hvy
    htot ?_
  cases Ps with
  | Program fs cs ss is eqs ft =>
    obtain ⟨h1, h2⟩ := hheld _ _ _ _ _ _ rfl
    refine predDecidedOn_of hO hTW h1 h2 (fun n t env hc => ?_) hdec
    obtain ⟨tparams, params, params', body, body', hFS, -, -, -, -, hp, -⟩ := hL.low
    obtain ⟨-, bs, -, hbody⟩ := fcall_inv hL.free hFS (call_heldOn h1 h2 (hh _ _ _ _ _ _ rfl) hc)
    rw [Inox.FMono.feval_propForm hp] at hbody
    cases hbody
    exact ⟨hp, hb _ _ _ _ _ _ rfl _ _ _ hFS⟩

/-! ## The predicates that the link lowers -/

/-- The bodies of the function `f` of the input, at the type arguments `o`, and of the function `g` of the
query are propositions, and the second is the lowering of the first as it is, without simplifications, for
parameters of the kinds `ks`. -/
def predFormsB (S : LSig) (fs P : List FunDef) (f : Id) (o : Option (List Ty)) (g : Id) (ks : List LK) : Bool :=
  match lookup_fun fs f, lookup_fun P g with
  | .Ok (.FunDef _ tp ps _ _ b), .Ok (.FunDef _ _ ps' _ _ b') =>
    Inox.FMono.propForm b && Inox.FMono.propForm b' &&
      funBodyCheck (S.scope o tp) (paramsCtx ps ps' ks) b b' .any (paramsFresh ps' ks)
  | _, _ => false

/-- A predicate that the link lowers (`funCheck`), whose body and that of its lowering are propositions,
where the second is the lowering of the first as it is (`predFormsB`), is lowered to a predicate of the
query (`PredLowers`). -/
theorem predLow_of_funCheck {Gs G : Graph} {S : LSig} {R : InputRead} {P : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    {ft : FunctionTypes} {f g : Id} {o : Option (List Ty)} {ks : List LK}
    (h : funCheck S R P f o g ks .any = true)
    (hp : predFormsB S R.funs P f o g ks = true) (hGs : Gs f = none) (hG : G g = none) :
    PredLowers Gs G R.program (.Program P cs ss is eqm ft) S f g o ks := by
  refine ⟨?_, hGs, hG⟩
  unfold funCheck at h
  split at h
  · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, -⟩ := h
    simp only [predFormsB, hb, hb', Bool.and_eq_true] at hp
    exact ⟨tp, ps, ps', b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, hp.1.1, hp.1.2,
      funBodyCheck_sound hp.2 (paramsCtx_fresh _ _ _)⟩
  · cases h

/-- The link that `firstOrderCheck` accepts lowers the bodies of the functions that it lowers
(`funCheck`). -/
theorem funCheck_of_firstOrder [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    {xq : LK → Bool} {M : List (Id × List Ty × Id)} (hchk : firstOrderCheck R r L xq M = true) {f g : Id} {o : Option (List Ty)} {ks : List LK} {k : LK}
    (hf : (L.sig R).funs f o = some (g, ks, k)) :
    funCheck (L.sig R) R (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f o g ks k =
      true := by
  simp only [firstOrderCheck, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlink, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hchk
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hfuns⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := hlink
  obtain ⟨h, hn, hm⟩ := funs_name hf
  obtain ⟨hfn, hθ⟩ := nameAt_spec hn
  have hc := hfuns (h, g) hm
  simp only [hfn, hθ, hf] at hc
  exact hc

end Inox.Joined
