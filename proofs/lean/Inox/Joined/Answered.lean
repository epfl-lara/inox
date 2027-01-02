/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotBuilt
public import Inox.Lowered.Answered
public import Std.Data.String.ToNat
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
# Answering the calls of a link by their results in the input

The calls of the functions of the input that a link lowers are lowered on its graph
(`LinkLowers.calls`), for any number of arguments and at the type arguments of any environment, so the
graph may answer some of the functions by the results that they have in the input
(`Inox.Lowered.ansGraph`), and the link lowers the input on that graph too (`LinkLowers.answered`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Codes} {Cd : Vals} {CT : DCodes} {A : Id → Bool}

/-- The variables `xs` of the kinds `ks`, lowered to the variables `ys`. -/
def argsCtx (xs ys : List Id) (ks : List LK) : Id → Option (Expr × LK) :=
  fun x => ((xs.zip (ys.zip ks)).lookup x).map fun p => (.Variable p.1, p.2)

/-- The variables of `argsCtx` have their values, lowered in the query. -/
theorem envOk_args {G : Graph} {O : Oracle} {Q : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes} {xs ys : List Id} {ks : List LK} {vs vs' : List Value}
    {tys : List TypeBinding} (hn : ys.Nodup)
    (h1 : xs.length = ks.length) (h2 : ys.length = ks.length) (hv : Has T Cd (.tuple ks) (.TupleV vs))
    (hvs : VKs K C ks vs vs' CT) {bs : List Binding} (hb : bind_all xs vs = .Ok bs) :
    ∃ bs', bind_all ys vs' = .Ok bs' ∧
      EnvOk G O Q K C T Cd 0 (argsCtx xs ys ks) (.Env tys bs) (.Env [] bs') CT := by
  obtain ⟨bs', hb', h⟩ := bind_lowered hn h1 h2 hv hvs hb
  refine ⟨bs', hb', fun x e k hx => ?_⟩
  simp only [argsCtx, Option.map_eq_some_iff] at hx
  obtain ⟨⟨y, k'⟩, hk, he⟩ := hx
  cases he
  obtain ⟨v, v', h1, h2, h3, h4⟩ := h x y _ hk
  exact ⟨v, h1, h4, v', h3, fun _ _ => by rw [fevalA]; exact h2⟩

theorem lookup_zip3 {xs : List Id} : ∀ {ks : List LK} {x : Id} {k : LK},
    (xs.zip ks).lookup x = some k → (xs.zip (xs.zip ks)).lookup x = some (x, k) := by
  induction xs with
  | nil => intro ks x k h; simp at h
  | cons y ys ih =>
    intro ks x k h
    cases ks with
    | nil => simp at h
    | cons k1 ks =>
      simp only [List.zip_cons_cons, List.lookup_cons] at h ⊢
      split at h
      · next e => rw [eq_of_beq e]; cases h; simp
      · next e => exact ih h

/-- Variables that are lowered to themselves. -/
theorem lowers_args {S : LSig} {xs : List Id} {ks : List LK} (hn : xs.Nodup)
    (hl : xs.length = ks.length) :
    Lowers S (argsCtx xs xs ks) (.Tuple (xs.map .Variable)) (.Tuple (xs.map .Variable)) (.tuple ks) := by
  have key : ∀ (ys : List Id) (js : List LK), ys.length = js.length →
      (∀ x k, (x, k) ∈ ys.zip js → (xs.zip ks).lookup x = some k) →
      Lowers S (argsCtx xs xs ks) (.Tuple (ys.map .Variable)) (.Tuple (ys.map .Variable)) (.tuple js) := by
    intro ys
    induction ys with
    | nil => intro js h _; cases js with | nil => exact .tupleNil | cons => simp at h
    | cons y ys ih =>
      intro js h hm
      cases js with
      | nil => simp at h
      | cons j js =>
        exact .tupleCons (.var (by simp only [argsCtx, lookup_zip3 (hm y j (.head _)), Option.map_some]))
          (ih js (by simpa using h) fun x k hx => hm x k (.tail _ hx))
  refine key xs ks hl fun x k hx => ?_
  clear key
  induction xs generalizing ks with
  | nil => simp at hx
  | cons y ys ih =>
    cases ks with
    | nil => simp at hx
    | cons k1 ks =>
      obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
      rw [List.zip_cons_cons, List.lookup_cons]
      rcases List.mem_cons.mp hx with e | hz
      · cases e; simp
      · have : (x == y) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro rfl
          exact hy (List.of_mem_zip hz).1
        simp only [this]
        exact ih hn (by simpa using hl) hz

omit [G.Unfolds] in
/-- Values that variables are bound to. -/
theorem feval_vars {X : Asm} {n : Int} {Q : Program} {tys : List TypeBinding} : ∀ {xs : List Id} {vs : List Value}
    {bs : List Binding}, xs.Nodup → bind_all xs vs = .Ok bs →
      feval_listA X G O Q n (.Env tys bs) (xs.map .Variable) = .Ok vs := by
  have key : ∀ (ys : List Id) (ws : List Value) (bs : List Binding),
      List.Forall₂ (fun y w => lookup_var bs y = .Ok w) ys ws →
        feval_listA X G O Q n (.Env tys bs) (ys.map .Variable) = .Ok ws := by
    intro ys ws bs h
    induction h with
    | nil => rw [List.map_nil, feval_listA]
    | cons h _ ih => simp only [List.map_cons, feval_listA, fevalA, env_vars, h, ih]
  intro xs vs bs hn hb
  refine key xs vs bs ?_
  induction xs generalizing vs bs with
  | nil => cases vs with | nil => exact .nil | cons => simp [bind_all] at hb
  | cons x xs ih =>
    cases vs with
    | nil => simp [bind_all] at hb
    | cons v vs =>
      rw [bind_all] at hb
      split at hb <;> cases hb
      next bs1 h1 =>
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      refine .cons (by simp [lookup_var]) (Inox.Bridge.forall₂_imp_mem (ih hn h1) fun y hy w h => ?_)
      rw [lookup_var, dite_eq_right (fun e : y = x => hx (e ▸ hy))]
      exact h

/-- The calls of the functions that a link without lambdas lowers are lowered on its graph. -/
theorem LinkLowers.calls [ByResults] [S.Selects Gs] [G.Reads] (H : LinkLowers Gs G O Ps P S C Cd CT) (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT) :
    CallsLowered Gs G O Ps P S C Cd CT A := by
  intro f o g ks k hf _ Θ tps tenv vs vs' hT hθ hv hvs n
  have hS := H.first
  -- the arguments as variables
  let xs : List Id := (List.range ks.length).map fun i => "a" ++ toString i
  have hn : xs.Nodup := by
    refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    exact Nat.repr_injective (by simpa using h)
  have hl : xs.length = ks.length := by simp [xs]
  have hlv : xs.length = vs.length := by rw [hl]; exact (Inox.Lowered.vks_length hvs).2
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok hlv
  obtain ⟨bs', hbs', hE⟩ := envOk_args (G := G) (O := O) (Q := P) (tys := tenv) hn hl hl hv hvs hbs
  have hL : Lowers (S.at Θ) (argsCtx xs xs ks) (.FunctionInvocation f tps (xs.map .Variable))
      (.FunctionInvocation g [] (xs.map .Variable)) k := .call hf hθ (lowers_args hn hl)
  have hT' : TyOk O Θ (.Env tenv bs) := tyOk_types hT rfl
  have e1 : feval Gs O Ps n (.Env tenv bs) (.FunctionInvocation f tps (xs.map .Variable)) =
      fcall Gs O Ps n f tps tenv vs := by
    simp only [fevalA, feval_vars hn hbs, env_types]
  have e2 : ∀ m, feval G O P m (.Env [] bs') (.FunctionInvocation g [] (xs.map .Variable)) =
      fcall G O P m g [] [] vs' := fun m => by
    simp only [fevalA, feval_vars hn hbs', env_types]
  refine ⟨fun v hc => ?_, fun hp hsp hc => ?_⟩
  · obtain ⟨h0, v', m, h1, h2⟩ := H.expr hO hTW hsrc hAp hL hE hT' (e1.trans hc)
    exact ⟨h0, v', m, h1, (e2 m).symm.trans (h2 m (Int.le_refl _))⟩
  · obtain ⟨m, hm⟩ := lowers_stuckC hO hTW H.funs H.ctors H.none hsrc
      hAp.ok
      (H.unint.uns hS)
      H.unint.unsT
      (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
      ⟨H.lam,
        fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun g t h => (by rw [hS.apptyp] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h), hS.pred⟩
      H.inl
      ((H.refs hO hTW hsrc hAp).refsOk hS)
      ⟨H.merges, H.constOk,
        fun g _ h => (by rw [hS.fps] at h; cases h)⟩
      (H.refs hO hTW hsrc hAp).2
      (H.unint.partialOk hS hAp) hp hsp hS.noLoose hL hE hT' (e1.trans hc)
    exact ⟨m, (e2 m).symm.trans hm⟩

/-- **What a call of a function of the input is lowered to satisfies the equation of the function of the
query**: the body of this has a value on what the arguments are lowered to, which that of the call is
lowered to, whether the graph answers the calls of the function or not. -/
theorem LinkLowers.body [ByResults] [S.Selects Gs] [G.Reads] (H : LinkLowers Gs G O Ps P S C Cd CT) (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT) {f g : Id}
    {o : Option (List Ty)} {ks : List LK} {k : LK} (hf : S.funs f o = some (g, ks, k))
    (hn : Gs f = Option.none) {Θ : List (Id × Ty)} {tps : List Ty} {tenv : List TypeBinding}
    {vs vs' : List Value} (hT : TyOk O Θ (.Env tenv [])) (hθ : ∀ θ, o = some θ → TysAt Θ tps θ)
    (hv : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hvs : VKs S.cmap C ks vs vs' CT) {n : Int}
    {v : Value} (hc : fcall Gs O Ps n f tps tenv vs = .Ok v) :
    ∃ params' body' bs', Inox.Encoded.FunIn g [] params' body' P ∧ bind_all params' vs' = .Ok bs' ∧
      Has S.kinds Cd k v ∧ ∃ v' m, VK S.cmap C k v v' CT ∧
        ∀ m', m ≤ m' → feval G O P m' (.Env [] bs') body' = .Ok v' := by
  obtain ⟨tparams, params, params', body, body1, body', hFS, hFP, hnd, hl1, hl2, hTo, hlow⟩ :=
    H.funs f o g ks k hf hn
  obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv hn hFS hc
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hv hvs hbs
  have hTyf := tyOk_scope (tparams := tparams) (bs := bs) (S := S.at Θ) (env := .Env tenv []) hO hT hθ
  obtain ⟨v1, hv1, hsame⟩ := (hTo _ (Inox.FMono.Lv.asmC hO) Inox.FLocal.asmC_local H.ctors.kindsIn Cd H.first.pred
    (bind_types tparams tps tenv) vs bs hv hbs hTyf (n - 1)).1 v hbody
  obtain ⟨hk, v', m, rv, hm⟩ := H.expr hO hTW hsrc hAp hlow (env' := .Env [] bs') (envOk_params hl 0)
    hTyf hv1
  obtain ⟨hk, rv⟩ := sameV_back hsame hk rv
  exact ⟨params', body', bs', hFP, hbs', hk, v', m, rv, hm⟩

/-- A link that lowers the input on a graph that answers none of the functions `A` lowers it on the graph
that answers these by their results in the input. -/
theorem LinkLowers.answered [ByResults] [S.Selects Gs] [G.Reads] (H : LinkLowers Gs G O Ps P S C Cd CT) (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = Option.none → G g = Option.none)
    (hA : ∀ g, A g = true → G g = Option.none)
    (hM : ∀ g kk, S.merges g kk = true → MergeOk (ansGraph Gs G O Ps P S C Cd CT A) O P g kk) :
    LinkLowers Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT :=
  { H with
    none := ansGraph_calls hO (H.calls hO hTW hsrc hAp) hG
    lam := fun Θ c e k hl env hTy ws hws n v hv =>
      let ⟨h1, v', h2, gc, h3, h4⟩ := H.lam Θ c e k hl env hTy ws hws n v hv
      ⟨h1, v', h2, gc, ansGraph_some hA h3, h4⟩
    unint := fun f θ c g hu hc =>
      let ⟨w, j, B, gc, h1, h2, h3, h4, h5⟩ := H.unint f θ c g hu hc
      ⟨w, j, B, gc, h1, h2, h3, ansGraph_some hA h4, h5⟩
    consts := fun g h =>
      let ⟨K, V, hK, h'⟩ := H.consts g h
      ⟨K, V, hK, ansGraph_some hA h'⟩
    fails := fun f g h =>
      let ⟨gg, ff, h1, h2, h3⟩ := H.fails f g h
      ⟨gg, ff, ansGraph_some hA h1, ansGraph_some hA h2, h3⟩
    merges := hM }

omit [G.Unfolds] [S.Applies Gs] in
/-- The graph that answers `A` answers the dispatchers as `G` does. -/
theorem AppsOk.answered (h : AppsOk Gs G O Ps S C Cd CT) (hA : ∀ g, A g = true → G g = none) :
    AppsOk Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps S C Cd CT where
  ok g ks k hg w hw j B hj hB vs vs' hv hvs n r hr :=
    let ⟨h1, r', h2, gg, h3, h4⟩ := h.ok g ks k hg w hw j B hj hB vs vs' hv hvs n r hr
    ⟨h1, r', h2, gg, ansGraph_some hA h3, h4⟩
  stuck g ks k hg w hw j B hj hB vs vs' hv hvs n hr :=
    let ⟨gg, h3, h4⟩ := h.stuck g ks k hg w hw j B hj hB vs vs' hv hvs n hr
    ⟨gg, ansGraph_some hA h3, h4⟩
  sem g ks k hg w hw j B hj hB vs vs' hv hvs n r hr :=
    let ⟨h1, r', h2, gg, h3, h4⟩ := h.sem g ks k hg w hw j B hj hB vs vs' hv hvs n r hr
    ⟨h1, r', h2, gg, ansGraph_some hA h3, h4⟩

omit [G.Unfolds] [S.Applies Gs] in
/-- What the link needs of the graphs holds of the one that answers `A`. -/
theorem InputOn.answered [ByResults] {cd : Ty → Value → Int} (h : InputOn Gs G O Ps P S C Cd CT cd)
    (hA : ∀ g, A g = true → G g = none)
    (hc : S.invSep = true → InvSound Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT)
    (hq : QTysOk (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT)
    (hl : ∀ f, S.lemmas f = none) (hip : ∀ c, S.invPred c = none) :
    InputOn Gs (ansGraph Gs G O Ps P S C Cd CT A) O Ps P S C Cd CT cd :=
  { h with src := source_ansGraph hA h.src hl hc hq hip }

omit [G.Unfolds] [S.Applies Gs] in
/-- The graph answers the functions of `A` by values of their types, the same SMT values for arguments
with the same SMT values, as the calls of these functions on `G` do. -/
theorem graphTy_answered [G.Reads] [FunTyping] {D : List Data} {U : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping)
    (hS : SigOk D U) (hP : ProgTy G O D U P) {s : Sig} (hs : s ∈ U) (hA : A s.name = true)
    (hprop : s.prop = false) :
    GraphTy (ansGraph Gs G O Ps P S C Cd CT A) D s := by
  obtain ⟨gg, hgg, h⟩ := ansGraph_ok (Gs := Gs) (G := G) (O := O) (Ps := Ps) (P := P) (S := S)
    (C := C) (Cd := Cd) (CT := CT) hA
  obtain ⟨cd⟩ := Inox.Model.Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  refine ⟨gg, hgg, fun vs v hvs hv => ?_⟩
  obtain ⟨-, m, hm⟩ := h vs v hv
  refine ⟨(call_ty' hO hty hS hP m).1 s hs hprop [] vs v hvs hm, fun vs' v' hvs' he hv' => ?_⟩
  obtain ⟨-, m', hm'⟩ := h vs' v' hv'
  have h1 := (Inox.FMono.fcall_mono_all hO (Int.le_max_left m m') _ _ _ _).ok hm
  have h2 := (Inox.FMono.fcall_mono_all hO (Int.le_max_right m m') _ _ _ _).ok hm'
  exact call_congr hO hty hS hP cd hM0 hM0 rfl _ _ rfl s hs vs vs' v v' hvs hvs' he
    (.inl ⟨hprop, h1⟩) (.inl ⟨hprop, h2⟩)

omit [G.Unfolds] [S.Applies Gs] in
/-- The answers of the graph don't get stuck at the calls of a function that is marked so. -/
theorem answersNS_answered [G.Reads] [FunTyping] {D : List Data} {U : List Sig} (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) (hS : SigOk D U) (hP : ProgTy G O D U P) {s : Sig} (hs : s ∈ U)
    (hA : A s.name = true) (hsafe : s.safe = true) :
    AnswersNS (ansGraph Gs G O Ps P S C Cd CT A) D s := by
  refine ⟨_, by simp only [ansGraph, hA, ite_true]; rfl, fun vs hvs h => ?_⟩
  split at h
  · cases h
  · split at h
    · next hst =>
      obtain ⟨m, hm⟩ := hst
      exact (call_ty' hO hty hS hP m).2.2.2 s hs hsafe [] vs hvs hm
    · cases h

end Inox.Joined
