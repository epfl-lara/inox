/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reach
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
# Functions that are answered by their results, and satisfy the equations of their bodies

The theorems about certificates unfold the calls of the functions of the program: a function has a
body, and the graph doesn't answer its calls (`HasBodyW`). They only use the body through its
equation: where a call has a value, so has the body, the same one, with some fuel, and conversely
(`BodyEq`). A graph that answers the calls of a function may satisfy that equation too
(`bodyEq_of_graph`), without the evaluation of the body unfolding any call that it answers.

That is what the functions of a program with quotients need. A read of a representation that isn't
of a value constructed in place gives the chosen member of the class, and a function that is
defined on every member, with results that can't be told apart, may still not terminate when it is
unfolded with these reads. Its results are the answers of a graph that satisfies its equation.

The theorems of `Inox/Bridge/Agreement.lean` and `Inox/Reach.lean` that unfold calls hold of
`BodyEq`: the value of a call is that of the term of the body (`call_eval_eq`), an intended model
satisfies the defining equations where the calls give values (`goodOn_callsV_eq`), and the calls
and the assumptions that the body goes through have values and hold (`called_of_call_eq`,
`assumed_of_call_eq`). A function that the graph answers is typed by `GraphTy` in `ProgTy`.
-/

namespace Inox.Quotient
open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.Bridge

section
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
/-- As many values as names are bound to them. -/
theorem bind_all_length : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    ∃ bs, bind_all xs vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | x :: xs, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_length (xs := xs) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩

/-- The calls of `s` to values of the types of its parameters have the values of `body` with the
checks `ws` of its result, each with some fuel. -/
structure BodyEq (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig)
    (ws : List (Id × Expr)) (body : Expr) : Prop where
  /-- Where a call has a value, the body has it. -/
  unfold : ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∀ n v,
    fcall G O P n s.name [] [] vs = .Ok v → ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      ∃ m, feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs ws body) = .Ok v
  /-- Where the body has a value, a call has it. -/
  fold : ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∀ m v bs,
    bind_all (s.params.map Prod.fst) vs = .Ok bs →
      feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs ws body) = .Ok v →
      ∃ n, fcall G O P n s.name [] [] vs = .Ok v

/-- A function whose calls are unfolded satisfies the equation of its body. -/
theorem bodyEq_of_hasBodyW (hO : O.Sound) {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    (h : HasBodyW G P s ws body) : BodyEq G O P D s ws body where
  unfold vs _ n v hc bs hbs := by
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hc; cases hc
    · rw [fcall_bodyW h hn, hbs] at hc; exact ⟨_, hc⟩
  fold vs _ m v bs hbs hv := by
    refine ⟨max m 0 + 1, ?_⟩
    rw [fcall_bodyW h (by omega), hbs]
    exact (FMono.feval_mono_all hO (by omega : m ≤ max m 0 + 1 - 1) _ _).ok hv

/-- So does one whose calls the graph answers with the values of its body. -/
theorem bodyEq_of_graph {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    {g : List Value → Result Value} (hg : G s.name = some g)
    (h : ∀ vs bs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      bind_all (s.params.map Prod.fst) vs = .Ok bs → (g vs = .Ok v ↔
        ∃ m, feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs ws body) = .Ok v)) :
    BodyEq G O P D s ws body where
  unfold vs hvs n v hc bs hbs := by
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hc; cases hc
    · rw [fcall_graph hg hn] at hc; exact (h vs bs v hvs hbs).1 hc
  fold vs hvs m v bs hbs hv :=
    ⟨1, by rw [fcall_graph hg (by decide)]; exact (h vs bs v hvs hbs).2 ⟨m, hv⟩⟩

/-- The body of a function whose call to values of the types of its parameters has a value, in the
environment of these. -/
theorem BodyEq.run {s : Sig} {ws : List (Id × Expr)} {body : Expr} (h : BodyEq G O P D s ws body)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int}
    {v : Value} (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    ∃ bs m, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      EnvTy D s.params (Env.Env (bind_types [] [] []) bs) ∧
      feval G O P m (Env.Env (bind_types [] [] []) bs) body = .Ok v := by
  obtain ⟨bs, hbs⟩ := bind_all_length (xs := s.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  obtain ⟨m, hm⟩ := h.unfold vs hvs n v hc bs hbs
  refine ⟨bs, m, hbs, fun x T hx w hw => ?_, feval_wrapRefs_ok ws hm⟩
  obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
  rw [lookup_var_det hw hu]; exact huT

/-- `call_eval`, of a function that satisfies the equation of its body. -/
theorem call_eval_eq (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) {ws : List (Id × Expr)} {body : Expr} (hbody : BodyEq G O P D s ws body)
    (hbty : HasTy D S s.params body s.ret) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {vs : List Value} {n : Int} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    HasV D v s.ret ∧
      __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (tr D S s.params body) = trV D v := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, m, hbs, hE, hv⟩ := hbody.run hvs hc
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hE hv
  exact ⟨hvT, hvM _ hwf' (hcallsT m (hcalls m)) (hVgen bs hbs)⟩

/-- `EqFor`, of a function that satisfies the equation of its body. -/
def EqForE (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (s : Sig)
    (e : Equation) : Prop :=
  s.prop = false ∧
  ∃ ws body, BodyEq G O P D s ws body ∧ HasTy D S s.params body s.ret ∧ e.params = ptys D s.params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty) ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params body)

theorem EqForE.of_eqFor (hO : O.Sound) {s : Sig} {e : Equation} (h : EqFor G P D S s e) :
    EqForE G O P D S s e :=
  let ⟨hp, ws, body, hb, h⟩ := h
  ⟨hp, ws, body, bodyEq_of_hasBodyW hO hb, h⟩

/-- The arguments of a defining equation that `okCallV` accepts, for `EqForE`. -/
def okCallE (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqForE G O P D S s e → ∃ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧
    ws = vs.map (trV D) ∧ ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- `goodOn_callsV`, of functions that satisfy the equations of their bodies. -/
theorem goodOn_callsV_eq (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqForE G O P D S s e)
    {M : SmtModel} (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) :
    GoodOn (okCallE G O P D S) eqs M := by
  intro e he ws hws
  obtain ⟨s, hs, hfor⟩ := hE e he
  obtain ⟨hp, wsb, body, hbody, hbty, hpe, hterm⟩ := hfor
  rw [hterm, eval_eq_term]
  refine ⟨eval_eq_bool _ _, fun hok => ?_⟩
  rw [hpe] at hws ⊢
  obtain ⟨vs, hvs, rfl, n, v, hc⟩ := hok s hs ⟨hp, wsb, body, hbody, hbty, hpe, hterm⟩
  obtain ⟨-, hcallsT, -⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hnd : ((ptys D s.params).map Prod.fst).Nodup := by
    have : (ptys D s.params).map Prod.fst = (s.params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact (hS.pnodup s hs).map (fun _ _ h => nm_inj h)
  have hlen : (vs.map (trV D)).length = (ptys D s.params).length := by
    simpa [ptys] using hvs.length_eq
  have hl := eval_consts M (ptys D s.params) (vs.map (trV D)) [] hnd hlen (by simp)
  rw [List.nil_append] at hl
  rw [eval_spine _ _ _ rfl, hl, (hcallsT n (hcalls0 n)).1 s hs hp [] vs v hvs hc]
  obtain ⟨hvT, hvM⟩ := call_eval_eq hO hty hS hP hs hbody hbty hw hcalls0 hvs hc
  rw [hvM]
  exact eval_eq_self hS.data hvT

/-- `called_of_call`, of a function that satisfies the equation of its body. -/
theorem called_of_call_eq (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    (hbody : BodyEq G O P D s ws body) (hbty : HasTy D S s.params body s.ret)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {v : Value}
    (hcall : fcall G O P n s.name [] [] vs = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M)
    (hV : ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      VarsOk D s.params (Env.Env (bind_types [] [] []) bs) M)
    {N : SmtModel} {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S s.params w N M)
    {K : List (SmtTerm × Bool)} (hK : KSound N K) {c : SmtTerm}
    (hr : reachesW w K c true (tr D S s.params body) = true) : CalledW G O P D S N w c := by
  obtain ⟨bs, m, hbs, hE, hv⟩ := hbody.run hvs hcall
  exact called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP m) hbty _ _ hE hv M hw
    (hc m) (hV bs hbs) N w hN hT K hK c hr

/-- `assumed_of_call`, of a function that satisfies the equation of its body. -/
theorem assumed_of_call_eq (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    (hbody : BodyEq G O P D s ws body) (hbty : HasTy D S s.params body s.ret)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {n : Int} {v : Value}
    (hcall : fcall G O P n s.name [] [] vs = .Ok v) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M)
    (hV : ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
      VarsOk D s.params (Env.Env (bind_types [] [] []) bs) M)
    {N : SmtModel} {w : SmtTerm → SmtTerm} (hN : model_wf N) (hT : Through D S s.params w N M)
    {K : List (SmtTerm × Bool)} (hK : KSound N K) {φ : SmtTerm}
    (hr : assumesW D S s.params w K φ body = true) :
    ∃ bs m, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      AHolds G O P D S m s.params (Env.Env (bind_types [] [] []) bs) w N φ := by
  obtain ⟨bs, m, hbs, hE, hv⟩ := hbody.run hvs hcall
  exact ⟨bs, m, hbs, holds_of_assumesW hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hE
    hv M hw (hc m) (hV bs hbs) N w hN hT K hK φ hr⟩

end

end Inox.Quotient
