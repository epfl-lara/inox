/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameCalls
import all Inox.FEval
import all Inox.Semantics
import all Inox.Reached.Total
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
# The functions of a query that have values at all values of the same SMT values

`respFns` finds the functions whose bodies only do what `respB` accepts, calls to each other included:
where one of them has a value, it has one at all values of the same SMT values
(`respFns_ok`). They may call functions of which this is known otherwise, such as the typing symbols,
which the graph answers at every value.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox.FMono
open Inox.Joined (plainData plainDatas plainQField)

/-- A function of the query with the body that it has in the program of the link: its signature, the
checks of the refinements of its result (`wrapRefs`), and the body under them, and whether the graph
may answer its calls (`Equation.answered`), with values that the body has. -/
structure FnDef where
  sig : Sig
  refs : List (Id × Expr)
  body : Expr
  answered : Bool := false

/-- The function that the equation `e` defines. -/
def eqDef (e : Equation) : FnDef := ⟨sigOf e, refsOf e, bodyOf e, e.answered⟩

/-- The program `P` gives the function `e` its body, which is of the type of its result, or the graph
answers its calls with values that the body has (`BodyOk`). -/
def DefOk [FunTyping] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : FnDef) : Prop :=
  e.sig ∈ S ∧ BodyOk G O P D e.answered e.sig e.refs e.body ∧ HasTy D S e.sig.params e.body e.sig.ret ∧
    e.sig.prop = false

theorem defOk_eqDef [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {e : Equation}
    (h : EqBody G O P D S e) : DefOk G O P D S (eqDef e) :=
  ⟨h.1, h.2.1, h.2.2.1, h.prop⟩

/-- The calls of a function that the graph may not answer are unfolded. -/
theorem DefOk.hasBodyW [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {e : FnDef}
    (h : DefOk G O P D S e) (ha : e.answered = false) : HasBodyW G P e.sig e.refs e.body := by
  have hb := h.2.1
  rw [ha] at hb
  exact hb.hasBodyW

/-- Whether the calls of the function `e` are unfolded, and its body and the checks of the refinements of
its result have values at all values of the same SMT values, where the functions `Rs` do. -/
def respDef (D : List Data) (S : List Sig) (Rs : List Id) (e : FnDef) : Bool :=
  !e.answered && respB D S Rs e.body e.sig.params && e.refs.all fun (y, p) =>
    !propForm p && S.all (fun s => y != s.name) &&
      decide (infer D S (resultFirst e.sig y) p = some .bool) &&
      respB D S Rs p (resultFirst e.sig y)

/-- Whether the function `f` is one of `Rs0`, or one of `ds` that `respDef` accepts with `Rs`. -/
def respKeep (D : List Data) (S : List Sig) (Rs0 : List Id) (ds : List FnDef) (Rs : List Id)
    (f : Id) : Bool :=
  Rs0.contains f || ds.any fun e => decide (e.sig.name = f) && respDef D S Rs e

/-- The functions of `Rs` without those that `respKeep` refuses, up to `n` times over until it
accepts them all, or those of `Rs0`. -/
def respIter (D : List Data) (S : List Sig) (Rs0 : List Id) (ds : List FnDef) :
    Nat → List Id → List Id
  | 0, _ => Rs0
  | n + 1, Rs =>
    if Rs.all (respKeep D S Rs0 ds Rs) then Rs
    else respIter D S Rs0 ds n (Rs.filter (respKeep D S Rs0 ds Rs))

/-- The functions of `Rs0` and of `ds` that have values at all values of the same SMT values, or none
where no function has a parameter whose type has different values of the same SMT value. -/
def respFns (D : List Data) (S : List Sig) (Rs0 : List Id) (ds : List FnDef) : List Id :=
  if (plainDatas D).all (plainData D (plainDatas D)) &&
      S.all (fun s => s.app || s.params.all fun p => plainQField (plainDatas D) p.2) then []
  else respIter D S Rs0 ds (ds.length + 1) (Rs0 ++ ds.map (·.sig.name))

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] in
/-- A body whose value the checks of its result hold of has this value with the checks. -/
theorem wrapRefs_val (hO : O.Sound) {env : Env} {v : Value} :
    ∀ (ws : List (Id × Expr)) {b : Expr} {n : Int}, feval G O P n env b = .Ok v →
      (∀ q ∈ ws, propForm q.2 = false ∧
        ∃ m, feval G O P m (env_bind env q.1 v) q.2 = .Ok (.BoolV true)) →
      ∃ m, feval G O P m env (wrapRefs ws b) = .Ok v
  | [], _, n, h, _ => ⟨n, h⟩
  | (y, p) :: ws, b, n, h, hq => by
    obtain ⟨hp, m, hm⟩ := hq _ List.mem_cons_self
    refine wrapRefs_val hO ws (n := max n m) ?_ fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    rw [fevalA, ev_mono hO (le_max_left n m) h]
    simp only [refCheck, hp, Bool.false_eq_true, ite_false]
    rw [fevalA]
    simp only [feval_boolA, ev_mono hO (le_max_right n m) hm, dite_true]
    rw [fevalA, lookup_env_bind, ite_eq_left rfl]

/-- Parameters bound to values of the same SMT values have the values of one model. -/
theorem envAt_params (hS : SigOk D S) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P D S n M) {Γ : List (Id × Ty)}
    (hfr : ∀ p ∈ Γ, ∀ s ∈ S, p.1 ≠ s.name) {vs vs' : List Value}
    (h1 : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (h2 : List.Forall₂ (HasV D) vs' (Γ.map Prod.snd))
    (he : vs.map (trV D) = vs'.map (trV D)) {bs bs' : List Binding}
    (hb : bind_all (Γ.map Prod.fst) vs = .Ok bs) (hb' : bind_all (Γ.map Prod.fst) vs' = .Ok bs') :
    ∃ N, model_wf N ∧ (∀ n, CallsOk G O P D S n N) ∧
      EnvAt D Γ N (.Env (bind_types [] [] []) bs) ∧ EnvAt D Γ N (.Env (bind_types [] [] []) bs') := by
  let s : Sig := { name := "", params := Γ, ret := .BooleanType }
  have key : ∀ {us : List Value} {cs : List Binding}, List.Forall₂ (HasV D) us (Γ.map Prod.snd) →
      bind_all (Γ.map Prod.fst) us = .Ok cs → us.map (trV D) = vs.map (trV D) →
      EnvAt D Γ (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (.Env (bind_types [] [] []) cs) := by
    intro us cs hu hc heq
    have hV := (bound_model' (G := G) (O := O) (P := P) hS (s := s) hfr hw hu).2.2 _ hc
    rw [heq] at hV
    refine ⟨hV, fun x T hx v hv => ?_, fun x T hx => ?_, rfl⟩
    · obtain ⟨u, hu, huT⟩ := bind_lookup Γ us cs hc hu x T hx
      rw [lookup_var_det hv hu]
      exact huT
    · obtain ⟨u, hu, -⟩ := bind_lookup Γ us cs hc hu x T hx
      exact ⟨u, hu⟩
  obtain ⟨hw', hc', -⟩ := bound_model' (G := G) (O := O) (P := P) hS (s := s) hfr hw h1
  exact ⟨_, hw', fun n => hc' n (hC n), key h1 hb rfl, key h2 hb' he.symm⟩

/-- Functions that `respKeep` accepts with each other have values at all values of the same SMT values. -/
theorem respOk_of_keep [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Rs0 : List Id} (h0 : RespOk G O P D S Rs0) {ds : List FnDef}
    (hds : ∀ e ∈ ds, DefOk G O P D S e) {Rs : List Id}
    (hK : ∀ f ∈ Rs, respKeep D S Rs0 ds Rs f = true) : RespOk G O P D S Rs := by
  have key : ∀ (k : Nat) (n : Int), n.toNat = k → ∀ s ∈ S, s.name ∈ Rs → RespAt G O P D n s := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro n hn s hs hm vs vs' v a b c hr
    rcases Bool.or_eq_true_iff.mp (hK _ hm) with h | h
    · exact h0 s hs (List.contains_iff_mem.mp h) n vs vs' v a b c hr
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hname, hd⟩ := h
    simp only [respDef, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨⟨hna, hd1⟩, hd2⟩ := hd
    have hbody := (hds e he).hasBodyW hna
    obtain ⟨hes, -, hbty, hprop⟩ := hds e he
    obtain rfl := sig_eq_of_name hS.nodup hs hes hname.symm
    rcases sres_cases hP hs hr with ⟨-, -, hcall⟩ | ⟨ha, f, xs, rfl, hap⟩
    swap
    · cases c' : vs' with
      | nil => subst c'; cases c
      | cons f' xs' =>
        subst c'
        obtain ⟨m, v', hv', -⟩ := ha.2.2.2.2.1 n f xs v f' xs' a b c hap
        exact ⟨m, v', .inr ⟨ha.1, f', xs', rfl, hv'⟩⟩
    by_cases hn0 : n ≤ 0
    · rw [fcall_zero hn0] at hcall
      cases hcall
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := e.sig.params.map Prod.fst) (vs := vs)
      (by simpa using a.length_eq.symm)
    obtain ⟨bs', hbs'⟩ := bind_all_ok (ids := e.sig.params.map Prod.fst) (vs := vs')
      (by simpa using b.length_eq.symm)
    rw [fcall_bodyW hbody hn0, hbs] at hcall
    simp only at hcall
    obtain ⟨N, hwN, hCN, e1, e2⟩ := envAt_params (G := G) (O := O) (P := P) hS hw hC (hS.fresh _ hes)
      a b c hbs hbs'
    have hb := feval_wrapRefs_ok _ hcall
    have hR := ih (n - 1).toNat (by omega) (n - 1) rfl
    obtain ⟨m, v', hv'⟩ := resp_feval hO hty hS hP hR hbty hd1 hwN hCN e1 e2 hb
    obtain ⟨t1, t2⟩ := e1.val hO hty hS hP hwN hCN hbty hb
    obtain ⟨u1, u2⟩ := e2.val hO hty hS hP hwN hCN hbty hv'
    have hrefs : ∀ q ∈ e.refs, propForm q.2 = false ∧
        ∃ m, feval G O P m (env_bind (.Env (bind_types [] [] []) bs') q.1 v') q.2 =
          .Ok (.BoolV true) := by
      rintro ⟨y, p⟩ hq
      have hq' := List.all_eq_true.mp hd2 _ hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
        bne_iff_ne] at hq'
      obtain ⟨⟨⟨hpf, hy⟩, hinf⟩, hrp⟩ := hq'
      have hpT : HasTy D S (resultFirst e.sig y) p .BooleanType := infer_sound hS.data hF S _ p _ hinf
      have hck := feval_wrapRefs_checks hO _ hcall _ hq
      simp only [CheckHolds, hpf, Bool.false_eq_true, ite_false] at hck
      obtain ⟨N', hwN', hCN', g1, g2⟩ := envAt_params (G := G) (O := O) (P := P) hS hw hC
        (Γ := resultFirst e.sig y) (vs := v :: vs) (vs' := v' :: vs') (fun q hq s' hs' => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hy s' hs'
          · exact hS.fresh _ hes q hq s' hs') (.cons t1 a) (.cons u1 b)
        (by simp only [List.map_cons, c, t2.symm.trans u2])
        (bs := .Binding y v :: bs) (by simp [resultFirst, bind_all, hbs])
        (bs' := .Binding y v' :: bs') (by simp [resultFirst, bind_all, hbs'])
      have hp1 := eval_bool_ok hck
      exact ⟨hpf, g1.scal hO hty hS hP hwN' hCN' g2 hpT rfl hp1
        (resp_feval hO hty hS hP hR hpT hrp hwN' hCN' g1 g2 hp1)⟩
    obtain ⟨m', hm'⟩ := wrapRefs_val hO e.refs hv' hrefs
    refine ⟨max m' 0 + 1, v', .inl ⟨hprop, ?_⟩⟩
    rw [fcall_bodyW hbody (by omega), hbs']
    exact ev_mono hO (by omega) hm'
  exact fun s hs hm n => key n.toNat n rfl s hs hm

/-- The functions of `respFns` have values at all values of the same SMT values, where those of `Rs0`
do. -/
theorem respFns_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {Rs0 : List Id} (h0 : RespOk G O P D S Rs0) {ds : List FnDef}
    (hds : ∀ e ∈ ds, DefOk G O P D S e) : RespOk G O P D S (respFns D S Rs0 ds) := by
  have hi : ∀ (n : Nat) (Rs : List Id), RespOk G O P D S (respIter D S Rs0 ds n Rs) := by
    intro n
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
      intro Rs
      rw [respIter]
      split
      · next h => exact respOk_of_keep hO hty hF hS hP hw hC h0 hds (List.all_eq_true.mp h)
      · exact ih _
  unfold respFns
  split
  · exact respOk_nil
  · exact hi _ _

end Sound

end Inox.Rules
