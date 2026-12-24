/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LocalTyping
public import Inox.SameUpTo
public import Inox.TypingClass
public import Inox.FLocal
public import Inox.Joined.Never
public import Inox.Steps.Quant
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Nested quantifiers

A quantifier over `ps` of a quantifier over `qs` of `b` that holds is one over `ps ++ qs` of `b`
that holds (`forall_flatten`), whatever the types of the parameters are, those of `qs` that read the
values of `ps` among them, where the names of the parameters are distinct. A quantifier always has a
truth value or none, but never gets stuck, so no instance of the outer one is skipped. The same goes
for quantifiers over conjunctions and implications of propositions, whose quantifiers move to the
front (`forall_implies_pull`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Local
open Inox.Steps.Quant (append_env_append param_ids_append bind_all_append lookup_append_comm
  pht_false_left openVals_iff)
open Inox.Simplified (bind_of_length param_ids_length)

section
variable {G : Graph} {O : Oracle} {P PW : Program}

/-- The typing of values of parameters is determined `false` where that of the last ones is, where
the first ones have their values. -/
theorem pht_false_right (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {bs V : List Binding}, (param_ids ps).Nodup →
      bind_all (param_ids ps) us = .Ok bs →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys (append_env bs V)) ws qs) false →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs)) false
  | [], [], bs, V, _, hb, h => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h
  | [], _ :: _, _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, u :: us, bs, V, hn, hb, h => by
    simp only [param_ids, List.nodup_cons] at hn
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      refine hTW.params_cons_false_tail (x := x) (t := T) (v := u)
        (pht_false_right hTW (V := .Binding x u :: V) hn.2 hb' (h.inv hTW.rhs_sq ?_))
      refine sq_pht_agree fun z _ => ?_
      refine lookup_append_comm V [.Binding x u] bs' (fun y hy => ?_) z
      rw [Inox.Scoped.bind_all_keys hb']
      simp only [Inox.Scoped.bkeys, List.mem_singleton] at hy
      rw [hy]
      exact hn.1
    all_goals cases hb

/-- A quantifier of a quantifier that holds is one over the parameters of both that holds. -/
theorem forall_flatten (hO : O.Sound) (hTW : O.TypingWF PW) {ps qs : List Param} {b : Expr}
    (hn : (param_ids (ps ++ qs)).Nodup) {f : Int} {env : Env}
    (h : ftruth G O P f env (.Forall ps (.Forall qs b)) = .Ok true) :
    ftruth G O P f env (.Forall (ps ++ qs) b) = .Ok true := by
  obtain ⟨tys, vars⟩ := env
  rw [param_ids_append, List.nodup_append] at hn
  obtain ⟨hnp, -, hd⟩ := hn
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff hO).1 h
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
  have hl := hTW.length_of_open hvs
  rw [openVals_iff hTW] at hvs
  rw [List.length_append] at hl
  obtain ⟨us, ws, rfl, hlu⟩ : ∃ us ws, vs = us ++ ws ∧ us.length = ps.length :=
    ⟨vs.take ps.length, vs.drop ps.length, (List.take_append_drop _ _).symm, by
      rw [List.length_take]; omega⟩
  have hlw : ws.length = qs.length := by rw [List.length_append] at hl; omega
  obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) us (by rw [param_ids_length]; exact hlu)
  obtain ⟨cs, hcs⟩ := bind_of_length (param_ids qs) ws (by rw [param_ids_length]; exact hlw)
  have hb : bind_all (param_ids (ps ++ qs)) (us ++ ws) = .Ok (bs ++ cs) := by
    rw [param_ids_append]; exact bind_all_append hbs hcs
  have hag : ∀ y, lookup_var (append_env bs (append_env cs vars)) y =
      lookup_var (append_env cs (append_env bs vars)) y :=
    lookup_append_comm vars bs cs fun y hy hy' => by
      rw [Inox.Scoped.bind_all_keys hbs] at hy
      rw [Inox.Scoped.bind_all_keys hcs] at hy'
      exact hd y hy y hy' rfl
  obtain ⟨m, hm⟩ := ht us ((openVals_iff hTW).2 fun hf => hvs (pht_false_left hO hTW hlu hf))
    fun _ _ ⟨m, hm⟩ => by
      simp only [finstanceA, hbs] at hm
      rw [Inox.FMono.feval_forall] at hm
      cases hm
  simp only [ftinstanceA, hbs] at hm
  rw [Inox.FMono.ftruth_forall] at hm
  obtain ⟨m', hm'⟩ := (Inox.FLocal.asmC_true_iff hO).1 hm ws
    ((openVals_iff hTW).2 fun hf => hvs (pht_false_right hTW hnp hbs hf))
    fun hp _ ⟨m, hm⟩ => hns hp ⟨_, hb⟩ ⟨m, by
      simp only [finstanceA, hcs] at hm
      simp only [finstanceA, hb]
      rw [append_env_append, ← hm]
      exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 b (Nat.lt_succ_self _) m tys _ _
        (fun y _ => hag y)⟩
  refine ⟨m', ?_⟩
  simp only [ftinstanceA, hcs] at hm'
  simp only [ftinstanceA, hb]
  rw [append_env_append, ← hm']
  exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 b (Nat.lt_succ_self _) m' tys _ _
    (fun y _ => hag y)

/-- A quantifier of a conjunction of propositions that holds is one of each of them that holds: a
proposition doesn't get stuck, so no instance is skipped. -/
theorem forall_propAnd_mem (hO : O.Sound) {ps : List Param} {bs : List Expr} {b : Expr}
    (hb : b ∈ bs) {f : Int} {env : Env}
    (h : ftruth G O P f env (.Forall ps (.PropAnd bs)) = .Ok true) :
    ftruth G O P f env (.Forall ps b) = .Ok true := by
  obtain ⟨tys, vars⟩ := env
  rw [Inox.FMono.ftruth_forall] at h ⊢
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs _ => ?_
  obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).1 h vs hvs fun _ _ ⟨m, hm⟩ => by
    simp only [finstanceA] at hm
    split at hm <;> simp_all [fevalA]
  refine ⟨m, ?_⟩
  simp only [ftinstanceA] at hm ⊢
  split at hm
  · next hbs =>
    rw [ftruthA] at hm
    exact ftruth_allA_parts hm b hb
  · cases hm
  · cases hm

/-- `e` evaluates to Booleans only. -/
def BoolE (G : Graph) (O : Oracle) (P : Program) (e : Expr) : Prop :=
  ∀ (k : Int) (env : Env) (v : Value), feval G O P k env e = .Ok v → ∃ c, v = .BoolV c

/-- Where the proposition `p` has a truth value, the expression `p'` evaluates to it. -/
def TruthAs (G : Graph) (O : Oracle) (P : Program) (p p' : Expr) : Prop :=
  ∀ (k : Int) (env : Env) (c : Bool), ftruth G O P k env p = .Ok c → feval G O P k env p' = .Ok (.BoolV c)

theorem truthAs_self {p : Expr} (h : BoolE G O P p) : TruthAs G O P p p :=
  fun k env _ hc => Inox.FMono.ftruth_bool hc (h k env)

theorem truthAs_and {ps : List Expr} (h : ∀ p ∈ ps, BoolE G O P p) :
    TruthAs G O P (.PropAnd ps) (.And ps) := by
  intro k env c hc
  rw [ftruthA] at hc
  rw [fevalA]
  induction ps with
  | nil => rw [ftruth_allA] at hc; cases hc; rw [feval_andA]
  | cons p ps ih =>
    rw [ftruth_allA] at hc
    rw [feval_andA]
    split at hc
    · next d hd =>
      rw [feval_boolA.eq_def, Inox.FMono.ftruth_bool hd (h p List.mem_cons_self k env)]
      cases d
      · simpa using hc
      · simpa using ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) (by simpa using hc)
    · cases hc
    · cases hc

/-- A quantifier over a proposition holds where the proposition holds at values of the parameters
that their typing doesn't rule out: none of its instances gets stuck. -/
theorem forall_prop_iff (hO : O.Sound) {ps : List Param} {b : Expr}
    (hb : ∀ k env, feval G O P k env b ≠ .Stuck) {env : Env} {f : Int} :
    ftruth G O P f env (.Forall ps b) = .Ok true ↔
      ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        ∃ m, ftinstance G O P m env ps vs b = .Ok true := by
  rw [Inox.FMono.ftruth_forall]
  constructor
  · intro h
    exact fun vs hvs => (Inox.FLocal.asmC_true_iff hO).1 h vs hvs fun _ ⟨bs, hbs⟩ ⟨m, hm⟩ => by
      obtain ⟨tys, vars⟩ := env
      simp only [finstanceA, hbs] at hm
      exact hb _ _ hm
  · intro h
    exact (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs _ => h vs hvs

theorem propImplies_ns {p b : Expr} : ∀ (k : Int) env, feval G O P k env (.PropImplies p b) ≠ .Stuck :=
  fun _ _ h => by rw [fevalA] at h; cases h

theorem propAnd_ns {bs : List Expr} : ∀ (k : Int) env, feval G O P k env (.PropAnd bs) ≠ .Stuck :=
  fun _ _ h => by rw [fevalA] at h; cases h

/-- What holds of the instances of a quantifier over a proposition is a quantifier that holds. -/
theorem forall_prop_mono (hO : O.Sound) {ps : List Param} {b b' : Expr}
    (hb : ∀ k env, feval G O P k env b ≠ .Stuck)
    (hbb : ∀ k env, ftruth G O P k env b = .Ok true → ftruth G O P k env b' = .Ok true)
    {f : Int} {env : Env} (h : ftruth G O P f env (.Forall ps b) = .Ok true) :
    ftruth G O P f env (.Forall ps b') = .Ok true := by
  have h := (forall_prop_iff hO hb).1 h
  rw [Inox.FMono.ftruth_forall]
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs _ => ?_
  obtain ⟨m, hm⟩ := h vs hvs
  obtain ⟨tys, vars⟩ := env
  refine ⟨m, ?_⟩
  simp only [ftinstanceA] at hm ⊢
  split at hm
  · exact hbb _ _ hm
  · cases hm
  · cases hm

/-- A quantifier over `ps` of an implication whose conclusion is a quantifier over `qs`, which the
premise doesn't read, is one over both of the implication, in terms of Booleans. -/
theorem forall_implies_pull (hO : O.Sound) (hTW : O.TypingWF PW) {ps qs : List Param}
    {p p' b : Expr} (hn : (param_ids (ps ++ qs)).Nodup)
    (hq : ∀ y ∈ param_ids qs, occurs_free y p' = false)
    (hp : TruthAs G O P p p') (hbb : BoolE G O P b) {f : Int} {env : Env}
    (h : ftruth G O P f env (.Forall ps (.PropImplies p (.Forall qs b))) = .Ok true) :
    ftruth G O P f env (.Forall (ps ++ qs) (.Implies p' b)) = .Ok true := by
  obtain ⟨tys, vars⟩ := env
  have h := (forall_prop_iff hO propImplies_ns).1 h
  rw [Inox.FMono.ftruth_forall]
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
  have hl := hTW.length_of_open hvs
  have hvs' := (openVals_iff hTW).1 hvs
  rw [List.length_append] at hl
  obtain ⟨us, ws, rfl, hlu⟩ : ∃ us ws, vs = us ++ ws ∧ us.length = ps.length :=
    ⟨vs.take ps.length, vs.drop ps.length, (List.take_append_drop _ _).symm, by
      rw [List.length_take]; omega⟩
  have hlw : ws.length = qs.length := by rw [List.length_append] at hl; omega
  obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) us (by rw [param_ids_length]; exact hlu)
  obtain ⟨cs, hcs⟩ := bind_of_length (param_ids qs) ws (by rw [param_ids_length]; exact hlw)
  have hb : bind_all (param_ids (ps ++ qs)) (us ++ ws) = .Ok (bs ++ cs) := by
    rw [param_ids_append]; exact bind_all_append hbs hcs
  rw [param_ids_append, List.nodup_append] at hn
  obtain ⟨hnp, -, hd⟩ := hn
  have hag : ∀ y, lookup_var (append_env bs (append_env cs vars)) y =
      lookup_var (append_env cs (append_env bs vars)) y :=
    lookup_append_comm vars bs cs fun y hy hy' => by
      rw [Inox.Scoped.bind_all_keys hbs] at hy
      rw [Inox.Scoped.bind_all_keys hcs] at hy'
      exact hd y hy y hy' rfl
  -- the premise has at the values of all parameters its value at those of `ps`
  have hagp : ∀ y, occurs_free y p' = true → lookup_var (append_env bs vars) y =
      lookup_var (append_env bs (append_env cs vars)) y := fun y hy => by
    rw [hag]
    exact (Inox.SameUpTo.lookup_append_bind _ _ _ _ hcs y fun hy' => by
      rw [hq y hy'] at hy; cases hy).symm
  have hagb : ∀ k, feval G O P k (.Env tys (append_env bs (append_env cs vars))) b =
      feval G O P k (.Env tys (append_env cs (append_env bs vars))) b := fun k =>
    (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 b (Nat.lt_succ_self _) k tys _ _
      (fun y _ => hag y)
  obtain ⟨m1, hm1⟩ := h us ((openVals_iff hTW).2 fun hf => hvs' (pht_false_left hO hTW hlu hf))
  simp only [ftinstanceA, hbs] at hm1
  -- the implication where the premise has its value
  have hval : ∀ {c : Bool}, ftruth G O P m1 (.Env tys (append_env bs vars)) p = .Ok c → ∀ m, m1 ≤ m →
      feval G O P m (.Env tys (append_env bs (append_env cs vars))) (.Implies p' b) =
        if c then match feval_bool G O P m (.Env tys (append_env cs (append_env bs vars))) b with
          | .Ok c => .Ok (.BoolV c) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
        else .Ok (.BoolV true) := by
    intro c hc m hm
    have hc := hp _ _ _ hc
    rw [(Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 p' (Nat.lt_succ_self _) m1 tys _ _ hagp]
      at hc
    have hc := (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) hm _ _).ok hc
    rw [fevalA, feval_boolA.eq_def (e := p'), hc, feval_boolA.eq_def (e := b),
      feval_boolA.eq_def (e := b), hagb]
    cases c <;> rfl
  rcases ftruth_propImplies hm1 with ⟨-, h1⟩ | ⟨h1, h2⟩
  · refine ⟨m1, ?_⟩
    simp only [ftinstanceA, hb, append_env_append]
    exact Inox.FMono.ftruth_of_bool (hval h1 m1 (Int.le_refl _))
  · rw [Inox.FMono.ftruth_forall] at h2
    obtain ⟨m2, hm2⟩ := (Inox.FLocal.asmC_true_iff hO).1 h2 ws
      ((openVals_iff hTW).2 fun hf => hvs' (pht_false_right hTW hnp hbs hf))
      fun hpf _ ⟨m, hm⟩ => hns hpf ⟨_, hb⟩ ⟨max m1 m, by
        simp only [finstanceA, hcs] at hm
        simp only [finstanceA, hb, append_env_append]
        have hm := (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _)
          (by omega : m ≤ max m1 m) _ _).stuck hm
        rw [hval h1 _ (by omega), feval_boolA.eq_def, hm]
        rfl⟩
    simp only [ftinstanceA, hcs] at hm2
    have hm2 := (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _)
      (by omega : m2 ≤ max m1 m2) _ _).ok (Inox.FMono.ftruth_bool hm2 (hbb _ _))
    refine ⟨max m1 m2, ?_⟩
    simp only [ftinstanceA, hb, append_env_append]
    refine Inox.FMono.ftruth_of_bool ?_
    rw [hval h1 _ (by omega), feval_boolA.eq_def, hm2]
    rfl

theorem ftruth_allA_of {A : Asm} {k : Int} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ftruthA A G O P k env e = .Ok true) → ftruth_allA A G O P k env es = .Ok true
  | [], _ => by rw [ftruth_allA]
  | e :: es, h => by
    rw [ftruth_allA, h e List.mem_cons_self]
    simpa using ftruth_allA_of fun e he => h e (List.mem_cons_of_mem _ he)

/-- Where a conjunction of propositions holds, one of them holds where others do. -/
theorem propImplies_of_and {bs pre : List Expr} {b : Expr} (hp : ∀ e ∈ pre, e ∈ bs) (hb : b ∈ bs)
    (k : Int) (env : Env) (h : ftruth G O P k env (.PropAnd bs) = .Ok true) :
    ftruth G O P k env (.PropImplies (.PropAnd pre) b) = .Ok true := by
  rw [ftruthA] at h
  have h := ftruth_allA_parts h
  rw [ftruthA, ftruthA, ftruth_allA_of fun e he => h e (hp e he)]
  exact h b hb

/-- Where a proposition implies a conjunction, it implies each of its operands. -/
theorem propImplies_and_mem {bs : List Expr} {p b : Expr} (hb : b ∈ bs)
    (k : Int) (env : Env) (h : ftruth G O P k env (.PropImplies p (.PropAnd bs)) = .Ok true) :
    ftruth G O P k env (.PropImplies p b) = .Ok true := by
  rw [ftruthA]
  rcases ftruth_propImplies h with ⟨-, h1⟩ | ⟨h1, h2⟩
  · rw [h1]; rfl
  · rw [h1]
    rw [ftruthA] at h2
    exact ftruth_allA_parts h2 b hb

/-- The implication of Booleans is true where that of propositions holds. -/
theorem implies_of_propImplies {p p' b : Expr} (hp : TruthAs G O P p p') (hb : BoolE G O P b)
    (k : Int) (env : Env) (h : ftruth G O P k env (.PropImplies p b) = .Ok true) :
    ftruth G O P k env (.Implies p' b) = .Ok true := by
  refine Inox.FMono.ftruth_of_bool ?_
  rw [fevalA]
  rcases ftruth_propImplies h with ⟨-, h1⟩ | ⟨h1, h2⟩
  · rw [feval_boolA.eq_def (e := p'), hp _ _ _ h1]; rfl
  · rw [feval_boolA.eq_def (e := p'), hp _ _ _ h1, feval_boolA.eq_def (e := b),
      Inox.FMono.ftruth_bool h2 (hb _ _)]
    rfl

end

end Inox.Joined
